import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s32014 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3457327) (lf 90119) (lf 90119)) (node (lf 122606218076311) (lf 6862963501421172195358) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808194401697964) (lf 138553766936676) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 122060489179290) (lf 8191237156723686408214) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 1646745) (lf 3359067) (lf 1646745) (lf 1646745)) (node (lf 1384489) (lf 102266124582956) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 7969876222341210996748) (lf 125908377247941) (lf 125908377247941)) (node (lf 811075) (lf 7010591498306157215776) (lf 811075) (lf 811075))) (node (node (lf 1812127763) (lf 837764097616855084) (lf 1812127763) (lf 1812127763)) (node (lf 11745419407) (lf 8412670159695316156468) (lf 11745419407) (lf 11745419407)) (node (lf 51132458639373) (lf 7305793436785970806798) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177957) (lf 8191327236412815376420) (lf 16175177957) (lf 16175177957))) (node (node (lf 102815008776339) (lf 1135009369739460666) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 8855365002464456196160) (lf 1515577) (lf 1515577)) (node (lf 132505178595473) (lf 7674701299961603538964) (lf 132505178595473) (lf 132505178595473)) (node (lf 3162371) (lf 8191237178713918963774) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 4362346521) (lf 927828389891850270) (lf 4362346521) (lf 4362346521)) (node (lf 105015911243935) (lf 846777891659677752) (lf 105015911243935) (lf 105015911243935)) (node (lf 14832853197) (lf 7231844337501482516506) (lf 14832853197) (lf 14832853197))) (node (node (lf 13624369291) (lf 3408231) (lf 13624369291) (lf 13624369291)) (node (lf 15637881001) (lf 131952938975276) (lf 15637881001) (lf 15637881001)) (node (lf 927851487757353094) (lf 5903633721598635327502) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 129757741613220) (lf 7969849211738563002400) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 7822230218758660702340) (lf 95666437537838) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16174669993) (lf 1135009369000722486) (lf 16174669993) (lf 16174669993)) (node (lf 130305886822541) (lf 6124994653782087483412) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927727) (lf 7969849215037097885734) (lf 7449927727) (lf 7449927727))) (node (node (lf 14832378005) (lf 1026932871938015239) (lf 14832378005) (lf 14832378005)) (node (lf 1531963) (lf 9298185939426093072448) (lf 1531963) (lf 1531963)) (node (lf 51133264076821) (lf 6936669408524805292054) (lf 51133264076821) (lf 51133264076821)) (node (lf 3195149) (lf 8191345268403510935620) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 3195205) (lf 188423) (lf 188423)) (node (lf 93469629776035) (lf 7822338308443889827870) (lf 93469629776035) (lf 93469629776035)) (node (lf 11806208975238779568160) (lf 8191020978444014092300) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 52232909873183) (lf 7305766421785276301338) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 81605370651179753903570950) (lf 3482023) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 6862972516324592599178) (lf 113261375242286) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399367) (lf 7231817309306648477710) (lf 14027399367) (lf 14027399367)) (node (lf 15638241481) (lf 8560226086891635212320) (lf 15638241481) (lf 15638241481))) (node (node (lf 3825410069) (lf 98964972421172) (lf 3825410069) (lf 3825410069)) (node (lf 1080969475229286544) (lf 1080989262411497526) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 114912858300615) (lf 6936696429023057936404) (lf 114912858300615) (lf 114912858300615)) (node (lf 1085498367919587536) (lf 7674701319752812838968) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 18144022454287) (lf 14227767303) (lf 18144022454287) (lf 18144022454287)) (node (lf 104466155389082) (lf 138552156323916) (lf 104466155389082) (lf 104466155389082)) (node (lf 118761551593620) (lf 8117288050842128351254) (lf 118761551593620) (lf 118761551593620)) (lf 3211543))) (node (node (node (lf 598041) (lf 3457359) (lf 598041) (lf 598041)) (node (lf 8412490009117514285188) (lf 6641611587432091074604) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 6789149493632830849036) (lf 1613893) (lf 1613893)) (node (lf 778321) (lf 6936714450018637217824) (lf 778321) (lf 778321))) (node (node (lf 2214731789) (lf 3506557) (lf 2214731789) (lf 2214731789)) (node (lf 12684992653) (lf 12080037940) (lf 12684992653) (lf 12684992653)) (node (lf 13758980291) (lf 6936714440123032567822) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 8117396144929766834212) (lf 1941675) (lf 1941675))) (node (node (lf 50031738740763) (lf 125353386082358) (lf 50031738740763) (lf 50031738740763)) (node (lf 93091568025198314593337380) (lf 8855419042361449857082) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8191291231262545068174) (lf 6936804515414115024916) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1007707) (lf 8191210156016643063868) (lf 1007707) (lf 1007707))) (node (node (lf 52228882882575) (lf 1135032459349426276) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953559227) (lf 131955623329876) (lf 12953559227) (lf 12953559227)) (node (lf 52233044189267) (lf 8191183113528157863958) (lf 52233044189267) (lf 52233044189267)) (lf 3195173)))) (node (node (node (node (lf 286731) (lf 3473717) (lf 286731) (lf 286731)) (node (lf 105014031999119) (lf 94568603549726) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356244511) (lf 846753702403866636) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369947) (lf 8117504223624242528278) (lf 8389369947) (lf 8389369947))) (node (node (lf 1006739467) (lf 3490139) (lf 1006739467) (lf 1006739467)) (node (lf 3825541157) (lf 8855355984270085161004) (lf 3825541157) (lf 3825541157)) (node (lf 8412670172895966150788) (lf 8117504218126684389388) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930430971941) (lf 8191183119025716002848) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 84672462880915) (lf 94566926172204) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040452239) (lf 981883680853770292) (lf 16040452239) (lf 16040452239)) (node (lf 114912724082885) (lf 8560172033800502018062) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484325) (lf 7010591501604692099110) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805797013) (lf 12483354682) (lf 10805797013) (lf 10805797013)) (node (lf 94298575369917379513745432) (lf 8855392024062220468288) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 941365585509941392) (lf 8560145015501272629268) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293443) (lf 7969930293024530235454) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3506491) (lf 1597587) (lf 1597587)) (node (lf 10805829777) (lf 10603642910) (lf 10805829777) (lf 10805829777)) (node (lf 105565935485086) (lf 936852083230507068) (lf 105565935485086) (lf 105565935485086)) (node (lf 16980353237) (lf 8191075029336124031002) (lf 16980353237) (lf 16980353237))) (node (node (lf 9887652990688889487364) (lf 3178857) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959808043) (lf 9297969756748374245422) (lf 3959808043) (lf 3959808043)) (node (lf 1646665) (lf 7010438366023221690382) (lf 1646665) (lf 1646665)) (node (lf 13208364209916567371846) (lf 7305793446681575456800) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 84023517438318590189256710) (lf 864786794892754990) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953428137) (lf 105558888153142) (lf 12953428137) (lf 12953428137)) (node (lf 8707800064226900869260) (lf 7231799298206673846292) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040714415) (lf 8117450189224807006246) (lf 16040714415) (lf 16040714415))) (node (node (lf 12684796045) (lf 13691297868) (lf 12684796045) (lf 12684796045)) (node (lf 94905178124558541550665770) (lf 131954281152576) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 102762974726248130400632900) (lf 7969687076654419230742) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3162383) (lf 8117540278809540624454) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1237127) (lf 3162439) (lf 1237127) (lf 1237127)) (node (lf 55528894341157) (lf 8043735266125826129950) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575585) (lf 8117243009348296425484) (lf 12953575585) (lf 12953575585)) (node (lf 122610177917086) (lf 8191210137324945391642) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 113810124955787) (lf 3473779) (lf 113810124955787) (lf 113810124955787)) (node (lf 11068532865973856059428) (lf 1026916379398012974) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14564270277) (lf 8191048001141289992206) (lf 14564270277) (lf 14564270277)) (node (lf 1080992018976014504) (lf 8191345248612301635616) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10268893333) (lf 864790088797028359) (lf 10268893333) (lf 10268893333)) (node (lf 3959873587) (lf 16107044918) (lf 3959873587) (lf 3959873587)) (node (lf 131405666967751) (lf 6789140490831622602772) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389566565) (lf 7674728341350577111096) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636831121431) (lf 1089622) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723839311931) (lf 125358150811726) (lf 68723839311931) (lf 68723839311931)) (node (lf 48934106488855) (lf 6936714444521079078934) (lf 48934106488855) (lf 48934106488855)) (lf 3326231))) (node (node (node (lf 1187975) (lf 3424597) (lf 1187975) (lf 1187975)) (node (lf 1368103) (lf 6862999537914772619308) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 7010591487311040937996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 761945) (lf 7969732118148251156512) (lf 761945) (lf 761945))) (node (node (lf 10805715087) (lf 837756396002066439) (lf 10805715087) (lf 10805715087)) (node (lf 130304812884133) (lf 9297996781644673400884) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698537163) (lf 8117315068041846112270) (lf 14698537163) (lf 14698537163)) (node (lf 130857723052202) (lf 7969840206738331500580) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10404368998033136959498) (lf 1089590) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 846777897163456660) (lf 9298185936127558189114) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8781650092016033906830) (lf 7674674278363839266836) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566525) (lf 7969885255928744820796) (lf 8389566525) (lf 8389566525))) (node (node (lf 88521357615255) (lf 138547525812326) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021045) (lf 1135032458745249878) (lf 139100906021045) (lf 139100906021045)) (node (lf 104576584825608357357961242) (lf 7674692293861860409366) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326245)))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1138821) (lf 1138821)) (node (lf 7010483411371519295630) (lf 95668115193886) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 34638576148527) (lf 855766399216762902) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820749) (lf 8191327228716233981974) (lf 6241820749) (lf 6241820749))) (node (node (lf 9597722763) (lf 3473761) (lf 9597722763) (lf 9597722763)) (node (lf 1384615) (lf 116559775957036) (lf 1384615) (lf 1384615)) (node (lf 56630687948871) (lf 8560280119092047478796) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076771388835266596) (lf 7674692299359418548256) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10182981044251920580612) (lf 1080958476085460999) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 131403384938639) (lf 119858847760436) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 8117504219226196017166) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484269) (lf 8191183122324250886182) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403094669) (lf 1135012668274344000) (lf 10403094669) (lf 10403094669)) (node (lf 106115288703145) (lf 1080969471202082880) (lf 106115288703145) (lf 106115288703145)) (node (lf 1080978823225868432) (lf 8117504222524730900500) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3383707) (lf 8117540274411494113342) (lf 3383707) (lf 3383707)))) (node (node (node (lf 172037) (lf 3309885) (lf 172037) (lf 172037)) (node (lf 12953329809) (lf 9297996769550045495326) (lf 12953329809) (lf 12953329809)) (node (lf 4362592317) (lf 1044938474623098940) (lf 4362592317) (lf 4362592317)) (node (lf 6376087639) (lf 7969741122048971030554) (lf 6376087639) (lf 6376087639))) (node (node (lf 13758472331) (lf 3342697) (lf 13758472331) (lf 13758472331)) (node (lf 11611234467) (lf 7527109347266800336942) (lf 11611234467) (lf 11611234467)) (node (lf 7047028807) (lf 8117243010447808053262) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243941) (lf 8560172043696106668064) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 86871620378758) (lf 981880385204600878) (lf 86871620378758) (lf 86871620378758)) (node (lf 16174653585) (lf 12885426230) (lf 16174653585) (lf 16174653585)) (node (lf 1695823) (lf 8117243013746342936596) (lf 1695823) (lf 1695823)) (node (lf 7584161873) (lf 8191291208715307974694) (lf 7584161873) (lf 7584161873))) (node (node (lf 846764701211852940) (lf 13825531982) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 94905178124557991190806554) (lf 9298113888429124780108) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 102762974726248130400518164) (lf 6125039690877872898070) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3326223) (lf 8191345275000580702288) (lf 3326223) (lf 3326223)))) (node (node (node (lf 204807) (lf 3293511) (lf 204807) (lf 204807)) (node (lf 88255274414894044227608580) (lf 10603905054) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 869299194305118368) (lf 6936696424625011425292) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 122610177917086) (lf 7969930273233320935450) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 7600770206283894702214) (lf 3449251) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12684992683) (lf 138550143057966) (lf 12684992683) (lf 12684992683)) (node (lf 15638143177) (lf 7010483402019495477262) (lf 15638143177) (lf 15638143177)) (node (lf 909355) (lf 6936723459416915230756) (lf 909355) (lf 909355))) (node (node (lf 10805780629) (lf 1135006071204577332) (lf 10805780629) (lf 10805780629)) (node (lf 33538661834789) (lf 105565599039546) (lf 33538661834789) (lf 33538661834789)) (node (lf 131405666967695) (lf 7674584206371291693076) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852564533) (lf 8117504242315940200504) (lf 7852564533) (lf 7852564533))) (node (node (lf 52231030448159) (lf 1135026961791287386) (lf 52231030448159) (lf 52231030448159)) (node (lf 35738221977645) (lf 1135023662652112980) (lf 35738221977645) (lf 35738221977645)) (node (lf 12617996333166656897046) (lf 7305658333195195957270) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3277083))) (node (node (node (lf 1187973) (lf 3408215) (lf 1187973) (lf 1187973)) (node (lf 88859811084653856798556166) (lf 837764092583657516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943860034904068) (lf 8117396131735627300876) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 761889) (lf 6936723457217891975200) (lf 761889) (lf 761889))) (node (node (lf 14026940557) (lf 10604290078) (lf 14026940557) (lf 14026940557)) (node (lf 34637770711055) (lf 864790090273521716) (lf 34637770711055) (lf 34637770711055)) (node (lf 8043708269824413548682) (lf 7010609502809062080526) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194637) (lf 8117423166527531106340) (lf 7584194637) (lf 7584194637))) (node (node (lf 10671579275) (lf 918836583665713157) (lf 10671579275) (lf 10671579275)) (node (lf 103366241058964) (lf 138550948364346) (lf 103366241058964) (lf 103366241058964)) (node (lf 7583965263) (lf 8560117993903508357140) (lf 7583965263) (lf 7583965263)) (node (lf 16980476092) (lf 8191291220809935880252) (lf 16980476092) (lf 16980476092))) (node (node (lf 88521357582479) (lf 16107217008) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953559221) (lf 9298185953719744233562) (lf 12953559221) (lf 12953559221)) (node (lf 122610379350219) (lf 8560136009401529499670) (lf 122610379350219) (lf 122610379350219)) (lf 3309863)))) (node (node (node (node (lf 1138823) (lf 3211577) (lf 1138823) (lf 1138823)) (node (lf 8191210140627843072142) (lf 8855247890182446678046) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96111964126363120197550110) (lf 846766896543399972) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 121510733455565) (lf 6125039693076896153626) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 10403045515) (lf 3424613) (lf 10403045515) (lf 10403045515)) (node (lf 12416524453) (lf 119858310889516) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821735768226848774) (lf 6936642382528994508814) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129757943210180) (lf 8560136014899087638560) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 117110136283283) (lf 11543814188) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953444525) (lf 125356405981236) (lf 12953444525) (lf 12953444525)) (node (lf 114912724033677) (lf 8191345238716696985614) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211047) (lf 7969840207837843128358) (lf 7584211047) (lf 7584211047))) (node (node (lf 14832328845) (lf 954875280114745420) (lf 14832328845) (lf 14832328845)) (node (lf 12416622745) (lf 981890278728876096) (lf 12416622745) (lf 12416622745)) (node (lf 6107586627) (lf 8560289130689348747284) (lf 6107586627) (lf 6107586627)) (node (lf 3260681) (lf 8117459212916736180292) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1220741) (lf 3473729) (lf 1220741) (lf 1220741)) (node (lf 87650737709102135901454371) (lf 864777995645616158) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 35738222010401) (lf 8190993956846249820172) (lf 35738222010401) (lf 35738222010401)) (node (lf 6376054815) (lf 8191183115727181119514) (lf 6376054815) (lf 6376054815))) (node (node (lf 1171471) (lf 3457387) (lf 1171471) (lf 1171471)) (node (lf 12550791339) (lf 9297996778346138517550) (lf 12550791339) (lf 12550791339)) (node (lf 5973352521) (lf 6125012664882062114830) (lf 5973352521) (lf 5973352521)) (node (lf 13282160193960214593576) (lf 8560181050895361425440) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 2214797335) (lf 1135002772669693998) (lf 2214797335) (lf 2214797335)) (node (lf 1080969475363537064) (lf 138546787303478) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 52232104501263) (lf 6936669407425293664276) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057856721) (lf 7674692312553558081592) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 990895282450497676) (lf 1135023663256404052) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 104466222637226) (lf 119860458373196) (lf 104466222637226) (lf 104466222637226)) (node (lf 121510330671253) (lf 7231844335302459260950) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277077) (lf 8560289168072744091736) (lf 3277077) (lf 3277077)))) (node (node (node (lf 204817) (lf 3457357) (lf 204817) (lf 204817)) (node (lf 125906229436579) (lf 10604036126) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 8117288045344570212364) (lf 13356277955) (lf 13356277955)) (node (lf 6376103969) (lf 8191327230915257237530) (lf 6376103969) (lf 6376103969))) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (node (lf 103915460059277) (lf 981883680853508148) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107537483) (lf 8117288046444081840142) (lf 6107537483) (lf 6107537483)) (node (lf 614443) (lf 6936804524210208047140) (lf 614443) (lf 614443))) (node (node (lf 14563942553) (lf 102263507337270) (lf 14563942553) (lf 14563942553)) (node (lf 33538930286613) (lf 8043735281518988918842) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609439662223) (lf 8560027921910960783380) (lf 122609439662223) (lf 122609439662223)) (node (lf 1777849) (lf 7231979464182001549372) (lf 1777849) (lf 1777849))) (node (node (lf 34636696870927) (lf 14630838362) (lf 34636696870927) (lf 34636696870927)) (node (lf 11658630518499585720364) (lf 119860995244116) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 14564368585) (lf 6936804516513626652694) (lf 14564368585) (lf 14564368585)) (lf 3244321))) (node (node (node (lf 1253521) (lf 3539287) (lf 1253521) (lf 1253521)) (node (lf 783718705347707014) (lf 11543167020) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 125908377182403) (lf 7674701295563557027852) (lf 125908377182403) (lf 125908377182403)) (node (lf 663585) (lf 8117315077937450762272) (lf 663585) (lf 663585))) (node (node (lf 1204243) (lf 810742499852582956) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 8043699249423435006004) (lf 11745452199) (lf 11745452199)) (node (lf 51132458688525) (lf 7674701296663068655630) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315693613) (lf 7969930278730879074340) (lf 7315693613) (lf 7315693613))) (node (node (lf 14698111123) (lf 1026922976333217797) (lf 14698111123) (lf 14698111123)) (node (lf 34638307581975) (lf 8855355995265201438784) (lf 34638307581975) (lf 34638307581975)) (node (lf 114912858317001) (lf 8117414150532183326740) (lf 114912858317001) (lf 114912858317001)) (node (lf 1024113) (lf 8191345264005464424508) (lf 1024113) (lf 1024113))) (node (node (lf 122606352326799) (lf 16912449543) (lf 122606352326799) (lf 122606352326799)) (node (lf 16980123837) (lf 131956025983066) (lf 16980123837) (lf 16980123837)) (node (lf 122060556427466) (lf 8191210135125922136086) (lf 122060556427466) (lf 122060556427466)) (lf 3457325))))) (node (node (node (node (node (lf 155655) (lf 3522863) (lf 155655) (lf 155655)) (node (lf 105014032031887) (lf 7084324430306089467934) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564735) (lf 16107044966) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 8117459187627968741398) (lf 1810525) (lf 1810525))) (node (node (lf 1646761) (lf 3391835) (lf 1646761) (lf 1646761)) (node (lf 2751782949) (lf 9298023798844391161900) (lf 2751782949) (lf 2751782949)) (node (lf 7822338331541218279556) (lf 8117450174931155845132) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 811043) (lf 7231952427191074488352) (lf 811043) (lf 811043))) (node (node (lf 10134659219) (lf 837764097751072812) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 8855392017465150701620) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939109294114947140) (lf 7969876223440722624526) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980517101) (lf 8191345250811324891172) (lf 16980517101) (lf 16980517101))) (node (node (lf 120409073901723) (lf 12482723845) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953558581) (lf 113262583201856) (lf 35737953558581) (lf 35737953558581)) (node (lf 132505178579145) (lf 7969849205141493235732) (lf 132505178579145) (lf 132505178579145)) (node (lf 3195139) (lf 7969885257028256448574) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 4362346513) (lf 954849988058726430) (lf 4362346513) (lf 4362346513)) (node (lf 105565935583406) (lf 855787289937690684) (lf 105565935583406) (lf 105565935583406)) (node (lf 16980353243) (lf 7674566195271317061658) (lf 16980353243) (lf 16980353243))) (node (node (lf 7453250302387237781643) (lf 3424615) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400875) (lf 138550008840236) (lf 1400875) (lf 1400875)) (node (lf 109964519030918) (lf 6124994650483552600078) (lf 109964519030918) (lf 109964519030918)) (node (lf 61029942616135) (lf 8117423164328507850784) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1237015) (lf 95666571755566) (lf 1237015) (lf 1237015)) (node (lf 12953444497) (lf 12482723894) (lf 12953444497) (lf 12953444497)) (node (lf 130306960629901) (lf 6789077440436839301140) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449731119) (lf 8117423167627042734118) (lf 7449731119) (lf 7449731119))) (node (node (lf 12684894349) (lf 1080976068271767559) (lf 12684894349) (lf 12684894349)) (node (lf 34638710399003) (lf 125357211287616) (lf 34638710399003) (lf 34638710399003)) (node (lf 48933972254741) (lf 7010456384819777716246) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244301) (lf 8560280149878373056580) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319495) (lf 3227973) (lf 319495) (lf 319495)) (node (lf 1351717) (lf 9298077834343338311710) (lf 1351717) (lf 1351717)) (node (lf 12953575613) (lf 5903633720499123699724) (lf 12953575613) (lf 12953575613)) (node (lf 52232641437727) (lf 7674701303260138422298) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 81605370723245044590043142) (lf 3359091) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1417261) (lf 116559910174766) (lf 1417261) (lf 1417261)) (node (lf 14564270279) (lf 7674539167076483022862) (lf 14564270279) (lf 14564270279)) (node (lf 15638241449) (lf 8117540257918819696672) (lf 15638241449) (lf 15638241449))) (node (node (lf 5972893717) (lf 837768495663366196) (lf 5972893717) (lf 5972893717)) (node (lf 3691421747) (lf 15301640246) (lf 3691421747) (lf 3691421747)) (node (lf 122609573945547) (lf 7010483405318030360596) (lf 122609573945547) (lf 122609573945547)) (node (lf 958547) (lf 8117423177522647384120) (lf 958547) (lf 958547))) (node (node (lf 34636831121435) (lf 14228185172) (lf 34636831121435) (lf 34636831121435)) (node (lf 1548349) (lf 116562057658446) (lf 1548349) (lf 1548349)) (node (lf 120960574849172) (lf 8191075027137100775446) (lf 120960574849172) (lf 120960574849172)) (lf 3227927))) (node (node (node (lf 598057) (lf 3490127) (lf 598057) (lf 598057)) (node (lf 8412526037914533249156) (lf 783720896786710572) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55530505150531) (lf 7010510422517748121612) (lf 55530505150531) (lf 55530505150531)) (node (lf 6376005665) (lf 7010501426313609642016) (lf 6376005665) (lf 6376005665))) (node (node (lf 5435957261) (lf 3539325) (lf 5435957261) (lf 5435957261)) (node (lf 15906349229) (lf 7084387492795500675124) (lf 15906349229) (lf 15906349229)) (node (lf 14698520779) (lf 6936723447322287325198) (lf 14698520779) (lf 14698520779)) (node (lf 1958091) (lf 7010609514903689986084) (lf 1958091) (lf 1958091))) (node (node (lf 50031738707987) (lf 8926314550) (lf 50031738707987) (lf 50031738707987)) (node (lf 93091568025198314593337364) (lf 9298140900131284402234) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8781587041621250719886) (lf 7010591491709087449108) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1007675) (lf 8560145037491505184828) (lf 1007675) (lf 1007675))) (node (node (lf 52231030431767) (lf 15301910628) (lf 52231030431767) (lf 52231030431767)) (node (lf 139101174472891) (lf 138552693194836) (lf 139101174472891) (lf 139101174472891)) (node (lf 52233044189211) (lf 7010609507207108591638) (lf 52233044189211) (lf 52233044189211)) (lf 3227941)))) (node (node (node (node (lf 548875) (lf 3522869) (lf 548875) (lf 548875)) (node (lf 122606218043535) (lf 783713200205316126) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738356211759) (lf 846754801915494414) (lf 35738356211759) (lf 35738356211759)) (node (lf 51133398294605) (lf 8191291199919214952470) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 1812045835) (lf 3539291) (lf 1812045835) (lf 1812045835)) (node (lf 7046766629) (lf 9298077842039919706156) (lf 7046766629) (lf 7046766629)) (node (lf 8412670172896167501956) (lf 8191291194421656813580) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731139018789) (lf 8560118000500578123808) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1220629) (lf 981879285692973100) (lf 1220629) (lf 1220629)) (node (lf 96218744414351) (lf 12080300084) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510062301387) (lf 8117459183229922230286) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676941) (lf 7231952430489609371686) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805797005) (lf 927847081589604359) (lf 10805797005) (lf 10805797005)) (node (lf 11511025036863824265240) (lf 9298113881832055013440) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8855378520966094717072) (lf 8117450179329202356244) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3416479) (lf 8117504245614475083838) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 3522875) (lf 1597603) (lf 1597603)) (node (lf 12953329823) (lf 7084387480700872769566) (lf 12953329823) (lf 12953329823)) (node (lf 105015844126878) (lf 972880880249536572) (lf 105015844126878) (lf 105015844126878)) (node (lf 16980353229) (lf 8560009910810986151962) (lf 16980353229) (lf 16980353229))) (node (node (lf 9887797105876965343236) (lf 3211625) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959775267) (lf 98967723868206) (lf 3959775267) (lf 3959775267)) (node (lf 4899528773) (lf 7231799294908138962958) (lf 4899528773) (lf 4899528773)) (node (lf 13208364209916567371814) (lf 7674728328156437577760) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 87421443301523) (lf 918829990421299246) (lf 87421443301523) (lf 87421443301523)) (node (lf 16174653609) (lf 981890277923356726) (lf 16174653609) (lf 16174653609)) (node (lf 8707854109071898132620) (lf 7305586274501646270484) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131957436039342) (lf 8191237165519779430438) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 14832279693) (lf 13691314252) (lf 14832279693) (lf 14832279693)) (node (lf 94905178124558541550665754) (lf 138551351017536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 102762089264516544363790356) (lf 8117261029244364079126) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3211535) (lf 8191345269503022563398) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1368199) (lf 3211591) (lf 1368199) (lf 1368199)) (node (lf 88253503491431971867082756) (lf 8855392005370522796062) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559225) (lf 8191029985643268849676) (lf 12953559225) (lf 12953559225)) (node (lf 14967062686) (lf 7969876230037792391194) (lf 14967062686) (lf 14967062686))) (node (node (lf 113811198697611) (lf 3506547) (lf 113811198697611) (lf 113811198697611)) (node (lf 11068532865973856059404) (lf 125356003328046) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15638012101) (lf 6125039686479826386958) (lf 15638012101) (lf 15638012101)) (node (lf 893027) (lf 8560280130087163756576) (lf 893027) (lf 893027))) (node (node (lf 10805780631) (lf 918833288956182580) (lf 10805780631) (lf 10805780631)) (node (lf 3691405347) (lf 16912449590) (lf 3691405347) (lf 3691405347)) (node (lf 114912858267791) (lf 6936714443421567451156) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389566549) (lf 8117450199120411656248) (lf 8389566549) (lf 8389566549))) (node (node (lf 52229017165847) (lf 1106006) (lf 52229017165847) (lf 52229017165847)) (node (lf 33539064504365) (lf 13825261646) (lf 33539064504365) (lf 33539064504365)) (node (lf 47834326425623) (lf 8191093041535610290198) (lf 47834326425623) (lf 47834326425623)) (lf 3162395))) (node (node (node (lf 1253511) (lf 3473749) (lf 1253511) (lf 1253511)) (node (lf 30239724216359) (lf 7084360466799689891884) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 7231952416195958210572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241853473) (lf 8117306070738196004896) (lf 6241853473) (lf 6241853473))) (node (node (lf 1187983) (lf 981871586225405959) (lf 1187983) (lf 1187983)) (node (lf 130303739076749) (lf 102266661453876) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197963) (lf 8191102044336818536462) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 8117414159328276348964) (lf 1941613) (lf 1941613))) (node (node (lf 10404369013426501148690) (lf 442375) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 103366442524836) (lf 125356808634426) (lf 103366442524836) (lf 103366442524836)) (node (lf 1712209) (lf 7969822183543728963604) (lf 1712209) (lf 1712209)) (node (lf 8389369917) (lf 8191246184813662093372) (lf 8389369917) (lf 8389369917))) (node (node (lf 88521357615247) (lf 835589) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685107373) (lf 15301640278) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357895706) (lf 7969840199041750106134) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 1204357) (lf 1204357)) (node (lf 8191075032088930599054) (lf 810734797969588254) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 34638576148511) (lf 999881587292880918) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369941) (lf 8191345243114743496726) (lf 8389369941) (lf 8389369941))) (node (node (lf 10403029131) (lf 3514795) (lf 10403029131) (lf 10403029131)) (node (lf 12416524455) (lf 1135001672419557420) (lf 12416524455) (lf 12416524455)) (node (lf 98530627489893313900199942) (lf 5534689832924518449166) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132901) (lf 7969840204539308245024) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10182981059645284720644) (lf 1135001673023848492) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 131404458745999) (lf 1026919677932896308) (lf 131404458745999) (lf 131404458745999)) (node (lf 121509793849485) (lf 8191291195521168441358) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906480301) (lf 8560118003799113007142) (lf 15906480301) (lf 15906480301))) (node (node (lf 12684845205) (lf 12885426181) (lf 12684845205) (lf 12684845205)) (node (lf 106115288703129) (lf 1135012667535835200) (lf 106115288703129) (lf 106115288703129)) (node (lf 5839167571) (lf 8191291198819703324692) (lf 5839167571) (lf 5839167571)) (node (lf 3178761) (lf 8191327250706466537534) (lf 3178761) (lf 3178761)))) (node (node (node (lf 303109) (lf 3244351) (lf 303109) (lf 303109)) (node (lf 864779649745617040) (lf 102265185058846) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 35738356228129) (lf 5903597691702104670220) (lf 35738356228129) (lf 35738356228129)) (node (lf 6376087631) (lf 8191102050933888303130) (lf 6376087631) (lf 6376087631))) (node (node (lf 13758505101) (lf 3359083) (lf 13758505101) (lf 13758505101)) (node (lf 12550774955) (lf 7822257252446690033710) (lf 12550774955) (lf 12550774955)) (node (lf 5436416069) (lf 8191029986742780477454) (lf 5436416069) (lf 5436416069)) (node (lf 108807456308923179341512744) (lf 7969885240535582031904) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 86871553228934) (lf 1026916381478387758) (lf 86871553228934) (lf 86871553228934)) (node (lf 16174817449) (lf 13690830902) (lf 16174817449) (lf 16174817449)) (node (lf 52232238784583) (lf 8191029990041315360788) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507192074449) (lf 8191327237512327004198) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 990879889287708812) (lf 981901276059746388) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 105016045559979) (lf 116561923440716) (lf 105016045559979) (lf 105016045559979)) (node (lf 121510599237829) (lf 6789122477532624715798) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178773) (lf 8560289163674697580624) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335879) (lf 3342663) (lf 335879) (lf 335879)) (node (lf 125905424130211) (lf 9298140884738121613342) (lf 125905424130211) (lf 125905424130211)) (node (lf 1597507) (lf 7010483400919983849484) (lf 1597507) (lf 1597507)) (node (lf 6376104025) (lf 8117504225823265783834) (lf 6376104025) (lf 6376104025))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11611234445) (lf 837768490630168628) (lf 11611234445) (lf 11611234445)) (node (lf 8560262142083443769540) (lf 7231844330904412749838) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 811083) (lf 7010510435711887654948) (lf 811083) (lf 811083))) (node (node (lf 12416393365) (lf 12080021509) (lf 12416393365) (lf 12416393365)) (node (lf 33538661834773) (lf 8855355991966666555450) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609439695047) (lf 7969732111551181389844) (lf 122609439695047) (lf 122609439695047)) (node (lf 7852433461) (lf 8191291218610912624696) (lf 7852433461) (lf 7852433461))) (node (node (lf 17044242358287) (lf 1135026961925505114) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723839311925) (lf 14227783764) (lf 68723839311925) (lf 68723839311925)) (node (lf 1777753) (lf 7674593214670058078230) (lf 1777753) (lf 1777753)) (lf 3490079))) (node (node (node (lf 1253509) (lf 3424599) (lf 1253509) (lf 1253509)) (node (lf 88859811120682653817520134) (lf 981879282806997036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111478853827) (lf 8191183108030599725068) (lf 117111478853827) (lf 117111478853827)) (node (lf 729169) (lf 7010510433512864399392) (lf 729169) (lf 729169))) (node (node (lf 1319057) (lf 10604306462) (lf 1319057) (lf 1319057)) (node (lf 61027123585063) (lf 8412580087702768582708) (lf 61027123585063) (lf 61027123585063)) (node (lf 1679437) (lf 7674692289463813898254) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 8191210142822503530532) (lf 7584194605) (lf 7584194605))) (node (node (lf 12550660251) (lf 918836587491065914) (lf 12550660251) (lf 12550660251)) (node (lf 34638441930791) (lf 7600977398250670227520) (lf 34638441930791) (lf 34638441930791)) (node (lf 5436448841) (lf 7010609506107596963860) (lf 5436448841) (lf 5436448841)) (node (lf 16980345020) (lf 8117540273311982485564) (lf 16980345020) (lf 16980345020))) (node (node (lf 105014166282391) (lf 16107233392) (lf 105014166282391) (lf 105014166282391)) (node (lf 139101174472885) (lf 125358956118106) (lf 139101174472885) (lf 139101174472885)) (node (lf 122610379350171) (lf 7674701301061115166742) (lf 122610379350171) (lf 122610379350171)) (lf 3326247)))) (node (node (node (node (lf 1204359) (lf 3227961) (lf 1204359) (lf 1204359)) (node (lf 8191210140077751713934) (lf 9297969747952281223198) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691405487) (lf 846767996055027750) (lf 106115691405487) (lf 106115691405487)) (node (lf 139103053766869) (lf 6789122479731647971354) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 11476787339) (lf 3457381) (lf 11476787339) (lf 11476787339)) (node (lf 15637749925) (lf 9298185928430976794668) (lf 15637749925) (lf 15637749925)) (node (lf 98531217821735768159698950) (lf 7010429358823966933006) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129757943210148) (lf 7231979448788838760480) (lf 129757943210148) (lf 129757943210148))) (node (node (lf 12147957909) (lf 11543085063) (lf 12147957909) (lf 12147957909)) (node (lf 11745468561) (lf 12080431156) (lf 11745468561) (lf 11745468561)) (node (lf 130306960662733) (lf 8560289127390813863950) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584211023) (lf 8191201136722760400934) (lf 7584211023) (lf 7584211023))) (node (node (lf 14832607387) (lf 981896877879017548) (lf 14832607387) (lf 14832607387)) (node (lf 12953526441) (lf 9298140903429819285568) (lf 12953526441) (lf 12953526441)) (node (lf 6107586579) (lf 5903651740395191353366) (lf 6107586579) (lf 6107586579)) (node (lf 3293449) (lf 8560181070686570725444) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1351813) (lf 3547567) (lf 1351813) (lf 1351813)) (node (lf 11208532131) (lf 8855301933377975222302) (lf 11208532131) (lf 11208532131)) (node (lf 4362575929) (lf 5534689831825006821388) (lf 4362575929) (lf 4362575929)) (node (lf 6375989279) (lf 7010609509406131847194) (lf 6375989279) (lf 6375989279))) (node (node (lf 43433863553039) (lf 3506539) (lf 43433863553039) (lf 43433863553039)) (node (lf 11745452171) (lf 102266258800686) (lf 11745452171) (lf 11745452171)) (node (lf 7047094345) (lf 6789095451536813932558) (lf 7047094345) (lf 7047094345)) (node (lf 16175145189) (lf 7969930276531855818784) (lf 16175145189) (lf 16175145189))) (node (node (lf 3825410071) (lf 11678031918) (lf 3825410071) (lf 3825410071)) (node (lf 1080959579624636560) (lf 704566) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 100949364644900102929465414) (lf 7010456383720266088468) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177961) (lf 7969840217733447778360) (lf 16175177961) (lf 16175177961))) (node (node (lf 990895282853150860) (lf 1135023663390621780) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 104466222637210) (lf 125358016593996) (lf 104466222637210) (lf 104466222637210)) (node (lf 120960776315076) (lf 7305631311597431685142) (lf 120960776315076) (lf 120960776315076)) (node (lf 3293461) (lf 8560289170271767347292) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335889) (lf 3490125) (lf 335889) (lf 335889)) (node (lf 99517413531813) (lf 9298239963929923944478) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624713411) (lf 8191075021639542636556) (lf 13624713411) (lf 13624713411)) (node (lf 6376071249) (lf 8191345245313766752282) (lf 6376071249) (lf 6376071249))) (node (node (lf 1140973581) (lf 3416479) (lf 1140973581) (lf 1140973581)) (node (lf 12684992677) (lf 1026919677798301748) (lf 12684992677) (lf 12684992677)) (node (lf 6107553867) (lf 8191075022739054264334) (lf 6107553867) (lf 6107553867)) (node (lf 109412288176133264657432618) (lf 7010591500505180471332) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14564139161) (lf 102263641554998) (lf 14564139161) (lf 14564139161)) (node (lf 64325524332597) (lf 116560715481146) (lf 64325524332597) (lf 64325524332597)) (node (lf 131405532684431) (lf 6789149498030877360148) (lf 131405532684431) (lf 131405532684431)) (node (lf 15638143161) (lf 7674701321951836094524) (lf 15638143161) (lf 15638143161))) (node (node (lf 52228882915343) (lf 125353251881060) (lf 52228882915343) (lf 52228882915343)) (node (lf 11658900736126696718380) (lf 125358553464916) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 14564368537) (lf 7010591492808599076886) (lf 14564368537) (lf 14564368537)) (lf 3277089))) (node (node (node (lf 1384593) (lf 3178841) (lf 1384593) (lf 1384593)) (node (lf 92370185240710) (lf 7084387488397454164012) (lf 92370185240710) (lf 92370185240710)) (node (lf 117111747322053) (lf 8117423153333391573004) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986931216839938277408) (lf 8191102054232423186464) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 1543675923) (lf 810742499986800684) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 9298077846437966217268) (lf 12819226795) (lf 12819226795)) (node (lf 51132727140421) (lf 7969849201842958352398) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501005) (lf 8117504231320823922724) (lf 8389501005) (lf 8389501005))) (node (node (lf 12550627467) (lf 1026922978548154426) (lf 12550627467) (lf 12550627467)) (node (lf 11437260579666835947558) (lf 9298077853035035983936) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 132505178595533) (lf 8191201126827155750932) (lf 132505178595533) (lf 132505178595533)) (node (lf 8389533761) (lf 8560289152679581302844) (lf 8389533761) (lf 8389533761))) (node (node (lf 122608365609119) (lf 16912539772) (lf 122608365609119) (lf 122608365609119)) (node (lf 12685058221) (lf 138553095848026) (lf 12685058221) (lf 12685058221)) (node (lf 122060556427418) (lf 8560145016600784257046) (lf 122060556427418) (lf 122060556427418)) (lf 3522861))))) (node (node (node (node (node (lf 548871) (lf 3375413) (lf 548871) (lf 548871)) (node (lf 122606218076303) (lf 8855211861385427648542) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738356244535) (lf 16912449638) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241869909) (lf 8191246163922941165590) (lf 6241869909) (lf 6241869909))) (node (node (lf 7379454317793767374980) (lf 3440987) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3825541159) (lf 105564659515436) (lf 3825541159) (lf 3825541159)) (node (lf 8412634141899923931268) (lf 8191237151226128269324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 7674674284960909033504) (lf 1876069) (lf 1876069))) (node (node (lf 10403094675) (lf 918828890909671468) (lf 10403094675) (lf 10403094675)) (node (lf 12819226767) (lf 9298113875234985246772) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114947084) (lf 8117450176030667472910) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177933) (lf 8560280132286187012132) (lf 16175177933) (lf 16175177933))) (node (node (lf 120409073868947) (lf 12483338298) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772813353) (lf 954868679890862144) (lf 31339772813353) (lf 31339772813353)) (node (lf 132505178579089) (lf 8117423157731438084116) (lf 132505178579089) (lf 132505178579089)) (node (lf 3227907) (lf 8117459209618201296958) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3440955) (lf 1597579) (lf 1597579)) (node (lf 10625612834976808763408) (lf 1026907583170396190) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 105565935583390) (lf 882808887701962812) (lf 105565935583390) (lf 105565935583390)) (node (lf 139103053717709) (lf 7969714100451206758426) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 1155085) (lf 3457383) (lf 1155085) (lf 1155085)) (node (lf 3154485291) (lf 810743594062610478) (lf 3154485291) (lf 3154485291)) (node (lf 113263121064070) (lf 6789077437138304417806) (lf 113263121064070) (lf 113263121064070)) (node (lf 61029942616103) (lf 8191210140623480274976) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 47832447049751) (lf 837765197128482862) (lf 47832447049751) (lf 47832447049751)) (node (lf 16174817455) (lf 918839882200645686) (lf 16174817455) (lf 16174817455)) (node (lf 8707854109071898132676) (lf 6936651393026784149524) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194319) (lf 8191210143922015158310) (lf 16175194319) (lf 16175194319))) (node (node (lf 14832377997) (lf 1135019265209892940) (lf 14832377997) (lf 14832377997)) (node (lf 33539064422427) (lf 1135012667535966272) (lf 33539064422427) (lf 33539064422427)) (node (lf 51132995510293) (lf 7231817313704694988822) (lf 51132995510293) (lf 51132995510293)) (node (lf 3260685) (lf 8117504250012521594950) (lf 3260685) (lf 3260685)))) (node (node (node (lf 581639) (lf 3293509) (lf 581639) (lf 581639)) (node (lf 55528894275619) (lf 112160789856286) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691421857) (lf 6936651388628737638412) (lf 106115691421857) (lf 106115691421857)) (node (lf 122610245034143) (lf 7969849208440028119066) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 113810124972175) (lf 3391859) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538124898341) (lf 1135002771931185198) (lf 33538124898341) (lf 33538124898341)) (node (lf 15638012103) (lf 7969687072256372719630) (lf 15638012103) (lf 15638012103)) (node (lf 16175145161) (lf 8191327234213792120864) (lf 16175145161) (lf 16175145161))) (node (node (lf 3825475609) (lf 837768495797583924) (lf 3825475609) (lf 3825475609)) (node (lf 3959857203) (lf 835638) (lf 3959857203) (lf 3959857203)) (node (lf 114912858300559) (lf 7674566191972782178324) (lf 114912858300559) (lf 114912858300559)) (node (lf 679987) (lf 8191210153817619808312) (lf 679987) (lf 679987))) (node (node (lf 52229017165851) (lf 138547391594582) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222026805) (lf 13825130574) (lf 35738222026805) (lf 35738222026805)) (node (lf 52232775721031) (lf 8560009908611962896406) (lf 52232775721031) (lf 52232775721031)) (lf 3277079))) (node (node (node (lf 79791760605869320014184452) (lf 3375445) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8412526040113556504708) (lf 95669054717996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 8117315066942334484492) (lf 46734412161093) (lf 46734412161093)) (node (lf 778273) (lf 7231862355198526914592) (lf 778273) (lf 778273))) (node (node (lf 5436088337) (lf 3383707) (lf 5436088337) (lf 5436088337)) (node (lf 15906218125) (lf 7527109350565335220276) (lf 15906218125) (lf 15906218125)) (node (lf 13758980235) (lf 7010510423617259749390) (lf 13758980235) (lf 13758980235)) (node (lf 1958059) (lf 7231970443788607258660) (lf 1958059) (lf 1958059))) (node (node (lf 50031738707979) (lf 138547391594550) (lf 50031738707979) (lf 50031738707979)) (node (lf 93091568025196665124454420) (lf 119859250413626) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8781650092566125297806) (lf 7231952420594004721684) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2072701) (lf 8191237177614407335996) (lf 2072701) (lf 2072701))) (node (node (lf 52231030431759) (lf 15301927012) (lf 52231030431759) (lf 52231030431759)) (node (lf 103916399665325) (lf 1080983764853276758) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232909905947) (lf 7231970436092025864214) (lf 52232909905947) (lf 52232909905947)) (lf 3260709)))) (node (node (node (node (lf 548899) (lf 3359031) (lf 548899) (lf 548899)) (node (lf 122608365592727) (lf 6862972508620426952734) (lf 122608365592727) (lf 122608365592727)) (node (lf 35738356211743) (lf 846758100450377748) (lf 35738356211743) (lf 35738356211743)) (node (lf 68725718605909) (lf 8560226081394077073430) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 2885787659) (lf 3318163) (lf 2885787659) (lf 2885787659)) (node (lf 7046897705) (lf 112161729380396) (lf 7046897705) (lf 7046897705)) (node (lf 1630279) (lf 8191327223218675843084) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 7010609512704666730528) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 46732801155093) (lf 94566926303276) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015105904783) (lf 8855419039062914973748) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724082829) (lf 8191246159524894654478) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 7674674288259443916838) (lf 15906676909) (lf 15906676909))) (node (node (lf 12684894363) (lf 105558888153095) (lf 12684894363) (lf 12684894363)) (node (lf 11511056563710617518104) (lf 116561118134336) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1080978823360118928) (lf 8191237155624174780436) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3514795) (lf 8191291221909447508030) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3244349) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677910169) (lf 7527109338470707314718) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581121) (lf 990895278759051324) (lf 1581121) (lf 1581121)) (node (lf 1135028616763703500) (lf 6936714446720102334490) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 9887797121270329483268) (lf 3260777) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3959775243) (lf 837765192095285294) (lf 3959775243) (lf 3959775243)) (node (lf 5436416071) (lf 7674521152677973508110) (lf 5436416071) (lf 5436416071)) (node (lf 13208364209366475784230) (lf 8117450185926272122912) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 711652314142883974) (lf 954858787440328750) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953428113) (lf 105559961894966) (lf 12953428113) (lf 12953428113)) (node (lf 8707854107422429315212) (lf 7674521155976508391444) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 8191246172719034187814) (lf 1974385) (lf 1974385))) (node (node (lf 14832607381) (lf 1135020364855738446) (lf 14832607381) (lf 14832607381)) (node (lf 94905178124558541550600218) (lf 113263388508236) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 102762974726248130400632852) (lf 8191048005539336503318) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3244303) (lf 8117540284307098763344) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1630343) (lf 3227975) (lf 1630343) (lf 1630343)) (node (lf 88255274378863047984037892) (lf 9298113863140357341214) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559201) (lf 6051252709085342334988) (lf 12953559201) (lf 12953559201)) (node (lf 122610177917086) (lf 7674737332057157451802) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 113811198828687) (lf 3539315) (lf 113811198828687) (lf 113811198828687)) (node (lf 90673421238057828838834188) (lf 11677777966) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564335817) (lf 6789122473134578204686) (lf 14564335817) (lf 14564335817)) (node (lf 893003) (lf 8560289137286418513952) (lf 893003) (lf 893003))) (node (node (lf 12416393367) (lf 98964972814388) (lf 12416393367) (lf 12416393367)) (node (lf 3691405331) (lf 7527136375461634375738) (lf 3691405331) (lf 3691405331)) (node (lf 131406606508239) (lf 7010501419716539875348) (lf 131406606508239) (lf 131406606508239)) (node (lf 8389566517) (lf 8191246182614638837816) (lf 8389566517) (lf 8389566517))) (node (node (lf 34636831121423) (lf 1026940570734198874) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860085) (lf 131955220676686) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232641372183) (lf 6936723451720333836310) (lf 52232641372183) (lf 52232641372183)) (lf 3195163))) (node (node (node (lf 1384583) (lf 3490133) (lf 1384583) (lf 1384583)) (node (lf 56628540203047) (lf 9297969755648862617644) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115941660810297348) (lf 7305739392490930634764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 761937) (lf 8191093047033168429088) (lf 761937) (lf 761937))) (node (node (lf 14026940559) (lf 1134993975837704199) (lf 14026940559) (lf 14026940559)) (node (lf 8707709974640019669132) (lf 7527136372163099492404) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698504387) (lf 6936804512115580141582) (lf 14698504387) (lf 14698504387)) (node (lf 7584194661) (lf 8191201135623248773156) (lf 7584194661) (lf 7584194661))) (node (node (lf 10404369013426501148682) (lf 1105974) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 103366442524820) (lf 12483084346) (lf 103366442524820) (lf 103366442524820)) (node (lf 5436465229) (lf 8117396136133673811988) (lf 5436465229) (lf 5436465229)) (node (lf 114852565098911132447113276) (lf 7969930291925018607676) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 105014166282395) (lf 1089638) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100906021037) (lf 16107044950) (lf 139100906021037) (lf 139100906021037)) (node (lf 104576584816600607743361050) (lf 8117414151631694954518) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211559)))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843104918) (lf 6862999530218191224862) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638576082975) (lf 846761398985261082) (lf 34638576082975) (lf 34638576082975)) (node (lf 8389369933) (lf 8560280124589605617686) (lf 8389369933) (lf 8389369933))) (node (node (lf 11476770955) (lf 3375461) (lf 11476770955) (lf 11476770955)) (node (lf 15637749927) (lf 11543429164) (lf 15637749927) (lf 15637749927)) (node (lf 98531217785703672605851654) (lf 5903624714399380570126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474179749) (lf 8117414157129253093408) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 12147925139) (lf 1135001673158066220) (lf 12147925139) (lf 12147925139)) (node (lf 8781505959233624260750) (lf 8855464075059188760628) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 8117540248023215046670) (lf 121510062301381) (lf 121510062301381)) (node (lf 9298240007367613317292) (lf 7010609516003201613862) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14832328853) (lf 12885991488) (lf 14832328853) (lf 14832328853)) (node (lf 12953526453) (lf 12885606464) (lf 12953526453) (lf 12953526453)) (node (lf 6107603027) (lf 8191327227616722354196) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 8191345265104976052286) (lf 3211529) (lf 3211529)))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 1335331) (lf 7527136360068471586846) (lf 1335331) (lf 1335331)) (node (lf 4362592313) (lf 7010402336126691033100) (lf 4362592313) (lf 4362592313)) (node (lf 6376087583) (lf 6936804518712649908250) (lf 6376087583) (lf 6376087583))) (node (node (lf 13758734477) (lf 3391851) (lf 13758734477) (lf 13758734477)) (node (lf 11611234443) (lf 8043618181331607306286) (lf 11611234443) (lf 11611234443)) (node (lf 5973286981) (lf 8559964868217642598414) (lf 5973286981) (lf 5973286981)) (node (lf 13282128667113555558440) (lf 8117459193125526880288) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1253401) (lf 1026916381612605486) (lf 1253401) (lf 1253401)) (node (lf 16174817425) (lf 13825065014) (lf 16174817425) (lf 16174817425)) (node (lf 44535523106831) (lf 8559964871516177481748) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194345) (lf 8191345251910836518950) (lf 16175194345) (lf 16175194345))) (node (node (lf 990895282853200020) (lf 1026937272199315540) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105016045559963) (lf 13690912844) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510599237781) (lf 6936696430122569564182) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195157) (lf 8191345279398627213400) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598023) (lf 3375437) (lf 598023) (lf 598023)) (node (lf 99517413499043) (lf 119857371365406) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 7231844329804901122060) (lf 4765294659) (lf 4765294659)) (node (lf 6376104017) (lf 8191291202118238208026) (lf 6376104017) (lf 6376104017))) (node (node (lf 7600842271574581174406) (lf 3219847) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103915460059301) (lf 918833285130797108) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 7674566188674247294990) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 7969741127546529169444) (lf 811051) (lf 811051))) (node (node (lf 14563877013) (lf 12080685108) (lf 14563877013) (lf 14563877013)) (node (lf 29140480991253) (lf 112162668904506) (lf 29140480991253) (lf 29140480991253)) (node (lf 113813078204559) (lf 8117306064141126238228) (lf 113813078204559) (lf 113813078204559)) (node (lf 1908953) (lf 8191345261806441168952) (lf 1908953) (lf 1908953))) (node (node (lf 34636696870935) (lf 14630821978) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723839311917) (lf 981901273845153876) (lf 68723839311917) (lf 68723839311917)) (node (lf 5973401685) (lf 8117315072439892623382) (lf 5973401685) (lf 5973401685)) (lf 3178785))) (node (node (node (lf 1384581) (lf 3473751) (lf 1384581) (lf 1384581)) (node (lf 88859811120685952419553286) (lf 1080958476085542956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 117111747289283) (lf 8560117989505461846028) (lf 117111747289283) (lf 117111747289283)) (node (lf 5973352481) (lf 7305658338692754096160) (lf 5973352481) (lf 5973352481))) (node (node (lf 14027071633) (lf 783720902088310828) (lf 14027071633) (lf 14027071633)) (node (lf 11142328850567594852390) (lf 9298023803242437673012) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51132458688581) (lf 8117414147233648443406) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389501029) (lf 7674728330355460833316) (lf 8389501029) (lf 8389501029))) (node (node (lf 14698143899) (lf 954865381221548037) (lf 14698143899) (lf 14698143899)) (node (lf 34638441930775) (lf 7822338327135587500096) (lf 34638441930775) (lf 34638441930775)) (node (lf 7583965261) (lf 7674692292762348781588) (lf 7583965261) (lf 7583965261)) (node (lf 139104060407996) (lf 8191327249606954909756) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 122606352326807) (lf 16912449541) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953559213) (lf 1135026961187127386) (lf 12953559213) (lf 12953559213)) (node (lf 121510733373595) (lf 7969849206241004863510) (lf 121510733373595) (lf 121510733373595)) (lf 3375405)))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 1335431) (lf 1335431)) (node (lf 1318945) (lf 98966650126366) (lf 1318945) (lf 1318945)) (node (lf 106115691405471) (lf 891803993939427366) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853205) (lf 6936696432321592819738) (lf 14832853205) (lf 14832853205))) (node (node (lf 13624270987) (lf 3506533) (lf 13624270987) (lf 13624270987)) (node (lf 1515689) (lf 125355869110316) (lf 1515689) (lf 1515689)) (node (lf 113812943986883) (lf 8191020979543525720078) (lf 113812943986883) (lf 113812943986883)) (node (lf 1062977070777794724) (lf 7305766425083811184672) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 14295441557) (lf 11543830572) (lf 14295441557) (lf 14295441557)) (node (lf 16174669997) (lf 131953475846196) (lf 16174669997) (lf 16174669997)) (node (lf 121510062301325) (lf 5903633724897170210836) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584210991) (lf 7305766428382346068006) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805747853) (lf 981896878013235276) (lf 10805747853) (lf 10805747853)) (node (lf 12953526425) (lf 119859653066816) (lf 12953526425) (lf 12953526425)) (node (lf 1744981) (lf 6125012669280108625942) (lf 1744981) (lf 1744981)) (node (lf 3326217) (lf 8117504248913009967172) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1613957) (lf 3359043) (lf 1613957) (lf 1613957)) (node (lf 11476967587) (lf 9298023791147809767454) (lf 11476967587) (lf 11476967587)) (node (lf 4362575905) (lf 5903624713299868942348) (lf 4362575905) (lf 4362575905)) (node (lf 52232909938767) (lf 7674692296060883664922) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 43433863667727) (lf 3539307) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550758563) (lf 105564793733166) (lf 12550758563) (lf 12550758563)) (node (lf 7047159881) (lf 6936669404126758780942) (lf 7047159881) (lf 7047159881)) (node (lf 132506789388489) (lf 8117504229121800667168) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5972893719) (lf 11677319175) (lf 5972893719) (lf 5972893719)) (node (lf 1080969475363537040) (lf 1135026961187029046) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 100949364644900102929465358) (lf 6051252713483388846100) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177937) (lf 8117414170323392626744) (lf 16175177937) (lf 16175177937))) (node (node (lf 1302559) (lf 14227767301) (lf 1302559) (lf 1302559)) (node (lf 855787295844155546) (lf 13691043916) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 990910679573102740) (lf 7674566193072293806102) (lf 990910679573102740) (lf 990910679573102740)) (lf 3326229))) (node (node (node (lf 598033) (lf 3408207) (lf 598033) (lf 598033)) (node (lf 125906229502117) (lf 131951999451166) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 6936714439023520940044) (lf 13624729795) (lf 13624729795)) (node (lf 778329) (lf 8560289133987883630618) (lf 778329) (lf 778329))) (node (node (lf 2214731791) (lf 3441021) (lf 2214731791) (lf 2214731791)) (node (lf 11611185293) (lf 1080962874132054068) (lf 11611185293) (lf 11611185293)) (node (lf 6107521035) (lf 8560009904213916385294) (lf 6107521035) (lf 6107521035)) (node (lf 1958125) (lf 7305739405685070168100) (lf 1958125) (lf 1958125))) (node (node (lf 7969822190145161576596) (lf 112159112134710) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339638464533) (lf 981886979388653626) (lf 31339638464533) (lf 31339638464533)) (node (lf 131406606491791) (lf 7010510426915794632724) (lf 131406606491791) (lf 131406606491791)) (node (lf 15571026104) (lf 7969849227131725791292) (lf 15571026104) (lf 15571026104))) (node (node (lf 52231030431771) (lf 125353386098788) (lf 52231030431771) (lf 52231030431771)) (node (lf 106115557187765) (lf 1135023662652244052) (lf 106115557187765) (lf 106115557187765)) (node (lf 119311240331416) (lf 7674674279463350894614) (lf 119311240331416) (lf 119311240331416)) (lf 3359011))) (node (node (node (lf 1646737) (lf 3211609) (lf 1646737) (lf 1646737)) (node (lf 95668787273862) (lf 8855274919476792344620) (lf 95668787273862) (lf 95668787273862)) (node (lf 125907840344261) (lf 8191210129628363997196) (lf 125907840344261) (lf 125907840344261)) (node (lf 827491) (lf 8560036935707285307424) (lf 827491) (lf 827491))) (node (node (lf 1812111379) (lf 94566925910060) (lf 1812111379) (lf 1812111379)) (node (lf 11745452175) (lf 112162266251316) (lf 11745452175) (lf 11745452175)) (node (lf 44535388872717) (lf 8117423154432903200782) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 8191291207615796346916) (lf 8389500973) (lf 8389500973))) (node (node (lf 14698111115) (lf 1026922978682372154) (lf 14698111115) (lf 14698111115)) (node (lf 11437260579666835947542) (lf 112163071557696) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 114912858316945) (lf 7231979442191768993812) (lf 114912858316945) (lf 114912858316945)) (node (lf 1024065) (lf 7305793463174249873470) (lf 1024065) (lf 1024065))) (node (node (lf 87421577519247) (lf 6641602572536254922782) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980091061) (lf 15301656676) (lf 16980091061) (lf 16980091061)) (node (lf 999920078253801626) (lf 7969876227838769135638) (lf 999920078253801626) (lf 999920078253801626)) (lf 3408175))))) (node (node (node (node (node (lf 155659) (lf 3424565) (lf 155659) (lf 155659)) (node (lf 122608365592731) (lf 9297933719155262193694) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738356244527) (lf 138554572243056) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241869901) (lf 7969930271034297679894) (lf 6241869901) (lf 6241869901))) (node (node (lf 1138699) (lf 3473755) (lf 1138699) (lf 1138699)) (node (lf 7046766631) (lf 8043699245025388494892) (lf 7046766631) (lf 7046766631)) (node (lf 8412670170696942895236) (lf 8117459182130410602508) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930430971973) (lf 7969822190140798730272) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 10403111059) (lf 954857687928700972) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 116560312827956) (lf 16040583343) (lf 16040583343)) (node (lf 100344827939107644646129676) (lf 8191237152325639897102) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177901) (lf 6936804525309719674918) (lf 16175177901) (lf 16175177901))) (node (node (lf 8043618172539877081226) (lf 12482723847) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35737953542169) (lf 8043735284817523802176) (lf 35737953542169) (lf 35737953542169)) (node (lf 1080978823360118984) (lf 8191210134026410508308) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3260675) (lf 8191246185913173721150) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3473723) (lf 1335443) (lf 1335443)) (node (lf 10805829785) (lf 1134993975837900830) (lf 10805829785) (lf 10805829785)) (node (lf 864796144299262110) (lf 891816086956720188) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832804045) (lf 8117288053041151606810) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217707533) (lf 3539303) (lf 42334217707533) (lf 42334217707533)) (node (lf 3959791659) (lf 8855247898978539700270) (lf 3959791659) (lf 3959791659)) (node (lf 113263053914246) (lf 6936651389728249266190) (lf 113263053914246) (lf 113263053914246)) (node (lf 57731273252903) (lf 8560145022098342395936) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 84022336846697872777953286) (lf 837765197262700590) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174669969) (lf 927847081589604406) (lf 16174669969) (lf 16174669969)) (node (lf 8117504253868195217548) (lf 7010438369321756573716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194287) (lf 8560145025396877279270) (lf 16175194287) (lf 16175194287))) (node (node (lf 14832607393) (lf 1135019265344110668) (lf 14832607393) (lf 14832607393)) (node (lf 34638576115739) (lf 12885737536) (lf 34638576115739) (lf 34638576115739)) (node (lf 64327672045589) (lf 7674539171474529533974) (lf 64327672045589) (lf 64327672045589)) (node (lf 3293453) (lf 8191291226307494019142) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1171591) (lf 3342661) (lf 1171591) (lf 1171591)) (node (lf 55528894308389) (lf 113260301500446) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575609) (lf 7010438364923710062604) (lf 12953575609) (lf 12953575609)) (node (lf 14967062734) (lf 8117423161029972967450) (lf 14967062734) (lf 14967062734))) (node (node (lf 113811198713999) (lf 3424627) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538124849165) (lf 119858445107246) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399365) (lf 8117261024846317568014) (lf 14027399365) (lf 14027399365)) (node (lf 16175145129) (lf 8560262115688654241824) (lf 16175145129) (lf 16175145129))) (node (node (lf 5972959257) (lf 864790093427638324) (lf 5972959257) (lf 5972959257)) (node (lf 3557187603) (lf 1135039055815114806) (lf 3557187603) (lf 3557187603)) (node (lf 122609573945543) (lf 8191075026037589147668) (lf 122609573945543) (lf 122609573945543)) (node (lf 13651140117477859147826) (lf 8560145035292481929272) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 18144022421519) (lf 138547525812310) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026797) (lf 119860592590926) (lf 35738222026797) (lf 35738222026797)) (node (lf 52232775720983) (lf 6789140491931134230550) (lf 52232775720983) (lf 52232775720983)) (lf 3293463))) (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855876) (lf 810742494550982700) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042086981) (lf 8191102043237306908684) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241853521) (lf 7674584212968361459744) (lf 6241853521) (lf 6241853521))) (node (node (lf 9731956877) (lf 102263641554949) (lf 9731956877) (lf 9731956877)) (node (lf 103915460010125) (lf 8855274923874838855732) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198019) (lf 7305658328797149446158) (lf 13893198019) (lf 13893198019)) (node (lf 1663147) (lf 7674692301558441803812) (lf 1663147) (lf 1663147))) (node (node (lf 10404224882845061103626) (lf 138547525812278) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 101716973625493) (lf 8855464078357723643962) (lf 101716973625493) (lf 101716973625493)) (node (lf 8781650092566125265038) (lf 7305739396888977145876) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389566557) (lf 7674737350748855124028) (lf 8389566557) (lf 8389566557))) (node (node (lf 86441664369572614550798358) (lf 138547391594598) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685107381) (lf 14630469718) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357961290) (lf 7305757412386998288406) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3309861)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 122608365592719) (lf 9297942726354516951070) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738356146207) (lf 846759199962005526) (lf 35738356146207) (lf 35738356146207)) (node (lf 68725718605901) (lf 8117540252421261557782) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 1812062219) (lf 3408225) (lf 1812062219) (lf 1812062219)) (node (lf 11342766245) (lf 113261241024556) (lf 11342766245) (lf 11342766245)) (node (lf 47834058006599) (lf 8191345237617185357836) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076773038304280612) (lf 7231970441589584003104) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10182836929063844724740) (lf 94567060521004) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015105872015) (lf 9298140896832749518900) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793849541) (lf 8560181040999756775438) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980484301) (lf 8117396146029278461990) (lf 16980484301) (lf 16980484301))) (node (node (lf 14832378011) (lf 1135012667535654919) (lf 14832378011) (lf 14832378011)) (node (lf 11511056563710483300376) (lf 1026926274868330560) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1080978823360086160) (lf 8191246162823429537812) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3547567) (lf 8560226103384309628990) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106501) (lf 3277117) (lf 106501) (lf 106501)) (node (lf 12953329817) (lf 8412553054010376405022) (lf 12953329817) (lf 12953329817)) (node (lf 35738356260921) (lf 999902478013808700) (lf 35738356260921) (lf 35738356260921)) (node (lf 1826911) (lf 8191093043734633545754) (lf 1826911) (lf 1826911))) (node (node (lf 11610988683) (lf 3309929) (lf 11610988683) (lf 11610988683)) (node (lf 11745468587) (lf 11677384750) (lf 11745468587) (lf 11745468587)) (node (lf 5973286983) (lf 7969669057857863204878) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 8191237162221244547104) (lf 1908841) (lf 1908841))) (node (node (lf 83573018345606) (lf 95666437799982) (lf 83573018345606) (lf 83573018345606)) (node (lf 16174817453) (lf 1135012667535654966) (lf 16174817453) (lf 16174817453)) (node (lf 8707854109071898083468) (lf 7969669061156398088212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856913489) (lf 7969930279830390702118) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14832607373) (lf 13825515598) (lf 14832607373) (lf 14832607373)) (node (lf 94905178115550791936065562) (lf 8043735291414593568844) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 102762974726246480931749908) (lf 8559982887014198624278) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3260687) (lf 8191327260602071187536) (lf 3260687) (lf 3260687)))) (node (node (node (lf 139271) (lf 3260743) (lf 139271) (lf 139271)) (node (lf 88255274414891845003001860) (lf 116558836432926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953526433) (lf 6789122472035066576908) (lf 12953526433) (lf 12953526433)) (node (lf 14966964382) (lf 8191246166121964421146) (lf 14966964382) (lf 14966964382))) (node (node (lf 6420178585566483398790) (lf 3252619) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11611234469) (lf 131953073193006) (lf 11611234469) (lf 11611234469)) (node (lf 15638077641) (lf 6936696425724523053070) (lf 15638077641) (lf 15638077641)) (node (lf 892971) (lf 6789149506826970382372) (lf 892971) (lf 892971))) (node (node (lf 14563877015) (lf 1135006071070359604) (lf 14563877015) (lf 14563877015)) (node (lf 1482805) (lf 9298023806540972556346) (lf 1482805) (lf 1482805)) (node (lf 122609573945487) (lf 7231862348601457147924) (lf 122609573945487) (lf 122609573945487)) (node (lf 7852564565) (lf 7969930289725995352120) (lf 7852564565) (lf 7852564565))) (node (node (lf 52229017165839) (lf 119855693742170) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570860077) (lf 138552290541646) (lf 68723570860077) (lf 68723570860077)) (node (lf 12617996333166656897094) (lf 7010510428015306260502) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3244315))) (node (node (node (lf 1646727) (lf 3539285) (lf 1646727) (lf 1646727)) (node (lf 88858040197222780681601030) (lf 98967589650476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115943859833552900) (lf 7674674273965792755724) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6241787937) (lf 6789149504627947126816) (lf 6241787937) (lf 6241787937))) (node (node (lf 1187981) (lf 1134993976576671774) (lf 1187981) (lf 1187981)) (node (lf 1433647) (lf 7822284277342989189172) (lf 1433647) (lf 1433647)) (node (lf 14698504331) (lf 8191183109130111352846) (lf 14698504331) (lf 14698504331)) (node (lf 8389533805) (lf 7674701308757696561188) (lf 8389533805) (lf 8389533805))) (node (node (lf 10671579283) (lf 864793387331960839) (lf 10671579283) (lf 10671579283)) (node (lf 101167217803412) (lf 131953878499386) (lf 101167217803412) (lf 101167217803412)) (node (lf 62127843434573) (lf 8191183112428646236180) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980476124) (lf 8117504244514963456060) (lf 16980476124) (lf 16980476124))) (node (node (lf 122606352326811) (lf 1106022) (lf 122606352326811) (lf 122606352326811)) (node (lf 16980091067) (lf 16912449622) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825607806998102042) (lf 8191201127926667378710) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3260711)))) (node (node (node (node (lf 1597573) (lf 3178809) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843104910) (lf 7084360459103108497438) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 34638307647519) (lf 846764697520144416) (lf 34638307647519) (lf 34638307647519)) (node (lf 68725718556749) (lf 8560289131788860375062) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 13624254603) (lf 3391845) (lf 13624254603) (lf 13624254603)) (node (lf 1384613) (lf 9298140892434703007788) (lf 1384613) (lf 1384613)) (node (lf 98531217821732469624815622) (lf 6789068429939049660430) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307497435301) (lf 8191201133424225517600) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14295408787) (lf 11543085061) (lf 14295408787) (lf 14295408787)) (node (lf 11745468585) (lf 9298185932829023305780) (lf 11745468585) (lf 11745468585)) (node (lf 130306155323589) (lf 8191327224318187470862) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 7674692302657953431590) (lf 1957999) (lf 1957999))) (node (node (lf 12684845197) (lf 12886007872) (lf 12684845197) (lf 12684845197)) (node (lf 12416622761) (lf 8412697187890150195264) (lf 12416622761) (lf 12416622761)) (node (lf 6107619411) (lf 8191345242015231868948) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 7674737355146901635140) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1155205) (lf 3375425) (lf 1155205) (lf 1155205)) (node (lf 2617548835) (lf 7822284265248361283614) (lf 2617548835) (lf 2617548835)) (node (lf 4362592289) (lf 7674485122781442850828) (lf 4362592289) (lf 4362592289)) (node (lf 6376054863) (lf 7010591495007622332442) (lf 6376054863) (lf 6376054863))) (node (node (lf 7527046280383705464964) (lf 3441003) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452195) (lf 8412553062806469427246) (lf 11745452195) (lf 11745452195)) (node (lf 7047028805) (lf 5903651735997144842254) (lf 7047028805) (lf 7047028805)) (node (lf 13282160193960348811304) (lf 8191246169420499304480) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1677910037) (lf 95666437931054) (lf 1677910037) (lf 1677910037)) (node (lf 864786797510852752) (lf 14227767350) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 52232238784527) (lf 6789095454835348815892) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175194321) (lf 7010609525898806263864) (lf 16175194321) (lf 16175194321))) (node (node (lf 990895282853200012) (lf 116557158858836) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 105015911211163) (lf 9298140910026889052236) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311307415701) (lf 7010483406417541988374) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227925) (lf 8560280160873489334360) (lf 3227925) (lf 3227925)))) (node (node (node (lf 204805) (lf 3440973) (lf 204805) (lf 204805)) (node (lf 125905692565667) (lf 125354929586206) (lf 125905692565667) (lf 125905692565667)) (node (lf 97322144410151951708749891) (lf 7674566187574735667212) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 778333) (lf 8117540254620284813338) (lf 778333) (lf 778333))) (node (node (lf 7600842271574514024582) (lf 3375485) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 95119232770189) (lf 98961818304564) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 7969714093854136991758) (lf 5302231115) (lf 5302231115)) (node (lf 1007691) (lf 8560036937906308562980) (lf 1007691) (lf 1007691))) (node (node (lf 12416458905) (lf 12080701492) (lf 12416458905) (lf 12416458905)) (node (lf 33538930286629) (lf 113262180548666) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609439694991) (lf 8191093040436098662420) (lf 122609439694991) (lf 122609439694991)) (node (lf 1908921) (lf 8560280143281303289912) (lf 1908921) (lf 1908921))) (node (node (lf 52228882915351) (lf 14630469639) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723570810925) (lf 9298140914424935563348) (lf 68723570810925) (lf 68723570810925)) (node (lf 12691760790363645214744) (lf 8191102048734865047574) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3211553))) (node (node (node (lf 1646725) (lf 3490135) (lf 1646725) (lf 1646725)) (node (lf 783718705347707014) (lf 1135001672419295276) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 125907840311491) (lf 8191201122429109239820) (lf 125907840311491) (lf 125907840311491)) (node (lf 729121) (lf 7969741125347505913888) (lf 729121) (lf 729121))) (node (node (lf 1712273) (lf 783720902222528556) (lf 1712273) (lf 1712273)) (node (lf 11142328850567594852366) (lf 105565196386356) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 42336231399437) (lf 8191201123528620867598) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 7969876235535350530084) (lf 7315693645) (lf 7315693645))) (node (node (lf 12550627475) (lf 954865384510095418) (lf 12550627475) (lf 12550627475)) (node (lf 31339772698647) (lf 8043699256020504772672) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436448785) (lf 7969840197942238478356) (lf 5436448785) (lf 5436448785)) (node (lf 139104060407996) (lf 8560262131081817030716) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 105014166282383) (lf 16912523388) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472877) (lf 14630568026) (lf 139101174472877) (lf 139101174472877)) (node (lf 122610245001371) (lf 8117423158830949711894) (lf 122610245001371) (lf 122610245001371)) (lf 3440941)))) (node (node (node (node (lf 1597575) (lf 3309881) (lf 1597575) (lf 1597575)) (node (lf 4362346527) (lf 837756396002263070) (lf 4362346527) (lf 4362346527)) (node (lf 106115691307167) (lf 999890383385903142) (lf 106115691307167) (lf 106115691307167)) (node (lf 139103053766861) (lf 7010483408616565243930) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 11476885643) (lf 3539301) (lf 11476885643) (lf 11476885643)) (node (lf 1908905) (lf 11543560236) (lf 1908905) (lf 1908905)) (node (lf 927851487757353094) (lf 5682272792713718054926) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 127558718357668) (lf 7674701306558673305632) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 14295670933) (lf 810743599364210734) (lf 14295670933) (lf 14295670933)) (node (lf 12953444521) (lf 138550545711156) (lf 12953444521) (lf 12953444521)) (node (lf 130306155323533) (lf 6051207677487115059220) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927759) (lf 7674701309857208188966) (lf 7449927759) (lf 7449927759))) (node (node (lf 12684894357) (lf 1026932874152804428) (lf 12684894357) (lf 12684894357)) (node (lf 864792845361676440) (lf 1026926275002662976) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 51133264076869) (lf 6789095455934860443670) (lf 51133264076869) (lf 51133264076869)) (node (lf 3178765) (lf 8191291225207982391364) (lf 3178765) (lf 3178765)))) (node (node (node (lf 122887) (lf 3178821) (lf 122887) (lf 122887)) (node (lf 11476983971) (lf 105563719991326) (lf 11476983971) (lf 11476983971)) (node (lf 4362543137) (lf 7231790286609372577804) (lf 4362543137) (lf 4362543137)) (node (lf 52232909938719) (lf 8191201130125690634266) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 81604190059559036492267526) (lf 3285391) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12550758539) (lf 112161863598126) (lf 12550758539) (lf 12550758539)) (node (lf 13490512069) (lf 7010456380421731205134) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388457) (lf 8191291205416773091360) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2214797333) (lf 11678048302) (lf 2214797333) (lf 2214797333)) (node (lf 1080969475363504272) (lf 14630469686) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 100949364644899552838074382) (lf 6789122476433113088020) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175145169) (lf 8191201146618365050936) (lf 16175145169) (lf 16175145169))) (node (node (lf 18144022454295) (lf 14228168788) (lf 18144022454295) (lf 18144022454295)) (node (lf 103366643761306) (lf 131955086458956) (lf 103366643761306) (lf 103366643761306)) (node (lf 120960776315028) (lf 7969714098252183502870) (lf 120960776315028) (lf 120960776315028)) (lf 3162391))) (node (node (node (lf 335897) (lf 3440975) (lf 335897) (lf 335897)) (node (lf 6641602578041397330052) (lf 138549069316126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 111063963566275) (lf 8191093036038052151308) (lf 111063963566275) (lf 111063963566275)) (node (lf 6376071201) (lf 6789140497428692369440) (lf 6376071201) (lf 6376071201))) (node (node (lf 5435957263) (lf 3473789) (lf 5435957263) (lf 5435957263)) (node (lf 15906218149) (lf 1135006070465806388) (lf 15906218149) (lf 15906218149)) (node (lf 13893214411) (lf 6789140487533087719438) (lf 13893214411) (lf 13893214411)) (node (lf 1941707) (lf 7674674287159932289060) (lf 1941707) (lf 1941707))) (node (node (lf 1269787) (lf 125353251864630) (lf 1269787) (lf 1269787)) (node (lf 33538661720085) (lf 12482953274) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092566125297862) (lf 8191102047635353419796) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1024123) (lf 8117423179721670639676) (lf 1024123) (lf 1024123))) (node (node (lf 34636696838159) (lf 1080989262411497479) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115557187757) (lf 14227914836) (lf 106115557187757) (lf 106115557187757)) (node (lf 1794139) (lf 8117396137233185439766) (lf 1794139) (lf 1794139)) (lf 3178789))) (node (node (node (lf 1384601) (lf 3293529) (lf 1384601) (lf 1384601)) (node (lf 95668720124038) (lf 9297996777246626889772) (lf 95668720124038) (lf 95668720124038)) (node (lf 125908377215173) (lf 8560145011103226118156) (lf 125908377215173) (lf 125908377215173)) (node (lf 843875) (lf 6936804522011184791584) (lf 843875) (lf 843875))) (node (node (lf 5570207763) (lf 94567060127788) (lf 5570207763) (lf 5570207763)) (node (lf 12819226791) (lf 113261777895476) (lf 12819226791) (lf 12819226791)) (node (lf 51132727140365) (lf 8191210130727875624974) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315497005) (lf 8117540260117842952228) (lf 7315497005) (lf 7315497005))) (node (node (lf 14698373275) (lf 1135009369000722439) (lf 14698373275) (lf 14698373275)) (node (lf 11437260579116744491030) (lf 8412643144694621651008) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 132505178595529) (lf 7305766418486741418004) (lf 132505178595529) (lf 132505178595529)) (node (lf 925761) (lf 8117450202418946539582) (lf 925761) (lf 925761))) (node (node (lf 105014032031895) (lf 774706000950558750) (lf 105014032031895) (lf 105014032031895)) (node (lf 16980091053) (lf 131956697071716) (lf 16980091053) (lf 16980091053)) (node (lf 120960977551514) (lf 8117450180428713984022) (lf 120960977551514) (lf 120960977551514)) (lf 3440943))))))
set_option maxRecDepth 524288 in
private def p32014 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x235c880876d125a180c2e1510793ee43cc87f89592206092437e84030ebe0a944c291071fa9406e285901aa20b09b43554959865e23e44a183d71201250687f910512821bf4201875f007a436c4ac895f12420aa47ea8249220f208447290fc8f231e444105105865e23f2881c32f123143fe877832f007a436c4b490ff12320f5c4aa50ff80ce01d400a8277123200ec49d895513c627b412490fea2031d2437a867d0ebe225440288d70d220d942d2876ca1ff09b41f08ed0a1fb1fd416450f3a1e6265276cced91b920ddc76850fb90121fe646087f8a1f3136c7e650f784922462785c7cb02cd229e4f6840b06860e0c33e872104da3c2c1bd86af102a1aac41d88a69fab0aa47ea50f585a21ba27b1c77d13293d667ac8f6290c323044304f598d163d62879c77d13ed226e124889aa1e31d8c1548411075143be01c803b21b143b601c803b07ce0dc244dc6f90cfa1d441e8834307061a3c1b0889b11822022875c2b907ce0ee2874c2a7078e3ff2873c6270b85439616490e3913223443fb50e19d3e19cc7504ff19fe21d1a86fc35d06be1102789c3eb05d93c2e01d803d1d9e3c4c3458f0aa1bb18742e15037a06e140a451c8a311a2217a86dc6bb0d3143661ca836ea1af230444d4797919e1e5c03250d59132234446e50d3829a021285dc87b0f7f234c3df4a7b82ae42ea462c8db118a1d1a47dc3cd079e23ea535cae314f60f345354ae3879e0f5c57147b591aa1ed2868ca6f079a2a02867c065015242fc3ca50cd81f604a25ebc6310c662f125dbcbe70c6e2f1a5d8cbb70c0a181c5d84bb7976e18445eb47a1829e04b20b5c16b0f41432e2518568a1932d2c2028baaa18f2b442038baa9023234440850c58ea2231e46888c70e8d430e3ea87a991a61ea2860c411169542fe46a87a0a17b056485dc0f3010942e61e5891491f30f3c1e688f8a16f03d404250b58efa2e8a859c823101d1f8e46787e2a163278c4f28084a15f03b404250ad82b60212855c335066602121d6c2a7079e0eb2854c6290eed429e158802ca14b11642dd50a382e642861f58fd0a13f06340cd8ea2905720ac41d888aa13b18a43b748b581e608ca439c8d110e515be38d856f0db622d429d48639126218a84dc0f70109426641d882a914b230445250978ec60d2420983a8a07f163446b4ffd8ec6101481f4fcb8ec610240b08fcb07561b647fe50958b2e18c42f350938ec6058431a85eaa12303dc2c8808306813f2e2048fcaa08b19fc822508f81d60342846c12506fd1aa624886a8a1171c0c3b850898af6158a843c4df0a4942162658084a107138c30c85fea10341f41df507f8faa1f2e46987ca8fb71f6c3ccc79900c941f637385fea0f71f6440dc8cf103522d645a88db10b9207e446881ea0f3165c2e847918f221fd283bc7050e8122e645c86da91b31c1c274905e8f171e2c46c50758572106c1de507385721ba2838c0cd0ac922064728880a0df1c943a0506d8c521dca835c3ef20d31c3c833c62b0ee941963929018a0c7041c09950618baa1742062c0c5066d0cf614f833686730cf403d8338a0bf1c94374505d89d6139c01646ad8cfe1ab2459c4df20a922263c888b30db51ff636d82f5116a236c3fe478d8f1a222282dc0b505d9220e46d8882a0b31394270802c90b3230442c5057851a0a2c76d50558e264062829c5950c16179a828c70b0dd1413e384869aa09b1c3480c480387c20ee23c7c78f1005412e3ff904991a2228a823c2a505e93f3e7e786daa08b12443564875914a230443a504381de0cfa820c6db110e230445c503f86920ea281ec5930b9d40ee30d876ea073179c28290379102239442a50359102239446b503391822002818c103024140be1c68065103a1e6645f8798a05b1164250502b807a025c28880b6a053012c14882ff04ed05b63da816b91aa1f5a003c16d000e05aa813c0e104494096000800302cd408e26085490b153b0625e84b91d81408601c81530109403e262900ea03f08ec130501d809a117426f849ea037150c2c44eb980960abc15882789d631c2c38286c89d533aa475c84ab1d613aa625884b71d51154e2a9901b094a128c2a384590a49406e25f84c10a49154e2a98fc2a0330acc374501782b6134480a500f8096403a80ac04b05260212809c5f70dd1404627186e8a01f09ec01584a2a01b13042a3858ea01701342628084a013112c1708340a00f0dc41cf47e191aa1f82802c28f009608ec13d500385fe4006025829104f9212646988489fff1d7c41088290f221e3446b88890bd217ac3a186cd0ed93ff63a285ec9ff70acc1768199077d3fe638487709fef0e6c1ce80849feb133c0424ff39fe61db446b87911042230c1d486d50e8d3fce36586cf0e8e0ea47f8c8c711a220927f7c0790bb93fb642d86db0f1a22ea7f5c7290ad1163647288208b0f161c03e858c9fa719f43a886f91fa53fa61f1841d0ee21b841dc4fe791021654233879110ca16a27f2c71107fe1dc27f1c4e30bfd3f863bb8fdf8dbe17fa7eec39506d93f6e0b083b09fb311dc0164fd789021a82411c8db10453f561a283a89fa709243484fd185660ef27e7c8db11693f363b085950c1a179a7e5c76102c20eb27e4c3951f8f047c1b64fc58c2216a27e1c45d094d3f0630d85f89f7f18dc26b84910a753ef603c807f0681) (ReplayFast.packedGroup 6 0xa9c1a283aea3071c441ff8776a3031ca4374517f876a10928bec4e30c4217fa8bdc3bf22f30ae4214517787c2057c83a517585660ee28b9c41b228945c638980b50a5545be3a988c6a2db0f8483a516b823e17728b4c17f2101459e0bf83e12101459637b85d50e9e164c308916388ce16a4281885910d521de43b88b6a2c311a441a8064a2bf1c243b7515d919e158a23ec70b08fa1a628adc3f922b3188c3b951578f1a22da8aac4671fb5454e04c80cea2a30acc1df514f87ce0efa8a6c3ef0ee5452e14e839e8b9f173c8a4c8731109451e1438796a28b0ae41dc5143a27a17aa8a0c3fd073d3b1e04c80d69cef39dc3538ec69f7f1bdc7df4fdb8c163f6c456513f84ba0daa89ed0350ed944ee37e876c8c33186424085ba9f8b119c2ea85930e9e3f1289cc7090d3144de3c187aaa26b0264847513381320342898c323063e0212897c709213944b630384d9117544ae30c85f8a253165c3039094a24f0fe43b951258d1a448e2d4886d11394486311876ea23f0fe47fc511d8e16120434c461f8e1e187c3b748c98ada232288dc0ed01a9416e26d905b1f99446643088868c4b1c3c312876ea22b1c3c866c62b0edd432e2cb860f212b13642f3505b910e218429e5053852e099a823c29f0d9140e62ca900989b6179a7f9c32d065202127edc5a910d222127eac10702593efe233868c95c71bd43b64a7b85520ec242fc85f10e6173a472c0eb01a9236e15288988ac31b8c2b048d588b2128a456c4d9115915be26b856e91a71d8481c48d18ebe3fca467c0472229233600c90ca8aa701342a948cb8ec63f6a464c71f1f7d230e1ea8ae291831d8c7ea48bf8082433245ec29d14f50eb63b183ac91771d8484a48b98e3a411a458c71320b522b63b09052912f03bc804468d8cfa1a32087c031021d0936019824c849f00cc127424b8066092a237c03508dd11ae01a846a88d300d4234446d806a11b2054c02f015102ae01780aa815b00bc0564129808204a2093c041024d02fe01f80be818300fc06040c3807e030a138c04304e109ce021827284df010c13741138062044a238c03508e10946019825084eb010c13a41118062044224ac0450929125e022849689270114249449b808a126a24cc04509311aae33f86aa90cf236c433489391b6225a3eec8e50fb9115e47284568473239411c480d91ca2032007c8bf001d1fbe45f87ee8fcb22fc3f247a5917e1e92427c8bf11591ebe45f87ae909b22fc4274785919e1e12421c8cf10851f0e46787c28f6f233c3db483b919e213240ac83b1029202e41d880a8ff720ec3fd4877912621da436c89310d9216e449885a8fa7224c3e94899918222e2403c8d1100d21a64688868908f234444c4835906a211a457c8351161214e41a8852911b22344574831911a20c23f8c88d0fe11f9e44687e68f0723543c1484191aa21023e6c8d50f991e0646987808fd7234c3f54747919a1d1a45bc8cb0e8d20f646487468fbb230c3a346db917a1b6a3cec8bb0db51e6e45b86da88af20f422b42398fba08e2032c79d00c91e563cd80648f271e5403247878f260192007c787001d1e263c4800e8f0b1e1400747838f06003a88bc4670dee1d3c28380a505da090c34843a98ec60ea21d8c76307610eae3b183aa875f1d8c1d7476d8ebe1db22f5c7610bd517be3b085ee8bcf1d842f345e98ec217a22f6c7610bd91a3e33e868e8d2319f4348445d809a1172250c04d0941442e023910a8f4301243d0508f808e423a86cc57b21b140c601c9030a05b013481650638092418a80fc28f203d403e14a900e84f3012c13c427b809609ea13fc04b04fd128e02684a2894f0134253449f809a127a252c04d09493f0e0268fc284fb012c13e426180760982069c04701a5035e02380d6825f01240974133809204ca098c0490261035602380d4819f011c06740d1808e034205bc037016d048601c8120825b0124096425f8076097a133c03b04cd098e01d826284cb00ec1324485807a1212241c03d0905122601e8488890f00f4243448b807a122a886c04722192d8e3af8b62a20f1d7c88350db8e02436a3c0c781001d4456067809b22270274374511180ca043c3da87949edb3db474886731d253db633c86771ed9443e014802109e13b760dd81b5012602da44dc3831136092476e86a71d9d44360768545221512862a0845d88ba1282885c09d01a12d8e3b0876316c5442637c82490591441e3b08bfaa20b135c2b6853ca2073eec781868b1f4139ae756868b1cd5432e01284eb219543fe27580c9014543ce26184c908bd436639284df0ac938867368d4706ba3a224f6ccd31b72074c71049db9c4e37040e98cd892b31c94362857f0e8125361ca836880cf43cc192806692870c7448c48038572106c4014067a1e600e401d90d900cd247e2088968904323f447a8411120109de33f87212209019e4aa803d21b6278c4fb90f321fe20848818067002a01d44b482771276247c124803b1da6250613689ec923f10444c2482193ee43cc87f89590ebe100c4a08821123e250c4a682a90692441c1d4482193ee43cc87f89591282100c3af803d21b6440c410893312f6276c1528fd5220f09b43908801904e230440082f4904327dc87990ff12b2250488186fd06861d34201875f007200f41249107124a0a9c1d4882111ca)) (q (ReplayFast.packedGroup 6 0x143404b80b6a63f03f41ae810ea63b01e4040858f0e0a1622981c28526054c6e02184b10d4e1e543f88272a63300ac01384870102048298bc1070f414c5625284a700fa00940694fef80fa3fba989c283046e093a921c13701f6075c92153118e0a14b2987c09b05fa034a7fac0f71fe94c3618082790046034a985c4c70a2a16e424148a1811e02fa449c68f112622823d6c0dd0f594c261ac8141021d4c1e09b930581f6049a981c37307111e963d2882ea603133493652ff86be47ea97ec7b902214bee07392f98122033a97bc03b006e0bb297ac08b01514bce0fc8314a5e31edc41652ef81d60c1419f52ed8122034a3e2c7c502514bae06d8798a5d31f543df8126a5cf04e409452e58db217b2892c6f708ce4492971c4c709094b8626380f10a321642935c0f124d54b7e0788588a5bb1b143a052db8ea21a2c1b052d9810201fc36443ab911642641d552d7899e1cfc96ac0f70b1d4b4e0be817900594b460a7812ea59f11642435031829240c2966c23b04bd4b2e15e83b8a5931a8414d8698a58f1c4c17652c581de03dc29452c382fe188484052c18e7a1cdc37452bf877e1b9c30052bd824a384a952c46725494aee27185f8a5730a6413352b7804e098a95ac7af0fa10fa638183e90ee146e6865860f2371465e12491968d5319fc35452b383be333a958c7310a754abe1a187dca55b04946e152ab829a04c2954c297066d465e90f8343232d4a9e86b8886a54b1a3428192a390b62272950c29b04cd4a7e430853aa53b0a9c1d4529b8902436a94cc4e309da121294bc47508bd4a560ac929381ea08ca948c11506d94a3e38585250a5a1a6407886c30d820212946c61d232146de38691b6a5170d7412551d589be1ca48ea47b190a61ec2297c6dd0dc614a2293c52f0dbe149a291c5230a261ba2944c2bd077d4a1e40f87baa50b1a9c1385283804600ac24280b704ae4a06386869aa4ff0004055527d8d4e09c424c88530fe549ee01780e30f0d49e691f8792a4ef133c2c892758e721ccc374527386ce04822b3c8530f9115862b08566a4e301140208e04a4df101c2058b22a4a7494c3ef526d81ee1642935c51d0b2149a692c8590a3e701fc8f952678c3a49960ba85faa257138c89552638c4e16fa8eac71323a9498641a87bca4bf020c03d858ea4bb12c43cb525b81060cfa92cc50d0a3e1ba292bc05900b6207c1c552558a96034a929c7eb04e14946073921ca49f1a54243524d81f60442925c28f04f149262a584a4a48f03f408852458a8e127a921c8bf24831f0491fc7b5022148f6139923b8fd61f7a91cc7e70f7548de1bb823704e548ae044922aa46b42fc3d552338dd20b5c34d5231821e481c094522f80f21622915c0c124561eaa916c10102d204a43e187cea45742fc05552298122039c068522789d219143005225852e098a911c11f06da48861b8829904c1487e1a1838306c11eb60e38139242a04043d687c30251421601e908495d32bd454183cb169d29b657483c714d929fe1e883c514fd487604880b6a437108c066842497ab184c3048bd4a4333fc446052178202049a90ac08f0181353e01880350066353a909c157046548463ca888d0d71235625f88d4a3f708dc1254a6b85ba0982534c30501d60cda461ca6b11860f241e98a68a3cb0bfc8c9486790ce479431191e690cf47942f983e1169241d4310861d0c46180c6038be1177e2b3c3a586fb082e484458e834317da47ec2c985d5024a21c443c88670f1620542d6876d06b20df2908d1e50c46301c30e8be10e960f845a4860317da47ec2c985d510e2219c2d6810b1fb945e61df91790775479e8f38ba8a41f164c2d6520d829604c2905c0e901a9482608792078f6a1f02902c1d319a1480e1f4877124031b841df51ef881a47ba8ffc343236147f61ae8c4ea3771d2c8dd51fb97c2467c5f6513b8e9644ea8fcc6f7239947de3d287b8a3eb0d141e283aaa3e701e419f51f189b2141a85dd0bb0bad47be09291ee87db1c441f68770a3df0e0c1a1837ca3db103c15282f6a3970ae48e59144a3d70acc8f4c3eb0771479e3be8c06a3cb06f432551e38e221dc28f0c6730a05477e12184610d410fde38883f70ee12c563a98b151605477612487510d1d2c563a78b14a3b70f3446043df87be45d21f9c3f30ee1476620a82a91195475e367876ca3ab0abc37451d382c20eba8e8c24906c12a2637d8a88a39f16542f451cd88ce1a4212ec25d06e145ee1f3917b07ce0eea8e5c19b07814726092821f03cd471e26c9092a38b0f847e451c38da6179a8d9c74d0dfa46ca8e0c86710e146fe1e0819b077146f61a1874d236146ee37d876ca33b0d248ce51b98df644f28dbc25d0d3546d613682f495131bf454451b387ae1db28d8c67f118d46be2098b6e91b71c8c46d51ad823e17028a4d149225946ae15f83bca29345242e851a988260d240b083b10db2424a8d3c2a7079e425a17bc0bd0e460bda8d2c1bf038637d28d1c0e50fb71f6c112508d869242328d0c8770ba1467e09290618b2641828cec34315cd41e609290788a7b136c05e87230a79466e1a483aa9fff3ffc1d55199829e04c28cbc80b0e8d465626f8648a3270a4c13e5191823e16fa8c7c0790b2145461f59150a31b38440e38d1685d30ba4374518b829604b28c4c70d0d41461e2719170a30b) (ReplayFast.packedGroup 6 0x2bc0db4cdd9d9a33740f08dc4a7c30ac49f054378dbe1b9c1765435816602c4067543389be14aa55ccab91462101c50754318052061aa17ca31078e281a55cc409081e2ae2638cf5109fa31c2808c705202150563059414a85b01fc03c8336a85703bc05b54298dfe2262a13c29d066d36e612a82ec99a7334c0f08db8a84b36fc0f08cd6a847333c6da81e11d2d508622d84f0a83f33646e081e11d915076a0e8def039e329aa0ec1cb038e33da677ccef1d1236cc0f08ccc99df33bc6f081cf1949325668e8d4703c23252621cc5b1866078462143e587ca45d2a0dc5950c82136c2f7452185720ef2288c5110a421ba29ddc67f04da4eeaa0ac74f08ce5054a0cc5952831445e86b8859222d506626c85eca82f1f7444a5415a54e1a42a09c6dd0dc61492a08c4c9090d503e0dd80ef1db94fe667a8e95038e37b27ecc70b0d323f6434d53f5a7ea4fe4241540d88b6120aa05c421228950265a5840b15a1501e0aa8120a80b0a5c9fb54038d6230128aec6e50dce4572a00c5950bd94ffe024804704314ff607b8340a7f7423c18a53f9a7ea020c265825f0d354fde07583409fb309647ec53f58d424b2412f50718e5241c29f9c2b908420f02409c2a9069209b41bd82f52066204a9f8cb370826293a9f7cb5b080a2cda081c10302594fb6098814906d94fae37a87490d1d4fa69f392d30bf54f9e27685f8a7cb138c05a93e38e2614b29f0c25504814f7e214842327bb05cc8a853dba512454413053d5878a1bb49ea879125394f661e893d7854a44229eac24927a70a9c16452c7855e1c1c37450658e0e13a48325225a44a4b1a8a1c4d90c1e450a9e8c1750c01224e37686b1112609de3588276a53b0d141e5929ca66b04e499a526981e249a234ac4cd0d29119609f846490fb050c43e531b850e4c6a93ec4b124f915be378856e91a7136446953a781b64e9a9b2c0df26c93f6e2ca8fdaa2ab1d3c8aa53b9895e4ee2859c04921654c7e0a0931ea65f037c997532d896e4cb2991c13d26454bfe14192fea61b03ac98653cf827e0442915c0db24554a161439284a5170a249454b158b3a2c52433c62f10cd115e340845684731a0c11c53bf81de4efa9cbc4c7272d419e1fe9066a43b039c90e532789d24c9a8fdc28323f549ce0a992728d531c7c3544a6b852e29aa544c6ef151122fe09b88be912f0a7444b530f81d64c3a967c4bf259d4bb607392ec89431304250502d897e40b280fc03b203d4f3639480cd062933be0e381cb19dd4f2e82c8177077d429e05a84e30bfe14b4374817902fa11dc853453d8c8214f29e4c229044e02129e3c4e30c4217f29e2c82b075d4f0e1fc908aa15b0a7485653c1890a009405b53bf852e0b741a053bd852e097a9ddc8c5101e0dea9d2c4c127494ee62e2853309254ede041807d05ba29ac01180b6a76b1a6413053b3810601f419b872706814ec6143868b275f08dc12653ad810601f439493ab8e4a0cfa889c0eb01a64c3c889539f81da153c1029132a72b1ca42b14005806a210c3cb800508d137c607591529bcb4e546f284b71be212d49cf53a9a17e4daa9d3c50124554e962a384a4a747007c24353a1803e1212842c15901ea42129cad3951bce12c46f884af273f1d546f5536d81da034a7fac0f126d9028614f8ff4813f028404f86e8a73b03dc14f873f06754e6e07a8590a733142428b86e8a72f145c34b8484a72b116425484a2a72703dc2c4524b8476492a985c45926154e460768588a71f1c9426f938d8e0a1ba285bc6fb09b2183c28150b3829642da1bfc34906fe42cc1d4538b8e0a137c86c9389a64a4e1e07588cea70b135c2814bc794a2291c31e8a548c87190c5e2864117cd190e321863f178d4e0e1fc906ca7031c243bb537f87ba3f729bec25704814dee0749132a6f31c1414f873f210a14929bbc5ff03de17e2920c0fb24814dd60f681fb0bf94cee25984550a664cea926c13724994dce241935308b6157a9b8c59d0bb94dbe380869aa6db146405b536b81124daa7ebc70b1fad4dae06d80aa85af0b5c3745369846e09ba3ccc03509661e629b3c4c301094cbe047932ea6cb076499753638ab207e491453618e5a161a9afc54f01da03429aed287071d4d6e1ae838ea6b3145424144658112017485f87b50156119408853578996121a974c4c5094548fe974822490fb175c91f887ca6ab043c0b68224a6a7116425f8482a6a314642c4534f82b24d3626485dca69707d40985349811602aa9a3c2a101094d1630e85fea60b049c1c6881f0f8d490609b924126094d0e3188168a6831b7c2b441e983d23f5299fc08901b6030283dc22520f60e3299ec4c3093d4cee2e68492a0170a6c805525d820604ba478c8f311e2021200dc04524b9004e009801b01090046008801901094ce61009316a66f14040555335808206fc3ed5333899a03d42c452e788b61212922c4cd248949de0e592e68d2b03c428c8695004a116c05b82d724ed4cc609f9246a59b025404b86e88d2b1a54242524f8996493a147c28f25994cbe29a80c0a42b074c90a5279806249e2996c4550d4e1252995c20322a5487628f921ca65315142a886e8976311a4420884a91830f1420388c0975f4ca45d886130c2a2eba994c60917614c9e32285f88ab715542ad86e8a64b0bf418486e8a6471724094532181e2))) (q (q (ReplayFast.packedGroup 6 0x43642af9435259e520aab6c6112acb164cab2556b82ea45f2ab4c59508ce182c2d74f599eb23b8aab3c6210a4955962ea85a8aac71f9440e54a38dda181423384d9115a15d481b51a18b2617548d05455a94651528d0c763069204948d055618c2e3efc86a876caabf03f49aac13f26a955762338fbf0e6242daaadc4e90c01556639d86e8aaaf0f741dd4f0b9e161ecaaaac70520e5554ea1688b4a0b702f482d55518ada135c8b251e1915a221c42c84d908ce1bdc8f09154aa9f22b495391f8a153130c2514fc18c3a17ec7e081930dbe42a2aa6c47527c9552e2a686e8aa9316ec0d085c0aa8f00840965545823a16f29a3c4cf268d550e2b686370a6213cc2ce85d50c223ed47d895419fde3f32a9fc175244d54f60ba9082aa770adca1e553782b2021426184cd0ac14eae2af8563019a192a8a0c291047e0be413c40bf811202fa21bc21d27564ffc2168437087e3d1421e8f61053a1df433b86791f263e340ad84cd01ee02148a089f6a75710dc21f8f45053a087c33b86792a6e3e4c7c684cd01ee23c29c3c0eb270e4eac06a55398e061dbaa9bc437087e3d140ad95358cee3e4a8cbc3d1232d54ce26f857b0a4954c63b0912d0b2e455aa97c12103611f4600787d102cd54b638982b307d622c405a848104ae4f2c296552b823e0dc2a61d1b307ae0924a6188dca8d747aca359150aa530f9c7e3518185724602a93c5970c7a4022a92c4610216170aa91c63d237154861fe906caa3f136444c551d879a0f2457b551b90b242da929c28324a547363a791cca8c712dca315365811e4d928c3c621230d47e63a791f8a8f31074a3c54838e0a520a7dfc74f1f7d477637c91dc84bb0fec08f825caa3318a48c15517a91e03ac10c53858dee4e121bdc34906f643c2a8ad1b10f35544e1978edcaa231ffc17a550f825e00840694a1188262842a86c28104e1234630b88d09f9b13342c446cb8b2a18348e1876d0d961b3446388851f991c3e1538a6e87e71c3c1f953798e0a4de43a0550b8af6157a468c3cf11a1469e37e91a6aa130fe4834550787962a8aa82c23f04fd540e17f948aaa03220c45d54ff8c262dea350c7090d414e162339384a9fb03347f54fed89ae3fb29c2c56d270953ee3088bc0a9f3104455554f7904a0ebaa7ac88128ed412e209904aa1e30d2487854f3a0d22bf2a78c175042548c607d9230a9df0aa41d454ed82ea5232a75c31d084553a622c8484a5e707ec97954e78e4a158a543c6090c2a2a1aa72c61d0bf5538e1158175036953863f088aaa9bf12142e154dd8dc614b2a6dc4c90b855366928942b09d61592929c23724a6093aa6bc703213953567f88826a0ef1c9483b54d3859e0b7c37454d1820a501aa67c3250855511633e8467288953360a4812ea9970acc19b54c989d217e2a63c2a9207d531626a879aa7171c949c5504b86921d840b086d520960ec281fd03f0751469e1e791a7207f40fc3b654c3900e0d82a46c6212919410633f87212081530614e9020a97f01e419d4185830a0eea8ebc049008e08421bdc26d104a20441bd477587f21dd28e1c8dd11ae231c44091c2a0ef15ec83b478b90461e2c8eb83a8a94f133c2c452e58552529a1d8d2e5076150a61f7817307793fc63b182a709ae50a2465c6d90da63fc446546d588260d240b086d4a97b438c88454bb868a0d92a5cd2cf0a4945661f791588eef0ff43bb54b78c46457aa5ac70329551dd63818774a96702e418a54b18b1a2252a57c623295b0ff43b954ab87fa1dc2a54c1cf19e1529e39184d7111152961249100875b0f3c1d6913aa947221ca2cc4db28b14aee31092baa9431c0434c549f82fa13bc300547987c251e29f2c62127c952762c691d2a61b0a44986549b81d20342a4cc2910675525e0bf9150a92b1b9c27684ef25ee00b21d6d03f0759524e2fc819b0c0146d615291b48207052408147fd8cfe1c8413687fca92309b4356548f8432085404c80d2a0e71c9c83952c78e4e4b1aa46c0b5036d522e1488336a4b701f492d50678e1e419aa44c3e72585521e0ba93c6a8671c142bd9432905720ac8e7548599fa37dc0e38ea2a90715eca40c4df0a5140662bd84df22e109561fd82b3203222c412a93caa8e7119ca39520981f604dc904547fa86e14b2a3ec159046551de3029476a8f713242454fed9fda4e12350c03d00761a82a3cc173077551de3199038a2ab16548aa547589c614aaa39c8dd10d216a2a38c10b06c551be33f871f09b62262a36d251036151ae0b98428a8d3185c3068bb891a30d243a588d0a8cf1d2c3af94658b2646c22fec4e90bf923462c988d0a8c71a2c23554618c1a473aa00c60d2801517e75183b51d29517639485648d271a4c38a545b857210841de54598e462262a2ac60d28a9515e0418278a8ab190481c450589b2141245cc26d1171514e386869c945f46dc517545181fa043a904d209024d513e01880350b5d513641591f4a89702940d854498ec60d247f890e88e5f119c3a7867d09b2182c37890d710b222647df872f0a05511e12a836aa88b16a4a21c86d116d510633f871f113147c630591f0a87f1b641d7543d8e5213a43744c6f890e149a635cc6f09f631aa9e2d3c52831412e41285ed0da6231a355c2f520961aaa36ac763110a222c46390990daa0ec2a1dc4c9090550663059418a873) (ReplayFast.packedGroup 6 0x1b8c18a44c5a56e0482063c043007e375c65980c728ae4c342628705122303aca4c44c5818e49c426287011f86244470580431bae4c3406384c50e02407c6e592f9189613f44d0868b0e76385a488c0c70e7a131601f8cb324e2131470580ed2ca9131697c8c4b24e2244470b8eb91346595c2624911a61a515c01f8cb30086375c14a80eb06751316262930d25f2312c06392711222268c27e84ff1c02384c22c84830d2e16cc6e58e11058e19d46f781a71b85131698692f91896010c6eb9271203e13146e58e171d72277c4d1868b2cae53a4700530da5f2312c06380431bae49c438987070e1a131470b930d2cae3ae44d1530d818e1c343838713007e32cc93894e91c024c3470580ed2ca54c3693880431bae031c383870d098a385c38992f918963ae427e89a2a5f3031c0218dd724e24be438982eb0e0e1c346e584c51c2e3ae498689de898b0a5426286c8a5f349c401f8cb328ae4bb42a58e0b01ce4be406386e10dba010c6eb92510a46384c3378dc304564deab2bc4c1097e382c27e8e00a8af00fc65980430602375a986c68b1f87380422ec4bf29d1031e01f8cb30086375c9388fc300fa4c341858311018e1174374530d9f8601ec021827d1bad3f0e93880431bae3f0c01f8cb3261a54142ad530d81a600940119457093d3f0e01f8cb30086375c938830b0622156c3748fc324e13ae6396803f1966010c6eb927101d60a44180833b2cae3ae498656578e5a010c6eb803f19660c0414880eb067649c438987311c16595626096538a96162a986c55b26194bae017803f25d54c7e9459239a4724c7ab28cabd08122aea3ccc0df0f3148fe0df8139247d4a9637b92a4ac9f112445a564d80ba016cb25c88d0d6959261048305019d591e08b85c2a3ef47dc9a4532b81d64caa0b5c16b015959161509020a46304dc91856438bc6173491653a9879e1db25fac5930b5d07a60a581e897bb4ea43eb4bd597aa2f743028bf4a4bb052492e563582760ddcb1a9641871a1fbe3f7881cac7f1f6440d935b82820a249ad532b860a4caab1cc0fd2c7158f60f88232ac7707f48a9556380860a1c3c9438b8716558c125511181f64442b1cc13f021d58de16391faac6b0a141bb826e95371d443a68a9aac6709245405631808e012c18a562f881a1014519562d8ef22d2ab15c6ef0dea2ffa7ffc1610c6a18247ff5629854e40faafccaf72bf22e8aa83d0d116e2541c58f48138e4210444095627959e58963bc8ad0ac470204041839eac43081c18a55f792da27bc136893ea3cf479cae995f6ac3f0a749fe55618e9e5582b0ed5dd17c557b65ff95ed163953e6a7c8aeaac37081c1df561997be09b459b561796a2104459855d38efa574ab0ac7fb059952c68ee94b12539434686883d7079e2baaab0c6f52ac1584e1248956ac2301d40388336ac1f2a8c5b883c71755583603d807f046557ae0a595eaac1706b42dd560981e657aab03c6130c2a2ecab02c77d132d580e3038bfaa807500c600560184922a8aaffc6090c2a2ee2afec345079a0d82afdc985123225541e395e8abf3092454255f78ef22eaaafac18f077d57ce3188b9cabe318c45f955ef852e0982af6c249154157ae0f98232abd30d143a882a70492442487d8360abcf134436455e586b20d7477555e3899a163aaf0c77f1509577eaef86790cee3eb2aefcec30ce63af2aeecb8d0ef62f82aedc0e12bb304fc11255d781e6509a857c4cd215d57563bf8bfeaba71dfc60355d18ef627c2ae7c77f1541573646488a30d51572e36286c701094d0636e9340ab933ec468c85351f554226392804d008e137c84450cd8e0a4332838c7250dbe150c3a040c5a0e20312ae3c4c3099a157aae2cecd0d4e3ada805c03b201544de26192d10052127a52dd137018128ee51d877d14b5570e99288ceab8317cc32555bf8982408c2c585410dd156f61bb8272a6cf01349b355bb89be1464adcc4590ac556de1f092c2a70b18449c255b58e9e1844a2255b383fe4c5aa59c26929651e46460879127b156c631381ba90031c8440055af853a0cea846c413211946ae0679153235556b60e08cfeab570a5c19d545d89be5172ad4c3450e9a40faad3c12506fd45be2ca916e8a0b1bec3078504ab4b237c86b91dcab471bdc3a4860f0ed9200620890f104da2002149d24b04f20a4c1b555a1857a0f02acfc1c119d9567669281c71931566e2709554ab3333c474681c71bc5565e67681c71bb1565615287fca08b1c7c8225593a38646caac8c17322d9428e20e90a2a5634a249114fcf82ea17fa42ec71f092219fc3cd8fcf2092217495886a8ab1f05cc8a75221a5220454910550b89be542a91ec237247a47eaac6c16123a61d142f4547f8e2651fa2f7c59702c217ba17bc63b082a058426d82f7104e221cac642f7882a0aa481982f6ab1b17bc3a28a7aa8ab1d7ca2a558b879e2a12abdc67d2af5559e27187052acd4b963b192e4ab1308f416055878a4a06bc29455858a161d02ac1c3dd083a1142ac0d3930e81522e3579076a6f703ac180948a83d707ac9bd557f8e4a157aabec70509be03342bd94b9272955ee37c88daaaf341dca19901901de0cf2abbcf95039a3462907c5d5241d55d631a91e0aae71904ab84fed88ce3fb2a2cc2a928b155c687c860d227955be03e8081046550d62bd84df0e4a)) (q (ReplayFast.packedGroup 6 0x27ea495c64d13b226c43198925125319c43368ebe924b013402395c8924322b49538fbe923f44b488c88c892334c949c34913a0ee0a7c382872509be50cc07788b320e60cda486c44f1169242e51686151461242688680d501a2163c2c4809b0e4e4e32483c015268d2136075915301a2137c9924129837e04a23d7c1412c7e409a249c73d0e2903063d7884d0182002c249490588aa12ac2364795805e038c3ca4901805e036c3c348fd8a96034247ac5b702aa4d32453c4a12581226e451853a90430054050873f1f79202625984bb1f35172e018802f18790dfe5ed82a71f860f2c1538bdb04921be41bf85cb171a2f6c3a886dba43e2cda2e5c5cb10111ab61e582a704921be446f85cb8ff20b221bfc3cb054e0d143b18bdb166e2f4c5ef86b117c20c9456190f1082258643908827104a0dfc45290c50b961ab2350c0ed24a916c625a84688b5704f409440a38576032c051453d8b621d0c2d544f5910216347e540778e021aec34d4075802a01248694073a5a200a4251407186ea4c1a033cf8b18f613f47bf403d8e96183489e9400807714f488c941a8073111c1b64015802a43bc4ca877d0d4227da01bc74d079a531a00bc447067d005600a86a11ec5005600a8039128e1a843be894e802b00f486d8039006e01cc0388015002e01d403b8279073e128c01d89692162229c4ca403b80ea00dc00a8279007a436c350803b126624a449089371136019c38388f48073255448c8039007a1a84033870521b60f0c1f090dd09ea1b6c4b289e1134a27144e8834321d913d601b87050dd600f486d874d104213d44998925125624bc498867d068a54c227ac6a116c60a9427a895f12c626a44ae44f5854a13d44b9899b08221824ad444f5854a1a845b1890109ea1c845b688fd139d24064bd89cd11fb104430795a890431c1c47e890d120a242448583430f2319fca9840398d42019c3838955123200dc1f08791122623d447e8821120e24041a180388f2300dc35080670e0e1c1401e90db123e26e44bb892d136e26d44cc875f0f2226a248fc6a1006e24ec4fb8969130a0d0c48f803892332554350832f128227dc1eb891892831a840338705007a436c19780371282259449088fd12be25744b1875f054a26a639084f492830cbc48c8075007a436c039807100ee42c403a8037002a09e401d82491da2250449d499f87ae25361248ed890030aa4400494b8ea247423c8c03705520a9c47a46a18f2226fc350952112a91a863c889bf0d424e0c4ca46a18f2226fc4ef89d50c4a26a44e4912d1116426444387f90d42278c01b893b11824f644c283ed12311e4601b894b0f2226141f696109297252c8ad89d48f231a844f1894b13aa4c344aa8037127626543c889190e2244824a5c94b222a26a24a5c60509b21a844f1894b117627224a5c4670e9e2214434956d139123e613690448db719fc4f344f987fe422a27bd5852b0113d61eb86fb0cfa092427c8fd309ea46cc46f87f909ee226227ac4f50a02585436d44f987ae1bec44a889f108e22243fd88dd059a13e48d944f789ee0b3201cc2a90e961d9401e90db00ce1bac3828707007253bc81f858d0c2e24144a594a5133d00e601c803b0786253447c494b8eca019c38290ef129524163828707120948161a190c4a39b18343a586fb227a22b28c1c3e322e545363fc9108a24f46cc86a8fd2a1ef1d248dc50dd807200f486e50ed8ea254c24efc039007a449a01bc037007200f486e89de9ec743b44fb49df806e27544b489df13523d8c31289f69ec73d8c01b803b1fae278c31289f70e9218244e486310b2e1d8418c90ef123225541a1959293bf00dc4ea89c90c0e44b43c688e1229a25544ef8319123246cc9c189f693bf00dc8a689550c0e25a4039803b00ea26541cf877d070627dc350862913be278c87b8ee0a29b00dc87789950efa54844fb50c58cfa431243bc59710ee41e28a1c5751c15449e30d85c29dff424c36c958c9def1bec8a14ef583b6074c6e14e6599b6075c6504e5f89fa4daa6a9ce5f06be39fa4f8ce1f240a36da4d7c6392559268e0bf81b0928705841d5c3ab0bd100de01b86a113c6268c4aa89bf128627544ef8919049226bc4f88d53229a26124f8c3a10d42278c4aa82c3049226bc4f88d53224e2654938843527a9354e4f886a113c601c401d803d00ee18ac4d4859108ce15d477a49af8d42278c01d803d0e061dbc3b8862b034e26a4233954f0cca39924a1c0371346255435089e30c46460c48c8249137e01cc01c803b007a01dc4e485dd0baa354c77b85a51dfd00de4df89a312aa27dc4a1937b13c600dc4ea82490dfa0f5c4df875300e600e401d80770c261db446f90d71fa647344d486211aaa168c2ee8efe806f250c12486fd07ae1d4c01b803d0c1a1db446f88d721ae22048e689a928ee26bca4190eca6f700f486d90ed8ef227c24a1c94313e2246418c877b132934be1ba8d2e934743bc986899512d226fc4fb874b0ef6268c4f889e31286019c37a83d50e0a26a430b876d11ae163487490ed130939ae7358ecaa61b00e401d83fd06e14be6248903ca5ef1bf4b1449a3807a1a8486d89a2a24b1d3c89252b78dee0924a0a527193c657ec4ca4fc3a3ba0f2ca5e4eb98c2e0eb26e5c4671fa5277e1ff82af0e224bda4d1d5d113ed268602580470dce) (q (ReplayFast.packedGroup 6 0x447c35894b0a23f447c5dd545987c62d52a2bc3f71519513e332865d1d41511607e80fb1b4550be31d863917892f5e523863714a12ede5eb8bb6a8533a9c3458e9a9afb36243458d7ca8373a04731835d1a855056012802b0581438687086770cf23e22a07c1611c5250066d681c719914fa6041807f0bb914f6233889d10da14f29eac68b279712dc90853c992ea221c89653a996460d0c575538d846e278a186c30d221a1ba29b3ca7908222992901cee31e6e0d746b943a9868a0f141d451838c4654e21cfc079073d3fa635891dc87c70f8c8c183f329e60f8c84583f32306456c1f18ff90ee61dc4370937b09e618a49b343f387e63fa49c19202830306041dd537d8e425242901c3e323061dcc7fc908b22b64d9c9018195251d4d9e5888a1d160e2c6458e936715f9460e1f18ff923054da65a4857516654d3655085751519460e1f187710dc20ee49a683f722b6460c54c83e30836422c5fc8ac70ea2092459f889317ed460e9a6867d07c61dc4375906907ee422c3b0918314f22d24599824909b24df420d8aaf054a1c74444889523f24da29bed34d07ee0f8c3b886e1230629e4124906916660ef40af899b26d34e0c59b5183a7064d341f187710dc20fdc845918315224da420d83b8a6d309245f087511586224c5ef5183a3064d341f187710dc21bac3b9860320d20fdc845937b26d21d44124885b04921d445df8abf11262ef29bdc41d28514da65508a8d14124d9e31a94a2a69b0f8c3b886e120d2456c5a1834327062f6c3a98bf317b616543b08bbb269a22148d88bfca69b5064456815f0c6a0ef420e8a5690b7165426c846723f2553c891889d0cb6216c281512388ce448c8fc53478c0a18d42f4530d87ea06c2006c6a70d6e22a442487eb092a0034139518f8102463a984c77916394b4e3be8b7ca55b085c10d8227025d4a9e2088036a5471df45ce528f87e23f72862c345218949f6a6d85bea4e30ac49be49e781c2279a92ac0fb261148fe28c8482a47b038c9a4456f8cfe12442b752218202074c0b451e183f6593a8e8c1010b8e04a28e1c2152436084a8d0c29706d545be260854b272143fe20f822b08a125e6392857b20ee0a7c4bc833686a719f41af8353282e1a4286ad2cd016d32460b890fe95db133c2c8497989be4b1407588d50ac525d63b0951e823311e408c802c92e303dc96b847d0b1d254e05a943722e1239e270845e8e8b08c411790d28d87264c1e183e107e20fd486a891712a61bf4576802f006600d43a691b311be237442c87f9100e1d141668c9112ea1b6447389790d86141c4b850d587f227d2648c74d21a9321e6438c650d4e3242641c6bb0e811b0e01780350062447424086270d861b046418d8b01660474042515d8d7646da2c5c0f10b15455e263858a8e8b00cc018874495db1bd45768ae2a27b03bc19d51318ebe16548ab90f8a1ab00cc01883cd29752d369518fd28e8b21a4403944f0e8a0d92576d0d5006600d43a4869095cb2bb41e983c915c92bb65a683cd15d9446608081d502cd43be1bb9208a1db05344da50dda5fe0d7c3f287b90f8942be22492a88a77124438f863d09b6165c42f853a802b005485750d3802a572a85ec015279142ce00a9366a1630054a9b50ad802a54b2855c0152a25095600a82549fb300547ec50a7802a503a84dc01527d141e600a90b2a0bb00549e55059802a42b280bc015214d405600a92d2814300540504ff7802a4a3a7f9c01522613b7600a8edc9f9700547f94fc3802a42f245ec01511793ef600a90aa9f3b005482e4f9b802a41627c5c01520293d8e00a9016805b00540164085802a0212768c0151fed31660c48c58989313f46244c5981e607b462c818d24260db262cc44503123f7261ec02b25d12b8e3a48ae296c70054266909a945b04ec0934a038c724682365c75f0d9527de3b0916e93cf040491f4037868a00da4f1c2852c6927861e695a893bf1d2cab949d5804e48824e8c6052ae9273e3b09458939b1d34a6149c98c0a47824e2c74b2ae11e6601f8798937f0a9c7e149bb879657a24dcc74d2bf926de37e93a8936b1124b0449b3850648f24d4c74f2ad1269631f907886f710441bd499b8dee50523e2c1370f89266607e9308921b055c48648fd81da23f2051c4eb014501ce2618072932b03acb244911860224424c2c28326d125ee22795d6817f036c05f40c78082031a4bbc15302aa1d724b9c74f288925a63b091c292cb1b848ae49638dbe5252397c7610e5d257e143927c92bb0054268829f21791f1607d810e812b03c4a1593210682025496040c183c204dc07d85cd01821f124aac955285e28f24aac95507920f54500495594560f3c501494f947e18ec5c14947838232c2492c9250c1218144dd49259366184c4e94711924a1c4439289f31282011c026871111e61dba4a0c77913f52496023804d0e2215842b184e90c9523ce36e86df0ac51c46034804b003201b447989fb2a721dbc3b986dd0dc21c441a0833b08864fea479c9b1124a26ac2b688f3008e1854688877d0ef202f44cb89f312670c9449f49259266249249dc61108ce3e7249bc1cd03be36f2499c64f257524c662c8ebd09fa3ab2497c17f0bfd1dde3848776925b07340e48cb29257199c75f49258c9a01ac034892b046627644d88633124a181c30489ab2a12) (ReplayFast.packedGroup 6 0x334323482b9ca219e4712477188222cca116c22d02b91c3e075808487f30fe474386731d090fe633c86771e9d0fde6208c7306ba317a00ac3f900290e6e31a81611056474a14ac04b052a021200ad15b07363fe45f983f70736286453e870f002a1dc43708751049241b455983bf10d92ace1e582a7253a22768a6882690db1dcc3018b5908ce47e444e886d2aca2d721fbc39b07ee2a6253ac59328862fd21cdc70f0ee21b841df8ff907362dac559801514324a74414878d073629f47fc912d17d50e6e1cd8ff907ee2adc8368a74956f2acc50c82490ea229f43b886eb0ee6180c42d4ab387ee2a041fb8a19068a3fe454e87510cfa29f4a988a9494330e6c588938307361dc437587730c063fe483493c307ee2acc50c8b0295670e6c7fc8b19270629f41cd8ff907ee29d450694a294fb0054834911f073653ca509c74f1fce5062387ca13073641a49e18b1d15fa0f8c53e8a1307363fe41fb938302be2c645028aeb2832221c387872e94fb284c1cd8b1094eb0f8c50249bb93763662539c64b040e1142509c15f20da0f8c00a9069223e0e6c7fc83f7140a284c53983cb054e4a7441390d7068a4f146e58bf294e72dac95b8b6494ab081c3254a25a70a119c5a64a198d1e2efc5ff95ed10b5284e1fb8ff9153a0e6c3b886eb0ee6180c83493c307c628149a68a8d1532119ca0c84d9206d2836588863116151a3e3a787531631127633c86771f5d0fce37086dd088e0c521cdd383072a0dac1ca929122b61dcc7fc877127860fdc216901f06da046c0d095ef052e007411a83f30eba4b445b185dd093a234c17790ff0c961a3c33c839a8d1f370c73d89e31d110fce1ca877307ee3fe41b681a1023657bc00e80a10d5e00ac14b8451032a042c121915b07e64a443b886eb0dbe1b7430193c3299a4ba436488d321fe4eac182864b176e1a3c5f98b6b281e295a347cbb70c961a3c5ec8a4f281e2d6a347c74f0d1e225444e88810b1a21b49078b5f17ce29448d48b3a8d1f1d3c34749bb858e1a2c54e48d380fa020c19d439b9ea6382c4f18f30802b100c7fc877307ee0054829839508a2028e0d0836c802b1dc4370839b26f6234c59188d307ee4f0c8348ff90ee2100c3b9906d141a00541c080a30dc20e6c9bd8a0522b6284c4dd8ad915aa528c56d49bb87ee4f0c7fc87730806283400a83810736234c50990690ee241b405186e126f628148ad8b4307ee26eca2b94a314e5284e5a08add137629d2469c3f727863fe43b884030ee641b450680150702028c370839b26f6281450988d317fe2a844dd8b1c91a7100c3b98a0d01460e6c1fb90691ff21dc4375906d002a0e04370937b04562814509834922b6180c50c88d31ff241a4a2b89bb1775234e3a98575144a2a745f982a70796165445693c511a622140af80a5100e51c40d84a25a94626ec54c4a1996322c44a518afc94271dc4370937b22b61dcc37586031ff241a49e183f714261dc4370937b22b63fe48348b5516d6528c5b24a1396ce2d8458a8a7d15ce2d4c124885a940b2c1c548837f16b50e6e051877322b641b47fc906927860fdc1cd8a13140a0f8c9f88b5a94272d2420983e316dd28165098a0507ee4f0c3b990691ff241b48ad80a30736528c1f18b5508262cca509c3f727861dcc8348ff920da456c051839b07c62dac2098b42940b0fdc9e1877320d23fe4836915b01460e6c1f18b3f08262d921cdca5514ae29142018a0d149e528caa78a0504922862051c39b22b61dc436f9069278618bc051858701ee164426094fd04f709ec31c863517cd09ee52a863114a1028e00a877108060e6c531877322b641b436e86e10dbe3fe483483f701460c0413d449d8c5e1b7c36e95c7176d09ee31786dd0dbe15945db40a3873a0e042018a0d062a49442278ff3014604c481881fd0361028e20183150c5e2edc06695c70772198413d80a30cba3cba13dc6651b79028e1bc81e313fe287c50989bb144900563b884030736298c8ad87730dba1b8436f90692786114487f831f064608bc0c781a1034a04c4042810904f60c04120801515662edc05193ab093a00b2559d3c320d21dc4201839b14c60c7c1918451045e09ec00a830122b643fc325813105de10b45598ab6802b0054576875c956f3cc47a98efd271a382a13dd15b0ee21b74201839b21fe1dcc531864b063e0c8c228822f010a06940d0818f0dc21b7c18a827b046a39a43ae84cf0aca2ada734d15b0ee21b74201839b21fe1dcc531864b063e0c8c228822f010a06940d0818f0dbe2d8cae38ab7976e2acc7a98efd1b2639546458f71058e4c7a559c773080611440c7916d21fe41a49e193691566104ca2c857516dd2ace52e85751489298e37086dd2c610e6e3b98403141a0f8c1cd4a0d872a11440d0836887370fdc9e190691ff241b48ad8a0d1cd23be455b839b1566298a77cc3cb26cd39a6a7c8ae0956f2dacb198aea87370fdc9e1906d080608ac228839b067603dc55b8e670cee1d6477c4ab78cf219cc7f78e68941b100c506822b08a20e6c19d80f70eb23db2556caad1ee219947484aad8cc219e474b4a0d956a2834552ca11155d298e5318a111575298e5528a6307962ab255acab115672c8c519c41714652ac62088415145128365588ab7156a2acc4e88a0c97bb2f74aed511fa8b22ef49e18bbf28ae))))) (q (q (q (ReplayFast.packedGroup 6 0x3836271919493fb286c4fe83cf142933e626f93948d971d2c3654cc38b6e149a656c6dd29b92dee16e945293b7276c5bd81c1281d2dee66181bf1959274e4e98da71986077c72149d393a633e465649d383b2074c6f949a7934e181c4e94a8b9516181c54b4af995f22dea679cde919e6074c71e4dd3860a23924f3c02f01c2279c3ed8e0d050e374a92dc5572b853356222947c9983335492d49ed93da33040e081bf195533561fa833a95b303a4a3e49db9b7a33540e98e229287165c4a14947a7ce2b644a389da99f3075467c54f39cb606fc70954ef839207346534a538c26181452954e99b82077c66c54df8c2618145cd537b9d3e36f40ea8e229a3713a426f862c996b4dec68d8cb48127024c05b54178be618b27cbd10b0c0138ae93e8f968e2b085c10a80d3029e505a23acf9b08ea35d234fc69f0e2937166e28ecd03ae38aa5bad4df29fe2dd2a6fc6110c2a2e2aa6dc06f00d61772a58c4c92819346e0e58d1a9b7701140208dbaa7cf2b646d550f5a7ce3972171c2e321e9409e14f870e82d705ac81353e39b823a8c0ea8e26a2c3137c9f14f97a7ce44aca6f4f0785a60b943744d1da2c2347269acd3506ea35c2174c4c309490b5616a82e89dcf13242424b9fa532170a0c3c67d0cfe2ff2009d62f145100460098011030d2e5e7ce856295f3181c5cd4a0795f6182457c42eb9bb23cdc1bc8f0685af0bac16b4a0194020f345034b7f973e2e3c5bf853b172d3b7e09f87da9aeb117c0164d53896e12c47cb4d3f827e05146b44d3d9aa634f469f83571a8135466a88edf1aea0d747734e6783660b840da4d459cce35126a8cedf06b20d5c6a84e679d0a0d74733507b828a41ea76fcedf1ad20d7c79c4ce7808a010c01f8ce6a7fb008ca6d4c3f806200d40178c3e9d1707240e38cf89a3b3a2c68e813b1a7d497e92f93fc801714040055431808601046d84e5d804a50c26d7cdaf037e071470b4daf9b5e072c72e4b738ae215d45b94809895a2022782d4b105120a347824f0d9bba3d046f983771e3d37767868ddd06e6374a786c37506f23c3281dc37506f23c3a737c37506f239ba4f8d03b13e1536e0138186a99b01ec13354bb86ee4c6a6d2c0412975330666081c71b4939960e78c9e926f32b449b8df289cf15942b084e7094537460208dd093e327c47328cb703be366aa4ac3731b6149fe0df81c9039639228b0c13f2929002e002927f0015430e81390c3267d002e01a87970f46140499b800b22c149fe3d1927e813f027c01654c7804a128aa61c28906ba49daa5fc35924ed20ce40d8832a97b05ec0164dd1808a010c6e854bb808600fc65154b19dc20a2c7ab5429a852398a8fec04b052202126e3d4a71b8e0d7c6ec4c4da3fa31326a9cd5306b20d747304d599ab235c41458d489ab30a241468d58a94f0d641ae8dc8a097165c825449d8cca127276ac6e1056e0abc9da4da985160a1c76a46939b52072472242df85be1a4a745c141027e04dc6d94e7d9d1639f2a52c4b308d91c3e023870ea743004405b503b9cca40ec0e681c9193d315e2e1927d2742021261bc1d72c8530ce61b8c3318ad5266a4c8cd49867038c06f8c3298af315c06d8cd4986f038407280dd186d528e0a79350a93324dc74f5495828a04e4691535da8b254849d54c9ba6ba326c6495491852e0a741b7547189e64daaa2cc11f251d515e11a826ea89b1c5486a5443809a12fc0425417804204baa07c1c71b4d4fc68028370a6d3012c9b453c3872e02129d5c72d23cd4e3626385c0a707008405b537b839e071c70b5369805a08ec1b84d33839e071c6995367838e312a9aec1c7039a349a9a8c107025d326e0e48c9aa63f40141b752e981e216420ffc1ff20c54ade948812ca4f3052c074963ca4ef05049ae8112a4c31c14a995207917e481c92651a1872246823c3c4f30b3a4d4a055c0e30f0e1e5c3d487a3267e15b405551c78cda19846cb51a985ba50aa73ac045008639d2745c287051a39ba73ece7d050a3a2a814c23b20513b6e74482851cf510e61ac835f1db50f6621c835907b1456e92c80b6a2774984482511f829e42ca87fc51b231d438e2e493230ace1262849c30104fd4156a2883a30f7620c641883d8a07b333c70e81d31b6940ee6d18e1f038e32fa732ce6503b2070c0ea8ca09ccb27c40e081bf19512d665c08b59037e071465940c18a7203025c0cb8116b239925c0ccb71b3607847144b7996f215b45c05035828249e21cdc60507353fc630391c688eb11d40164fe7898e16422e7c5970b9e549a7b8c0ef2b5d3d3e7cd90549e5f055c07a89069df31834a30903522753bd6263926c9d5708f412f455b85a20b8c2ad47b18a6a4d943d884949d0f03c426393509cd303dca534e518602444a6e5c0fb24ed36662e480fb10f9317e0ac85dc97eb1024849816128992f9e274861d0bf12d9e925836a96b3070477a4b5380fe52fa5a6c67d068a1d8c5a0d4171fd12c56124910921c647e2581cef11e860d746c24ae78e524eaa56ec67f0baa164c462c491118a21c481e4adba6ce2a0256cc12313b606fc0e38cc695af3aac2808c5695ab3bf41ae8f52956f19e46c94ab3868a0d2457048638c8e2edc7c6479d8cfe1c8c15387630dfe135c7f8879d104e218c94e90f111922b5a53eca990c622a5250cc61b1fbe40ea436c211042a) (ReplayFast.packedGroup 6 0x17fa4aad6191d66193c4aa857b0afe16042a38edd043e58647598a432c8a054c7c58e7692172ba49468b750af6242c3274993810248ba485c175251a45f45ba4473847a10f614b93b4830722dc21e908120ca060c3278a37116e10f483290810306193c495443d92163dcc48588b708e6264c2188a37040e19147e784e32bbe06dc74392df099e0b745bd843d0efa39ac60049939216264c51bd6430cba19947614993916e28dc27484e308e617dc48595df116e06dc96f84a9099e13040db831d25da0b740da81bd0bbe1d7492e89930422479468a8ec31c4e370466c8eb5027a17249164d158cee395c68a8e0f1f6e36a406e933495730a2c9ea4a37916e3f3c239c90b08e610c418e8426886310f42188ea288e711cc48588b7146e193c8ba4a3789d24b1c2138a370cee2ae47c8505f856200b251ccfb10cea3ed251bc4271d863a8cab48a370baa28e2239c8b708e617e437187070b7e16ec08e9611098e4b72239c8b70b7629342df864f0bee417c158811d202a11ccb085175929e590a55cd569147d293664285fa9217586445b892b149a45d432784e9258e109c4858a358ce219a4750490baad2242c51a83c9157128d651a8615147948062a3845e9d6719b433886691d7539de3348eb30ed639dc6025175916e05d40da892b0c8a17fc3718707063a444c92e84230421293649588b7203253b43274a438e7e1d72495c6572c7d244e489892b1d89196652186111499194e32986590caa3aea489c66b0cde3eba45bd1e7122658d445b964f2bbe590c32586470a9a45d4a9b81b724025922b27c62f04f605cc0db81b524ba084c8a89250ac9303c486a517585660efc1039174922758d445b8913176e191cb21cfb50cee3b22b1ad6190ed658d45d5563f8cd219c4762563597f6479c3039635116e2f0448986470cd210f47624e1787a22a8a45bc8b71c2e58fc7b95635ac6a2fbab1fcbab087a10c48f3960f29d63a8a70bc8b716e2385cb0c53a38d8a4e8a70bc8b717560f1470b8b1f23222f8ab1ac63117f5586633486711d2522de45b95e98efa2d4245bc77d2bd222dc7b9cf730cee3a5245bd5e9220e0f3c5ce8b952a3a2a142cb91e70ed245745988ba3069219f445b95310f1a2df4a939019170557a630492a2ab1b1b14af455259b0e3d141ae8ef2a2b7336c0ef8dc2a18303b47e6505f8e0e417a72ecad121822dc270dc7250af658626d5c6652b19367e5df856d17991dc655f877116a9343e7e9952506c9242607689089a03340425b84ab1a1d2dde078915a95f32be4304861516ed041e0ec81df1b55027e9fe8e5d020e027a5c3d4df170d32ee6cf8cbb038e386a9f1d63527c5427eb1e94e9213d58f6b1e81c9038e33f2b1ecdf7039a32c2b1ad635039206fc72356359b56070c6fb5633aa164944b18c7250ad14f9e26493e6ac5310dc7525619a712158ab0bc047009a1582b0ac321064e0212b08c32b06620212b04c405169157f63be8b8cabf728fcaf8c77d14bd57a638286bb21a616140598c6eabaf101459f4e178c26385aae8c77d16e1572e37a89c4ab871bd454e53a38d764e8c86943ad8c260eb2ad7c68b24a5517626f932528b9442e885932498df31bc2955235a6d648d405f55a989ca034aacac159116915c62ba8571175931be2708c6eab2719e4753558d8cc23af2ab8c2fb060e1ba2a0fd41f2ae2384c0e38d18a803076c6684c3581c2037461a4f7d896e12c47be47b1895a1ec2732d61715792e0622a84ab092d2d665ac8b812802072c73255858efe28fa094c1010251508e3bc8bc08073110c01c50ad8c4e42b2a0ed41d284551be8c98b6696b3057c5ac53a98ec251ba16fc73b05bd284e3058a12a46f2acc9d44a11882228428e8c14723a142be07990ae825304e40944901807e2402494c65712510a0e141923693ab0f9c4ea4d538976354a91fc4c7247d4ebe14193aeaa171c94a8549b5829626d280bc70d202d3bfe31a8efe87170a241c555778816565212ac71304a94176373905caaeb37dc72381d71f2955ce3bc8b70aae3072c0e78cb094a755dc7644a4994a629243048a4c8c87190c5e3556d9a8605047405569aca210542078b50a7ff08649ff8107005948b6047922ca0630fc4818537389924dca910c0ed2bc5385e3028bfa9c0b381470b86a71bad47de04792209fd70dd41b98dd4818312c40604d09a22a1002680cd09096234027a4c0e323ed3216325864f18d713a42ff4c5598aa3ec464784fd1f412b5e973845d1fd524c6af88bea828b051409c8de08a032b5c49844ff98d613fc2808f4898ab315464284fb1915315627f85011f3d2b5e62a8ad686374b44109431786360c5c0424d1381ca0374689554f828a04e46ef553782e654ce0bf864a9c7b0dd483d4d79852e38f26aacd791ada0d5c6aa4e3d86da099a6c8ce3d1b2153cea9994f3038a072c6d555339c4e37040eb8ec89f4b03b48a94ae991862ba229cc5391f4954b628c9156aa3f0f3c400551393b619b44a354ff81ea578aa7cc2e108860ce2a6ed251119a02da66ec51d0b0d32d665a8cdc9b8b0c344674daf9b5e3712a29c15b0bb9503e28a81ba9a23136401e45398a7234429f3c4cd0a4d315627f84fb18a9465675586e89ea33aac34b86e89df7065c2284e3d9ea2530c77d4b8b87ea06ea5c3cb8b0c122e1a11fc23f04f1)) (q (ReplayFast.packedGroup 6 0x366e3238d9aac0f0b6c03b55c38efe2c72ad6c62516f955d62c3890aa53f136ca9385cf110e19cc94f50a585d242926f5cb8309222e9a4b4c5970c6225a2641c701190511f6360847c8b8b17142e68deaaad3011c026963097ef4c2458f4ac7958e2fdc1368b3eaaaf0cf43a05409a8122eaa852d0a5094d46d62058721236952ce15282c891b71bf446d453f89222184452853f29664112a9bc8d51f0d3fb633e8feca9f747cc05054ed84324d4410b54e9a4ba170290cc763068a1d4c90c4de79ed63da42e38de6a9ab1dec5a854cba9aa43a2872c6f9049241dc35790e523b952163a68ef685331aec03b82990eb950f63a792a4a7ab08442a78214a6f70ae4a655081883a555a838c3830686102c9dd4ff78692231a7f0c4811fed3aee15e82409d43176c2ec8ff29c8f3d146fc83771e49387636f86e30e81366e5db8f7899fb3e746ba461b8c363f82663d07129cd32c646a85c296f338740eb8db48d3f1a7c7b98ea496e7408470f81e31b350036143800c942f2dcc5bc42998532097a50ac08100f2163a495cda726f5041e0838cfd1bee074c7234107820e331c0ea8cb08793285c49583c907a62852712c52123551a4e3498e251d4207546df449d893a3aea500ca01245a07546594e238cee388a24ec49d21013aee24e8ec50cc23aea35fd50b11aa520a35ec6bf0d7a02129b3c23d2bdd0006000800302d128ae51593671d414f0e263940ca6cf28ac71281d919ad4cd694482bf021200b295ad10d0e7a1cdc9c452739d8a070c7c950178cee405a500c1d92459139e39284e693fb28044fe522f81ea484a686c045007e343234fcf730d3d48b667f8e4903a637e290ace5b1c260754aba5201aad2004e0098a3ea3ef132c14a4a41827a050c6934659948219628d7c3050855469668b81c11cb133ae021803f19d5431686281c32b59431672481cd19913dce7b990c4a2eb0c946f850c5a4fe36b40e88da295db03dc39f8aeca10319cc32e8ebea043075c0ee8db69b7b19cc6de50178cba38a2711c6731c453e2e8d482dd00464ef2721c5f10c8a4c3c3744da79b4e070c0df8df29b4f390c0e48da694731cdc51c4f73838606fc6fc4ebd838206fc6534e4581b633ee8fb92b5242933165ca8637170528f60778f0721a928c69608586945b0dd45164693a34a1a4a515ca2b1c8a070467d4a2b838607346624a17942e28f41e68a2a940328041e583d7146132766998c9c9873038406e8c389d6b316c9b38c389cef33fc6fc81c71d49383e9738f8a99b349741094a73ac7a53a4a4245178a2e552a52ac5a52481060e16e8d7882df060c0b7925d0369060e0c188b68d3f38a40ea8dc2830705bc34f864b0c8e060c108854f1215060e485869f0c96060c20f864702de06dc52a80b50af6111c75a4a558d3e191c2a6818302de06dc2238ebd14731cf4197964882df22dc34f816f1216191c52a81831ee611420b7c8b714721a7c0b7890a948704e4112416f8c9605bc0c18e77037633645218a7299b303dc80b829d20422a2e26385ba950f2a1c5454a39921622dc34f8a3901ee02d40dd81830c8e15e4a608a7282d703840b54a39916e28e48c7858719b21a7c0c1864b0a8615340b79081072a048478381ba99b3242c51c869f030633640dd811d1c1e3f2c45b85790c8d383e51c8e0ea1031a7c80bc18314e729cc45b4fb7898e4b9a7c5c45d2c613dce2be85791da13b0e263852c9d7b463c7db4eb596a63eda6cfc4e309d2161a4b8c9710b0d1a7e34f890a8ae315c46cf4773969246bc52e469f8d3e1dcc7f14a4382a63b0a3b9c1750d3e290c07b8eb5053a22dc327854d0af240840dd92e1016a49643b982b71ee13ad645b81751d6a06ec07b81790d3e138c0c18a430c9e15342bc8ebd00563dcc7c584511f6e047424393e50a5a414c5a986e105fe09027dbc0a10eb93e2e271870b202e18643748121056e2d4a7b9c11b06d60a5c0424ebd8d3e05d432784e30306459c75e851708a23bd6ab8842a9d6b05d434f8a4325c21dcc45b80b50c9e153492c82b71c4f4e743ae477382ea426c75e864e8d3f290c2c384e90bfe290c2c384e9231e060c0bc8e271d6a22dc228854d01423bd475e8f73214e395c3b99273056e1a7ca1e4f7388a20ac437482e503763b0e1ca81209d7b13a484d920120292a965528aba9d6b060c521918f0142111c3ae4eb3ac0e53ec5f14e7781e2024a580c74b0e921d345804e5791a649b2713ca431c1f3bd42dd4dc1863210aa66cd2e1032216f2521c90b19b2060c2c28583148533660c18cd9036a06dc45b890b01e231ac92e85890c9e133c192875d25da111c1084da98dfa570a68ac6e9259a562266cc18302ea22dc485864f0afe1604521ced1148529063098615148128e619781828ca7194c51c4b759b823ad42e48ec2946f1d8c8624a1b8efe2fb20c1c7730306479a495ca31078a286a485ceb32bbd22de4958a368307060c8b488b688630e649e141839216577c4858f7319b2242c0c188b708622dd42124cd992163dcc4858cd9146d28e668a8a390cbe198c7d64d159d863b2432d8ebc99b3242caef88b703062ba466c8b750c9d33662bd857f0b023b7408d808512271b1c1cb875c921722dc8b4890a8ca7194c489490b921624aa4aac5850b060212485d6191d66060c45b890b12aa2dd60ba81b72642) (ReplayFast.packedGroup 6 0x149c2bcd2d70eb914be07080db19b5121e371871307d611dc94481730046213496582b3116208ec12b823500564b0c05a857922e214bc313818f249e121ca0887a5275a593c3ae47a58c9a12722bcc30707d60acc458829701ee1cdc19f964f089215e496b95e30eb915e639b80f70dc60fac15988b1052e02d42bc854d0a921b2404287a522c206ec08e84868f4b0fac15988b1052e03dc19f8173258602d427982c3032a14548318c3f01ee021409a842d074205743d2827b12c11e96677941d11fe09ec75a87a519b639ec6e18eb701b652ea23bc3eb258602d4389904d0566489482e8f4f215a35048a8842d065e0c640b9817b109a09fc01684770a5a06540c7964f08ee30fc389852909e60acc16183a10d3225c426780a10a9a152409a827b20c637440ae896119de507475a87a51db6336c73d8eb71d5e036c255902f06ee370a3d2c0e1193a02b43d283d892c3258463b8c6718963104639835921dd25864b0816b19b541360bb91509a83454405a83eb0566489482e904d11620a5c3898d412ae245126a0c17702f6476c01687371a81476e82e91f3067e048407992c5036211dca5e50ad85660fac05a90ad244946ee30e9166a2eb185c8dd5119928e0ed49fc44f597b213d45274dbf8df636be580876c996b26ac4e189d91242279253fc0ef22e9298651f841316a1267e1d1911892fb04041bc81268157022401780aa92c34b044b092d509e614c49154961a5824c02355c72104da1aaa4adc95b0cf23a246e183771cf5256e7058f5306ee3cc24a6c9fd155924d670f849c924f19dc799478f8f1e1d1a491c6791b7d243e1e683cf14c1240e80993fc91ff36bc55a8cb491ef00741a793bd00ee23dc47f891513020f2c53f48ff8096012447f890312b6267c4be48ff85520f348ed88270ff223fc88489611002277247fc8ff1002243a47bc04b009223dc4938923126a0f2c4a6565d81f6169408848db8ebe236a17ac45108060bd287dc3d127b243ec4a555678852428270dc57b0e0a138c70d88d52acd596e32793c6acb306b41b7565387de3fe2ad3c429077955361f7908aa10305cc840526f836e06d497d8103128d0e6e153834507960e6a82fc2a904da569a732c21f1c510ad6732926f20bd05e684181792a9a0ad282fd6531cc90ad615a905eacaf180c5248fe30cb1562eac58b50a5f30f5c5424e1f89a23874ae34b7397c22dbc7ba8b1c8acb1c942b24ab5a656114243ac87525f12a9655a8aa48d3f1a7c70f8b72acab1c0435e8740a9f753ec5aa5653955e101455d551daa3a2d441e98aea9f033e4c7c085a31b0d545633f9514a93b0f9c1b64f7582c21d2c1a283cd0eda00f446b86d92939379e37886ff1541094e35d807705321d741299623209d17166f385c51ee9446e9bd92c08627446c189830caca303b4899564f888e112c1dc551baa36221ab21c7430ed958fe20b8b30a84b118485b44f5971a13d45ad48b9882e22e28c6c7250dc21b9c8c654018dc21b943a053e1826604c4010807901a14da6a4893f6a4ff13b4300518d964a158a1eec3dd06d9442e5ed8a912af62b0a862d36927c1408664e8c9491cb2394657c0eb22152de65bc9425039e072c6574b79a31a3b120e2cb79038a072c6d04b738d3e40845b9927f1b45387e0e88b72996f387c86281dd03a2079465b50c59c3e431471481d919b5387eb1f96432802387ab21c1c5039e32fab1fd0c51d4953ee5b5956116b54ffe1d08e5c998f331c2b04a0182be2802707d0d91c1d216e302885aa7871cfca7d5021838a40826d5c6571b5501f6041807ca33f18e48cf53678a124f0a898c2cf26cd02ae01f80aa9c7b072471e43538ea20d4a27bc6df09ed438e9ff8216957300cc55c4b4d8ea22d32660c74b2261216e3a7885a80fb01f4660463d895e438a2e7c63d0b9d36662578d98a2471d3c891400d896200324d3c0f7099a41624cec9a70c1218544ce52f7879e4bda582cb0515f6119c58b54eb82b6452a943d3e906812ba6310864694ff24e44f4880112cd29b6943935a91872ba44618a7f14d9533e1ca91e6a71301bc03485909a2b0b5c68a457d8afa15e4a60517585ba4aa265dc32f29d5155ea6784248193155c0648cba964f08148ba4b258aae1c949c4456d964e15b459255598e6a556276bc54f0b0d36ce146828505123b5a666c3350dca1b847de86bd0e82131ca504cbb8ab235d2652ccbb194a33340e98db2994b07040df8ca4ac7b153c88d4e23ac7a3a02415ce23105558f61bb8e72ab2f565c73f4cbd9b42071c65e4fdf9fbe1dba89cc51d25bd413e827913904be00ac241561b99e2378c0e98e3aa0771c14a3a4feb8a9e27c278aceab20a2099a777d61b0771342e28c935285d7342c1758de306ee3c524a0c94113e51cae2a4872a9a8b19846a24ddf9ec219847ad4dcd86ba3bba6adca6514f209b454f4d0b85d60dd41b98dcc976340ec7f58dde8a7311542558bb1092d14de6918d5b06f2358a299c5390a6614dc6854e9381da3a4aad4c27f04fa008c03d80d2a92b5204ad485289d27152c2c74d77806200d46c64d4188ee14ba0a3c1471a82050c7494147828e04fc6bb4f3ba92a36ca21cc4391a9a0d5c6b14ee99dd23cea2c7c4c10b1d3ba66bb835d1dd13dd67ba85c91bdd0e7e03d839eac6b4a8414d870b2329586612486f90599))) (q (q (ReplayFast.packedGroup 6 0x44544ec89ab2712436c38184f913ca52ac48e86f72c26216a008c9891386180c00c806b00d2012c024806d00de1d943be8941132e436c4f789e507fe1bd400e88f1080a177c31a81611eea18b400891cf12ae15ec4438395136219349d489cf1b5a38e471982ab13c510164e1801900d2011c024806f13b218842c489ab0a6213a4ab48467282e27b44e594db034a17546fe8e4b1a063914640401d8efa265c00c8069008e0124037822b003a27640ba8621042619142c4401d8efa265c3b28941138600642ef862d0af626c431990f9110e273c49940198032007420244f189d24e52202c9f30efe265a00ec019002a250200cc01d0bd60064023804d1362539c4d0893f09d2276484489ab0df61b9c26a96170c5e1c943af8c8313de0ffc4f287210e92272c8dc90cb0786221c44c82a90772262200ec5eb003201a4026804700da23bc47b8405003a26b44f4872529ce1b9c4d0833709e247a44c0401d809a011ca6b8703003a26c4663961729ce1abc31784e9133917ae00c85eb0ffa23bc37e876f127226444f48727063a268453190730e8224544c086af21d2209c45286a9138d1bf637e871111de09b43b789e891df259c3b7c70300d601a4023804900da01bc845876f034e066c10889f111e11ff62f588f68e23013402580471e391bf62028325002a24e44b38417082223ba202c405127e265c205896c880b268453190730dfa26444c0840512cd1bf653187270e821abc4d09073063a535ca55801d1312255c48e89bf13c917ae00c87112c0a0c943af87650a6201ac034804900da01bc478893f217208ac78f948f13b20cbc8eb8989124a18bc26d891d02be0aa42f586fd208227ba388c0192c0a0c940258047127e02f438895f719c91c4649f841712d90ffe33e867f13b9006600c960513de00643af83ff08060c9449f832f11f624744d586fd054a25b43fe84db13b21884ab5871091f71bec26b875f08060cbc48e82a50ffa25b2477c9811e3e23ba00cc01911ef00544fd401993f60ffc2988703003113c6034806d12720cdc15487070e821abc355401980d2006400f806d222a54e427c8623066e13c4ab843ff93620ffc023804d198e1abc35d94e709d22674b0b8047009a539c27490890c96081c03591e1003e01bc66386bb090a100c034806d196a265c192832f088e110c78f93a111ee06c40db8d1b0b6a46b47b688fb128932d63be89fa933b4224a6b8cb487ff0134023862f0ac226c200ed4ab003a007c7fc915f07fe18ac9fa4951a62648ec4c24925933a254449250b9845605d48eb4f1f808e0124115841d02e6084278ecce51e3a14d478f49518c4e4224388953d0c8d23ee47d90b912a142b627485f9031e556a804c633201114ce29995c899a706dca6881ba9957334c0e781cb1955412ea8588d50c4e498280dd12d0ec213641529040840749440fb820303613d4e07880b69e9f137c38986e892d318244b44edbacb20daa75ac75328c90f16a8e83c5163d3a2e7f7947c9d0b05bc0c485be95cb1914a4343c5aa3a2dc41e28baa8a2f2b9457d417989d22f9c9f2918702f2145a586c77f1619299e53383cf15bd386e3159261271e15ec9c592cf231935062ca84d922c534460b085970692104c82587690755341e7578d07038e380249bd4991d1624da661c711172d32ce6f781bf1d2d32763258e1b0c9d31be37d8d1098cf180c8b48a48989f130c2ee4c4b82a6189c0904c43899e01e480d9275142a43fcaa54c37858e43725e3d13b02212586970872525bd243670e957e91ff010c8a348b38ace04a2458c15b2c461772418c3770272485a417c08b186d1e9e2a789088f4b133c14a47998a324f02287c5472059121e263890888ef033c01682ef28ad0f6686a87012781095e7418c4f09fa3a12056c0ad0c4e121c45983eb08ee4a240b992cb258602d41ec844904ae19340dd8cc3116d0f6605695190a1d095e0568627090e22cc1f58477251205cc15988b1052e4b0c05a939904ae16f40c4864d116d095e31393e716c605547e195b0847719b470540ad88ee0fac9448173090e22cc961864d08ee0acc1f592890e26121c37480b5116623fc96580ad136a06ec28589b502e64c5c24e40ad87d611dc965928902e61c4c24388b3047602d415988b104ae1ba447f882f0f4a18ac0c783d91c1a02d438983eb08ee4a240b98023109a30cc27982c30742310ca0e8c950f3202b467787a706b210ec418482f916602d41f5882e84770fac23b848711660acc94481730e261ba447f92cb016a08ec417c50b25ae06ec4868449252a1d7211dc3eb08ee121c45982b3251205cc38988ff259622c412b80b504761e960dd8c6f089255ba11dc3d907d611dc9448173056622c411d92c3090e22cc47f818f0f4a22cc3268bc71a8e3a245568dc312b60d6490447a587d611dc9448173031e121c96182b32c9e22cc3d243d987d64b0c23b848711660acc94481730e261ba447f80b5043a06ec28583d92c9e1e96a7587a48f330accb27850fa3ce0c74a3543d987d611dc24388b300460acc94481730e261ba447f821d016a06ec287884d0a1622c411d82c307423834332821d1a3a2adc556897112c20f646eb8cb31c16380441782850f3125c633c8f5292c30f64978925491ff0fac94482b31162095c05a904d032a04840a99319280e) (ReplayFast.packedGroup 6 0x2a4422bc9dd0cc227221a3c01d0d0a2ecc546824908ae2df41f18bc107ae18341f083e30bbe18b47758265251251e41a3445788ae2f04aa684998efe2efa22bca8d003a0f441248bb30ea218348d9838791ba201c1b1d21f16650d1e0af89e31df1043600e8751021a2a444fd8b8d17c609241eb860f2366237440386da821b1bdc00e810d0ff62a12086c6f7081e00745ba891712362e5c5518347021a216c30584670dee13641af89a910d62164281954d26990d1e48d89170c16119c37b84d90ea21a14a0c899b1426221c4428247097a216443485070a062bf40718793217e02a4046954d0e5e57b2086cb75003a103c37b885b0c16119c37b84d90cfa04341a38506821b245c48d8b9715460fbc30584670dee136433e810d0a060d1e42b886913520d544fb410d8116091c122815f08ce165437b84d907421d4433e87610976038c05487a30f3e20ec3cb87cb070e043457e886510de220440588ad06c60d1c1df878502ce0a8c22b863f0c8222243518498972f182c23386f709b21d441e9876d18de237c46e90d710b221a48fc8507216e2bf4123808b0976038c8674b758dee00743fdc24910b5103e3fd840f003a2dd444a91dd151a3f94a114b758ff600745d985950ea219f43b092af16652d8e5d985950ea219f43b083450fb917be31f85ee949f181445d47fb881e00743a884d90ff6182c2ba92a48ff7103c342892109eb1de45f1440f803a1d443fd8be117661bdc5b18be30c1e227c5ba8b8d07a61db446f90d727d6090c5d9860f171a0f4c3b688d70b1a2f84548840f063a2b0c46093dd16b5103e5c687071766183c2ef8a4f09ea0acc1f582ed06560c749c38ac32ace103c0af819903163bdca2f81cf19e92dd6307889f065e2a425b1c7fb0d0a24864fd8fe514091fee4908bbf16c6181400e87fb1782227c546877d065e2df244fd5a523651fee30285951fca2a348ee8895113e22043fd85e70db244241e8801516f92d8e3188bb49243165400e875109b2182c49091250cb64a9257ec5950c16119c4d481430b5100765838b6315fa1a14347860b22aa198400e4b638cba2c1c4e48afc94c70a9c58a4a57a332040c2df4a4587de41b44fdc9fb2a9a2f824fdc0150efe2e324f9c4df230127be26f8eb10dd127a62c084309147228c464453f8e3e5104151853e918b164c33f88c485630ac46dc49e597b244b45e949e38c6a293c522899b14ad27764e4865d003925c64b88e8893b3264c94949d18c464c9a4e7cbf90c622fb24e5c14b2525271e0768dc493870f9c8b449b18dca1b8407688ce935b0cd448e49ab829e24ca4d3c479005900460088e8482f300440bc4477802211da056c011015926860089654933b00444d3499780223332064c011019115f6008857c93230044797498980222e5a4c0c011278525b60088ea092cf004467e496380223f824aec01126691af600886bc92af0044a604431802210c20b7c01102dd25560088954813f004404f4945802258524a0c0112b1924fe0089610862f004418b4939802235d223ac01108e91d1600887448233004408c493380222d8a492c01112b920860088820920f004448349238022591248ec01121a5245600890bc91f7004485848f780224de2478c01112c50956008825491df00447ec48bd8022426a44cc01121091ff6008905c8edf004482c471180224052050c01101411bf60088ff28d5300447e546a780223f0a312c011117913e60088fbc880b00447ce43ff80223e6a016c01100590216008808487cb0044768406f86ee0de47a2406d80da39bc711406d9e7636da035c06b0cee36f2035c9231c0d01360ef8dac8097072c66840499b3a071c65c4047883a0f9200fcccb03a6386200cd5390336422a008c019009a0124008801f0ba619a432e8677080a535c1ff8cb5132e27bc4e5867f12da011c84489ab009654c44ec861d0b7e13a45ba8069831217fa025c349068626248e28956808f272c4d8862509221c7c94f89d8803f007c00880190096181c023404b802213e44ec94d713f6185431290891355007e008806b00d201b4037801f09f227644f7861d13961894844932711e21aa400c804d009601246ea8e030d4e2bb470a46a9824a25b2312c01900d201bc2c485ebaa7a193c89544f980321016034806f0b2218944a0401f80220064034806f003e16442798046803f007c00883ffa9ae32d44fd89970e9a51644ab401f802200642b5801f008e279427984d92712535c4fd90db13961184a8d88ba803f004400c801f008f15ac4d58625128215ec4f789b10a76272a00fc67d00220064035806900da01bc279938929ae32d44e58997225a54c4442887312da26941a488f11e3e262200ec6f71a810046008801d003e00649c4953921b6013402589c313563acc4f789e508ce3e6479486a70e7e3e8a00fc011003244544e1894113f6184c2bd89ef1362270c02689cb29b612442ea8fa8803b01bc00f8483222a13cc00c923f002201ac034804d0096011c024806d138625044fd8cb50c264e8c2bd899713de0c944d88c87127e57dc6ea8ce9017a02ec9b588f1217e08ac3eb8a431cf1004600c801f00de4d6400c856b00d601a4036806f138600744a089fb196a436c008899713de279478f832511e224fc20289d10c6a1c844d5857b20b626c200ec0190c46)) (q (ReplayFast.packedGroup 6 0x23401e8b710c1a2dbc11c8a81113e1ac45b6423996e22dbc18c94d4807b007405682470472058c04682ab02ca057c30686f507ae46cc01e88df09b6435c5e68fe917950aae04682470c1a1bd411c81630d0a1a3c155876d11ba201c156824905e62cd490f916d17050bce0b1808d0472091c15686850d1e1bd430682ab13be45b412486f50eda237440393f31452487c51f42ad8d0a1a3c37a860d05561db446b888128ee2a3a155c3c307a60f5c83a8a84848f058c603808d003a30145a583430b2a1a14347867d0ec21ac43ee889523ba02b4551423982c602342ca86850d1e007433e876123aa08e46038aa316960d0c5a08c0484731d84342808d0d1e16540b1801d047218348d988dd11be435c15583d70492091c5a28807243e2e9a155cfe904ef47fc5a44247811a091cac88a58848f18348d988d7110218d48bb9460847347540b2c7791541058e58e8779163e00543bf8af6821b023400e810d02c6059458e8af72a121bb41d085950d0a1a3c33e87612a0e2c7c306876d11ba2acc4634165821a02342ca86850d1e19f43b0834502ca57b411c8c070fba190211cc16502c600545d44165821a0e8404686850d1e0594a838239048b1de45514239868a165433e87610fba0a9c12486ed21f9059600a8163021a2a144df86b1174d058e00e808d021a1dfc0b19115180d058e1d086850d1e1bd430690d10eda237c3fc877b154257b49e9410d9fca574c7f28163021a05945d58239114a3f946038fe506322b445a58277180908e60468fe50c0a08ac1fa801d06322c7c1a280b50b2a1a14347882710d6221c11c81b10216483c5f742399fca057c9ff83b082cb4c24046860d0dea00740b1810d016a1a143478345079a1db446e88d710d216340b2815f0ef22ea41fa822b0362042c9078bec82cb50fc01e41639fca0e8404681650dda058c18c8af7175618347ba4165811a301c37a860d16e5058e0b08fe50b2a1de458f8ad1068a4764414878d268d04367f280a994ba1de452f408d8d0a0d1c0468b5b0d0a281458386f501520cbc5c6831d15860aa4203860913c102a6aee8685011a281418c8ac316b62c1c37a8b370c124a9a046cb07011a007459b810d13f62f8c54880a90d5e41dc5e184db06861a143b086092366273446f838322160c945c6410d82ca2f82054c609113d0236056801d81522ecc0468b5b021a103c00e816304720cbc5f04239815202345ad816593f613d20b1cb37068627ec5f1860f0dee13643a88b8d07a60e0cad188df11ba2164403836125b6090c283961d014a0acc3838f128153091400e80a90c16165408681631fca30140b28238848b1654054860b003a1d44233840f021a058c12285af07d60acc7f286f709b219f43b086b106a6091c86b911723f21c1c1aa8c0713ee2374ad142478ea21a1433e88df107a36fc1a18b4a848b21944408239a832057c8a84163821a3f94054808d0586103c00e8983130e2dc45cb8b5102c621ac86b88592aba0cbc5b74163815200742ca860b021a3f940468b7102ca22b423387510d0a16bc2d4823910ae216442388df02c647e211cc60b08ce1bdc26c865b0a05059623387510d0a221c442878d21ae21a447091f90b5e058e1af8dbe81530434207801d02c602a434586871fca2f040b1875102ca2df41e983870ed905965de86b1065e2efa0b1c60d0e5d02a60468b550b2a043400e87510cfa1d84054886b10ca21a486b88dd02c61a447f28bc10eda0d443ee41638dea0fb45e040a98b2a1d443b085af1fca2f0437a80a90d22211c46e83530ed902a67f28bc10dea16543a885af0cfa0d7c1aa876d13ee2372046c10d081e00743a885df04721a240b188d7011a2ecc7f28bc128d20f343b6408d82c6235c4328855081e08e4345801d048e1a240198345021a0b0c3a8868509b21fec1a385950c1647c44d48afd0b52140c071835f097a05943c990bf25ea02a404693c482cb3f944fc4163881e08e4345801d048a1a24019810d05861a144408b6309b20aac4e082ad068e183c1e687fb290a425446f816302ca166417942ad8556270400e840f021a08e45b1858d0d1609143448033068a0b0c3a886850cfa1d843ee85990b3617942f0834709b20d141e687fb075e237c15682f390b21e1428185070f46038c05442ab803a2d8c3a8860b08ad08e600e810d0ea2177c11c86cf05520aac5d98abf1fca2f04a3483cd0eda2374403831906c62df2155c797110208e415582ad0db21b3c00e83450ea21a1442d89c1137a0d1c30783cd0ff6237c46e90d7100e1a441b2836108c6050400780ff01fa17b2007c00f25f908e600e8685107616545d9823911ae202a11cc83b0b2a2ecc37b84d9137a27042cd8599003a0d1420787510d0a19f43b0858d11120d1c30783cd13c21db41d788dd02ca201c4dc8365051a050408887b30fd61e0411c86a506e60bcc13a483b803a0d143a8867d0ec21f743cbc10d003a1a1444a88d70f2e47e4405c3470ff7183c1e68dbe8f2f2ecc320872f9fca2f02320c345079a44021a3c92117c5043600e8685021a28141a38a8d16aa0f2c15391090b2a28dc3fb43478d0a0434502801d0ea21b6c320410d803a1d4434285df068e04341f183e10c0e18b432082490db62f8c1eb8eeb04ca4a24a3c815f13c6521236dc2490d471bdc42d46418c0e) (q (ReplayFast.packedGroup 6 0x305a1a9c67f0cfa0a3425e86b486a31a0433e85a308d90bde61480f30cea305a179c4cd0bb90b1614886a6855b03946148291126504e633c8c2880c3053c340867d08da11bca5284a9096e13cc6148c3101ea24749cd405780ae305c09c8c0f027e017e92e8c0c80af015c0f48c0f026e0624606405780ae30840a0813b05e6303202bcc15058a303409b8c0f028630ac07e805700a21a0c340805f11521e0404782ad1815017e3ad8c3100c2017c33f867d0d690b1602c805700a204d43418681034206746168c0901160b1417b8c0f027a040461587810f3e4cdc1a3c8f518490bde081822b22950b160ce8c090116015c028805f0d061a0416287df0f020404179d25d181d0b16341867d069e0d9c16242cb83123052162c24f18310ab60f8920c848b58bc53042399936350a0edc0e31d3e4ad476b963d0a9e146c6574181a45a046608c81db03ae32a208cccbf03c2368a086d4a104b20462046c08d17b500f62d0924c803b348c1ab8d1e803300f411c832f003a00f400c82390bbe1a1401b8181055a02343029507048a237c46b90d70ff22204086862f271504362ca85e90bce1b641628461290602940868161143a5864504410d821a2baa162c5950bce1b34342868f29161a32156c62b0ee908e6342801d007a006401b8e1b0bbe1a1400e803d003200dc0c0857b09be02343028705047218bca8592cf210e520cac381a5078a2ab211cd5fb078a165411c8161239e1e3447082f315c60d145d58409075508e6af48b708303137c38290730c9650d201bc01d007a00642bd84df011a18143828685219a00dc0568173047250cca408461259e542ca7381f9041e0ab41f081810362312c22842ad8b2a1a1434782f3055a16a42ea8bef224e2a52156c86b10d2435c46e8fd3058a2b8c5514239803a02cc01e8019003a00dc38284df20e602b4a3c803a817b4be457b403b8af61c943829556806f007401e90cd006e02f400e803d00321a140468605219a1a3c01d8b1f16161bd43b688df11ba235c3fc88691102559452784610db2520c05280b5059629ba01dc01d007a0064342808d0c0a4334347803b16e22d7c37a876d11be237446b87f910d22204ab28a4f08c21b64a4180a5016a0436b0c8a808077007401e80190d0a023486680370d1e0434197803a821b0d1419786f50c0a1db446e857b0e4a1c143b087410d5e227c54a8eb5153d00de00e808d007a181486683c5021a0bcc11c8bab16a22af437a82b5006d08e6ae885950cfa1df456890c724310436342801d007a02343028019219a15ec26f85df15ce4b3ca4180b505e602941e286850d1e04345d58a8516a21bd43b682a711be1fe4b0c410daba21df401dcaa3054e439200cc03d003a433400c808d007a1814342868f003a043401d8aff179e46cc37a876d151e0f340568b5680770074046803d0c0a006408685950d0a1a3c33e82f70dea1db401d8239015a0cbc1e242398ec229bc80482ad110900ee26d82c323660f548688af7047205cc01d888685ef023430285950ec22c7c8048885240a2d2a123c17327e504362ca88d7110204348048bce821b165446b8881047216340868247151e02b45ab831d158223041978b82848f53d446b410d8b2a235c440823907ae043211cd00915fd043646b888128ee1a1434788dd11be1fe42ca8aff049204340858239146e2d5a11cc17327e62b049ec82a51706586411583e128950436403836506862cd200cc08d0c0a165400e85df0c86006411c810d15fe291c5e7816116ae02b454783d72366237c46b87f91102179c36c9108821b08e4046803d0c0a00640af85df0c861654342868f003a19f43b084db2072221c442878d100e238408682470dea271401d832f14de0ab653c91ff153d091e4438885100e1e3447082ad021900ee16183d711b643448b68aaa803300f4046801d048e0064342868f0bbe190c8e788850f1a238440388870cfa04341a38a1d163e2bfc37a876d09b60bdc192803b11b62aaa17bd50715d60c6417b8aaa868f177c32191cf110e2214403878d11c20434342868f055a1bd43b691b3007602f619795068077177c3268643015a0c945048a8f1d8e299401d80bd0cf234640c78cda855b2f3c26d8761055a0cbc12242ad815a0f84551957b22e62b42086c5df0c861a1434782f3058a2b8c0868a5f179e136c5fa8b71015a0ab490f8b4a858b0f1405682c51c2e2eaa162d1b305890bce58f82ab8efa2bda123c5df0c9a190c01e808d003a396c3158247015a0cbc1e282aa848f177c321864d1cb618ac8e7888720661a1412382ab0786541c94482650ffa38bcaaa82ad05e6287457f8a6f15ee47b455542f384920b161e98a84855b580458f42ab8bbe190c3268e5b239e1e344708e3f15c604340d38e6514bd091e2ef8643239e1e34470864d048e38fc1f08244848f1a1433e83c32a0e41d4944827f04ca38cc7178d5b0df209241628a1d163e2bfca2a8aaa848b541c5718b1f16e2297c1cd8aa2821b2eacae58b82807b091400a803d021a0074056957316dd00f601e8245a3ce08e688a801c807b09140b18239007a091c1eb889f2366237c3fc9109054a2b3c3588acc848f00540b18239049200f4342808d0d1e301c5688c0511262d2a122c605011908e60868a81154200748358244807b007488a8163021a) (ReplayFast.packedGroup 6 0x19fc298863d184e45bc2a38c0b185e171c3d6403580be1a0433e80ef1852133401a8c1702b201c49b8846c80e303bc61484cd006a305c0ac80f5010a0a040388c0d096e12ac1008c31184e1fb44c8900b0fc230841278c18806b03bc614803500cb00cc0328c0e806b03bc614803505072674610403580e2303402f8033181e1a0433e8035185a16942368905248212dc61383771862403c60d403581de30a402f86810cfa0d4c604803509e6146c285846b096e30c4141842d0866308cab8898085071a0433e805f06a6302401a84f308d612ac61384b7186203bc614850b01c201c46068033181e03ec02b95db26aa05ac3eb834f06ba0b0c2328c192c6a302c3998e92806b03840778c2900e2303401a828286a701c460680ef1852133401a926b0a3a44e41a98283850612dc1b2428385060a341b2caed18610d4e39280dd18161cf42a28a3c850700cc6078041087e3b7a077c071181a017c340867d0966529423585a509fa30b460481a50cf2305a038c05f0d0219f40388c31096e11ac0778c21133a0a52077c6810cfa017c0388c31096e11ac0aa8033181e19fc14680ef1852133407b893323fa0a5c60d8c1905061ad4073c8af0fe501c60aa80e700e10ab60ca8c1481cf19f4340805f01ce03bc2354295985203be27e84fb181206ac61640e782aa12cc038c0a1185101960df81c703963054605939f185d01860198c0f0d0619fc0aa8923052a3084ade8c1a80bf01842558c27096e30c42598c29096a30ac254805f106a1ef441f87a90066303c02b80f701421cfc0aa8c0d2cba30b496b926b1d2640342988c091816507499f406180be305c41f87bf0066303c0308c2b06ca01c4606815500ca039415680e71852306c60a899d10623082032c033181e010402b8835006a01941408061185601c46068155108224cc61480ef18161c3c2688c312ac60a2c60d8c190602492a077c061185601c4606815510861e8c41f8849006a0d9c613835301de397c60443678d0219fc1c34071806a20d402f8c1706ca018461588410fae20fc3df88490066303c02080570d061a0433f80fb0f020e1403283671816022460480ef00e230844ce876f1852130c61383878a6a1252038c033181e0a2414280711832306c8148c22870b017c60b88350f7a21143f38033181e015c02d80e101ca3024614899d0f8a5974610834f185a093c28e8f8b18310d9e0198c0f06ca4c1c3de804100ae01941b38c2326563054b1c93312bb20d3c1c2859d085a22c4610436781d600cc607930701f628b41bc8c2118360c047b1924b18620a2c60c43658066303c0df81c703923054605932b1845018602f8c17106a1ef40198c0f00c2303407d85a3279d0d462e48b8081cf03840c88c0880c300d441f805f182e018460a805f182e06543358c2c80c31efc0198c0f0082015c3418681025206fc08091d10b921e046178c27010e023c0458c0b18121564073922901a6083c611897d0602306a02fc83f006a01841a88c2b0b46017c606435181e60d446148159108a1fc4100883f109200d40198c0f0d0219fc1a98c27267612546178531007e193a1a9c835108a00cc607804100ae19fc33e84c321660a0403280df1816409cb268c3086a301842ce82f3899a317a100c033181e19fc25a84b3096e12ac6158c291862309c0ac80f50f4a26448058c1b18420a0c60c4061906a1ef40198c0f00c249346064061907e00d402fc033181e01043418681033a06246048c15011604043c0403f8066303c02086830d0207bc0fc8c15181604041a9403380be08040f48c15029600cc61280350d061a0407e8351037a07c4605803f011e1e043c1883f0f560d8461580610b3a317c17984c318524cbc6134351a41a08060198c25006a1a0c3408c1706a206f492e8c0d06ca30bc105820d0402302c6118c15007e037404780fd0fa21e043c187d50f56576420388a086cb199460b4351982e040c6068033184a466461584b50b460d4441a87bd2662418c60a43638cfe27aa1a9c08f0f0100ce341867f0066131c07b82f718420d8c60b814b20f202848fe8281052e30c460d8c1906ca30ac1a988a911561fac3f08273049e0dcc6068c2303e6040a1b2d079052e30648cc925d03e6317c6068c230b3a10d4a61436380660bdc610925d181a19dc61589ab29460a0414b8c1506ca306217bc29d06c500ce0198c1718520bdc33a8c2a85ef0bdc6108c2909920d9c3aa8c3086cf053c02b86830d020a3425d836718320a5c042870f01de302c604803f005e49ec044878101f204ba1b3c28d2946497460a8c0d06cb48e4127403385ee308433f867d006630ac26486a7058a0a5c60d8c19233249740f981f1181a308c605835d05e2494a019c0f302960bdc6108c2900ae1a0c33f84b906ca47f40428c1b05020a7c14b8043186230641a98033115222bc44680650fd61e5406f82711812302c177809103e2033a1b2c14b0d02132c25f8c31184e0d4c454884927724d2c61742f798521a0433f814d053a0bdc03a94430992309c1b28c1703d243b460a8c2325561ec40f88c0a86cb0d9461542f7985203cc0758c1718160d9c17b8c2a86cf0534340867f0cc630bc8cc9339041a30540978c230f6200a48548c2686cb19d46144363898e03dc03a4361896a0d42127c6830cfa0d7412743558cd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x359c34586610d7235bc45483530f521f2c69b9365133e325c043830103f2033a1a9c66d031e35b21a8c44f08920ab418685d30ce60d1c3ae822f01410d1e6b483751a590c368a08291089a113c224842d1ac6349c09d82d705b20a546a68289071e2074427830d1b061d7433986690cba36046c28d8718860282186c6a702b224cc49284c9095236046c48d7d0e621ae216cd24b06320a3a16bc44f263d0b2e6b08d7306ea3492156c537055a35741bb8d26855b0dd41b98d2084032ec410042958872480a141c6c10eb909ae05a895328fe131c354424f8aa20c344d8932884033c8c5d88df706ee3d0a0ebd32925d905b6268876e827304440b695d881e3074c91a40ef898e4d62047d3b124764a12038c37326061fbc4c24065a6de4b8a031c4c318bd01864c0882115da475496b405f9e92491a02bc455095611a201fc70b09024b2488e84df0c4e14b484380f1099e02142ed9544807b14549364035852e1a9a019c6e505b24352017c519098e03c44b083d925c1003e017805f181a0184615803f00c6019460b8035185a16840078c0903160d8460a400f80c230ac02f8c0d006a30b42d0802f00c6019460b80f500e200fc0198c0f01f60d8c02080570d061a0433f803d001e1ecc04380891092302c47e835301a100d60178035184a131c0318065182e145407a85890a620184615803f0066303c02f8c0d01f60d8c02086830d0219fc0d28c09011e309c24d884b0f06022c0c78c14811f00bc2a380ef185d01c60de80638d021a0c0198c0f00be303407d836300820184615803f0b561f043c18035184a00bc33f80630a6218f461385470a9630bc60580ef011e302460a8d0b033216fa031c6810d0600cc607805f181a03ec1b180410f061ed40308c2b006a309401784c71d0e302401e8089185a302c28a939080c3017c017813900e2018c6058061006a3094a0790c0827301c40318c0b03ae309c0308c09006a309401784c70066303c02b933303d6242428a8c1503f230b44178c2e80e300bc0318c0b01da075c6138061181200cc607805f181a03ec1b18035184a131c02086830d0219fc298854f185e173424d884b10a2214c3c187f10f92022c45f8dcb182a06f40f18c171f4a308c0ac82ef061e0214a868c1a80c7075c6138061181200cc607805f181a03ec1b1802f006a309402086830d0219fc06d80890f121e0c3f8884b040214c4038849b0272125403281251862018c60b827302b203d48fb8c1a84031a043418033181e017c60680fb06c601040308c0901121e0c3e087ab0f02075c613802f00ae080412788bf260e02fc24782ef120209ac60d924b18320a24141424f805e00cc607836300be303407d806118120104340868301121e143d18065182e51c499942018d021a0c0198c0f00be303407d83630082018460480890f06212c06d81d7184e00bc01a8c2500e204e40328c31182e226436394fe83af0184604802f006a309422c9245185e03bc99e4129a61e4b02077c033181e017c60680fb06c600bc02085310a96302c06d808903c201c2030c033181e017c60680fb006a309401784c700ae146407881290b3a3a1c97489610a620f640578707022203bc3d98c31109204e4613845d00c21a6a09cc6810cfe12c424a4129805e00d4612923f004a03bc28c84c709163fd4386936712c248ca077c02f006a30947fa82c301e2017c6068033181e1a5460c80ef0fca1ee43e2835d1842056c48340ef80be3034341867d275e4a2c60d8f631841017e02f8035068d017e0178035184a00cc6078c2b007e03bc6048139185a4c2c61384af00be06844298c170f9204a415640ef81de00fc0178035184a00cc6078d0b033a06446138c17182a12bc459805e827319ac09c8c1681df00d461285b9185a0d540778c0902730b2c01f8363006a309401784c70066303c02086830d02040404587830f8216ac0de81d703a630bc3d38c0a81df00d461285b9185a19ac0ce8c1680c303c428c8459205a4e5c2a4854105ae435201fc02f006a30940198c0f0b8e1724617850f184d00be0178139182d00be01a8c25040230ac2648c290066303c02080570d061a040ac824f182a040401f8c09005e038c04587830f021ecc3cf80ef181603a4042828100c21e4c60684ad2692491c3c38c2681df00cc607810103a603ba030c6810d0600cc607824f182a040401f8c09005e010404587830fda30a40718035184a080461584c900ae01ec140879300c212ec618403f807e0674606403f834a30b40198c0f049e30540808c2900ae00c414a859d02221ecc1a881a5007e32121b0c033181e010402b8683020200c4340800f011e302c08887b31092021c33f9207248606f4617949b26c60d4e298849b184d0a56100829518550d4632a8c2e852b00d49a78c24849f063c614866d185908063398c2881df037c01a8c250066303c02080710a6214d48168c2680e31a0c3408a5a80bf1a0433f85c9092d00d6340867d00be00d461584b506c211ac6068295006a30ac33e868100be12d4236859f185a0d846068033181e19fc0ca8c150202068460b806501de01c461340efa646159c1a8407180e2017c01a8c2b0d0219f425a846b09e613049c9407180be00d46158361181a1a0433e84b508d613cc236859f185a068460b80650066303c0ca8c150202) (ReplayFast.packedGroup 6 0x120ca3d802b277a01da11cc01d047200c400a8baf1a3a0c9419782d90e7e264c27492c1058208d43388e7319a23a9c74e8c5300da036c98d42d98cda24da14ac0c901fe00740d994a307e2110c19a833301260c941978015085a13e44d6806f2166176426493e71c3a436c8009053030a2ebc7e7817d0bf2033c1a8418584022ccc28086791b2224ec5a140ff8886032400e83350666024c1928015085a49740aa88f509f226b403790b30952176470e819303524c442ff9001175e37441008b3327c60804280954f0cf232244f38e5281930074049875d0e7e242a049c33507ca1b140c29401088e112c1dc833507ca1b140c29401073a0e54223844b064a0cbc00a801d0126176407f816f2002414c120829524ba16e40ca84d30c3a045c16c8211042a032498a42d98c961a7c4a64295866a0f9436280930bb2112c00e8185073a0ccc2e0944308f60a540b7861d0c8e127214ac32f003a331c4868b2728d9024e0c2833507ca1b141ce8395088e112c192832f002a007418682d9068e024c05b9251004204bc10889f1129a0a546278351998e193a1a3c6c528024e3c3ac834702dd0c361f286c5280238741ce8395002a04843ac8029004e0084082829906a24e3c06984a706190d460b7862d0912180426984a70c8a0a5216cc44b003a06ec19a83e50d8a0614a008e1d073a0e54223844b064a0cbc00a801d05b24e3c382852909920d1e574849c85b318b416c81b1293e4d440ba80cf129a2a9449b86611ced061619a83e5073a0e54223844b06660c941978015003a24cc2bf873d0e6e255426384c102de444cb248185068e0c3416c81b129da3f54a8385c5283a2942186c16f032a4974186434782de53a42e08195061b08444f8864f13fa17145284185830a17040ca83ba830b18b40c2817f2a5d0b660d8941703750a5655290e0850b300400c8bfa83d31c142924187979230046d4876d11ae061c5b58bbb25ca2b2a00ec44f052a0ccc2248015064a0cbc142801d089a08bc115874509f201bc3ae940109920ee486d810720a62d0c5528f58820f041c0f44295803a0a52156d62d16910a1600e8285052b2d2400e80152c590a16115822f003a113c19984f9055a01bc3a2819d0342062470e875d190a17fc26493e704f6315459941078eca041c1eb83cd14e107a653b8b2107962b7a087c9890c9d041e5338ad281ff11fc35e94a081531c4c1ff8ec322e1021e4d6875c803b0074226844903120eec1158087003a040c0c481a102a2113c224801501520c9427c874520021d7410085d92cad021e00a8449089e08ac00e8189020606840438107040203ee1809000810f08ac224844f003a040c07d844d01fe0baca838329010d03fe07d844f045600740c4810302a21134148900106320c04a83806f0cda33ca07dc01d0456040c0c48151089a113c22480fb0cda021c5b3830100de274a043c01d0456040c0a8844f0892021a07dc44d2341021e3368f0d00df0284499875c803b08ac224844f089a007400a808725960f7403783bb07720f7c8a093bd05d60a540c782010ed62c7a043c1e9077500760378087063200541569507241a00742268449089e3cdc0a0842d05d6378c16c80fb052a3b8c536810e810f0054037844f089203fc2268f37010e4004784826d050a0cbc16bcc03058f1de46024285855a541a07fc44d089e1124186801d01fe0ab41ac8aea81ff0ab400e8359028201bc0798449085a03fc0a5918b004e03e413f810f0f76207c0a0838f26b60a04142828d010a3b4c79386c104c503fe8008087055a0aa400e8359028201bc224842d01fe49543dd881f071e0a343558b1a81ff0d243b18359028230446e78285071e20643da8999021e044c53d8da301fe42640c787470b4e37da043c01d068e005416382ad06b2021c55d42c780de11342278449058e2aac14a924b05ad0d1e00a8abb241a01bc22784491bb6113479b82ad010e0f34507812515890ab6226844f06d9021e554890f0ef20cbc553406f889a112403781e90776021a037c449089e1134156830d010e0f74037841707c6589c19781d995562b441eb8a6480df005405482ad03b211242269001010e03cc8d58333089e03cc224822f0e8a1d7485989331bba331c330864f1e2201bc6f04087855a021a186d00105af483417542ad83b211342278449064a0ab416582d7241a376216bc12303be0bac1808cec8597005405442c7889a113c22493ed05ae0baa156c44d089e0db40ec801d055a0d7c18c844d089e0b1c1658ff9241a414c6e3837903be3b3c1808cde85970c6422691732a0d0b1e18c844d002a45cc4fe42ad864a2c743bc8015163d076600e844f055a0c940ec8359058e0f741f18bf6858f113c226801d03b20d641b68a1d08262baa0ecd20d089a0ab400e814106ea113c224842d05d6379418082d7194e0b646e38dc9051207640c58c4525d620749ad41d99b42076450e42ad86ea0074226844f08920ab41ac920d294e492c17542ad889e021c1ee8aab082e2872043ca1114662aea00ec01d0456483200ec44f08920ab4186844d05960b5c16c8351003a34bc6b5401d855a0a4435381591266249426484c309520d1c6ac8d350e62021c68f801d1a5234ac34584550d7222ac3f0884104a211ac16384fb1876069469840878e6203cc1ba8d491aca)) (q (ReplayFast.packedGroup 6 0xccc0498015010e032405881af08860f841e1862d02ea06f409a80070c060cbc192842d04fa1b0c095822d042a0844186862f0c8a17c405c9315261e390c86d8dd12ab21c5c13383f91cba36a4580876d11be21842038257901219e43b88e7d04ae01b42bb902e880f3c34599910516690fe66e883551aa6415c1f587db2346038463c43eb9d0239cc6a1941b21de36da1aad5931f1d04ae06480b1088600740498015012e021c1f083c30c5a05d4301832f064a048c0a7812b0eba1abc35d87352a7e444c956862f21c239746d48b010eda237c46e90d710e61dc45028fbf20c22faa043c081000e007419a833301260cbc19282390b821d740ae86bb090a4b9c01280290056556416094790265001e19a833301260cbc192820f000e08e4043420fa73a25dc03740078192025c00e8333012600540d680b1032a18b41c28557257e193c2989289064a09e41d085df0356497421681850e7626b41aa813502aa30cc03583f91056040467d820f000e1f3c3e687c30fae049c52183771995083e415806b13b608360df867319ad0616a0083be8193025c1998093019206141f8811b032a0e1403789ad0aae50048a7418581260fc41b640c987e2024c1b680c90eba046c4d640c9803a0cd41998093012e083c0c2832f064a08341b6810b2b06180c00a823911ea436c064836b0c5e090c2e9838508060fac203840f153a2d0c5f58bbb11a22daa207c75f0e920fb45998b55177a2eb45da83491189101e5ef8b5b15222cdca8f8ac287db14f48fc43eb97822f3c5f78be32aa23002054c0b501510f8e3b18ff687bf105c82f436387660d8a1aac55d06a900ce370803287a7138494b43b1803a56521d6d04d13a90eae00e88b484ab09540564387853e24741a04385803a11421bac633253d0d9e84f89f086cb1d8443b4363876e25721b0c4331c790d56075925a868f3d4413342d98dc613da04cc0991099083e049801d066a0ccc04b80b1041a0db419287050c42065408d81ab0c8e336427c89ad00de5254264875c841b0db419a953f030a41dc08d891c830b0054a2c862c8163024c00e8451083a025c19a8333064a0cbc00a80b1041a083c0c28645040618b411c875d123a04740ae42038e0a15ec9c784df12b2539ca0a84a2830b02c404b86470c420cd40498325065e06147e68e26830b024c00e84510162083420e8403064a0cbc0c2900304062ccc5a28aaf14f22c8c3ce8b348407080c33c8f391e2e0ddc6f442039cfe36d41bb8e70830b00740498451083a0612058c093003a114420e80b1030a2ab2064c1750191061619780152a0d02c6049801d066a0ccc04b832f064a05140588451083a1cb400a873f1266133439e8737227226ac7e6813509ee444c3748f150a2a45046d28621176e541c74b8f7b1eca3bb461c8ab881630cd41998239003a114400a87251a36571c0428155016215eca9f862c8163005468d841d065e159410180b10d7d0516713849c81930cd4064875d0c023f3470e40c9864a0cbc19a801d0e6a1cec88990d519b206c2043c11d010d02c63928325065e032429180b120ee542c61e82c081931c941978a3929b1025e00e83350666024c1978015019208e404b8451028a334c0c290ab036a2ad416c841d29c6081c86c8bb72a0e366c3388e9685b3024c00e809708a203240a28335066608e46698185036a07fc55a90ab065e0c94800842b193a05fc13d82d91af2436c28c834706a7256c51442d9803a0cd41998093012e03240a2823919a606140da8451064a10ac55a90ab193a0edc0ff9001002a09043fe92c105b20d1e494941e85b306d40bf827b18ce25c46cb95e512b62b820c2c335066608e41978155280e0b649c141458126007404b8451066a0ccc0648239064a0054216836d24ba055447a84f9135a01bc85982d921b638741b593b7036e2ad4a7381450856193c497827b175e34646478ec9283e553c0c24145837a05d41038bb7175e3b240a28d19191e061629990c281ff03fc338866d1d2103fe74a86791edd025e0648093065e0cd40c28097029e0b649c1812e812f025c1978325030a4004049801d08863bec064820127c603fc928834681ff4f8c07f926125da0d1e1088a2881ff4f8c28c88d506a24bb4108864f0a66288204bc335065e0c940c28093003a110c77d83f101fe0ccc0648239002a025c16c814f068e0d463aa9076868f4bb410889f12cb6292216cc705066613e403782958992504c96e42398bb2176c0424097816e3e2c04b80770bfe2ebc2ed8c56830b0c9480080c9052a176c07f8093003a06cca518d1d02be0fc41f0844307860cd4192832f0e5a0054216823904021b0c16c834702ea0d44a19830d1666436c82981850ad61cfc782835315b62d2c6df88df10b20d84053836320f60d546b64363a8623b2c7568e6b27950d866328505158d0d5605395db20f61f647ab8f4b1e1e12dc47f43539e863a8c7788c7b0f5e36121a3ca1f1416289c4ff8a2315620eb216cc1bd22a6427a11cc0c9052a176c07f801d0366528c1f08443066a0c9411c943306a20d1c552915305b10d46a8b81750c8d0d1e00a8a49193a4aea16cc1bd193a195c73b423981920a542ed808101fe024c00e81b329460f842218335064a00545d7817502fa033c32c8aa504720ba425182d90a8e43d2186c5db0102) (ReplayFast.packedGroup 6 0x37c97d829f05a60e1c821842d058606f4048805900b60e1455a89951c52370c080838f260a20641bb87e11cf6092c11a9092870f3afc0718c5b01b2037c14f834105c20b7416192ed065e4e3c46c8fe5070e3a2474b843b1cda0d5c06f8ebf01c6316c06c92fb00b2016c48e838f01ca20646e18af90f6a495476481ab1a8d0e1e3ad849c86e3016402d835723f61f8440c843b07110d06976833b030f4e3c928415386be0d5c6a381531d11039674b805901b20824b1d814d02923a947148e891a7a351c217905481c3061c0708ebf01c6316a070c0e501c2322a0c3c18708ca037a0c3c34101be4bb4392818681bf344c75f80df19b5061e1a080d9070e039468992ed0122061c17082dd05a623647a783711fca047c0d58baf1f610e1e1a080d91d7e037c66d92ed0122061c17082dd05a623647a783711fca047c0d58baf1d91061e14e8337016e0e4c9c78417030d0d061c38463063a0d02231c38701ca038c62d889701be118c66d43879d7e344c0708c8b070e119644b8463853a0e549fb91e323cd0e1e75f8d1301c2322c04882fd0612036418e80b70a4619c47d84341872a0a7406c83410e4e039406f80e319b6316c04880b70e0a1d041cc838688b30fec1f8833684fb064c13e44579f6a19cc7d84451953a006454c444f8b26448a226c74f08ad11262ec8b9e87d30f040cb83b8806304dc01840ed81da047c12b83e9077e1b94a008c8322621d5c1b543e981da001c0b9811b07d2247435d832708520ee4898836b0eb609f21f4c17301da001c0bf819507d2095ca008e1d077210a4aaa827b175e192c21ccfb10cf23b22076c36d06e203b4b278393082f265c898440f824a01aa076c37101da0efc15c8a7f036103b61b8825701da0ee43728c83226103b61fc83b704ae1274777953281274434076907301250e461c983910109095e12b83eb8732046c1b6425787d6244c12b4407abe62e5212bc95521160fac00380f726f6446c04283b9077e131c62c816f04ae17d408f862c87d70fac1fcc75906d90af637382bf057a24e21f5c155099a45aa1aac15502dd0d4e14b8a68808303dc9544031808200c488843518b26232424885d510bd0cd68c49046866710ec1c7430d94d24bbc1828707270d07765fc801917fd046608c81e303ca077464f42edabca3b841af8f3c852b384c79a83771ea909f60ca816e8017169425b800a84af17040b7817f0c5908b66cc8fa6839732546998c9303964082107c7050529080e382852883b757fcb018bc0830f137c39283f1066a0dac1b88393035623da0c2c6a92bdd05167af8ded03be33d2095c70705d903565d18b9d171a45545be40c98922226c47c40b980ee08f4a6993bc8163138c4b185db0c31025e0cd88b68127035439288ce810f021c7c6865d1f11021e33986611f25001e00e8335064a10b40498097000e13cc04380b1193a10ac9c5838501aa06bc0cd81ad0c4204ac65b827b1d4a33fc6c38bdd18f902c604380070e0a032404b801d01260cbc19280b1088606bc0cd81ad0c4202e43ae89ad0e6a05740a286472226085a0a2c6bf0416080a05cc325003a001c06480b10886025c0cd8621066a0d443238714810f032404383e10161021e1998325000e09f40648097003a0cd4049832f193a4e2c04380b9088606140c380d5155a05148cc81db0c42190a0edccef2042256c1ac8ae0830f05148cc8621176e0d4a0c2c0b90886021c1928007003a024c64e8097065e05140aa8195135a061205cc09307c20e12043c0070666024c64e938b012e0cbc192939d12aa14542858583041e1d7496084a5029e0af415f88e7005a0d8c084819b0709001e0648097003a0cd41998093065e0c9400a8007010e4e7451c806f0eba020409a89930472053c18685311a3618b412b92c12a7e45044d8812b0172110c4d185568173369461f842d070a066ca4989f1274a0fac05c8c350fb63df468090c318fd02e682b8db31e8d021e00380c9012e180c00e83350666024c1978325002a10b4396808709f226b42548e1d0eba500487982392166132431690db04fa099c12087110c0202e41e183e1088606bc0c3953f03b639746d48b010eda48dc3b88a0511be237442c8869045a519c7e28bfc845b2fac9c28bc483b706f46a7835520ae076c1058c3319ce08b4ab686791a7d08b63ed94292421076e6a78d1d07f1061e199832f04ce0c9400e8335025604c468e81db030d02e60648093070a02c41df8556810f001c04b801d065e005404080870c5a02e411684430aae05fc0d892bf24a250ac2f8864f298e539a116c081010e0cbc19980c9045a095e12f90530056120c86d422d845a007419a8093012e021c1c2819b035e0c9405c812b026a020403b848b03b71cb4870919913e224ac34f80d50aba233c2ac86790e7636ec6298ea71cc6076c55c8e9a845b00741998093064a0cbc05c812b000e0324870830d21b6099c0c3ca1d283619e46c08dcd1e8104ae201838507c22a9205cc01d066a0ccc0498015012e021c31681350102001c0648603065e0c9421681bd016205d41e183e1088606bc09586df0dd61c0439d826709161d746a7953f0c02053c31782110172034c0128023093e09e41fc8adb1cba2c043b688df10c208b478684071666061c3688a05162a2b82116cdd11a9e095a095c097003a))) (q (q (ReplayFast.packedGroup 6 0x1464263807505ca3dc49e08685055d01d606c80712a5a14c426385191cda00bc02e807520463adcae2849508a61a6c2424075a1aa28f416192e70d0a4eba02bc071005e1cf439b92cd00ae146451e91a908b6019202bc02f1d9a01c439b873d259a1cb402e805b1d5e01d473682dd00ae08f45bb40758d16261407386b880af0b7421e403d80e20364177803d00ae1cf439b832506420c749669321012a2ddc7fa95710b060adc752810d0575015e01e8e89030a0bbc02c805b00ae0c1c7528373013609d202bc03d030a0bbc07d8071005e015c04184c1098e3abc03a82dd1daa4c8492c85690b0d015e038803d030a0bbc01780571d5e01d414b8ed524d101d6038802f1d9a39b419a95ae80af03ec038803d030a0bbc06c85192a5a2b5c342805721aa1a5c736833524a5015e17782dd047e0c5a01ec18505de03ec03880d9053a0b4402b8eaf0a32131c4ab808500ea225ca96803d15ae429c34282dd047d01d618e83d880af01c4168899d00ae1cf418e96490a3a22da02bc461133a3b1414e818505de00bc766805b01b2077c13887ed0fe61ed4420885300ae14c49968eb70982255c03a8d471b86168c9264057933a3b14038802f1d9a036466e8ec90b3e163c75b8057120a13cc342868b0b164edc73641df81f609a4038802f046a08dc73682dd03be10f2168c0710e521c9c44b8cdd059f26740b74185805e0364ae281850a921c9c2c742bb9d5e01c40178ecd087a39b434582ae830b00bcae284a1098201c40c282bb258249a2157ce6d066a25420efc3f32c3d061601795c5094201c478384c105de3b3406c8f531fea2ddc28f851d1d5e0adc17d86991d4a29ac736868b021a254419a876f116d04361b982af1d120a7404240fb80e200bc04880fb2b8a1a84250830905fa3c1c5bb40fb81f604340c281de82db0ddc0b641df80e24bb42a280910d424bec0178ecd01b23c1c90e92511fea58cc28e81df15ca3abc19c8ec9052e300c00a8bd51cda0cd434e935d0d162c4a0c2c10d1d1203ec038809105fa0c145bb8ea505860b741b98e6d066a26ca086c07101b20614048829d021a077ca15831905ca0b3a0efc51f0a1a02d4992833a821b28e4286810c830b03ec03880d9030a1cf40ef9427059f0b4c0eb41df81220bf418e8b76830b0a74038802f1d9a016c06c961f277e0cfc16182e505a602d473682ef265208dc8ab82711d5e1fb4094c7e1276103ee03886dd0dca0c240eb40e589824922071d3671d5d026e3f58817086a0e32038c0711fca01c404d802f18b614bc0718ebf1d26039473d95c505ad039662d80fb0a5d026e62d80e31d7e14bc396831d0e0e1cdc88993290a9615fc16782d1127e39b474b815301ca00bc766805d00b65714b1b94e10d6d01c662d80e31d7e14bc06c80710dbe1b8c04e85451ca2034c73d82ef060a3a9404d872d0642128462d80e31d7e00bc766805d00b63adcae286b711521fac9428275046a08dc1b983791cda3a246e182f72769026e62d852f00e2038c75f85450dbe1b8c7288e7b005e3a4c2c38d9f2442497c75b95c509e614242858ec5002a3abc764859f17aa14e42de85c924ba370a038cc5b01c63afc297802f01b201c404d810d06762d4c19c89111d260a7414b842d1cf63a2473695c5046e04a41b983771d4a370c4ca82092a8d04a602c805b2c8209ca086c57b0251026e0388c5b01c63afc297916f1cae4b0404d80e5a28239ea04dc02f1d9a316c0718ebf0a5e4b0498785310e5a3adc02e805b2b8a026c35b88a910924cb424a8eaf08a64b8a04dcc5b01c63afc29792c1261e15fc298809b0e6e1cb40178ecd00ba016c06c86850d6622a4424932d092a3abc229806509060a5c02083472b1204341c883dc80e3316c0718ebf0a5e00bc766805d00b60364177830506020c2417e93251d4a39ec9608e931d6e5714038909114623f9c00a85311d5e124c99686852c962142038cc5b0a5e038c75f8e931d6e00bc76684f32732146c3858eaf1d92115403884cd1d8a167c2d888450fe24a1411a82372bde39b2038cc5b0a5e038c75f8e931d6e115401795c51d9a016c96a8531265a212c42888410fe2518c94282751cda08d41578185280900be03884cf01ca00bc62d852f273a1cfc14f92d715da0c2417e854520a21b22017c0e500e200bc7529321273a2bb428f9570805f0394038802f1d5e4c84267939d01421cfc14f92d715da49ac394851f1d9249a499282f919b639ec1578311135605546e18d4703be2952188c071099e1cfc93588b686170244188830b16ed0cd67368e8906ae38840d48e96855f0de41b98dc3029a3a2211fce6d24a6054c74b889703523882072c07101ca14bc62d82dd0e7e133c970833482db370c1048ea481cb01c41c3871301ca4ca496b40e5870e01c40b68c5b053e028416182af13624c3c16782d101ca39b474b8dc3047e39ec61b8d470afa0dc21c3caed00e10dc6744837706e105b617282d3016a4ca4734407180b23afc06f80e318b60e1c1778301060a39ec752846305ba0b847368e9702da3a241ab842f00e105b606c816c880b0c14a0590a102ee4b2c20288e488c70e1c20bc0df06123afc0718c5b05fa494429183938cda3b221c3c29f01b20e1c19d8007066d0e1e06c838702db05b424e43879d7e038c62d82e11d2e0b747368e8906ae) (ReplayFast.packedGroup 6 0x2d4494e88290f1a28fc5ce839b1fe256b45c6416daca600545308b3082a71c645d34129a2b2192a093c2a707962272089c6351739043603b9607047a4ef2083c249108e201c68740fb82ea2862073c0152add00f63b0803c81c700645d140e189fe31c47a540bb8e362e0a047c08f169102c61ba86690a75026e16e913c81231874058408f8c7e1d7c6888767007901d605a83f5036e08bc1d5407181d207ac7cb405d8d5250aa02cc2390b7d015e0b89438809b02d4ad8403d8692104c2cb88cb0bde165c36a402f940206040268cc8802f0364038800d1d7e037c048801705ba0a5c8d4802f01c24ae4755870b06824c942898392805f003406f8071002e0b7404891a9052e016402d80d91d1200bc1a7805725f648a401e8301060a51749fb8e7b1d4a1c2c21683f106e657bc98192910056205c3f58476805f01c400680df0122005c8d484f3052e0b7475f802f00ba03648298eab04be01d4342911d0e160d0401387ed264a210481585131d5e3b2433384711d8a1694a038d4680af3a2400680df00e2005c16e809123520a5c017805900b6036402b8e97032e06a47148d4728a21ecc3f5807508b20fc49b482ef06020c2417e83050e0a39ec2888ea5087a0dcca2b4075801a005c14b807105ba037c02d80d9051e3aac12f8e7b068208d4177830504de0dcc7524057837a3a2400680df00e2005c16e809123520a5c01780d90786015c03a828f1d5639ec1a08309060a502c2918ea527020dcc0834075a52223ba02bc3c31d12003406f8071002e0b7414b805901b2407c0c191311cf606441a08e2905de0c14752842f07460dcc98188330831005e038800d01be3afc0178ecd002e494402b832f0e6215dc5df405780e2003406f801724a20b8474b809101b2015c0678ebf00ea0cd47f293dd06d615dc28b407580e2003406f925105ca024406c80d3005e0a74837833e802f003406f80710122036402b80d3005e41dc03880b5001a037c04880d900ae033c0de8e6d005e3b3402d89111ee2234c19c8e7b1d120cd4216823700ea205c40c87eb0fc24c4c3458eaf002e370c1048ea5021a09cc46a95c4802f01c487780171a8e06447144075801a037c02c805b260605b41c440579cda003420b800d01be0c240388ebf063a02d478380570aaa15c202bc00d01be01c417282e106123c1c2028e9705860c0473d8237060a3a94177802f1d9a3adcae2928516da1fb41d187e11c524bfc0c88d46807b4bec17e9229063a061a00bc05906ee040492b87c7024d003602b8071016a005c0178ecd00b2036416e82e505a639b4adf8eb7001a066498081ab1c524b847628d471d5e03f42d1868b178d00360068e7b0522015c03880b5007a00bc06c80751d5e131c941827880eb3b2406c805700e202d400b82d305ca56fc75b803d001a39ec148833f085a0b8474b82dd1cda0b0c0178ecd00ba016c345845504f208d412687e90fc620d4416846b120a185c167833507b500f602b807105c2015c03880b50586003473d802f1d9a016402d8e9700ea06640c88ec91a8e0b7417283031cda28f401e835f04a21f943dc81130b3a16940714075801a39ec03a830105fe085a03ac00d1cf60c0c7148e9700ae3f9403880b5001a39ec0178ecd1e0e0c0416e82ff063239b47528fd1196e0f2401e83a3145d015e00b800d1cf601c4148913d06060be492c858700ae003473d8071002e0a4489e830305f24c843749341098249a202bc00d1cf601c490e830b2a0a075a00bc72d001a39ec038802f1d9a017402d82910e6e005c161831d05ba02d47838e6d007a1ae445587e1049a08d413c403d8d0a1a2c7db8eae802f1cf439b92cd22822dda006c071005e3b3402e805b01b200f403a8e6d002e1cb439e8737259a003475280571fea3abc34586b911561f849898335088e509a02bc057005e3b3400b872d00e200f403a8e6d046e017402d82c305a60b8449f8e9702a6092c3f488af0d6e229cae24057805e3b3400b80710e7a1cdc966872d007a01d4736805d00b613042c184c72b8a50ac75786b7058604a4455400d80e203ec66d80170e7a1cdc966800d005e00f403a8e6d1d9a0364178810d0982160c26395c528563abc5bd868b1591005e006802f00e203ec66d803d00ea39b411b8ecd01b2005c75282f1021a130426388d31d6e3abc161808e802f00bc038803d00ea39b411b94f91d2e036400b8e8906ae016c02b82c304961f8440c80590665015e038803d29f23a5c01780751cda036400b8e8906ae3b3402c805b0672234c216838f10321f8498986850d161e64757400d805e01c407d8cdb007a01d473682371d9a016402d80d900ae0bc4752800d29f23a5c00b8e8906ae026c19c842d0712205c40c80150fd61f8413993132b8a1a14345872b289a1464757409b81f6336c038803d00ae0bc4752800d29f23a5c01780751cda036400b8e8906ae08dc02c82c30715005e14e8016801b03ec66d8057017601c40178ecd0e5a003475b809b05a6229a04dc02f1d9a01c439e8737259a00f403a8e6d1fea3abc34e868b168501d616e829714fe4c8489e8a3925821cf428c847280af00f403880d900ae01d416e95aa80eb015c01e8071005e3b3473689850fda1f8403a8eaf0d164ec498982c31ee20cd203ace6d130a1fcc42987ed0fc2015c01e807101b2)) (q (ReplayFast.packedGroup 6 0x75c318908b0efe3fe45ff9155177d091688a80d5048a18a4a9095392b8509160eb8fe5176627ec896888b21322d6c54883c7054e3ff459b41d7a22a075c05d8251048a2c42128c0bb296a093a122c0bb17720914127c77f17f1091605d8fe515320f441a78bf32a9a535c5b28a631409075e7f280bb0d0a075c1d08245069e2a640c28126848b1c2405d94ab030a2c320ebc70901761dfca558ff907de06145b04111830a300a07ec0fd1e16044206ac1d7048a00545c683fd1ff20914125863120ce02ec00a85d501a9092e05d801517390916a9081d6820f1d448cb40fb849e0c4a05dc0bb01f602ec31181751fc6188c7f28107002a09145e18bc5175a175430895390b0e15c47d68fef250d0916311824504960936a9c8a1a8497188c1228107049652dca9c85710932135c8b295d4849752bc31191591fca457c50242458176041c00a81d717060ff4311817520ce4e045be8b950c362e8caa88b8c846f18dc1a840bb8c3e08dc00a8b7d23062ea4378810701762e0c0eb8a171fca4564311877726ba2a145a88ba3171a1d8c15386111fd908de30f86232a721dfca578b1d048a087c0838237295e45641258587002a10945a48e9f07063d041cf92128497041c2b842458c4654e400a958514b908feb1f8abc846f00548ac801283d737ac5ca41df90ea4112009c24500262c8c2048b3083af00540738af6820f188c08341ab8d2627c4339854f1255061e15a842302db513ca9a8ea4820f05b408394ad030d065e2c9874f07c5061e00a8af682db54e43bf8107295a2c72083c6232a7245644e8810701ce05b40af8b6f14ba10248fa882510222d248f78bec82db188c7ef416b96ca575c5ce40c98c724722051c0a3032e1df40b640a38efa065c5d381970efa0e84a8e80c9079e2a148ae8ba30ed60f0c17782b508462cc405181bd04da061ca3786af1e46204c1c0875d25220db476d85d30b6a4b4408581a10356090c5c68dcf00da318c1f6813b02d5028e0518197800e0322051c0a30efa1d941d083c502db2cc44008ba68147032400380a315620e84177842b0efa2cc451f83990262464c5d3826d1b9e04945ca40a395620e84177842b01921df40b68385166228fc0eb876b032e2e9c1368f2303be028c73941df84da199433b86791e4246640ef8201032a0db20efc21d1ee61a4c0ef8da683af0e8421583850efa075c59841df899a1e9c4f841d7a7da0bac0cbd00506d505b61e18007166228fc5ca83df174d03263bc877d05de0e843b28ba9032e533c0eb877902da2fe4064953f179905b63bc8c0305de1de43be8ba9169210443b28197299e05b41a482a90ebe1c841368bed0b2e0fc411582f50ffe46c43b4880082db2d241a483a114ba10ac7ff83c3070903261d082ef032e05b43b294cf0ef22d243be8ba905521c8c0ef80c917f20fc411581eb110e40cc17a826d180507aea938bec81931d943bc877d1752065c0ef87230a622d241f8822b02ea2fb431b81eb21e20f3c550948d177e15c426b80c9180507ae41388a511f2300a0efd4cf05de0e840ebc42b07e20e120b6c765299e1de43be8ba90c122fe41f8816d035310ac1c241978ef22d2458e83cd1002300a0c3c41105521aaa0c0d62b0df602445df41718c6e2b720b6c6130c2a1de45df953d17c1049e161834f002a049c6849068824f049c0b6870922be4274311915f0c06039c3bf8bf9177e2f84b0485950ea61bfc15383d10752209c41288290b1a1fe4434878d106e0b24456865d0cca437c2d6416dabaa039a0a9c1752689049e073877f16dd041e3bf80e7802a054c51f8fe5069e2a140b68b9d01ce2e34071839b0301039e314915f002a18a4a9c8ba902a628fc0b68113173a3f945428107069e2e8c12480e7024e2df430385751f623c0ca668590824f00545d1816d173a3f945428153147e41ac8348b5107860d14153812723a5039e04185d901ce099c7808e6d0cd63c0a0b6c1070c4605b47e094b71c5505b600a8b95002a45645a883451fca2a1415383cb020e188c5c6816d02be0ebc41287631d6a2e9a0b6d3c70bfa2df45ca95431705054e083801502a62e74311948713a205d45be8b9517065394aa18b8c82a70d3c00a81532a72061431480e282a700540c38153172a00547f28a85175205b45d14153a25e00545d48171002a3f940c38ba702a62e342ca8753150a1bcc15383450ec61364a8a41879fca00545428b5122b20fbc0b9945b20d655345ce8b31148a2af45be8ba90ec20d0c3a98595054a1c746f384d92a2a2e9a0c2d5390c5604a67f280152a721aec86d862904a64fa4264904e820f041c897812882a700540a94129820e00540948181aca62d42094c015171a04a45ce8345172a00543a98ba70cfe54c40b841298ea60054094862f22b227445a88b9517061d8c1a285d5118a2e9a083c01502520d3c5d18107171a038c5ce89d1172a2e0caa88170820f16745228015174600540948fe5150a18a4a9c8ba916a2041c5ce8b9502db165c5a68ba6820f0f2c15383450ec618a437c87510cfa00544e8817501764d1408394c482533f9400a816d150a2e8c3a8812916a20d1415383cb0c96188c0c08c85020e057ca7b4181802a2e540b6812916a22e8c3a8867d1fca2a1451f837f14062cc20b8d11516f905b6384912102da00547f28a852ca6) (q (ReplayFast.packedGroup 6 0x187452644ab82fe45ea1cfc615073d095612a80b519591286309860917b1127e0bf829089370074aa94499800e058a068d54701a1125e9f48336832f19f40cb449580da19c410042e785ce06ca19ec33d280103b61f380ec892718e495e44898dfe406a23fc8a3208911de00984251d19100692e836c87ab4a8c16941ed81aa0b2c31a8bf881e303cc07841d783ae0902095ce09189237fa078c1ed18be0bcc095818928fa03c41ea84730802497410d4473898613449d685631c3a0352200c1ed18be1344179812b034251f432380d51c3a4dda1eac1ed0256068447a819d031251f40fc8c5f09861344179852701aa0af42fd890d176e3152175c40106150af696982f083db17640a8812b022e047c0c4819f01e223d406a90db123a04bc01a82c50ede24fc4a283bb07d20ad41758f59168504ae0cf80f10eb20e12078c19f11ea0074a3e81fb03ee06840ce8473124a04ac08f82f327d223ec078831d27bd03c60f681f703f657ac19b82ef01e238749ba40f18a4e0e2c5db8e5b191e384c68c8c5501e104ae4928473003a06740d0947d03da07dc0fd81bd11ea04ac23f90db09124fa419085fb022e108c15e853121b211dc24783d5153a0fbc88143d5892612541ea82c2892b0f6c8818af289270f441eb83db22060dfa247ca7d141a0f44203447788ee24c453e8a0d049233847758c5d274e3b9215ec2e9057a0efa244c01d28fa07ec0fb8473025605440ce81a1010a23ec19b823927ce108409083e9004e22f41c58d9a88ff23d40a88035052e1222095c92502a2067447a893f065611fc0958489a1b61764262447f899a500223bcc771ef23d949d38cf688e7007406a43c98ef2028c5b741e187922b3a093c241024e0bd2025c1e1009511c647a827c825b0824096446f82aa24ca236c91d22961d72235ccab1a0d11a62129555085111962bf89e8838b07146598e3e88c7008c01390c488b7119c90844558ebe46f200ac015299d0b1e00a82c688a30054ab94285802a0a120ecc01503b10ab600a82ac886b005451d43c5802a0f12217c0151a35106600a8b04882f00548634405802a5022200c01521910ff600a940287e7005472e43ef802a2a1a1f6c0151d650fa600a88c287bf00545c343db802a2be21ecc01528450f2600a9624878f0054b1641db802a076a1d7c015282d0ea600a94de873f0054503439b802a4eaa16fc01505bd0e4e00a960e8723005454d438f802a541a1c5c015175d0e2600a9106870f0054476437f802a2e821bcc01513f10dd600a8c0086e300544fa435f802a2a0a1aac015131d0d4600a8b2e8683005459e433f802a2ce219cc01512fd0cd600a8be2866700545d2432f802a2d2a18bc015169d0c4e00a8ad0862300545c9430b802a2dc2184c01518090c0e00a8b4685ef00545d542f5802a2f3a178c01517810bb600a8c0685af005455142d3802a2fea168c01517350b3e00a84008587005458f42bb802a2c3a157c01515e90a4600a862c8517005457d4277802a2a5a13ac015152509ce00a8bf084e3005458b425f802a2fa2129c01516d1094600a8bd0849f0e7cb118588848300545f7418b82a20d5209ac2ed1aa9003688c8a7280171c9c38282b920e6002c3a08527063a02cc12383e92a0600341df87fd0316090407690db2541003629381a324c2404432687050e821d5445b400b8e0a1c9c15c901124c2160c2c29259001610844e3864d001a0ed409a81b302062d640c241358b0a33549178134801b0034126d22f28fa04d6030875c801b06ec4a2806112ed002e15c872724b2160c382907309ca404493083c1228a091c15c8727063a192448493fb0c86251439f8135031a43ac0c9828f030a294c338800d18b63b347578d471cda0a2c005424b802a562cb074245840a58820eec0150c722fba034c1a100d1075e00a8a5f024a2d2a0c2c0e7147d04a63828978824f00545688b4b11f23012088c0150efa2fea073c0152be1035600a91e681772cec3188b3e802b03547f281110b3a02ec00a862b01ce52d4094845081cf3f9406a8126802b035400a8fe501ce2a12093caa1002a5782088cfe5002a2a14548862901cf54e4ae740d581aa04440738bd30c520932073c0e70222035400a8127030a4d745784185802a2e12093c0e7002a049c57794b51711049e00a86292a722e42088d11502220354093818501761c0ca55812921162fcc0eb8b5d0786298c5da41d781761c0ca558b08830b044406a80bb17ca04443bf824a824f044405d8015173a0444aa680bb049d044608880d5002a2e541fe908b1435044606a801503ae0914088859d04de061458e4111848a04442ca87610b3a02ec3a986db04a20774b29812684a355340c28b4316d62ff487491ff1049091606a877f002a075e0738af082232ed406ac0d5048a0444128834f03ae535c00c4251869e09448668185177509461a78fe504a2061454e425183ae44b4445909904a22d0caa6825284a30d3c0c24111848a035408895d501aa094412281d70ec244b44428597240a1dfc5a4425181aa445424c411182221a147f291151ff22a341f781268223075c8968885069e165c3b0877f04a21d4c13b811084a31dfc384909d17c1091612882450b3a03540eb825f030a09be00c8b1884bf035412895c284a743a45b5425187fa09142ea911501aa) (ReplayFast.packedGroup 6 0x5204148404f807e0e12022c4910161010e00282f7000a28fc11f80d5000a004c87582b9063a2a1457b874d07822cc451f815f02fe0f540898ef91dee18245c682bd0c4e555452b8e0d09262e52002c00501ce10343be832e800b0014123842d0efa0baa002c42d0efa1012001c51b01f50006000830100f656a4000c07b018e000400181f12415000e02180c71cf6023410484370086000406381fd041238cc792835f07420a12000c001085a01140218f2d00f640b4063808d04123c940f88e7b03fa38cc0de835f07463c6c89b842d00863cac0638003009e014479980972062357c2d181388003010c03d80c7011a08240f88e7b03fa032c02180451e5a40b47958f251c6606f460f804f00a2015402993f3086e0d544c5898d12de252411283a707461d343ea87d90f960004a918cc10009032e02180c7011a08240f88e7b03fa38cc21b834f008606f4063804f2abe49746af408d8086023473d80c72332249a046c07b018e1044a4d407b8086011404682c9019601ec7968e330a963cc409680cd02c20c1479241618086058419c88e9038639ec3be801d12dd058602183a31e3605841c388eb04de010c0d386091e6905860b089d6825b010c03d812d1e4a032c142426f8cf239ea096c0c70412032c215407b818e04b4187807a825b032c09680cd018e07c402282851f0e3a942a58f8d00e619d47c9412d85920234022812d1c9e3e1c02280c70206363c001804f00a24aac9068f4d1d6e10cc0e1835f070e23ac09c83a3074e1b2a096c0c72556403c8cc875c8197032c15c82c907820c14065c0cb018e0d9c03d826f088a49e203dc20900f6033c011827e80f701ec03c8279004e04b2137c36700860114796854b01d6010c7988e7b018e082406780210f4209ba1b3c0cb07420b240638043008a0fcc1b38f251e5a38cc73d835f085a10cc78880eb0ab6509a1afc04f00a2070c1af43f381d207c41f944118042462a1b3c2c92b4209fa1afd02520fe0892065c0c706ce49e416480c706be032c4ca852086bf031c164841125f60d7c063441184120eea1b3c2c9018e41d41b3822b01d20fce8c58021019d0d9e16483bb20ea031c10492fb06bf040c0d842c9818e07f4831408d818e02340fe9226850b25ac49e8411130d09be33a8f32811b418caad403787120f54142808d01c6165401b826f16022d0c565907117f9038e07183d485171df41424171855e0d7c124837e82bb0dd416b8249058502461458607057501b61ba82d705860bc417a8a25066900fe01f81bd07c2001c25d806c80fb11445b7406d803a110c225800707ea01f401f809100da0c7c00e84430896001c1f8816307ea01f401f81bd01220fcc04082c9142a15342a1926d1e2a05c451a815d0206506c5818677033628aa0aec15d13e105c60a7815502e2506a164d0e10592053c4f8819b06cd0fce18f8091007e06f403e844b0886007437e806f21c2130c32784f10c9501b60de8b5311a601b407b82c921c21774325861d233229ca164c6710cda3a7a036c8d316a606f419d91fd053e1d74156919900da05c64f8819b0ce229ca048c3f507c200fc03e844b088600740038911037a001c15684bb0c9e153c0488f0d0cf201b2048d19921c100fe00382cb07e200fc1fa8aa105da1d7c601807d003a058c3a683e107922dbc0f0834501222fe4322817517da2f340b88be1210618744b6957481230bb43a68609236625a45f6403f80fa0f0c04882c70ef20fd416b83e107e20c2c0b18763054e0d141f982d3068a1de416b82a70ec61c6433f82410b2e2d341ba82c9066a00fc9e483d88593165c33f86050ea63ad43c887dd0fee0bc443282c90e16477cab243f38ef218bc322817504820bd442e84d5268a0cd43a9817081231bbc37983f505ad00fe048803f0c8d08663a084c72b01025eb0585c080fb001c03e8097088600748cc816d07c212ea04bc07d08860074165869f05960ab425b80971b8626bc0ee877917d9025e33886650336384a03ec44b088600741fa807d043208540038911097e0ab203ec01d00fa528c04b42179b5610e203ec3f50886007410b807d029e127400384c5142901f600e8443042e112c267812f24ba009c03e86fd0e1e0a5ca4883e103c2058c1e483f32836199425c407d80fa007422182170896020c469806f019a127426884c9087a2edc225801d07e24ef426d8162887b112c00e86010dbe0fc421e816309a6136e710867915aa2ada269c6651a8901f618c807d0d51133e075801d064a13e4a8784cb8e4a15fc49a44c5819a2d4a0aec19302b912fe0cd849489771dcc16582ad0826114225cd52502c512de16582ad096b0494259cbed0ef209021e3c00707910c0e1e38302882f09b46ea4393a85e2f5a125c77d04950dde184832f0626204c1854283882e0c2a12cc24b037f1df41c9410f800e0b2a008c61d0b7e29340c980108093062413e401f872a0e1420f8297003a01bc15682cb060e0c6480286fd1fba040c8d78b59194a007c1bb92910092251c0df828304b2130c08741bf84c200ac0df875d2152193c2179394837f579c0354049837a27c4215831f088e180c0da811b00de544a00fc4b3003e06fc02444b39b6236740e08ca2896340f475e8cbc892f3fbc24b41c99c263e540e48ec8887324a421c40ef81de145493f8290895b))))) (q (q (q (ReplayFast.packedGroup 6 0x234a3c8b88811b011c5fc91bb01a9015e0bf84ac808f035403e808d1692011c3b98bf905da12b40af8057233601761e694591639015e5a4804717f20234176877317da2974256815f0c7204940c088251052426443987d311c6079c3388677016251642e8838f2c85011e0078be100ae03540238bf880af03545fc81751692467402b808d2a7e54f4a7293450c5e1354371807d05da2a245a4875f17da2c745df8bcd154218543a692a725ee26dc567840311be14fc601405784562fe400783f517c205d4a46861d02de06dc02b85db0bb20172046c00f17c1011e1f8861d023e538a007c0a101aa0bb4309874b0ebe011c58e80b316de428c1f08aa1169246cc1eb88d7001e02345f640b3816623740238b1d068a0bb4601946717d902ce17683a101aa184c3a589b701622a82023c0d50166028402380b105d902ce5f680a101aa02cc8408b6e81670bb455086130e960f3c4db88dd05da1d2c2c980d507e2003c1f18b4881630f2418c81e08143028405982ed0c261d2c0588b488143028406a810b251d02860508b1d07421dcc176861301420d141e6874b0f1621c45f680b3233e2d22059c2cb01a9028606a82cb16920bb4309874b00fa02840f68bf901662c741a18bed0baa467c1b288710da65402059c0d505da184c3a5937f021602c65f6919f2382483a050c07d00f701ec06a409b8efa0bb2046c593255d01ee1f080b080d30fc40348fdc80ab015424090e680ab3f5c88e829b08fa1204313811d010a02cc0508526802b0054a94402180aa008467b81cd1ec101567468ccf03ca3a5a01cc597229100860e894a8803f001c01084470806015400f841d083e01f45a988d303c20ab415480e722d600e4010401f888e110c010801f00aa234c5a982cb003a0ab421592b7234201bc04695290bb9007e01080390042046c081801f00f60ab4165801d0dfa1344046c40f0965007e03d82ad060a0bfc183841b063e0c8c16580210886111c3ae836d047202341b5925d02aa031c259801f024a0654082809b0c9e0e4c702409b99864e542b085f727f901ee18f80210886111c037807b12ee0db203dc31f088e01bc50a918f01020bec18389ee80ab0c6419480210886111c201801d03c201547ee875d09664974156913f0d5e4b6403780c70d560aa403e841d081e0b2a02ac31903c20154010844700f60f741e3407b86520cb411c831903c201540108443088e400c20082ad078e1de420e915117c2300c25b81950c26105a02ac3030042110c223832d06320ca400e8b6700aa10ac8a8836d02060b2c0f082ed058e09b403d816f0966077409295c11bad01ee0819151047223d40ca84b303ba09544e181250716192c709405585da107403e831903c20aa40108403058e1aac35791b707f9008622384030042107420f8055000e01ec194832d0606078403e82a901360cd411c80e78eba1abc35580c7858e300a04dc4b305da01f4154876302c60d0c38e82c704da3ad4a88407b8042107402a8007083e0c0c03e838f03c220041844055800e008420e841f00a70f240f0402180a6110c00e8021036207fc0298443003a00840d8932b0376026c08795c128390086029809b021e110c00e810300aa12c40e281b701d60c14b1e80cf0c96008430e94071ed9015608180530136001c0878443088e00749958195283a031c03d829701ce03ec19680550eba08e46694055803a001c995809b021e110c081941d018e01ec0ca80e701f6015413e40fb852e0cec4699053277a03dc01584a304fa11c432788f30eaa1a62073c29700a6110c223801d0632106c18382fb277a4ff42fb90131e2a0b7c3ae896d19a5031e00e809b021e110c081932b032a4fe4338801d088e026c087844302064cacacb8289032a4fe40298007085a31446678db50276031c3d1881b096a0e32063c08901b64cdc2388e8e80f7398467081c71b91014e04d810f0886007403d80530322040c2584053818e001c0b1807b0136043c2218447003a039c14b82dd00a64ef47558f8b0306106c183870b233212c4481941c81cf01ec2218447003a34f407395b301f6044c1ae8c99038234e2089cce1038238b2073cd3d2b2e56741ae8dc7038e3382063c00702c601ec04d810f0886111c00e80c701ce05240898d3d0cee3ba2089c2dd277a009c09940fbab3e38d2073c01d088e110c04d875d053e01bc7b640c7896206640b7409b800e110c223809b06520cb407380c705ba0b94056816305660efca4b8ffb032204d402c838a818f026c07380c7292e192a063c09b01ce0acc221844701f60efc9958007021e00740b182b3077e09f40ff80c681f7026c073832d0652110c00e8239209a02b46699407093e4c32073cdc10135032e967901d0a51031e6778359039502c68b3817f10ce4afa04dc09b000e043c2218447003a0b0c1c782ed05ae106c5a988d303b202c406391bb02fe56dc944926d07b24ef42ba8d51020604844ed802101d6033a063c00705da043c1698635018e189c93683d9026212dc3259142818f0b4c1c482c3065e0d0c19a87530b2a0c2433f878f117102c600e810f000e02c420d844322ce49bc9958fd50c96507a058c32f0c0619c48b384b30262192c4d7409b800e12641eb8164811b0554859405589a2015203dc30525f501560aa86a880a70a5c04d40518332) (ReplayFast.packedGroup 6 0x13047c34071863a021c0178071021e086c0f181a700be0a4495f839b0c02556c1f98183198a19740df8f5c80e30c740de81d0805f078c02f8291063a08ac0878071005d017e18e805f021e00bc00e81d480bf078c31081e30c4e0c7410d81bd09e6078c0d081a5045609345db8e491f26361c63e82c51f0e40b47c0805f01ca3e32162cbb71bf23924080831d03c6069463e81a11f264c8c09e87c11f0242fc077923d10c509361cd833881d303a408741e3863a078c1268f9506ce0b143368f8c858b03c46c387591bf20bcc266859d24820b147234367849a3e543348f92827b04f499184af0b9242ea126c31d03c6043c10d822b049a17ec1b383d50c1209021b3c39306ce368a1c9cbb70b8e10342a583930caa3e22206c5cd1c820d9e2f183d4849b0c740f1810f045637dc1b3824d0b8e17347c88f85072703c42618cb118bd0936126840686cf49fc2fe8367049a33121b3c5c70b9a3e4499e8f84849b1df412041e3863a00740de80e9863a03a401741d581d20c720e7c8d50abe0c1c97340e981d2093456c81cf021e021c0f181d51caa19cc72c41cf81d2073c0d38e25002637e43308df2847711741b341cf821e073c11d921480e3556c038405f8286017a0e8c62f04f642b41c941cf8c5e09eca64839282330b3c1f48f60809707440258ca9039e36da017c119005d1006087827b0c96051e0a38e7687e702742a2936c8533180c8b481da846b06f41c9864f023a051e496915a823b06f432783931ced030e00e83f50c4e02d45c5811d0d5217640b7405b803e0e6c02d406582ea0a4202dc16503020f941f9810f00b610840c093dd284d016e3ab83f308460bbc90d8165030626741dc8625021e54fc16783e902ca058c29891c302de012414881470b3a1704195847911aa019434282990b8a401411a840100b63a6432f8f7a80b712f42eb887f10f622343d486b900b60a1c0618ce288033c647b4895f1eed0fce0c0816507ca06f40b1922f084a0fcc5ac917f16b21d645bc816f0cee127c0ca865d1b86351c2ce85c11b32235475b43f3837a0cb21f8cc8d0cee316a1eecf010cee39b21e7c3b504ad0f36148838b29e50c7634f8215021d0796acc94ef256636d20e8c04b03a20794650418583c21d7203ec39b072a01f2087c10f030905e68c393e5098e05e418e8006853705fc310965b20fa0a6a1e4c4e926890d062df8117134e16ea023c2bb05a20e0c1a0400f808e003a1e3c4cb001d086610c800e867b0cf400743b988ca003a1d3c46d001d07a60f4800e874711a400740ed81da003a005c00b001d04a6094800e821b0434007425784ae003a101c203001d04ee09d800e8127024c007439fa802003a05cc0b9001d0196032800e807700ec007438da096003a1c3c9a1001d0e16273800e814302840074367aafe003a09fc13f001d0d96592800e86bf49d4007435da076003a1acccbb001d0d56641800e86a7331c007433b9c3a003a14cc299001d001e003800e86731afc0074331a9ce003a196d2b5001d0cae707800e865325540074327928a003a192c941001d0c8eb18800e86434574007431f927e003a18ec72d25a90c3e930800e861b1cb45a94307aa16003a181c8a7001d01de03b800e8603555400742d985b2003a17fc91d001d0bb6acd800e85cb55f400742dfab02003a16ed579001d0b2e83b800e859341cc00742c7a866003a15ed019001d0ace808800e855b4b1c007429fa0ca003a14dd38f001d0a169c5800e84fb4a6c0074279a582003a137d2dd001d09ae198800e84ab436c007423f92b2003a112d0d9001d083e192800e83ff1aec00741fd864e003a0f8c73f001d07b639e800e83cf1cec00741e18e72003a0ecc737001d0736399800e838f1c9c00741c58e4a003a0e1c707001d0666382800e83231c04007418d8d8a003a0c1c31d001d06062c0800e82cb15fc00741638af6003a082c32b001d026e190800e80bb160c00740558e82003a029c1e1000e2af43be8312808f4f74ac780ed04520cf200ac3c1237e0ee40c688b6801f0bb4023800f0c120152007c00f17c20bb43be8ba9002a01745b7401585da1df45d4876900a606f4023809b002a2c741eb8aa1209a02b45a48bbf0686058c082813317da12dc609953082c70bb400a8b1d07ae2a84826877d17521dac04d8053037a011c2ef864b026612dc7094015801e00545f04161831211c2064c40d0191011638f804482930fd413540a1800e028209fc7251c3d02461cf80908097078c025413b899a083a09cc01d1d1504d61f383ea825b06f49034121803e0c32089c01f06a5041e00f9502820b219c02940fb803e29a2073c4ed08bd03560008d0c818f000467540b3a9f60c2a058c13f0271028607b911a811f19f4083405580a606f402385df03da035402a800f17c20bb45f6864b011e1db48dc88d7177e22042c686271dfe3de41f08b6e811f014c02382ed0142023c5b7405585da1bec37a80548143003c5f082ed0e9a471458e409b80a618d4023408d869220f203ec3f100f7007c1c2405380a60b2c21a4053808e177c4e780d517da51e406a800f17c20bb4023860900fa014c20f831928b2013c5508b1d071e0e043a68345139a46e402ac00f17c22efc02a8bfe808f2fe4046807b008d02365fc80470136023451f800f2376292a046c047001e)) (q (ReplayFast.packedGroup 6 0x53741c288cd0212170c2b58603034e4a24132827f12ce12340398a7d091e283449882491a96371c76c924080e719ec448888f114a220c045807309b20f52045cd7b1b1a31044dd8d5680e701cc6f78de1087652fa039d241240e4df445d81111731017e32580390736017c0b1818102ca565408782a900e602742ee838b02aa053ca7983b51db901ce01c839b00be058c0b2808b0521017e1cd8039038a0aa41aa864b050a04fc12b827b00be028462a82910bb601ca050c1c529b1017e0e281ce8073002401c805f013b1764045c5db073601ce193842880bf00e432380092332176c087805f0756012a02fc0092332191c01dd13501d100e6004810f007619447f7813900724c5c0a780d1196d00ee00491990736002409c80ed1fde191c154803b02ee0ed4a03805f05223b7202fc0090736191c09c803b076e0aa424b839b0332071c180875500aa4d9c12f800a8077043c1e68b590332239201cc31d22661002004c39b048e0aa424b900105d21764323803902e6003c000875500123aec01d83bf0dc21b9415f82df08ea189c08b8109136a06d201dcebb07360ecc01d819900bd00ee1cd82470552125c01d86e303b201cc2d98217034614ac02f4073ab0e017e12b824700a60aa43be811104820b5c24483088077015416f86e92732097cb2383fe80731d645db839b0c8e0aa42e98247001e400424b80010bb200e48298755007607dc10480eb261e034c04e8279042e256c2d986270ada01ca01dc39b048e003c15490531d76125c2ce8bb7018e50b42e9803b136a497409780f900be036407b8971042e36cc045405fa0a6125c2ce8bb70ba60cdc140805f01be25c410b808b8b66189c12b80730ae619e481a8d4680e73e7c7d98b7f0d163bf202fc59d176e162401986271e063d54a618d9680770ba41cd82470552125c0b98213045203c4084803b0b120f4c1ff836304f100ee114839b048e014c0b982a9067a0cec1df81a3034e093412b83db052a094201cc2a90736091c007817300ee006c323800880370e6c03b81c500820d52004d3bd022642bc013831a80030aa41cd8247001e05cc1e083bb2a0a043482987550002067c0d3839b048e0aa424b85c3001e50b48a585d300a6002412b81290c8e2edc00d83d5172a07ac5c185cf00670f5430482f680371df4002815d1de500262798ee7005204bc0ed820104a200145818ae080030e6c15486e7073e028414080f7048e125c2ce800f285a452c08690530786541415f82a30ba605cc10a812324ba04bc039802901f20b9c01d8257006601c47738603000218bc00d80090555006e12380530552090400d80390221006e542833309120b42004c6fb0e9a1db43be90b511be4534542400182e6568487182a90736091c007805300020024542840704a2029c1fb82f124ee31ca004c223002e02c453e8a0d014e3132000cc3f048e014c0b981bd05520e840008341044210fc1ad800902ce03f43e78d710036359a004c0090116017c2058c6886b7001471b43419d5239d40589035000a3a02058c0051a850006203825100020bc40588e891d5240d2178cd5f1ade0dcc6c342e782e65684123864701a6438a10ac21527aa191a154c39b030651aa134cb5115ee2a145d186ad23650836a9f8010807b090417a825705a6247c184401d86160cbc1a482410552104c092801d066a467c4388879104620541be83810736083403d82d707860a9c84b401da6ba0b0c12082a903ba0cbc092830b08260d2412b839b05ce42341be8269070200f41cd832f037a187452b801d003e1252173d35d05860cbc20981bd101e220c4118ff1253a0b4c16b80110bb61764354403d85a6076c01e835b12850aa6154810f04820bc4185876304ae54fc17a86370ade0c22154c24105e2043c0ba825706160a9c16b82a9062654fc1b3934509de1b8c36f94e50c3a4d8417a82a30aea0c24852847f2b9a124413486af07fa393493892f325021a641d283410b6e0b9c7b3436785ea090419a823706110bc612b830b05a60bc415482a706260b5c18c839a85e31bc4896888705e225d433f830885e31c64184425785e21df41ec800716f9003e00783e704ad0c360bd82bf2b4d0b163be82c307a20b5a048c09107b60f441f7425f8332142c374425194f22ca45968489165509360cc852a8437043c0d5864e841b0fd403d41e38056118a0eac33b0c01036e37386e129722592018c0db0061074600e81d5037a05fc325880303c6001c0ea81bd009647ac0e841e3807e07540de91731be107561f083ba83a706442424147828e043a0e8c30d1fa906fe8a5806e832b045408441479be2012a09ec10f020606540d08b58825b189c16e410188ce185c28140f5976a03d43be825108ce097a035c06b13b620ac0e9820c8097012c0a340f5970a2ed42338b8e81cb0b3c76e40718366399ca15405f98da31d498d8c60805f0c7400e81e3005e53942ce831d034a06840388bb704f6086c113822900be37d46c1812d2a92173446a8f8280bf0e6c17f805e80e316746fc8f931b0e55246cc953680bf06f4520805f1b46311c6938dfb0116491ca2284bd0f6621f43e5934280bf06f42e3812d1a76196c0808d81027a152c6bf402f80e200bc0f1808701de0c7407a81a700be0a4495f81a11bf23e4c6c38f611f020f146cc836d0862) (q (ReplayFast.packedGroup 6 0x4ac05c80bb0a0230cc219836105a20dfc14486a2817707bc47d40b9819a1d6410880f103720dbc16740b1819a3fbc9f4814f1356447c17f8352814f3fbc9f4809300c60cdc17d8c91014e26ac1cd8fef0126018c9f4833705f60144a3d80cd07160a4412b80a705e611bc0f88071040e0c0c058846706e902c66828d8b1bfe3ab47d18f991f42037406040a787363fbc08393e9066e0bec06680510522071405385dd18be0e140aa824500e1029e7f793e9066e0334239406380a200041cd81c50386060c1418063099a09ba031c29100c651ec1c587590bba317c0aa81bb07f60b6c1ac8f7f16061062031c25500ee07fc8db84c9006a0b6c6694051873607140b1835509be0e6c0b1819927d207140288307044a571c06280b5019501461cd93e91fde029c26f8163033202c40318559259e42cc0f4820300a202d41089571285902c61cd84df02c607141988ae703f2081424b80b5040623d417181b0814f137c0b1911f060e082c1984093a7d20e6c0498257012e0274050c64b0509027626f839b02c606640e2862106ba246418795bb2821025e0b181c506a9024e3ac93e90736024c0c8807709e60954a5888f5012e13242ee814f021e04e4212809d06ca27c41d7861114e502769a994b1073607149b9832d0645025e1cd81c500020a7ca4e9194812713cc1cd810f03ba51ec1ba8467012e024c14f86110ba6043c1ba81dd09e651ec233809302fe09042c9917b02ba448a04bc1390eb2174c308830b08ce025c3b1809d0622164c89195b504860d1476d82ae813b119c0878409013a10fc2128e9a813b043c10f8e82812f043c7a58ead012e087c18b4097821e1d3c33e843f0622280c1a8409385220e2c3258fa08123022c37d90b50e9651cc6d7405380a60c22045d5fd0669014e17a867f0e3e022c0488053153a554413a40919686554419f408b846e0c42029d4cb16be554412940478122014c045805301221094ab5804680a70e6c09d9452808f0e6c0488423033255c4048839b0846060c02983e909be191c5db8d9b1e7e12840238605066902468b4800081170e6c02980910116137c04983e9016a50dc9f3803519a5024e5db86471b36025c7b0408b8736014c04881990116062c0ac81bb016a0fa40498013056a071c04b8d9b0dd202e4172409782d60f7c30293ee81273d7c3388e8c81230e6c27183c50116062c0ac814f037606d40ba810f002611dc0f28f5f0cde48a40b18f5a80a7014c1b6408ba7d2177419484c903d1014e9f48199023623d419283290676149200bc2a900060f9c62c92b08017005c000800304f608cc0a8808124265834154849b26f60e6c3ae81e7001600e60d395f480170e6c0e383550b7e002c12b90d509163152005c39b05da4d5c005401787360004001921303e21d7200ac50b074603a2001c64b021e000c10f801504f6005c148838b1d91005e1cd808b012200e41cd82a90002005400188b709e6043c10f827b002e3b141f3819b035a06bc0298e291a8e172c62d825500ee07fc9a4814301de0a3c7608ecd0f4623fc73d40918736000c00081c7057202440b7865307ce4e6412a805281230e6c15c81c700020242001c39b002a192c000800302de0a440458039038e0ae4048c25f093900e6087830d0852035c01c82348117066411289f325f60ce2001c64b002a0f7c13d8001000619dc00b8ec90522066c0d681af09e638a46a38c5b02864d243d187b7248e01ce2ea8b94800709ec0878ec51f6a0a440cd8e59234a49cc001849c80a70a2c00ac39b002a191c00080730852014c045926301260ae4087809116b205eca10849d079e0d7c127875c812704cc0988029221e02040e982c88123000400a864700a6121c24e408b8b7222da029c00100a501ce00a8647021e00e40259135063900e608793e100710056000864b00e6005404885c0802b01cc00080150c960e6c04580918206012418e408ba4c616fc8df80ed038a1b9c05c823a80e7000400a864b0852014c46a83050ac1014e2e08097009245e200ac39b021e0004325801503e21d74955805b009500e68318cb6802b192c1cd800101261b840f0875d2556016c00a40018736014c00080390bb617648cc864b01d20eac02fc327028d00e600081390002014c01c839b00be4c5c087864b04f60a1424f838b0391017e00080532332192c18e40018002014e02f839b048e100c01c82a9001e04a400d80530c5e027416282a9017a0bda029c39b0552017c12380390252006c007807300a605cc20181c5078e022c04e83c301224a2413280a11cda3c0c33c82910b6a3bf40d8818129b9028615480a72bf1027612b82a9013a02c457b8ba30142092453c40b18552029e3be815c813b095c12380530552027405080b1014e1fdc3fa87f9100e220441c80bb06860e0c90f894b08821d0c3a682730ce2425205dc2570efa090489682ba8163095c1548a9d07de02c45378391243d02c61548805100e220446e8ae3048244b413b40a78dfe52ca050caf706862e8c3a8867d07aa54c45ca409d94f21bfc04e87f92965027644383d522522cea045ca7d091e2834498840704921d449ec87f7100e487c05d407380be0e6c123805302e606f401c81c50ba60aa410e8227045207ec0f9875901e207dc17f949d044a23ec12b808305024fa42ce801b0656) (ReplayFast.packedGroup 6 0x60c0f681c7004e4c9407d84d50a1605b412b8993043209548a591ad000a12742b58b95011645945d140319a2e19dc66d402f873600ec2ec85db005e00045db800905d20c9c018403b805e00045db80090016009c1488fef05d200c401d839b038e06643ac83052ae2142c19d835505fe053c0aa821303360db400a403b801200bc5db8001004e0ba42e9860300760014b14403b807605ac5ca8b8303d6173a01dc1eb1f0d00c621182b51f0e58a40f5402f8736002c933948702ea55043aa81d48013009c0d381a10736002c113822905fe00c43ac836d031e0024017839f077a180c01d83c51bbd00ee1cd82ff073e0cec15a81c703060c9c37483870bb200140cc826900d900c6013818f0012069c1cd800b044e08a417f802f073e0ef419d93d10342021c3ae829d200e0ad40e381830dd20e1caf78bb7033200ac253803d0efa092c0f58f6a805f0e6c005822704520bfc01381a1007600243ae81a7031e0eec022803127a21b9c0ec85890982020c0df93f1008e060c18a9279005e09642e280051729011e1cd800b044e08a417f8027031e068401d80090eba069c1dd80450062162493384c707020ad40238f810115011e662877d06ed01161cd805d0c4900ee0058027099a4ccc48a862727d100c6148938d0b1100261cd800b044e08a417f800927a21b7ca4386e3004e0b64041833b00de479410c82551f9a07cc2548257031e069c95f926703ee06940d081bd06b206fc1a78031198a00ce045877d00a500c60188033007603d4700403ba46203d46c640338baa022a018cd951e66323468b8e111f720a1c018400980160e6c113822905fe00cc154824712f600243ae4033801607dc0f9839b044e08a417f8027034a06840de83590846041c0e3832709522edc019805503320a442ce85d90b8240b401d86731c1608b46c9403b9b2a3ccc6468d171c223ebc7dc8287026e02aa019c39b01360c9c1948fcd098e170414840158516038a005c027008a00540d3818f01d200cc079800b084900ce95f8424802b011408780150076012a00ac027002a18743108045021e374c04f8b58802b005424e8045004e00cc14885db0bb2000c212839b00be03a2019c045021e0e6c0cc8033009602640744045a41a00548cc849c802b009c1cd8047008a063c00a89d8808b015c0238045004e0e6c04e805d0a2a2424087813d16f211ac0e585a30115027602b80270522011c087809d16b208d404fc49f08490276b28910d0c01015e023810f004e189c30e89d900061094025965101d1011e022839b008e0634955875c808f272c022810f004e0e6c4848131029a4c744c9875d0c42142c0e68003013e0e8c65b4045a52a1334484809d004e01142ee9541263a188428580031de9011694a861d0067000c2124027808e043c013863b129e1df417a4027808e00cc45e8023004e423c0998045017602f2022c10f00ae01142128013023902f6045810f02660bdc3098e13172a049459840bb917a009c087821f0efa0cbc09980bb03ae09044d7866907623842022c3ab076205442df4033818a02f4336803302221df412082f5008a0c2205ec047214a02f2062c0470116031424680c101762e541ea8b830baa173a05dc0bb021d030604580c107bd031604580bd075203063028110817b043c05e80bb843e1df476481d7241a384a023c39b0176521c06080c502760334113815b029e05545db84a50002011c06380d1059e4c7c04581110efa181414a832e81a30d640c19516819b0e6c05d80c5027603042ee40c78176521c5db80c107be02f2062c0bb116e03041cd8227064a1d741cd81990c4a0174137833b22e24eca060c0bb0736030445b822704520bfc2dd875d08f61892060c0bb290e0e6c2ed813b00022edc0608329064e108c15a8f950ce23a94078831f29220462060c5db0736085c0788915064e031a05dc39b0176499c0608217044e08a45db80c504720004078809b018f0414a488423056a0462062c39b23220e9a060c0bb2726176454540bd83d63eaa05dd265017602f42c482291fde22da05ec38b073613342638255176e3e847da808b0baa03d205dd265071602ec5db84568177085c1cd822704520bfc93282170eb20e2c12b839b176e17740788fb11f763d5404584a9098613248e38d770aee0a340a080d508b63e8201fc03f02dd024e230846727ca095a008c093002102e6087864f023a44cc07440b78bb617641934021833617cc0c780208163070c11f831e814f2354ac3409d821e012c98b8cb6807f0e6c3ac803f00f5024e1cd896d00ae0e6c3ac842b009d019e033828480e33fac18e406787364fa432580970139018e049953f0126018c0338063012601441c5829104ae00041cd8759092e0a0c53f82e100ee51ec0388f7f1e863bc47af846706ae0dac13840718736125c000835880cf01447f793e90736060c05b802509d642a404a8ae680c7024c028838b05223fbc9f4839b0eb2018c19b80b100ce095403b84c9296250ec9a988f5006a0094a7e8071040e401405c40678736024c02882911fde4fa4031833701620e2c3ac80a700ce0be405cc201065d019e053839b012601441488fef27d2018c19b80b100021d649e6901f00ce0bcc237836f01c9019e04993cd203e0144a3d80cd07160a4412b80011fde4fa43ac80e100ce)))) (q (q (ReplayFast.packedGroup 6 0x1e9c4f690b508ce022a007c00104b20b3c21280131eb242d2001c011038a01dc12a81ff06aa060c3ae936707720d1a000c01100020644001807704aa07fc0078015000e01542638041064e0a5c10c8019066a5034031834707321d7200cc01100020954007801503fe064400380770006015402084c7064e08644bb856b04820b5c12b86ff08c2176c2df820d0c060b4c26c903722590056008800104aa01dc8028003001e235412082d704ae1bfc184867f065e1c5c0e381c50626049c17a82a504da412426b8491183a1e6a007c011000207fc16582f504fa0cd4184832f0482175431b81df04da0c4c107800500320072001c01100020c2400a83210626007ca3582c3065e0bdc1c1830b078a0dea000c011000e00041548003078a0c2c17b832f05860e0c0088001065e0c241bd81830625000e0008003001e187400e802d80220fec0e1826b047e10c47e340178022005a007c011023e003c2df8017803a176c058400386ea0cd43a780010552000c1698595002a0c4c197830b06921d8c17582f706124eec21d8800802b00440c1400380020aa419a830b00220dd400080930e9e0cbc1a4876307f6005433e82410b2629d4046810b114a0db41cc81830162049a000c01f00760b5c1ba867d065e0bdc0008381002e0b4c120859700060c2ca24874f066a047c1b7801106ea19f419782d704820bdc00b82d30b2e00ec000838100060c2ca24874f066a43a4414878d225a095c31388270ff20a9c12c86f904860b340528309058e4ea417a400387ce0dac00191312b1d005e17b803b05ae0dd4197801709560c2c874882510521f4c087832f0482065c19a84ad02be032200bc00107020bdc01d82d706ea0cbc0ba8241002e0c2c8748825032e0cd408f928d0c3a11249a24017aa520f9c1b589c329120cd41218603007d000617b803b06ea0b5c37c867d065e090400b83350e9e164ca24830b075a000425594892a7e095caa882f480030c2c1f382410b260bdc197837906e20e241698001000606f40b982472b1e4a241898405057e0a4c01685d508a60c24abb826d27761374718834b069a1f42001c1350756000a00bc03b06ea0b5c37c8045061654a41f383972a56488c9ed92cb02e605fc00b40458022047c19782f721d20a9c413882920661e3418491b50626011405b928c808b004412082d3225a4ea412b82f50c4e137c0b18cb115cd00f600881c703320c9c02e826e807709040ae8375007a00ec16983c3058a0e3c17b91bb2b6e0a6419a803f84ae1754227403d86ea0b0c3a8832f0686057416b801f05ee0e0c90f90fb100a0c4c406858d23de43a40878247061500ee19782c305ae1d842cb808f05ee007e0088006803b191c0024019aad6193a008c07d0ef2090400f839b05860064169801122ce56dc8dd832f0c06095c19a83430aea164c2ea91650dae25ca008c77900320b4c00e803b066a54f4008403b8ef20c2c01d82d7003e0b0c1208593169a0c2201dc77905860c2c1a2876300320b4c00e862104820e6c0bc956b063201d419a810f0626057c20a8a7b104a3ad418440198ef20b0c00f839b003200ec16b803d0186007201ec7790586007c00c803b05ae1d44120867d015a0cbc12b83432a6100ee3bc801f0ea20e6c124803b0616200c197831311260c2201dc01f0ef209042cb87510cfa0e8400e862700760f8c197403b8ef20f2c1538345003e09242ef86ed07361fdc41293d7059a4a748c291d306260294201815f021e08ac436925d0365007e1cd801f0ef20dd401d801d08fa013c1c0839d0dfa0dda01dc39b003e0744a3c810e80671d243a68b1880632c645a18b6b254e2b2a017cb0716b62cdc9538ac2804f137c0538cf8802b009c00a83fb0c063f241ca838b06da0fec1ca9447252202a438980b507fe14b408d814904b602141188161036d009e00a8603004e095c060839b07f6047c02680f3020a0162013c01509e6076a00ac3fb0c060054013802f07360e54a2388bd0c9e05d4115803102dd00be01380150c06001c0e18115001e525c1fd802f006205bc0ce82b111e217fa018c1150236003c1fd80f111ea17743ac81b70986511c05780e7005900be92e81750312012421280131fde02e2013c015023602c4274860307f60e6c034803e802b0054947839a802b180c00a800f057a0fb200ac603002a0fec0f188bd0c9e05bc0ba81f5032a23c47e7401587f60fe2007c3fb26ba097408f928d03c649f42e188bd2532054c2ed80b10c9d00263be80088017001c3ad82a1031a001448589150c9d002655e80a316a10016005839b000a091c0078009005e127401380310066189c28a8255002900ce002800b0736091c0078009005e127412785788063002c1cd8005048e003c0b98009005e12742b580270c06521c9338257049e03bca35875d04aa4a849e886af09aa00c466283dd011605c4a1e90b480631df40364005805e00240028bb7198a00c41cd8027001605d424e926701de0954a438257030600ca018c009005e061a002c009005e061c004802f093a009c1cd82ef038e07b40c1809b00c2001401d803107e100ee28e80948063002401780310eba127400581bd004e0e6c0449235017e13cc3d589930432093c3e691ad052201942ef94f1025e03e40b490171cb100160178009093a0e6c030875d0136) (ReplayFast.packedGroup 5 0x3c2038b950baa005412b8013000e01440334015802200043a5801f089a3f6c85a846104a9004e00880b1007a04a2007c77d00010036008875d0bb20b7a005c0050c9e054c37186df0bd6187400587592519002e0089623049e002c16f400780fe0204000801507da001c148800d045e2454325827b0efa022c0398fb4801b0054003829107da095c0b783c3001e00342b595de801f007c1ea400d8022003400090b708c209540078bd317b618c487b400f89b21bec8e6810112610036000885510b2220446f917513c9001ea9f8011002a0fb412b800d004a001c0e18013001e05fc010817f0dc200043ae86af077e0f0c1f080188043043c0ab814d073a10a403881ab0939003e03f82670102122c010875d073a003a010c38f140a095c00086af016655840518aca802700440e184e900f201fc04081c50732046c1b782610056008c25180cf030a158a003c01109d207143748027000e0e6400940078022003400a825707da009427481c50dd2009c0108029005e001c167402f87c250b2014c011002a071403c800d04ae0fb4012808109d21ba40138021005200bc1f2807a805f0034214817f077500a6018942c8043004403c81c5119e043c14f8029005e00c42139201078a3d7c67880212c3638ec0a581c11d1900c603c808107ca06a2017c011000200cc27481c50dd20a7c15186fb07860fd43b6920111ba21a40189237005e40fc7e28b5e80530e6408d83fb06d1009e00a800d07da009403f823d04c2098c1fd83ea804b004408784e900f202040e2819100ee095400386e9119e120c0128029085204cc013829f06420b5490083c5028a586c0c781e4804f08f403f8347026a0b0200ac011001a01e40e2819902c6137c00a8ae50c4251d4159829b1a2a01dc06d40158022003400a807f004e00e426f8163033201e404081c5000e0cdc05a80cb060e158c102803b0362116401b403b823600da01cc011012d009e00881990c9608940039386802b004403f8081122a0282009c11b06dd0036008800700fe000c040800d002a095c00986af0002009c01c83c3003100e60088257000205bc21782ad0072096400c40398572127c1df40278002054400c83c30efa0db407183c522d20ae401c4019a16a55840454015802206648ea820f13e6058c26f945d04b24c9467c80270196154c0d28f6c80271d5c006c01100fe000c165875d12ee0e640ab814d073a0034485849d05220ebca9f821b021e0484035400d8022060c03f8267029a055c16583ed00f20204009816f01ca0f0c123810f116e1e9c006401380220b2c245825703060004148953f021e003c8e5849f00b6)) (q (ReplayFast.packedGroup 4 0x240018007003e003c12b800100261df40458abd172a164c2ea80a316a20a7ca9f84ab22d2006c1e180908013000c000801f000e0f240bf80088007001c00f80010026000c00a801717ce05d4087817d02fe16ec8cc85c30312064c08f83c527f24d7c07f40178022001c00a817502fe057c27482ad003e003c12b80010efa022c5a88a8504b23ae42018042802b31ac0034003800e31ac0088007003e003c0b08175013607f400180150322016400f848b28f60204119890a802b004427481c52a764c94adc87108007004404d800702ea043c0bf84e9003e003c000801302ca07b41968ef5002a122c03b8003262e00d453940158022060408780070002007c009820d233251f42128a72801f00440e28621001d004e00881c50c06185412b800f85660c3c16382dd05fa0adcadd871118d5001e008801f001e001c30183db003a0b740b184df061e23545734007803e0074008801f000e004c12b819902c6137c313812d071a154c57340138022007c0078007172a0f545d38013002e176c2ec8a8509120c9c55e40138022007c0008b95225a22144398b31110e21642cb845515ee047c00989a5021e1e3447081c50b8200b42308a85216e12242b58abd06aa091c85a825915c5004e2e98673284a1702003c01f003a004400f83d50116) (q (ReplayFast.packedGroup 2 0x2e0c84193450016095c36f86e3001a1abcae68ba68007004400480070006187400f800f04ae000400984e90efa022c00a829f09562a145ca8af70baa164c1eb809103220b2400d40158022000400380030c3a007c045874b0efa0024087801309d22d440518abd055a2a148d38b30801354fc00340038022) (ReplayFast.packedGroup 1 0x1f00060014327800702ea45f400f8009011600043be8003172a2e0c12b8237174d002600f80010efa000c0038b9502ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32014 : (runProg 6 (evenMask 217) (s32014,get4 s32014 0) p32014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2733 := (m.upC 52 0 [60, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h63 h64 h78 h88 h91 h112 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u24 := (R u88 Z1182 88)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32014 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z744,Z4907,Z744,Z744⟩,⟨Z1548,(R (R Z5862 u63 63) u127 127),Z1548,Z1548⟩,⟨(R (R Z2347 u105 105) u125 125),Z7269,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩⟩,⟨⟨(R u68 Z172 68),Z3733,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z970,(R (R Z5114 u63 63) u127 127),Z970,Z970⟩,⟨Z1755,Z6858,Z1755,Z1755⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7435,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4134,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u88 Z1161 88),Z5376,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1942,Z7009,Z1942,Z1942⟩,⟨(R u117 Z2780 117),Z7558,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z637,Z4416,Z637,Z637⟩,⟨Z1394,Z5604,Z1394,Z1394⟩,⟨Z2066,Z7139,Z2066,Z2066⟩,⟨Z3317,Z7773,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u48 Z777 48),(R Z4955 u91 91),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1593,Z6493,Z1593,Z1593⟩,⟨(R u78 Z2383 78),Z7299,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u65 Z219 65),Z3786,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u68 Z1016 68),(R (R Z5189 u63 63) u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1814 u115 115),Z6902,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R (R Z2611 u113 113) u122 122),Z7456,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩⟩,⟨⟨Z490,(R Z4194 u91 91),Z490,Z490⟩,⟨(R u88 Z1215 88),(R Z5429 u91 91),(R u88 Z1215 88),(R u88 Z1215 88)⟩,⟨Z1969,Z7040,Z1969,Z1969⟩,⟨(R u53 Z2819 53),Z7600,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z691 78),Z4491,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1447,Z5641,Z1447,Z1447⟩,⟨Z2149,Z7178,Z2149,Z2149⟩,⟨Z3373,Z7812,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3633,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z859 u89 89) u113 113),Z4992,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R Z1627 u24 24),Z6745,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2416,Z7363,Z2416,Z2416⟩⟩,⟨⟨Z303,Z3830,Z303,Z303⟩,⟨Z1070,(R (R Z5267 u63 63) u127 127),Z1070,Z1070⟩,⟨(R u68 Z1851 68),Z6924,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2706 124),Z7477,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4254 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u88 Z1234 88),(R Z5495 u91 91),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2004,Z7072,Z2004,Z2004⟩,⟨(R Z2906 u128 128),Z7699,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z707,(R (R Z4587 u63 63) u127 127),Z707,Z707⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z5707 u63 63) u127 127),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R (R Z2186 u105 105) u122 122),Z7198,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3684,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z913,Z5057,Z913,Z913⟩,⟨Z1712,Z6807,Z1712,Z1712⟩,⟨(R u64 (R u48 Z2462 48) 64),Z7401,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R u4 Z345 4),Z3878,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u88 Z1116 88),(R (R (R Z5326 u63 63) u91 91) u127 127),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R u117 Z1903 117),Z6949,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),Z7518,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z615,(R Z4348 u91 91),Z615,Z615⟩,⟨Z1310,Z5562,Z1310,Z1310⟩,⟨Z2025,Z7118,Z2025,Z2025⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7738,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z723,Z4686,Z723,Z723⟩,⟨(R u78 Z1529 78),(R (R Z5785 u63 63) u127 127),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2296,Z7245,Z2296,Z2296⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3568,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z748,(R (R Z4920 u63 63) u127 127),Z748,Z748⟩,⟨Z1556,Z5989,Z1556,Z1556⟩,⟨(R u48 Z2351 48),Z7279,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨(R u1 Z176 1),Z3739,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u4 Z984 4),Z5134,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1763,Z6870,Z1763,Z1763⟩,⟨Z2573,Z7441,Z2573,Z2573⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4154 u107 107),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u88 Z1165 88),(R Z5382 u107 107),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1951,Z7014,Z1951,Z1951⟩,⟨(R u117 Z2784 117),Z7579,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4420 u63 63) u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1415,Z5613,Z1415,Z1415⟩,⟨(R Z2078 u112 112),Z7143,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3325,Z7782,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u78 Z786 78),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6545,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u78 Z2393 78),Z7304,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨(R Z249 u14 14),Z3793,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u53 Z1038 53),Z5206,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1818,Z6908,Z1818,Z1818⟩,⟨(R Z2634 u59 59),Z7461,(R Z2634 u59 59),(R Z2634 u59 59)⟩⟩,⟨⟨Z515,Z4202,Z515,Z515⟩,⟨(R u88 Z1219 88),(R (R Z5434 u91 91) u107 107),(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨Z1973,Z7045,Z1973,Z1973⟩,⟨(R u117 Z2848 117),Z7608,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4510 u63 63) u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1469,(R (R Z5649 u63 63) u127 127),Z1469,Z1469⟩,⟨Z2157,Z7183,Z2157,Z2157⟩,⟨Z3382,Z7823,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3642,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z882,Z5013,Z882,Z882⟩,⟨(R u88 Z1640 88),Z6760,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7367,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩⟩,⟨⟨Z322,Z3839,Z322,Z322⟩,⟨(R Z1098 u24 24),(R Z5298 u115 115),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u68 Z1859 68),Z6929,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2715 u115 115),Z7483,(R Z2715 u115 115),(R Z2715 u115 115)⟩⟩,⟨⟨(R u68 Z574 68),Z4263,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u57 Z1248 57),(R (R (R Z5505 u63 63) u91 91) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2009,Z7084,Z2009,Z2009⟩,⟨(R u57 Z2951 57),Z7706,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z711,(R (R (R Z4618 u63 63) u107 107) u127 127),Z711,Z711⟩,⟨Z1504,(R (R Z5742 u63 63) u127 127),Z1504,Z1504⟩,⟨Z2198,Z7205,Z2198,Z2198⟩,Z3430⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3710,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z917,Z5074,Z917,Z917⟩,⟨Z1734,Z6830,Z1734,Z1734⟩,⟨(R u64 (R u48 Z2466 48) 64),Z7406,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4067,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1120,Z5338,Z1120,Z1120⟩,⟨(R u117 Z1911 117),Z6967,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7526,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4366 u63 63) u91 91) u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1335 u89 89),Z5575,(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2029,Z7122,Z2029,Z2029⟩,⟨(R u64 Z3171 64),Z7749,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z732,(R Z4704 u115 115),Z732,Z732⟩,⟨Z1533,(R Z5805 u107 107),Z1533,Z1533⟩,⟨Z2318,Z7251,Z2318,Z2318⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z752,(R (R Z4936 u63 63) u127 127),Z752,Z752⟩,⟨Z1564,Z6197,Z1564,Z1564⟩,⟨(R u48 Z2359 48),Z7284,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R u65 Z202 65),Z3761,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u88 (R u68 Z1002 68) 88),(R (R Z5156 u63 63) u127 127),(R u88 (R u68 Z1002 68) 88),(R u88 (R u68 Z1002 68) 88)⟩,⟨Z1782,Z6879,Z1782,Z1782⟩,⟨Z2585,Z7447,Z2585,Z2585⟩⟩,⟨⟨(R Z462 u14 14),Z4175,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1174,(R (R Z5396 u63 63) u127 127),Z1174,Z1174⟩,⟨Z1957,Z7023,Z1957,Z1957⟩,⟨(R u117 Z2788 117),Z7585,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z683 78),Z4464,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1431,(R Z5621 u107 107),Z1431,Z1431⟩,⟨(R Z2082 u112 112),Z7159,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3341,Z7787,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3603,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u78 Z798 78),Z4977,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u64 Z1610 64),Z6561,(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨(R u48 Z2402 48),Z7327,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u78 Z263 78),Z3800,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u117 Z1056 117),Z5223,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1828 4),Z6913,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2667,Z7466,Z2667,Z2667⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4222,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R u88 Z1224 88),(R (R (R Z5442 u63 63) u91 91) u127 127),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z1977,Z7049,Z1977,Z1977⟩,⟨(R u64 Z2876 64),Z7620,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4552 u63 63) u127 127),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1473,Z5670,Z1473,Z1473⟩,⟨Z2162,Z7189,Z2162,Z2162⟩,⟨Z3390,Z7837,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3649,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z890,(R (R (R Z5028 u63 63) u107 107) u127 127),Z890,Z890⟩,⟨(R Z1655 u128 128),Z6783,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7383,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨Z329,Z3861,Z329,Z329⟩,⟨(R u88 Z1104 88),(R (R Z5312 u63 63) u127 127),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨(R u68 Z1864 68),Z6937,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2729 53),Z7491,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4308,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1293,(R (R Z5520 u63 63) u127 127),Z1293,Z1293⟩,⟨Z2013,Z7089,Z2013,Z2013⟩,⟨(R u57 Z2955 57),Z7719,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z715,Z4642,Z715,Z715⟩,⟨Z1511,(R Z5759 u107 107),Z1511,Z1511⟩,⟨(R Z2212 u59 59),Z7220,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3446⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3718,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z940,(R Z5088 u91 91),Z940,Z940⟩,⟨Z1738,Z6835,Z1738,Z1738⟩,⟨(R u64 (R u48 Z2470 48) 64),Z7413,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4118 u63 63) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1146,(R Z5343 u107 107),Z1146,Z1146⟩,⟨Z1919,Z6992,Z1919,Z1919⟩,⟨(R u53 Z2756 53),Z7535,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z627 78),Z4373,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z5586 u63 63) u127 127),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R u48 Z2038 48),Z7126,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),Z7756,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z736,(R (R Z4718 u63 63) u127 127),Z736,Z736⟩,⟨(R u78 Z1538 78),Z5826,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2323,Z7255,Z2323,Z2323⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3582,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z756,Z4948,Z756,Z756⟩,⟨Z1574,Z6361,Z1574,Z1574⟩,⟨Z2379,Z7294,Z2379,Z2379⟩⟩,⟨⟨(R u65 Z212 65),Z3778,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1010 68),(R (R Z5171 u63 63) u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1790,Z6891,Z1790,Z1790⟩,⟨(R (R Z2607 u113 113) u122 122),Z7451,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩⟩,⟨⟨Z476,(R (R Z4186 u63 63) u127 127),Z476,Z476⟩,⟨(R u88 Z1210 88),(R (R Z5407 u63 63) u127 127),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z1963,Z7031,Z1963,Z1963⟩,⟨(R u53 Z2807 53),Z7592,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z687 78),Z4474,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u124 Z1436 124),(R Z5627 u115 115),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u57 Z2100 57),Z7170,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3355,Z7799,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3617,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z833,(R Z4982 u107 107),Z833,Z833⟩,⟨Z1618,Z6728,Z1618,Z1618⟩,⟨(R u48 Z2408 48),Z7350,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z281,Z3806,Z281,Z281⟩,⟨(R u117 Z1064 117),Z5233,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1836 4),Z6919,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2692 u60 60),Z7472,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u4 Z551 4),Z4248,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u88 Z1230 88),(R (R Z5479 u91 91) u107 107),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1995,Z7058,Z1995,Z1995⟩,⟨Z2897,Z7691,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z703 78),Z4582,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R Z5686 u63 63) u127 127),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2180,Z7194,Z2180,Z2180⟩,⟨Z3417,Z7846,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3675,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z899,(R (R (R Z5050 u63 63) u115 115) u127 127),Z899,Z899⟩,⟨(R u65 Z1689 65),Z6789,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 Z2458 48),Z7389,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z334,Z3874,Z334,Z334⟩,⟨Z1110,(R Z5319 u91 91),Z1110,Z1110⟩,⟨(R u53 Z1879 53),Z6942,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2735 53),Z7512,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4314 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1300,Z5543,Z1300,Z1300⟩,⟨Z2021,Z7093,Z2021,Z2021⟩,⟨(R u124 (R u123 Z3088 123) 124),Z7733,(R u124 (R u123 Z3088 123) 124),(R u124 (R u123 Z3088 123) 124)⟩⟩,⟨⟨Z719,(R (R Z4648 u63 63) u127 127),Z719,Z719⟩,⟨(R Z1521 u14 14),(R (R Z5767 u63 63) u127 127),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R u124 Z2282 124),Z7238,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3724,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z966 u115 115),(R (R (R Z5101 u63 63) u91 91) u127 127),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1746,Z6850,Z1746,Z1746⟩,⟨(R u64 (R u48 Z2474 48) 64),Z7419,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨Z387,Z4126,Z387,Z387⟩,⟨(R u88 Z1156 88),Z5355,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1933,Z7003,Z1933,Z1933⟩,⟨(R u53 Z2760 53),Z7552,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z632 78),Z4397,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1358,Z5594,Z1358,Z1358⟩,⟨Z2057,Z7133,Z2057,Z2057⟩,⟨(R u64 (R u48 Z3278 48) 64),Z7763,(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩,⟨⟨Z740,(R (R Z4731 u63 63) u127 127),Z740,Z740⟩,⟨(R u78 Z1542 78),(R (R Z5834 u63 63) u127 127),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R (R Z2342 u105 105) u125 125),Z7262,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3543,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z745,Z4908,Z745,Z745⟩,⟨Z1553,(R (R (R Z5865 u63 63) u115 115) u127 127),Z1553,Z1553⟩,⟨Z2348,Z7274,Z2348,Z2348⟩⟩,⟨⟨(R u68 Z173 68),Z3735,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z973 4),Z5125,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1760,Z6859,Z1760,Z1760⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7436,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4136,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u88 Z1162 88),Z5378,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1945,Z7011,Z1945,Z1945⟩,⟨(R u117 Z2781 117),Z7561,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z641,(R (R Z4417 u63 63) u127 127),Z641,Z641⟩,⟨Z1395,(R (R Z5607 u63 63) u127 127),Z1395,Z1395⟩,⟨Z2068,Z7140,Z2068,Z2068⟩,⟨Z3319,Z7777,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u48 Z778 48),(R Z4956 u91 91),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R (R Z1601 u91 91) u127 127),Z6533,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u78 Z2384 78),Z7301,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨Z225,Z3787,Z225,Z225⟩,⟨Z1023,(R (R Z5192 u63 63) u127 127),Z1023,Z1023⟩,⟨(R (R Z1815 u107 107) u115 115),Z6904,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨Z2619,Z7457,Z2619,Z2619⟩⟩,⟨⟨Z493,(R Z4196 u91 91),Z493,Z493⟩,⟨(R u88 Z1216 88),(R (R (R Z5430 u63 63) u91 91) u127 127),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1970,Z7042,Z1970,Z1970⟩,⟨(R u53 Z2822 53),Z7601,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z692 78),Z4499,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1450,(R (R Z5642 u63 63) u127 127),Z1450,Z1450⟩,⟨Z2151,Z7179,Z2151,Z2151⟩,⟨Z3375,Z7813,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3635,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z864,Z5000,Z864,Z864⟩,⟨(R u88 Z1634 88),Z6749,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2419,Z7364,Z2419,Z2419⟩⟩,⟨⟨Z306,Z3833,Z306,Z306⟩,⟨Z1076,(R (R Z5276 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u68 Z1853 68),Z6926,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2707 124),Z7479,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z561 4),Z4258,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u57 Z1239 57),(R (R (R Z5498 u63 63) u91 91) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2005,Z7073,Z2005,Z2005⟩,⟨(R u57 Z2917 57),Z7701,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z708,(R (R Z4588 u63 63) u127 127),Z708,Z708⟩,⟨Z1500,(R (R Z5716 u63 63) u127 127),Z1500,Z1500⟩,⟨(R (R Z2187 u105 105) u122 122),Z7199,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3686,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z914,(R Z5058 u91 91),Z914,Z914⟩,⟨Z1718,Z6809,Z1718,Z1718⟩,⟨(R u48 Z2463 48),Z7402,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u4 Z347 4),Z3879,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u88 Z1117 88),Z5327,(R u88 Z1117 88),(R u88 Z1117 88)⟩,⟨(R u117 Z1905 117),Z6961,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2744 117),Z7522,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z618,(R (R Z4350 u91 91) u115 115),Z618,Z618⟩,⟨Z1311,Z5564,Z1311,Z1311⟩,⟨Z2026,Z7119,Z2026,Z2026⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7739,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z724,(R (R Z4690 u63 63) u127 127),Z724,Z724⟩,⟨Z1530,(R (R Z5788 u63 63) u127 127),Z1530,Z1530⟩,⟨Z2299,Z7248,Z2299,Z2299⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3570,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z749,(R Z4922 u91 91),Z749,Z749⟩,⟨Z1558,Z6061,Z1558,Z1558⟩,⟨Z2353,Z7280,Z2353,Z2353⟩⟩,⟨⟨(R u1 Z180 1),Z3741,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u4 Z986 4),Z5136,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1764,Z6871,Z1764,Z1764⟩,⟨Z2576,Z7442,Z2576,Z2576⟩⟩,⟨⟨Z440,Z4158,Z440,Z440⟩,⟨Z1167,(R (R (R Z5389 u63 63) u107 107) u127 127),Z1167,Z1167⟩,⟨Z1952,Z7018,Z1952,Z1952⟩,⟨(R u117 Z2785 117),Z7580,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z680 78),Z4427,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1418 u60 60),Z5615,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2079,Z7148,Z2079,Z2079⟩,⟨Z3331,Z7783,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u78 Z787 78),Z4966,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6549,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u78 Z2394 78),Z7305,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R Z250 u14 14),Z3794,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u53 Z1041 53),(R (R Z5207 u63 63) u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1822 4),Z6909,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2635 u59 59),Z7462,(R Z2635 u59 59),(R Z2635 u59 59)⟩⟩,⟨⟨Z520,Z4206,Z520,Z520⟩,⟨(R u88 Z1221 88),(R Z5435 u91 91),(R u88 Z1221 88),(R u88 Z1221 88)⟩,⟨Z1974,Z7046,Z1974,Z1974⟩,⟨(R (R Z2857 u115 115) u127 127),Z7609,(R (R Z2857 u115 115) u127 127),(R (R Z2857 u115 115) u127 127)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4512 u63 63) u127 127),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1470,(R (R Z5652 u63 63) u127 127),Z1470,Z1470⟩,⟨Z2158,Z7184,Z2158,Z2158⟩,⟨Z3384,Z7827,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3644,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z885,Z5017,Z885,Z885⟩,⟨(R u88 Z1643 88),Z6761,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z7372,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩⟩,⟨⟨Z323,Z3840,Z323,Z323⟩,⟨(R Z1100 u24 24),(R (R Z5302 u63 63) u127 127),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u68 Z1860 68),Z6933,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2722 53),Z7484,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4266,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u57 Z1250 57),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2010,Z7085,Z2010,Z2010⟩,⟨(R u57 Z2952 57),Z7708,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z712,(R (R (R Z4620 u63 63) u107 107) u127 127),Z712,Z712⟩,⟨Z1505,(R (R (R Z5746 u63 63) u115 115) u127 127),Z1505,Z1505⟩,⟨Z2204,Z7212,Z2204,Z2204⟩,Z3441⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3712,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z922,Z5075,Z922,Z922⟩,⟨Z1735,Z6831,Z1735,Z1735⟩,⟨(R u48 Z2467 48),Z7407,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u88 (R u68 Z366 68) 88),Z4091,(R u88 (R u68 Z366 68) 88),(R u88 (R u68 Z366 68) 88)⟩,⟨Z1121,(R (R Z5339 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u117 Z1913 117),Z6968,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2753,Z7527,Z2753,Z2753⟩⟩,⟨⟨(R Z622 u14 14),(R (R (R Z4367 u63 63) u91 91) u127 127),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R Z5576 u63 63) u127 127),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2030,Z7123,Z2030,Z2030⟩,⟨(R u64 Z3174 64),Z7751,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z733,(R (R (R Z4705 u63 63) u115 115) u127 127),Z733,Z733⟩,⟨(R u78 Z1534 78),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2319,Z7252,Z2319,Z2319⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z753,(R Z4937 u91 91),Z753,Z753⟩,⟨Z1565,Z6221,Z1565,Z1565⟩,⟨(R u48 Z2360 48),Z7287,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R u65 Z206 65),Z3763,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1004 68),(R Z5163 u107 107),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1787,Z6884,Z1787,Z1787⟩,⟨Z2599,Z7448,Z2599,Z2599⟩⟩,⟨⟨(R Z466 u14 14),Z4182,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1175,(R Z5403 u115 115),Z1175,Z1175⟩,⟨Z1959,Z7024,Z1959,Z1959⟩,⟨(R u117 Z2789 117),Z7586,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4465 u63 63) u127 127),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1432,(R Z5623 u107 107),Z1432,Z1432⟩,⟨(R u57 Z2086 57),Z7160,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3351,Z7788,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3609,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z809 u112 112),(R (R Z4978 u63 63) u127 127),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1612,Z6716,Z1612,Z1612⟩,⟨(R u48 Z2403 48),Z7329,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u78 Z269 78),Z3801,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u117 Z1058 117),Z5225,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1831 4),Z6914,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2689,Z7469,Z2689,Z2689⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4230,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u88 Z1226 88),(R (R (R Z5453 u63 63) u91 91) u127 127),(R u88 Z1226 88),(R u88 Z1226 88)⟩,⟨Z1982,Z7050,Z1982,Z1982⟩,⟨Z2891,Z7624,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z700 78),Z4560,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1475,(R (R Z5671 u63 63) u127 127),Z1475,Z1475⟩,⟨Z2173,Z7191,Z2173,Z2173⟩,⟨Z3412,Z7840,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3651,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z894,Z5034,Z894,Z894⟩,⟨Z1659,Z6784,Z1659,Z1659⟩,⟨(R u48 Z2455 48),Z7384,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨Z330,Z3866,Z330,Z330⟩,⟨(R u88 Z1105 88),(R Z5313 u91 91),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z1865,Z6938,Z1865,Z1865⟩,⟨(R u53 Z2731 53),Z7492,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4309 u63 63) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1294,Z5528,Z1294,Z1294⟩,⟨Z2014,Z7090,Z2014,Z2014⟩,⟨(R u57 Z2956 57),Z7720,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z716,Z4644,Z716,Z716⟩,⟨Z1513,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1513,Z1513⟩,⟨Z2242,Z7221,Z2242,Z2242⟩,Z3465⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3719,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z941,(R Z5094 u91 91),Z941,Z941⟩,⟨Z1740,Z6836,Z1740,Z1740⟩,⟨(R u64 (R u48 Z2471 48) 64),Z7414,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R u88 (R u68 Z377 68) 88),(R (R Z4120 u63 63) u127 127),(R u88 (R u68 Z377 68) 88),(R u88 (R u68 Z377 68) 88)⟩,⟨Z1147,Z5346,Z1147,Z1147⟩,⟨Z1924,Z6995,Z1924,Z1924⟩,⟨(R u53 Z2757 53),Z7536,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z628 78),Z4374,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1346,Z5587,Z1346,Z1346⟩,⟨(R u48 Z2041 48),Z7128,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),Z7759,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z737,(R (R Z4720 u63 63) u127 127),Z737,Z737⟩,⟨Z1539,(R (R Z5827 u63 63) u127 127),Z1539,Z1539⟩,⟨Z2325,Z7259,Z2325,Z2325⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3583,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z757,Z4950,Z757,Z757⟩,⟨Z1581,Z6409,Z1581,Z1581⟩,⟨Z2380,Z7296,Z2380,Z2380⟩⟩,⟨⟨(R u65 Z213 65),Z3780,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z1012 68),Z5181,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1791,Z6892,Z1791,Z1791⟩,⟨(R (R Z2608 u113 113) u122 122),Z7453,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4187 u63 63) u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u88 Z1211 88),(R (R (R Z5411 u63 63) u115 115) u127 127),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z1964,Z7034,Z1964,Z1964⟩,⟨(R u53 Z2809 53),Z7594,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z688 78),Z4482,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u124 Z1438 124),Z5630,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u57 Z2102 57),Z7173,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3357,Z7801,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3620,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z840 65),Z4987,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 Z1619 64),Z6731,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u48 Z2410 48),Z7353,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z291,Z3808,Z291,Z291⟩,⟨(R u117 Z1065 117),(R (R Z5234 u63 63) u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1837 4),Z6921,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 Z2703 124),Z7474,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4250 u63 63) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u88 Z1231 88),(R (R (R (R Z5480 u63 63) u91 91) u107 107) u127 127),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1998,Z7059,Z1998,Z1998⟩,⟨(R u88 Z2898 88),Z7692,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u78 Z704 78),Z4584,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z5697 u63 63) u127 127),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R (R Z2183 u105 105) u122 122),Z7195,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3418,Z7849,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3677,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z901,Z5052,Z901,Z901⟩,⟨(R u65 Z1692 65),Z6790,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u48 Z2459 48),Z7392,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u4 Z335 4),Z3875,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u88 Z1113 88),(R Z5321 u91 91),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨(R u53 Z1885 53),Z6943,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2736 53),Z7513,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4316 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1301,(R (R Z5550 u63 63) u127 127),Z1301,Z1301⟩,⟨Z2022,Z7096,Z2022,Z2022⟩,⟨(R u124 Z3098 124),Z7735,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z720,(R Z4674 u115 115),Z720,Z720⟩,⟨(R Z1526 u14 14),(R (R Z5778 u63 63) u127 127),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u124 Z2284 124),Z7239,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3725,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z967 u91 91) u115 115),Z5102,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1749,Z6852,Z1749,Z1749⟩,⟨(R u48 Z2476 48),Z7420,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨(R u1 Z389 1),Z4128,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u88 Z1157 88),Z5361,(R u88 Z1157 88),(R u88 Z1157 88)⟩,⟨Z1935,Z7004,Z1935,Z1935⟩,⟨(R u53 Z2761 53),Z7553,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z633 78),Z4398,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1363 u59 59),Z5596,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2059,Z7134,Z2059,Z2059⟩,⟨(R u64 Z3279 64),Z7766,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z741,(R (R Z4732 u63 63) u127 127),Z741,Z741⟩,⟨(R u78 Z1543 78),(R (R Z5837 u63 63) u127 127),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2344 u105 105) u125 125),Z7263,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3563,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z746,Z4917,Z746,Z746⟩,⟨Z1554,(R (R (R Z5868 u63 63) u115 115) u127 127),Z1554,Z1554⟩,⟨(R u48 Z2349 48),Z7275,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R u68 Z174 68),Z3737,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u4 Z978 4),(R (R Z5126 u63 63) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1761,Z6860,Z1761,Z1761⟩,⟨Z2560,Z7438,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z418 65),Z4142,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u88 Z1163 88),Z5380,(R u88 Z1163 88),(R u88 Z1163 88)⟩,⟨Z1948,Z7012,Z1948,Z1948⟩,⟨(R u117 Z2782 117),Z7562,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z644,(R (R Z4418 u63 63) u127 127),Z644,Z644⟩,⟨Z1396,(R Z5608 u107 107),Z1396,Z1396⟩,⟨Z2072,Z7141,Z2072,Z2072⟩,⟨Z3321,Z7778,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z779 u14 14),(R Z4960 u91 91),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6537,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2391,Z7302,Z2391,Z2391⟩⟩,⟨⟨Z228,Z3789,Z228,Z228⟩,⟨(R u53 Z1027 53),(R Z5193 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z1816 u107 107) u115 115),Z6906,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨Z2620,Z7458,Z2620,Z2620⟩⟩,⟨⟨Z512,Z4198,Z512,Z512⟩,⟨(R u88 Z1217 88),(R Z5431 u91 91),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z1971,Z7043,Z1971,Z1971⟩,⟨(R u117 Z2835 117),Z7602,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z693 78),Z4506,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1455,(R Z5645 u115 115),Z1455,Z1455⟩,⟨Z2154,Z7180,Z2154,Z2154⟩,⟨Z3376,Z7819,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3639,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z873,(R (R Z5001 u63 63) u127 127),Z873,Z873⟩,⟨Z1635,Z6754,Z1635,Z1635⟩,⟨Z2442,Z7365,Z2442,Z2442⟩⟩,⟨⟨Z316,Z3835,Z316,Z316⟩,⟨Z1081,(R Z5283 u107 107),Z1081,Z1081⟩,⟨(R u68 Z1854 68),Z6927,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2709 124),Z7480,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4260,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5502 u63 63) u91 91) u115 115) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2007,Z7076,Z2007,Z2007⟩,⟨(R u57 Z2928 57),Z7702,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z709,(R Z4614 u107 107),Z709,Z709⟩,⟨Z1501,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1501,Z1501⟩,⟨Z2194,Z7200,Z2194,Z2194⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3707,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z915,(R (R Z5072 u63 63) u127 127),Z915,Z915⟩,⟨Z1723,Z6814,Z1723,Z1723⟩,⟨(R u64 (R u48 Z2464 48) 64),Z7403,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨(R u4 Z352 4),Z3881,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u88 Z1118 88),Z5328,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u117 Z1907 117),Z6962,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2745 117),Z7523,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z619,(R Z4362 u91 91),Z619,Z619⟩,⟨Z1313,(R (R Z5565 u63 63) u127 127),Z1313,Z1313⟩,⟨Z2027,Z7120,Z2027,Z2027⟩,⟨Z3158,Z7745,Z3158,Z3158⟩⟩,⟨⟨Z725,(R (R Z4692 u63 63) u127 127),Z725,Z725⟩,⟨Z1531,(R Z5792 u107 107),Z1531,Z1531⟩,⟨Z2308,Z7249,Z2308,Z2308⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3572,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z750,Z4923,Z750,Z750⟩,⟨Z1559,Z6129,Z1559,Z1559⟩,⟨Z2354,Z7281,Z2354,Z2354⟩⟩,⟨⟨(R u1 Z181 1),Z3756,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u4 Z990 4),(R (R Z5137 u63 63) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1765,Z6875,Z1765,Z1765⟩,⟨Z2581,Z7444,Z2581,Z2581⟩⟩,⟨⟨Z456,(R Z4170 u115 115),Z456,Z456⟩,⟨Z1169,Z5393,Z1169,Z1169⟩,⟨Z1954,Z7019,Z1954,Z1954⟩,⟨(R u117 Z2786 117),Z7582,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4435 u107 107),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1419 u60 60),(R (R Z5616 u63 63) u127 127),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨(R Z2080 u112 112),Z7149,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3337,Z7784,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3601,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z790,Z4967,Z790,Z790⟩,⟨Z1606,Z6553,Z1606,Z1606⟩,⟨(R Z2395 u112 112),Z7310,(R Z2395 u112 112),(R Z2395 u112 112)⟩⟩,⟨⟨(R Z254 u14 14),Z3797,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u53 Z1043 53),(R Z5208 u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1825 4),Z6911,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2639 u59 59),Z7464,(R Z2639 u59 59),(R Z2639 u59 59)⟩⟩,⟨⟨(R Z540 u91 91),Z4214,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u88 Z1222 88),(R (R Z5438 u91 91) u115 115),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z1975,Z7047,Z1975,Z1975⟩,⟨Z2859,Z7615,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z697 78),Z4548,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1471,(R (R Z5662 u63 63) u127 127),Z1471,Z1471⟩,⟨Z2159,Z7185,Z2159,Z2159⟩,⟨Z3385,Z7833,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3645,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z887,Z5019,Z887,Z887⟩,⟨(R u88 Z1646 88),Z6779,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7377,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨Z327,Z3841,Z327,Z327⟩,⟨Z1101,(R (R (R Z5306 u63 63) u115 115) u127 127),Z1101,Z1101⟩,⟨(R u68 Z1862 68),Z6935,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2724 53),Z7486,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4294 u115 115),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u57 Z1251 57),Z5509,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2011,Z7086,Z2011,Z2011⟩,⟨(R u57 Z2953 57),Z7715,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z713,Z4626,Z713,Z713⟩,⟨Z1507,(R (R Z5749 u63 63) u127 127),Z1507,Z1507⟩,⟨Z2207,Z7217,Z2207,Z2207⟩,Z3443⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3713,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z935,Z5086,Z935,Z935⟩,⟨Z1736,Z6832,Z1736,Z1736⟩,⟨(R u64 (R u48 Z2468 48) 64),Z7408,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4115,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1127,Z5340,Z1127,Z1127⟩,⟨(R u117 Z1914 117),Z6982,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2754 53),Z7528,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4368 u63 63) u91 91) u127 127),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R (R Z5580 u63 63) u115 115) u127 127),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R u48 Z2032 48),Z7124,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3183,Z7754,Z3183,Z3183⟩⟩,⟨⟨Z734,(R (R (R Z4706 u63 63) u115 115) u127 127),Z734,Z734⟩,⟨Z1535,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1535,Z1535⟩,⟨Z2320,Z7253,Z2320,Z2320⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z754,Z4938,Z754,Z754⟩,⟨Z1567,Z6253,Z1567,Z1567⟩,⟨(R u48 Z2362 48),Z7288,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R u65 Z207 65),Z3775,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z5164 u63 63) u107 107) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1788,Z6886,Z1788,Z1788⟩,⟨Z2602,Z7449,Z2602,Z2602⟩⟩,⟨⟨(R u78 Z472 78),Z4184,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1181,Z5404,Z1181,Z1181⟩,⟨Z1961,Z7027,Z1961,Z1961⟩,⟨Z2805,Z7588,Z2805,Z2805⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4466 u63 63) u127 127),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u124 Z1433 124),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u57 Z2089 57),Z7164,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,Z7791,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3613,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z811,Z4979,Z811,Z811⟩,⟨(R u64 Z1613 64),Z6722,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u48 Z2405 48),Z7343,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u78 Z274 78),Z3803,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u117 Z1059 117),Z5227,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1833 4),Z6915,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2690 u60 60),Z7470,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z546,Z4232,Z546,Z546⟩,⟨(R u88 Z1228 88),(R (R (R Z5463 u63 63) u91 91) u127 127),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1984,Z7051,Z1984,Z1984⟩,⟨(R u88 Z2892 88),Z7627,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u78 Z701 78),Z4566,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1476,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1476,Z1476⟩,⟨Z2175,Z7192,Z2175,Z2175⟩,⟨Z3413,Z7843,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3671,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z895,(R (R Z5035 u63 63) u127 127),Z895,Z895⟩,⟨(R u1 Z1663 1),Z6785,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2456 48),Z7385,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z332,Z3868,Z332,Z332⟩,⟨Z1107,(R Z5315 u91 91),Z1107,Z1107⟩,⟨Z1871,Z6940,Z1871,Z1871⟩,⟨(R u53 Z2732 53),Z7496,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4310 u63 63) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1296,(R (R Z5531 u63 63) u127 127),Z1296,Z1296⟩,⟨Z2016,Z7091,Z2016,Z2016⟩,⟨(R u124 (R u123 Z3086 123) 124),Z7727,(R u124 (R u123 Z3086 123) 124),(R u124 (R u123 Z3086 123) 124)⟩⟩,⟨⟨Z717,(R (R Z4646 u63 63) u127 127),Z717,Z717⟩,⟨Z1515,(R Z5763 u115 115),Z1515,Z1515⟩,⟨(R u48 Z2243 48),Z7223,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3721,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z942,(R Z5098 u91 91),Z942,Z942⟩,⟨Z1743,Z6837,Z1743,Z1743⟩,⟨(R u48 Z2472 48),Z7416,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u68 Z378 68),Z4122,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1151 u24 24),Z5350,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1929,Z6997,Z1929,Z1929⟩,⟨(R u53 Z2758 53),Z7540,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z629 78),Z4381,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1347,Z5588,Z1347,Z1347⟩,⟨(R u48 Z2044 48),Z7131,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7760,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z738,(R (R Z4729 u63 63) u127 127),Z738,Z738⟩,⟨(R u78 Z1540 78),(R Z5830 u115 115),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2330,Z7260,Z2330,Z2330⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z758,(R (R Z4951 u63 63) u127 127),Z758,Z758⟩,⟨Z1582,Z6423,Z1582,Z1582⟩,⟨(R u78 Z2381 78),Z7297,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R u65 Z214 65),Z3782,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u88 (R u68 Z1013 68) 88),(R (R Z5182 u63 63) u127 127),(R u88 (R u68 Z1013 68) 88),(R u88 (R u68 Z1013 68) 88)⟩,⟨Z1792,Z6898,Z1792,Z1792⟩,⟨(R Z2609 u113 113),Z7454,(R Z2609 u113 113),(R Z2609 u113 113)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4188 u63 63) u127 127),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u88 Z1212 88),(R (R Z5414 u63 63) u127 127),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z1965,Z7038,Z1965,Z1965⟩,⟨(R u53 Z2810 53),Z7598,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z689 78),Z4484,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u124 Z1439 124),(R (R Z5631 u63 63) u127 127),(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z2136,Z7175,Z2136,Z2136⟩,⟨Z3359,Z7804,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3621,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z843 65),Z4989,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 Z1622 64),Z6733,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2412,Z7356,Z2412,Z2412⟩⟩,⟨⟨Z301,Z3809,Z301,Z301⟩,⟨(R u117 Z1067 117),(R (R Z5246 u63 63) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1838 4),Z6922,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2704,Z7475,Z2704,Z2704⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4251 u63 63) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u88 Z1232 88),(R Z5486 u91 91),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2001,Z7068,Z2001,Z2001⟩,⟨(R u88 Z2901 88),Z7693,(R u88 Z2901 88),(R u88 Z2901 88)⟩⟩,⟨⟨Z705,(R (R Z4585 u63 63) u127 127),Z705,Z705⟩,⟨(R Z1497 u125 125),(R (R (R Z5701 u63 63) u115 115) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2184 u105 105),Z7196,(R Z2184 u105 105),(R Z2184 u105 105)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3682,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z908,(R (R Z5053 u63 63) u127 127),Z908,Z908⟩,⟨(R u65 Z1698 65),Z6796,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 (R u48 Z2460 48) 64),Z7395,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨(R u4 Z339 4),Z3876,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u88 Z1114 88),(R Z5323 u91 91),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u53 Z1891 53),Z6944,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2737 117),Z7515,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z595,(R Z4322 u91 91),Z595,Z595⟩,⟨Z1302,(R Z5551 u107 107),Z1302,Z1302⟩,⟨Z2023,Z7098,Z2023,Z2023⟩,⟨(R (R u124 (R Z3104 u122 122) 124) u128 128),Z7736,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨Z721,(R Z4676 u115 115),Z721,Z721⟩,⟨Z1527,(R Z5781 u115 115),Z1527,Z1527⟩,⟨(R (R Z2290 u107 107) u112 112),Z7242,(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,Z3477⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3726,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z968 u91 91) u115 115),Z5111,(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1750,Z6853,Z1750,Z1750⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7421,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4130 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u88 Z1158 88),(R (R Z5362 u63 63) u127 127),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1937,Z7005,Z1937,Z1937⟩,⟨(R u53 Z2762 53),Z7554,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z634 78),Z4400,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1364 u59 59),(R (R Z5597 u63 63) u127 127),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z2060,Z7137,Z2060,Z2060⟩,⟨(R u64 (R u48 Z3280 48) 64),Z7769,(R u64 (R u48 Z3280 48) 64),(R u64 (R u48 Z3280 48) 64)⟩⟩,⟨⟨Z742,Z4905,Z742,Z742⟩,⟨(R u78 Z1545 78),(R (R (R Z5856 u63 63) u115 115) u127 127),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2345 u125 125),Z7267,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3566,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z747,Z4919,Z747,Z747⟩,⟨Z1555,(R (R Z5871 u63 63) u127 127),Z1555,Z1555⟩,⟨(R u48 Z2350 48),Z7278,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z175,Z3738,Z175,Z175⟩,⟨(R u4 Z980 4),Z5130,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1762,Z6865,Z1762,Z1762⟩,⟨Z2572,Z7439,Z2572,Z2572⟩⟩,⟨⟨(R u65 Z424 65),Z4150,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u88 Z1164 88),(R (R Z5381 u63 63) u127 127),(R u88 Z1164 88),(R u88 Z1164 88)⟩,⟨Z1949,Z7013,Z1949,Z1949⟩,⟨(R u117 Z2783 117),Z7578,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z651,(R (R Z4419 u63 63) u127 127),Z651,Z651⟩,⟨Z1406,Z5609,Z1406,Z1406⟩,⟨(R Z2077 u112 112),Z7142,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3323,Z7779,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u78 Z785 78),(R Z4964 u91 91),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1603 u127 127),Z6541,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u78 Z2392 78),Z7303,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨Z244,Z3792,Z244,Z244⟩,⟨(R u53 Z1032 53),Z5204,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z1817 u107 107) u115 115),Z6907,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2623,Z7459,Z2623,Z2623⟩⟩,⟨⟨Z514,Z4200,Z514,Z514⟩,⟨(R u88 Z1218 88),(R Z5432 u91 91),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1972,Z7044,Z1972,Z1972⟩,⟨(R u117 Z2836 117),Z7603,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z694 78),Z4508,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1459,(R (R (R Z5646 u63 63) u115 115) u127 127),Z1459,Z1459⟩,⟨Z2155,Z7182,Z2155,Z2155⟩,⟨Z3378,Z7820,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3641,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z879,(R (R Z5011 u63 63) u127 127),Z879,Z879⟩,⟨(R u88 Z1637 88),Z6755,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7366,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩⟩,⟨⟨Z317,Z3837,Z317,Z317⟩,⟨Z1093,(R (R Z5291 u63 63) u127 127),Z1093,Z1093⟩,⟨(R u68 Z1857 68),Z6928,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2710 124),Z7481,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4262,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u57 Z1245 57),(R Z5504 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2008,Z7079,Z2008,Z2008⟩,⟨(R (R u57 Z2929 57) u59 59),Z7703,(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨Z710,(R Z4616 u107 107),Z710,Z710⟩,⟨Z1502,(R (R Z5731 u63 63) u127 127),Z1502,Z1502⟩,⟨Z2196,Z7204,Z2196,Z2196⟩,Z3428⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3708,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z916,(R Z5073 u91 91),Z916,Z916⟩,⟨Z1729,Z6815,Z1729,Z1729⟩,⟨(R u48 Z2465 48),Z7405,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u68 Z361 68),Z3918,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1119,Z5336,Z1119,Z1119⟩,⟨(R u117 Z1909 117),Z6964,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2751 117),Z7525,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4364 u91 91),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1328,Z5573,Z1328,Z1328⟩,⟨Z2028,Z7121,Z2028,Z2028⟩,⟨(R u64 Z3170 64),Z7748,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z728,(R Z4702 u115 115),Z728,Z728⟩,⟨(R u78 Z1532 78),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2316,Z7250,Z2316,Z2316⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z751,Z4935,Z751,Z751⟩,⟨Z1561,Z6193,Z1561,Z1561⟩,⟨Z2356,Z7283,Z2356,Z2356⟩⟩,⟨⟨(R u1 Z186 1),Z3759,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z999 68),(R (R Z5147 u63 63) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1770,Z6878,Z1770,Z1770⟩,⟨Z2582,Z7445,Z2582,Z2582⟩⟩,⟨⟨(R Z461 u14 14),(R Z4172 u115 115),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1172,Z5395,Z1172,Z1172⟩,⟨Z1955,Z7020,Z1955,Z1955⟩,⟨(R u117 Z2787 117),Z7584,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z682 78),Z4463,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1420 u60 60),(R Z5619 u107 107),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R Z2081 u112 112),Z7155,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3339,Z7785,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3602,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u78 Z796 78),Z4973,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1607,Z6557,Z1607,Z1607⟩,⟨Z2401,Z7317,Z2401,Z2401⟩⟩,⟨⟨(R u78 Z262 78),Z3799,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u117 Z1053 117),(R (R (R Z5221 u63 63) u91 91) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1827 4),Z6912,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,Z7465,Z2666,Z2666⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4218 u107 107),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R u88 Z1223 88),(R Z5441 u91 91),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z1976,Z7048,Z1976,Z1976⟩,⟨Z2865,Z7618,Z2865,Z2865⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4550 u63 63) u127 127),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1472,Z5664,Z1472,Z1472⟩,⟨Z2161,Z7186,Z2161,Z2161⟩,⟨Z3386,Z7834,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3647,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z888,(R (R Z5020 u63 63) u127 127),Z888,Z888⟩,⟨(R u88 Z1649 88),Z6782,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7380,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩⟩,⟨⟨Z328,Z3854,Z328,Z328⟩,⟨(R u88 Z1103 88),(R (R Z5309 u63 63) u127 127),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u68 Z1863 68),Z6936,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2725 53),Z7490,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4306,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1288,Z5519,Z1288,Z1288⟩,⟨Z2012,Z7087,Z2012,Z2012⟩,⟨(R u57 Z2954 57),Z7718,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z714,(R Z4630 u115 115),Z714,Z714⟩,⟨Z1509,(R (R Z5752 u63 63) u127 127),Z1509,Z1509⟩,⟨(R Z2210 u59 59),Z7218,(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3445⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3715,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z938,(R (R Z5087 u63 63) u127 127),Z938,Z938⟩,⟨Z1737,Z6833,Z1737,Z1737⟩,⟨(R u48 Z2469 48),Z7412,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u88 (R u68 Z372 68) 88),Z4116,(R u88 (R u68 Z372 68) 88),(R u88 (R u68 Z372 68) 88)⟩,⟨Z1129,Z5342,Z1129,Z1129⟩,⟨(R u117 Z1917 117),Z6989,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2755 53),Z7533,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z626 78),Z4371,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R Z5583 u63 63) u127 127),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2033,Z7125,Z2033,Z2033⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),Z7755,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z735,(R (R (R Z4708 u63 63) u115 115) u127 127),Z735,Z735⟩,⟨(R u78 Z1536 78),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2321,Z7254,Z2321,Z2321⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3581,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z755,Z4939,Z755,Z755⟩,⟨Z1570,Z6309,Z1570,Z1570⟩,⟨Z2365,Z7290,Z2365,Z2365⟩⟩,⟨⟨(R u65 Z208 65),Z3776,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u88 (R u68 Z1008 68) 88),Z5170,(R u88 (R u68 Z1008 68) 88),(R u88 (R u68 Z1008 68) 88)⟩,⟨Z1789,Z6890,Z1789,Z1789⟩,⟨Z2605,Z7450,Z2605,Z2605⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4185 u63 63) u127 127),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u88 Z1209 88),Z5406,(R u88 Z1209 88),(R u88 Z1209 88)⟩,⟨Z1962,Z7028,Z1962,Z1962⟩,⟨Z2806,Z7591,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4468 u63 63) u127 127),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u124 Z1435 124),Z5626,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u57 Z2095 57),Z7167,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,Z7797,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3614,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u1 Z814 1),Z4981,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 Z1616 64),Z6725,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u48 Z2406 48),Z7344,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z277,Z3805,Z277,Z277⟩,⟨(R u117 Z1062 117),Z5229,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1834 4),Z6917,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2691 u60 60),Z7471,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4234 u115 115),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u88 Z1229 88),(R (R (R Z5472 u63 63) u91 91) u127 127),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1986,Z7057,Z1986,Z1986⟩,⟨(R u88 Z2895 88),Z7688,(R u88 Z2895 88),(R u88 Z2895 88)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4570 u115 115),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1487,Z5685,Z1487,Z1487⟩,⟨Z2177,Z7193,Z2177,Z2177⟩,⟨Z3415,Z7844,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3674,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z897,(R (R Z5046 u63 63) u127 127),Z897,Z897⟩,⟨Z1680,Z6787,Z1680,Z1680⟩,⟨(R u64 (R u48 Z2457 48) 64),Z7388,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨Z333,Z3873,Z333,Z333⟩,⟨Z1108,(R (R Z5318 u91 91) u107 107),Z1108,Z1108⟩,⟨(R u53 Z1874 53),Z6941,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2733 53),Z7499,(R u53 Z2733 53),(R u53 Z2733 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4312 u63 63) u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1299,(R (R Z5541 u63 63) u127 127),Z1299,Z1299⟩,⟨Z2018,Z7092,Z2018,Z2018⟩,⟨(R u124 (R u123 Z3087 123) 124),Z7728,(R u124 (R u123 Z3087 123) 124),(R u124 (R u123 Z3087 123) 124)⟩⟩,⟨⟨Z718,(R (R Z4647 u63 63) u127 127),Z718,Z718⟩,⟨Z1518,Z5766,Z1518,Z1518⟩,⟨(R Z2266 u60 60),Z7224,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3722,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z964 u91 91),(R Z5100 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1744,Z6845,Z1744,Z1744⟩,⟨(R u64 (R u48 Z2473 48) 64),Z7418,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u88 (R u68 Z379 68) 88),Z4124,(R u88 (R u68 Z379 68) 88),(R u88 (R u68 Z379 68) 88)⟩,⟨(R Z1153 u24 24),(R (R Z5351 u63 63) u127 127),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1931,Z6998,Z1931,Z1931⟩,⟨(R u53 Z2759 53),Z7541,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z631 78),Z4382,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1349,Z5590,Z1349,Z1349⟩,⟨(R u48 Z2045 48),Z7132,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3209 u122 122) u125 125),Z7761,(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨Z739,(R (R Z4730 u63 63) u127 127),Z739,Z739⟩,⟨Z1541,(R (R (R Z5831 u63 63) u115 115) u127 127),Z1541,Z1541⟩,⟨Z2336,Z7261,Z2336,Z2336⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3586,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u48 Z768 48),(R Z4952 u91 91),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1587,Z6437,Z1587,Z1587⟩,⟨Z2382,Z7298,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z218 65),Z3783,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u88 (R u68 Z1015 68) 88),(R (R (R Z5186 u63 63) u115 115) u127 127),(R u88 (R u68 Z1015 68) 88),(R u88 (R u68 Z1015 68) 88)⟩,⟨(R Z1813 u107 107),Z6901,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2610 u113 113) u122 122),Z7455,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩⟩,⟨⟨(R u78 Z485 78),Z4190,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u88 Z1213 88),(R (R Z5417 u63 63) u127 127),(R u88 Z1213 88),(R u88 Z1213 88)⟩,⟨Z1966,Z7039,Z1966,Z1966⟩,⟨(R u53 Z2818 53),Z7599,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z690 78),Z4490,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1441 u91 91),(R Z5638 u115 115),(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨Z2147,Z7177,Z2147,Z2147⟩,⟨Z3372,Z7805,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3632,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u65 Z849 65),(R (R Z4990 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 Z1625 64),Z6740,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2414,Z7359,Z2414,Z2414⟩⟩,⟨⟨Z302,Z3823,Z302,Z302⟩,⟨(R u117 Z1069 117),(R (R Z5257 u63 63) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1848 68),Z6923,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2705,Z7476,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4252 u63 63) u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u88 Z1233 88),(R (R (R Z5487 u63 63) u91 91) u127 127),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z2003,Z7071,Z2003,Z2003⟩,⟨(R u88 Z2904 88),Z7694,(R u88 Z2904 88),(R u88 Z2904 88)⟩⟩,⟨⟨Z706,(R (R Z4586 u63 63) u127 127),Z706,Z706⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z5704 u63 63) u127 127),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R (R Z2185 u105 105) u122 122),Z7197,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3683,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z911,(R (R Z5056 u63 63) u127 127),Z911,Z911⟩,⟨(R (R Z1706 u105 105) u113 113),Z6803,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u48 Z2461 48),Z7400,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u4 Z341 4),Z3877,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u88 Z1115 88),(R Z5325 u91 91),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R u117 Z1900 117),Z6948,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2740 117),Z7516,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z599,(R Z4346 u91 91),Z599,Z599⟩,⟨Z1305,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1305,Z1305⟩,⟨Z2024,Z7104,Z2024,Z2024⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7737,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z722,Z4679,Z722,Z722⟩,⟨Z1528,(R (R (R Z5782 u63 63) u115 115) u127 127),Z1528,Z1528⟩,⟨Z2295,Z7244,Z2295,Z2295⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3730,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z969 u91 91) u115 115),Z5113,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1752,Z6854,Z1752,Z1752⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7434,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4132 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u88 Z1160 88),(R (R Z5372 u63 63) u127 127),(R u88 Z1160 88),(R u88 Z1160 88)⟩,⟨Z1939,Z7006,Z1939,Z1939⟩,⟨(R u53 Z2763 53),Z7557,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z635 78),Z4415,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1367 u59 59),Z5602,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2062,Z7138,Z2062,Z2062⟩,⟨(R u64 (R u48 Z3284 48) 64),Z7772,(R u64 (R u48 Z3284 48) 64),(R u64 (R u48 Z3284 48) 64)⟩⟩,⟨⟨Z743,(R Z4906 u91 91),Z743,Z743⟩,⟨(R u78 Z1546 78),(R (R Z5859 u63 63) u127 127),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7268,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3539⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32014 ok32014)
