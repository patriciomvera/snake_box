import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s35592 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506559) (lf 990883188224344096) (lf 90117)) (node (lf 7010483411371519295630) (lf 11543511084) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8412670172895966150788) (lf 1022431475360464928) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241449) (lf 6051252710184853962766) (lf 15638241449) (lf 15638241449))) (node (node (lf 1138699) (lf 1105974) (lf 990899681167441956) (lf 1138699)) (node (lf 7046832169) (lf 15435874358) (lf 7046832169) (lf 7046832169)) (node (lf 121509793800333) (lf 1022424880169648188) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 7674539170375017906196) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 837756396002066460) (lf 122058407641144) (lf 14027202705)) (node (lf 96218744414351) (lf 14362083414) (lf 96218744414351) (lf 96218744414351)) (node (lf 47834326425623) (lf 990869992742436876) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326229) (lf 7969687076654419230742) (lf 3326229) (lf 3326229))) (node (node (lf 50031738740763) (lf 15435874332) (lf 990910679236673616) (lf 50031738740763)) (node (lf 103916399648923) (lf 1022401787740766228) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733455565) (lf 972854491232010252) (lf 121510733455565) (lf 121510733455565)) (node (lf 3227975) (lf 7674566195271317061658) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 9060483100) (lf 120957016932384) (lf 1335435)) (node (lf 10625756950164884652056) (lf 11677384750) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 5436416071) (lf 124809335046180) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 990883187016384526) (lf 1958059) (lf 1958059))) (node (node (lf 42334217805837) (lf 112159246368844) (lf 891803990382542886) (lf 42334217805837)) (node (lf 11611234443) (lf 102262098362426) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192783) (lf 124809335259198) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986667575) (lf 7674584206371291693076) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 94566456066076) (lf 7231979464182001549372) (lf 1220629)) (node (lf 62125695672337) (lf 15301853284) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804653068487) (lf 5682272791614206427148) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178785) (lf 999889287296352278) (lf 3178785) (lf 3178785))) (node (node (lf 8043618172539877081226) (lf 837756397344473118) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576148527) (lf 1022401787874983958) (lf 34638576148527) (lf 34638576148527)) (node (lf 827491) (lf 8560172032700990390284) (lf 827491) (lf 827491)) (node (lf 3178841) (lf 7231916395095520575514) (lf 3178841) (lf 3178841)))) (node (node (node (lf 188423) (lf 86870479323166) (lf 8560145022098342395936) (lf 188423)) (node (lf 10773348921001831055364) (lf 1026916379263762478) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14564335817) (lf 1044959919260631078) (lf 14564335817) (lf 14564335817)) (node (lf 130307430383788) (lf 990895281644470286) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 81604190059559036492267526) (lf 117656804655190) (lf 999913477626265638) (lf 81604190059559036492267526)) (node (lf 97318390292621) (lf 963882478899740748) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 1022435875957178438) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884832141374) (lf 120956211626004) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 84023517546404981246148614) (lf 8456159260) (lf 1044956072446328892) (lf 84023517546404981246148614)) (node (lf 1466515) (lf 1130507969470382092) (lf 1466515) (lf 1466515)) (node (lf 12691792317210438565912) (lf 7674539165976971395084) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3457325) (lf 7231970436092025864214) (lf 3457325) (lf 3457325))) (node (node (lf 18144022454287) (lf 117658348077086) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564861) (lf 124809334931478) (lf 1564861) (lf 1564861)) (node (lf 128108474179749) (lf 6936642382528994508814) (lf 128108474179749) (lf 128108474179749)) (node (lf 3514795) (lf 8560136011600552755226) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598057) (lf 95666572230702) (lf 990910676015448096) (lf 598057)) (node (lf 127005338443943) (lf 112155421147190) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388872717) (lf 124807186710584) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992464) (lf 122060555796494) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957263) (lf 125351842578439) (lf 7674728336952530599984) (lf 5435957263)) (node (lf 8707709974640019669132) (lf 15301640270) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510599237843) (lf 124809469689944) (lf 121510599237843) (lf 121510599237843)) (node (lf 3178765) (lf 990900779605344276) (lf 3178765) (lf 3178765))) (node (node (lf 5972893717) (lf 116554675683356) (lf 1044957172092174398) (lf 5972893717)) (node (lf 34638307581975) (lf 1022407284896333838) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558312547386998810) (lf 7674584201973245181964) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3326265) (lf 990906277297782806) (lf 3326265) (lf 3326265))) (node (node (lf 88521357582479) (lf 95669054717996) (lf 88521357582479) (lf 88521357582479)) (node (lf 8338874188302428700867) (lf 1022435873004388378) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 999881590177972238) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457393) (lf 999913476820959258) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286727) (lf 86863432089605) (lf 7010555469509138186272) (lf 286727)) (node (lf 8191210140627843072142) (lf 126455380754476) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 98531217785703672605851654) (lf 138003474546720) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909387) (lf 6936696425724523053070) (lf 909387) (lf 909387))) (node (node (lf 5033385995) (lf 102263641718842) (lf 122060555976740) (lf 5033385995)) (node (lf 15637749927) (lf 918836585008037946) (lf 15637749927) (lf 15637749927)) (node (lf 8707800064226900869260) (lf 1022435875286089788) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859795) (lf 8559982885914686996500) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 1035914782559158300) (lf 122058541875256) (lf 1812111379)) (node (lf 131404458745999) (lf 14630518874) (lf 131404458745999) (lf 131404458745999)) (node (lf 12618104419007622332438) (lf 6051198665889813790732) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3277079) (lf 6125039690877872898070) (lf 3277079) (lf 3277079))) (node (node (lf 102815008776339) (lf 1032220) (lf 1044956073788506192) (lf 102815008776339)) (node (lf 9224227824150620029082) (lf 1022413882368851988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245099679) (lf 7674692288364302270476) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391821) (lf 8560009910810986151962) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597603) (lf 229381) (lf 7231970441589584003104) (lf 1597603)) (node (lf 10805829777) (lf 837765195719196718) (lf 10805829777) (lf 10805829777)) (node (lf 5973286981) (lf 124805710282790) (lf 5973286981) (lf 5973286981)) (node (lf 2056363) (lf 7674638246268285353998) (lf 2056363) (lf 2056363))) (node (node (lf 81000834017453136398098436) (lf 117656804573262) (lf 1044926379994841126) (lf 81000834017453136398098436)) (node (lf 12550758563) (lf 126456320278586) (lf 12550758563) (lf 12550758563)) (node (lf 62128917192777) (lf 1044959920871243838) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023657) (lf 7010510426915794632724) (lf 2023657) (lf 2023657))) (node (node (lf 10182981046451145187332) (lf 1035923578652311580) (lf 990896384243122236) (lf 10182981046451145187332)) (node (lf 97318524526761) (lf 1022395190134030348) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798002144061571270) (lf 6936651388628737638412) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178789) (lf 990883187553255446) (lf 3178789) (lf 3178789))) (node (node (lf 15944730714125) (lf 837756400565698590) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705583) (lf 1022407285433204758) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 7969930265536739541004) (lf 1859779) (lf 1859779)) (node (lf 3293529) (lf 846761396367982618) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1237127) (lf 1035922479140667399) (lf 990899680899006496) (lf 1237127)) (node (lf 15369281699) (lf 95665968119854) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 1130507971886301232) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 990896381156114446) (lf 7584211023) (lf 7584211023))) (node (node (lf 87420906365067) (lf 119855828041818) (lf 936845484885475376) (lf 87420906365067)) (node (lf 97318390243469) (lf 112158642667596) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 138003609075782) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 7231970434992514236436) (lf 3195139) (lf 3195139))) (node (node (lf 711652314142883974) (lf 12482723868) (lf 999906882167013438) (lf 711652314142883974)) (node (lf 12685041813) (lf 1022435872064864268) (lf 12685041813) (lf 12685041813)) (node (lf 119311441764553) (lf 8559982881516640485388) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178801) (lf 999902481436082198) (lf 3178801) (lf 3178801))) (node (node (lf 34636831121423) (lf 10603986974) (lf 34636831121423) (lf 34636831121423)) (node (lf 12685025441) (lf 1044959918186889238) (lf 12685025441) (lf 12685025441)) (node (lf 1044961022799544484) (lf 999880490666328078) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3408231) (lf 7969849208440028119066) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1384583) (lf 95665967710215) (lf 1044956070567280672) (lf 1384583)) (node (lf 1035920284480454790) (lf 7516831798) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124497688531337228) (lf 124807723647032) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 958563) (lf 675621311724306452) (lf 958563) (lf 958563))) (node (node (lf 3288604689) (lf 15435874309) (lf 990900781484392496) (lf 3288604689)) (node (lf 34637904994343) (lf 917582) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510599237829) (lf 16846143708) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293453) (lf 999917874464882708) (lf 3293453) (lf 3293453))) (node (node (lf 10268893333) (lf 14362001436) (lf 8560226106682844512324) (lf 10268893333)) (node (lf 1405154423445192728) (lf 1022420479036063758) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 122610379350171) (lf 7969741114352389636108) (lf 122610379350171) (lf 122610379350171)) (node (lf 3473723) (lf 999917874599100438) (lf 3473723) (lf 3473723))) (node (node (lf 122606352326799) (lf 11543167020) (lf 122606352326799) (lf 122606352326799)) (node (lf 97926681079912863791333380) (lf 138003608715290) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 6125012664882062114830) (lf 1908841) (lf 1908841)) (node (lf 3424627) (lf 6493992592248802672672) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548875) (lf 9060139036) (lf 7969786161343779700768) (lf 548875)) (node (lf 18144022470673) (lf 11543756844) (lf 18144022470673) (lf 18144022470673)) (node (lf 127008023044291) (lf 1022408385884373028) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 7674566188674247294990) (lf 1958125) (lf 1958125))) (node (node (lf 13624254603) (lf 102263641997370) (lf 7010555472807673069606) (lf 13624254603)) (node (lf 1044931881915957412) (lf 963872580610670650) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 44535523106831) (lf 120958896529468) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852564565) (lf 6936696429023057936404) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013707411) (lf 783720896249823260) (lf 120960238354488) (lf 12013707411)) (node (lf 8781505959783715651726) (lf 14630764634) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804653084887) (lf 6936642381429482881036) (lf 135804653084887) (lf 135804653084887)) (node (lf 3195163) (lf 7010483406417541988374) (lf 3195163) (lf 3195163))) (node (node (lf 120409073901723) (lf 8043564129339985739806) (lf 1044957173837004888) (lf 120409073901723)) (node (lf 1548349) (lf 1022425976996937748) (lf 1548349) (lf 1548349)) (node (lf 14967062686) (lf 8560136003903971360780) (lf 14967062686) (lf 14967062686)) (node (lf 3408207) (lf 6936723453919357091866) (lf 3408207) (lf 3408207)))) (node (node (node (lf 303109) (lf 783713199668314117) (lf 999902482107170848) (lf 303109)) (node (lf 11476967587) (lf 918829987938271278) (lf 11476967587) (lf 11476967587)) (node (lf 7047159881) (lf 1130507971215212582) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 855761998687174670) (lf 7584194661) (lf 7584194661))) (node (node (lf 112711552868493) (lf 638981) (lf 7969840207837843128358) (lf 112711552868493)) (node (lf 33538393350187) (lf 954875276826361932) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027423944) (lf 1022435875822960708) (lf 14027423944) (lf 14027423944)) (node (lf 16510681304) (lf 7010555462912068419604) (lf 16510681304) (lf 16510681304))) (node (node (lf 954846693886673028) (lf 102258474139676) (lf 7969876248729490063420) (lf 954846693886673028)) (node (lf 11879702673) (lf 1022401787203895308) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061472918) (lf 990874390789013516) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326245) (lf 990888685111476246) (lf 3326245) (lf 3326245))) (node (node (lf 33537319477269) (lf 112160789856286) (lf 33537319477269) (lf 33537319477269)) (node (lf 69823216672799) (lf 124804636540950) (lf 69823216672799) (lf 69823216672799)) (node (lf 64328477483077) (lf 990910674673270796) (lf 64328477483077) (lf 64328477483077)) (node (lf 3473755) (lf 120956614279194) (lf 3473755) (lf 3473755)))) (node (node (node (lf 139271) (lf 11543830572) (lf 7969885240535582031904) (lf 139271)) (node (lf 15369347237) (lf 1035923580263383086) (lf 15369347237) (lf 15369347237)) (node (lf 6107521091) (lf 1130517867491098672) (lf 6107521091) (lf 6107521091)) (node (lf 7449927727) (lf 999906878945787918) (lf 7449927727) (lf 7449927727))) (node (node (lf 711647915559436422) (lf 126452897726560) (lf 7010609521500759752752) (lf 711647915559436422)) (node (lf 130304007577741) (lf 1035945568885194830) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 138003474939984) (lf 14698569923) (lf 14698569923)) (node (lf 3547567) (lf 999902481301864468) (lf 3547567) (lf 3547567))) (node (node (lf 963857191810515078) (lf 112157702848540) (lf 990906279982137406) (lf 963857191810515078)) (node (lf 12617924756) (lf 138003608600588) (lf 12617924756) (lf 12617924756)) (node (lf 14564384921) (lf 6936696424625011425292) (lf 14564384921) (lf 14564384921)) (node (lf 3309873) (lf 999903580947726358) (lf 3309873) (lf 3309873))) (node (node (lf 34636696838159) (lf 126454441230366) (lf 34636696838159) (lf 34636696838159)) (node (lf 104466222547104) (lf 1022413882771505178) (lf 104466222547104) (lf 104466222547104)) (node (lf 108203214782563847118798918) (lf 6493929531958414721038) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3228009) (lf 7305793443383040573466) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1384581) (lf 9060335670) (lf 990888686051000356) (lf 1384581)) (node (lf 2751782949) (lf 1035945568885194806) (lf 2751782949) (lf 2751782949)) (node (lf 121509793849485) (lf 124809065988152) (lf 121509793849485) (lf 121509793849485)) (node (lf 974931) (lf 990874391325884436) (lf 974931) (lf 974931))) (node (node (lf 10805715087) (lf 1106032) (lf 990910677089189936) (lf 10805715087)) (node (lf 91277957943850287122169894) (lf 14227865684) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 990910679573217476) (lf 138004280361064) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3244303) (lf 5903651740395191353366) (lf 3244303) (lf 3244303))) (node (node (lf 14563877013) (lf 126450683084828) (lf 990906280519008326) (lf 14563877013)) (node (lf 1531963) (lf 1022425976594284558) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 7231916387398939181068) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309885) (lf 6051252716781923729434) (lf 3309885) (lf 3309885))) (node (node (lf 122606218076311) (lf 837764097147093036) (lf 122606218076311) (lf 122606218076311)) (node (lf 125907840311491) (lf 1022413883174158368) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454227529) (lf 7010456380421731205134) (lf 62129454227529) (lf 62129454227529)) (node (lf 3187075) (lf 7231862355198526914592) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 9060335644) (lf 846764694902865952) (lf 1204357)) (node (lf 53328528777241) (lf 954858784151748654) (lf 53328528777241) (lf 53328528777241)) (node (lf 1035945575462789254) (lf 1022421580024102948) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941675) (lf 8560009904213916385294) (lf 1941675) (lf 1941675))) (node (node (lf 11476885643) (lf 12483354682) (lf 8560081975002093977638) (lf 11476885643)) (node (lf 3959808043) (lf 116560715481146) (lf 3959808043) (lf 3959808043)) (node (lf 1712209) (lf 1022425979815510078) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 990879888884105236) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 963864884028997660) (lf 122060286918712) (lf 14161207443)) (node (lf 62125695688749) (lf 8456634464) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804250415255) (lf 7969660049559096819724) (lf 135804250415255) (lf 135804250415255)) (node (lf 3490077) (lf 990879889018322966) (lf 3490077) (lf 3490077))) (node (node (lf 981871590588432522) (lf 837756396002263070) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12685107373) (lf 138003474448404) (lf 12685107373) (lf 12685107373)) (node (lf 193520556769312) (lf 990896381021896716) (lf 193520556769312) (lf 193520556769312)) (node (lf 3244369) (lf 990883187821690906) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1351813) (lf 86868935032839) (lf 7674701306558673305632) (lf 1351813)) (node (lf 1351717) (lf 116559910174766) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 1022435873809694758) (lf 15638012103) (lf 15638012103)) (node (lf 7315497005) (lf 122055320600590) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891648401540) (lf 9060728910) (lf 7969849215037097885734) (lf 918828891648401540)) (node (lf 33538393350157) (lf 112158642389068) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027391120) (lf 124809469526084) (lf 14027391120) (lf 14027391120)) (node (lf 2056411) (lf 846758097833099284) (lf 2056411) (lf 2056411))) (node (node (lf 47832447000599) (lf 6442893340) (lf 999913479102660668) (lf 47832447000599)) (node (lf 1466419) (lf 1022413881831981068) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 6493947545257412608012) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260711) (lf 972859988790149142) (lf 3260711) (lf 3260711))) (node (node (lf 10478020865789331144716) (lf 86868935426078) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819226783) (lf 1022424877619511318) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076773038304280612) (lf 1044957168736731148) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375457) (lf 7674692296060883664922) (lf 3375457) (lf 3375457)))) (node (node (node (lf 204817) (lf 837765192095219719) (lf 7969930276531855818784) (lf 204817)) (node (lf 56628540203047) (lf 918836583665713206) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980235) (lf 138003474677808) (lf 13758980235) (lf 13758980235)) (node (lf 16040911023) (lf 999913476015652878) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 1089632) (lf 999902483180912688) (lf 1187857)) (node (lf 6936768500368374268044) (lf 7516979278) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933972254741) (lf 138003609157712) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 990896381558767636) (lf 3227913) (lf 3227913))) (node (node (lf 3825410071) (lf 7516831772) (lf 999917877283455038) (lf 3825410071)) (node (lf 31339772796951) (lf 1022401787338113038) (lf 31339772796951) (lf 31339772796951)) (node (lf 1794139) (lf 7969714092754625363980) (lf 1794139) (lf 1794139)) (node (lf 3211577) (lf 7674737329858134196246) (lf 3211577) (lf 3211577))) (node (node (lf 88521357615255) (lf 783720896786710572) (lf 88521357615255) (lf 88521357615255)) (node (lf 13356277955) (lf 1130507970409906202) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777063) (lf 7305586271203111387150) (lf 131407277777063) (lf 131407277777063)) (node (lf 3285391) (lf 990900780007997466) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1384601) (lf 9060614198) (lf 7674701308757696561188) (lf 1384601)) (node (lf 3288670245) (lf 7516979254) (lf 3288670245) (lf 3288670245)) (node (lf 130306960662733) (lf 15235530808) (lf 130306960662733) (lf 130306960662733)) (node (lf 111830139851395718072385586) (lf 6493947549655459119124) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456909) (lf 1106046) (lf 855787287454646328) (lf 11879456909)) (node (lf 97318524477583) (lf 14228111444) (lf 97318524477583) (lf 97318524477583)) (node (lf 990910679573102740) (lf 6493893502061884063756) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3195157) (lf 6936669408524805292054) (lf 3195157) (lf 3195157))) (node (node (lf 17044376608787) (lf 125351842578460) (lf 999917877820325958) (lf 17044376608787)) (node (lf 94905178124558541550600218) (lf 138003474399246) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 999895883695128588) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227973) (lf 6936696432321592819738) (lf 3227973) (lf 3227973))) (node (node (lf 105014031999119) (lf 963864884700430380) (lf 105014031999119) (lf 105014031999119)) (node (lf 125908377247941) (lf 1022421579755667488) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257893) (lf 7969687072256372719630) (lf 15638257893) (lf 15638257893)) (node (lf 3383707) (lf 747685502832132128) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 8560036935707285307424) (lf 155653)) (node (lf 8191075032088930599054) (lf 94566456492076) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630279) (lf 1022435873407041568) (lf 1630279) (lf 1630279)) (node (lf 1049465172316979368) (lf 6125039686479826386958) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1006739467) (lf 8456159239) (lf 7969930278730879074340) (lf 1006739467)) (node (lf 7046897705) (lf 917558) (lf 7046897705) (lf 7046897705)) (node (lf 130306960629901) (lf 1130511271226540092) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056419) (lf 7969687075554907602964) (lf 2056419) (lf 2056419))) (node (node (lf 7674638256168252850316) (lf 86866653331484) (lf 936853181466918968) (lf 7674638256168252850316)) (node (lf 105015105904783) (lf 14362214486) (lf 105015105904783) (lf 105015105904783)) (node (lf 12618104419557713788998) (lf 999877191997177868) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162391) (lf 990876590483390486) (lf 3162391) (lf 3162391))) (node (node (lf 50031738707979) (lf 126452293746716) (lf 999917878491414608) (lf 50031738707979)) (node (lf 105015911276699) (lf 1022405086275698708) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832845012) (lf 120955674755084) (lf 14832845012) (lf 14832845012)) (node (lf 3260743) (lf 7969714100451206758426) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597579) (lf 125353386082332) (lf 122056528560160) (lf 1597579)) (node (lf 10625756950164884619280) (lf 95665967775790) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5973286983) (lf 124809469263908) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 999890386271125518) (lf 1859787) (lf 1859787))) (node (node (lf 80999653353768227677749252) (lf 112157702848519) (lf 936839987327336486) (lf 80999653353768227677749252)) (node (lf 11745452195) (lf 12483035194) (lf 11745452195) (lf 11745452195)) (node (lf 62127843434513) (lf 138003474792510) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023655) (lf 990882087907393556) (lf 2023655) (lf 2023655))) (node (node (lf 10182728842672787832836) (lf 95661135872028) (lf 7305766440476973973564) (lf 10182728842672787832836)) (node (lf 11215841098488869093392) (lf 15435956326) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976533143) (lf 5903633720499123699724) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211553) (lf 6936723451720333836310) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236565) (lf 837756398552432670) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148511) (lf 1130488178931875862) (lf 34638576148511) (lf 34638576148511)) (node (lf 843875) (lf 7674737324360576057356) (lf 843875) (lf 843875)) (node (lf 3211609) (lf 7674638252865355120666) (lf 3211609) (lf 3211609)))) (node (node (node (lf 319495) (lf 918828887084204039) (lf 7305793446681575456800) (lf 319495)) (node (lf 11342749859) (lf 1035923578652721198) (lf 11342749859) (lf 11342749859)) (node (lf 15638077641) (lf 124806381371440) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 999902480899211278) (lf 1957999) (lf 1957999))) (node (node (lf 81605370651179753903570950) (lf 14362001413) (lf 122060555993126) (lf 81605370651179753903570950)) (node (lf 95119232770189) (lf 13690994764) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 1130522267014070342) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884832075838) (lf 122055723253780) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 84023517546408279848181766) (lf 102259816349724) (lf 1044957171957956668) (lf 84023517546408279848181766)) (node (lf 12550824099) (lf 1022424876948422668) (lf 12550824099) (lf 12550824099)) (node (lf 12691760790363645214744) (lf 7969687071156861091852) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3506477) (lf 7674692293861860409366) (lf 3506477) (lf 3506477))) (node (node (lf 34636831121435) (lf 981871586628550686) (lf 34636831121435) (lf 34636831121435)) (node (lf 12819243169) (lf 138003474464790) (lf 12819243169) (lf 12819243169)) (node (lf 130307497435301) (lf 7010429358823966933006) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457381) (lf 7231979445490303877146) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79791760605869320014184452) (lf 11678031918) (lf 999917875270189088) (lf 79791760605869320014184452)) (node (lf 127005338427555) (lf 112156629106742) (lf 127005338427555) (lf 127005338427555)) (node (lf 12249124497688531386436) (lf 138001326243896) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488510992432) (lf 1044956069359321102) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731789) (lf 15301910628) (lf 7969876242132420296752) (lf 2214731789)) (node (lf 8707709976289488437388) (lf 126451354222670) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311307530389) (lf 138003609223256) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195149) (lf 990906277163565076) (lf 3195149) (lf 3195149))) (node (node (lf 3825475609) (lf 116555749425180) (lf 7674737355146901635140) (lf 3825475609)) (node (lf 93696104730989123407855654) (lf 1022408384407977998) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696388194831515674) (lf 990882087370522636) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3359035) (lf 999913476552523798) (lf 3359035) (lf 3359035))) (node (node (lf 105014166282391) (lf 783720901618548780) (lf 105014166282391) (lf 105014166282391)) (node (lf 1613893) (lf 124809334964250) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 8559964868217642598414) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3482023) (lf 990910675612794906) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548871) (lf 95666437472284) (lf 7231916398394055458848) (lf 548871)) (node (lf 8191210140077751713934) (lf 1035922480751755308) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217821732469624815622) (lf 124809469231136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 7010483402019495477262) (lf 909355) (lf 909355))) (node (node (lf 9597722763) (lf 954865384644313146) (lf 1044956070835716132) (lf 9597722763)) (node (lf 11879653541) (lf 918836586081779770) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898132620) (lf 1130522266342981692) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859763) (lf 6125039689778361270292) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 86868935032860) (lf 936856480001851448) (lf 1812127763)) (node (lf 7010555477762724118670) (lf 8486529214475047567450) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122610110882003) (lf 6124985642184786214924) (lf 122610110882003) (lf 122610110882003)) (node (lf 3293463) (lf 6493974572352735019030) (lf 3293463) (lf 3293463))) (node (node (lf 120407194820755) (lf 94568603549726) (lf 1044957173300133968) (lf 120407194820755)) (node (lf 9224227824150619963546) (lf 124804502323220) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14967062742) (lf 7969840193544191967244) (lf 14967062742) (lf 14967062742)) (node (lf 3457357) (lf 7010501423015074758682) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7158066364012550996100) (lf 229383) (lf 7674692299359418548256) (lf 7158066364012550996100)) (node (lf 88521290481808) (lf 102266258800686) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047028805) (lf 1022420480646676518) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 7969786151448175050766) (lf 1663147) (lf 1663147))) (node (node (lf 95117487743115) (lf 119855827861582) (lf 7010609516003201613862) (lf 95117487743115)) (node (lf 12550758539) (lf 12483166266) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192721) (lf 1022425980218163268) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023641) (lf 7674593213570546450452) (lf 2023641) (lf 2023641))) (node (node (lf 10268876947) (lf 95665028186140) (lf 999903583497863228) (lf 10268876947)) (node (lf 11879702701) (lf 1022398488668962828) (lf 11879702701) (lf 11879702701)) (node (lf 8191327264458147414166) (lf 7010438364923710062604) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195173) (lf 999890386807996438) (lf 3195173) (lf 3195173))) (node (node (lf 33537051025429) (lf 918821190637289502) (lf 33537051025429) (lf 33537051025429)) (node (lf 69823216705567) (lf 1022408384944848918) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859747) (lf 990906276626694156) (lf 1859747) (lf 1859747)) (node (lf 3342681) (lf 855768595756941338) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1368199) (lf 94565516541959) (lf 999906880153747488) (lf 1368199)) (node (lf 11611218085) (lf 125356003328046) (lf 11611218085) (lf 11611218085)) (node (lf 5302231115) (lf 1022424879364341808) (lf 5302231115) (lf 5302231115)) (node (lf 7584210991) (lf 999903580410855438) (lf 7584210991) (lf 7584210991))) (node (node (lf 96217938927759) (lf 14630469637) (lf 120958090674224) (lf 96217938927759)) (node (lf 130304007577765) (lf 14227767374) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698602707) (lf 1044959921408114758) (lf 14698602707) (lf 14698602707)) (node (lf 3326211) (lf 7674692292762348781588) (lf 3326211) (lf 3326211))) (node (node (lf 7895918115861830975622) (lf 102263037575196) (lf 990900782423916606) (lf 7895918115861830975622)) (node (lf 12013838485) (lf 124809334849548) (lf 12013838485) (lf 12013838485)) (node (lf 14564384981) (lf 6125039685380314759180) (lf 14564384981) (lf 14564384981)) (node (lf 3211569) (lf 7674701301061115166742) (lf 3211569) (lf 3211569))) (node (node (lf 17044242358287) (lf 86869875097630) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548465) (lf 1022405086678351898) (lf 1548465) (lf 1548465)) (node (lf 1062975421309026468) (lf 5682272792713718054926) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3424615) (lf 990896381961420826) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1646727) (lf 102258474139653) (lf 1044957170078908448) (lf 1646727)) (node (lf 1035923583082487942) (lf 639030) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912724082885) (lf 124807857881144) (lf 114912724082885) (lf 114912724082885)) (node (lf 958547) (lf 6936651393026784149524) (lf 958547) (lf 958547))) (node (node (lf 5436088337) (lf 917509) (lf 990906279042613296) (lf 5436088337)) (node (lf 26941189316623) (lf 8456634446) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510599237781) (lf 127558584336488) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326221) (lf 122060555845652) (lf 3326221) (lf 3326221))) (node (node (lf 10805780631) (lf 119853210615836) (lf 8560262135479863541828) (lf 10805780631)) (node (lf 171527639580696) (lf 1022421578547707918) (lf 171527639580696) (lf 171527639580696)) (node (lf 121510733439179) (lf 990883186882166796) (lf 121510733439179) (lf 121510733439179)) (node (lf 3506491) (lf 122060555862038) (lf 3506491) (lf 3506491))) (node (node (lf 122608365609119) (lf 94566456148012) (lf 122608365609119) (lf 122608365609119)) (node (lf 97926681115941660810297348) (lf 1044959918455324698) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243941) (lf 6493947546356924235790) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195253) (lf 738678303577374752) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 286739) (lf 102263641554972) (lf 990888685782564896) (lf 286739)) (node (lf 53328528793629) (lf 837765192095285294) (lf 53328528793629) (lf 53328528793629)) (node (lf 963880284776317062) (lf 1022413883442593828) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941731) (lf 7969714093854136991758) (lf 1941731) (lf 1941731))) (node (node (lf 10403045515) (lf 12482723845) (lf 7674638259462424887334) (lf 10403045515)) (node (lf 1400875) (lf 102261024473146) (lf 1400875) (lf 1400875)) (node (lf 12322920481182758551622) (lf 138003474776124) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 204517015322708) (lf 7010483405318030360596) (lf 204517015322708) (lf 204517015322708))) (node (node (lf 14161191059) (lf 94561624227868) (lf 122059749982264) (lf 14161191059)) (node (lf 8781505959783715618958) (lf 15301640288) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122610110881943) (lf 7010429357724455305228) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244315) (lf 7305631311597431685142) (lf 3244315) (lf 3244315))) (node (node (lf 120409073868947) (lf 783713204097630238) (lf 127558248792168) (lf 120409073868947)) (node (lf 33539064438813) (lf 1022431474555158548) (lf 33539064438813) (lf 33539064438813)) (node (lf 14967029918) (lf 7231979437793722482700) (lf 14967029918) (lf 14967029918)) (node (lf 3440975) (lf 7010510430214329516058) (lf 3440975) (lf 3440975)))) (node (node (node (lf 565253) (lf 86865042718727) (lf 8560136014899087638560) (lf 565253)) (node (lf 11476983971) (lf 95663954706478) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 1022424878693253158) (lf 13490512069) (lf 13490512069)) (node (lf 7584194637) (lf 882783596854050830) (lf 7584194637) (lf 7584194637))) (node (node (lf 774698310208405636) (lf 1089614) (lf 990895283255083046) (lf 774698310208405636)) (node (lf 26941055131661) (lf 963882476215320652) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912656949392) (lf 1130522266879852612) (lf 114912656949392) (lf 114912656949392)) (node (lf 1040507) (lf 7674638249566820237332) (lf 1040507) (lf 1040507))) (node (node (lf 1237015) (lf 5234933788) (lf 990899682778054716) (lf 1237015)) (node (lf 11879686313) (lf 1022405085738827788) (lf 11879686313) (lf 11879686313)) (node (lf 9076798001593970114710) (lf 999881590043754508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162407) (lf 999895884366217238) (lf 3162407) (lf 3162407))) (node (node (lf 33537319477261) (lf 86867861684254) (lf 33537319477261) (lf 33537319477261)) (node (lf 69823216607263) (lf 1022420479572934678) (lf 69823216607263) (lf 69823216607263)) (node (lf 64328477483045) (lf 999917873928011788) (lf 64328477483045) (lf 64328477483045)) (node (lf 3490139) (lf 122056125906970) (lf 3490139) (lf 3490139)))) (node (node (node (lf 204807) (lf 94566456066055) (lf 990900780410650656) (lf 204807)) (node (lf 8412490009117514285188) (lf 11677859886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107521035) (lf 1022435874480783408) (lf 6107521035) (lf 6107521035)) (node (lf 8523735119) (lf 990900779202691086) (lf 8523735119) (lf 8523735119))) (node (node (lf 783705509597364358) (lf 7516979205) (lf 7674692308155511570480) (lf 783705509597364358)) (node (lf 103915460010125) (lf 117655261069390) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569875) (lf 122059750137936) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 8560136008302017871892) (lf 3383707) (lf 3383707))) (node (node (lf 1253401) (lf 13690830876) (lf 999913479236878398) (lf 1253401)) (node (lf 11946721428) (lf 1044959917515800588) (lf 11946721428) (lf 11946721428)) (node (lf 14564368585) (lf 7010483400919983849484) (lf 14564368585) (lf 14564368585)) (node (lf 3424567) (lf 8560145016600784257046) (lf 3424567) (lf 3424567))) (node (node (lf 10551816850933027127318) (lf 10604118046) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1597507) (lf 124804904976410) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 675618013189423118) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309929) (lf 7674728324857902694426) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1253521) (lf 119855827861558) (lf 8560081973902582349860) (lf 1253521)) (node (lf 3288670247) (lf 14362001462) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301381) (lf 138003205521464) (lf 121510062301381) (lf 121510062301381)) (node (lf 974899) (lf 999881590580625428) (lf 974899) (lf 974899))) (node (node (lf 11879456911) (lf 8456634375) (lf 999917876343930928) (lf 11879456911)) (node (lf 91277957943850287122169870) (lf 116556689047636) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 990910679573217428) (lf 5460875833932270125068) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3260687) (lf 6125012669280108625942) (lf 3260687) (lf 3260687))) (node (node (lf 14563942553) (lf 7516979228) (lf 999913479773749318) (lf 14563942553)) (node (lf 34638710399003) (lf 1022431474152505358) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245066907) (lf 7674638245168773726220) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 6125039693076896153626) (lf 3350935) (lf 3350935))) (node (node (lf 105014032031887) (lf 112161729380396) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377182403) (lf 124805307629600) (lf 125908377182403) (lf 125908377182403)) (node (lf 13282128667113555558440) (lf 7231817309306648477710) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3219847) (lf 7674584212968361459744) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 117656804573212) (lf 855771894291824672) (lf 1138823)) (node (lf 53328528777233) (lf 981880382318624814) (lf 53328528777233) (lf 53328528777233)) (node (lf 1035945575395639430) (lf 1022424878559035428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958115) (lf 6936723447322287325198) (lf 1958115) (lf 1958115))) (node (node (lf 13624369291) (lf 102263037575175) (lf 846767993437749286) (lf 13624369291)) (node (lf 11745468587) (lf 963872581281824826) (lf 11745468587) (lf 11745468587)) (node (lf 53331750412365) (lf 1022431477373730878) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800631) (lf 999887088138846228) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 1035922479140667420) (lf 14899970104) (lf 12013756563)) (node (lf 62125695688745) (lf 1032288) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976631495) (lf 990873291277369356) (lf 122609976631495) (lf 122609976631495)) (node (lf 3408159) (lf 999887088273063958) (lf 3408159) (lf 3408159))) (node (node (lf 981886983952621714) (lf 86867861487646) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12685107373) (lf 124809469132820) (lf 12685107373) (lf 12685107373)) (node (lf 193520556703776) (lf 999903580276637708) (lf 193520556703776) (lf 193520556703776)) (node (lf 3424597) (lf 999890387076431898) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1613957) (lf 86870479208478) (lf 7969849211738563002400) (lf 1613957)) (node (lf 55528357404707) (lf 954858786970566702) (lf 55528357404707) (lf 55528357404707)) (node (lf 14027399365) (lf 124809335062566) (lf 14027399365) (lf 14027399365)) (node (lf 15906676941) (lf 7010609502809062080526) (lf 15906676941) (lf 15906676941))) (node (node (lf 1171471) (lf 14227767301) (lf 990896382766727206) (lf 1171471)) (node (lf 90673421184014633310388236) (lf 116561923440716) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912656949392) (lf 138003609059396) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056379) (lf 855765297222058004) (lf 2056379) (lf 2056379))) (node (node (lf 47832447049751) (lf 126450682740764) (lf 990910677894496316) (lf 47832447049751)) (node (lf 3959873587) (lf 124803965452300) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348761) (lf 693631312187310092) (lf 53332287348761) (lf 53332287348761)) (node (lf 3309863) (lf 120956345843734) (lf 3309863) (lf 3309863))) (node (node (lf 10478020867438799912972) (lf 10603839518) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 105015911243935) (lf 1022425977131155478) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678076771388835266596) (lf 5682263785514463297550) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408225) (lf 7969840201240773361690) (lf 3408225) (lf 3408225)))) (node (node (node (lf 335889) (lf 837765197262700590) (lf 990906277968871456) (lf 335889)) (node (lf 88858040197222780681601030) (lf 102261024309302) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698504387) (lf 124809469362224) (lf 14698504387) (lf 14698504387)) (node (lf 16040902830) (lf 8560226076996030562318) (lf 16040902830) (lf 16040902830))) (node (node (lf 1140973581) (lf 1106016) (lf 7969849220534656024624) (lf 1140973581)) (node (lf 8707709976289488486564) (lf 786510) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544308436063486623812) (lf 1044959922079203408) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3260681) (lf 999903580813508628) (lf 3260681) (lf 3260681))) (node (node (lf 5972893719) (lf 639004) (lf 8560262132181328658494) (lf 5972893719)) (node (lf 34638441930791) (lf 1130488178395004942) (lf 34638441930791) (lf 34638441930791)) (node (lf 50033349713947) (lf 990879888347234316) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227961) (lf 990900779739562006) (lf 3227961) (lf 3227961))) (node (node (lf 88521357615247) (lf 6862972516317008347180) (lf 88521357615247) (lf 88521357615247)) (node (lf 14161584323) (lf 1022424877887946778) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 7674521152677973508110) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375473) (lf 999907979262738458) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1646745) (lf 442373) (lf 990896382632509476) (lf 1646745)) (node (lf 3825541157) (lf 786486) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301325) (lf 16846143544) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056439) (lf 693635710233821204) (lf 2056439) (lf 2056439))) (node (node (lf 14026940557) (lf 774706000279355420) (lf 936852081955274808) (lf 14026940557)) (node (lf 105015240155279) (lf 1026938369496318038) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 7010402336126691033100) (lf 1761367) (lf 1761367)) (node (lf 3227925) (lf 7010456384819777716246) (lf 3227925) (lf 3227925))) (node (node (lf 32437673631771) (lf 15301640220) (lf 8560262136579375169606) (lf 32437673631771)) (node (lf 94905178115550791936065562) (lf 124809469083662) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956933029609626) (lf 846753699786588172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260741) (lf 7010483408616565243930) (lf 3260741) (lf 3260741))) (node (node (lf 122606218043535) (lf 117659287601196) (lf 122606218043535) (lf 122606218043535)) (node (lf 7822338331541218279556) (lf 1022424878290599968) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257865) (lf 990876589946519566) (lf 15638257865) (lf 15638257865)) (node (lf 3408255) (lf 6936723457217891975200) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 90119) (lf 9060139013) (lf 792721499105919008) (lf 90119)) (node (lf 8191210140627843104918) (lf 125355869110316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630687948871) (lf 1130522264463933472) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 6493974567954688507918) (lf 893003) (lf 893003))) (node (node (lf 1812045835) (lf 9060728886) (lf 990906278237306916) (lf 1812045835)) (node (lf 11342766245) (lf 1032246) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132676) (lf 1022425979681292348) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056403) (lf 990876590349172756) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 963857187447488540) (lf 972881979022753848) (lf 1204243)) (node (lf 105015105872015) (lf 14362329174) (lf 105015105872015) (lf 105015105872015)) (node (lf 12618104419557713788950) (lf 5682263784414951669772) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3211543) (lf 999883789738131478) (lf 3211543) (lf 3211543))) (node (node (lf 85232590831888008332066826) (lf 917532) (lf 8560262142076933308496) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 1022407285298987028) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832845004) (lf 122055186382860) (lf 14832845004) (lf 14832845004)) (node (lf 3342663) (lf 990879889286758426) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 126452897726492) (lf 1044923081459957792) (lf 1335443)) (node (lf 10625756950164750401552) (lf 7822257252446690033710) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7047028807) (lf 1044959919126413348) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 6936768483318561112078) (lf 1859755) (lf 1859755))) (node (node (lf 81000833945388945089052676) (lf 13690830853) (lf 972868784883171366) (lf 81000833945388945089052676)) (node (lf 12550791339) (lf 102263037886522) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192781) (lf 124809469476926) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023639) (lf 747678905762365460) (lf 2023639) (lf 2023639))) (node (node (lf 83418980732527781374738436) (lf 95662746484764) (lf 7674701321951836094524) (lf 83418980732527781374738436)) (node (lf 11216124826914795094032) (lf 15436071014) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804653068439) (lf 6124994649384040972300) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244321) (lf 7305658333195195957270) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236557) (lf 837756399626174494) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705591) (lf 1022405086409916438) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876195) (lf 7969885229540465754124) (lf 1876195) (lf 1876195)) (node (lf 3227993) (lf 990888685379911706) (lf 3227993) (lf 3227993)))) (node (node (node (lf 581639) (lf 94567060471852) (lf 7674728328156437577760) (lf 581639)) (node (lf 11611185315) (lf 95665028595758) (lf 11611185315) (lf 11611185315)) (node (lf 15638143177) (lf 1022420481317765168) (lf 15638143177) (lf 15638143177)) (node (lf 7584211047) (lf 7674701296663068655630) (lf 7584211047) (lf 7584211047))) (node (node (lf 81605370723237347941498886) (lf 14362402902) (lf 846773490995888176) (lf 81605370723237347941498886)) (node (lf 103915460059277) (lf 112158642536524) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698586323) (lf 124809335324742) (lf 14698586323) (lf 14698586323)) (node (lf 14093884496544902529086) (lf 1044916484390191124) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118208171548823) (lf 102261024309276) (lf 7674728344649111994430) (lf 118208171548823)) (node (lf 12550824083) (lf 1022425976460066828) (lf 12550824083) (lf 12550824083)) (node (lf 12691792317210438467608) (lf 990876589812301836) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3457327) (lf 7969840199041750106134) (lf 3457327) (lf 3457327))) (node (node (lf 18144022421519) (lf 119857371365406) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564849) (lf 124809469149206) (lf 1564849) (lf 1564849)) (node (lf 1062977070778040516) (lf 7674512145478718750734) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3506533) (lf 7305766421785276301338) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1187975) (lf 11678048302) (lf 8560262115688654241824) (lf 1187975)) (node (lf 783718705347707014) (lf 13690830902) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12248998395249496195084) (lf 124807320944696) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13577312605488510795824) (lf 1044957168870948878) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473613) (lf 126451354222599) (lf 8560172052492199690288) (lf 3288473613)) (node (lf 1433647) (lf 15435874382) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 1044959922616074328) (lf 121510330785941) (lf 121510330785941)) (node (lf 3244301) (lf 999913476418306068) (lf 3244301) (lf 3244301))) (node (node (lf 5972959257) (lf 14227767324) (lf 7969885260326791331908) (lf 5972959257)) (node (lf 93696104730989123407855638) (lf 1022413881966198798) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610379350227) (lf 6936723446222775697420) (lf 122610379350227) (lf 122610379350227)) (node (lf 3391803) (lf 8560226081394077073430) (lf 3391803) (lf 3391803))) (node (node (lf 122606352326807) (lf 837764092583657516) (lf 122606352326807) (lf 122606352326807)) (node (lf 55531042086981) (lf 138003474497562) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 5903651735997144842254) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506545) (lf 122060555894810) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 155659) (lf 95666571690012) (lf 7305703374689027883040) (lf 155659)) (node (lf 1318945) (lf 11543642156) (lf 1318945) (lf 1318945)) (node (lf 118210990497987) (lf 138003608764448) (lf 118210990497987) (lf 118210990497987)) (node (lf 614443) (lf 7231844330904412749838) (lf 614443) (lf 614443))) (node (node (lf 10403029131) (lf 981886982408585274) (lf 792724797640802342) (lf 10403029131)) (node (lf 15637749925) (lf 112162668904506) (lf 15637749925) (lf 15637749925)) (node (lf 8707854107422429315212) (lf 120958896332860) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1728691) (lf 6493974571253223391252) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 10603446300) (lf 1044942872669356088) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 126458467762266) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441748119) (lf 6493920523659648335884) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326231) (lf 720658407509721110) (lf 3326231) (lf 3326231))) (node (node (lf 102815008776331) (lf 783713200205316126) (lf 122060556402776) (lf 102815008776331)) (node (lf 9224218816401005428890) (lf 1022420479438716948) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610177982622) (lf 990895281510252556) (lf 122610177982622) (lf 122610177982622)) (node (lf 3490125) (lf 990882088310046746) (lf 3490125) (lf 3490125)))) (node (node (node (lf 106501) (lf 1105948) (lf 7969840204539308245024) (lf 106501)) (node (lf 2617548835) (lf 837765196658720814) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 1130506871703568422) (lf 5973352521) (lf 5973352521)) (node (lf 9224444023323630321834) (lf 990888684574605326) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 112709673787531) (lf 9060483150) (lf 7231970444888118886438) (lf 112709673787531)) (node (lf 6862972516324592599178) (lf 102263038017594) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101553901283135817486237712) (lf 1022431477776384068) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577798361) (lf 792714902036152340) (lf 16577798361) (lf 16577798361))) (node (node (lf 14295408787) (lf 11677319196) (lf 8560145037491505184828) (lf 14295408787)) (node (lf 97318524526737) (lf 1130484879725854732) (lf 97318524526737) (lf 97318524526737)) (node (lf 9076798002144061571222) (lf 7674521151578461880332) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227941) (lf 6936768487716607623190) (lf 3227941) (lf 3227941))) (node (node (lf 33537051025421) (lf 918821191845249054) (lf 33537051025421) (lf 33537051025421)) (node (lf 34638307647519) (lf 1130494776001740822) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876069) (lf 999913475881435148) (lf 1876069) (lf 1876069)) (node (lf 3359067) (lf 936833390257569818) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1630343) (lf 11543085061) (lf 8560172043696106668064) (lf 1630343)) (node (lf 125905692598437) (lf 1035923579323858990) (lf 125905692598437) (lf 125905692598437)) (node (lf 6107537483) (lf 1022425978875985968) (lf 6107537483) (lf 6107537483)) (node (lf 8523735143) (lf 8560145012202737745934) (lf 8523735143) (lf 8523735143))) (node (node (lf 96217938911371) (lf 14630838362) (lf 122057602302000) (lf 96217938911371)) (node (lf 103915728511117) (lf 117654187327566) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134467) (lf 1022435876628267088) (lf 14430134467) (lf 14430134467)) (node (lf 3416479) (lf 7969840197942238478356) (lf 3416479) (lf 3416479))) (node (node (lf 963853893275631750) (lf 112155421147164) (lf 999907981678657598) (lf 963853893275631750)) (node (lf 12684927125) (lf 138003474382860) (lf 12684927125) (lf 12684927125)) (node (lf 119311441764505) (lf 6493974566855176880140) (lf 119311441764505) (lf 119311441764505)) (node (lf 3244337) (lf 7969849206241004863510) (lf 3244337) (lf 3244337))) (node (node (lf 34636696870935) (lf 8486529181489698734110) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548449) (lf 1130491477735243802) (lf 1548449) (lf 1548449)) (node (lf 1892455) (lf 5903633721598635327502) (lf 1892455) (lf 1892455)) (node (lf 3457383) (lf 999903581216161818) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1187973) (lf 102258474139655) (lf 747687701855387684) (lf 1187973)) (node (lf 1035923583015338118) (lf 14227767350) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 124808529051704) (lf 114912724082829) (lf 114912724082829)) (node (lf 958515) (lf 7010438369321756573716) (lf 958515) (lf 958515))) (node (node (lf 5436219409) (lf 1089648) (lf 999913478297354288) (lf 5436219409)) (node (lf 34637904994319) (lf 1032270) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311307415701) (lf 138004280344680) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162383) (lf 1044956069761974292) (lf 3162383) (lf 3162383))) (node (node (lf 14563877015) (lf 14630469660) (lf 122060556238916) (lf 14563877015)) (node (lf 1405154423445192728) (lf 1130507969604599822) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 121510733439131) (lf 6936768482219049484300) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522875) (lf 1044956069896192022) (lf 3522875) (lf 3522875))) (node (node (lf 87421577519247) (lf 837764095133827116) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926681115943860034904068) (lf 1022407286104293408) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273498665) (lf 693632411698937870) (lf 57731273498665) (lf 57731273498665)) (node (lf 3252619) (lf 6936714450018637217824) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155286536199) (lf 999895885037305888) (lf 77978150488493595035746308)) (node (lf 53328528793625) (lf 918829986595913774) (lf 53328528793625) (lf 53328528793625)) (node (lf 1035937878814244998) (lf 124805576065060) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056429) (lf 990879888481452046) (lf 2056429) (lf 2056429))) (node (node (lf 11476787339) (lf 12483338298) (lf 990888686185218086) (lf 11476787339)) (node (lf 3154485291) (lf 102262098214970) (lf 3154485291) (lf 3154485291)) (node (lf 12322920481182758551566) (lf 138003608993852) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023543) (lf 7674566191972782178324) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 837764092583575580) (lf 1044949469739221048) (lf 10403111059)) (node (lf 8781505959233624260750) (lf 15435874400) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415303) (lf 7231790286609372577804) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277083) (lf 7674566193072293806102) (lf 3277083) (lf 3277083))) (node (node (lf 120409073868939) (lf 95668115193886) (lf 120409073868939) (lf 120409073868939)) (node (lf 1423171021246398492) (lf 1022435872601735188) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 53332287299617) (lf 7674701295563557027852) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457359) (lf 7231871359099246788634) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1155205) (lf 86870478929950) (lf 7231979448788838760480) (lf 1155205)) (node (lf 12013854883) (lf 11677581358) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 1022425978204897318) (lf 14027399367) (lf 14027399367)) (node (lf 7584194605) (lf 936826793187803150) (lf 7584194605) (lf 7584194605))) (node (node (lf 918813498284261508) (lf 638983) (lf 999902482509824038) (lf 918813498284261508)) (node (lf 33538393350181) (lf 112156629123148) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912656949392) (lf 124809335308356) (lf 114912656949392) (lf 114912656949392)) (node (lf 1007707) (lf 990888684977258516) (lf 1007707) (lf 1007707))) (node (node (lf 30238650343447) (lf 117653515976732) (lf 990900782289698876) (lf 30238650343447)) (node (lf 11879686289) (lf 1022407284762116108) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 5903651734897633214476) (lf 1777753) (lf 1777753)) (node (lf 3211559) (lf 846759197344727062) (lf 3211559) (lf 3211559))) (node (node (lf 33537050976269) (lf 1026907583170592798) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819325103) (lf 1022421579084578838) (lf 12819325103) (lf 12819325103)) (node (lf 57731139018789) (lf 122060555780108) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539291) (lf 7010609509406131847194) (lf 3539291) (lf 3539291)))) (node (node (node (lf 335879) (lf 95661135872007) (lf 999907979665391648) (lf 335879)) (node (lf 1368103) (lf 95665968250926) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 1130522265537675312) (lf 13758980291) (lf 13758980291)) (node (lf 8523735087) (lf 999907978457432078) (lf 8523735087) (lf 8523735087))) (node (node (lf 783713206245908614) (lf 7516979207) (lf 7969840213335401267248) (lf 783713206245908614)) (node (lf 130303739076749) (lf 14362001486) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 124809469624400) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 7674701299961603538964) (lf 3178761) (lf 3178761))) (node (node (lf 1677910037) (lf 6443089948) (lf 8560226103384309628990) (lf 1677910037)) (node (lf 103366039732372) (lf 1022399588314824718) (lf 103366039732372) (lf 103366039732372)) (node (lf 14564368537) (lf 7231844329804901122060) (lf 14564368537) (lf 14564368537)) (node (lf 3522871) (lf 7305793441184017317910) (lf 3522871) (lf 3522871))) (node (node (lf 10551816850933027127310) (lf 86869875228702) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4765294659) (lf 1022420479841370138) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 6936651389728249266190) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359083) (lf 990899680496353306) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1384593) (lf 9060483126) (lf 855774093315080228) (lf 1384593)) (node (lf 3825541159) (lf 14630469686) (lf 3825541159) (lf 3825541159)) (node (lf 130306155323589) (lf 15235514424) (lf 130306155323589) (lf 130306155323589)) (node (lf 811091) (lf 5903651739295679725588) (lf 811091) (lf 811091))) (node (node (lf 14026940559) (lf 9060728944) (lf 122060556075056) (lf 14026940559)) (node (lf 91277957943849737030778894) (lf 126458065109076) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 972894631594852500) (lf 5903597691702104670220) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326223) (lf 6493947550754970746902) (lf 3326223) (lf 3326223))) (node (node (lf 972865490711134356) (lf 786460) (lf 8560226107782356140102) (lf 972865490711134356)) (node (lf 94905178124558541550665770) (lf 1022435872199081998) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245001371) (lf 7969786150348663422988) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 6493974574551758274586) (lf 3547567) (lf 3547567))) (node (node (lf 122606218076303) (lf 11543363628) (lf 122606218076303) (lf 122606218076303)) (node (lf 117111747322053) (lf 137999447162912) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282160193960348811304) (lf 7305604285601620901902) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3416479) (lf 990882088712699936) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 6442680325) (lf 936836688792453152) (lf 1204359)) (node (lf 10625473221738958618640) (lf 95663954509870) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1646665) (lf 1022425978070679588) (lf 1646665) (lf 1646665)) (node (lf 2056431) (lf 7674593210272011567118) (lf 2056431) (lf 2056431))) (node (node (lf 7453250302387237781643) (lf 102263642112058) (lf 855775192826708006) (lf 7453250302387237781643)) (node (lf 11611234467) (lf 117660227125306) (lf 11611234467) (lf 11611234467)) (node (lf 62127843434573) (lf 1022435875420307518) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986798679) (lf 8560009907512451268628) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 94565516541980) (lf 127558113624120) (lf 14161240211)) (node (lf 62125695688721) (lf 126459138850916) (lf 62125695688721) (lf 62125695688721)) (node (lf 122609976631447) (lf 999880490532110348) (lf 122609976631447) (lf 122609976631447)) (node (lf 3490079) (lf 8560009908611962896406) (lf 3490079) (lf 3490079))) (node (node (lf 981886983952621706) (lf 10603642910) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1548461) (lf 138003608666132) (lf 1548461) (lf 1548461)) (node (lf 1585320401054597152) (lf 8560145011103226118156) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473749) (lf 6936768489915630878746) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1105927) (lf 10603446277) (lf 990896382364074016) (lf 1105927)) (node (lf 10773096719422698307588) (lf 119858445107246) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14564270277) (lf 138003474595878) (lf 14564270277) (lf 14564270277)) (node (lf 15906676909) (lf 7674692289463813898254) (lf 15906676909) (lf 15906676909))) (node (node (lf 43433863553039) (lf 14228185172) (lf 999903582021468198) (lf 43433863553039)) (node (lf 90673421238057828838834188) (lf 963882477960216652) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5839167571) (lf 1044959921273897028) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884832141422) (lf 936830091722686484) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 84022336846697872777953286) (lf 7516635164) (lf 999917877149237308) (lf 84022336846697872777953286)) (node (lf 1532083) (lf 1022420478901846028) (lf 1532083) (lf 1532083)) (node (lf 12691792317210438565960) (lf 6936669403027247153164) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3375405) (lf 122055857471510) (lf 3375405) (lf 3375405))) (node (node (lf 1302559) (lf 116558836432926) (lf 1302559) (lf 1302559)) (node (lf 105015844126878) (lf 1022431474689376278) (lf 105015844126878) (lf 105015844126878)) (node (lf 130307766132933) (lf 5903624714399380570126) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473761) (lf 990895282449776666) (lf 3473761) (lf 3473761)))) (node (node (node (lf 598033) (lf 981880385338818606) (lf 999913477223612448) (lf 598033)) (node (lf 88859811084653856798556166) (lf 12482723894) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504331) (lf 138003608895536) (lf 14698504331) (lf 14698504331)) (node (lf 62129856913457) (lf 990910674807488526) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214731791) (lf 9060728928) (lf 990896383437815856) (lf 2214731791)) (node (lf 8707655931444491223180) (lf 8456503374) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544182333624451366932) (lf 124809335472216) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3293449) (lf 8560145015501272629268) (lf 3293449) (lf 3293449))) (node (node (lf 2214797333) (lf 8456355868) (lf 122060556189758) (lf 2214797333)) (node (lf 34638441930775) (lf 1022405085873045518) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558312547387064394) (lf 999887087601975308) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3277113) (lf 999907978994302998) (lf 3277113) (lf 3277113))) (node (node (lf 105014166282395) (lf 8043564137036567134252) (lf 105014166282395) (lf 105014166282395)) (node (lf 13624729795) (lf 1022425977399590938) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 7969669057857863204878) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408241) (lf 7969930273233320935450) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1646761) (lf 1089590) (lf 7674728330355460833316) (lf 1646761)) (node (lf 7046766629) (lf 8456503350) (lf 7046766629) (lf 7046766629)) (node (lf 130306155323533) (lf 127558583386168) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023651) (lf 6936669407425293664276) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 783713199668314140) (lf 972880879511109688) (lf 11879587985)) (node (lf 131404458762415) (lf 1035945568885276758) (lf 131404458762415) (lf 131404458762415)) (node (lf 48934106587159) (lf 7674485122781442850828) (lf 48934106587159) (lf 48934106587159)) (node (lf 3277077) (lf 7305604289999667413014) (lf 3277077) (lf 3277077))) (node (node (lf 50029859676187) (lf 125352782102556) (lf 122060556255302) (lf 50029859676187)) (node (lf 94905178124557991190806554) (lf 138003608616974) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224362949183415074970) (lf 855760899175546892) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293509) (lf 7231844337501482516506) (lf 3293509) (lf 3293509))) (node (node (lf 122608365592727) (lf 119858310889516) (lf 122608365592727) (lf 122608365592727)) (node (lf 8412634141899923931268) (lf 1130511269347491872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257833) (lf 999883789201260558) (lf 15638257833) (lf 15638257833)) (node (lf 3441023) (lf 7010510433512864399392) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 155655) (lf 8926396423) (lf 6936768493214165762080) (lf 155655)) (node (lf 8191210140627843104910) (lf 1026915281496997932) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 98530627489893313900199942) (lf 124809335013408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892971) (lf 720654009463209998) (lf 892971) (lf 892971))) (node (node (lf 1812062219) (lf 102259816349701) (lf 999913477492047908) (lf 1812062219)) (node (lf 11879653543) (lf 918836583800078394) (lf 11879653543) (lf 11879653543)) (node (lf 8117504253868195217548) (lf 1022431477239513148) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056371) (lf 999883789603913748) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 86867861291036) (lf 120959030247480) (lf 1543675923)) (node (lf 131403384938639) (lf 119854284406874) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104419557713690646) (lf 5903624713299868942348) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3227927) (lf 8559982887014198624278) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 8456634396) (lf 122060556337232) (lf 85232590957989897410068490)) (node (lf 9224227824150620029098) (lf 1022408384810631188) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832795852) (lf 7010609501709550452748) (lf 14832795852) (lf 14832795852)) (node (lf 3375437) (lf 999887088541499418) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597587) (lf 7516422151) (lf 7010609512704666730528) (lf 1597587)) (node (lf 10805829785) (lf 837765194645454894) (lf 10805829785) (lf 10805829785)) (node (lf 5436416069) (lf 1022413883576811558) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 7010555459613533536270) (lf 2056395) (lf 2056395))) (node (node (lf 81000834017446539126980612) (lf 13691297868) (lf 120957419585574) (lf 81000834017446539126980612)) (node (lf 11745452171) (lf 125356808634426) (lf 11745452171) (lf 11745452171)) (node (lf 62127843418129) (lf 138003609010238) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577781975) (lf 6936723450620822208532) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981044251920580612) (lf 95663954444316) (lf 7969849227131725791292) (lf 10182981044251920580612)) (node (lf 11216124826914660876304) (lf 1032304) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804116066455) (lf 675616913677795340) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277089) (lf 7674593214670058078230) (lf 3277089) (lf 3277089))) (node (node (lf 33537319477275) (lf 102265185058846) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638576082975) (lf 1130491477466808342) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892579) (lf 990900779068473356) (lf 1892579) (lf 1892579)) (node (lf 3277145) (lf 999895884634652698) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1171591) (lf 1026915279751708679) (lf 7969876233336327274528) (lf 1171591)) (node (lf 125905692565667) (lf 11677728814) (lf 125905692565667) (lf 125905692565667)) (node (lf 8560262142083443769540) (lf 1022421580829409328) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523751535) (lf 7969849201842958352398) (lf 8523751535) (lf 8523751535))) (node (node (lf 81605370723245044590043142) (lf 119855827910746) (lf 855780690384846896) (lf 81605370723245044590043142)) (node (lf 103915728511141) (lf 13691125836) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916739) (lf 124809469542470) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 7010609506107596963860) (lf 3162371) (lf 3162371))) (node (node (lf 118208171532435) (lf 102262098051100) (lf 990899682912272446) (lf 118208171532435)) (node (lf 12685041829) (lf 1022431474018287628) (lf 12685041829) (lf 12685041829)) (node (lf 12691792317210304249880) (lf 999883789067042828) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3522863) (lf 990895282181341206) (lf 3522863) (lf 3522863))) (node (node (lf 34636831121431) (lf 86868935573534) (lf 34636831121431) (lf 34636831121431)) (node (lf 1564833) (lf 138003608682518) (lf 1564833) (lf 1564833)) (node (lf 1062977070778040484) (lf 990873291411587086) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3359079) (lf 7674701303260138422298) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1253511) (lf 95665967710213) (lf 122060555943968) (lf 1253511)) (node (lf 8486285992611741450374) (lf 112158642372662) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124497688531386380) (lf 138001460478008) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974965) (lf 5903633724897170210836) (lf 974965) (lf 974965))) (node (node (lf 5435957261) (lf 126452897808486) (lf 7674737344151785357360) (lf 5435957261)) (node (lf 26941189349391) (lf 126452293746766) (lf 26941189349391) (lf 26941189349391)) (node (lf 117112149942421) (lf 15235530972) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260685) (lf 990910675210141716) (lf 3260685) (lf 3260685))) (node (node (lf 5973155865) (lf 117654187327516) (lf 7969930296323065118788) (lf 5973155865)) (node (lf 93696104730988573316399126) (lf 124804099670030) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610379350219) (lf 7010510422517748121612) (lf 122610379350219) (lf 122610379350219)) (node (lf 3440955) (lf 990910675344359446) (lf 3440955) (lf 3440955))) (node (node (lf 105014166282383) (lf 94564442882092) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926090784102505085681668) (lf 124809469181978) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 6051225688587089690638) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391859) (lf 1044956070164627482) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286731) (lf 3624108037) (lf 7674638256163890004000) (lf 286731)) (node (lf 18144022470681) (lf 94566456623148) (lf 18144022470681) (lf 18144022470681)) (node (lf 127008023060679) (lf 1044959918857977888) (lf 127008023060679) (lf 127008023060679)) (node (lf 109412288176133264657432618) (lf 7305631307199385174030) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476770955) (lf 102262098051079) (lf 6936768496512700645414) (lf 11476770955)) (node (lf 15637815465) (lf 954865381221711930) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898083468) (lf 124809335242812) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1126035161941164210) (lf 720657307998093332) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10403094675) (lf 86869874556956) (lf 120959567183928) (lf 10403094675)) (node (lf 8781442908838841073806) (lf 14630649946) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122610110881991) (lf 666609714423037964) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162395) (lf 6936696430122569564182) (lf 3162395) (lf 3162395))) (node (node (lf 120407194820747) (lf 6862972508620426952734) (lf 1044956074325377112) (lf 120407194820747)) (node (lf 9224227823600260169882) (lf 1022424877485293588) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610177982622) (lf 999902480764993548) (lf 122610177982622) (lf 122610177982622)) (node (lf 3359055) (lf 747682204297248794) (lf 3359055) (lf 3359055)))) (node (node (node (lf 172037) (lf 9060728860) (lf 990895282852429856) (lf 172037)) (node (lf 11208532131) (lf 918829986730311726) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 1022421580158320678) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 999895883829346318) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835723) (lf 7516831751) (lf 7674692302657953431590) (lf 112711552835723)) (node (lf 1417261) (lf 12483280954) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461298454544) (lf 1130517868833275972) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1908953) (lf 6936768486617095995412) (lf 1908953) (lf 1908953))) (node (node (lf 14295441557) (lf 95665967710236) (lf 7674728343549600366652) (lf 14295441557)) (node (lf 11879702697) (lf 1022399588180606988) (lf 11879702697) (lf 11879702697)) (node (lf 9076770979996205891734) (lf 7969669056758351577100) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260709) (lf 7010555464011580047382) (lf 3260709) (lf 3260709))) (node (node (lf 18143888187405) (lf 918821192918990878) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216672815) (lf 1022413882503069718) (lf 69823216672815) (lf 69823216672815)) (node (lf 59930430971973) (lf 8560226075896518934540) (lf 59930430971973) (lf 59930430971973)) (node (lf 3391835) (lf 972862187813404698) (lf 3391835) (lf 3391835)))) (node (node (node (lf 57349) (lf 11543814188) (lf 7674737335355692335136) (lf 57349)) (node (lf 15369314469) (lf 126455514972206) (lf 15369314469) (lf 15369314469)) (node (lf 6107553867) (lf 1022431476434206768) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 7305793436785970806798) (lf 7449927759) (lf 7449927759))) (node (node (lf 6420178585566483398790) (lf 119855828156506) (lf 1044931877552980016) (lf 6420178585566483398790)) (node (lf 130304812916909) (lf 1026938369496236110) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430134419) (lf 124809335406672) (lf 14430134419) (lf 14430134419)) (node (lf 3514795) (lf 990895282047123476) (lf 3514795) (lf 3514795))) (node (node (lf 963857191877664902) (lf 112156629106716) (lf 7969930293024530235454) (lf 963857191877664902)) (node (lf 12617924772) (lf 124809469067276) (lf 12617924772) (lf 12617924772)) (node (lf 14564384969) (lf 720652909951582220) (lf 14564384969) (lf 14564384969)) (node (lf 3260721) (lf 990896381692985366) (lf 3260721) (lf 3260721))) (node (node (lf 34636696870927) (lf 125354929586206) (lf 34636696870927) (lf 34636696870927)) (node (lf 1450145) (lf 1022407285701640218) (lf 1450145) (lf 1450145)) (node (lf 57731273252903) (lf 6124994650483552600078) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539303) (lf 8560145018799807512602) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1253509) (lf 102263641554998) (lf 7674638258362913259556) (lf 1253509)) (node (lf 1384489) (lf 117654187327542) (lf 1384489) (lf 1384489)) (node (lf 121509793849541) (lf 138002668585016) (lf 121509793849541) (lf 121509793849541)) (node (lf 974947) (lf 7674521155976508391444) (lf 974947) (lf 974947))) (node (node (lf 9731956877) (lf 917511) (lf 8560226095687728234544) (lf 9731956877)) (node (lf 34637770711055) (lf 117661971955796) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510330671253) (lf 127558584352872) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211535) (lf 1044957169273602068) (lf 3211535) (lf 3211535))) (node (node (lf 10805780629) (lf 125351037239324) (lf 7969930297422576746566) (lf 10805780629)) (node (lf 171527639466008) (lf 1022424877082640398) (lf 171527639466008) (lf 171527639466008)) (node (lf 121510733373595) (lf 7010555458514021908492) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195197) (lf 1044957169407819798) (lf 3195197) (lf 3195197))) (node (node (lf 105014032031895) (lf 102266124582956) (lf 105014032031895) (lf 105014032031895)) (node (lf 117111747289283) (lf 1022408385615937568) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454243913) (lf 6936669404126758780942) (lf 62129454243913) (lf 62129454243913)) (node (lf 3449251) (lf 7010501426313609642016) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 112159246352412) (lf 8560081971703559094304) (lf 1138821)) (node (lf 53328528793617) (lf 95662746550318) (lf 53328528793617) (lf 53328528793617)) (node (lf 8486466154191170060422) (lf 1022420480512458788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 999887087736193038) (lf 1941707) (lf 1941707))) (node (node (lf 13624270987) (lf 12482723847) (lf 999895885439959078) (lf 13624270987)) (node (lf 3959791659) (lf 12482887738) (lf 3959791659) (lf 3959791659)) (node (lf 12322920480632667160590) (lf 1022424880303865918) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523800679) (lf 7969714097152671875092) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 94563234840604) (lf 120960775290936) (lf 12013723795)) (node (lf 1450033) (lf 917600) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 7674512144379207122956) (lf 119311441649815) (lf 119311441649815)) (node (lf 3391773) (lf 7969714098252183502870) (lf 3391773) (lf 3391773))) (node (node (lf 837756402512576650) (lf 783713205037154334) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1548475) (lf 124809334915092) (lf 1548475) (lf 1548475)) (node (lf 193520556769360) (lf 7969849200743446724620) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490127) (lf 7969741122048971030554) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1220741) (lf 86868935032837) (lf 7305766425083811184672) (lf 1220741)) (node (lf 8338730055520019054755) (lf 95665967972398) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 1022431475763118118) (lf 14564270279) (lf 14564270279)) (node (lf 7315693645) (lf 120955808972814) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891447050372) (lf 1105998) (lf 7674701309857208188966) (lf 918828891447050372)) (node (lf 26941055082509) (lf 13690847308) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027423888) (lf 138003474841668) (lf 14027423888) (lf 14027423888)) (node (lf 1007675) (lf 999895884231999508) (lf 1007675) (lf 1007675))) (node (node (lf 47830836387863) (lf 119852807667740) (lf 990906279847919676) (lf 47830836387863)) (node (lf 797232803100295312) (lf 1022408384273760268) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332287348821) (lf 6125012663782550487052) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227943) (lf 936831191234314262) (lf 3227943) (lf 3227943))) (node (node (lf 10477894764999764770828) (lf 1035914782559551518) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819325087) (lf 1130507970141470742) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280644) (lf 1044956069225103372) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3318163) (lf 7231970438291049119770) (lf 3318163) (lf 3318163)))) (node (node (node (lf 598023) (lf 95666571755566) (lf 8560181050895361425440) (lf 598023)) (node (lf 56628540153895) (lf 11677974574) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698520779) (lf 124809335144496) (lf 14698520779) (lf 14698520779)) (node (lf 7449731119) (lf 990906276760911886) (lf 7449731119) (lf 7449731119))) (node (node (lf 783713206178758790) (lf 786437) (lf 990895283926171696) (lf 783713206178758790)) (node (lf 130304812884109) (lf 1035947767908483150) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327403610181) (lf 122059750334544) (lf 64327403610181) (lf 64327403610181)) (node (lf 3211529) (lf 7969849205141493235732) (lf 3211529) (lf 3211529))) (node (node (lf 2214797335) (lf 126450682937372) (lf 990910678028714046) (lf 2214797335)) (node (lf 12617810068) (lf 1130485979371716622) (lf 12617810068) (lf 12617810068)) (node (lf 977398781112287384) (lf 7674566187574735667212) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3178809) (lf 999906879482658838) (lf 3178809) (lf 3178809))) (node (node (lf 10551816850382935736334) (lf 10604232734) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 5033746499) (lf 1022421579353014298) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777095) (lf 7010438366023221690382) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457387) (lf 7674737332057157451802) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1646737) (lf 7516635143) (lf 120957285367844) (lf 1646737)) (node (lf 7046766631) (lf 125351037239350) (lf 7046766631) (lf 7046766631)) (node (lf 114912724033677) (lf 16846127160) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 6125012668180596998164) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 1089662) (lf 1044957171152650288) (lf 10805715085)) (node (lf 97318524510351) (lf 14227996756) (lf 97318524510351) (lf 97318524510351)) (node (lf 990909030104334484) (lf 6124958620587021942796) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3178773) (lf 693636809745448982) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 8456503324) (lf 990910678565584966) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 124809334865934) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 990888684440387596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195205) (lf 720660606532976666) (lf 3195205) (lf 3195205))) (node (node (lf 122608365592731) (lf 116559775957036) (lf 122608365592731) (lf 122608365592731)) (node (lf 125907840344261) (lf 1022420480244023328) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282160193960214593576) (lf 7674539167076483022862) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3359103) (lf 6494001599448057430048) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204363) (lf 6442680327) (lf 972865486348288032) (lf 1204363)) (node (lf 87046200935750735069642768) (lf 95665028251694) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4899528773) (lf 1022431475628900388) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 7969741115451901263886) (lf 1958091) (lf 1958091))) (node (node (lf 1155085) (lf 112155421147141) (lf 882796790993584166) (lf 1155085)) (node (lf 12550774955) (lf 981886979791339578) (lf 12550774955) (lf 12550774955)) (node (lf 62127843434569) (lf 1130522266477199422) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986798647) (lf 7231862348601457147924) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 11543085084) (lf 127558247841848) (lf 7748434236364146507923)) (node (lf 62125695672361) (lf 15301738596) (lf 62125695672361) (lf 62125695672361)) (node (lf 118211661586583) (lf 8559955859918876213260) (lf 118211661586583) (lf 118211661586583)) (node (lf 3522847) (lf 7674584207470803320854) (lf 3522847) (lf 3522847))) (node (node (lf 981886983751221386) (lf 86869874753566) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564735) (lf 1044959918052671508) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 7674728317161321299980) (lf 1859683) (lf 1859683)) (node (lf 3424599) (lf 7010555466210603302938) (lf 3424599) (lf 3424599)))) (node (node (node (lf 122887) (lf 10604306462) (lf 999903581618815008) (lf 122887)) (node (lf 88255274378863047984037892) (lf 981880384734838830) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012101) (lf 124809469280294) (lf 15638012101) (lf 15638012101)) (node (lf 15906480301) (lf 7969840194643703595022) (lf 15906480301) (lf 15906480301))) (node (node (lf 43433863667727) (lf 116557293273172) (lf 990906278371524646) (lf 43433863667727)) (node (lf 97318390292645) (lf 117661435084876) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 1022431477910601798) (lf 6107603027) (lf 6107603027)) (node (lf 14093884496544902529086) (lf 972858889278521364) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 84023517438318590189256710) (lf 442396) (lf 122060556173372) (lf 84023517438318590189256710)) (node (lf 1466531) (lf 1022421578413490188) (lf 1466531) (lf 1466531)) (node (lf 103971162662587912732344344) (lf 7010456379322219577356) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3440941) (lf 7010609507207108591638) (lf 3440941) (lf 3440941))) (node (node (lf 18144022454295) (lf 963857188119035934) (lf 18144022454295) (lf 18144022454295)) (node (lf 12819341473) (lf 1022435872735952918) (lf 12819341473) (lf 12819341473)) (node (lf 130307766132901) (lf 6124985643284297842702) (lf 130307766132901) (lf 130307766132901)) (node (lf 3490145) (lf 999902481704517658) (lf 3490145) (lf 3490145)))) (node (node (node (lf 598041) (lf 95666572099630) (lf 8560226086891635212320) (lf 598041)) (node (lf 88859811120682653817520134) (lf 102263037575222) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 1044959919931719728) (lf 1679437) (lf 1679437)) (node (lf 62129454063665) (lf 999917874062229518) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473615) (lf 1035953267547095140) (lf 999903582692556848) (lf 3288473615)) (node (lf 8707709976289488486540) (lf 125351842578510) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544308436063486509076) (lf 138003475005528) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3326217) (lf 7674728321559367811092) (lf 3326217) (lf 3326217))) (node (node (lf 3825410069) (lf 963886874261880860) (lf 1044956072580546622) (lf 3825410069)) (node (lf 31339772698647) (lf 1130491476929937422) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558312547387064346) (lf 8560009903114404757516) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3309881) (lf 7969930271034297679894) (lf 3309881) (lf 3309881))) (node (node (lf 122606352326811) (lf 783720900679024684) (lf 122606352326811) (lf 122606352326811)) (node (lf 14161600707) (lf 1022431474957811738) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 990874390923231246) (lf 135805189808295) (lf 135805189808295)) (node (lf 3441009) (lf 990906277566218266) (lf 3441009) (lf 3441009)))) (node (node (node (lf 7379454317793767374980) (lf 442375) (lf 7969876235535350530084) (lf 7379454317793767374980)) (node (lf 3825606697) (lf 1035953265466703926) (lf 3825606697) (lf 3825606697)) (node (lf 130306960629957) (lf 1022421581634715708) (lf 130306960629957) (lf 130306960629957)) (node (lf 2023635) (lf 7010456383720266088468) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 86865042718748) (lf 120958896013368) (lf 14027071633)) (node (lf 131403519221903) (lf 117655261151318) (lf 131403519221903) (lf 131403519221903)) (node (lf 48934106488855) (lf 7969633027961332547596) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293461) (lf 7674539171474529533974) (lf 3293461) (lf 3293461))) (node (node (lf 50031738724379) (lf 126451354222620) (lf 1044956073117417542) (lf 50031738724379)) (node (lf 105016045559963) (lf 1044959917650018318) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224371956382669815962) (lf 936825693676175372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3342661) (lf 7305631313796454940698) (lf 3342661) (lf 3342661))) (node (node (lf 122608365592719) (lf 1035922479141093420) (lf 122608365592719) (lf 122608365592719)) (node (lf 8412670170696942895236) (lf 1022425977802244128) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241481) (lf 8559982882616152113166) (lf 15638241481) (lf 15638241481)) (node (lf 3473791) (lf 7969741125347505913888) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p35592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b9e6cc8ed9035e40f2972c437087a0f82971c1a3035e3512970c5510a5d4b7e262868ea5bb3bac0d78db4a5b737f46e481a91a054b667c28f190396385296bc01b003a066296ac5a30ca21a7c12c85d2a5a7057c90f47418fc61d028d0c44f23413e3e0d48bca9d173dd474681a91a99352e7b98d4b03523a2a752cf8f1d4a068c7fc52d18982157a3cac7e30f294b3e76e8d9d035e41026a8d2cd1aa206a47bc52cd834606bc69e52cb806e00e41a952c98d6e0a641d08374a58f1d143b452c584e2310295dd2bb00c54b0e17b82fb071d4b0603192bb01514afe34c922c8f971f2c3f78792a563152c29447c38fc61f0a94fc64d0ba11b663f686d900c512be25787998f32018a5e6c063253e08f25d3c50f0a2e08225d1c223256215125abcba316fa2d6c29181bf16ad2e8e0e281c11746148c5f44b5f981a2f345af852303962e9a8f6c7a10e071fc438147e78d7247b233cc7f50fce19e2454c4ff11514abe95787068df31fcc37c51ed8b163322371c6e323da0c9a95ec4290a8d4aee95586d6844b1c9411252b9820e04fa95bc16d0291485e90b86e2a56b0ebc51552a394ba4a8c54247538fde1d4a3f4c7ef0fd219e23d2c7ed0f494ace39086ed8fe21bb2958c7a5255f1fb439252ad87422a12955c7f30dc54aa619d8a7aa54f0d7c90f52a5874a4a8e1d48a20a5431b8c3f98704a53f1cac36b529d8a8e1b6e03186db0f4d1e6636c87ed0f311cb63f6872c833b03d403f419b833a007c0cd43798caa1a641bc529b82b2059c282529984f208f294bd2870afa18b426984d105420a74015529587be0f642785293868a0d0c92647ad8d6e0e943df46cd8b361b343d652858d424a123cfc7ef0f3d4a46080807ea51f1dd43b647cd8fc61f32919c6b7074a48ca35fc6b30d7e19cc1ba528d8d6e06042b0478f8ff21e3a91ac5a324694a2e34b864d0d794a2607980d0a50f188c344857ca50b04ec1b35283880a17428e4c63901424722940c43f00fd49fe22b84c50b0215f28cec6bb23360e348ce8343068a4942387c7f10e1d49f6393927b8db6018a8cdc6bb0c560aa4155919aa4f31c943adc7ed0eb549de3d4875f8f6e1d7a3ebc6470d79183e3eb860ea49f1aec3468343068a493c2bf5275885a487a939c6bb0af21a341c75271893a1992937c6bb054a0ed41c5526d87f2121292cd2590f3d49ae34684f2a38b1aec0ca845d238a49a2361c6b30d8549a635d82ab032a0e32933c07700f608aa932c6530d851efe34d86c08d9f1b3c3df521d80c648741b75263822a0542930c6470d361af292fc5370a09497626384c90055491635d92448a631aec0c892428a5714c433f852aa4b71954359869b075e1afa92cc7ef0ff9495e35986970c9a1afa2eac5a30ba9495614482850b8d1f562d385ab04cd1b4e36987d50c1d494e3c687c10e851ece36787b28f5f1fd43d7525188ba493e22d802aa49b116422a802a896f12dc3d7524b804e0662924d23b0ff9491e2d485ab005549161db838ea487132c2c4857ea4831a6435e478b8fc61e2a91fc7f70fb547d631f91f4a47b191c3a3c6b30d7d1b463688746a4771fbc3e5523985320bc291bc29506320bc291ac4050ba9489e362922705e10de635a8299075205fc1bc86c4a4670cec1ba52318c0e183433282e7092948be14c833b06f948b625e85028d7b1acc35e47878aba119c3d687f90f0d48ae8048f2f037e3e7a3a2c7e30e8948a6359829907520bd436292278e8a1f8c3ff522581ae035400f80730295488e132865904d1488602582650cb2477a90fc36d00c648763ae86db8fb21b6a90dc3d9082902ce01a82cd016508860ae81090246088490cc6f9242f1fcc3915215899615e2909c0e30439484608981110d1d483e21a84b4a41b1a043468528a0a3142c288868ea09f413c828842120b1482e90590050506405a905c27f05024092904c431085a417a827c423085a413a903c5a70bba18b2902c22f04a547e602691f8a40716942d483fca40340dc2129040a3ef0a1c14282daa09b47dc826842720bd47fe8ff8421083e41128ffd04f084e410a8fec63b0c0547ee5ff84211801415e8fd9057083e41328fdc4250856410a8fcc3dd082547de217842b208947d635d829f0c5947ce140827d1fd147c613f8368a3df0a6c31f84570c5947b63f9874a8a43148428d868ea3d710d425c51e9809a10e403f51e785a647828f2d1e1016a18fc16d51e386fe065a8f0c03501651cae3f9872aa3bf0a14025822f04d11d963b287f50e3547761d380bf03a9476e359869b07621b128ecc44300fd475e0c891d5876e47028e9c0730aad474625e85370a05473e0c5818f00551d8e3fc8762a39b1acc19d869b06fa46ac35f51cba366165a366c7f90f7112de36687fa896312c403b84b6a393126c8e3c44b08cd4716346857ea33346642bf51c38936166a8e0c6bb053e0e641c551bf8d660ea432a82990d860de68d58378a37b0cf41aa51bb840a0bec10151b98a6e165a2e2c5a50b8946de38387ed0de146d635c84570af946ce3fb87b883a704ec0e951b187e200aa8d7c251235b16941fc85caa3571fec8d4c7f50ec9469e128834ea34b0cf41c351a386760dea8d0c6b5097e15723fbc7f90fed467e3678800a33b15f4346838ca33715f48ccc4d109a600aa8cbc3dd0835465622584050925) (ReplayFast.packedGroup 6 0x22c015538f8d46179a526c65514994d7e1da935ea71b05a40a4538b84a2171a9c4d24925a94e1e2d1869f0fd14e1619e8388a7070e8c556538185560e2a9bfc3cd1f694df623f862ca51b0e8c19d818106fa1834946537b817e195c179537985360cac16f5377837e070c7a6527da4fa0872942c33b25094dd605f865725dd4dce09d86a124bf12f492f53718c560b7a9b7c33b06ed4db60b6814ea6d703dc24453698c76094a9b3c07526cb01e4115536389fe45f29b0c3ef09e14d7e152933aa6bb01cc25d535b867a0d429acc37f03354d5e1e5830c9ed33da40e28e5ea69305ac0a452658ca6499424d934925dd4d5612893538c7a172a9a8c63b07fd4d3e34c85370d824d368d98598a6970a7c1c353498392166a9a3c33d0d1d1e662d2868e895b1e642565345812a035a9a1c29f26754d0615482ab24b94cfe04791e0a67b091416d53378d464cda99dc39723494c661da9318a4b3496428253398bd2100c2f053378bf24cba99ac7b30abd4cbe2f085e50c22196492a932f04c94cce26284f0a66319642f0532f845e171a996c3d908251e760df850489b718dc29b8691097a0f9426d84630f161e72995c4c309e14ca639983e8a64f0a241325325846a0992991c7af0ab94c861f3877300c50fde31d83f70b894c7e33c87faa63b024c067531b86220c4c15182688ea31d4436b5319854a0e1a98bc09301ad4c5630885c48ba70a0c13a85d2a62713142c083f909e14c4638186caa4db18ec936530f81264a22986c09301a14c2e08a8196a6130cc4197807ea60f1604980c4c50aed4b8631d83f90b891fd624d87f4a5bf03d406a52d181fe08aa966c4c1089a1572961c27f243d4b061478602a573113c2ae529f866a0ccc03f5299822a052294bc6d70ea20c9a941c4cb0aed48de14c837c8f271e4c3cf8502a46303cc06a522f87b2105a914c163243d12be02284aea44f00b496052258d724a5a8f2c6572461478e35992268f0f1ad43c34b5f808e4c025abcb5716bd08860d18220a3331ae48cc51cd806a47928d1c69d2505465632a92288ff30e948e647f58c9e46522e9c5a30ba51fce35c92de8fe31aec96147ef83624b323f6c04125711fae2d1929e8fc71acc96847e18d4a4b823ecc03125311f4e32592368fa3012491247c7874248ba3dfc6b30f7d1f0604691e28b6f16842db4123805e048a2e8c5a30ba108fe018823e848300c4120423d806208f21f4c03307d10f9e01983e687d700cc1f540a7805a029a051c02d0145029601680a4815300b405441418082050209fc041027d050e0208142827b010409e4127805e049a060c03f0181031601f80c4818700fc06140c7807e031a12ec04304b9097e021825e84b7010c12d4129805e04a21f6c03307d9049601781248f6f1adc8d14409808a1022205c0450815101e02284068d831acc36047178fea1c5a3c4c7f50f111eae3fc87c68ef71f643bd47398fb21ce2397c7d90e5d1b9e3ec86e68e9f1f643a746f38fb21bca3c1c7d90f051e063f687d08ef31fb43bc47378fda1cda383c7ed0e0d1bee3f686fa8eeb1fb43c047558eea1d5238fc7750e3d1e363e0878c8e3b1f0438e47198f821c62307c7e30c1d1e6e3f187e08eff1fbc3cd47738ee61dfa3c2c7730f551dde3b987848ee31edc3e9476f8f6e1dc23a8c7b70ea11cee3db873a8d271fcc34946c98fe61b22399c7f30eed1c463f9876e8dbf1fcc38846c78fe21b1a36ec7f10e651a4e3f5869280c71b7c03146d78dba018a36ac6d700c51b2e36a8062802b1b2c00a46c98d9200523b6c76d0eea200c3a352658d6649921bac6b706e90df635b837c86ef1adc1bb437b8d6e0dea2b0c6b50ac1157635a855c8abf1ad42af45638d6a158a2dcc5a10b7116ee2d085baa5eb013497a52f3808e4bca972c5a925c94ade02492b6a513011c9445221850a4882911c04b244502ce07c80b2a4ab169492a521b809a486a931c04924c54c163299240a4871ae492152158d7248528d2c6bb234948161429204a60702348f3426580960992133c04b04cd09a6025826884db012c1364417809a105a20dc04d083510560268414882701342094419809a10628cbc04d232d09ae025826a84a700e4129457b8d7215ea2bcc6b90af10e3e35d838e8aff1ae42bf45778d7215da2bec6b90af902de01a80b6816b00d405a42378b5608da1f0c5a907c104c601b813081a7011c06940d7808e035a2f3c5a70bcd052e024814a829b01240a64151809205420a7c049029d035602380d4819f011c06740d1808e034205cc0350171052602481488b8f16942e345c98b4a17222f2c5a70bc9178e2d385e28bc3169c2f043fd80760ff21fdc03b07f5100601d840087ff00ec1ff43878d760e1a1c4c6bb07110e2e35d838a871b1aec1c645cb8b4a172a97bc04725ed49fe35c927ea50f1ae494347d580961f52901c03b24051b1e3638014895f03b421084aea603033c04a92ff812e18b297ec56903354bee20b85a907be1a3a97cc68f023e1e5a8cfc62505560aa434784cf899a133c01547978c4a188c04e92468ba719342e946c58d66194c24a86c5233e1e5a97bc0f525e54bd61ee8414a5e7025c06852f1808e012c18752eba5d6013429552ef8896126c24a52eda32642242da916ca09341242da8ff4a5d71a94295852d07be1052974c4c309e9)) (q (ReplayFast.packedGroup 6 0x544604580d2aa1f06cc595550daa1a317c1398c40aa1b0a0413b8c26a9df10dca774ce1981633542ca8ce0aa172e542ca8b9297cf068c5f3550997f6068c5ed5507999e197c62b550581b649eaa81c7210e0604f2a80cc6d18d2118459d54ff803e02d2a7ec157027d53ee0228041177553e633e86890b4e16a420a852ea9ef169c2d58268a9eb301ca79cccf0b2a3372a78c5a50b5213a41ff54ef8b4e16a42878416901b4aac051480b9016203403f54ed88e610ec1fe54db806e536a1f6c0630ee60fb29f9c43b27e553ae2d285a700d601a430154e9969606bc5cb54e792e217ac4b9543581f650d2a65c6d9299553963a88322a9c703ec25954e1831e062c92354df82ba09dca1f54dd998e338427f8bc4895f124425754db821e53660469246a9af16942d394d580f601e430147b58f6a4a3c1bb54d3889e1582a68c443299f040425c46db8db614faa66c6110c320c42a05c16d2815149e1ec83fe8a3f147c293868ea9971c9411154c9821a05a40a654c781f24782847c2ef211d53161a182a9070d530e2f393270bc153062e5828d0b8928be25284a1145d52fe31d83f10b9552f631f82e0a97706549c054b981f20404244536b81fe4daaa5bce171e36074481f54b581e24c72a59c049008e082aa58c191249e0644a57838ea49f1a3492754af8c560aa415591988b6f0f942db54ad8d361d1aa55c4570aed52a62d386a72949529e27a848109e55296261868ea347168c8d154a383a23822a50c68d0aca15cc8cd838ea49f15fc22e924ea93f132c294549d848a51f2112c6d90449526e22584928a6314c40c8862b071d52660c88388a92f115c9215495873a0d3aa49c0e50646028c3a5d2ab0e951f161a0921106a91e363a3860b06e916de2db84630f1a1f12a48c5f90d61523e20293050ffe1e54249548d8c8e18cc252866092230a5c488548b8bd20c5c331548985b60b8419a80b4a90f115c22d83fca90b0fbc1f054838d46196a0e9c3b103a55206340834ea8ff0d3427c547d867a0d3aa3dc2510c7a0b6aa3cc63b090a12342e280fb0c0217fc03f5477867e0d3aa3ac2e305be0914150802aa8e719fc3585471a3661af2a37c19124fd51b691f86bca35f18fc8d7546b8ff2248aa34c3f909ed4e2e31e938aa33f1aec8cf5467a47e19823aad2d504b21f3c3aa8366a8cb17f499285e68d5b1ab43475463a4225122a30c0dd03820872a2fc14d28bb046408b868e8deb1ddc37a545b8546098c32c830ca8b3065c9af80cea8af13aca245455820e049aa29c6110c3e12229c7d38f0c05123e2478617090d514624184710c59513e1a182a907195136091836928971d7c37f542b883e0f54092942b07cd51260b78130a88f173c12e54458c7a171a10fc0eb0e4a087c0de93eaa88700b407386caa883175c20a543f81c600b402081070daa1be4a1d543d8c3218ac245543b835e0492a06c10903460492434c43928191c363bb870c90b301140208f5c90ab21a442c83a510a950e61f387730dd550de08084baa86b11ec25d543381f612e2a18c13d0026096aa17c43908314c1e22b9306a85b184430f848aa73f18fc9cf542b8ee61c02a14c07d284f01d425c5425822a4adaa11c4eb28434844098541f884a1b62a0ec6170c560b6aa0dc46d08fa18b2a0cc27b006201040ac927aa82f1a8c3475403823602341c0819ea7e703ec23b84b2a4031bec3784729883a1ca4a019041240210bc21593f3207150562e083fea7db046c34747298e5240eca0193eca827041c0925411850a0992a07c4ed026150362ed8414a817145c0a654098c76171aa03c5db0c0550160878130a8071ca4357903a8e5310a481a842d2072107481e84730e52382c81bc0f509691ca62149035085a40e481e8473086241042149035084640dc1ec841d07fa17047f785ad085a40e40308415096a17342ed80fb02023ff46a99009045a0bac3945401821206a40924729856e0974394823ea7ff023405a53fd81320662394c6dd0e51097e1af822d04bd4fce81a83d927e60fea9fdc083018602949fcd2ab0ddd4fb6820842b27da40d29fbc07309714fd609193c1027d4fce239903c818b020c06253f189d604c29f7c10b030a04fc3838712a7db13a481e53eb811603bc06846bf8fee1d8c35f53e98e8e46ac1ba528180764a025d6c04300822eb2596c02f005a2cb29f3c10b027941be139827120dd4f9606f80dd201d4f8e04380c2a7c303ac0708e04a7bf1c1c09e45f78dae1dc42fb53dda02643c42ca90eaa7b7133c29652578d2e495c92487eaa7b31a04346852ca45f10cc91753d7845a08f29eac2c904a54f4e36193d1a366166a9e7c5690aca4f3635293cca75f06f42c983970d4a4ebc2b28569279b1aec19e838d0c4a1a3a9e5c1730aae01dc11553c981ee02e29e3c16b029d4f1607880d4a787048c9e0c6f90e094efe0468198a77b024c0cc53bb8caa1d1a9dcc1cb1c152af624d8abca70b0e5c9c253b78dce1bf29dad27b0f4e150a9d9c11502952a5633886090ab92a2e54a849b15154ec60398130a3c719548f153af837a16429d6c6910cf14eae1d887bea75318341be53a787661b029d2c3b30caa1b0a9d1c29b05bd4e8614d8310a73f0a6c316519f867a467c8d2539d87021a3a9cdc74d27331d6c1b75397a33e0e329cac6a70d1d4e4e31d85c4a723) (q (ReplayFast.packedGroup 6 0x556e13d955aacaf07fc2c95587883e561aad3c1592b4d505e2d39416aa67184ca99544d82be5132a32c68128c94bee02692fa8f0f11343c352338d3648caaecc0732809564635d9590aab3055caac548f81c25762a1fc157287d51860b19460a71b04349c647558ca6523a34fc69f0ea908860178220ac9f0cecb2754ad8c8e52b2b2ac15f2ac9577607095dcaac70394ab1557981c255e2ab9c42b2ae5559e0ad9566aae30384ab8565383be08aaa6cc03529b1554e0799552a8770574a1d53fb81b64feaa23c277288d57c622c95f0a81f05c4a07557d887e55f2ae1c2892b854f5e13893d6aa630694a985441887251028d1c64f2345031606d80c4a7ab0a2c9ea53e581c24f929f0c0ed27c1174e34b85d28fdb05543f647eb8d2e1faa3e3c6b70f8d55b6045956caca305bca02555581e65552293c4330a4d54460779510a9e310f4a785221845e488290dc4332435481601c9204a4670e943b69232ac9f0a5c1d283749c73071471c561b8682586ab26c1af1d71592e1289355090252f2b24c17f0ac1591e25b8746ac8b2a0c55583a114a515061fd940907fd14f629e805f0a81590e07d80b8ac8310d420c44e789ce1a3ab1fc6a70bc958f60fd92deac771714129423f84ee16d4116823ea5ff03cc069955525fd58e6153830725fd58de93f8590ac6b03d40fa930cac6704c400f958f049647823bcc0330ef21b64b18c00b07cd58be07c95f2ac5b03cc98e562ba5565792b14c0fb08f64ffab13c1c11a095896308862105b5588e3a78726ac431a94299561f81ea034a8ecc28f23b1587604d80990c59495692a8268ac370cfc01556198052094aa08c22f2821585e8cc819300554d1e35d9346ac2b112c2315613886a1052189c6ed0e06030c006813c86170c4c310830aac23192c179560f85360caca6682deac1b200c361560b8ff646a49b756098af615f42658592ac0f0f341a8471f8e3e074ab02c33d072e0d4238fc71f1006476aaf6d5ed0909580e9a8848a890f121c245863b0a4d580692383d90d1e0d0c01555f98b5216941ff41d5abf20752affc16b253157f6078930cabf74eac0e995f98e3a2002afbc68106a1044e0b78131280a044c2be55f581ee57ce04691e0abe302bcaf7c2a10139460e14c87f8a2f3397c8c1849122f157b631f91e1091d57ae2be81df0aed57a62c49282824b041c092541382aa504aae4c0272b91579ea91813cab0703acac153ed823a4fb2af2c0832bc946b631d91acabcb036c05242c3858618b2af1c22d04b55786019842724f5006600e801902e2110403f55df886e01faaeec0872af156360ab958cabb703c4ac755d9839e55e2aebc1e5045557560fd93eaaba749ec3d38544aba303d425c552581f65492ae7c0f501a1573609195cb8dfe0b8e3af836e85b30b6430c82e2ab93145c20955c782e655aaae2c34106a1570e2ed8268ab8315a42c155bf887e0ffaadec439082d540ea81821cab7703dc05a55b98246486690c821cab6f03c406855b581ee4782ad9c43d0aad56c60738461014956be04280a4ab5b108420355ab898a15f2ad4c1590506569e09e95a586da548e3af870a824b05540929522a76707649d955a3843a49e41b655a1886e104aacfc1f527d5567608a814cab37022c07780b4ab330a348f45597821a0532acac4c50af1564e08793f0a83f0114a0f5591867a4142ac7c019003a01fa00bc017003601faab7c1f12add512ea258128ab1b01040df927cab175174aaf5589888212ce07f84b2ab0f01141ea9320ab0b110c25d5583808a00cc20f8224a81b0574a06408f811e0244316556f8a2655baac0c44102da144c2ab557f8a8e49de93b836eaafb17041fe5415887e5052abdc2ef018155e624880c2aaef072c9f15537805e54daabac1e127d555ce1ea85cf0811503e087940eaae3020c23080a6aadf05b49d9556d81de4782ab5c03501ee01faab4c44109750bde17b82ff0c59559e27f813eaacb04240915563856e029aa8fc2752a3d558621c85db25e9557e0b6851302955576021921eaab71d7c1b4555984f60d741b453f182e24fc28e9c07723a50906138822d0481555e261854b09e904969e08124a99703a4a655555812a0bdc069532d88664cb28ecc10123b1554e17c82670042034aaa8c033085249ea682c08701811fbe3f78d05034e3442a9ad5350366069c598554f89fe2f22aa6cb470b2a2d22aa5c16306d5327664e859519353226aa381a71911539e4b3897112aa1014a7355498126491aaa3cbe10b2a2f7aa73c97712de25c4a739256a9b3544ca6c52a799522cfc6328c2f176a0a0c01680e302c64a9aaa2c0dd16e5550e32f8c00aa8313aca9440a988c2039c054553f82be048aa9ec1552a47041c09e551f86b60da266dd51f197a109c66d52c5aa464b14612553b802608f2a9cc16502ba2e52a9bd27b0dfa0492a9acbd5034a2cf2a99c6250d160b7ca6d835097a731840d38bd2aa63038ca97c085014554b607680df16e554ae09f8bbcaa5305a40868130aa4f07a418a4c89990e1654644552588f602d2a91c27d04ee3042a90c0330062306aa8fc42f085632b25e6c22d17995476a8e81b1034e2e02a8ecb8d03462f52a8dc0e301d62d1aa8cc4ef09021002a8bc47b096154560178033171d543ea878b3d035e2e32a87c1b12a1d544e00d80650169) (ReplayFast.packedGroup 6 0x194c99157b188560394bd7c165050249f2bd6c4c30a9614b2bd5c021004a067a5e6c271179950c6383873728615ea604180c0af4f0b34b1757a58d1e4fb42b6819eaf47053c0a486a528b95e8605b967905560e32bcfc0f9091d4ae626092b8a9a705fca69547fa35a0fe4a3f579d889a183ab8fc68b2e3d0fa621583e8ad7706bcb5d548f810e523aa30c1a728c15cce1ce9732aecb1a64bb253958d724e522eac6970ba958060269600aabb00c4aae576f86565dbabcdc15d2a6d5e66563849b15d15856b8780f304114b7631b9614a3bb4b7483349978746265a488c29912211d96109817b0f8e1d948ee5797851a0d5a8d3c39d234d5e561d1837cac2b0f9424d9614af271e6cbc8c64909421982bc7c25506cd4b2619d92c8a7eb041c9fa437585320dd2938c63324e15e3614e8264af170f641fe4563a3521ebc2b15789a7162c4aa93c1eb2a4d5e1e2508664af0b12943198664af07191c33057818c6627cabbfc74b06455d062c49740aefb0ee406851ef8d72169c32c91eeaef71284563549b8936526abbcc32b2ee70ee41e84a4b8632292aa45d38b291651ea9d4c4f109e60fd4bb94563a752158a33ac5a10c6e19d2bbbc61f091919d635b86550532183a2adc6750ab61adc14b86350c1d469eb258251054252fc8d35775a07a06cc6cc4ab1894212945585711ae225d92bb9c12f00fd5dc61f184f6aedf0a6c16d476ba51e200c3b587b309821d1c30485628c73028431c91c6aedb0ee4186576b8ca62ba2bb4c4a10b2d5d9e14b975eaecb194c3a3576387720812bb0cd7b203206947d4575f8c8e48cabaec6a7081e14a2badc2bf059618b2bacc203040a0ee4a8851a7ac36469a8c1c65523055d5e3148310ae83132c35c86a7272a5d04294573b80e65ceabaac0bf1c954e562d39394aea712744aa49c382fe270aba8c33b06f95d3e08b8150a77b07d49de574d80e60cdaba5c34503260e22ba4c6470ca62b62ba3c35d22355d16024804704015d0e2c98576ae670cacb995741867e494420891cea72b132c9ca573f8726593ab9ec29724655cee0a282272e1d5ce601281969527127454953398896198499c8492ae6b51740a85215899615fcb9a9214ae6f1db41be573588ae161ab99c29b28f5493ea1285328a6306442c4924f0a615cc632986bca4831f8c25b9240ae5f191c920572dac3a067aaddc08d2b754fa61d4865505324fa2b95d61d032d5ca63158310ae4f070493e4657889e195a957d2af02855c9631082deacd3599cb3485768bab19342ea57238c62183aaa9c2872aa55c861438336ae3f1694902834eae3b2b0c56d849d162d5c6e05b9679012215f24b7c94f07ca25bab8cc3470d1d5bee2c484cb0d7214b40f796fb24855c5e0d18eccae2b00e401b8354acdf05a4b375713a0123cbc0e28e26adb74a1cb6d857cae2312dc95c570f84120814b86c09301a55c2e04180db014d5b5eb0e96d6adb7134426996db0c595c267248f4f038a40f29e1c10702aa4f0ab83d311027d5c16b0e96c89a6b06d469a5703807600e42e5570188ae122ab7fc2c906ad5bf615b9076adf74944b7cc6230d1d494619f9250adef586c34756f58cbe4582b79c63b09110fa62da83e8ade306a46ad56ef87ca5852b76c19107151ba63af86e8941710a4ae943bb854a0eec1c54a07940e17ac50556eb8d461782b74c6810d615b9e0e58e608caf195c30756e5809601342f3473984b61ce438456e380fa099ab70c44d08cd1f4e12c87d285e707042ae860d05e55b7e19e839b234d4f0e9e1813cadbb01cca7f56db854e0a8c01556d9893a5852b6bd3ed032d5b5622e845b2c3600acb69c245069d5b460658102ad9f132c34756cd811a067ab65c3ff091d5b269f6819ead8f068c7d85665867e59921fdc43d07f55ac625f96b0accb0a74b3256c58c2e18ac1704487891e10cc24356c3807200d416c56c182f606044b656bf8046009c0cb41a1804e0682b5ececf1b1a06bc81756bb836a40bab5ccf49038a390a71cce3920453cf612583569c7338e479e56b79aba06d474d56b583563ddab59c29f067a0e6c1c656b1889e158a938c64924e15abe152838aa95f52bc927838cad5b1a9429656ab9f5a35fc0d2901cad533ec481081a51b055a9e0d881b31a3d5a9604780b4ad4706c40d98d0ead4303e405c569f8c22187c242569d887a0ffab4dc64b0cc55a662fc96978d46178ab4ace41205e07147a351b18c7617148d885c6ad1f5a3c803524b8046492ab49c3bb2ce55a467ba81ad1a995a3e6b681a51f395a368098eb503463e92b45c04d082200aab44c0fb2be55a1e2f58b24acc7598c2bb56858136023424554c3a986187c1f056838092011c1045273a4e618ac2bd56818d1a0e042be567fa41a4adc29946798d6a12fc33c567da95e493c1c751b1849246c298ad3150bc159ee15283bb071d4c8e92084c126461feab3cc08d016d59de0878350a67b0a7499e42b58f861e6c2dc82b50cc559d62f48662ace70a948d25671812a0e32b37c10d029559b60a7816906a14946346834124a215fa934c33d24d2064c2659247268d59ae2bc857b09a659a622e802aaccf134422d8576accb091411b56638d1218b2b30d1a906f9597e14f82daacbb10e420941d58caa02fc0ea8746acb7008414e9488acb317ac96a557f82ce55fa9cbc6bb272d)))) (q (q (ReplayFast.packedGroup 6 0x14f42a18595085230ec61b94ed1865281e34583530c4a19441cf933b0b4e16ac4be826d150a19f4503835d06b62eaca94810d02d20534507c54b0d61281e3288a850b4e16ac1368bd70cfa30a4c28836114a22ec4c14810d02d2053428b86b092fb19441cf861b0c4a1a2c2d385ab05ca31fc978830d062209a48ef8b6904de0d3c1a9839d185655b41e68a850ca219f4c268c9d12fa1ac45039831259660b2503ca07141d4b2e0d28b3b16960d74aa08b2e993b2ecc5f58b53181e021415b81a5292531fe328839f06560f2c30d86250d165c7c1a7983506192f5e63e835b18812ece60a8c2506b62da460846518ca22a12368cc9d17f1194636883cb0ca12e1e2d385ab050e09a2328c6510da24d7c1ce8aaf131228445d9956d170e31fc4eb817b17ae60b459883bf069a3e3a63fc5a7077230bc6238b3f23be0adc60c4b878da219445d986510c4a186c978868b0b4e30ac5c3835298c32e940e58b5c985700dc2d585a90126043c0154bb38c3618941e08310970f477c5c3830c8ca3194452b4b8787821b425b4c5a70b561f2614482688da319445c38c7f16d21a2c312838d18c21b442d392cb069e0d44c1f91df0f912da663086d10cfa186c34486250d16169c6158bb325960d3c1a891df271a04340de81ef03c607e40fe924717aa5be45fb8b692eda02040b180dd061e03045168a3f0dda05fc390821ca733057c9cc576d8d1616942d592cb069e0d449ea98149857318434585a706be30ac8ef834e8da3012402586d0970f19445c389892eda0e4c508576d94ae1a2c98c983b13e151865d58bc90b9e2eea617c61b0c4a5db25c3c5a70d160d3c8ef861b0c4a184c42082df14ae0c3c186808b01de5df2420c32b14ad20be6328c2f06be2ed23e4d38d0da1194632885a70b560b94136985704b230bc1e283c707822fbc5578c2b184e189434583b7071a1f244178b37057206cc490482f8d160d443e7d4db00ca57ca3e4c68b0c4a0e34615861305be1f240d88b87271a536c5d58047108207145b147c98d1618941c6935b105e536a368cbb306be30aa328d85730820a6419d83710b4e16ac172826d0ca2096434f92d5188230a461787c90f9e0f141e383c1077a46a43688c2717de30ac0de837d05ea03a40859461010e1c843768703018653f420282ad1869615e2d38b24b0ab1a2c1a7585386de49e410e585187422aa412c8a2cb09f60ec4905841b0822c9ac26cc5f17e22f4459c81a512f96126c248bfeb09710942118ce4a9db16942d494ecb0932fbc2e78c0eb08f10ac2188cb0b08b169c2d48414b0872d0c5a484d9165525f64be8986b08316942d38b20b07f06240c69246b03f607c629583d942260ee5578393131160e600b91e09f1f3e3cc1bc1af034a2e02c1ac5a50b56604ac19d4a707f960c65998bf1056e2fb2c17c2eb17dd2d665d08b59038a2f2a133c28904cd60b65e78bd1056e2cc27c7cf8f1705304e13d827f182560ae1f184f4864f09fc0748326b05330a42e78c6ab04f11dc1fe58258b4e16a428b8416ad0f13b4c0b4b21ad0e2c82aafc31914ad260e0fd955e92fb16942d389830bd625f2c11c39d04a52b9e322864915cd6086077807eb03f2e2426c8c4ab03b0a243ea581b8b4a169cc0cc07700ea180a156c5a70b520ab2503c5a50b4e281ac0bc43d2bf160560868796858f16942d582c730270a2c1295507aa0e33aaaa1cc0f2a862fc2c08c2df04a5603e61085b51969603631186890b4a184c2d4843b087a122c2798400a8770034a1d5549822a5522b8ac4410971467eb8a919eb017038c0ae81af04390676220819cb0134a2c92485d48b8f18f42fc85c6b00f461c730849122f952ae26594aaac43132cb10475588961d52b35c1c520a6124482d55c9acce473cb35559980725662a05c4372b92502aa4cc33d2931596e31e82472cb56016024804d0a6559fe340967eb007152c2c3549da48e1ae434784d1293a00aa0eac3b303a9577e02695deb00303e4080943cafff44a46cc81b51db15ff68998ecf09b244eabfdc5ab04da30fa178c65105e14a161d19284aff306bc6c357f7819e4c749c0476b8382392a2b1c4c10ed6158c1be87fb0c161d1abfac435082d48d634e9234adef1ae4311845d2ded5be635c96f90afd5c8e2d0972288d303ecac2446588d2181423252c7874a52b23c6c69b0f190bc61d092c904b24b1c17857f3a8220d3abf8c28d04a50aa61a182a9071d5fbe6be81a520355fb671d9027038a3cfa91ac64f24695fae22d83e0afd3023401556cf8d725b3abf3c6770ce20ea43b69236892f17543e58496afcb08140498208afc709e4191874d0e5a1b64004823cafc3010c5e642ad88721052118c23105595f7e0bd837aafbb0e5c1c657db8c561212afec1db2bf95f661d48994afaf1fdc92d573188ae473c92144b7a34212dcb9857d587660ebc47f57d3872627a2be8c63f09091ede14b87b6af9f0ea436157cd81f24ffabe5c4d91d8d4e963ff93a4a9330e5ca4c57c98c8e1b0abe3c3192c215f162f591a2ab730574adc57c388ae15fabe0c4890b0d52661db9498af7f54a41ab5647ac8e1f8a51bc9950632262a325c6490c9628dabded23f0e8d136e24d844b09b55eee25291caaf73024c98557b7886e105abdac093032d5ece35286b0a8cf191ca3387d6a373126c8dc5323889e) (ReplayFast.packedGroup 6 0x3ac0038b8f006e16ac2d48c4b19620594216965518d25df45dc8049021a54a401584d5069a022c2a38c1b2a422dbc3d3827b007e49eabbec16513ba042cbbe854523da53f2bbec5a70b5213ec27f95bd1955312e0038b8f29de1abcaa093f1197a336c6348bb929f6007c1a6828302c6277405995212996312abb6ccad01d6001c5c78595043232c4a7786af2a8232f466d8c6929f60d341419521243930ae23d858693bb001c5c781bf038a2f6c9cc8b6e901f04349234417882e194465c89dd3036535c3578c2b196231a45fd81672b9a0f1c1e795d7195a325c6258bb9085a0d7413f80ed0082203c90f56558cfa1ac2615c5a70d5e32c463481672b9a32b421680eb0b2a207c40e822512e2174c924928a882f105c4eec67d0d62001c5c781411969260e0868982910f07ec2974417a9ae606ca758cb90cfa1a242d285a70d5e32c463481672b9a32b4216888718964b0421c83cf17f6105c2c8858b0a5e0f2c0f8976c882f32b40758417000e2e3c615965517b648740d3827b19020b1c60d4887995a277465c85a70b5209fc076888716de595490e8045008232acc288bb8acab001c5c780370c46184c0168b430116566c9238485025a160a443ccad01da09fc0038b8f0b4a16ac01f921d005a54845a197f12b32536c65596b317b612440bf8886ab9b606ca84c443097127760038b8f0cfa186c3128613196a16142c184eb196225b4a848bfb16121654656847b168606cc0d28c8117b64e645b783cb07821ac46258c970622617c1768c1b05ba0adc4ee5509800e2e3c65a85851972188c309816f26d608acaeb81eb03d22dbc64b8bb90c3618941e78c4b062231a4176835d14354f0e23d9642a733011c61552cb8b4e16a4bfa4c3382de00dc024810d0f2e0784078822a828313ac2c1406f84d230ca003ccb900de001c9e1950927322d0c5fd8cb52c524b2c62580e918d2057c2b495cd196255bc5dc81070282049c26a8582ab9b32d409086890a6a13d42c153c382421a2cb03539980de001c0d78bfb036a1cda965c06f000e4b2c5a181af30594b2e1e7806f000e2feca8481b12f4e320220bc043007e5732037cc69024209fc13d8c4b2af6306a003c007195a31a40af806f1772041c09186fd02821cbc9654141820e01046568c6902be00bc2d385a90dee1bf4381927b083a336c2108cab082e13ec0a0835f16d230ca037c007195a31a40af8121005e01249cc93c30dfa5df40378b6f007e1b543959815183659540918bdb020a004c11e97e916860adcc238c4aafd316ac2d480352fd160560038cad2efa00bc9cc8c6902be01bc5b7803f0daa4aac9e186fd0092048430d86250b4a16ac2d480392af6312c0918105001a04240158bdb011a2d0c05182af2fe2481465e8c33061e197c175892a80df4f0c37e804918d2057cb2a812317b604140379548aefb03b4075982d18954f0e0038cad0e5e4f0c965c0ed01c24b2c62595cd96de30cca26c28705f21f529e1c02f000e32b49cc8c6902be49ec0218c3302421a2c2d391df06a54e6620e842d08425df46584007800e2f6c0848c692732057cae64c27810a03940514737879a3202003c1210d160d4c0038bfb30b22d0cc0a8c6902be51345b793c303ba325c6138736a78751345b7868b02420d440038bfb18d261945dc985b30ce4f0ac32c0ff30bb05ac115585b83a20efc64b581581ca0f3c6254007800e0374c2d544dac6a32e2003cc69000e4e662d285a704de0a0c65e84430c05001e634815f30ca0874c2e8c97037a4e64372800702421f063458352800f0484634815f005e1a2c2d285ab06a2619c1b4944d0eba0414003800d020e49ec3e08bb9302a2d0c65e80a3055e5fc2c33c5a50b4e16ac8ef8c3306be2ee408a814900f2608a9ccd39918d16196634812130c6306cabd8c4b04fe4e6439258638e4a1d6cc30c15f04f60dbac2fc5a50b560e74bf8585d8392616e65c963516dd6166b148cb480df01bc0f68148b0af07cc98b52cb995a16942d580ed01c2039c6258b6f16864f549658c1b055e4f5ac28c5230835613602182770da91cde5b781bd0e6e5ea49008122b08f1a2cabd8352b08300b490f582d879e2feac14c1fd0a51605620e9847084a5df6c128caaaaf71a2c1638350a92708b412d86dd0eae0da29abc2d32ad94b2e04594c6993b022c0594737813e1cdc64e81f7197132760828bdb0212042c5c78bb9006e01243cb4c7f84ea0d7c12d47378c36189439b8c61862a2e1c188473796de325c613808301b606f463086f10e6e004c2d385ab04da30cc63f8bb906c2096c13a8c6898ff041404f804918fe2f6c3cb8109006e2e3a63fc1f11971309e2d385ab05ca0bbc6134c618b4e16ac060957b05ca309e1368c32976703740748b6494a331840df81c116a9281e30d862516d24d5a4bec61b0c4a2106023804b062919462d385ab12fa09b45428651073e189499d8a0714a20d741ad8bab1082295c6138a850ca20e841d682ed13522d8c0fd8c3e90832a14328983510820e845574a518b4e25f42d5826d18521894328839f267629445424a078c4a19441cf933b0b4e16ac4be826d150a281c6148a51b0a2295a503c651150a281c2f48bb30d160d3c1a985a70b5625f4136835d06b609ec5d59529021a05a40a684fb09aa152c61c83cd02ce2fbc1b787610f0a)) (q (ReplayFast.packedGroup 6 0x169c90d803b0b4a16a45ff84911802302c21d94ed195a57e41fe8b3309aa117caf286e50df61e945c096871806108c5c68ba509fe056c2a14b8d81760124086879703e24e325c0c4d50d122e0c2799413174a55bc5e5940102be2fca572d21b197d0f0e0e783c3167d2a46031895a9343337427f8bc08e2b1a242d285a908020ff421e84f280c7001c0318715179626846038cad1802038401f85a50b5253c4a8c848118062b7c5c183fd24120584607802f035601dc5fb80b9055e0b4c1668bf123e6550c94b49a18cfa16942d48b331f1e5a1c60384ef2b7e1ac238ac063000e16942d48715134253c454884ef2b7e5952548c00718d22a44568c3cd159f2b3c0d581a916792b3e59581ad17192a4659880db005a001c4d094ed17be00fc5ee849115222e040da83cd17a92a465ee94ed17be53c45f0842d0cfa1a242d285a70b5213bc20095bf2a52117c5f5852f1742056c27f8acf18362b424d0c0bb0076169c90d8a9100d610fc21e980d0f2e0414086807d079e53dca8689a117c52a4631185a50c2616a41fe89030915268601f8cc5169633745e0802d01b6108c0e5815b2622559a38ac0070b4e486c0038063190a018c65e8007190e027c38a84810ca22b6c55b85a715ca4a2c3ff878b08ca129457447158c46321c07b86890b4a16a42be87152d0e10f40b983fd2bae08ac9c881bd01c2162c27d8be3172e2f049f191b70fd91c5664389a1272203dc5f18cdd15221c5456f8ad782de08aa38acc8713424e445f18cdd152203dc9b28714952306f40f295dd17821bc408587072acd1c565f186890c4615f4312868b2fba1c524d0c6890c4615f407b85a50b520ff405c807d087e5acc5f187158e2a19f43448a9102fe05f429781e513412a4666e871502fe05f454889a109fe07945e0471599d6169c2d5871515ad32f6003868b0cfa1a24b7c8ce709021612257c65f095d321e65685a50b5232f45ef83cd190e06ac5c99519199d4e466568481199d32f62d3921b092232165ee85a50b523214a8c8cc4990b2e440d583cd190932d61ae95a8995b16942d4843b304d018e0318cad19ce001c2d394ed243632d465cccd50922331a65ac00729e2169c90d86890cfa14a465894dd000e53c4344867d0b4e486c2948ad4996305ac9d94cad80c6302a655c049022a5fa239bd4ed180d018e39b80070d12018c21d94ed2bf213cc60381df192f03fc619c1730455018e39b800700c630cc634c433308930ce0ef92672bf257fc5edc1df0cfa1a242d285a917b60ff4619852f09e615a42c64c338c46184ca78817309162e3e07b822a96df16942d392c080c7001c03194f1180d018e39b80070cfa018c571c6b115bf1a242d285a9087e60ccadf40638b4e001c90d8bff18061cdc5c185a50b522ccc0da8bf7180e15a45b795f907fa135422f8b33180210b45c1816101c200bc0318b83005e16942d392c10c060a241468bef17da60c4bf0406381063004248842d01c200fc6078adf2a860b1c5f6827d2886018c37687852af2150c0de84fb0b192b7e2d285a715be2e3c5714c1b8bd62e3e2f684ac96df16141fa85828e6f001c087873709de2dbc5c78c07021e1cdc27786230b4a184c2d481df17b60ff424596850f9e065c5fdc3c726852f6e0ef926697734e342974b8f821e1cdc2778ce696df043c39b84ef19ce301c5a1c16f03be4b424eec43b120703fc25c4737abf201ec09847158b9e09a461d4713a7f2028a36fd62b0e45111e33e8689009201342974417821604fa037c0472721001e65c8007171e169c2d484170ab21b7c65a856917b601bc5fd816f0e6e111c0de81e903ca106c5b78bb91956021c08581850e261c5438386f32ace57746588cad09d611042ab44478e6e001c5c7806f17f605bc65c8417196a15a45ed86df0456499cb3780ff01e261142234737800e2e3c0378bfb02de32e420b8cb50ad22f6c36f85890456499c07b80ff01e261146198447995a2dbc6558bb90922072c481406f9972105c0038b8f00de2ee40b4810d088e001c5c7806f29922ee2223c589029101be0378cb102ca32e420b8cb50ad22f6c36f855913ba1cdc2239845195613fc4b393ef0b2a02040428cad2a4a2d0a39bc55909f6306c9f7808716dd111e037844708865952223c41d00de32c465c8417196a15a45ed85a70b5232b42ca977d0836111a037ccb9082e32d42b48bdb0dbe001c5c781712a8213ac5dc815713ba1cdc5b78c1b00de155a60dc55909f616249f793eb010a2d0a037c007171e32d4aa08bb913ba4fc4082807d088a32f463485a70b560a0cad3835f00dd1cde0038b8f196a4fc40829541177232e4a778cab09d605c420b856917b61b7c2ac8087030a4fbc38a84fb0de6155caee844119591b7e65a86df082e32e40038b8f0cfa15a45ed873727e232045fd81a5168611ec07d8c1a99034fc433e80ff2892160460dd5850d611cde65c84170ad22f6c36f801f2a4a2d0c0d281ad0e6e2fea36fc4170ab232e40038b8f0b4e16a46568c1b17f605bc65a856917b6548407b822b2bae06f40f481eb0b122ee420d8b6f192e042c65580872bba1bc437787070dbe559c0c38cb106e6515c640801f2edb0e748f055219972105c65a856917b6306c5fd8b43035a1cda625c4eb0b0d306e65a8cb9082e15a45ed81a719025db40d28b43195a) (q (ReplayFast.packedGroup 6 0x87c2d385ab088e01d408082690bd9111e03186e102ca16942d48007080210ec1fe845f0d1257e4279821f0b4e16ac2238bd50df609a41378b4b18ae206ca7c922f179a53ec65f9399190d206e031821f080216942d4800708760ff437086fb1696169c8ef8a910b5609a4137807904da111c5ea816508be1a24afc84f30076043436d8149010203340528cbd17011bee223821f0bdb2d2ca868063043e2f5437081650b4a16a4003840108760ff422f86892bf213cc01d85a7005a46dca7c922f179a2e1436a92ab014a579404085ed025a491a2f6c04716ed111e370821f0b4a169c5c38ce50092013422388251046206ca3086fb09fe17b48f98b4499cb001c200843b2bf216942d483fd043e00ec6728b4b23e72e1c03186e102ca16942d48007080210ec1fe845f0d1257e427985a7005a038c8db94f9245e2f345c286d525560294af2808516ee4e645f151b780c6038c0168165000e00ec36d8081014a4aac6758c3b086261325c0cb8125753396344826f275132fe01685a5244e1b6415782b70dca4814ad78bce997b169c022803f24362dc2643c02d0b4a1b6491386e5055e0adcaf2920516c131a6140827f18f92e0600385a724362f3259dc00f04b51b862d285a9000e100421d83fd08be1a24afc84f3043e018c5a480e318d21b843768b3b16de314c5c08b7501c62da461c82eb2f5206f40e28c8697031004003843b0d1257e427985a50b520ff422f821f1692018c0718c6925561c8c9cc8be1197a2e049098062997b06f40df8c87a71a2efa59dc689000e100421d95f909e616942d483fd08be087c5a4806301c631a4955853f005a339459d8bcd18722e04c264c69814a57940428b7527322f8259dc401043e2d2429f8ce51982018c071802d0b4a16a4003843b07fa117c34495f909e600ec0258c6916ea03d49cc8be1010a02943728b3b275131a6071802d0b4e16acaf286e504d22cee1378b81283d14fe6348006880333740318ccf01d6001c2d285a90c26087c311848b07fa10cc20e840109aa53cc0b28b3b0a7e1e9c6438b4b198a00b40228c8524f5321e00385a50b52184c311848b07fa10fc6754b3b80c6333c00385a50b52184c10f862309160ff4219843f083a01ec20084d50e2a33ac59d8c85850631d259dc4fb190e53cc642802d2afe2cea643d59729f532160b280eb29e64a7210fc063000e32b410f8adf81d6333a4d0cbe303462e5a407cbe3034e323a36dc049101d087eb2a80070b4e486c6628cdd0b4a16a4003843f2b7e135456f8063195a53cc2d3821f0c06108c022816500d209bc146828f29b62f445e7803129961b6c0de84fb09fe59bc5d0421f99ba108c022806302ca16942d48007087e56fc26a8adf195a53cc10f81a7191e0d346108031171a09bc93d86db0e4e13ec4d08223037a59ba5c6c5a51719087e211804500c605942d28007087e32b42d3821f0c0609bc1468c85183d087e03185a50b52001c21f95bf09aa108c02281650b4a169c301826f051a151c3d087a70f4a1bb493d821f184600c45b04c8580620892611c1c12bb9306eb11832297b7108c1124bd581d2038c59c4bcdb09633042188cca970b01140218c3497030594571c16318e12a46018802d16691f5613787d52589204e07595448e6f00bc0188b848df73394aa78cca80c7001c39b80630d160f34b2a968706a1018e00380630e6e1bec21f8b6f16ca2d9c30d8625078e2dac188981d16c62046174835b14411bee003843f16de16942d483fd0e6e00ec30d86230c4a184c02380f110262a4437d94f102e6122c940880b01160a2440880ce8df7001c39b8813152210fc5b785a50cfa1a242d58adf15c65fc45e6936703c207a429686fb17012f362d28007087e2e362d38602970353745a789fb18b60adc6114ae3887e2a4456f8b6f0c4a184c1e682de952303c4023843f16de16942d483fd2b7e188c312861302de13bc940848b2ada0a341e682da90271cdc0788007087e12e2408c3c706191cde0038813087e2dbc39b800700c62d7454885a5102610fc2d3860317e62fc413f8c0101da2e0c0af802f0b521694adf84d5087e0ff4023803b0c46184c2d58289051a2fbc5f680431022300ca78848b011600ac08281270dfa1bfc93d955b23f60d7cc128ba49023010c5f880ed170600bc29a842d15be20445e64a918b52169440995bf09de301a4eec6890d16047cbd383549027204c603497d8a6a1ac2409c67d29e21ac2408c5a50b560abcbf89830901716ac2d48047011600ac344868b03c2076c08f46fb81e219f434485a7245e14b40f0985c80c7001c0318a910df6001c40585a90b4a56fcc0b96549017169c003921b0cfa188c34485a50c2616a44ee8cb910165a1c0b784ef10220ff424580f70456575caf5852f0b1520464059687087e5952405c5a7243632e43448b8109e616942d4880b24ce0ff42c085909017169c90d8cb9017600ec33e86890d161a0c0f281df10222b8c405806725f1204633e86890d161a0c03280f725f1202e312868b0b4e486c65c81df03d60e3c5c086890cfa079429780bb00761a0c57192f900d601a4412881312fa206c4058811080a0e8464c4ae3970219f45714b818b4e486c65c86230d12169430985a9087a53c41fe848b170215f42a5858a9703169c90d8cab17b527764ee80068df7) (ReplayFast.packedGroup 6 0x3645a7816f03d208aa031c05d01b2001c07180dd00c6048ca8d8b290bda51345a98b3704822d141ea85cf058e2cbc17d8b31021606fc2f9840b0e1a53f22f9c241168a13fcb8a8b4885f758d45a742c781c6048c031951b0bda2d4c06e8b29289a2cdc1208b450b9e0bec0239549058d0bee00385a50b4e00e446f85b516690b1e07181231662018c06e8b292a3617cc163812301c6018c06e8b29289a2cdc59a80072a3617b45a985b504822d142e785a50b4e0bec59f81c3139a07ec5a745f39662513459b85ed16a618943458b3d071a17cc59f82fb85f658f45a745f38b4e0dcc55485cf04822d12091c12300c6204c64e821f8b5616949ea98548247048c03185ed2ca9048e06e812304822dc400380630bda2dfc2d585a527aa2d842da85a7043e2d545c38b630b9e2d9c1af8a7e843f110400380dd024609045b883d500c617b45bf85ab0b4a4f545b085b5006a0364024816d00fe0a1c5b185cf043e1df41f4845f29c5087e02e805b0ee217ca091c12300c6022c06c80d3065658ba0c1c69b0676158a091c047006a022c9238063289a17b42d585a527aa014406c868b0b4e087c06982e505f61fc437782410306048c6088bcf183a30642e78aa906e60f2c60b4183820a001c31186890b4e2e845d48bab17765184a92822d07aa511c554857d03061cd2120c5a70b52584a091c6ef0116018c01a86db2baa09045cd808b000e16d40238035248e0414a268122848302cca8e412380b2048c37e872f048230fa377c0630116036406982fb05ca087c0238035248e0414a2685ed0b5616949ea805900b62f246208beb184a32a436d8b9f0346048c37b86dd17ae578a0c1c007006616942d3822d0b6a1b240c18b0a8bdb110c5b7421f80c6022c0238035248e16ac2d293d5020a549410f453f87aa101a10fc063289a016402d80d9184230ec5f1822d037e034c17282fb19420d84094c7390279018e07480eb17662f54627808b2a4a315a003c00700c604a410f8a9117a9087e003821f29e2018cc0b84d52d0e1c5422f88250dde2d2c56f8be30a7e2f04ab78ce68a7f001c10f94f10bda33ac37d86ef16962094c0b84d500c650fc212853e8df7001c10f94f10252315c4118b808a7f1bbc4128007043e53c4b43871508be605c26a80630a7e2b7c5a794ef168914fe0318007043e5a1ca7886ef29d22e4c38286130e2a188c245882508be605c26a85a70a7e1bec0839413038a1bf4a7e86e709f657949178b448df7001c10f843d0df6331cc128bc48df753bc5dd956f17b91bbe003821f302e13544128063195a2e546558bcd281a1bf437d8b930dde53c421e9825198a01140b6804902ba00bc01d8ccf0842308c93d8b7704de60825cac007195a018c412815d005e04a410f94f1172a1bf46678c571782010467394ef198a108493d827f18e92e56031882502ba001c10f981709aa53c4a2a8bc09727001c10f981709aa209403186f9281a53c4b43871508be2e4ca098b95179a32ac5e04bcd800e087ca788be2972b001c10f94f116952e4e95586f9287602925c0c26f000e087cc0b827f04e631f4614981b00961554940482385060a0462145ed8d5e087a29fc21f000e169c2f6921b0a7e2f722f6cb7129de2dea29fc5a7243658d466341298252001c10f94f12d0e1c5422f981709aa018c4128b4b01c614fc66288230bda2f8a411c063000e087ca7881291696038c21e96870e2a2dbc675882502ba00bc411845f084a2e045bb95e50dca3214a0f4b81800e087ca78843d02522dbc6758b4b104a605c26a80630076011ca2695491876537c5e04adf81c617b6a0693b70bd91cde5c38b368253018c412815d000e087cb4385ab0b4a4f5439b8823302e1354a7881290dfa2b7c5c08c2118ea339c13d94ef198a0114210927a9703001c10f8cad29e2333a572c42524f52b7e0038a91995a087ca788adf00c52096003821f2d0e53c45cb4823800e087ca78968700c653a437d97a7172e001c10f94f100c606c464746fb800e087ca7896871342018a10fc0072caa10fc2d385a52582208c0318007043e53b42d285a92caa10fc1fe84812a3656fc22f84ef0b4e20946668b95169231c461c8c53005e06bc13f804312ea1bec210921b19812096003821f29da595421f882300c616942d483fd0902546cadf84ef2a7213544128a9115ca10b45c6826f051a14fc39b8b8525392b965a381af17252a462ca950b035e2d1a412c007043e53b40318975104a1654627482580c6001c10f94ed0b4a16a4b2a843f07fa1204a8d845f2b7e169c415882912ea16546368b4704fe1bec2118ae490472da4b2a481b8b4a16aca8693d525891bee003821f29da018c26a84ef2a72542c36a81af2556029400695368dc31b5495585ed834a56ba223c1a3021254da200c4ef2a51087e10f8b4b0dc2111c03185ed0432086c3448007080210ecafc84f3005a069466e8ceb18ea2f8c218828327322ddc01f921c8bdb111c3448007080210ecafc84f309aa018c2f6802d01c6069466e8be302ca4e645bb8c75007e1b84675843105064a72370c063088e1a240038401087657e427981a517c64e645bb80830366323c63a80e30b4a16a41fe845f16de2da41a68c571876304c61082eb056e5dfcab145ed843e2d2a223c401000e10ec22385a50b4e50a430144478802))))) (q (q (q (ReplayFast.packedGroup 6 0x17d63fb92608be73a6c77285951dd100de9af8895006e21f22efc7ff0f365e0a01bc03711d9015625f9710806f015401b803906ad01561c888f70c8e0154b9e884e8bbb191c33145b7807200ec9a94055873a01522afc31124460c2a25ac4f5098a161224bce971ab206a47c1440f83963c6a1eec68d09e90c967bd93b91e210c1e3da855e86033a64b788f8485974124834423f9a223a440d28e7c81df058c75f40a7880a48b2050c08301b61c4cbd44057882a14ca02ac32b2d85014602580470c56187c18a404f81ca0adc11f87310e5a1dcc37283e90022029a004c043007e21647958de101de013c02a8d3300ae014431d920500a63c847b780a11e660adc4258847001216d47b184751ead0286079972080a300fc6f0885900a23d8c07a920e80a301447b7800901410146028805700aa34cc02780ef007e37840218f2b051216f42df8f571e42118442182b71e6603cc19b40a180ae0154699884b11460284413405180ae015469980431e56216490280531e423dbc00488e1114616d4028978b1ead015e02a8d3301de010c79588590c7e18f40298f6f00ae10d40288f630012228a02bc0ef0c7a18fc01f8de110b25e2c7ab8057206e3d8a02bc85900863cac077863d00a63dbc31f80551a66002423088a280ab013c01f95111bc1014e1448439280d014621a84331ec611847ab404f85960abc0218f2b00aa477c790803f1bc20be479982e5009e014402980572fc50b3e60d82228597010c795805523be3c8401f8de105f23ccc16582b72ada34ca165c0551092214c0218045301108f6219978a80ab21640218f2b0bb63dbc01f8de10b9a0be479980ef00aa197c7b180f5086a12d423c8f6a80ab0b94028805700aa0c943a687810be903be01f8de100863cac42c8bc7178a08f407a8f6301de0c04182830701963d4431695611ede002454188f3076220e2077c03f1bc208f407a8f6301de34cc0798f3300ea010c795885904ca09aca0882330bb63c8416e8f6f056e0024425423d807e37840218f2b10b22f1c11e82ca8013002432f8f328597034c0118021012a025c90396e3082908f601f8de100863cac42c8bc7178a0c0417c8305060e58e47998f510c5a0344ab08f6f047a21641ee8449007a201c45782cb059e465c1318877005623cc1d2888f03120d14b3d42cf807e010c022840f11ca23cc32784968597201c1ee803d25ea104c2ef826104c601fc9ed968b10ee23cc0b983a5040a0624447423d90b2197c8f58f628013010c795803f1bc22f145e388590b6e010c795803f1bc20be414380f3066e0b4469982cf1e9200fc6f082af000a014402a80090e5a1b9405181b3079e3c6a004c0431e5621640048bc7178a16dc15782cb047a3c822dbc2f92aa6177497f45af805a00fca82440b85d60c8a1e1c1cf1a090b1e91193a104c90b060df81572a050976271868e82470b0499f40bd8c6e16da02cc5872f86160a00ac063002a2e9402c8bbd01da0f3c5d7405980b2545c5e0801580b202f400a964308f655b412e82c6802b02f4091801485f70d7cad44015817a19f400a85ed0d61005600a82fb0786016406c82c70c26189416d868b06a205bc125822b29ee30bca8843c3879a005217dc0bd002a016423d958900b202f423d858701b202d400f86890b0a005400383e3190213d2163cc5701be2dda05ec0bd04bb0f3c00a40bd84ba005402c8035017a202c9f5425d802a016406c868b04ba007c8f0949500b2005412e810f01b2007c16386130c46001c1f180b5090a05bc2d285ab27aa02f433e86890d16160c11581e92df10b1e096825d8d1616942d5806f017a4f541e4834e817b54b45b280e1189d005602c80630b4a16ac00a8c0101c203b45ae8bf127aa3274c2a401580c60bec5e5810b00b20b1c0318bcb00b216942d5806f16ba037c0438bf127aa17b45f68b870482001c0318bff07aa303c028805b00662fbcc24822d002a1b243bb87352ae602f412e42fb80c601641e182fb18010f0e02c80630b4a16ac07080ed16ba2fc4037939927aa277217dd629180d0b1e00f9525180d01be01a85ab0b5201ba02cc05901ca0bec163805d25960f0c6268baf01ca314c27f80db16ca018c5f880d9081605bc11581e918b5102e07280db16ca018c5f880d9000e0f8c34484f51712607c4af81a917a2076c98643c3858e17b417d965480bb19f4344805d0a5d0b1e163805885f7016409182c781ce018c60080e5079e313a091c44101b212e202ec43529f1016602c8b4500c62ccc12082c680b3048c02c8b4701da611c59c4059969e018c599805d165207a4091805901b258d459882fb08be30cc5978b2b020e001c1f1984315a250aa17dc1e924ce40da02ecb4f02462cbc0318b3301c2037c5a38b3900ba0bec2f6867d02e61ac217dc0631666037c59c8b2b00b20364b2983c916622b3c1e193f480bb03845a380df167217b45a98b4f00c62ccc5958107000e0f5402c805d01b213ec27f8501169205cc220855709aa594c1e48b31159e0f0c043941328561bdc37e870f0ef606141f585af0f0d048e597812300c62ccc06c85f3058f2d1c07683cf1671048e0918b4701da2ce403183cf1665048e0318b33000e0f54597805900ba048c59480df167217b45a98b4f16862cc408583c3027e1c243c1840b0b9e1cda091c0631666) (ReplayFast.packedGroup 6 0x483e00b958f033d4826101976301a5481e78281c51bf927ae03e80790aad17de2da842b0bed0c0e18192f70c59278e4f583a113c527661d483a513b147ee40086cf238547ce25293d0a3335fe4763456188b61174015444d889a18cc25291990ac147b619f8252a3d3035c06a802100ea09928ecc45b1a21473e34784f107c6001a8dbd60b258d2bae03c8adda8420d420c4c34503120e22562c49b15d52ae656e8ac509422ae256ec4a5093a2b728d9ce930366344a8d8c1b51a9d293603d935c8fb30a341a9472d8c9a191c52643ff856e54c21edc43f07b60ffa007c0df0e9a1d2439686ed0fb2003c06051a785365e328cfd325069d467601680e524f5466e0ad842309fe1512397c15b0a8a47b439751998b360694b705197ab621184a1c5049a66a232a54ac39716791f8e46586c10d861ecc54a412982ee1f8a006c27328621bc4060800d001e04a274fc17109da56ca684c1c706ba050a534c13b24bd23a61d493ba91af0a2c1a748cb90021b0440086c30ca61a6c40097c914d1230e287858a91770cec0bf837c914b059c90f484d8452089c03f483d86325a6a3a1c6b52f391cfe22a83e085830d7c160473da7161c6424093928e3302dc05c801f276119160168031006600bc7518d0909023a7a232c6ab167d0af61cb88e908ca0e741c885a3005a00c4019802f11ae20a4449884d0d6e0a5c47586450c6a0af439f873d0e861dfc3698719089206ec0dc821302ee05fc41e88cb24fe490c45d88c30a6e1372232c391073a00b401888a511ae224c475884d052e18cc232925305791196016803308c940de04681969ebb468c92493049eb703e419b4259875e0962232c4a508c93c860e6815906ba2d0ca9191f09d7f043c0fa81969cfb03a4160479384d609b403e802908291b6e34e84050c9e113c2608793092500d601a86da833b00d40ce4e21806a60fa6d2c0352939344601a96f699cb00d4aef4cc1806a59f265fc0352b9132f601a9730995b00d49d44c9d806a5d02643c0352961321601a94ae990300d48d34c71806a473a629c0352cd114c601a8530987700d4b7d4c27806a5b6a612c0352da9306e01a968a983300d48d84c17806a4942607c03524d12fb601a961a97d700d4b0b4bdd806a58025ebc03523b12f5601a94e0979f00d4a504bcd806a51d25e4c03526812ece01a9478975f00d49cb44cf806a133a5d5c03526111e5e01a8796975300d494f4ba1806a4a4a5cfc03523352e5601a9224972700d48ce4b8d806a49325c4c03524b92e1e01a9246970300d48cc4b7f806a47a2015c035005501fe01a807e96c71aec35c819a966b195459a425984b22d8a5b3c2df05420a7c0cb46e98dd20dba5b2c6892ee2001a5b1d23524925d925b0c6890cfe1a14b9a4b558ca61a6435e91b323712d4e01a844125212d0e0ac813c8817037c20542c182160b0259fc17128412cf619e919e8ac71a642b14b398d1a59fa59bc6372ddd2cd634c9646904f1a144134b2f88862e32594c16b2bad2c2e2d397fa95bf1954bf3487d821221f229fc41f0a7d1dc619e877095a309c4af14acf81ba589a325c6470c952a4e06d97a891bf130c46f400980820022548c1db29690bce0e182f2856b18c415a4a7f84f255723cec6990f39277601494c2939b0eccbaa46578d6a195a4e5c6b92cc51b260199586814b18ccb6c401184fe532a002c4610ef21b94052800500221b224cdc5db25f5257e164962e91ef07046ef48f38986152c27948e3907e236c45b88e3094223c2476c06700ca08aa471c8e3116d23960e481d11e291d4613987510815238e02380491ec2395c026966b009a011c02488e50922238c7ad48e5809a011c0248f6111c707441e3884291c3013402484cb11b1237e02680490a962366352852e916701340249620915f3d742488f62914f07240e38de091470134023905d1c2e124482a488f82e213ac44788958d4a155a447c171284521f60d5953e90ef144c9b6486390c636a42118da290c710842168da490b3162c2c981f524fd214e15c81ad184d09760b8825d28411b8601686e0909f06fc09f478382be06bcc319212880f1bcc3c180c30022101a1f5c3d5083e0faa425c02d01ce1b5a424c02d01b61b2a423c08d0ad206623e5c4c30d4a4ac22e8c5d10f96124a421d14b1c9212448a84839888250da413c17109c65082412c6490f361e5424e9338902709d41af880b86da548c0a1480785da0bac85d47b59c5a38841748e488f030cac9d0830b244258923bec023004e067a3b8c39b069d1ce621483e68e6f056c0ac91168e6b024c0cf819703ea4c1a398c9cb13360e944d1472f82b604fa26fc4a51525137626f866b09b91c567038ff905d64012389c35d2a791bde8a88d9908c2451a364c03308c2109c990462f9c320bac8014035806a23da2dbc62b091101c671882eb213901b60e481d11e1500ee0d781a31a7100e612c9234806f3ac46b781af201100d601b806d006a00e4038862f062e0cdc1e596c511da1b2432a8035007616dc46c88e30dee18c43ed866509321294453870d8c7e1222317c8ed0d9218bc18c884f073a5b0a37dd28f10065f22317c8ed0d92195437b87db0df6238c01c803b2e06172431796748def1bdc36446fb8c62236433284a111651bdebeb887c8ddf15bc0cf46c9806e218a31ec6190911)) (q (ReplayFast.packedGroup 6 0xf7c27b4c958862002493d4c7f838a3dba63dcbed005608bc1aa4c5d838a39ca5e3c1c51a652b960228ae4941f03a40728d4e90c300cc1b787590eba1cccb18927a8fcf10c490e477b82c606f4c29477385d20bb46df476f85da4aca380c1ef24c5111e35885550a9605321f3c10b1e41004e0098c7e80171dbc60687e702ba1ae431386150d7633642ca8ce319d2160c2c284d509d2117c65d8489084e002c66483d507ce1dcc380940d17d202340cf8105024d002e66c842708be135407586b90d7621843578cf118f60a0c0058be9022a5b32005c15d281a111c37e800b0ef60f9a4efc77d0825218666c84d501d61ae435d886117d21df421b867b2f5a104a430cbc702ba068ca0681bf24311f9e35c8cd9173a1654671814119d11dbe66c8a0f28f221843b784d50d721a141e7886b087210fc3f384f10b0a338c62e8c7b1976117c076827f02ce1b22435c67b0d611dbe430947919b21ae434283cf078e0f346718c5d18f6325421680ed04fe059c674858513be3324435822702de2d8ca53876e93bf117c26a80450d9232ec2778481173a2d440da82b9244d21ae35c8cd910c2338c6748a0f079e0f1c1e68c950b0a117c63d816718ba09fc076842d28f213544ef822b10d62df4209932d007e0f4c65d92f180664c824efc6270c2a4cb49b5486b98f6059c65386bb03b607845f48009178e0dcc1ae886b243d2186a3c8cd928160f3c2a986af19e205cc62e865f078e0f34653886126ce277a430c6290c3a1aec44c92f1133e21824efcc95194e3174314861d0c2a55ac03f8b5105be03c415c8b7d06220bb44ef540b98f61abc67881bd02e6283c66c9495196207845f48b7d010e03840a6940b021a33245ce94472af152565e383c7194e52540828107173a515c674549598f61abc65a8cf0a8f31ae42c18ce8a8c305ccad94a0f941e0f3464a5447a7521bc2507d461141e07645b14a0f941e0f3c62e8c7b17d22e7413f887d02be572a3b7cb5118ba31ec5f48b9d194e0ae40af876e941f51841c8938d28f2511c342867b300a1a1c33d82292a5201fc1a7828d141d51e633d94750a9e1ac2a3ac6850cf6111421c8528a8c333a433d86b92f5a160aa26c35d2b4d511e342867b02d605cc29654438c26188c24446f58692097229fc4912bba1bd429f4d599ab206b47c150cf9aba3e1c0d69030a1530d2c3475099808600fc7015071a0e2432c13c9076a0e309ec13f9070a11b4264846828104e642a2846d099211a09dc867509984ea0a0c13f9098a87f09dc1418ff8a007400c13a9024a567087495980c0a87705b4672543999ca1114998543186565a82a15c1f10a51508e17c9407850e0992a00c27b06ba55643ab87590e061caca9d813c8edf06acab283730dfe1dbc1ca53f982aa0d74ad28712a7034e0401553f5a19a444c32f911ea09312fc82447ef847e06cc3f753ef8d4e14ba530c4a114c135467048f7903963c3a683c1ab035a341a11fcd51047d4b5677d8f7b038a37c26ebcdd7039e070c0e68dcc9baf0c940e081bf1bad0036175800c881f386420781bf1bc138667c3840f1c2d204e0ac8812809f38147008e191c06013c7064005884e0012492c95725aa24929f1c33d12914f6e1f7802aa7730cf49dc8948927704bc0a2c145257517d62fa87da8fbf1f7cbc849378046104a49acb8d09111b6e4998939127a24d449b893b09421b6a9e8c14d04014ee649f83a513110e8e1d189408f1b067cbf5802a8ec71d8c3fb833b074a1e329c4d38924b51526261854909e94ede08793bea76710eca1b472f821610b439753b18d1a13c29d4c283005e057ca0f539782c205940b38e8ea72313942c1536581260264188477780820c4c06180010d951bae24093fe8813107c1ea84912ae210243bb86eaa6bb57d40879343206d4d4e0b98556a6835044144919ea6731964b4c440f8382103a99ac0792e994c966f58f75038a3bd2988c53723965cba986c5372f765cba2b1c17f0ac54c262b48200a493191c92452fb9cfe3dec0d78d3e93b740f476c81a31f9527664ec89daa5f308d41344afb874225024fcc9e7027627e253bca7702762bea97bc13325b206fc0e28dfaa5eb057c0b18e6694e31a6c34b869914e14b2e2c5820493e30e841d48a6693b7276c4f852c58352069474952bb844e05d22a3c42d0a8d4ac6079807e953f5f940cf49c38302241c4e189a2830306044a2817d153d06060bd818112d54a7e6da8fe503523baa949c2ad0a5d4a463dc8598a4d3012c144807e8023058c008444d8f161ebc367844ca4bb472cbe45253852e5d42928c1b503663a6a926c0f503e64c741da819aa367555c11e87caa33302fc3624ed19da2354c81381b51d253b468cc81b12365363e522849d14652566252849b12b1253e4b99753129d16e634885b895170ebc49649e39b1e3b440d790308e631cc41d589e29513041c65a4a8780ee01f419b4a2d8d4a5eb226fc4df15162a8226fc4df1512128454349e58746299a4f1ca7d07462a92420c6190c2221024edc9db075e27924ecc9d913c5289e5138aa514fa0e845244a27945a289c1d78a5a945b0ea41d28a1c9333267c52f83b31331284e516898f0762284a4cbc3a5132d267e1d483a1074e267a36fc6df301549260bf9240a48f08342cc522f8d360d8a916d0410b6a40d2912c17f2091) (q (ReplayFast.packedGroup 6 0x3fce2f5891a9ccb0adc7f94c7f98fe3992925d667249542fe7b09111217e395cb23c159254d35b60d781b11ad916de30c85b6a6fb605c9be563db02e586ab01c48f00461164b015639862253342db563188b20272ad9c33d2f4145561769154ab5f56bcad98d8d034a3ef2ad9c1a72b651fbe82b87ef1d8958ae8ef92f906a5588632f8d1e9ddb3bb40d78db6ab9713b42d2955d0b9154e6b1090129b233644a9c4d1f9a3e58ac744403bab9600ec0d28d0cac5706bc6a45627834606bc6a0552daa5a371ab10cd77035e3ad2b0dc6130c461212b0bc6130c4612329edd1ed06a14e065c693db2a152e86a628189270118f61c48ba10c7a0e2a8f6d1ed06ad584e82d9137036636aab05c1b31aed58068ec95aaabff0f9c86b4c618c4a318284ac2ef212957e62b48584abc706ac7c255df97da0d424d9c06b00ce155a4d6c35106ae1a2c161449d935626b424e89b2a54f0d7c0064bf9a54e2fe27aac1712809393e2108f552bc207147274cc980823322aeec33f06a535c6019802d1ae1575e97b8f029d7b15b42c14d7f9d7a06bc6bf4eb39ae606bc759510b8856442aaeacf33037e3e9a971cdab0142395a69ad2e31d0a069468d4d079d2a1fbe0da8d56847f1fbc11f8d071a6a39d2ae5c03b1cf153e669d81af1cf53646b538d91035e3b4a82bc1b10366345a5c8c00717222e2c0b186c89a3f068c0d28d1e9f1f1844310861b2e320b72598d05717e653e45c14b2b9f1e2cccc1b8b2b03462cc2ae4c28f256156ce0d98d44ab5f40bc6ad81ad1f0956a669881af1ce1569683490130cbe416aad1c28b2561563e78c903d039a3e12ac3c1c3038e3c1aabfc8070f69369e0d78da6aaf302bc05895ecaae70d7490f557185b25584aae556582c648724c1d56f13061e5a750cd57035a3e026b0cea11fe606bc6b055618c26189416f555d86960972aadd0691b6e06cc8a05559abda02d2aa9cecb03463ee29b8c61726e1553e3089724aa93553caa48e98aa9f5af40d981b11a355526b5d8d5aaa7340cc74e81b51abd399eb468e670cbe39a682d95391fbd399e8348fe703463bb24a7ce691ccd25364a7895909422532aa2ce9d1abe06a47c44dbf9b7e3c52a9fc437083154ee0d48d56aa73068c7714409800e61245ae8c0117fe102459955378c7e122aa96c1af1a0154960818016aa4356741044ae78c8e2b9a151c30b0622012c31582a3054e542aa8cd51922a9546e2508a96aa3344541ae8f64a137197c8a04f3594f6128453542d59e6a43e41b0909a85870b54161550b80562e241f05505885610948b14ead82ba058c75642e782ba058c75e42b385660b9c050550382da5672a7cc15f2a6d538631a97809497292c5024d1582c6568a67ac02f006600b468a404f809e33d2a3cd47929c14b560e381c51c8933260228cc89eab10842138f549ccf4b5473381591d1d3bd677a81c3037e3cba77acf9f038e3bd24d6c9ab13593d6602280411eb153ce137826b211935c66cf8d70a9db010c0208f08a8f303a4a3c54e1a8f203b40728d568343008c0d054df8cbe4172845d0410cbe40e283bd08b20ed429e78a93f920393cde79b91031e960d7c85b4f37a14e3cdc1ad8f26a14f0d741b090a29ff30d741b090a6956b0d741b08ff8864b2ad41924edf805e00cc76f54b58c325f6a7ebc1cd1ef13c76785865f1e393c9602094b491cb376c4728f4a9c5301047924de59eb206fc7eb4dd781d238a2192c3251bae37940e88ef09d8b3b1474a54cb86b63c22a61d0731c514abe0df81c71f9939a60ae8e68a2f7055c957821c9bc7376c32f8de2a1cb09e413f8feaa0e703b48bd4da18126573a406c083038a484c9598723063220326cfcda10cbe367a6e5d0731b950bee08582faa0e7109c21790e4a04b09ec14190729d8b3a3432f8e9c9d5b3ab432f8ec48b6b401432f902487db00c42da842b07d9031642486ed01893c9602280431e4952d6021803f1b9d41de83b827d2239422e13d8283211552c6254927aa8970104a25522da45a3fbaa57c03f1bbd5286a508f9f03a23bd2a50c1cf03963cbaa4ec433049e08f2a4ad41106ad228625284a1114143ce2ca90f2a85750ac297544b807e37323f3c2830fcd03be9cb80eea87f3c040e38fc89a1338d47228d091bb54b560af815d02aa3c32801d43f20054ac602392b0a1df0364a25804700fd3fde13a8ff69b9743bc21590e0956b375c96a81c9038e372a511c9971445129e1458356894712ac25384a3156951e6a3c80e301d635caa3ccd4d01ce403a67cccf91c0a036c6a6544ba8965254a3c49ab894a12844d553e5a7ca3842a4ac0e701c233d2a3ccd5701b63842a25c0e301d6037467e544784860d4a873d0ef15ca439a9f2c8e520714f860e28e2e9cd3058c0ab8e689c534f949f08e2899f3038c06e8cf8a817191cbc18a712f794e6e21f83d9047a17e420a5321867e0d045f692f598360f82913c6150c4e122a737ce951cde07146e2521984fe28c40ac92f4a31f09fc0af8a309b1f09fc6c751898cb25b926c7c15f28960dba518d39b064528be5178d8f146145ee06f8e109e4310848bd4433809a10cc03f4f1f838a3bfa353c6a723bd39ce7b681c722bd36fe6968f1f07fe3bfa678c5950a8d338e0ae821c99b346242ca918e98f7012c63d4cc9807e376265dc0df01ca33d21efd32d0826) (ReplayFast.packedGroup 6 0x3654881878320f1005e00b85892bd2599c26586ab1166344200bc54b0782005a041c4370829005e00b85110a32082200bc0831bae06f42a786af0aa2005c02481150a1a0fec1c0819f011a040c65a807f129a09bc6688cb520b60b9c10e87250eb6541c34793b906de440a1fdd63d0e0e5b3450c40178d5e153c5d380831bae06f44a782091992142c501801710921c1c02595132406336caa1951529d2543493e4017837a020c2a786af0412280c2a88ba709f61df41fd801721ca0234b3c8075033e0094163830b2129005e664894f1bae040c65a8d71129a569410e87210e0634246688017033e0414a9593ec802f08743938081002e4acc137927d21ce54148aa4a038a1658f43838a1928060234828819f020a280a50cd603244e5b22383c6bb2739020e2a5808287031aec1c040c78e421c9437680c71c6e371c73193a91ca50e061c08e210d1d020e27d971500ca020cac0850f03ee2124383476f9aa60adc7f747078962117cb8a80d9088250cca1481bd0e0e54e43b748498d760e0471090508e0f117c37981770efa253c35586af0882126429a8e2d25ce3bb4a9688492b52369c140865d05da1c1450c82af06461d34383941f000653f250cc391144e27642cb8a190f761ebcb588a3c9c5b1c14865932f0bc25a74a6146f39d32356c70a86f31e311dbe6bb8f311c5a3ad4af292a10fd91bce37987ec8e0b0c2c998931b24464884a6180290a81020e04190668de71c1438492ab0de65c2c18c8a9281075c5406c8441286606f41e091dd21ea446c6da915d1cc2058c041876e947744747b6915f04fe3452512c35d06b63ca250cca1914765cf4512568b85d6359a865c26b0f6a24b2389d0cb1d6a1c4c798484999923bb4a9c8cbb25ce0a044248da72a5a109417680c7018a1bc46c193a91a35212682984251091439604693ff2be658f41e08399033e041408a90cd94064fb2162c2c523c14106343868b0de92a2654490cc9d5b275c4ca968b134d309eb948c2685cf3ab41734ee1a1ca3fa413d90049b4f369c7704d6da0be3b146b69040adeb0b4c8f3807504a545068a095a4ade3335462d865f19dd5bbe8a996f521bd5aeeb5d8fde9b6f36ac32f8db6adcb184430c830ca9bf41aca6f9014adc75b8c07580e921d95b8e80a80ed20b95b860d18be48b6b3a14a978d1a865b16d480e4329865a0ca403f4f339e663d8c32f8f6eadb744fc7f281a720cd578eb6d95e31d32069c74255e3adb606c4af156db9d9e40bc0d18fbcadb33adc777865f1dc9450e86c91430cbe44e2544cf3321be3adc54490f6adab058c0ab8f3a801f003c19156c59fca3bac0d19066aab732ec73090f51b6a446c8338f6b02c620326a6d6131a9a197caad4d1586ba3452b61cc93034e2f92a3bd41128ee09b2b5ec10f067a067a8a0d141226e069c7ef5141ad76069c8a0865f21ad5aee7d2865f1fcd5ade14593daad4f58bcaa44997aa724b9c4ec8319131b263c4cb898c8ac31584ad552d38b1649fc2584ee3809608d49c04cb5aa723bb432f8ee32b49280e5e18ced194632d463b424d849a51124f6c02f25a5279e50189e72ebe27b2b4dc64714e251b6a368664ad3318c431a8a04ad1746fc1c9898aad0f316462b825c9fe73fcc5024a419b8e34040d48dfa93ff290418c89fe8467008411991ccad0b470499f838aa12b425478f5675acea419ab3fc0f5263959f6087819ea9ff53fca245627a60e067ab05c0ff2e2957562c2858727c313142bf4eed9dda41a269ecd3d037e34a263fcc7f20d50c1e25f8306924b24944994cf9a7c2405265dccbb19f154ee8e9971499e733ccb5b903099e7278c0d981b118ba33ca9f0d3e11e6553e6a7c81a50346343a68bcd171d02589c7c04d17aa76589c0d28d16aa7754ec74a4eb39d66403a9acd5d520294d4650285eb141127fe50285eb13fd34b69a3819a99fb34b40e28cfc9ecb07147b24a438ad24d62520ca430bd6290285fd0bf1e5d0d0e1a1802a9d1702341c0819696b3582c81c4a51846609922c6c4570b190b1631f82c50c5900ee01d8e8a935b46d4247970109a210f49a84909873a26b247eca5116b123eec178b5c85e3240447f88fd11f6242448882f0997703a465d567b835206ac6c651eda3da57c45f655d78c7e0b7aa61c6112eed375e6eb94c2a64b121407d848ca34f469ca0882dca17f0d7c1b090c69e3f43ac85f80df1cad37de06f800c9a6b34d46fb81c11e3d37de6fb81bf1bb541f6019803120f939167228eff1bee07447e34e45a64a39146ed5325839e072c7a552f7aa262ea4b5050bfa17e43aa769c1a703463b4a16bc0b505ae023a166c2cd2d414b6630f857c9c234c9470881c1037e3742708ce0503963c2a69acf151c22072c7c043019a6a0c0247bd5d725ee23dc96c4e45839a3912abfc5fd00fd425651787b5aafe1ed484a90dcaceb3f940df8f6aacd7071c0e48dd4acc7598ca255669a0b63b8e77181af1b55598e97381c72b51512e78c81d11c292126a25906920423c6470a8d5b05060d741898848ab0f561c7e781bf1ea53c7678e9653a0723c540e68f809e3b3c74b29865f211607347c45653a01207347ba560b9b2a06bc76a4db98cbe36e40d78eeea14f3b148538d6d9e3a4fe42da4d4da1ae582c80942f186320bc2686cd4d1ada34340d98eae9a9b401c6a681b51d19)))) (q (q (ReplayFast.packedGroup 6 0x15a2d7d4f11956510cc014241809e08d41e6801707822a2428994f10d1618941c785350a96161c196944327d623f42d74235802e013c11a8a4b0cfa1a242a595c1048214ca525c5ab0b5201242a58a4b0b0508d61e083cd009e18943458391071e2b940ce88fd0f060e7411a4ae5802e144c544c54b07f5292e638942494773cbc863881321210cb6196858693cf3f1c6ca81a91da91c16a50870492234c849ca47138c2a189c24447079b9a0bac784450f8a1e383c78981cb1efd143e2878df5038a3bf2287c1c1037e3762207c40f240e3862203cc0d17d207045be43fba42a160a027c6af009d0fa6ab695f304150e063f684070e110cb6a4b858280db055c10e404f879a005c1e0854f0a96160c35c888f0d4a5b3c265858708be013c2a88391073a0cb41c095c10e0e4fb451d81972e32020404994251672040c4a78ce504de08d463f806d1c72197c1b793e50eb233f49559563210d0e06196839d002e0f042a7854b0b061ae444786a52d9e161c22f804f07224854289850f129e0e5c1c093eb07d23c7477a958712220a0432f93b91eb237947e38d95084a1b821f4c90d122200ec90590a721150e061928234865b0e7400b83c10a9e152c2c186b9111e161c22b86a52d9e132c22f804f037a525c0c8818f0b124fb4b418c192e320cfc5f683d3065a55b40f683810a661c4c60d8489149653cc4f38eb316b20fec1f44a4b85ca5b94b15826f07d2279e544865f1b7235b21f4c94f28f23acc5ac8d61214e35fc90c836f056e1d646cf8daf0e660fa2196c54b0b0e19142c185892d06525c0c7833f032206f426585510a9e375c5d3878d0902040c03f826f14960e041968eb316b20fec4f34a4b9bae0b941c089e7065b292c6849017065a3b148068fe930c2057c572875c9a1335e40d796d89497197c6dc906a93cf375c7598d6120ba0b9c6bf8a3106de0adc3ae8da315ca36ba1c0d3b912ea0e044e6c4a112b5244668b9621007516be4ce89bb1392275c4d384a1074a4972027c3cd009d08d64ce89d7134e5d9c4c5404f802e152c2c382352b82160c35c84790d4a132c38389112dae0f049f6819701260084b5f81772d9e153c44784730b8a117ca1a855107220e74b8c97a31672253ca148415244619640278adb13922c6c4e68a46809f0ce484689e71d5a31fc0368e390426292c1b7804f1aba17c42d7875c93cf24344c485111291244600b854b0b0608d40c786a509965704c0286b927da1c1c2c384732d9e06741e08ba70bc30cfc3c642358a9e005c2a585830d72223c2c3847908e6171435296cf0996115ca1a8499072214d49219215097250a40ce83c10a26143c032832507c2243401d82352b220e745f6962b2c620c2c1498995063224442cb89e6846b50a435296cf0bc258fc11a922292231ef43e689cf13a259644ce4849822a4efa418c4cb23690bc66ab8e65201d005e17886af2a0e0bc400b83c1079a1abc2a586a50a9e20c435c84cb167e21244884831802e0bc4418400581ce00120aed6b9206103be0ae80ee881f05dc2074cf182ca33c2377c09b0ddd20f631a883c909f024c75f440b82ae213a138c2730815097e138825e82ab0554a2a4c6181ee53fa5eec61b18c12e6613f9024971f03a48394a19873a3cf2413c16f171d1d4633f8826849b1804126464f80861d422e8c64f0ba11b8607186e0935b1aec5ee4911ad9e132c35c89ad129a46d451d8910935b4ee48a849118d7226b4b018a18909332d451d8e6690631abc2c885b485e3153c2a582f1096250cc42447059c4e37440e68dea863f2e64b708c0885e3153c258819d286650a4b058d0905e20c7a379cfeb056e353a178c50f0a261ae435284cb236a1bd42a5854f002e1abc1e0905127da1c1c178406dae2601b46e881c71c090bc64a784cb236a1a9427d819701020bc497396631dda54e414092e7199232ec22f86f32a5a369c17680c1084a1bc438288310db10bc626591b5032e0084382826505e21ed4497451187561442178c647032e00840bb8391073a1c14132963f05e22444973899787660eac5094911a7c624448df946a85e3265c1784d09ac16153ca19819d002e34242c88ce89a13005c2a8854b0d4a2cfcbd180170b224774aad4c53834a2d2a51dc68f27da3a2a50cd3ed0e0e065a37dc70703350b1604782c48a231bec1bb431fa95612c209fc045007e394a00bc13f079a005c1e08783073a55b209fc54b079a005c50c831f0d5e541c1e09529037a13ec1028511027d2866258854b063e06f427d86a5109204fe0b895290262410408296870dea2f0c63b8159027e09fca91836e94071854313848c9093605cb0b4793851a08da18fc3cd063d1c4eb4e8527099a14ca18fc793063e1abc0ce85b5a30e43d432f9192863f1e4c00b8301037a13ec287851303fe06744a794790d5e5aecad2821d0e421c8c38192ab0b6a0c7c38990dc863f0874393831f1b6e28ec016865f15ca45c22dac5b52a621fb46984381870240e23c9c01707821e0e1008513040d1436b6892690619142e2ed879287f70c644ec419d81ea5c5200bc01703da07d4023854f0d5e1aac0ce86b90316132caf4966717aa314c3478533082a187c11a85e2833b07cc0f68093037a0674a8383fb072e067a1fdc105219906762a880472852067200bc3cd002e152c7aa43819daa) (ReplayFast.packedGroup 6 0x1ec9fb4947928e0e144ab8457236a49fc534c63f090a2e5426894732b7e50542e396250656196a4abc38512ae06f44a382af046225647ef911120b6058c5f58a691b552faeacd82c927ba375c13f877a92b325344ac4b55898a13cc096856094d3484c90b953094ab1ae426295ab09e6185c30f8e9926e20f1419592ff0401255e8128947870a429c2be84b10c7e2e54a39844329a250ccaa7491387620eac498443ba0ce06c4775438599fa0e1421d83d1201a255c4898f59032a064ca62802b1efe4d7c99a8941280a5a9a489c95719fa10ec1e8962f062e0e148068ead0ae63afc35c8947204a063c0c58a5513ea1284b098913309d295652a96130726546a52ac63530764ee4866868f18321a8c4a6969a92af0e14756907312ad250649697d51281255e67e843b07a258bc18b8385201a3ab42b98ebf0d72251c4ab96130942264e4fa898787262a5a4abd84f12f64ee4866868f19b21a8c2f58e2b0942255a489c915074a244a4a3caad164d10ee5aa838599fa429c1c283d11326440c7ac83d102020c5c85384990d7215cc258950909725ba403d843b282e13c45d994052d4e29544a38e2b1311251e49e8947074a261a52ad129130a38acc274993870a0f44853859322051c0652a89928c035dd4894438599fa5a24853849902ee0e7c1c283b703ee0ee489f8577260251cc2f48a69309e1c0430085f928162b0631a891e94d344fcaa4940500e63a2a380d84f0c025a642ef4601927a24ac8c18946870b4394380839f19fa5a2485381770b2615dc98084d328e617e43008385076a065c049950914d201cca029548870b429c2bb868d2cce0ef41358195070a2fac124823694d324348aa8a71158229a43fd8a83128e24748d49252a2ab613cb4a4a69af921ff43cf8a68a1cb429c67e90e5076a164c2bb868d09a651cc0cb8021223b5fc41a750e5a14e0ef49ad85930aee4c04a39940508864fda853c457096133f685390e51d5a15cc2ba900d07a20cac1998335055e05dc35c911d037a475c0f89155219a45bc31f9537090a0b2494081532c8a45c42508cfd1c6d45c682d8f61210a5004888516fa7fe4ee4b0984df1c6e59141d28f34a2ab3ab42ba86b9223f3b1435894832eb544768729024a20715dca689472a1cb429c1e884b10c7e115c19a9509097210ec24682c91d89429e8538b5596aa3ab2866c6a90d1d429e85383c5096207dc65f863f2679429e25883c50c7e429c269947316ce432e2219432a14f12c422b9742a12313142794a6992ca25a4534893e8bbf177cbe4506981f64ffa4eaca710d7926e655c89b893272a0c9c189d4874f264c1d34eb39d66356a212c42522dd336666c90688f271e4c9c74e2bad325a6a6c0cd811a5e0d7c6b44a23944603a406e8e2a9447404406f8e129427288c50947e782ce1f9a845ca730a6e29b2843c1591e2d2b0653886c094cf2b0409d8a66a0f32a1ca1b4941921e0eb44a050739eb2164a835c593260d27de4fb8393153141461b98fe2a04b164c7564b5583ee164a57ad1e108ee0084b1d4aef931225a44ad896516aa254a21ac43b086a0f8251ccacb15de28e2121c243069d08c61a794810d1a47642be408f8c5a023c1184aef95de29b412c8af4952736345498e40a01b455c8a8859520793fae7f589a7076628aa7f5c3ab2fb13fa630c830e9eff0fcc9994f6d8d321a6c5374f5983222e4a794c4a12c253c76c0c95849e2749fc0fb93069dfb2ae458c4ef5adaa1cdc78c4ec5add20d3a75fd13b205e165489b4ead9d5a419a75ac28b2c7517de13e85f69d6716546d5429d853a00aa756d1870b2a4632754c10f2e553a660868c249d17419c0d996db2be636d2733d6b303ee4d0a732d2cd0f66232a731ce1703a23c6a488c4cb1221394e01d8ee104fe53e2710c6250d1638849224e3794ae4ab45574e2d9f9a3b6c0d48d9a9c4f4774af996c49c331c4ca2997049c1f2f945a6cc09034a2d32702c33f288d37ae75b81af1af1379672c90ed222643049538f6299ef02bc9c04ce3aa5a3852564ceeb21ea446c8338ce32c460c9a4acc95912a12b166f28e9b1aba06a47c349b9958a2b224c9c993075626e23b9c7731bd60ba41768cf69bd75a2c67d47738ee606a46f582e905da37a26f5cdf105d63e4a3b9c7731d520bac6e14de59bca3a1c0d28d1c9bcb06bc0d18d469bb329ec58a9389148d37467b596e71fc936e60e781d11e0536de77b8ded038a3dda6d3cda72b1d36be6d781c7038a39226d7cf4f0392377a6d3cda7038e06fc7e54da79e06070c7a74da381d2038c6bc4d9f850209fc88f4d7f9afe404c0728d5a9aff03a40718d769997001c215841f199535860038033002a2f040208d609adb092c03f4d6182b2042cb834cbd8b1222cc65e4d5780ea5c52688d28f2c19269673081c11fc9264e4d283a913251dbe3b790089a131acc34b931f251533f654b8a6b230628d25becaa3148e460c53d4ae580425ce2514c397002e28a45938aab07220e74506973d150528a6bb58b2693730ecc51449af935e126c4dc4aad95560e945414a5595560eac4e943a7955a27541d38a54951355b41004a4ba5e60bda120c241091516be17f923084831154b6542358c3e1844245945309d2160a027d0671ed6071473040178796013c33e8017046a09042d785a70d1216a42a7854b2b82)) (q (ReplayFast.packedGroup 6 0x1ddc087913f1eb20654b33966f00563dac3b396791b6a06cc4b389390276241a3b3c2450ee11bfe5c493610055142e6ae8bc71a050b067258f51038a40fa110c187227e016c16081872db6259c4bb8699128a142c0de8fe520ce0dcc110915d1dd60ee4a648939124e3dac10180bb22360d7c8ca450badb6241c7f29675030259bc21dcc1706a10b060c3913f0582061c02d843b12e913f693583508877419c21d81b3021e5b346da440b811a59f2160c1870582016c20542c18582061c65f84d7867e5b4a205c905227d0b060c3805b0dfe419c89f8db5036625d20c3c05b0a160b040c38b930b15061e0c3956d11fd061e482902f227605947de8e410382037411187210dda2b3c172858b0b26061c0fe8a272251061e2ac8fbd205e39040e080dd02ca088c39086ed159e1c943d2870f0e06021c6488c8d1e8e042c8cd813d0816061c89a833b25921a8427e932d0ece44cc3f484d725790b0602d850b10060b042c981ff1216243e19583d09217544447fd5af12e9200e5c991d50b1d0b0628582c100b65324af1897485830b042c547c783062c6a160c5930a1608041dc839f037a016c2ac82c11f7a44ec8178c8d19223d1c720816501ba088c08580870e421bb4381870f2aee2b3c09e95670816061c964833b226a1a8427e8767251e4cb43f488032266135cbb2933315e50b0602d8975073e2c045518b1b15b629ec52397650ff646a411887c7078a50440d382c12001142e47f850a90fb06cc698450b8a16016c2c9887d12151dde9af8776921707dc0f881bd120a44ec8178f471c8244a40b280dd04461c8439286ed0f4a466c89a8a2705ca2a4cb3c962f2d124cb4a5a969f062124164ba890194020e4c551450b8a1623fe0fa85928a17142c0f892628a17164c285887d9eb2162a3bbcb0916022c6c53d8a47075e2cd2285c05b0b2607dc3c081bd144e328c8ab903d1e9e392406e816504461c943ad87a52336452c2c5857507a2441c88f954b06be142c85d47319b5e512cb84418396122c045518a7b02fe060a38cc731154a1c644d147158e2a280238cc3b114b51c5614b8aa316362c5c53d86470ff11bfe81b811b2ced1bc658b8b151bb217ac58946e785925ada189c15b0dcd000e18987770d961bc400193de8dfb0b0c07d87192c850b0638a82c106be0bac78546e782ce3c32171c03300623fc2160cdcd1c060d7c703410994464044709901f1e2e591c7ff40a382c6055c79c405b81460b04577913f0dce0f1437e81bd2992578c7f2906722363bac077810910fa56e437f805b05c51bf68ae913f2db63f94833837303864e1448046e795de3ab489f80a30dce06f4b6d90f51fca419c8c680e902ca087439187272556214c6da80fb27e654248b69193006610a4140882b24f51b9e0518aef05825b6cb37913f21ea3f948338eeb223603a4084887d0dfa56e437381c110a639849f58db4901b480443e4809a7720d423a5caeb1cb90b0605182c115de0f148ae82052db6369c7b5911b06ba23fa158c2b119a11c6699f941a8583028c577913f0582457410296db1b4e43d47f290671ed6243c1b98e7d12020ebcb57892c85832bbc05190f50e320ee4b6d8ef52cea3f94833918d1ed6446c074810b0582087486187210e4e50443819089081614e4a0c4719acea5b6c7f29067231a3dac88d8905101203a429c827f2b191b7eb618c08864f3e1c0e68f1a8563165466f41258cbe3362051c2b101460494756832724c606f40f6871908be5324aa48db520ce3bac36f8e608e3304943a54327ab3a01eca19412583e2163a051c2b1024a2bbc89f8ead0e32028c8ae8db5064e3dac833918d19d2446c0e380e306ba34548bd828304ea13fc8c990c322fa110c35493b91335028e051913e8e9712c475640a39b6a3ab408783c5249a3bd46bf90f5128e0ae440683b7033e020405183278366419a051cd7f2ab6028c833911b0e960c9a406cf6b20ce39840d9880d12151c66087808d276e5a240cf8477876e4d0a092c2b115de44fc09295491b6a3dac833918d1dd6055c23b915d038e484c39087230e061be43f68537282511de6da906701c63ab41e2924d2ab643d402782b9159104965778ead227e41a423b8719087604948ae4719a27e0f1421d871895df0ac42c54aeb9cae165470a41259dd645b4833918d1ed613640e39747024929a61a897972dd1251e0de966f009d1c6687a918d22363bac8b684d91b1d0e161d492368563251c1c286b9172a0ac4af195af14d21c6422b91b50d1a19fc26894210d622bac1a78073282a57b4242802126d129a6262927f2e350ac65ca8947070a1ae4158823115de115c8da868d0cfe1344a39835128422baca0a807b090a5a7c2098a6885632e5475f83851726251cc2789850c8e1acc26295ab24fe11244ac8b5523b208c434a86a90d46092466c94e10fae5a6c7f987ff12f60ac4b914b95870a429cad5857d0cfe1a3435c8b9506a129a68fe863b240a179a52ac3ab0bbd251e52a8385128e578c5f58c1908ae29a48da4c19870a251caf18beb2b5e2954a948ead2b3608c416483d10b2606f41dc941118323c7c55bc4a1094a2ada60cd7991e3d29561c289472bc62fac75686b90b2656ac93f933314aa185c315861f08ba116ca4496a52afa01dc9c5948697d71ae485395ab0afa19fc5cad42112af) (q (ReplayFast.packedGroup 6 0x57ccb3c8f1323a51d9e4f19593227d1c5600883c10d5607cc1db82310e2a5014ac9810f0aa61d9c0cf801b011a0b640818d6c8ecf138c35c8f13260255c4a8991d88e2b00441e086ab06da0edc1dc839f046228641a8835727161a3408d833f28221c544d991d30aae339421e85e50f1a539c0c7808d0b06552238ac231129e00440f98dd7076e154c38a819f011a549238ac1bd1e265c746f24379a2860de21b6c01100920534a648027003e0f04aef4119aa42081a008c01102321104a674119802208c4b41836d040a081c0b6814d299203cc00f811901a60cac2f0956d12ea016418045e18aaa154c5d5456fa212217c7a8436d802208c4a81820901e6585419595f32fca0f2c1b6935f033e25d4482810f13c50db63558011079608c4a81820901e6585419595f305fe5554bf296830d72321c0c58bd512ea0db42aa81712a92161c2b7937d0bc10db619589750d560f2caf98bab087a154ca0285e10b0e5522008c6af0022474c26a807304621aac0de836d040a081c0ce876686db0044039823106da03d4a90436d846206f458b836d27ea0a0c6cf90f680235c5411886ab037a004426a85550e2a1d9c102437992e62bfc1bc8b188ecf2c5cb7193f529be5bc40b182230e46517ca6486f917d250345ce47158022155411896830aa601fc13781bd06db2c5cb7793f506da0d74a818f3286db5b8c9fa94df02c60db493c8222802308c40de87150b061d9c7aa911b230e464c87a8eeb20ce10bc32f802f11aa00423b3c9eb04625a0c102816d2a5250ec03f843d2236461c87a917d22da5b14833816304fe560a38ac2312d06321c1e886ab0ece05dc1ce87148bc3115c0bb86b92bda5e942b685e12a7e47bc38ac71515451d9e11896830d7208140b6876695b34c1c9ff80b501224f8253cc68b17aa5be2522caff163229e45228ad904b22c8a550cc7916f6316c5e285b51615031601f80c484630f1c1184a339c8644047a490d90b6a42d242fc35f217908c6b058230900f392c88490df1ea242f42dac0df2c8d12be17682ef212d0eee7d38d7903523ada118c6af04610de65508b0706f22912118c3bb095e06440c683cd046205dc1e786ab0b6a1aecb78935b2d7a09722dacb1915fe2c1cba49240895f0eec65881db079a08c41e78009095e24141578781144e392c8a9916121be5bbc7a880e1050210bc4698aff14f204e494b44afa25644048a18f4906ba29e21ddc3cd045208c40b984af077606241c5814d0556034c10544af879e08c41e681730d5612bca5985b5162d1d9ea2f814d0b56188c00f8b808b6b5bc43b385830b691d9e35c8c1715b912be1e7823129660f3411481730aa601fc257912b22862c6455083a514f112be482824b14320b64a0e84eb29923a7cabc959b041508c6b05823085f73ed476381a91b0d0b5e26284eb2c010b1e76e81b51b3908c62c594990d561abc1e78229079a077c0f481e505f601ac03e8437087a154c3b38b95120a289c163823121ba210c7249411100e28ca163c6b90d5e0f3c2b385650b0e0f84af8863f2bbe0b5c99e9463058e001c40d8ca9176a2dac6238c9b193231940198159095d1d9e2a9807d0d721aac0b983cf061650e4a7b846523be0d5a17dc6ab02e61abc1e78229079a077c0f481e5037a4d4c2628b350ece47e467295eb09d60bec50c890485f7289ca4a82fa8ecf2cd49a984c50d7205cc5ca890510be13acab88af30ece15f242fc3571432504403f85e510bd2e5651390d1225a449471d91230cbe124456c4b35a6a613140b9830b166a012c275807f050a0d5a17dcfb521f23cfc89682fb21552d566bd8eb903523ea216bd4612f810b1616282d701710b1624182c4966b0c2c02594cd0d724b646134af3a50e162a42fc8d1118221d446e88ad04b2217a3b3c6b90c2e187c22b96a4864f0c9c3b3903e95df1a24c158006935f26bc7494aeb800e0f8ca214acf979e15f2564cfb9224a07347a14aa5aac242a416c4a938d161a248e74a2387b255f23bbc7772ca5272e4e58e491e9e072c7e549cb9b7237ec0e68dde935f36f40e78e7493575abcbfb49a3935626ba179c2f31f0640ec0e68f1683434d6c0d095de933326644d18f4d0396391a4d1c1cd039e3772429c853128a07346f0499b851a4f6a371c0e504fe1b8a401c8031c0d0886110903b04423e0c0e78e12933337e47e481d11e01214e0e789448dc70ae4371885292d707240e78f84928f0a9cb1843278ece0c9a4a2ce4b1f9a072c7a8490b9fca3dac0e6915c920f10fc93448ff875a26623b5c8ff03861daa47fcfcd039237f23b3c767255e3c1240ec01f2c3d200e7bb81cf20351e9635c85672aaa18b23bbc777038606fc7a547779f8e071c77f4767838606fc7a8455d8e9e0c8c87342f5838206fc6ea42f3a6ee50fa110c2211f9207047234221838607246fc418798ba372202dc05b030e162c673418780b6189431186130c36272c2d485ab250e31c42c9405b8442061c02d8767172649bcb6d897712ce207c40e893912d624b434c84c10caa0ebc3a387ff0ffa1fec3a2879f0f5e3f94833918d22ba15740b283b70c1a241c09d81c105e6142417a80e904e62f6a3b3c221030e016c0bb87a50eee4d6c087913f1eb20654b3393072cde00aca3e94051ed61d9c117911b00e6430c745835f12711e96833817726b6) (ReplayFast.packedGroup 6 0x10c01f8e1a9a3b554c8154d15ae2e3eea688d4cb1e19341e7358ef9035234a267ec0f523d533a682b8d06978f54d45fb4a2fa1f63d0c8698bc71c79287e5178a1e99bf46c47474ca99cd606bc6944c9ba1fa3d1471f85b5216132460d28d8a974705945d14c8d9b123ee40d2902a990f3be46f785b51f21319673d81a71d1d2b8657084a1163d317607a820098b73de42ca8fba98a738ec79f85b52155311e1768e1a984f3ee476581a91b1130660d58e8c97d7069c0d98d4097b71a6c25b4233845e08ca5e4c6a50d5e53545bf852e8e5f16543974bc78b6a42ba5dac5d70cb500367048f0f1ff6003480349b993723bf25d9cbb3034e06c47404bb39f0206ac74a46f18fd21bc25ced0b322520bbc7204b95a04606bc6c24b7d9f523ae40d1901896d737040d18dee969f10b42a24b35a98a5eaa327c0df0c9d2c6629592eb0a5a10e4a39415582aa4f04a9e4b15a11e3892091c0f902465142589c1a91d9d11be279846f09e91f7e53287df14d52c2e79a8a8295a7162c89f47dfa3f64c12053c69d014d181691d86050fbd2af68f9972e95672af455984a515a52af62508abc96133b9c83081af1b612c1e89c859520610dd61d48d1106e92bfebc9876895fb0b94a724add89365dea4d9d53f136511363ff87fb089a200256dc5ff07ed1ace1db86b29587068c6e34aa380f20532549d32d090a11648fc807723c129e68098fa5034a35da522d0212d8e3b02519d691034e06cc69c49e39af6593480c49b3a52a106a01ccb2500722a124d0c5e912ef1964b7545a38b4634222fed2a51c6d098613085fd2d2d179e32c82630bcd171e12885c692e74cec5e4934692e304b408f49678c7e0b0c244493987721e02008c97500222c6a46dc4c726c1209622e845b00a200aa008cb01162e0044a4c83b711b64e12359c1912966321a05ec691017917463518659087b18cc4124183880a1742063c67d1525004658d8aa3162e004406386470d7a1fec8d48b01162a29ecb9f8a0115b63d742f485eb2f1100465518b171eda1a8c35980110c8e1af43ff87fb235224045808a7b16260e9419d973f0b4218c40c18a0115b624e41bc8a4702ee10f493f8af1097a4eb249cc65923de2094561457980b215e2480c6a329211deea7c877a8fd31fa40d381ab1d391fa674481b11f111bc67e08ed3206500464ba80111635128e350833b0fd10b5e16b8c0685cf268460342d798a62f8a118d51d17ed031e34c869715f90046063858b0021031e11880c7093d08c611889012e920b3e5518a7b2e7a2802118c2cf0c7e115c16b953b0d7208c41738e9f02e204c42449355073a00941a0834f27aa0f4423283b90b4e1bc2173c2d7059e115cba489b3018e08c429a839d06ae0d44af1823f0e2a09143468341090202bc1e8802b073e0f8436184030ffa1e7c58092bf15e10b3e063849f05ae031c11881bd2a761ae48e98587162e4a1c23283012bc639a449c86af059a02e425195a52d1a0abc16982e720ee0b3a49cd5e30782276c73483a909bd23a6340945e908b289c42f42d7818e0b5c24fc3b727090b5e008858b018e49fcba4849f05ae0e7c1dc8a470d862a8c954843d8ffe1fec3c591a906ea06b458b8adb15865c7431991c685af031c2a9855504625d144228aa31602031c118974500224b4c93f88e9148e1aac21e82012b360b5cb8e8d16887b07ec21e48e98d320ea447487fb23524aa41ba4845920a2ea449c449f9546127c1dc8a4725523db4493455d84fe28c224fcb01018e08c4ba2801124fe127c100959b0d5615741d28a7a8abb0b5c42f449f8d3214d409981fb087a291c56f925911d110f62aa85e10d5610f4312861b062110f635c945e818f25d4008858b108a0044ab781f503ee08c40de85690322063c2ba8b1b2a763d548e980c72be65524b348b170d5e0f2c776865f2a71031ea9d8f5523a605dc4b3863f2bda5c0421e932d0aae33240a986af162e127c0638aa2893f0e44b7f8938818f18fcb8082af237e291c8f7832b07a2479c6eb95a5057a088c83887250e4e031c36c849f0ab9259e9ff839d2a91211658b8b1b108a2c0446dc17711b525561fc8bb292730e441e848db8c8e490458448459602064455188db02ee211458d8a470d324aa449348458656178442288dd052e5d243fc887491b706445518231002207dc35585690d7207d40bb8b1b11b61a645ea87f30672249c523830b04aa2b6c35585530d5e4c141e887ff0dea1f341ef923526622c52493c8e9070b46ac1c248d598162e6c0d78b4e90bf4bec9628d530346344a3e3c6890cfa29e23bdce8f1a9e06a47bb47679b5a3b940d7905c8bcb17944f1436dadb65b1467386f4802300441e2836c8e2b5bfc11f45e5a4a235740d88d1c86db1abc1b6437996fa2c6a1b6c011077208c41bc836d00f201cc0b681710e2a4824bac80230042568413286ab0782179411f897712ce2554493897104b224e238ac37906da05c40b68011046207cc6eb83b9037a0f0458b83572822423451996d927ea537c0d8877a86f300441db84b12a763c4c4ba839f0f8d0db600883b7077208c41b6871504065d64023839f0d560f043b3890512ea0de411f86b9182e5be4344825c8ecf0b64ab0954f2822178c522938b29ce08fc6a6875109d6016238ac011076e0ee411883c10e2a24144ba83790ece)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb741c7872d074e5a645d2849900ba198491f89d4974b0b5c00383e30c46184c2448587025a03543cb480facaa32e43418ba5018e54a46038709069a203a384c015000e169c2d48cdd180e2f8c6108c75178210a413d9419021606fc3848d612ace13ecade8cc4974b595423480070d121a2c2d285a70b56606ca6b8dd9177206f41a793d5051a56641e881fd03fe2f240088c8918062ffc5e58c01174a2d7427f853e97733764b2a867d29ae606c65c86890d160d3cacc8bb90b253766b2a865108d217a430d86250d160f2c1e0838f073a55b41888dd90da217f695185fd2569376632885a71bb111a623d84689e8b203c6034cb98d16581c65c4f3b8b4a169c93393670c0532e679d8ce70cfa32e43588f438d161f645974cb999722bbc799c00707c6188c30997c099733ccc79d8aef0cfa1a242d385a9185632ac670852d0022106c344867d195614b467094dd27d62b365668cb916f53ceeb2a8f3b1d1a432c79d8e8d05ce001c1f1808d0c46556433e981b0d613cee57795c11e6708c45958f2b8d1616942d596550fb20d4c16982529e43059c0b28bf29707304c6214231846254745e581ab1705304613c827318212f1ea9a8bc7166606b45e54d499a923f02047c2c3011d3c5e2ca81b31b0121e645088789e1b0b24b504eff822a40da77ec27f1fed3bd600e806702613bc60cd93fd23493bb691883249dd70e4c4d34ee58d72162a6a4cd4903663e2276ec1fb2719260e0248e8d1dba04344c14edd8d06031ca948e8c948707dc5214bb197622fcc0ac8ba49763055c0b18bb09dab07c497e43a79506169c2d5826d074e20ba769c00707c61a2497e84f128092d1e2ca9547034a2d1a4d1d4112bba099224ec9a3093931ce62a827f18e53b1e80682ed0e95387e019803120fa0b8c2ca907e9c3b010c01f90991c3a165470f4ec3856e5002760c3c127a13ae676a903903463f1a75bc6b90b213abea0895dd264d367e2168d9e9d53188431486191d513a9e0d28d6a9d4b13bc23985869d1f058c74740dd971213ca007c0dd05da003a751c56527213a76343811b2e593a6634090409c0f164441885929acf359c1ae835b1a4a3bcc0d28f089acf381c1af8d671ffa06947c94d5f835a357a74bca332d1d353e6a797609d2b0d7c8004e8f82b2059c78b4e079e2234ac0d28efa9ba75fbc7d54db79b6e374c70381cb1e19374e0e081bf1ba52fdea878b3317ee06d45c14b9197221b245ff4575813615d40cc4e8da9d2301a741c0ff23d500de01b865f259d39e673c8e831fae3c3a745d01b06be3ff2744c65f0de1382611f85692a912dae5b58e089bdf3be40e28dee9d07071c0e18ef89cf3409c79f81bf1f6930c661890d69c7738ec79f81cb1f6936260e58cfa9833362460c81a7036239e26c6cd8d1b5936268038eaf03463e726acc42f085a3c82189c54d02e9028e18980a3210e407a4e3cd89034a3ee224ec49d138d350e08790369a1f03f456b4c91992235640d981a71a852f866018be1034a2d22633c62905bd311e2c18aef28a130c684d913696ab343c5aa4bb792d638525b6cc4916da319c61885b5176d2e865d0818d00552c566238b149d033b6c0d7903e9a7710b45d14c658d4a34ea5becc6516f9348e14f933e85ab348c16a8f3f06be42aa02ac69b00a939f67658d89035e40aa6eec3f909e93466a668ddc892f346424b48fb91f62fc26edcddb04e23c9a68fcd1f2a89391e7a68e47220a42e42da90da9cd739ac88d4e7b835e36ca56cc07315b134ee5168ebd0a590fb607c83ec9a1f343c0d681b51cf5343e68781ab1a75348e16a835d06b63c8a690cd230366069c6904d239a4606b47784e77806600c484043ed82465a9213ec27d07d939d60188ea29cd7398487a8f6b0b6a430a72ecff9144a3cea72bceeb036a36d26efcddf1f6138fe87f8fb1035a360a66fc3c12b5d278e4f196a319bd353e72b8e3f1a9d395e0d381b31a7537067358ea71b8216d47574c6598ca06c4b5a4b95972a3b0a66fccdf203138fe0d68f769c7b130c2974c4785d2311a629d0f918a64342715c42f221538961ad8f2a9c3709e413f827320d935ce6b98fa3034a403a583cb07227936e613f8db89acb359475381af1ff5384e871859521c136362ca8427084245925c8c00717221b240d78b44901705644054d4b8bae4b02685cd0b1a952c4e6c68b131f7937e687f8ec103563ec26efcf031bf63e942da8f989bbb0a6c6c582dc9b9b437472491071e9e16d485d4887910e14a2405c35d1015372681e81a51b3136f66d881a520c136ae216842122ed363e70a90011e3240842da90129a6f36ac6c791850856459a68ccd371a3206947414d37835e068c6a14d0b9a6e342c0d28e769a6f06bc0d18d369b7309cc7524c1998323dd268ecbb31a3936b66d69059085241126d6c42d084e411a6d5c42d1b55362e9d09221061503be07793971b59345668a902c862705941894c91a05a32447dd4d85885a3612654cca91e1d10cea299638849b362c8a1423d87b208f4a89824d2cb610cc055802a9b5b407c0afc15f02c63a5a6d5c427085e45aa6cfc4230852458a6cecd6d2d2d363e214843122d1326e64d90d49b175b640d894de9b0b10a48974d7b8aa2153c03f4d79a04e3ed40d18ec69adb17ecabf4d419f76362c0d48ecc9a7310b421391309a53) (ReplayFast.packedGroup 6 0x5584b8f825300d24d9c71083c7185e19440db95072c8a32820dbc68b06a2564c0db405780ba1a2c007834f06a2000c00383e300ae209c32881b72c364f2463095130496154cae341b78d160d4410685350c361a2431285a709d60cb44f58059002229c4a7b95270b321cb4a38400f879a000e02e800707c619f431186890d161a0c30985ab000611040db800f03762f1cac9848d0d5e20e41a78aa5284e58ea0ddc00f036e000c02e81bb1e8a536c11888df1ea908c60db800f00ba000c0dd8f45273203ec9ff845f195600543e782af29b6012c0b88441000e1a2c2d385a92f6e155c26a86af17620d3c665881b0ef21b244af874d16e230d41388c4c837713ac615400f80ba06dc0b88003088228a42ab812d029a001c2d385a900ba28a4bdb81b702e2000c220855709d6003c662841f069a0f8c3118613091a1354019801529f62ec4357883919d6208c0dd86d50e660faa0ddc00707c6603a007c05d036e05c400184411452155c26a85a70b525edc00380fb03764e64a6d87cf19565e9c9ff930300960abc1cd80151762117c16e8d4308161b240de8f1317fe2dc460e8c4d001e32620ddc1b700ba05c400184411452155c275867d0d060db402e81b702e2000c2208a290aae13ac57941b7800606dc5fb82312c52323c60381b1172d06de00181b70d163a3407d82e726060d4a0dbc1b711aa06dc5958a4300ba55bc00a8569000658d42d385a914525edc003868b2bf2160c22f84d50d5e2ec45ee83532af653cc5c841b780ba000c22094348007017400181b70a9628a47aa8f4500ba06dc51480030a963d545e381710a9e16e400383e30d16184c2d5834f2c6601d4b1d80b10b0d06de02e8003036e001c1f186230c26122462582d71eaa154c1ac81ba836f1a2c34483590cfa017400180572df205c400383e30282586c0db959b2b2e080a0dbc35900ba000c02b868b0d1219f4b7c8141000e0f8cb0d966f27d6103c0db43598b4e16a402e97b70006001c1f185b919b6188c34586130b260d642448381069e2f1cab7959303ee53ecb0991df17f20174ab780110b162f5463a8a2510f10e0600383e30c46184c244805d000616e466d8033069a312c16b89831eaa4e640fb801529f62ec426a8bdd0faa1b5c662875f0d920dbca80435980ba000c2dc868b0b4a16ac02b8491069e4f547a2835918d2169c2d497b7000e0f8c66d80330c2616ac275954113d60054a7d8bb12c761b5c157838080af001c1f1810f2b26015a248c05d0006164c1ce83c12ada08042c59541250d0e0694b875f2a860dbc5e94359988a2f440d38bf080070174345870906b2000c46a435980ba1a2c38485ed00071a2c2d285ab000602341a896f506a5015eb0d94d88007000c34585a50b5608c41a982d32dea55b4129801f00f23b02001c05d0cfa1a242d385a90f2e000c514854f17ee08c4655805680071e5c46a805d0f2e169c2d497b70b724fac3ef8cab0ca253ec5d88015000e0f8c66d859f0b4a169c6058b9b19aa31e46638cef16f62f142488283038a000c1c08501136a26dc1ac85b11a111f7e3cb8c0b17ce2e6a3cbc05d0d16164c384ca2906a117b600383e30c46184c7468b2b091257e22dcc6af00b906ee0b8855709d6339a0dbc49d199d0176345805d036e595459783cd101d06de33e86b1036e017400383e30c461a0c3098f3b03761224a7587c70b0a031c2c38ce68377017433e8f3b037a06dc65c816f0d121a2c07b83cd079e0d3c146959929ee14a4617951129922a820dbc05d1972595479d81e5036e04b41d381bb01fe54221d3c67d0d124a4a0dbc62500ba595479d81e903be188c0db809d0b5616a4a75802a8377017400383e3036e188c30984891972161c089858a836f595402e8f3b03ca2da40f481eb17ba077c312868b071e17a465c816f041a048434485a50b4e16ac04f80f7079a0d3c32894eb04725fc414695990e5a2f244ea80110ffe1fec40087c30e2e1b3c0dd859b0b3206dc1d3812d19ee137c5598373105e1f7a1d3c5a50b4e28e457085370b7218c4581405d997201741d393992caa573433e868919c20ab429480112cde537456643a78bda017433e86890d165be416b8585074e2baa2f6c05d197219f434486830bda536c655806b009a601477a94dd018e2304a1a8ce08bdb017465c86832caa17b45978469051a031ca9487088bdb19f43448ce10bda1e5c00845ed8cfa1a242f6966f0f2f0ab429445ed99c219f434485a70b5214b4ade94dd27d6103c4df405d99721a2c02e810d2caa17b43cb95f915d6281e597880f851a0d3a3cbc10f0d161a0c2d285ab018e3bd4098834f00f65fc45b795328bdb595465c805d021a001c2d285a7069a203c0de81f703e200545d88b690f2e17b4c0d94d723d63c7416e940508be13543648bff18d62d1460e8bbb189a3b0c64c480facaa32e402e94d7072e3b4a3cbd65519720174086810f000e0f8c31186830c261224afc80c729ae04c2086c10f0d06536c3e78ef5018e15a44238e670815017665c880f00ba01240868edd0f2d0e9eae6965485bb30445c1405dacaa32e44078bc7069a01741e583c1093e0e74503981b2a120b5c5f0800707c6188c30984890b0a16240088b470da260c44ec405dacaa32e44078bc7069a17a4312868b0b4a184c2d383cb07821944c0d94eb140e)) (q (ReplayFast.packedGroup 6 0x188c31286830b4a184c2d583c73036535c3288015091200642c18c4730aa5fc4acc812d19ed015e0f283a70b150066c0d800529ae08ac2f4820d0006186c31285a717aa525c3e3801103d20c44538872d0d7a1ffc40087cd0d9e166c49284a112fe24f49c4892a802b0014b2a981b29ae08ac10680030c36188c31285a70b0a2f543e3924303d200441888a710e5a1af440086cf12b2166a007c3cd000b001402b80652e2a0064345800f069e60d415785a50b564f5400180050d5e015c025805d009a332c01e8049002a611c023840900c6564c0424063800e00cc00a8bb111fa49f202bc0190d16003c1a79835000a021c0b8828b16a616942d593d500ae1abc0018063280a154c5d44063800e0f8c66d86230c2612346038ceb18ea333c5a58be302c60a0c23088150dc1015e00280870032003c02b405d80ba0a0c13b8c2880bb31f413a8c4080af13ac0b8868b0b4a16ac1a793d505162d4c7994019801e0014001800707c6186c312868b0b4e16a402e80812c36585c22080fb06a20d3c0b886af2c66152c09697b700de02a403f8285061e006447d98491251006602e800707c60204b0d961701f60014007868b06a205c4220834f00061abc054807f04de58cc096806f0a965fa400c85a70b525edc02b8ccb0066018c93e94c9176102a6001882c810301740078005000e0f8c312868b0c2616ac040847b05be1abc1a78d572c75020600780050d160204275835081030014345800f0d5e0d44aa0959300061a2402c94ef29f6261404080a918d20a0c62f40a9800e0f8c66d82790066550cab2808080bb003c002868b018e001435785a70b5201742a597b7199615542a980a916ca003c3458279069e04b4055971f2a1a2e14042c00700660212055d5610496544c03f80ab170d017600780050d160174063c34f088218942d286130b5655a4a718075302102160428c0680bb001435780a900060172054c0050b0e13ac043c00f006900660de814b11f9003e1e5800f0032169c2d4800514525edc00180070066301c6628063008a107c3578c7519d60a0c0b1927d037a4db45e081bf038a2f8c673963516ed003e007800707c6336c13c80190b4e16a40028a292f6e00cc6038cc518ae33ac0228281010b559463a405daa0e001c2d2896312f20f944a84019800a28a402e800502e213ac098801f23a627ac00c8c4b2eda2baa02ec00500ba126429a80030ca202142d3928b1301021640086cf0b2e25d202ec3cb00b902066368c430cbe31f202ec05d0f82186c00780051452001c1f18cdb0c4a0f040428075050a0204981830d2a065c3c043405d8f8209e430d800f000a28a429a80030c461a2431285a70ca20f04042826f050a27ac186872d00ba15fc36d8ca518f20d6c61f405d8b4e16a40028a292f6e2e14328800707c6336c29a80030066275440086cf00ba4d5c04381bd002207ec2cc894f24f9021e2d385a9000a5edc5c2800326da25045fc405d89aa169c2d480052f6e001c1f18cdb000619f42c981bd040201740828446810b16942d59822810315a42c5405d800e00cc1f18b3124fa5e6c0b18b8a801f1abc002c00f000a5954001800707c6188c341861300ba031ca028ef500f2536c597848905b90176b2a95cd001e0014001800707c6188c309810d091257e46708974806b1a2c1a8400f81020014b2a800f2b9a53d2007caef2b823d0c6704005acaa57340028683018e000c00383e306d90016002800f0d16281cb2a400f8d160014b2a80030b4a16ac01a8b6f08720204043911d05ce001c1f186230c26122400782af00ba300c6008bcb17fe02a404283d50dca465c3ba853715ba56b202ec2af05ce018c1ac92ab0e46551c02e821d03860f143684087806a001410f40358c4a1a2c00296550b4a184c2d5803505be447201ac0050d1659542d285ab223a0204002827907020174b2a80030c4a184c16d828d006a06dc0438bf304fe2fc2043d547025604b403782d70382021c959821d05ca0ab4390981d0dda30d46118c3682570a342d385ab0b5254a477a858707d602bc058810b037e00ac10e812b0e42477c5bf8703046106de13a8273188500d61578279001e0174b2a8003000e00cc01a8bf317e20dbc518875d05ca49ecc0e804317dd00d600780070066551cac683eb006a05a404580ab16fe0b5c02b97268103000c4ba4005acaa57341e58381069a0174001800707c6188c3098279036e0894244858709aa04b404082e7000a300460f8c6d17be313c37483fe8103000c40f8821037602045c3422587020e741a681b704f2003c02e8003000e00ccab6822505ae00fc93d875d0922003c0038033007e5c9caa3422587020d340db8279001e017400180070066207c93d875d044a12461b78bf2844b207c007822487d72ef42ca8bbe844b001c019822487031a2c1a8965507022cbcb2a868b0fb10e06577800707c6188c3098f2b2f810436a6d810d19c220821b6d61b05bb53d416e4359800e54bc0548bde85cf553459942dd800e16944b7896085af2d745b9859516e909e60318c0101da2fc2118cc352ace30e20ddc00f0006001c01986d5253a4aac66695b1169106de5c18c1304f2305202ecf2115c6300a02bc045007e2dc2007c007084e10a4666400380ba000cb05800f0006017434585a50b561abc1e7834f00ae) (q (ReplayFast.packedGroup 6 0x8ac0238325077a0124033882d00ca06f4115801d0036065c02384bb00d650d469a832506fe0f0428782fd0b2658dc2c888e10d5e3bd445b88050b9e1bc225dc06700ca06f411580470092007400d819711ed0dfe032806b0972019c41681bd04560134024837f0a56228c10988c1115a0dfc0de804d003a006c023804922f219dc27f813b1caa02fc0e581d11fb6231c0cb83b510ad0dfe1bf84bb260e019c03588b30aad12ee0de806700ca007400d804700920664115840e86ff06f447680650092011c207801b016a06f400e84bb27e20dfa503c1d11e0926fe12e835091531a9446f98051dea1a341a848a3809a012482a8f1b20c6228c454437f905a007400d81bd032e011c024850b030e17940d7837f296d26de8318e7b1dd126d602580470092239c4d4cef3038a37a24cfc0111391239e02580470092239a4cbc5891165260e416886f110a1824439497f8c8e51b24bcd1cb0d79239e78488d19c06072c7b948c7809a01248a68f5109fe4562452c8c709422322402c8e70942234201ec03d100a229217ec6a323110b8614d82db05c20bf4091497391be164a4b7c3c72965143e02680470092143a4b3c6492f0d0d0e08d8343032d258e54f820492c32fb4230424380422fb412140bd8bd602f24acc2a1053a1484aef49519b3235dc1748d6a902b194c05f88149297412c72881c51ead23969f292d511c90a0e13f82830cc525064cb810c927b3d4c0e58e4c926303c456b492f81260572495cf49037e40c2494cf871f7e06c40d98e871a8e4e349f5840e924b01cc3744287850e14649b64923872e51f247fc5e90a6a5eca273c5c106961d4427383da91fb05ac0f1938d2b8a052225dc06500d612ec47148fb885a059c36b48e99452474a46aca291d3d22ee2eb942e915f0d24230488f86be055c9f34853888649a2428c11503b24d22417c61b2d99208eacd85ab2ad919de4578de08ce3165488c460d84ea4ed2304c17f244a232c33886770f66592430686092e6d1db61d2869b11961eccb24860d0c121db445d482191ee0dfcb4a4259927e26244b4895b04b2260240fca292f651f263e486b081831bb436e8b3b0181206e8ef822f24465baa40cc65924351b4e7b1911306be43021f6cef905ea3c3a143c5ed256d087e14386d282470fb4091821e902f0e64b2f46fb8ad21bec352858e8f335ba43cc4815892a1e549d247f38d4a19f206bc4cb23b2490a04bd345012e035a177c6a50bed004e1ae81592a3e0bbc3ab87030dba004c5a147ef82b2579c1b547df9102226447c87cf0fab0cec0db47cf87262142369d411233d11d632486d2853b0a8414e446b88ea11ac24847c78f8e24bc57d894a8f8f2a2c49883a912450436509899f021a26a23e2d4c906a11a7635284cf0c49025e04b8490810f021caa741838d3a060a3e0d6bf07c90c261d9919886074b7c18483028007000c74e47a580063aa23cbc00311d1048e001812287db000c1f642c580060b123bcc00312e51dd600189668ed7000c3d24751800642a2390c00321991c260018e188dfb000c37e46f580061bd2047c003011d1bee00186fa8dd3000cb5246e5800634b2370c00328bd0b0e00182c28db7000cb8246d580065572368c0032e310c0e00183028d5b000cb96446580061192347c0032eb51a2e001875084bb000c12e46898006223a341c003167d19f600196ce8ca3000cbd1464d80065e92316c0032c39139e00184e68c4b000c9a342f780060bda311c0032b15186e00193ec8c27000ca10451f8006147a2fbc003294917b6001945c8b73000c3e245b18006518a2d5c003273d16a600194508b4f000c35645a580062d7a2cfc0030fe5148600192108a03000c8fa449b80061482248c0030c591186001868e883f0e9449f44098c8e193459143ffa75e274a068c151029e007c03980d0843b566c10e43eb87e6094a1f2c0230052116c5c043d5a98a2e8210ec21d06490e9e63d9664830f061c74d43a3800603cc525438792264d7c4a043819ed2418a1bac09328b10db61e283c11a1a364432f87ef1cf90b9e11f8d171a3e0f2c17340379da22d641e5803686b3197c60c42e78cbe00ea16ecc850782330216bc2892c550b4673782ad8362417213cc2790ed63e1c0e78e1684f31dac81f4277ad6656ca130c275114908c67408d9a844b0e8c4a5421f85a25a8210ec14f2dba05420ddc4991b1906de32a837482cb05dc429415f959e49ca02ec15700b9052eba7966c82575194b75410d837a23fa063c33b2f29006603d80188157059c0af40a98cb20982030c0611c9d021e30e8f8e810b47b41a8408182ca3252037c33d1b49018e346932080bb071ca004057806217da01ad6a72bc5006603e9438802b15a4907400f878e0e1a003c1e12719000e001800f000b019403584b88007001400383e32c36003c00188211032205c24d8cce800b0054007801d000a1a2ca2b9606802b003ca759654801f001400a960b001d0056002800f01fe5424b2a400f800a0f3c00a800f00061abca838984801f00141e7800f002a00140b98535041a001c1f186230d16184c2d38651006a13ac2c3834f26d61224b1991df15ae153c6178018806b003c01a40198e5a00449a689d4802b0054b2a80050c461a24c0d94d70456339caf58056802b00141e780052caa003c00383e30c36) (ReplayFast.packedGroup 6 0xaca052c217017a02944ad873b08be4c144b485890962161c8c34217842a02f44ad873b0ffe1fec400878b0f9a1ebc367843d042e162426586a50d722cdc4bd85d1293e1e6420185e90bf21fac4c045d18a6a5da44ba443da34225b210bc8010d9e08544ad8969237225d210ac0a512c902f60528965042e256c225873b042a25ec05e8980842b117c05285870962085c4ad8989042a1a94324873b0c6625d44c085a30d2e461c66885e912f2164429a84cb0f31085e4c482150d4a24344ad873b0896192440a892d0cb210f43ff91db127d08564c4890d12b61cec4b4844b260a1d5440a87ff1302174449640a592b61cec4c48975105220ac22586490c66085410b87910f2a1e3c3c487bd0fb60294233859b2ed25234bd88664842f20a4415844b0c92124c24a893f0c661a6c930897f12f21ffc40080df08461e6c367948d2f5e166a10ac8291056135422586490c661ad440a948d0cca24b42f48281127e1a6c93083b112f21ffc9e984310f2a085c10a8493276a100c3aa8977130112d625a84f8911b4cac90d8e3c9097009c20d473b88be25321eac18907a9114e4b384530fb50fce9aa825129160fcca4086c78c52223235ac7db0fca1fdc3c786cf24c911d61f7829c88a71ad4227847488a3114422986c684b7096c39d884a9167395c89f45a389421a5ca3344c18982168a44cc0af099d0e161c28898915b3dec0d58e929157186c81b48a9949a3ab23c3c3ab2f910ace319878724e20acc3a14047808e408a120c07d28520902366c4a10d9a534a452c4cb10ae161caf448a39b4640540728d5c91431654a6f489d885a10c48ba45a58c42186407a85a491331954be743438d72599caca9301098a118404d8005800a0d0a448c00512c1090e0028242911b00144ac488b800a2a5206bc00501ad0a76002829c8d3b001434e47c1800a1f021f2c00507c90f5600283d48877001421d42dd800a0b7206ec00501b922260028d9c910b00146b64881800a35ea426c0051099178600285e08ef300143bc4879800a25520afc00502bd068600281a08dff001437f4875800a33da439c0051221016e002805a865300141944561800a1582438c0052bbd021600280848c7b001431e486f800a542a432c0052701018e00280628f1b00143c6485d800a2d4a42dc0052b8d01be002806e90af00148ec4841800a32fa41fc005195920ee0028c9c906b0014642482d800a3202402c00518e114c600285308fbf001461d47d5800a30923e7c005182d1b4e0028c0e8cef00145f64671800a55aa304c00517ad14ae0028bce8a1f001459e44cf800a2f32245c00525010fb60028bae86ff00142674307800a2eaa17ec005175101fe0028b9e80d700145c94069800a2e32033c005171101960028b80805700140154051800a01fa026c04d156a3a2a026cd111e21012e1188b9506ba3892024d0f321d9011e3389112807b45642ca9152803b0014277812d12690056691943c802716142cf8586800b007401e899f00a221c402888f1002a001401e804d0096011c02484a10cee430472c91732226004c409888509fe4972028c8b711e20054002804b00921284369401580a2005418383c703be4e12028c307002a0edc1838015003a5d140c8858a80370e5c1e84015905a0bf400a87df10c90056416806500360bf48f08307003a00f44cf800500ce012c023804900d201ac1dc805110820c2c1e783cb2e8a0054b09848b07da0b5443c42fd860e011c17e839d12710bf617e88f910ca22043ea889885fb0c1c28781f7073e23e417e88f10c8e20b400e803d133e0014032801b06fe02d44508beb27a50dfe00e803d133e49fc45b84a106fd143e00e803d133e00140258049110223c445b84bb89423cda1f6c82d0f9e2262183c03d107d007646f8ef52c0a007202ac3c1047d007641688df1dea0fb4002803d003a006c02a883b1392238c0cb858311c2005c41a84a11a39015646f83ed105a007400d80470092265c0cf8201073e0c1c02a88f5119218244484307905a22e44448609115501561cf801d003620b40cf8ef5000a0154183817f114a0f0468e4307913a22344378bdb1115015602a889d111a41244454055803a006c416819f1dea001402a88cf10e622945d991b680ab0c1c57888dd00aa21d2183c01d003620b40cf8ef5000a260c250860906762ecc18388be87db019c416806504560fb40ef849f0b1207ac01e804b008e01241e788df0616160c3da8ddf10ba05fc42d43ed9166019c032806900d60fb4907839711510fb6033806512de08aa1bfc8bd2622231217ec82d11f2226430488cc807b019c03281bd0456011c024803d000a238c29583c5064900f6032806b097201ac033806500d200f4c1c82fd037a0dfc00e88e3108e5aca01ec067105a01940de822b003a011c0248cbb000a238c295850f064a384469a8421078212ec11f8db704e64fc4648803d06be34841f6452b86fe06f42b492d685fb019c00e882d00ca06f4115801b032e011c024832506fe0f0417e80b5047e25cc09842fd803a06f400d819700ce0194115804700920c941e082fd0977019c4168065037a08ac023804911ce26d40d382f485fb019c4168065037a08ac0238049003a006c0cb832506fe12ec1e082fd047e04c42c088df0b1d0bf600e81bd0036065c024806700ca)))) (q (q (ReplayFast.packedGroup 6 0x36bc9f58d98824f043c6a18197012633ea073c9c901b6043c695959f108e36ba06dc2c127d6366a06ac0b3271a00fc4e4897501aa036c0739593207e00b4108820f058245648848137024e09fc13a90df217a0be4b164137885a36848a941278082125491440e7a2ba036e01f938d01660354020802d021e2d8c4e489750aea049c09a81370e52406c0ac815b2076036c07395d324f604ec3ae836881cf09ec1a68fee81b7036c0738e0b2c6a40e20adcf550d16503c2a58e990b4e0d3491685c914ed04de09a809f005a043c108820f0e6258d49de884f22a215ccb4081371eaa503c2d384d5069a451c37b8e7304fa41ea09bd1070422455c216834d2aca09ec83d4135813e1802093c10f0ad23a8c37d8ef081ab25d478881b31e7e3d3c7a88ea30df502ce9c6803f2ca2209c56b8d0f01b203fc06a802d01663d44884815921be09fc8a9804106de1d743af95e111f64564a07914881ab13546958d6f1afa3654020815904fe0dbc3ae87612bc21e146c9854709da365a059c03f271a02cc352858f0ad23d3c01f80b30d4a163c2b486a30d022b5c07f8d0f1392454406a8127026a04dc53740d5a1ba035413f827320ea477c84e4127807e02cc352858f0ad22b5c06c8d0f16c643740209107005a19fc340836f0eba1d7c8ce88fb085e1c84355915a81ab08e415b834f073a27e2059cd0f104e59445b1877903364bf42cf857306922a944829128807f27240c080d5007e02cc77d8041024e209c56b8d0f1a7e036407f80f11f3e00b472281791332056c216816109f6574c13f8faa82c32724093859302c105e656b80f124ce1a244e54127816627240bc93eb128a049c2c9417981aa39fc01f817912e902ce01f89c903020ca201fc0d5139206044ba8f7b0422083c0d4938d1cfe217c4ed863d005e4fac6bc8df104f200fc0938877043a053c0a882210b1a120403c8073004a007c7e182c50166136421492231f3e36e494e41a992ea27247bd821103020c9477d93eb1a7e217c01681b31f6a3f2c6e982cd03521074ae886890eee10b417942cd84f60d347c541a98082559206ac9c912ea0b340d4885f271a174480d89c9030206a44ba82cd10be4e3419285d11aa640f41d187290a4a39e4328802d1e22010425b817b02b21a5c7f7827b079248ac3b78afd1392035419243c993920c9491887f105f20f221d1c0e501ce402481c84b125be11e41d1469792ea0d3442f465192ea0d2442f45d1837e06946954525835a069c6a944b792ea0b340d4885f00e627249c6832501e605840c083c30b250f266b38a5a87871a9430982ef06920f420d4c2cd139206040d4832982d619420d4d267139225d419480f115ae08ac61981532ba2279c1e180410352344c6be8d97005e06ac21682fb079235bc13f80ed092a27b20d4c041005a06b40d480e705f63b5c75d83c9085a3ac4961827f092b04ecae943c39cda06a46954329939225d419481ad079a38ea194cd891a550b364e4897502f64fac166832926ce499c07b867102d6251409383c32d0a38ec54d8a5b035604ec73643c3879a0ca64e493eb059a25d413c83250c7a049cba7814f02a235e4039801f23ce0d4a166d38d104e0c920c0c6bb0d7206020e1d36724ce05acaed934882f334fc0da937e82c34e341938ad701e22512093c9c909f625d419483250a26148c1108495024e17440b081c3041e07245ad8dbb1bea06c42118dfb16d615143d4875f02f20bbc1a384bf30c2379a0bccaf10b0e13642408df282c30c9428982210a4613ec4d7816102f22bc426c8bb7096e161c61587a109021bb48228f7d1c1a523c8214179935e0b9419285130442147429284fb09aa23ccaab853d294e1ea43d085850ebe1bb42cf93f3097e61840bc943107a105e616683471bae3dc41e18e00824f25d4194849513920c94289822109f6276c34b89af0e523dec0b0854502f21e8c37c86b509aa049a35acaf10b0e136424090348d2f27244ba8697034607046e1469792ea27241078211065218f46bc89db092a0c9428982210a4613ec73f8df11f8a00bc01f84232ba61a5c5ec82ef068e3eac13d8f8a8d2f2bc42c384d909023f0a31ec8ad034e06c473f45d1887a272225fc803038607246f644b78a7a2d3c2a284d50852108c2c38c2b0902458a24ac32912ea08fc42f83cb00361c6221ec43d07620eb4524443d943a0ecc53e4329879a499c9b389c906522bc421e89cb0b06161c2658567092a03dc338885b09025a143f08999096e1c64be59120892b27244e585830996161c352926726ce25d424a822b18661f8425b82fb0e3252ec1c5974b071226b4b7495090b6d12de3528625120a0d441ab82452be25ecc1a0882d1836180a24ac9c91396160c26585870d4a499c9b3897500e603fc07e8705092a11fc25b8625120a02f48d38773148d12de4e482fb0e320e2c9378a51162a29241d88a1c892b25d4244863d0c7e241438c82fa887b0ca44e48975165205ac07b843d2ffe290458981cf1a8a06d4742443d8b061ae43284329aaae0ca40b58eb70ca10ca62a586a51c7a5eccb1b939a830306045ec42b38b6e58c214dc6a50986189210bd41128f90856323864915d902f6194829b0c7e575c16d80b104960142052c989017a06f44ad873b042a029421e896d0f62112c3248795092a1e6c25f84b70cde) (ReplayFast.packedGroup 6 0xaa236c47d08d91cbea628ae48e5721044b1472985fa604a01ec03d207d1c962c486b31292262449f83a50d36261491e87fb23521ca40bb87250b92494c4968391123e0ee419587812bfa0f42394d49701491c964c48949230624fa385c30707a11c1e0878d4316cd1bfeb28810f26ba57d4add808d03be4d0cb1346f9a2523d1c0e88e408def0104a57452b8a56189237ad2e107f218ec93690cb0919107e18e896d0dce107c50289750dee243448e863112421be448b84a10a961a9435886f50bd2295448a46f98dee41ac4b646f7883e247420f896d12420c7448b84572bd2246498287ff0f361f3493f8191122a4c1c0fa818b031e3c4c4ba86e7140a05dc31897c52f22259c48d85e9062e1a8c2cf8339070a24b4a2d89770152533437f932d264a0b3220fc96d063a261420f86f70df249fc35c833d0326065437a82ef0d56016c37f83c729891be64c4893f2ece252237bd27f02ee1bdc37c983d0c0249843ff87fb0f9a46a4383859f27c64ee492947078d4a1a8c4b489810bd6468c4ad46f9a8de0cf42cf86950d46262448687d70ffe1d1449f898126320ec43e9892c8def0c74373897a883f26141cb839112da49fc0bb841f1311156e177834911e5107e4a485c9127d0df6709900a863b2624150c58112da0a8418e896885430a8414d8948863b4c8c4ad42a18b0225b448f82a1083e1f8c3fd91a92c9e24fa150c93f06e216044b6891f052e1a6c19d83a50f5a1ffc3fd91a906fa256c32997110ab6163206ec8db0c7e4cf418e82a1053a04b406e431d8c7e4cf416d82df049602bc0588067107d0c6e18d831d24f51bd619e859e8dcf115c43c8555262502964a980a5130900fe38c803e8d6b1c1c7854697ab5607dc9804651a17a437c1758e4a8c7b13441f0443d939210f405945fd8bfa38da300c2c5127d0e8e0e683a289471adc25142438052090a2e8c1bf0e5d17261d291b68b4f2fac4e345a58c7a35e22c6c0e313090e6eae5868280df0e6c0374575837a25022a6c1bf111d151e142881a8a7b153449d45258d16189228fc4552909108e211889c8a2b18a42d244b783da5ee224ac6870f2d006603b801880c303ac030446d81f62bd2194c6f52ae10c1680c8f0f06be3fea166c5530aaa0142162d7d314b908b6428822c84f73974292425ba6964704a5d8004845b0e241a2934883f744ac76d81b51b3507e635c85b10875079e1ab84a70dce094419b410d9fd604320abceeb1315050e5028393154d038e5558393141901760038be500ba1b7c5bc805d1812070435c86290c3a1aec1e083cb19460c4462c82ed131e05fc4c8405d8d762de4314861d078e0f3c1e68ca318b20c4464981cf05da0dcc4c74007800e55b41ce8045808a001c02e80e322ba001c022805d01c6050c7f240e383d2038a0a1c007008a01740a180e303d23dac1e7832881c7038cab64143aada55d4071c90f2a2101769f58006808b001c9f581e703fe07e4bac4007800e01147c282cd00ba56bc7d88163069a3e3413d83491a8a038c0de8be502ae0da43ae875b0e4a088c1e08fcb1fca07ec7818143283214e47f1868b11aa169c7ea842b1fcd055e02295af000e0b347d8815707823f2a0abc35d1e063b747f2404580ba07a4022414382b2050c385875f23e20da4a8f8fa5058a151c7cc405d859a24c400382cd271a3c0c6a28f852b5e0d347c68fb102ae08b453c82b700ba3f2c18291e8845b0be49184157800e0b34ad78fb1069a3e346a28be5271a3e642368fe30dea08b4781835f04f63e140718157008206747ef825b0842109c7ec8fd50a2a4cb2236cf031f320d7c13d8d451f0a038c0ab804108da3f7c96f82e5292511b6116827b085a096e12d8a7f05ca48c47d242c584f60d347c640459fca001e003804519bd058693b853c808b0f1c003c007079a0b34003846d06920d34a9484d5169a0b1424a96a9006205846de84b702ce532427d851f20a60f2c02284231afe4ed20b0d52902c2532225bc1a508da0b349c681fb1b690b1616296a888db001c1e6846d1b920f2c53c83e72d510b1613d834d0929001e16695af000e12dc162854785f2087a25bc2cd096e001c2a383cf058b38fc17982c5035a57fc89445258a4a42ea2a3c3cd096d149672e8f4f06be441a25bc4b72d5214941ad8dc88a4b149425b82cd2b5e0d3424a96a904f60d245a6854708da54a42ba81611b7a059c1b487570eb21b743958ad127ae0f2c53c82b712a115d6a6482cc8a8f06f408595a68a4b0b34ad796a9069a125413d938d1b4e11b41d182cd1b320694498903c896f3a9c80044959fea06946b1446d9a62069478c446b86ba1fba1f5c67f0986184a179c2f31a610f2622292688747042ca264329a1ea0f9c88d42f3835a3d1a166c301059a0f34589967b035a346a166ce851a8a048404f81b516260f3418042c59a6235dc6a28d9907ce360a13ec27f10c10886acd956d0c7e11b417b9510843b01a4b79421186820d3a107c16710c106a69f9943509e106065e18c7716f231642da8c3c82f331442ca8c5482c314642fb4137a88211aa093c28d0b825864a0a40e780520faa06dd349003e009c9c6887081ab0a3c24540b3807e2724087938d0166035406d80e71aa6211c81e40e7807e4e3405980d51392039c0e28127026e056e352888a826f272406d858f0ad2)) (q (ReplayFast.packedGroup 6 0x12422b8c583294e16121d3c58900b50e3e4958fbe868b008401283a6854f0a9c04e42a98ae2215a0afcd5d1a6606fc6a3407f80fe0aa40af838f08b611741a2802a901f3a4476685951d952036af188ab2a91202e35c861b032e15a44974803a6120822217d0270b2a4492212c42f086210923f8cebf0ad22c1a3f6c279037a4fac193938d047e0f4407992891356007c1128149256e01ec01f94cf007916be9f585af2a9d1f8e73881ab1e0505c60b781708fa705cc1e447d1926e47823e2c7d1262e0c9a3dfce390fce0e020e2c1c510f91e6670a87b103361e643988821036206cc6e393b71a011e669c687988f63385447b8dfb271a2b0a02ecb6300b91eb6afe80068f53001c47b416182ce09fc0b047999092338a01cc03914ad1e5e62d8fb881431e5c050874a8f2f356c6d8859525c5039607295e2889b11349304785a582180c12596248ad715ac42b47618b4a5f34768474982da1b82251c4bd0d22128a373c5810dcd1ce625085de8e670e94b2791ab0f7d194634c897e8af30bbc2c74541804a007c30d8064848f091ca2245078fce141a287c3b507321e021bfc02b06fe4bd226fccf90cbe31fa25fc44301fe014223dce590b2a397a20bc18f11210fa6174865087171ed413d8a1682cb05944a28a071bf90dc640184bf1f56070471842dba6be1802163c2c905163d6a148c2c91d69093e275868b0af20502121c5950cbe4642120c585063a160a024c049202908ce1f8821c83c70ec41d58a5883c35eacc0941d9878e00fa072c23f08f63472060c0e500e30ae42ae40159f9e3f1c32f8f9e801f00641e78227045206f427d83cd078e1a940f08015145a01c43578881001e030412083e90486078c2c1832d0996062c392818f03b650142998c1b285207648ef823283b328ec629858d058e197c0ec42418d4a18fc120824b05210906142824123ed030603882291102006400a8a2d03c21a941e683cf044e03041428243046618fc16d82418c520dc2119c015078e08a400c83e900e2153c3578a2d03c21a941e68227046632f42a0858314060dc2119c019002a28b41e6802728920d5a007c22900e2220400c8015145a078435283c7079a003c1ea853107d2133422a85830a6650a424340c18d4a0f1c1e6850f0bfa00541e38229003201c444086af079e0a4412583e9049e28b40f0830b2dca076c1fd824080e300543528019044e08a42969473110a2c6200ac1e108be1a941e384fb00320f3c1138229037a16240ef81e9002a160c26a854b1c7a1ac48f58b7f087222141378289082a486c185802300520f4c34e85fd0616391c51d80c100e23eac3cc892c8183059c1b787590ec21ccc3c287390a8610b48a2401583be07841e383cd045208ccb0580c1002a0e2a060c1bd079e00641e3823304522204113841703d21a941e680c1050a0d3c34383718c260d5a119c1e903be078435283c7079a00641e78227045206f43589509046600541b842338d62221406087c9120e08cc24744178d4a152c44681e5910a1ac20f0c01903c216142c385891459078635283c7111613ec00c83cf037a078c25881e11372137c1d28b0a83c70f1c27d8019079e06f48838f4f21ba056413f836f0eae1c0c20b87ed1f963b640ef8a2d2ca107868a88f6121d61d6c88841d99e6e180451740c18616373413d92a280331e5c0f081e3079e00643a481d903ca0f34185849f05d228ac49681bd018209ce35280d681830ba406083a5147e05fc7cd835b1f65030650d817f1bfa3e6c7d38fbf04e603023d1c61d2ead1e3e412857e8e930f34113878f0f21030606f80c107261d24138478f83c2078c1e7801903b21e3c0f286a51f9a127c06b830b0ca21e66515817f14791a9e1f293e108ba00aa00cc3cd0f2e0064353948080331e5c1e681e50f3254a41a883570d1a00623ccc797028e079411382290f450066142941123be213400c975c8f1f0f340f181e103b207941e7878f0f321ea4a64843a8f53490c265862b0c3e215c188941129011e663c783cd03c607840ec81e5079e089c11481bd0f2e051c352879905ca1e8c2c195291c923f2c8838ed921ba44a406f880d1a091e8e35287cb088e1e861448b7e8f3350449a08357088e54a23cbc3cd044e1e4624a87c48f1f078c0f081e5079e0c2c328892c8f133f2c6cc81ad225112be03e8075101e0142182ce71038a371a174c4af1c460ba471740e781ce58ea006c3050019061e0c381b1036a35720b8c17100b5089648982248ef319ec177805a8ee7152c35288f3271a38f23b7c6250f8222423adc27f10151c4635886a32c5518463088fe8872b4fac1854371878e0e2a007c29f067a003a122c6a323bd066614f95d705b20dc415793432c0a09141db938d17f61d6c05181990d521a94846805b0b0e135427784b128f234dc3b780090ee62c1c023836f0eb21d74388927b072a00cc01682131aa91dce69b947901461dcc93d929d0eba0dbc88c47739ae2234a3b7cd3728f24234051890d13922c1c023836f0eba1dbc93d8043008253b44198f171e4d1dbe6b8883687d7028c0848c9b036636046ba8d2f19fe37dc6b44199ad66043c19e86bb0c4a004c0cc805b139222a41f5475b867a1aec39dc6ab137d11f613f8275212d09169af9410833309140cc8093009d09162628835032647142c39667048a) (q (ReplayFast.packedGroup 6 0x7044eb9323138907064e489bb0942192498384b119ae334c4eb89b12e5e18cc22587550ffe183c4e887950f3647942498661132a100c4d041bf838223440df89a883833c2477981c11b9d0bd66a882f51bdd10de34782c3033107e60fc95950ad64f82211c5a10cad107e8108e951e310f5e27386b080db01b44b44387934a419a1b3c7f312d10ad67648fb7034640a212cc989121a096449f8975129201b44b493ab06ce1ffc400858d0f361b3c56082b486cf4eac3fd91a92c9e247a12cc25913090d963ed87f7258e24fa12cc2592e660aec036896912ea26244a4890d0f0e200436787ff0f360ad215dc63112f50ad622c895a84b30e741de8949125a0a644c4890d0f0e1ffc3a2838704b2036c1e8831726f6256a12cc3bd125a01b44b4897513122524486878710021b3c1ce86a504b219f419c838502ee0a041e8820d139a166a140c3cf1dd909664a4892d05320ef44c4890d0f0e1ffc3a283870336096418b83cf2c2202ec192425983360ef44c4890d070e0e741e893c50b222512036c98900da0e7449f8949130a4b1c40086cf0ffa1d4c3ff879b0f9a0e9419d882b10521a6427d80a512b609644bd86312f8a260435182a112ca25d42428967094217a414085f10d6214d42a985550b3a02f4074892d2aca460cac68364854316842514259ae66171c12c423b8c7e4cf444c802a830b00ac096887082b325f44bc406d9292247c14b897500da20a44158989130a1a643238ac12e5e1ffc3fe879b0ea61e7c49f833b074a5d9c3fc8177011224b40ac890d26e604ec94296c112ca0d9412a927f030a254c4c0948d2f0a173c190850682b326244a48297130a191c3fc81772e5e0e94bb3833b0ffa1adc0ac8981270e130425e896d084625920acd72f0ffe1e6c044892d07720e443fe879f0ea6191c34c882b10521a8c054818504aa48bc1b3828302b20dbc3ae823b0bd225dc3588403086e474442689650bc20f4211dc5dd0bbe0c84a5841858cb21a8c99c85e312f617a415a40898632259c4ad406d80da252448f8989130a25ec3238ac12e5e1a443ff87fb12ca1ebc8d4893f074a02240c2841f014906163cd87450e8219a414b928d0e864ae448683b9125a0c64be3883d27f616cc15d40899292247c14b866d131201b44bd869112ca261456086b70cd2191cb9787ff0c1e20a44158655127e5d9c1c886670cd6022449f84fb030a0a84052418584f603f4a6486af09f902264a483a501125cbc3fe879f0ea61ffc3cd891f1582191c12a9205245e4a141b382832536042c1b787570e1e06142ac8451048208ec83d406d9292247c14b8989130a191c32a897513122614b978ac112921adc334891f052e191c3ff860f2e5e1ff43cf8ac10cce19ac03685050a1214d44808981080a256a036d72f0ffe1f3441485ad0cd613ec1eb86930e4601b429a853b0a7213fc48089810baa1facc26832109565a6a036d72f10021b3c3fe879f0b32165c3ce84ab00d90f5e085972f10021b3c3fe879f0efe199c335930d0a6e4744988859907ae12ac254879d00da56e4391932909b919563fc893e890b128424244e3a71625ea242c5df1eba18c44c085c712f5096612c892c88b35da447f9790884b02c40284423a4fe029209ad0d1026a58bc6c343d985320ea432a86be87470d0419f867707b221921c5cd59084a108c8c24343a1d23cc427f90f085474c6498b40ff868225c207ed4c906a21e440b696e880af3dac9b1918c808b015c02282290b25015e02280f701fe474c27584e30d5e1aac07e8229079a0d0c372911b2326461c89f8fe51b6a43d432f86e2808b2b5c0228975079e0f1cb0580570d761ae400581410545015e23284eb008a582c56b8019079e0f1c74f86ab0d5e097436a93b922a2451c7a790dd220e41ec8af80ed0082056432f8056854707a43d187c71945093eac9824e808b0f1c05a9715008902d6275838b028101161e68e9f079e011405a834b05465f44313873a8547123c8f08459090a185439d40b582de0f341e780451d3e123c37f9685296a2b5c00c80110a6a083410891cd289202bc2a9805104de1abc05a8c31307a0b1434d934d0fad02d607191291e8e43fc1d18fbc808b0114add80b5003e318427580210ac2566c56b8019078e08be2c5820a808b0f1c6198045071613ac3d683cd1d3e01141c5868b09d657ac22d95a1025a187c151845d0056215c00c81bd2b12520411788779e3e09ec3da8a1e87171ae42324045879a00640de816f07161614a02944926a601140888445086e0d3c2a3818108c90e2e1e684eb0716076c022438b8b165624345838b0fa71aac312438b879a004400c800b041604b427584ed0efa067c43b8019041602643be8b352b42601c1c594cd26ca0c2c2af94c124421abc43c438b8032082c3be95a107161f4cbf9947728221a0498a887995a64bb40a148778652583c34097f32b42211a3d5c9e913fa27bc3b68a1088131a5494887f70f5617f401c84090e8d00e6582803915d9211ec03838a8ef31a043558778906f06f4118938d0581074669981d11a0520ce0cd8ef1021e5812412c41127dd2086555833b15050736499894312ba460c49640159c8a1c1432f8015104237fc0e68de2904307440e78f06802b1c14722865f127a005240dc33f00d2161240ac5830b0a1324263863f053a) (ReplayFast.packedGroup 6 0x55c110829b00da252426180a5063a25d42a597b309e217a41fa94cf1d7e1634c278ac106ca0854331429b82ae0a6c0ab83c507aa0a9426387d2854b073411083cf0482016a110c47702ae0ccc19a82cd00da5ecc352872509860cac1e287c712ea0f3ca68900d0b0a088428f942b1c7a221caf8814709ae00aa110c53d16fd07361e28531078a06241e781cc82af0f141e781570b061c940368189039b475cb7681912aaa0a9410093350299055e0ab806d26b60f140c481312ce611dc99a415792ea07340ab83c50d4a06f4110807b0d4a0f141e7888b1292533c75f900d0f8e0cac16d83a5309d0886a94861302622f0c6518c77020a11aa0e6c157028a0f141e788092f6618248064157878a0f3c2a8854f060e0284145885d25621e0c5d38177280a581440488430399048ea3e83572a520d3c34394810d060844098807b00f201cc0a980a10b06161c11087cf0b260d3c1ab9529042204c434394810d0602842c385830f9e51f403d807900e6054c1108123299e1a3442b83c50a5e00fcb74825f091216dc31f91fd02ae0cdc4a3806284bf149c480921a824701ec34686870246120c24085cb0b265ba46a587e084430d3ca40868d10ae1a1c1e283cf0402035c0368011299e5554b74815702460bfca884157869e0cfca118687079e353c64894bd1ace0dac19b86010eae0bdc64686dd23fa16542e68f0f1fda097c7fd40a186ae0844098807b069e1a1ca4086832a520f14a3e83cf01360284ad793b912ea533c80640a1879e0f146d380a1040224344e494cf078a0f3c75f900d02ae0cac08640a18d0e001c11093b9201a25d204dc6870d060cfca9483c5079e026c6a1840b074e1caa04dc1310d0e1a0c3469529078a0f3c04d833f0e560e9c0cf877d03ea06f40bb807300f61a3419c86872dd2016c3f0886923d6105413d96031202175c3568641055e0bb44a4898912ea0e1405042ed9616584a04dc13100e601ec3419529078a0f3c0cb83750136096402d87e1299e121cb098731093908ae0f493c4830712840c186052345073e21a94ce81bf499c9b383cd01be05aca94822b0ce203c41e383f722ba22cc7308fe5039e243206fc3c7079a0fdc1fd83cd07ee001c6e880df0f1238fc08582f31e05042e23581050216041ca248e8481bf001c6e883cf104e03dc6fc9685035644fc00387e31dd610cc6fd8e851f4a037c176918e8867042c23541aba2523b640d58fca87f7242c486429d853a575a1fbc0590d1a1a1433f85b106a1054602c81bd0b06134c1fd83c102a20c9a04bd3eb071e001411f409587820c9a002d38d072224c400283f7012a0c9c2198097270a055a219c327072203cc4d58157065648c204ac3c5000a0e441fb84330129025e9f593712a9e57542d5863f012d0256002893127d60e441fb80952baa4dc426e409592624fac1c883f7000a025426ec90502ae084c8674095a7d64dc4aa784d70b56575c31f8515012a0074032858288674fac41a833d0b0616141c684ef0c320c0c2db43f792620e441fb930f07a10fde1fb985688132724580813b14f50fde1c88093021e065c1c19318800b24c41c893eb2b5e492c049810f000a00ac0cb872f07220fda067d671019d0fde98c985687bf34cc0d98f1a8793010c02094ed036634920d0c1a12bee1dba1d4cc0d17d206945a843a190aa0e8443683a911050e8642a83af0742226a1ddc1bd064a4bf4398428587222a0c1cb839d141a1ccc555420b873a28420fcc6e70b15074629a9246836b019c0e8806c80cf019c0da81f9041607a402286ab0d5e0f342c582a906a212f434689eb26a60fdc9728084841707e40da8019008a08a41e3806702e6082c14280cd079a0d44438868d08aa4b942ab80510a3e02a4a9f4285878e5814a8885fd1c5907e602281b5045200641e38285037a077c0ed83cf061658141e783de83d709ec3da8a2083bb07741df81eb0875019e03381b5045255a400c81bd008a0f3c1e3828503f20b342c383c910ed07e60da80451c0a27ac03e8067045255a400c83cf03f213842c283bb03d2076c07f86a687770f3c02281b50032019cb0281bd07760f7e2fe880687770f3c02281b500220064114956900ce01f44f58e0503f2161435c84e909c228649e4960502e614d410681df0ace03fc1ef809d10de54fc44486a30776190c36885990f721fdc21985fd0d850f7e1e78045036a0064114956900ce01f44f58e0503f2161435c84e1143205cc0da82290c4222240da81df2792019c1149569008a58140088535041a0eec1ef85990f721fdc2048433937260f461344098e5a27521efc20d08121b420fcc3df0f5a211c0ef858b098a03fc2b04067836a08a400c8045079e0ee4142830b03d2566c0ed80cd07920b34702806701fe1e3c0fc43c98b0e1eb2142c17307920eec2a3828519c90eee1e68356836b164c0da41f98b0a4a7a0dac1b503a30114b0241b583f232c40b9822b01e24b449e580f7008a0eec0e083cf078e1abc1e691432db25bbc0da81d0877701141e383cd0e0207ea0fcd3cb02e608ac07b80f125a201141e783c703f24a7c1dd92db1c5a13a42c282ed086613720fcc3cd0d5607e226ec5751319130601180690c7a160caf644bda4fe077c98344a39baa3c8c1758f2c890b18c44eb89bb0e722722228d769137507062c989c11376))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc0a991eb0b6d059e45988db2ca104662c28e6a806b4e1499d8099072e06241ea94c529324d0c00d933502ce2a1ca6380f302320724afc805b006a155c3bc8524839318ac30c8397300208cca5c858309de46f20e3ceb31b6106ee8948f470df2071cafe902e81cf00a4073417d872e06620b3c3970535056e35c854082af133441240ff899203fa0a9c4c70a3d018622d863c80bf017c030413b878e0db209cc0331415021e3468086825322bc552411f88da590a075c54b2f65031e00786a50fe60f4404d88a4817746b412483f90c761c2410e8713068213242f6811e814f46b412492e1051a0fe431d80a728d213e4264844500d249b424680fb12ae0142053d1ad049204b403486f480ff13ec8d692e1051a0fe426a854b2aae2b6c097834d00a2318c6418c8b185a036401981670852010c306406b964e029c4c2806b00fe056c555407f80fe2c3c3b68a82814f261403f8b0f150602ec1db80a7155502ee4c28a8300fe2c5c58789d302fa084c05d8aab076a294c593869b03aa2ba205dc98500fe2c3c54180a78eda2c9a04fc4af097d01fe03580eb15d22c5c5938653013e274c54191db0ffe1e5403f80a7076205dc3fd91a915564dbc9298a0d2306294c063829301762b1ca4d84030f1615a43b9973315ee4b7458f40bb86560e4431f82df0e0e5afc0468870814f2c9c574809f13a62a0c34d807f02ee2c5c4c2821303aa04a203fc06b01d62ba458b8b27013e274c05383ff00fe5824418844915ba2a0c34d8309076a294a053caab15d22c5c04f89d3150602ec0538a5281772c9c03580eb15d2194c04f89d31506476c40086cf0ff646a43ff879515560eac58b813924a64dbc0638a0d07220a4c19580bb0f0204ec58b8ac7130a084c8e1413b87221a9426586b91c0e115c2d591ef2be218fcaeb82e1090202c4448824b1102048c39f40bb95d202ec9f592ef2bae2b1a09cc09f13a6055c55540eb964e027c4e9806b09962ba43298a830d360ec48ed8b170ffe1ff43ca875301d615fc315861f08ae429c5638add1fc24bbc9ba91530176072c52983c5076a0c3c410978e81d72c9c5748653013e274c54191db0ff646a41d8817701d6294c09c8aab24a64dbc506806b0d4a0e4404f84cb0d721f0442b876f0c364a0c046832b2e6608ec55291b30b0d04e60758129a6be294a075c177162e2c9c04f8a830d362ba44e9815303a9029e3b28984813f01ac5418b2729322ab434d8aab104209cc0bb892714a62ba432987470ff646a4929936f141a0e44007977880d72a0c593809f00d6274c58180a7161e03ac52983af11961ecc094849e81d74d7c04f40a7813e01aca4c89d2813f01ac4e98b030d422aac59383a5014e2c5c4c28ae9158e399458797650ca62b7422586c50ffe02ec3c5879523921fd42498a0d1646100c2e386a3163e136c31b867515ee118c2338a53098a167c1f1809f0bce215c1a083e100562014af740a780d6274c0088b271606117c55583a5104201ac4e980a715ee03ac3518139164e3c4c93f8581097a167c071828507a103ae5818aab10422c9c1d2845f014e2bdc03589d3164603ac5878f130b022ba44d98405229503ae55583a5104203aa09ccb0f01d7158c4c240a78d420e9436088010d9e1ff43cf87530ffe1f3447588ef0a6e0a8492f91d1269e165c58f8139080603ac21093371646029c25685d304ae0d8a05fc09b07a101ae593813b160602fc0358a5282772c0c35080bf14a64e9c3fd91a907622aac4108157246d02fe581935f155620844c2817b017e0ec40e9871f0e36182cb30406b82760e5c035413b961e2c0c4c2817d2bf6261405fc213162d01ae0de80bf02ee01ac1ff8834817f1a849d388010e3a0ec409d80bf03ad055e0bd8984817f02fc57441538426261209ad0311c86072489541238c42592c35884390f09040605283d081c70f2c05286870d02186c04d833d033e0264b66868d079e55241a5812f297a038c08094292e2a20fa071c3cb014a0f3caa483c5062e123c1fa84ed060e038606b8ebf144e04d206bc5fd2ee9026e3468457067e026c2c0927f031e20141d181cf02ad026e34683cb014a0cfc0e6845f0d020f141e7809b236a035c091801105160d2c38a85a5047e03945be981301f24f0c24084832ada2b6c9c985f924aa01443e886af02a606ec07080e3058a60f425083a5152d038640787971a2a2dac15a84d90346038443082751ff5026e1e580a50682073434083cf054a15a40f3809b065600d2152c68d078a0cfc402834108ae0f3c2bb82db2a5204c4b0a80730796255c152423380ee01cc08082330e510b6e1e580a506ae257c1e583cf0bc9079e1e580a5039a1a041e785890ad20e9c04d91d303ce5522152c0a5054a1a34340868700460a6c1e7832f0656531c16d877d0b0608fc43284eb025e2dfc35842db8b02008c19594c7065e01a405283c5079e0b6c10e981327b6048ca9493f12b82200c29682f900221fc401e8047058a01341ae81b31a650b6e2c0832b065e0f141e7847f07e20bdc9ed952910050a9601182a50656531c1a7823330250a9601180d311ae0cdc14d83c5079e0a942c188032a520d42152c63f004601a41e283cf10ca0fbc2c084890efa0b1c103820106aa05a4291814c85370f14b398477067a235c19b4157af3e57b2052c3cf062e) (ReplayFast.packedGroup 6 0x581205dc09501760f341e3822c8177025404b80df02d6070c9b392670ce20f3c9c680a9029e05240128117295209a405d830b07d224b42ba8e2c81770efc47e409781a21a1405d80ff012e037a07fc0a9080e02a435d80d127d60ea45f496c1129102ee35d80d10016270c5f4405d8b0a017204bd2d1192e04bc27a80ff09e5025604a815101a2025c05d92d1192e04bc1a8926b07ba03fe23985848177025c04a83cf26ce05440cc80ff01a202a41e3816501e224c49f58c3306a21a0493583dd0b0a0fbc05d823b27b5025e1e6809582a203fc06880a9049207341e28095078202a420793eb26b2092404b863f26e2553c18182a0812b02a420781990cf61a1404a815f001633f4299806d0426303204ac0950151057e0cc80d1015225d44e18928812f02a420793eb02be0e3c04b82b9123d0a862448475092107362c2967483330664516815083331aec06880a9039a49bc15083c50546103c9f5809703320904b3a42a3839a49bc1e382a181521fb40b282a12fed07361e083cd0491054606880a901be160cb3a40d181a20b740a840d181a215fc2658b6082a303449f080df0152103c2bf84cb0af61ae40368151012d034615186b901520b74152806d01a2092420783c1012d034615282a30152052c06881cc854b0f9422e86770d720bbc90a42a381be56542b586a508ba56dc9e380a9078e0592150c0f1015201cc0a7859302c905f6875915122223d841f38fde80df0cf4037839d054501be1ce86bb0a1e4d0c1e3838302fa064c0ca873b09ae1dc403787d50d3a1a8c02d85690cb610da14dc6ab08c105f69a183c52c0a4edc2c8817c851702a42c7825b84b60b02142c0490ad24f72141d29915b2212213ac7dd0fb646a43fb923d0ce61a641bb8a9c84b7229c731425787721c2a12acfbd226644d489b853f1c81092619382050151091ebf6966b29463c3a09ac0a9026a5ed49f5810f0bc908e60d88304846705744ab929883cf276c054896b0f61075e146860283ab0f3c05481b51866144c07881d3878e1abc00a41cd878209e2044c0a901122c6c1db81858c8e2414167408981520edc1dc83c707820224c1e816782ce058e5088a57155e2a1431a92c90ed21e6c4b38aec81130edc1dc83c5073e06140e6863501122974a5687ff0f36259c54b40898c6a191c14b8089218a401c91986bf02c6552c43d887f127e1f6c3ae821b0cca0a0ca5840898c6a0e4c496836501110736323891f13d227bc3d589e10d3652b419d91830ffe4fa40bb81a70e8a09cc74b8c19200a48e4ab694c906be095435a4185877206144f48319144106161db83b9073e52b43fd91a9039a07240c283192e7e28aa0e6c3b707720e7c0e481cb13de1eac4f0918302ee069c13989fb269e2af44fb8f1313e5072e18c8393145507264968319123d07061c8816703120c645159767144106264f494ad0ff646a40c2c9ef259227820b3d55f14210566265924f293d02a64eb899d0d36059c03589a7074a48f43fd91a9015226f4486973f0eda262c4e2839d09ae056431f927f02ee5afc8c18185132a02bc9bc415982ce269c4eb899d0d3601ac1d2923d0ff646a405489bd121a5cfc4c5839d0ffe1e6c4e48647136218cc252948d07e617a44e785eb13a21a8c0ac40a982ce275c4ce869b00d6269c1d2923d10021b3c3ff879b139202a44d88633261a270422c89ba815306244ca84d502ce275c4ce869b00d6269c1d2923d0ff61ff419d81c10bd207244e785a10d2217ac150867913a227044e280a923de207cbd986b908ca4f6a0e4c189132a059c4eb899d0d3601ac4d383a5247a1fec8d481c8838306244ca89d7133a1a6c0b3806b134e0e9491e87fb235207044e781c9ae66262cb278eeb121907064eb899d0d36059c03589a7074a48f43ff879b139218c4bc889ba8313275c4ce869b02ce01ac4d383a5247a1ffc172818903824e244e885c7090a273a0e0c167134e275c4ce869b00d60e9491e87ff05ca062440086cf0ffa27242f4938b139e0a844e097b30a6a11420b3c06b133a059c0e089d7139249843fd87af0ffe1e544e28647137616448d0844f0942124c4de84030f9507064eb899d02ce49843fd87af138a26ec0e091a11379059e1cb89d70c8e267434d86bd0ffe059c9af818882cf059c4d889d70c8e267434d86bd0ffe1f340e48193032a4d7c0e589bb0ffa1e7c22b89c9039a074c015837f09a20f844e081c1080647444de41d3832600a439783c50475073631f81cd04b600ac1e2933c839b0f8c31f879b0f860fc41f789cf137a18c434885bb12ce08e418b8816839726544ce89d713a259649c489cf0bd24e4c12383f1005507263ff839724de5acc0c4c9c90f36262c51b863512ce26ea0b3c90d00d6272425289d7133a49843ff878b02ce0e644c586391375059e4e489d700d6267493087ff0f3652342f484a50c8e1a6c4bc85350c6625fc0b3926f146e0a7cb74838c82cf243403589d702ce27144ce844d1391059e03589d7133a1a6c0c9819503124d7c4ca83af27761ffc3e696df00de273cb2c81668313272403584a50c66275c4ce869b26be28dc4bf41678d4627420a9d6e5072a4e8a08cc3b7072e4cec9c294c501321a74a4c83b7125a4e1499d8099072e0f549a1833d037a5fcc01a81df079e076c00c8229036a56d408c81670b06)) (q (ReplayFast.packedGroup 6 0x1ff4110879f0b2a47442818a3519362a3c0d38ade822b04c40a2861280e3115c24c811500f610e403886b102620516351884a822b0e4420c86a30c4a01ac250807d873a0962038d32d00ee01f456d84392dd21ac41a986a30836008c01491e70e1a094a026c6b90ada105a000c00100aa01342b680a9022a030c35c8499012e498c172803707820f1409d95931a86043c05194792f6a38e40ae8cf900e2142a09dc0a900da0684046809319e500de03586b900aa02a4036849904b64facbda811b021e1c8414d8351006e0f2c38c8243009104560268001012e045402a80a9077a498c3e2825a822b013400080550ada02a404b806d0b021264037862524c61aac35480e700d658141cb83c5280a01cc98e95f3070205741ef88a10811013600080550ada025c026811500aa065435c86a50edd045602a80a900da1ae41de85750d4a1dbc0468093106d013600080a9018601542b685810d721264352876f02b2024c02696ad04be0454352949f08ae1f04572903709120874358863f10d25fc430883cb2f7d030e1da80e6809b000402a80a9012e1abc2a8854f00d6509418384de8003000403681bd012e160424c806b0d4a013404487df049e1abc2a8854f1432109409d404d8fe648540c786b909961a94448806b009a05dc359849907a228a440f86d1115e4f6441d8529297e03bc3228145096e606416b8dd716fe0c2c13783790157126425480471c3a4872026c09b0fe50006359806d012e160435c8499002208ac13c8b070002012403583c5013612a4255804706a20d3c0559529040a5f942b6895f0c9a1c8435191df079201340d985951b6501360239003009a61046ae400181da0c5c24c80970456004413c8b070d6601b40de858108ae1ae4bb9806b07a2011c25084a903960224055827f0aba0dbc3ab875d0dda090c354934102b608ec1f284d103e607bc792831b2bc200bc00085f3018604a423d84811c19090e32f831709322284121906484f309e4035428b80da54a40f68ac481573a3ca9480aa84f30e741c8801109421acc12ccaed04831284120422b8d5601ac11583b90022128435980970d721d2410297e50c9a026c1e88391073a2bb4120c6471e6a2a5cb9e89f4845701ac357824f00da025c24c822b07820f14126422b8b02474c04b86ab0d721d24b87409780d6074c04b8011041a1604250822a845b52641a88a6908761a341a0833f2dd2122c0c78b7f0f1908ae56a82212e5e2bb2110c8010d9e045c2cc41fb83d2077c1148227036a0d4453496e9109a10e42458adb010b018404241d98906023a0e9c3c7012e164c1e6858100aa5944054816b2d7e0f3c438817380aa2b94054806d013202340e181fa812f12640078173012e02a40b5856903b1025e24c858101ee0f34265806d08ae1ae41e7800f015205ac0b985690d4a1ac43f9806b0b620f1c04b833f09420d5c29795c304be074c2ba822b176a38ec3828775039627d20e9c30b2dca4fac2444173801e160407b83cd00aa594442893d906a103de1e6800f01b603dc2b48c3301e202a41e781d300d503de054816b02e6160493388950d7226fc19f834118661a2407b9367079e132c03680550ede5afc0ac823b27b618ec10e862d10320f1c0fdc57503f5061e03680a92f6a40dca1281871015064e5588af082d70f1c073d3850442064c0ca816b037a4d9c35d806f079a531401584d1067a4cecb0289230e4218640739650844305ac0de9385079a20ca0b5c01b270a06f41e594c526be4cec9a1962d0556088434e816b051506361cb818c844b57042b48578831b0e7c9c2815f873e53140af80a9031a01b408c935f073e1a7401a415fa6be057a08cc11926be057c0544119873e0f341e7935f02320cf49c297f31522077c1744221a5324cd41e841af8e4206ba0e6c4970df62c220e1c0a9011a024c0e1819883935424a1480f50abd070e9b3855e836f5a64504935113ea168c50041af80da4facae78cb482d701b41e5933529765d2ca6381991c1205ac09887790a5506660de806d04b64e342f2416b8ad24e120afc15f14ae0eb454241018b220152036c06d00d502961db888a80db26240b5806d12920964007893f24c21ffc05283b90332247cbb38391020106661ce822107a102963e6816b129201b449f833b0e4a25b400781bd125a06dc14c8391014a0f4404481991302171c4ad82bb084625ea0ccd3892cb217a4271416b92b626240cc935f03922b04496833d12ea1284328836702d50666b59847700dd05ae56082e5123e256c0e4896d052a12844bf866f08a505961c1880c82bf0ecc1d88a20829f298453141498336015208bcacb0a6e2b5207fc39d04a246bc41685b9014252fc11d40df8c5e405a068d06f1c36424a067ce5b1eca417a05dd04f035e218a04bc3cd01b502561da80ce80ab053c06f8097012a015407f80bb271a0344054811704f205241e0814a8293160c2c284c325d217dc2b8846f07460a9c1de4117829202ec08b414f8292025405d938d01520c049f583868293037c12c405581be02ec054815f070e053c0a4867f01fe02ec04a938d01a215c402a415f812a052406f80bb271a4fac02a814f8d4a01b20a4c0df0176034405487ed029208941ce824122b9052605d80a904f2045e9f58095271a2b1207fc095012e0a1a06fc095271a) (q (ReplayFast.packedGroup 6 0x1a040ad85850b0620bc1ab97ab07a2042c0f8858b2aae0c4c1fa83f90e51042e2f2810181aa031c08081df021658141a886870d0220bc72b410b81aa04d42c1410181aa040408581358b0a0d440078227045206d4340868d07ba1ac45348ddd07ea2214301410b820223cc1a881b524d5040606a8583078e031c0d581bd003237e408587e281ab04040a440c7818e035409a814986a2581434386810d1a05240cd880d047e163c2c1854b0ae104d606a80c7020302a40b5819b0201035606381bd06a20d5c34080d5001e00641138229036a29a4358848b078e22141ee91df0b0609ec7678f472ffa055206ac3510d021a1c1a09605037a031c0ad85830b0a035404483c5143208ec0e583ef047e0f7405882cc81ab035406383510d0e5814340815b0b0a160c3468357067e0d041e881070a96555c29e8ddd07ea1ca2083c58b12c5035606383510d0e5814340815b0b0a160c3468341088e1abcbcb857109ea377411f847327b63b5439a81ef07a2583c19a8b0701aa5cec00840c7826a0d441a083570d02052c139800f0b12041c0f783d1018e026caab87cb1446111a083c135029609cc1a886810d1a215caf4804d0b12003c1ab94990d72041c2998a2d02b210442c383b90cb607620a5c13506a21a0434688570296089c11495eb036a08b453486b109160f740fd8586829704d4008835706a20cfc0a5810702ea0f440b995e303ee21020bac09b1e1905ce1a886810d1a215c19f81bd01120f141dc82af143209940b9856903fe2df460c951716d6375c6e08c8724320bac0d18ffa82e715fcb148b070d5e0932083c13506a20cfc0de95491c1208fc65489e302b202241e281f3077228641328d651b820d7c08387ee82b30d441e888030136129c0798587059a05d4116414b826a00441a886810d721d2424a80fd00b6052c704823f160e07bc05f8a4c829711a458387f103fa34741e880010e2a5a8209ac0a9026a05640b9823f27d6052c17a417382e6056409a80a90ad2498c0ae93eb0bc905ce0ac813501521ae4af1954900b6498c9f5815d048e15cc0b2d5e305361aac0b24159826a02a40b593c706a20d041e386810d1a215c0ac857d2f6a1be20acc3c7015205ac1a88341079e05640cb856902e50566054816b06a20ce41e393c7036a499c01f8159159212cca1a85811a82341c5aa82fb06ba422a0acd3c7015205ac0e984a5151a05ec2888a671df104d605486a5099604d40b5926706a2036c19f815901ee015448181d50d6214bcae183c7007e2b2416a84a503a6053a07bc569145a31942c38c9701ed056635284cb0152215c2be83c7037504d635286b9044204d4aa4880d045655249f59695015104d611084cb0d4a1ae42b48159049608cc57296bf0ede04d41a883410132024c1de83c5030e1ac4ae19441061d08ce2b480a90186039c1c18013000239f4b3f823284971ae4046876e84574a64039806f2be50886af1821d847e545c68e82058002021a0e5c61b0efa20bc14e41b380520d120add5e3105e55220a8c0071395017e6648369243e1d7402f91fe828b22141334139837a1ddc472819b27d65ed408796690ad21d9a02ec6b900b904ae3df8c7e824f080c0a841159c564454213910c810f2adcb8e40859bd609fc5ca407d8a32145c030804c800301ac00085650d7202142b4809700da160424c86af0d560a6c23282e7067e12049c9807d07964f541ab407d810a00042b4809700da1ae408a8589002201f4043411580da126417380a90c464fac1928e1107823a22043c3590de10216035800d801a00042b48085010e0e5c1e0803e810f000403680850796003405485650ad2025c35c82130956128425483c10b2622d435288af0da222c40778ee10dae1d7c1b7877b27d60dc2042c00d000202149e78592810b021400680a9000215a404b808700da126425080ed0f2e05ec54b40ed932601b2043c001001a164c3f9833f2dd213ec2b28569012e01b42c08905007e0f1404385232a525efc11f8b7d01de345460c899b024e120c9f5827f01da4cdc92a82b51a5204e2043c6a509f602a403680a30a5e0bd412f93eb1a7232446a78e970a8a09fc93b4085801a000404b8593073a15942b484570d4a0454042926f0cb61402042c39d0c7e01b422b86b9010e20b42d5976f06564e8c09185af04961d442408084822b164c1ce85650ad201b48f78087073a4f32043c0a9077a15d41e885a5271a0a02006c0010aca025c35c81bd00e20454035800d0d4611841a0809b07a202241dc823b13ba04ac2408086801b00042c480970022045403584a12932051412c814509561ae40de858108ae20b40ad91df032a0f440fe81ff0146326c2ca800c832b0cac32d868e828b01b4a4c84a10b02261c4fa882d02b6477c0a297790cb50516255806d0aca15a42c084570d720abc31f882d092205141e881fd03fe028c0ad82c31c1232446a78a330252165432f855d0d52037a0adcec504220d5ca6a8130828b026c15f834e822b025c0008589002201ac03ec391078212841e5801b00f901c60008589265a00442b280970b02115c35c849900e204541a883572dd20a3445d942f0bf21dd49ed41158b1201b400880710d72100c0de9529022a01ec209841900521a8c31284610d62570c03584a101360f44b2b8ad5073e0ee45768699247a) (ReplayFast.packedGroup 6 0x162c2b7406194ba01849308aae80c32004367951b0b35017653a8a85249229ca02bc02b002a015c0078045045200641e7806109320174033845724fe044a033c01500560f3c00c8229001e011402b806109320174003822e80bb05bc0ed96510dfe029c06e848f00ba241c0334061801e0114114801902de01840ed9651014e037402e9205069e3b1448393b080c305bc0be80071d060184a2480a701ba01744298067a40a3b12030c00702de0444108809f0a8e017618581ea80af005402b84b100b9015e00a800f002200ac0228229003205bc1e784ab094a2afc0338119151a27c403e805700c2594455d85370165015e02b81df012e02cc1a184ff00ed02ce828913a812f3d1c1b98f0280fb14ec39b8f6680c30184a398ec5293a13c203bd135221e0e4c2ae4067894a2afc7a790dd22ae13fc32f85372296457c0c98061a52a2214ade405d80320f3c0be81df230d0056015816f079e02a49c6936712624b440b5801500c22b943d2805d0abe15d48a84061939602a202ec02b02de0f3c9b3882712624b44054816b002a017493396bf15ca59443d2819b0abe10f42ba84a5151a0184999854b00cd01861fe947b22520e4c4f9405da71a02a4a16943d2bae0c442ba878915ca0994894827b0c010056015816f25a224c49c680a9002a017404b85812ca2391202ec0151066160cb1b8054802b02a40b5802b02de4b444988827271a0f3c02e85850b0e131403080b300ee00547228e3b0d52128409480ec80ef02cc2c384ef24ce2b5c02e86890b0a02a40b580d902de4b44498882726ce4e341e78ae50ad21e948848d9b0abe00b41328f2500ee12942b783e9142901de8a28f37216e453c214826080c3161c0968585271a02a438c810d018e12947228ae5032e15a43d281c28057035401580610152499c0b5835106ae036c340868d00ee094403e80bf2dd2075c05e909109ea160451183fd1c7a0392063ca8d03c6279205ec0a902d60d44b74868d0d02215c19f834101b60d5c1e786b9018e02f42c3823b01cb164c3e040bd815215f481b97b51a3202f2063c0a911b2055cae185d70476054c1618587017902fe015806100fa01dc054816b01b603549b39267079e019c64b88810d5e216c07880151a3203dc05ec5752ffd01f61e3802a80ef00ac1e380610152031c015816b120a0354c1e860127562004367864726ce4f6c0e880a907620d4419f868d0d02036c1ab820d2dd224042e087c909ea09ec2c3809727a5018601580d500ee09cc0308351036a0d5c19f96e914d2094c2ff884c80c3035403b827300561ae41e7822704520d4403081b5143201441ab81dd0d021a34b7481e9087e17ec6c588572bd612fc27a865b0eea161a03bc02b01aa077c030c00f044e08a40da822c8057035407280fd0056161caa493ff2cf201dc0398061036621041d385890aad018606380fd0056161c072954920d24ffc07c80732b3659e406a86b901524a6411c95a500de1aa4406402b818e042c06a800100fa00ac07285690ada5814030407d88f2120c67440618d725afc1a8813b0342046cba782872dd218b4a208b388057039406a810b08ae03f435c818b031e018403e81b3005602f40589629090213041a889090d025ba42eb8122817b0354072810b0ad2179203ec1bd011202fc1a8406181ca03540c781bd021615a42b686b9018e57dc08081150aa20184240807d017a55b40448208817b02c479e888080c3115c2b692e50d7206440c7864d037a0004674847319ea01f443980612e2a0674a1481cf25f22e9c06c8f2501120b6412880bd3032253c4f194f30269045606a845701ca042c2b686b9031e0404972800101fa031c2ab811512ae33a209acd9106de04d43ae411581fa0354072810b0ada063c1ab91d313d60004b1486eb23c2257c15783d103e6375c08a410b81aa115c07e80e52a92023408595e90292474c8f084d7108207dc1ab895f07a105261d3966710e1042e06a810b00b6132c06a86b90216016c35286251019042eaa480d527d602a40729425009e15cc05480d50d721aac0b280e7101903f607280d50d72131407e85812a9213dc04683ef020357dc44840fd81ca035406380fd020215a42588ce927fe59e4acd8073021612d40a4818b047a1f2c00882ad0be5052667480a905060b42085c0e5018e03f42588ce92cf20abc9ff80d900ea566c080810b01aa13142a584e9022b0394a8180c719d2023406a85690d7257dc3b78803037a3b7c1dc86af129e268c8468149214638d486481150c9d05267928edf06de1d743a7927b209a372c0d88ddb1b8a16d47554135a4f617bc2f88b1c82175f3467493b3107212d2080c0d5098a040407240fd81aa131407280fd02035524b8d93ff01f2035484884c501ca1ae41e8877902ca186c3ea869681fb126406a84c501ca1ae42b480fd0e421abc25a80ef02020f441c183572f2e288cabe920d2d7e00440f983b9094212ac14284a5008e268c44f827f015504062b497cd0bc903f606a80e50ad204041e2876102be0d44075868102365ba407e8159030d040606a80e5093215a412640e5abc6087406ac0c702020354af1823f0b06161424080e509060d4419f83dd06ae1abc3f4829106b1035608080d5037a58141a886870d02056c2c2810b01120f140e5410b81aa0d4434396050202)))) (q (q (ReplayFast.packedGroup 6 0x165406f405980b204b43534067800a06f400a802b003219ec34086a30d561aa4a40805d07a202248ef805100b653240518011021e1bbc2b481f30cb60b0c1f58cbb00c222846f2406192ae12c42c0813080bb477c028805b29920f1446b805d100603cc19b970d078a09242b3819480bb160c096810680a3016ca6483b907a20cac02885850b064b2c97081e080a3016c00894c91006017408786ef05ee014403287f080bb016c401956d05fe00448dd8d4f0ed6359c300800d00ae014623c84b08033004401594c9002a001400c83b907a20cac198805100721ac402e852100c215ac40182f905fe208ca8480650fe2015c006c00d04822ae2032c601097603b2030c3b907a20144198832b299216142c192cb025e13bc39a95f300ce1824a2985b70629017601c86b10c2a1a1c35c834f0026160c965895f025e13bc304870880a3016c2f08f5500671b7c2324019805653240de8015003200cc0b886df00b656bc2908465137e1abc74f8553067e014402e83c505fa2a2202ec0690aa60f4404497d1016212e2028d5af25ee538c8a04033805600cc01cd3f102821ae42904033805600540de80330032532401c82031d46017c00886b1268211a402880130b0e0d2c2778e1f010e0132028c02b002a53241018ee5005600540de94c904063a8c02f83d1011202c424095f108be1ac42348dd71e4a028c15780110ea2224470f83d30e7e10e402680710952160c26a812f00a209bc36c927b25e21d343ae837d06de0c8c71982eb213d01366eb8f2501460344517804d0eba0dbc80e81a71f59013693d8dad034e3f74aa88fd2807306f400a803307a2022426b8019002200ac0ff824f0d6200e41a58013009a017c9b8954f2bae1a1440a84d10d8d0136045846908e2002c032939108c100e6015801500660f440ff94c9037a022400c975905b100ce00c802b299200541e2820100664cd454395c92b461ac410893f08067006400a802b29920f14100821f2a22005401594c9078a09246a78d671dca00ac00a94c9078a092475182010022148423093f12dd200cc097860900ae216402e40338262160c03d804c803300aca6480150032503c02d86b109de00b421f85830b0e1ae401c848108c2026c0944019805606f400a8005003200cc01695932c521ac422194cf00bf0f4404481290c2a319a019c1bd02e2016ca02803307a207dc044805f09ae210202fc10f08161df42678615065100ce22082fd20f2217407188d680330054002802b003200cc0b8805b280a154c4ef802b002a05c4a02805b0aa61a2c00894c910ae167c34b833f07a2026c17e962f280e584c13d805d894a053a019c019002200aca6481bd002a00b4ac980a30d624d0421c80330d7215a423087511c3e00e402683d1050a07cc5c78e1b01563792026c09b05fa04bc2c34039837a022440183d1266a5722019c019000a00acac986b10efa597200cc02b021e53240de8015000a006401686ef07c2013420585850e1218fc0448106803300ac087801129920054002817100b6501434586af00320cfc2cf97aa80331e3404680931a9a584c24783c5280e129413d80d7173a2852002c015000a0064b4980a50065006600280150d7600ac054938d0186039c1e28019067a0bbc12e8613014601ec039803900de4c74a3e95f30c4a085c36983d7197600b402796950f32126c25c9613038a107c43d9021083e3bf402f4039800a006419e83ec803302a40738019070600d62c980548033001400a86bb0056097402d80190c4a00b62728ebc8033001400a802b0d76097402d80551d461892002c01500561a0435286a30d561aa498c94c90146001403c807304d600cc05480e7005a0f141c6809500ba0a7c99f82f51e4a06fc6db8cbb19220064690843106be21ec961402d802a1a943409319006602a4351800500f209ac03986ab00b600aca6486a90d760894037931d266a57cc7928cbb0a1600b409540058d024c643528015000a00ce1db8034800b00ac00a8039280a51f403a86a90d560184352805b09de532434093190d7602a411280e7078a0014792894b197600cc0954005800a59fc8a140758d4a1aac02d86810d76257c1e883b7044a01bc9db93072cf100e600a86a50d56016c01594c90d024c6435486a3031a1aec24f8389289e0e340548055078a1864310862b05560a7c2c7947d00ba00e400c86fd04ee55b400680ce80bb02a470893eb1d2d00e632f80390b8a3a94277873d00af32342d38ea08073197432f826d04a627fc9a8807504260c6419091e129da4f4c4338d4f0fce324200ccd490032069c0d28d3c8033357c8194015878e00ac0b783cf002a06f4007801904520114033803902324e140ef81db100d00e6015816f002a08a4007804500721a8c0f24039802a003c00c822900ae00ac0b7804500ce0174008820d012e51cc01c807d00220114106800d15ce166c3dc87f713aa2a1201cc02b008a00441e7820d00ee00342c0965100b207a42cd830b0f7a1ee43e687f724c200e203bc4b100ed025e00a8229001e0064015816f008a019c02e86b90d5216c425e9585005605bc00a8229001e011403380110032083403b807d94ca2a1455e8a7280ef021c79b406780c2221414491df25f20d3a030c6b1048a3b1202ec011041a018402e806716221b345764067874a) (ReplayFast.packedGroup 6 0xf34104839d07965a2465d858b00220054002839d069a0d24090817707221ae42b9895709621184390940528fe1a5435189b32d320af401381b70051009e57380292d3627544bc87ff0ff61e6c38b802680532c845768b05164a10148bf40278cc206e43f396fc803300141e083cd29920054087884f2f6a258c0088019098a15b4a0289571d59006600283cd29920f044b186b900220e74ab680a307960d341a484610e421a8c15e801900c20124a3c804704862e641b7875d004e27a417880290102462a014cda9056e420a013c047007a54641ae8f1501023d7a011c7f70ec6496c51540199d5a429c2bb4015800a28a446a868b2a06564c74c8045069a39dc1e5907107960f04357829b19da32dc5e18c0918ee3164651842b00825b540749572800b008c0158019002a001401a938d01522d8c0878d432f6a009c02d87312d2a1a2c35586af1d3e1b541cd83c50252050c48282130595009e08797b51a864e3405493f125fa028c0ae8e3904b6142c1e283bd19f20b940604023805600649c680a9000a0054011810f03365ed401484cb25fa009a011c0230d4a00ac00c938d0152005402a87a91d4600e446c8cfd16ae164429080608053008c0158019000a2d8c08796bf0f4a255c25881310a9603ac3b981372655008e00a80050032008c1e883bd05ca1a94015938d015200a402a87a90072028c01993eb0b22081402b403385ea38446db8dd71a6a09fc2ae836f055e0e4c3ae8905112e224ca58402980461a940158019271a02a4002801516c6043c6a1819b2f6a132c094802725fa5a540768f291209009e352804f00725ab2011c02b00324e340548015000a0f1409c8023021e350cbda83bb0331008e1e286a5271a02a40a88055064a00e475180f30d6223641478b7f025e1644000858680330054002802b00321a940118027005200cc7aa95290d62013402895c118c90146050895f2c26123c043404daa523d5427d81bd07a20ee43ef81f703e64d0420585831d5a0fac65d8f1f1a76363a019c029004e008c00c86a5037a0054002802b025e152c26180eb285610e4019808d081601443ef82fd07a100cea15843904ae4d040de805f078a0a3c17e90ef0066241402685fd007901360f88064806713ec0de85fd224e409c2178d85174500a6013802300321a9400a80050056503c358843f005204bc277804d04ae0c5c1e2828f05fa3d6c07040298d4a503c35880330b820d3c346825f2855009e00c81bd002a00ac01386a50a9601740754027804600ac4ab94048047006435281bd002a00ac13980270d6200a402c80230886017419694332b5d0176221812f098606a4304805e80b3189c29080592656206c2fb40598c4e148430f8617037a54a419686132b5e001c039809104021ba402883c508aa08ea014c0190d4a00ac00a8273004e1ac40de802907a20224026832d00661b7cad7947b0b7a03fc3098621124901360de83d101121a9409784c3025a13bc02f80dd047a60a446c402980321a94015801504e6009c358828f005200cc09784ef091603e4ad74033aa52149c1ed88d8805310fc2e08029065a0282014c12f09de029c97b95ae80470064352802b002a09cc01386b10046051ca94816909864cac2c2802900660134177834f0c3a18a48ef805907a20b1c07c82c9062a03348f04059837a02240fe935528ea075a026c02b002a001400c8273004e54a499585850906051c09986a50d6217a4343833906960cfc8d69819009a02bcbb7887501a6100c2918207073e016402e8aa90d3e495c52f405d80ba2a1434f8b2480bb0e1492b817f1619016652b9257149d0136c0c85850bd206f40449699267e0f442d483170c86198c3ee87db0f5e1fdc0268aaf15da534c588404d8d7a4a2c34d8a80806706f402f8713091216dca2983c5051e118431f91fd25f210e45438887062900a60de888500660dfc03184d7009a0bba011c01909f606f400a80230d1a130c19695af000e5d64100851b078a0ee412a97f31b1e069c6ef402380321a94015801504e6009c35881bd11b2008c2ed8157005204bc096932b110a1614019837f1122135c026c0510e2500ce05680c9056500a60de832d0dbe001c290875104020284044823b010e3c7a013c54b028200ca011c019002a008c261851b065a001c093402380321a940118083082a10e4358402380321a940de80150056103401195af00be0cb41e2812f01d657241004023803210340148027004609cc35284fb037a0054015975911861ac43e48051055e4d5496094d50c06075cc0c8257026209bc06984d5009a326c08481a71e023ebc4098f96809b375c79280a3009a0b8c6d693b4809b375c05180590e4e1e9c1118cf11c3e013202ccf250e9e554402c81a7145e17447a040599be63e541388fa080a30224a6383d0803306f400a80050056006433d86810cfe1a8c35586a92902477c02d805100ba0f4404484d700b216142c1812d09de01a411d83e12c82196c3ba4059800a06f400a802b003219ec340867f0d461aac354948100ba0f4404484d7055e477c846805100b65324051801100ce196c02c81ff0ace3c941618e9707d632ec6a7855d06de1d5c3ae87032aa201bc02b8ea52c820184082807100ea128c643854d215901d669081a72ace3f42038d0291efa06b46aa406f8cbe)) (q (ReplayFast.packedGroup 6 0x10c1ad80290fcd00b60158003003a00141e0885f0ef600541a983cb00760e74180829b0d561abc30e86290d72004c2c192e1240a342c186881080570f34002401d800a0f3400a801d003f0d4c01181bd0006001416993570112081c100816d029a009400f96f523c202dc0fc88e8803b0054015801d01f6008c001800506a60b4c9ab91e70782047c00f8aa3040100ae0118011002a06f40018005003a00ac044956d040e0f2c24f83530d6221ac35191df061600b4b4681251cd100b62b885670cb6023c0ec86410b0e170c25a402b873a001200ec01500061c8435c8571063d005601181bd000600141c886870d020d2419e833f07960e7404483cd002a0074008802d2ada4f0c100802b0dc215c403c8073267e00342af85fd1d7100b600e8005004606f41ce8089079a0d243408687000600b43a486af04020674173402d804600740088015000a06f41ce8089079a0cf41a4800307225ba4016800d1a2e255ca84849518b900b6002834900060f3400e858b1589007600a80050796008c1e68349068e000c27d8017065a09ccaab80ef09aa16142b88473092e345c3bd8e53085a007200ac0050796008c0de839d01120f341a4834700065a34522830104fe55b4103820100565ba4077836f0eba0054291802d005e39d2016c13f005a54247348dd71b5649ea016c30101b203ec93d8dab1cd1005601180050692000c0de839d01120f2c1e683012ada080401596e9067e0cf4340868707220044370807900e602e499f91b50abe3abc3da8a2b147a28840bf801480571a043438a290e91008e00283cd0046000c05483c100560c949c681e68057000c0038023800a0f340018055000a008c751802b115e1a942c9402b9d6e0152011c00500060f049c2803f004600ac0018034805700141ce80a90722005c3f997b3067217a410282130b361ef43dd879b2352085433086070c6a5f7c4f740238006015400285830b0a13541e5858f09f6005caab84c301de11cc24081cd1a2e00ec3bd842d04fe007693b8542800700141e08005073a05dc1c883970006207c2f48023005627a400e820a805700141c8802b0c6a2abc5428aed15fe1eda015c635000a0e440158a5d052e00b4bc88a6a805b1f743ed91a90fee0dec33987d6805718d4bb385f52f222a5a011c005073a0e5c0c28b1a8013207c2f48397073a0e440048a1113d200762e489ee801300245428a21107a1f6c1ec8a5c80130054515883d0fb6008c5574003800a00741cb839d079605dc1c880110006540c004802b00620054515829506322abc34d83af217e478a00ac5c902cd002600186af000a0f341e59503003a00441ce80150012000c3578005079a0f2c3559503003a0e5c1ce801503ea533418587a30c36162c0c78803055215cc14d8033005a5c5425888e907461232019d6892be659e45498ee311d100b665a85692bf208d4356400980120824ab6819d172a228ca6f87672db212a4042802f2ac9000e00e8011000a0f341cb839d079600541c8800303e207b4ace807900e657cc71382310bfa533418587a30e220b5c2ec86a90db6255c0068766800700740088005079a0f2c00a8003005900c65108a5d237e2a12016c397073a05dc1c8802b0c6a17f40e08eb1218e402479790db02c600bc10d80410fce09d42ee402b872e0e741c889d903122842001c015003a4aec0088005079a0e5c1ce83cb02ee0e4401680310056000c4f785c9142100ae18581f52ada012a001c5e9037a05dc16b890104c61764902802b06220d4c10494cd05260ce40018569212200dc8388032806f18d408b97910fba00dc8d4853706f62a7201bcaf92ece2a62019cee7222e3d9c9fc91568063001400a83cb073a00741e6802d257600441cb803105ae240413185d9240a00ac1a98209299a000c2b49091150a29cc79a931114d900c6008830b03ea55b40659509172a002423e88a3110a17cca1780bb13d900b607781bd0d625ba4351835323be0c2c84681f52ada26dc5ca80091146012c1b782bd0eae1f9c3818eef2a7a3dba015c2d7264e032c442401d8152039c572819b000a0f2c00a83cd003a3bfc94c9263096e4c2c03c84cb0132157c2ba92e70df620da00ec005079a02a4073819b003a096cbda811d006e368409c4029864227a200ec015000a0f3405480e707964bf4398819b0ae64bf45b197b50126046c0d74015800a0e5c00a401996422bb458281831649005600283cb0692043c00a86a50cfa0f040cd819f01260064a9481f10bee1e8c00e40278c6a1eaa00ec5fd194d0066087800506920054352867d033e024c04c819b037a5eac205881f07820f341e589630032255c0e483c3264e17f45b6401981260264002881f0206006400e940500f601e4b01855f264e425200ec81f0ab604bc0c087a3028900661a4802d2bf2570439086150039005600294c9079a0f0400c801501520eec12d401580320054a648005079a028c1e0839d07960d341a48011004e126425084a9005241c49ee874b1d8e197c0628cd9038e1aa420595f30b3e5762014c005079a0f04a6480290411009e00283c1079a532400c8209004e00a6401858a804f00440de8019002a532400283cd01460f041e5834d20e21bdc01391111ec24f746eb900d230242141ae875b006214e490f40278032532437b80050782) (q (ReplayFast.packedGroup 5 0xc0118009000a0e7400083cd0016127c1e59473037a022400694c9000e0802006c1bd011219fc346868506020d4c3ec935704021b8403991e7267e008404897f10abe17e42df865b011d002e0028023037a000400483cd073a0224001800b001a160c2b282072ada0a2a006c023001200040018005073a06f404483cd0016532400682072ada2b12006c001098a00242c5400b849215942c540098002008c001800509860cb400381bd073a003c04482070a3a0802000c0230002003c00080230006003419680eb0bd21a9400a801308c218a431386250fe6001400b81bd07960e7429e8089004e004400c801b0012002c1038201013a051c29188650c96007475784010e26126433087e50d9e166c2fe81a516810076314861d072201fc11b8793069a10fc2a4400b8032001400180230002005c00a87f30d4a118400983cb073a06f40448011065a03ac4438cfd0e2651e400583f909de148c029849701de2cb43bd803b1a2e2eb46dc8d6724e9006e314861d0f460c3444380cb0f41006600280030046000400b80150fe61a94230801307960e740de808900220cb429e80eb09aa189427d80190886006c51387a3019612e200dcdd3193e058462440198c52187438983f509de1434422401188be0cb426a86a50c4a13ec0de93c30ae21204ab68dd7069a081c10087a30a4600640088a27193e367c5d14019980a3b845fa904f041e2ff2008c179043200446cf859518de09f4657401198e6330c3648cb2801b005400086a508c2189400280170006003470783cb07820e7440f956d0f46328c6048a2721960ac2006c023001e000600283cd003a532400a8023000600141e0839d040255b400080b51c1e0a6a000c00500060074a648023078208040038023000a0074001801507820e74a6482012ada00a435886a30796006c1a6801107220af400085850962003401640018046001400e8003002a0f041ce94c9040255b401486b10d460af41e5834d002206f4a0496990056160c000802d00c2590407a9429004a041440e84b904d20b9420e908d005e5a6c00c402f9c52028c0178a0f1ba6539436586f30e0600c40198361214a559c85040339dee06946934031827a422c79c402f9ace27a4190921e805b028ca3c8d732d5609fc1b787590eba4aac6df804124f6107420c838a8057008ca648003040221641244029a99209247728720803b00540018005003a00ac18083cb0782006c1ce803b06a61dec42f827f005a03bc24b836f0ebe00a43ec86a90e42004c35c8b2d0b0613d46ee83f508e6180cbf894791a2e516c1d088fa8053125c3bd8d1f0d621a8c8ef82bd1a16) (ReplayFast.packedGroup 0 0x6d00d6001400180010d1a00241e6800b000e1a2c00f8300800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35592 : (runProg 6 (evenMask 217) (s35592,get4 s35592 0) p35592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6555 := (m.poolC false [29, 45] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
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
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h62 h64 h78 h90 h91 h96 h103 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u92 := (R u124 (R u96 (R u90 Z1433 90) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s35592 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R Z7419 u46 46),(R u1 Z4 1)⟩,⟨Z752,(R (R (R Z5176 u62 62) u112 112) u126 126),Z752,Z752⟩,⟨Z1763,Z6326,Z1763,Z1763⟩,⟨(R u124 Z2707 124),Z6932,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z175,(R (R (R Z4364 u62 62) u91 91) u126 126),(R Z7542 u46 46),Z175⟩,⟨(R u4 Z989 4),(R (R (R Z5501 u62 62) u91 91) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1968,Z6538,Z1968,Z1968⟩,⟨(R u121 Z2938 121),Z7062,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4737 u78 78),(R (R Z7694 u47 47) u92 92),(R u68 Z379 68)⟩,⟨Z1167,(R (R (R Z5800 u62 62) u112 112) u126 126),Z1167,Z1167⟩,⟨Z2204,(R Z6727 u46 46),Z2204,Z2204⟩,⟨Z3420,Z7183,Z3420,Z3420⟩⟩,⟨⟨Z615,(R (R (R Z4896 u62 62) u78 78) u126 126),(R Z7833 u46 46),Z615⟩,⟨Z1479,Z6106,Z1479,Z1479⟩,⟨Z2379,(R Z6834 u92 92),Z2379,Z2379⟩,⟨Z3645,Z7301,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4024 u78 78) u112 112),(R (R Z7440 u46 46) u92 92),(R u65 Z29 65)⟩,⟨(R Z781 u32 32),(R (R (R Z5220 u62 62) u91 91) u126 126),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u4 Z1825 4),(R Z6386 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),(R Z6967 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z248,(R Z4472 u103 103),(R Z7581 u92 92),Z248⟩,⟨(R u117 Z1059 117),(R (R Z5568 u112 112) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2038,(R Z6586 u46 46),Z2038,Z2038⟩,⟨(R u57 Z3015 57),Z7089,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z440,(R (R Z4767 u78 78) u127 127),Z7733,Z440⟩,⟨Z1198,(R (R (R Z5862 u62 62) u126 126) u127 127),Z1198,Z1198⟩,⟨Z2232,Z6748,Z2232,Z2232⟩,⟨Z3469,(R Z7212 u47 47),Z3469,Z3469⟩⟩,⟨⟨Z651,(R Z4968 u103 103),Z651,Z651⟩,⟨Z1564,Z6170,Z1564,Z1564⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6861,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3725,Z7335,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4120 u127 127),Z7459,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z888 u26 26),(R Z5292 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u68 Z1862 68),Z6442,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2805 u120 120) u126 126),(R Z6997 u46 46),(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨Z302,(R Z4596 u112 112),(R Z7620 u47 47),Z302⟩,⟨Z1105,(R Z5679 u127 127),Z1105,Z1105⟩,⟨(R u57 Z2095 57),Z6634,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7124 u46 46) u92 92),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z517,(R (R (R Z4812 u78 78) u91 91) u127 127),(R Z7764 u46 46),Z517⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5996,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2265 u60 60),Z6773,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3531,Z7249,Z3531,Z3531⟩⟩,⟨⟨Z707,(R (R Z5027 u62 62) u126 126),Z707,Z707⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z6218 u46 46),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2602,Z6891,Z2602,Z2602⟩,⟨Z3763,Z7360,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4240 u120 120),(R Z7479 u46 46),(R u4 Z157 4)⟩,⟨Z950,(R (R Z5443 u91 91) u103 103),Z950,Z950⟩,⟨Z1937,(R Z6494 u92 92),Z1937,Z1937⟩,⟨(R Z2880 u64 64),(R (R Z7031 u46 46) u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4679 u120 120),Z7661,(R u4 Z341 4)⟩,⟨Z1127,(R (R (R Z5741 u62 62) u103 103) u126 126),Z1127,Z1127⟩,⟨Z2163,(R Z6678 u47 47),Z2163,Z2163⟩,⟨Z3372,(R Z7154 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4861 u78 78) u112 112),(R Z7794 u47 47),(R u4 Z561 4)⟩,⟨Z1358,Z6046,Z1358,Z1358⟩,⟨(R (R Z2319 u46 46) u47 47),Z6800,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3587,(R Z7279 u46 46),Z3587,Z3587⟩⟩,⟨⟨Z736,(R (R Z5071 u62 62) u126 126),Z736,Z736⟩,⟨Z1706,Z6274,Z1706,Z1706⟩,⟨Z2660,(R Z6914 u47 47),Z2660,Z2660⟩,⟨Z3829,(R Z7385 u47 47),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3973 u78 78),Z7425,(R u1 Z10 1)⟩,⟨Z756,(R (R Z5185 u62 62) u126 126),Z756,Z756⟩,⟨Z1788,(R Z6336 u46 46),Z1788,Z1788⟩,⟨(R u53 Z2728 53),Z6936,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4380 u103 103),(R (R Z7561 u46 46) u47 47),(R u1 Z193 1)⟩,⟨(R u68 Z1006 68),(R Z5525 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1973,Z6550,Z1973,Z1973⟩,⟨(R u121 Z2942 121),Z7066,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4746 u78 78),(R (R Z7702 u47 47) u92 92),(R u1 Z392 1)⟩,⟨Z1175,(R (R (R Z5821 u62 62) u112 112) u126 126),Z1175,Z1175⟩,⟨(R Z2215 u47 47),Z6734,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3427,Z7189,Z3427,Z3427⟩⟩,⟨⟨Z637,(R (R (R (R Z4903 u62 62) u78 78) u126 126) u127 127),(R Z7838 u46 46),Z637⟩,⟨Z1496,Z6122,Z1496,Z1496⟩,⟨Z2440,Z6842,Z2440,Z2440⟩,⟨Z3672,Z7305,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4041 u62 62) u78 78) u126 126),Z7445,(R u65 Z33 65)⟩,⟨(R u96 Z792 96),(R Z5231 u120 120),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u4 Z1833 4),(R Z6406 u92 92),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2750 117),Z6976,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z254,(R Z4520 u103 103),(R Z7586 u92 92),Z254⟩,⟨(R u117 Z1067 117),(R (R Z5579 u62 62) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2047,Z6594,Z2047,Z2047⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7098,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4779 u78 78),(R Z7737 u46 46),(R Z466 u26 26)⟩,⟨Z1209,Z5954,Z1209,Z1209⟩,⟨Z2236,Z6754,Z2236,Z2236⟩,⟨Z3488,(R Z7223 u46 46),Z3488,Z3488⟩⟩,⟨⟨Z657,(R Z4978 u127 127),Z657,Z657⟩,⟨Z1568,Z6178,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6869,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3730,(R Z7343 u92 92),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4171,(R Z7464 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u90 Z899 90),(R (R Z5297 u112 112) u127 127),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1871,Z6460,Z1871,Z1871⟩,⟨(R u53 Z2809 53),(R Z7005 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z309,(R Z4636 u120 120),(R Z7637 u92 92),Z309⟩,⟨Z1114,(R (R Z5704 u120 120) u127 127),Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R Z6644 u47 47),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,Z7129,Z3319,Z3319⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4824 u62 62) u78 78) u126 126),(R Z7773 u47 47),(R Z540 u91 91)⟩,⟨(R u90 Z1320 90),Z6010,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2270,Z6777,Z2270,Z2270⟩,⟨Z3545,(R Z7254 u47 47),Z3545,Z3545⟩⟩,⟨⟨Z713,(R (R (R Z5040 u62 62) u112 112) u126 126),Z713,Z713⟩,⟨(R u96 Z1646 96),Z6226,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2610 u122 122),(R Z6898 u47 47),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3786,Z7365,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4251 u127 127),(R Z7484 u46 46),(R u68 Z162 68)⟩,⟨(R Z967 u91 91),(R (R (R Z5460 u91 91) u103 103) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1950 u46 46),(R Z6502 u92 92),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2916 57),(R Z7042 u92 92),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4701 u62 62) u126 126),(R Z7669 u46 46),(R u4 Z351 4)⟩,⟨Z1134,(R (R (R (R Z5748 u62 62) u103 103) u120 120) u126 126),Z1134,Z1134⟩,⟨Z2173,(R (R Z6692 u46 46) u47 47),Z2173,Z2173⟩,⟨Z3378,(R Z7164 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4874 u62 62) u78 78) u126 126),Z7806,(R u68 Z574 68)⟩,⟨(R (R Z1415 u26 26) u32 32),Z6062,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2325,Z6813,Z2325,Z2325⟩,⟨Z3594,(R Z7284 u47 47),Z3594,Z3594⟩⟩,⟨⟨Z740,(R (R (R Z5100 u62 62) u91 91) u126 126),Z740,Z740⟩,⟨Z1735,(R Z6284 u47 47),Z1735,Z1735⟩,⟨Z2666,Z6919,Z2666,Z2666⟩,⟨Z3837,Z7399,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3992 u78 78) u91 91),Z7429,(R u1 Z14 1)⟩,⟨Z760,(R (R (R Z5192 u62 62) u126 126) u127 127),Z760,Z760⟩,⟨Z1805,Z6350,Z1805,Z1805⟩,⟨(R u117 Z2737 117),Z6940,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4408 u120 120),Z7569,(R u65 Z208 65)⟩,⟨(R Z1018 u92 92),(R Z5533 u103 103),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1984,(R Z6555 u46 46),Z1984,Z1984⟩,⟨(R u57 Z2954 57),Z7072,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4751 u78 78),(R (R Z7719 u46 46) u92 92),(R u65 Z421 65)⟩,⟨Z1179,(R (R (R Z5837 u62 62) u126 126) u127 127),Z1179,Z1179⟩,⟨Z2221,Z6738,Z2221,Z2221⟩,⟨Z3443,Z7193,Z3443,Z3443⟩⟩,⟨⟨Z641,Z4929,(R Z7846 u47 47),Z641⟩,⟨Z1500,Z6142,Z1500,Z1500⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z6846,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3682,Z7322,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4053,(R Z7450 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z843 65),(R Z5251 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1838 4),Z6416,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),(R Z6983 u92 92),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z270,(R (R (R Z4545 u62 62) u103 103) u126 126),Z7592,Z270⟩,⟨Z1078,(R Z5653 u103 103),Z1078,Z1078⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z6610,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u124 (R (R Z3102 u92 92) u122 122) 124),Z7109,(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4799 u78 78) u91 91),Z7743,(R Z488 u78 78)⟩,⟨(R u96 Z1216 96),Z5966,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2240,(R Z6760 u46 46),Z2240,Z2240⟩,⟨Z3496,(R Z7234 u46 46),Z3496,Z3496⟩⟩,⟨⟨Z664,(R (R Z5000 u62 62) u126 126),Z664,Z664⟩,⟨Z1572,(R Z6190 u92 92),Z1572,Z1572⟩,⟨Z2574,(R Z6874 u46 46),Z2574,Z2574⟩,⟨Z3738,(R (R Z7349 u46 46) u92 92),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4184 u62 62) u126 126),Z7469,(R u4 Z144 4)⟩,⟨(R u90 Z908 90),(R Z5306 u127 127),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u53 Z1888 53),Z6472,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2819 53),(R Z7013 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4656 u112 112),Z7643,(R Z329 u103 103)⟩,⟨Z1118,(R Z5720 u103 103),Z1118,Z1118⟩,⟨(R u121 Z2126 121),(R Z6660 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3339,(R Z7134 u47 47),Z3339,Z3339⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4845 u78 78) u120 120),(R Z7783 u46 46),(R Z545 u91 91)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),(R Z6020 u47 47),(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨(R u124 Z2278 124),Z6783,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3550,(R Z7262 u47 47),Z3550,Z3550⟩⟩,⟨⟨Z722,(R (R Z5049 u62 62) u126 126),Z722,Z722⟩,⟨(R u96 (R Z1653 u92 92) 96),Z6246,(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨Z2634,Z6905,Z2634,Z2634⟩,⟨Z3795,Z7370,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4328 u91 91) u103 103),(R Z7508 u46 46),(R u68 Z166 68)⟩,⟨(R u4 Z973 4),(R Z5476 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1959,(R Z6514 u92 92),Z1959,Z1959⟩,⟨(R u57 Z2921 57),(R Z7049 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4716 u62 62) u120 120) u126 126),(R Z7678 u46 46),(R u68 Z365 68)⟩,⟨Z1151,(R (R (R Z5772 u62 62) u112 112) u126 126),Z1151,Z1151⟩,⟨(R Z2183 u122 122),(R Z6704 u47 47),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3385,Z7173,Z3385,Z3385⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4884 u78 78) u112 112),(R Z7819 u46 46),(R u68 Z587 68)⟩,⟨Z1447,Z6074,Z1447,Z1447⟩,⟨Z2332,Z6821,Z2332,Z2332⟩,⟨Z3603,Z7293,Z3603,Z3603⟩⟩,⟨⟨Z744,(R Z5114 u127 127),Z744,Z744⟩,⟨Z1744,Z6302,Z1744,Z1744⟩,⟨Z2678,Z6923,Z2678,Z2678⟩,⟨Z3866,Z7403,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4008 u78 78) u103 103),(R Z7434 u92 92),(R u65 Z21 65)⟩,⟨Z771,(R Z5212 u91 91),Z771,Z771⟩,⟨(R Z1816 u103 103),Z6366,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2741 117),Z6944,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4416 u62 62) u126 126),Z7576,(R u65 Z218 65)⟩,⟨(R u53 Z1038 53),(R (R Z5549 u62 62) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2030,Z6574,Z2030,Z2030⟩,⟨(R u57 Z3011 57),(R Z7078 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4759 u78 78),(R (R Z7724 u47 47) u92 92),(R u65 Z428 65)⟩,⟨Z1186,(R (R (R Z5849 u112 112) u120 120) u127 127),Z1186,Z1186⟩,⟨Z2225,Z6743,Z2225,Z2225⟩,⟨Z3456,(R Z7198 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R Z647 u78 78),(R Z4952 u91 91),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u96 Z1528 96),(R Z6156 u46 46),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6852 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3691,(R Z7328 u46 46),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4107 u120 120),Z7455,(R u68 (R u65 Z64 65) 68)⟩,⟨Z864,(R (R Z5275 u62 62) u126 126),Z864,Z864⟩,⟨(R u68 Z1854 68),Z6430,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2763 53),(R (R Z6989 u47 47) u92 92),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4552 u103 103) u127 127),Z7600,(R Z280 u78 78)⟩,⟨Z1090,(R (R Z5662 u103 103) u127 127),Z1090,Z1090⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z6618 u47 47),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7118 u92 92),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z503,(R (R (R Z4806 u78 78) u91 91) u112 112),(R Z7756 u47 47),Z503⟩,⟨Z1235,Z5982,Z1235,Z1235⟩,⟨Z2247,Z6767,Z2247,Z2247⟩,⟨Z3503,(R Z7243 u92 92),Z3503,Z3503⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z5008 u103 103) u120 120),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 Z1587 96),Z6202,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2582,(R Z6881 u47 47),Z2582,Z2582⟩,⟨Z3758,Z7356,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4199,Z7474,(R u4 Z152 4)⟩,⟨Z935,(R Z5419 u91 91),Z935,Z935⟩,⟨(R u117 Z1907 117),(R Z6480 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2845 117),(R Z7024 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z334,(R (R (R Z4666 u62 62) u112 112) u126 126),(R Z7649 u47 47),Z334⟩,⟨Z1123,(R (R (R Z5734 u103 103) u112 112) u120 120),Z1123,Z1123⟩,⟨Z2151,(R Z6664 u47 47),Z2151,Z2151⟩,⟨Z3353,(R Z7141 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4855 u78 78) u103 103) u120 120),(R Z7788 u47 47),(R u4 Z554 4)⟩,⟨Z1344,Z6038,Z1344,Z1344⟩,⟨Z2295,Z6788,Z2295,Z2295⟩,⟨Z3582,Z7272,Z3582,Z3582⟩⟩,⟨⟨Z732,(R Z5058 u91 91),Z732,Z732⟩,⟨(R u65 Z1689 65),Z6260,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2646,Z6910,Z2646,Z2646⟩,⟨Z3823,(R Z7379 u46 46),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4356 u91 91) u120 120),Z7533,(R u68 Z171 68)⟩,⟨(R u4 Z982 4),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1964,(R (R Z6522 u47 47) u92 92),Z1964,Z1964⟩,⟨(R u57 Z2929 57),Z7056,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4732 u62 62) u126 126) u127 127),(R Z7688 u92 92),(R u68 Z372 68)⟩,⟨Z1161,(R (R (R Z5788 u62 62) u126 126) u127 127),Z1161,Z1161⟩,⟨(R Z2188 u122 122),Z6719,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3413,Z7178,Z3413,Z3413⟩⟩,⟨⟨Z600,(R (R Z4890 u78 78) u120 120),(R Z7824 u47 47),Z600⟩,⟨Z1471,(R Z6088 u46 46),Z1471,Z1471⟩,⟨Z2344,(R Z6826 u47 47),Z2344,Z2344⟩,⟨Z3635,Z7297,Z3635,Z3635⟩⟩,⟨⟨Z748,(R Z5158 u112 112),Z748,Z748⟩,⟨Z1755,Z6314,Z1755,Z1755⟩,⟨(R u124 Z2694 124),Z6927,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3881,(R Z7412 u92 92),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,Z7421,(R u1 Z5 1)⟩,⟨Z753,(R (R Z5177 u112 112) u127 127),Z753,Z753⟩,⟨Z1765,Z6330,Z1765,Z1765⟩,⟨(R Z2715 u120 120),Z6933,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4367 u91 91) u127 127),Z7552,(R u1 Z176 1)⟩,⟨(R u4 Z990 4),(R (R (R (R Z5504 u62 62) u91 91) u120 120) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1970,Z6540,Z1970,Z1970⟩,⟨(R u121 Z2939 121),Z7063,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z384,(R (R Z4740 u78 78) u103 103),(R Z7699 u92 92),Z384⟩,⟨Z1169,(R (R (R Z5812 u62 62) u120 120) u126 126),Z1169,Z1169⟩,⟨(R Z2210 u47 47),(R Z6728 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3422,(R Z7184 u46 46),Z3422,Z3422⟩⟩,⟨⟨Z619,(R (R Z4897 u78 78) u127 127),(R Z7834 u47 47),Z619⟩,⟨Z1485,Z6110,Z1485,Z1485⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R Z6835 u46 46) u92 92),(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,⟨Z3647,Z7302,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4028 u78 78),(R (R Z7441 u47 47) u92 92),(R u65 Z30 65)⟩,⟨(R Z783 u32 32),(R (R Z5221 u91 91) u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u4 Z1827 4),(R Z6390 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),(R Z6968 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z249,(R Z4499 u120 120),(R Z7582 u92 92),Z249⟩,⟨(R u117 Z1062 117),(R (R (R Z5570 u62 62) u112 112) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2040,(R Z6588 u46 46),Z2040,Z2040⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7091 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4769 u78 78) u91 91),Z7734,(R Z461 u26 26)⟩,⟨(R Z1203 u32 32),(R (R (R Z5864 u62 62) u120 120) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2233,Z6749,Z2233,Z2233⟩,⟨Z3470,Z7217,Z3470,Z3470⟩⟩,⟨⟨Z653,(R Z4972 u112 112),Z653,Z653⟩,⟨Z1565,Z6172,Z1565,Z1565⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6863,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3726,Z7337,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4143,Z7461,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u90 Z892 90),(R Z5293 u112 112),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u68 Z1863 68),(R Z6450 u92 92),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2806,(R Z6998 u47 47),Z2806,Z2806⟩⟩,⟨⟨Z303,(R (R Z4613 u62 62) u126 126),(R (R Z7627 u46 46) u47 47),Z303⟩,⟨Z1108,(R (R (R Z5691 u62 62) u112 112) u126 126),Z1108,Z1108⟩,⟨(R u121 Z2112 121),Z6636,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7125 u47 47) u92 92),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z518,(R (R Z4815 u78 78) u103 103),(R Z7766 u47 47),Z518⟩,⟨(R u121 Z1279 121),Z5998,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2266 u60 60),Z6774,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3533,Z7251,Z3533,Z3533⟩⟩,⟨⟨Z708,(R Z5029 u112 112),Z708,Z708⟩,⟨(R u96 Z1640 96),(R Z6220 u46 46),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2605,Z6892,Z2605,Z2605⟩,⟨Z3780,Z7362,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4246 u62 62) u126 126),(R Z7480 u47 47),(R u4 Z158 4)⟩,⟨Z956,(R (R Z5447 u91 91) u112 112),Z956,Z956⟩,⟨(R Z1945 u46 46),(R Z6496 u92 92),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2881 u64 64),(R Z7032 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4686 u62 62) u126 126),Z7662,(R u4 Z345 4)⟩,⟨Z1128,(R (R Z5743 u103 103) u120 120),Z1128,Z1128⟩,⟨Z2166,(R Z6680 u47 47),Z2166,Z2166⟩,⟨Z3373,(R Z7159 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4864 u78 78) u120 120),Z7797,(R u4 Z563 4)⟩,⟨Z1363,Z6050,Z1363,Z1363⟩,⟨(R Z2320 u46 46),(R Z6802 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3589,(R Z7280 u47 47),Z3589,Z3589⟩⟩,⟨⟨Z737,(R Z5072 u127 127),Z737,Z737⟩,⟨Z1712,(R Z6278 u46 46),Z1712,Z1712⟩,⟨Z2661,Z6915,Z2661,Z2661⟩,⟨Z3830,(R Z7388 u46 46),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3982 u78 78),Z7426,(R u1 Z11 1)⟩,⟨Z757,(R Z5186 u127 127),Z757,Z757⟩,⟨Z1789,(R Z6338 u47 47),Z1789,Z1789⟩,⟨(R u53 Z2729 53),Z6937,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4384,(R Z7562 u46 46),(R u65 Z202 65)⟩,⟨(R u68 Z1008 68),(R Z5528 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1974,Z6552,Z1974,Z1974⟩,⟨(R u121 Z2943 121),Z7069,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4747 u78 78) u120 120),(R Z7706 u92 92),(R u1 Z398 1)⟩,⟨Z1176,Z5823,Z1176,Z1176⟩,⟨Z2216,Z6735,Z2216,Z2216⟩,⟨Z3428,Z7190,Z3428,Z3428⟩⟩,⟨⟨Z638,(R (R Z4919 u62 62) u126 126),(R Z7840 u47 47),Z638⟩,⟨Z1497,(R Z6126 u92 92),Z1497,Z1497⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),Z6843,(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3675,Z7311,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4043 u62 62) u78 78) u126 126),Z7447,(R u65 Z34 65)⟩,⟨(R (R Z806 u78 78) u112 112),(R (R Z5233 u62 62) u126 126),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u4 Z1834 4),Z6410,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),Z6977,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z257,(R Z4524 u103 103),Z7588,Z257⟩,⟨(R u117 Z1069 117),(R (R (R Z5582 u62 62) u120 120) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2050,Z6602,Z2050,Z2050⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7101,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u90 Z469 90),(R (R Z4780 u78 78) u120 120),(R Z7738 u47 47),(R u90 Z469 90)⟩,⟨(R u96 Z1210 96),Z5958,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2237,Z6755,Z2237,Z2237⟩,⟨Z3489,(R Z7224 u47 47),Z3489,Z3489⟩⟩,⟨⟨Z658,(R Z4991 u103 103),Z658,Z658⟩,⟨Z1569,Z6182,Z1569,Z1569⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6870 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3732,(R Z7344 u92 92),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4175 u120 120),(R Z7465 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u90 Z901 90),(R (R Z5301 u62 62) u126 126),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u53 Z1874 53),Z6462,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2810 53),(R Z7006 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z315,(R (R Z4641 u62 62) u126 126),(R (R Z7639 u46 46) u92 92),Z315⟩,⟨Z1115,(R (R (R Z5715 u62 62) u103 103) u126 126),Z1115,Z1115⟩,⟨(R u121 Z2121 121),Z6646,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3327,Z7131,Z3327,Z3327⟩⟩,⟨⟨Z541,(R (R Z4825 u78 78) u127 127),(R Z7778 u46 46),Z541⟩,⟨(R u90 Z1322 90),(R Z6014 u46 46),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u124 Z2271 124),Z6780,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3546,Z7259,Z3546,Z3546⟩⟩,⟨⟨Z716,(R (R Z5041 u112 112) u127 127),Z716,Z716⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6234,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R Z2611 u122 122),Z6901,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3787,(R Z7366 u46 46),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4313 u91 91),(R Z7486 u47 47),(R u68 Z163 68)⟩,⟨(R Z968 u91 91),(R (R (R (R Z5462 u62 62) u91 91) u103 103) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1951,(R Z6506 u92 92),Z1951,Z1951⟩,⟨(R u57 Z2917 57),Z7043,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4713 u62 62) u120 120) u126 126),(R Z7674 u46 46),(R u4 Z352 4)⟩,⟨Z1135,(R (R (R Z5749 u103 103) u120 120) u127 127),Z1135,Z1135⟩,⟨Z2175,(R Z6694 u46 46),Z2175,Z2175⟩,⟨Z3380,(R (R Z7167 u46 46) u47 47),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4876 u78 78) u112 112),Z7810,(R u68 Z577 68)⟩,⟨(R (R (R Z1417 u26 26) u32 32) u60 60),Z6066,(R (R (R Z1417 u26 26) u32 32) u60 60),(R (R (R Z1417 u26 26) u32 32) u60 60)⟩,⟨Z2326,(R Z6814 u46 46),Z2326,Z2326⟩,⟨Z3595,(R (R Z7287 u46 46) u47 47),Z3595,Z3595⟩⟩,⟨⟨Z741,(R (R Z5101 u91 91) u127 127),Z741,Z741⟩,⟨Z1736,Z6286,Z1736,Z1736⟩,⟨Z2667,Z6920,Z2667,Z2667⟩,⟨Z3843,(R Z7400 u92 92),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3996 u78 78),(R Z7430 u46 46),(R u1 Z15 1)⟩,⟨Z762,(R Z5208 u91 91),Z762,Z762⟩,⟨(R Z1813 u103 103),Z6354,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2738 117),Z6941,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4413 u62 62) u126 126),Z7572,(R u65 Z212 65)⟩,⟨Z1023,(R (R Z5535 u103 103) u112 112),Z1023,Z1023⟩,⟨(R Z1998 u47 47),(R Z6556 u46 46),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R (R Z2972 u26 26) u60 60) u62 62),Z7073,(R (R (R Z2972 u26 26) u60 60) u62 62),(R (R (R Z2972 u26 26) u60 60) u62 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4753 u78 78) u91 91),(R (R Z7720 u47 47) u92 92),(R u65 Z422 65)⟩,⟨Z1180,(R (R (R Z5841 u62 62) u112 112) u126 126),Z1180,Z1180⟩,⟨Z2222,Z6739,Z2222,Z2222⟩,⟨Z3445,Z7195,Z3445,Z3445⟩⟩,⟨⟨Z644,(R Z4933 u120 120),(R (R Z7849 u46 46) u47 47),Z644⟩,⟨Z1508,Z6146,Z1508,Z1508⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),Z6848,(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3683,Z7323,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4063 u91 91),Z7451,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z849 65),(R (R Z5261 u103 103) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1848 68),Z6418,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2756 53),(R Z6984 u92 92),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4546 u62 62) u103 103) u126 126),(R Z7593 u46 46),(R Z275 u78 78)⟩,⟨Z1079,(R Z5654 u103 103),Z1079,Z1079⟩,⟨(R (R Z2078 u103 103) u112 112),Z6612,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7112,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z493,(R (R (R Z4802 u78 78) u91 91) u103 103),(R Z7744 u46 46),Z493⟩,⟨(R u96 Z1219 96),Z5970,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2241,(R Z6761 u47 47),Z2241,Z2241⟩,⟨Z3498,(R Z7235 u47 47),Z3498,Z3498⟩⟩,⟨⟨Z666,(R (R Z5005 u103 103) u112 112),Z666,Z666⟩,⟨Z1573,Z6194,Z1573,Z1573⟩,⟨Z2575,(R Z6875 u47 47),Z2575,Z2575⟩,⟨Z3739,(R (R Z7350 u47 47) u92 92),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4187 u127 127),(R Z7470 u46 46),(R u4 Z145 4)⟩,⟨Z913,(R (R (R Z5308 u62 62) u120 120) u126 126),Z913,Z913⟩,⟨(R u53 Z1891 53),Z6474,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2820 53),(R Z7018 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4657 u112 112) u120 120),Z7646,(R Z330 u103 103)⟩,⟨Z1119,(R (R Z5721 u103 103) u120 120),Z1119,Z1119⟩,⟨(R u121 Z2128 121),(R Z6661 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,Z7135,Z3341,Z3341⟩⟩,⟨⟨Z546,(R (R (R Z4847 u62 62) u78 78) u126 126),(R Z7784 u47 47),Z546⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z6022,(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨(R u124 Z2282 124),Z6784,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3575,Z7263,Z3575,Z3575⟩⟩,⟨⟨(R Z728 u47 47),(R (R (R Z5052 u62 62) u120 120) u126 126),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1659,(R Z6250 u92 92),Z1659,Z1659⟩,⟨Z2635,(R Z6906 u92 92),Z2635,Z2635⟩,⟨Z3799,Z7371,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4340 u91 91),Z7510,(R u68 Z168 68)⟩,⟨(R u4 Z976 4),(R (R (R Z5479 u62 62) u91 91) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1961,(R Z6516 u92 92),Z1961,Z1961⟩,⟨(R u57 Z2922 57),(R Z7050 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4719 u120 120) u127 127),(R Z7679 u47 47),(R u68 Z366 68)⟩,⟨Z1153,(R (R Z5773 u112 112) u127 127),Z1153,Z1153⟩,⟨(R Z2185 u122 122),Z6713,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3386,Z7175,Z3386,Z3386⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4885 u78 78) u112 112) u120 120),(R Z7820 u47 47),(R u68 Z590 68)⟩,⟨Z1450,Z6078,Z1450,Z1450⟩,⟨Z2334,Z6823,Z2334,Z2334⟩,⟨Z3613,Z7294,Z3613,Z3613⟩⟩,⟨⟨Z745,(R (R Z5136 u62 62) u126 126),Z745,Z745⟩,⟨Z1746,(R Z6306 u92 92),Z1746,Z1746⟩,⟨(R Z2690 u60 60),Z6924,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3868,Z7405,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4016 u78 78),(R Z7435 u92 92),(R u65 Z24 65)⟩,⟨Z773,(R Z5214 u91 91),Z773,Z773⟩,⟨(R Z1817 u103 103),Z6370,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2742 117),Z6961,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4419 u127 127),(R Z7578 u92 92),(R u65 Z219 65)⟩,⟨(R u117 Z1053 117),(R Z5552 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2032,Z6578,Z2032,Z2032⟩,⟨(R u57 Z3012 57),(R Z7079 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4763 u78 78),(R (R (R Z7727 u46 46) u47 47) u92 92),(R u65 Z430 65)⟩,⟨Z1189,(R (R (R (R Z5852 u62 62) u112 112) u126 126) u127 127),Z1189,Z1189⟩,⟨Z2226,(R Z6744 u46 46),Z2226,Z2226⟩,⟨Z3462,(R Z7199 u47 47),Z3462,Z3462⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4959 u91 91) u112 112),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u90 Z1531 90),(R Z6158 u47 47),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6853 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3710,(R Z7329 u47 47),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4108 u120 120),Z7456,(R u68 (R u65 Z65 65) 68)⟩,⟨Z871,(R Z5276 u127 127),Z871,Z871⟩,⟨(R u68 Z1857 68),(R Z6434 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2785 117),Z6992,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z281,(R (R Z4581 u62 62) u126 126),(R Z7601 u46 46),Z281⟩,⟨Z1099,(R (R Z5670 u62 62) u126 126),Z1099,Z1099⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6620 u47 47),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7119 u92 92),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z512,(R (R Z4808 u78 78) u91 91),(R Z7759 u46 46),Z512⟩,⟨(R u57 Z1248 57),(R Z5986 u92 92),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2249,(R Z6768 u92 92),Z2249,Z2249⟩,⟨Z3505,(R (R Z7244 u46 46) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R Z678 u46 46),(R (R (R Z5010 u62 62) u103 103) u126 126),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1593,Z6206,Z1593,Z1593⟩,⟨Z2585,Z6885,Z2585,Z2585⟩,⟨Z3759,Z7357,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4200,(R Z7475 u46 46),(R u4 Z153 4)⟩,⟨Z938,(R (R Z5424 u91 91) u112 112),Z938,Z938⟩,⟨(R u117 Z1914 117),(R Z6482 u47 47),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),Z7025,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4668 u62 62) u112 112) u126 126),Z7655,(R u4 Z335 4)⟩,⟨Z1124,(R (R (R (R Z5736 u62 62) u103 103) u112 112) u126 126),Z1124,Z1124⟩,⟨(R Z2157 u46 46),Z6666,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3355,(R Z7142 u47 47),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R (R Z4857 u62 62) u78 78) u103 103) u126 126),Z7789,(R u4 Z555 4)⟩,⟨Z1346,Z6040,Z1346,Z1346⟩,⟨Z2313,(R Z6789 u46 46),Z2313,Z2313⟩,⟨Z3583,(R Z7274 u46 46),Z3583,Z3583⟩⟩,⟨⟨Z733,Z5059,Z733,Z733⟩,⟨(R u65 Z1694 65),Z6262,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,Z6911,Z2649,Z2649⟩,⟨Z3826,(R Z7380 u47 47),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4361 u62 62) u91 91) u126 126),(R Z7535 u46 46),(R u68 Z172 68)⟩,⟨(R u4 Z984 4),(R (R (R (R Z5492 u62 62) u91 91) u112 112) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1965,(R (R Z6524 u47 47) u92 92),Z1965,Z1965⟩,⟨(R u121 Z2935 121),(R Z7057 u92 92),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4733 u78 78),(R Z7691 u92 92),(R u68 Z373 68)⟩,⟨Z1163,(R Z5796 u112 112),Z1163,Z1163⟩,⟨Z2189,Z6722,Z2189,Z2189⟩,⟨Z3415,Z7179,Z3415,Z3415⟩⟩,⟨⟨Z602,(R (R (R Z4892 u62 62) u78 78) u126 126),Z7825,Z602⟩,⟨Z1472,(R Z6090 u47 47),Z1472,Z1472⟩,⟨Z2345,(R Z6829 u92 92),Z2345,Z2345⟩,⟨Z3637,Z7298,Z3637,Z3637⟩⟩,⟨⟨Z749,(R (R Z5163 u62 62) u126 126),Z749,Z749⟩,⟨Z1760,Z6318,Z1760,Z1760⟩,⟨(R u124 Z2700 124),(R Z6928 u46 46),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3882,Z7413,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3914 u91 91),(R Z7423 u92 92),(R u1 Z8 1)⟩,⟨Z754,(R (R Z5181 u62 62) u126 126),Z754,Z754⟩,⟨Z1782,Z6332,Z1782,Z1782⟩,⟨(R u53 Z2724 53),Z6934,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4368 u91 91) u127 127),(R Z7553 u46 46),(R u1 Z180 1)⟩,⟨(R u68 Z999 68),(R (R (R (R Z5508 u62 62) u91 91) u126 126) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1971,Z6542,Z1971,Z1971⟩,⟨(R u121 Z2940 121),(R Z7064 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z387,(R Z4742 u78 78),(R Z7700 u92 92),Z387⟩,⟨Z1172,(R (R (R Z5816 u62 62) u126 126) u127 127),Z1172,Z1172⟩,⟨(R Z2212 u47 47),Z6732,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3424,(R Z7185 u47 47),Z3424,Z3424⟩⟩,⟨⟨Z621,(R (R (R (R Z4899 u62 62) u78 78) u120 120) u126 126),Z7835,Z621⟩,⟨Z1487,Z6114,Z1487,Z1487⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R Z6836 u47 47) u92 92),(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3651,(R Z7303 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4032 u78 78),(R Z7442 u92 92),(R u65 Z31 65)⟩,⟨(R Z784 u32 32),Z5225,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1828 4),Z6394,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),Z6972,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z250,(R (R Z4505 u62 62) u126 126),(R Z7583 u92 92),Z250⟩,⟨(R u117 Z1064 117),(R (R Z5571 u112 112) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2044,(R Z6590 u47 47),Z2044,Z2044⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7096 u92 92),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z462,(R (R Z4773 u78 78) u103 103),Z7735,Z462⟩,⟨(R Z1207 u32 32),(R (R (R Z5868 u62 62) u126 126) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2234,Z6751,Z2234,Z2234⟩,⟨Z3471,Z7220,Z3471,Z3471⟩⟩,⟨⟨Z654,(R Z4975 u120 120),Z654,Z654⟩,⟨Z1566,Z6174,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6864,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3727,(R Z7339 u46 46),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4164 u112 112),Z7462,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u90 Z895 90),(R (R Z5294 u112 112) u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u68 Z1864 68),Z6454,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2807 53),Z7003,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z304,(R (R Z4616 u62 62) u126 126),(R Z7633 u92 92),Z304⟩,⟨Z1110,(R (R Z5692 u112 112) u127 127),Z1110,Z1110⟩,⟨(R u121 Z2115 121),(R Z6638 u46 46),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3237 u47 47),(R Z7126 u92 92),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z526,(R (R Z4819 u78 78) u112 112),Z7770,Z526⟩,⟨(R u121 Z1280 121),Z6002,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2267 u60 60),(R Z6775 u46 46),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3540,Z7252,Z3540,Z3540⟩⟩,⟨⟨Z710,(R (R Z5034 u62 62) u126 126),Z710,Z710⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z6222 u47 47),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R Z2607 u122 122),Z6895,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3782,Z7363,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4248 u62 62) u126 126),Z7481,(R u68 Z160 68)⟩,⟨(R Z964 u91 91),(R (R (R Z5452 u62 62) u91 91) u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1946 u46 46),(R Z6498 u92 92),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2883 u64 64),(R Z7034 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4695 u120 120),Z7665,(R u4 Z346 4)⟩,⟨Z1129,(R (R (R Z5745 u62 62) u103 103) u126 126),Z1129,Z1129⟩,⟨Z2169,Z6682,Z2169,Z2169⟩,⟨Z3375,(R Z7160 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4866 u62 62) u78 78) u126 126),Z7798,(R u4 Z564 4)⟩,⟨Z1364,Z6054,Z1364,Z1364⟩,⟨Z2322,Z6808,Z2322,Z2322⟩,⟨Z3591,Z7281,Z3591,Z3591⟩⟩,⟨⟨Z738,(R Z5088 u91 91),Z738,Z738⟩,⟨Z1729,(R Z6280 u46 46),Z1729,Z1729⟩,⟨Z2663,Z6917,Z2663,Z2663⟩,⟨Z3831,(R (R Z7392 u46 46) u47 47),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3984 u78 78),Z7427,(R u1 Z12 1)⟩,⟨Z758,(R (R (R Z5188 u62 62) u120 120) u126 126),Z758,Z758⟩,⟨Z1793,(R Z6340 u47 47),Z1793,Z1793⟩,⟨(R u53 Z2735 53),Z6938,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4392,(R Z7567 u92 92),(R u65 Z206 65)⟩,⟨(R u68 Z1012 68),(R (R Z5530 u62 62) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1975,(R Z6553 u46 46),Z1975,Z1975⟩,⟨(R u121 Z2944 121),Z7070,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4749 u62 62) u78 78) u126 126),(R Z7710 u92 92),(R u65 Z415 65)⟩,⟨Z1177,(R (R Z5830 u62 62) u126 126),Z1177,Z1177⟩,⟨Z2219,Z6736,Z2219,Z2219⟩,⟨Z3430,(R Z7191 u92 92),Z3430,Z3430⟩⟩,⟨⟨Z639,(R Z4922 u91 91),(R (R Z7843 u46 46) u47 47),Z639⟩,⟨Z1498,Z6130,Z1498,Z1498⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z6844 u46 46),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3677,(R Z7316 u46 46),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4044 u62 62) u78 78) u126 126),Z7448,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u1 Z814 1),(R Z5234 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1836 4),Z6412,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2752 117),(R Z6978 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z258,(R (R Z4528 u103 103) u112 112),Z7589,Z258⟩,⟨Z1070,(R (R Z5583 u120 120) u127 127),Z1070,Z1070⟩,⟨Z2053,Z6606,Z2053,Z2053⟩,⟨(R u124 Z3086 124),(R Z7107 u92 92),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4782 u62 62) u78 78) u126 126),Z7739,(R u90 Z476 90)⟩,⟨Z1211,Z5960,Z1211,Z1211⟩,⟨Z2238,Z6758,Z2238,Z2238⟩,⟨Z3491,Z7228,Z3491,Z3491⟩⟩,⟨⟨Z660,(R Z4995 u112 112),Z660,Z660⟩,⟨Z1570,Z6184,Z1570,Z1570⟩,⟨Z2560,(R Z6871 u47 47),Z2560,Z2560⟩,⟨Z3733,(R Z7347 u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4181 u62 62) u126 126),Z7466,(R u68 (R u65 Z118 65) 68)⟩,⟨Z903,(R Z5303 u120 120),Z903,Z903⟩,⟨(R u53 Z1879 53),Z6466,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2817 53),Z7007,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z321,(R (R Z4644 u62 62) u126 126),(R (R Z7640 u47 47) u92 92),Z321⟩,⟨Z1116,(R (R Z5718 u103 103) u112 112),Z1116,Z1116⟩,⟨(R u121 Z2123 121),Z6654,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3331,Z7132,Z3331,Z3331⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4838 u78 78) u103 103),(R Z7779 u47 47),(R Z543 u91 91)⟩,⟨(R u90 Z1331 90),(R Z6016 u46 46),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2272,Z6781,Z2272,Z2272⟩,⟨Z3547,Z7260,Z3547,Z3547⟩⟩,⟨⟨Z717,Z5042,Z717,Z717⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6236,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2613,Z6902,Z2613,Z2613⟩,⟨Z3789,(R Z7367 u47 47),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4315 u91 91),(R Z7490 u92 92),(R u68 Z164 68)⟩,⟨(R Z969 u91 91),(R (R (R Z5471 u62 62) u91 91) u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1954,(R Z6510 u92 92),Z1954,Z1954⟩,⟨(R u57 Z2918 57),Z7044,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4714 u62 62) u120 120) u126 126),(R Z7675 u47 47),(R u4 Z353 4)⟩,⟨Z1137,(R (R (R (R Z5752 u62 62) u103 103) u126 126) u127 127),Z1137,Z1137⟩,⟨Z2177,(R Z6696 u46 46),Z2177,Z2177⟩,⟨Z3382,(R Z7168 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4881 u62 62) u78 78) u126 126),(R (R Z7812 u46 46) u47 47),(R u68 Z581 68)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6068,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2328,Z6819,Z2328,Z2328⟩,⟨Z3596,(R Z7288 u46 46),Z3596,Z3596⟩⟩,⟨⟨Z742,(R Z5108 u112 112),Z742,Z742⟩,⟨Z1738,Z6294,Z1738,Z1738⟩,⟨Z2670,(R Z6921 u92 92),Z2670,Z2670⟩,⟨Z3854,Z7401,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4003 u78 78),(R Z7431 u47 47),(R u1 Z18 1)⟩,⟨Z765,(R Z5210 u91 91),Z765,Z765⟩,⟨(R Z1814 u103 103),(R Z6358 u92 92),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2739 117),(R Z6942 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4414 u62 62) u126 126),(R Z7574 u46 46),(R u65 Z213 65)⟩,⟨(R u53 Z1027 53),(R (R Z5538 u103 103) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2001 u47 47),(R Z6560 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2999,Z7076,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z424 65),(R Z4754 u78 78),(R Z7721 u92 92),(R u65 Z424 65)⟩,⟨Z1181,(R (R (R Z5845 u62 62) u112 112) u126 126),Z1181,Z1181⟩,⟨Z2223,Z6740,Z2223,Z2223⟩,⟨Z3446,Z7196,Z3446,Z3446⟩⟩,⟨⟨Z645,(R (R Z4935 u62 62) u126 126),Z645,Z645⟩,⟨(R (R Z1521 u26 26) u32 32),Z6150,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2472,Z6850,Z2472,Z2472⟩,⟨Z3684,Z7324,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4080 u103 103),Z7453,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z851 65),(R (R (R Z5266 u62 62) u103 103) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1851 68),Z6422,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2757 53),(R Z6986 u92 92),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4547 u62 62) u103 103) u126 126),(R Z7594 u47 47),(R Z276 u78 78)⟩,⟨Z1087,(R (R Z5656 u103 103) u112 112),Z1087,Z1087⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6614 u46 46),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7114 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z499,(R (R Z4804 u78 78) u91 91),(R Z7750 u46 46),Z499⟩,⟨(R u96 Z1222 96),Z5974,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2242,Z6764,Z2242,Z2242⟩,⟨Z3500,(R Z7238 u92 92),Z3500,Z3500⟩⟩,⟨⟨Z669,(R Z5006 u103 103),Z669,Z669⟩,⟨(R u96 Z1581 96),Z6198,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2576,(R (R Z6878 u46 46) u47 47),Z2576,Z2576⟩,⟨Z3741,Z7353,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4195 u91 91),(R Z7471 u47 47),(R u4 Z146 4)⟩,⟨Z917,(R (R Z5309 u120 120) u127 127),Z917,Z917⟩,⟨(R u117 Z1903 117),Z6476,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2821 53),(R Z7019 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z332 u103 103),(R (R Z4659 u112 112) u120 120),Z7647,(R Z332 u103 103)⟩,⟨Z1121,(R (R (R Z5723 u62 62) u103 103) u126 126),Z1121,Z1121⟩,⟨Z2136,(R Z6662 u47 47),Z2136,Z2136⟩,⟨Z3351,Z7139,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4852 u78 78) u103 103) u112 112),Z7785,(R u4 Z548 4)⟩,⟨(R (R u90 Z1339 90) u122 122),Z6034,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u124 Z2284 124),Z6785,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3579,Z7265,Z3579,Z3579⟩⟩,⟨⟨(R Z729 u47 47),(R (R Z5053 u120 120) u127 127),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u1 Z1663 1),Z6254,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,Z6907,Z2639,Z2639⟩,⟨Z3801,(R Z7373 u46 46),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4344 u91 91) u112 112),(R Z7513 u92 92),(R u68 Z169 68)⟩,⟨(R u4 Z978 4),(R (R (R Z5486 u62 62) u91 91) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1962,(R (R Z6518 u46 46) u92 92),Z1962,Z1962⟩,⟨(R u57 Z2926 57),Z7053,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4720 u120 120) u127 127),(R (R Z7682 u46 46) u47 47),(R u68 Z367 68)⟩,⟨Z1155,(R (R Z5781 u62 62) u126 126),Z1155,Z1155⟩,⟨(R Z2186 u122 122),Z6716,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3390,Z7176,Z3390,Z3390⟩⟩,⟨⟨(R Z595 u92 92),(R (R (R (R Z4887 u62 62) u78 78) u112 112) u126 126),Z7821,(R Z595 u92 92)⟩,⟨Z1469,Z6082,Z1469,Z1469⟩,⟨Z2336,Z6824,Z2336,Z2336⟩,⟨Z3620,Z7295,Z3620,Z3620⟩⟩,⟨⟨Z746,(R (R (R Z5146 u62 62) u103 103) u126 126),Z746,Z746⟩,⟨Z1749,(R Z6308 u92 92),Z1749,Z1749⟩,⟨(R Z2691 u60 60),Z6925,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3875,(R Z7407 u46 46),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4021 u78 78) u112 112),(R Z7438 u92 92),(R u65 Z25 65)⟩,⟨(R Z779 u32 32),(R (R Z5215 u91 91) u112 112),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1818,Z6374,Z1818,Z1818⟩,⟨(R u117 Z2743 117),Z6965,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z225,(R Z4420 u127 127),(R Z7579 u92 92),Z225⟩,⟨(R u117 Z1056 117),(R (R Z5557 u62 62) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2033,Z6582,Z2033,Z2033⟩,⟨(R u57 Z3013 57),Z7080,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4764 u78 78) u120 120),(R (R Z7728 u46 46) u92 92),(R u65 Z431 65)⟩,⟨Z1192,(R (R Z5855 u62 62) u126 126),Z1192,Z1192⟩,⟨Z2228,(R Z6745 u47 47),Z2228,Z2228⟩,⟨Z3465,Z7200,Z3465,Z3465⟩⟩,⟨⟨(R Z649 u78 78),(R (R (R Z4964 u62 62) u91 91) u126 126),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u96 (R u90 Z1537 90) 96),(R Z6160 u47 47),(R u96 (R u90 Z1537 90) 96),(R u96 (R u90 Z1537 90) 96)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6854,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3712,Z7333,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4113 u62 62) u126 126),(R Z7457 u46 46),Z88⟩,⟨(R Z885 u26 26),(R (R Z5290 u62 62) u126 126),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1859 68),(R Z6436 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2786 117),Z6995,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z291,(R (R Z4584 u62 62) u126 126),(R Z7602 u47 47),Z291⟩,⟨Z1101,(R Z5676 u120 120),Z1101,Z1101⟩,⟨(R u57 Z2086 57),Z6622,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7122 u92 92),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z514,(R (R (R Z4809 u78 78) u91 91) u120 120),(R Z7760 u47 47),Z514⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5990,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2263 u60 60),Z6769,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3527,(R (R Z7245 u47 47) u92 92),Z3527,Z3527⟩⟩,⟨⟨Z705,(R (R Z5019 u62 62) u126 126),Z705,Z705⟩,⟨(R (R Z1605 u91 91) u127 127),Z6210,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2598,Z6886,Z2598,Z2598⟩,⟨Z3761,(R Z7358 u46 46),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4224,(R Z7476 u47 47),(R u4 Z154 4)⟩,⟨Z940,(R (R (R Z5429 u62 62) u91 91) u126 126),Z940,Z940⟩,⟨(R u117 Z1917 117),(R Z6484 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2866,(R Z7027 u46 46),Z2866,Z2866⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4672 u112 112) u127 127),(R Z7656 u46 46),(R u4 Z339 4)⟩,⟨Z1125,(R (R (R Z5737 u103 103) u112 112) u127 127),Z1125,Z1125⟩,⟨(R Z2158 u46 46),(R Z6674 u46 46),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3357,Z7143,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4858 u78 78) u103 103) u127 127),(R (R Z7791 u46 46) u47 47),(R u4 Z557 4)⟩,⟨Z1347,Z6042,Z1347,Z1347⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6790 u47 47),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3585,(R Z7275 u47 47),Z3585,Z3585⟩⟩,⟨⟨Z734,Z5065,Z734,Z734⟩,⟨(R u65 Z1698 65),Z6266,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z6912,Z2658,Z2658⟩,⟨Z3827,Z7383,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4362 u62 62) u91 91) u126 126),Z7540,(R u68 Z173 68)⟩,⟨(R u4 Z986 4),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1966,(R Z6526 u92 92),Z1966,Z1966⟩,⟨(R u121 Z2936 121),Z7058,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4734 u78 78),(R Z7692 u92 92),(R u68 Z377 68)⟩,⟨Z1164,(R Z5797 u112 112),Z1164,Z1164⟩,⟨Z2193,Z6725,Z2193,Z2193⟩,⟨Z3417,Z7181,Z3417,Z3417⟩⟩,⟨⟨Z603,(R (R Z4893 u78 78) u127 127),(R (R Z7827 u46 46) u47 47),Z603⟩,⟨Z1473,(R Z6092 u47 47),Z1473,Z1473⟩,⟨Z2346,(R Z6830 u92 92),Z2346,Z2346⟩,⟨Z3639,Z7299,Z3639,Z3639⟩⟩,⟨⟨Z750,(R (R Z5170 u62 62) u126 126),Z750,Z750⟩,⟨Z1761,Z6320,Z1761,Z1761⟩,⟨(R u124 Z2701 124),(R Z6929 u47 47),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3883,Z7414,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3959 u120 120),Z7424,(R u1 Z9 1)⟩,⟨Z755,(R Z5182 u127 127),Z755,Z755⟩,⟨Z1787,(R Z6334 u46 46),Z1787,Z1787⟩,⟨(R u53 Z2725 53),(R Z6935 u92 92),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4377 u103 103),(R Z7554 u47 47),(R u1 Z186 1)⟩,⟨(R u68 Z1002 68),(R Z5521 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1972,Z6546,Z1972,Z1972⟩,⟨(R u121 Z2941 121),(R Z7065 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4744 u78 78) u112 112),(R (R Z7701 u46 46) u92 92),(R u1 Z389 1)⟩,⟨Z1174,(R (R Z5819 u112 112) u120 120),Z1174,Z1174⟩,⟨(R Z2214 u47 47),Z6733,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3425,Z7186,Z3425,Z3425⟩⟩,⟨⟨Z625,(R (R (R Z4900 u78 78) u120 120) u127 127),(R (R Z7837 u46 46) u47 47),Z625⟩,⟨Z1495,Z6118,Z1495,Z1495⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),Z6839,(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,⟨Z3671,(R Z7304 u47 47),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4035 u78 78) u120 120),Z7444,(R u65 Z32 65)⟩,⟨(R u96 Z790 96),(R Z5228 u112 112),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u4 Z1831 4),Z6402,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),Z6973,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z251,(R (R Z4506 u62 62) u126 126),(R (R Z7584 u46 46) u92 92),Z251⟩,⟨(R u117 Z1065 117),(R (R Z5575 u62 62) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2046,(R Z6592 u47 47),Z2046,Z2046⟩,⟨(R u121 Z3039 121),Z7097,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4777 u78 78) u112 112),Z7736,(R Z464 u26 26)⟩,⟨(R Z1208 u32 32),(R (R (R (R Z5871 u62 62) u120 120) u126 126) u127 127),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2235,(R Z6753 u92 92),Z2235,Z2235⟩,⟨Z3472,Z7221,Z3472,Z3472⟩⟩,⟨⟨Z655,(R (R Z4977 u62 62) u126 126),Z655,Z655⟩,⟨Z1567,Z6176,Z1567,Z1567⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6865 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3729,(R Z7340 u47 47),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4167,Z7463,(R u68 (R u65 Z115 65) 68)⟩,⟨Z897,(R (R (R Z5296 u62 62) u112 112) u126 126),Z897,Z897⟩,⟨Z1865,Z6458,Z1865,Z1865⟩,⟨(R u53 Z2808 53),Z7004,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z306,(R Z4624 u112 112),(R Z7634 u92 92),Z306⟩,⟨Z1113,(R (R (R Z5703 u62 62) u120 120) u126 126),Z1113,Z1113⟩,⟨(R u121 Z2117 121),(R Z6642 u47 47),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,Z7128,Z3317,Z3317⟩⟩,⟨⟨Z532,(R (R Z4822 u78 78) u120 120),(R Z7772 u46 46),Z532⟩,⟨(R u90 Z1319 90),Z6006,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2268 u60 60),(R Z6776 u47 47),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3543,(R Z7253 u46 46),Z3543,Z3543⟩⟩,⟨⟨Z711,(R (R Z5038 u112 112) u120 120),Z711,Z711⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z6224 u47 47),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R Z2608 u122 122),(R Z6897 u46 46),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3784,Z7364,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4249 u127 127),(R (R Z7483 u46 46) u47 47),(R u68 Z161 68)⟩,⟨Z966,(R (R Z5453 u91 91) u127 127),Z966,Z966⟩,⟨(R Z1948 u46 46),(R Z6500 u92 92),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2914 57),Z7038,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4696 u120 120),Z7667,(R u4 Z347 4)⟩,⟨Z1132,(R (R Z5746 u103 103) u127 127),Z1132,Z1132⟩,⟨Z2171,(R (R Z6690 u46 46) u47 47),Z2171,Z2171⟩,⟨Z3376,(R Z7163 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4869 u78 78) u112 112),Z7803,(R u4 Z566 4)⟩,⟨Z1367,(R Z6058 u92 92),Z1367,Z1367⟩,⟨Z2323,Z6809,Z2323,Z2323⟩,⟨Z3593,(R Z7283 u46 46),Z3593,Z3593⟩⟩,⟨⟨Z739,(R (R Z5095 u91 91) u112 112),Z739,Z739⟩,⟨Z1734,(R Z6282 u47 47),Z1734,Z1734⟩,⟨Z2665,Z6918,Z2665,Z2665⟩,⟨Z3835,(R Z7393 u46 46),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3989 u78 78) u91 91),Z7428,(R u1 Z13 1)⟩,⟨Z759,(R (R Z5189 u120 120) u127 127),Z759,Z759⟩,⟨Z1799,Z6342,Z1799,Z1799⟩,⟨(R u53 Z2736 53),Z6939,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4407 u120 120),Z7568,(R u65 Z207 65)⟩,⟨(R u68 Z1015 68),(R Z5532 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1976,(R Z6554 u46 46),Z1976,Z1976⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7071 u92 92),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4750 u78 78) u127 127),(R (R Z7714 u46 46) u92 92),(R u65 Z418 65)⟩,⟨Z1178,(R (R (R Z5833 u62 62) u120 120) u126 126),Z1178,Z1178⟩,⟨Z2220,(R Z6737 u92 92),Z2220,Z2220⟩,⟨Z3441,Z7192,Z3441,Z3441⟩⟩,⟨⟨Z640,Z4923,(R Z7844 u46 46),Z640⟩,⟨Z1499,Z6138,Z1499,Z1499⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6845 u47 47),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3680,(R Z7321 u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4048 u78 78) u127 127),(R Z7449 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z840 65),(R Z5247 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),Z6414,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,(R Z6979 u47 47),Z2753,Z2753⟩⟩,⟨⟨Z264,(R (R Z4539 u103 103) u120 120),Z7591,Z264⟩,⟨Z1076,(R (R (R Z5586 u62 62) u126 126) u127 127),Z1076,Z1076⟩,⟨Z2055,Z6608,Z2055,Z2055⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7108,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u90 Z482 90),(R (R Z4783 u78 78) u127 127),Z7742,(R u90 Z482 90)⟩,⟨(R u96 Z1213 96),Z5962,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2239,Z6759,Z2239,Z2239⟩,⟨Z3493,Z7229,Z3493,Z3493⟩⟩,⟨⟨Z663,(R Z4998 u120 120),Z663,Z663⟩,⟨Z1571,Z6186,Z1571,Z1571⟩,⟨Z2572,Z6872,Z2572,Z2572⟩,⟨Z3735,(R Z7348 u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z4182 u62 62) u126 126),Z7468,(R u4 Z143 4)⟩,⟨(R u90 Z905 90),(R (R Z5305 u62 62) u126 126),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u53 Z1885 53),Z6470,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),Z7009,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z328,(R Z4648 u127 127),(R Z7641 u92 92),Z328⟩,⟨Z1117,(R Z5719 u103 103),Z1117,Z1117⟩,⟨(R u121 Z2125 121),(R Z6658 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3337,(R Z7133 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4842 u78 78) u112 112),Z7782,(R Z544 u91 91)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),(R Z6018 u47 47),(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,⟨(R u124 Z2276 124),(R Z6782 u92 92),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3548,(R Z7261 u46 46),Z3548,Z3548⟩⟩,⟨⟨Z719,(R (R Z5045 u62 62) u126 126),Z719,Z719⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6238,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2623,Z6904,Z2623,Z2623⟩,⟨Z3792,Z7368,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4316 u91 91),Z7506,(R u68 Z165 68)⟩,⟨Z970,(R (R Z5474 u91 91) u112 112),Z970,Z970⟩,⟨Z1955,(R Z6512 u92 92),Z1955,Z1955⟩,⟨(R u57 Z2920 57),Z7047,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4715 u62 62) u120 120) u126 126),Z7676,(R u68 Z361 68)⟩,⟨Z1146,(R (R Z5759 u62 62) u126 126),Z1146,Z1146⟩,⟨Z2180,(R Z6702 u47 47),Z2180,Z2180⟩,⟨Z3384,(R Z7170 u47 47),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4883 u78 78) u112 112),Z7818,(R u68 Z583 68)⟩,⟨(R (R (R Z1420 u26 26) u32 32) u60 60),Z6070,(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R (R Z1420 u26 26) u32 32) u60 60)⟩,⟨Z2330,Z6820,Z2330,Z2330⟩,⟨Z3599,(R Z7290 u47 47),Z3599,Z3599⟩⟩,⟨⟨Z743,(R (R Z5113 u62 62) u126 126),Z743,Z743⟩,⟨Z1743,Z6298,Z1743,Z1743⟩,⟨Z2672,Z6922,Z2672,Z2672⟩,⟨Z3861,Z7402,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4004 u78 78),Z7432,(R u65 Z20 65)⟩,⟨Z767,(R (R Z5211 u91 91) u103 103),Z767,Z767⟩,⟨Z1815,Z6362,Z1815,Z1815⟩,⟨(R u117 Z2740 117),(R Z6943 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4415 u62 62) u126 126),(R Z7575 u47 47),(R u65 Z214 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z5540 u62 62) u103 103) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2003 u47 47),Z6570,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z3010 57),Z7077,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4757 u78 78) u103 103),(R (R Z7723 u46 46) u92 92),(R u65 Z427 65)⟩,⟨Z1182,(R (R (R (R Z5848 u62 62) u112 112) u120 120) u126 126),Z1182,Z1182⟩,⟨Z2224,Z6742,Z2224,Z2224⟩,⟨Z3452,Z7197,Z3452,Z3452⟩⟩,⟨⟨(R Z646 u78 78),(R Z4936 u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R Z6154 u46 46),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6851,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3686,Z7327,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4105 u120 120),Z7454,(R u68 (R u65 Z63 65) 68)⟩,⟨Z859,(R (R Z5267 u103 103) u127 127),Z859,Z859⟩,⟨(R u68 Z1853 68),Z6426,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2759 53),(R (R Z6988 u46 46) u92 92),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4548 u62 62) u103 103) u126 126),Z7599,(R Z279 u78 78)⟩,⟨Z1088,(R (R (R Z5661 u62 62) u103 103) u126 126),Z1088,Z1088⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R Z6616 u46 46),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7115 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z500,(R (R Z4805 u78 78) u91 91),(R Z7755 u46 46),Z500⟩,⟨(R Z1231 u120 120),Z5978,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2243,Z6766,Z2243,Z2243⟩,⟨Z3501,(R Z7242 u92 92),Z3501,Z3501⟩⟩,⟨⟨(R Z674 u46 46),(R Z5007 u103 103),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u96 Z1582 96),Z6200,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2581,(R Z6879 u46 46),Z2581,Z2581⟩,⟨Z3756,Z7354,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4196 u91 91),Z7472,(R u4 Z147 4)⟩,⟨Z926,(R (R (R Z5312 u62 62) u126 126) u127 127),Z926,Z926⟩,⟨(R u117 Z1905 117),(R Z6478 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2822 53),(R Z7023 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z333 u103 103),(R (R (R Z4665 u62 62) u112 112) u126 126),(R Z7648 u46 46),(R Z333 u103 103)⟩,⟨Z1122,(R Z5727 u103 103),Z1122,Z1122⟩,⟨Z2150,(R Z6663 u47 47),Z2150,Z2150⟩,⟨Z3352,Z7140,Z3352,Z3352⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4854 u78 78) u103 103),(R Z7787 u46 46),(R u4 Z551 4)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),Z6036,(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R (R u90 Z1340 90) u92 92) u122 122)⟩,⟨(R Z2290 u112 112),Z6787,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3581,(R Z7269 u47 47),Z3581,Z3581⟩⟩,⟨⟨(R Z731 u47 47),(R (R (R Z5056 u62 62) u126 126) u127 127),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R u1 Z1672 1),Z6258,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2645,Z6908,Z2645,Z2645⟩,⟨Z3806,Z7377,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4355 u91 91) u120 120),(R (R Z7518 u46 46) u92 92),(R u68 Z170 68)⟩,⟨(R u4 Z980 4),(R (R Z5488 u91 91) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1963,(R (R Z6520 u46 46) u92 92),Z1963,Z1963⟩,⟨(R u57 Z2928 57),Z7055,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4730 u62 62) u126 126) u127 127),(R Z7685 u47 47),(R u68 Z371 68)⟩,⟨Z1158,(R (R (R Z5784 u62 62) u120 120) u126 126),Z1158,Z1158⟩,⟨(R Z2187 u122 122),Z6718,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3412,(R Z7177 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z599,(R (R (R Z4888 u78 78) u112 112) u127 127),(R Z7823 u46 46),Z599⟩,⟨Z1470,(R Z6086 u46 46),Z1470,Z1470⟩,⟨Z2342,(R Z6825 u46 46),Z2342,Z2342⟩,⟨Z3633,(R Z7296 u92 92),Z3633,Z3633⟩⟩,⟨⟨Z747,(R (R Z5155 u62 62) u126 126),Z747,Z747⟩,⟨Z1750,Z6310,Z1750,Z1750⟩,⟨(R Z2692 u60 60),Z6926,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3880,Z7411,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4023 u78 78) u112 112),(R Z7439 u92 92),(R u65 Z28 65)⟩,⟨Z780,(R (R Z5218 u91 91) u120 120),Z780,Z780⟩,⟨(R u4 Z1822 4),Z6378,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),Z6966,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z228,(R Z4469 u103 103),(R Z7580 u92 92),Z228⟩,⟨(R u117 Z1058 117),(R Z5559 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2036,Z6584,Z2036,Z2036⟩,⟨(R u57 Z3014 57),Z7087,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z436,(R (R (R Z4766 u62 62) u78 78) u126 126),(R (R Z7730 u47 47) u92 92),Z436⟩,⟨Z1195,(R (R (R Z5858 u62 62) u120 120) u126 126),Z1195,Z1195⟩,⟨Z2230,Z6746,Z2230,Z2230⟩,⟨Z3467,Z7209,Z3467,Z3467⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4965 u91 91) u127 127),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1553,Z6162,Z1553,Z1553⟩,⟨Z2507,Z6857,Z2507,Z2507⟩,⟨Z3719,Z7334,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4116 u62 62) u126 126),(R Z7458 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨Z887,(R Z5291 u127 127),Z887,Z887⟩,⟨(R u68 Z1860 68),(R Z6438 u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2789 117),Z6996,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z301,(R Z4588 u127 127),(R Z7619 u46 46),Z301⟩,⟨Z1103,(R (R Z5678 u62 62) u126 126),Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z6630,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3233 u64 64),(R Z7123 u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z515,(R (R (R (R Z4811 u62 62) u78 78) u91 91) u126 126),(R (R Z7763 u46 46) u47 47),Z515⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5994,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2264,Z6770,Z2264,Z2264⟩,⟨Z3530,Z7248,Z3530,Z3530⟩⟩,⟨⟨Z706,(R Z5022 u112 112),Z706,Z706⟩,⟨(R u96 Z1635 96),Z6214,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2599,Z6888,Z2599,Z2599⟩,⟨Z3762,(R Z7359 u47 47),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4228 u112 112),Z7477,(R u4 Z156 4)⟩,⟨Z941,(R (R Z5430 u91 91) u127 127),Z941,Z941⟩,⟨Z1924,Z6486,Z1924,Z1924⟩,⟨Z2878,(R Z7028 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z340 4),Z4674,(R Z7657 u47 47),(R u4 Z340 4)⟩,⟨Z1126,(R (R Z5739 u103 103) u120 120),Z1126,Z1126⟩,⟨(R Z2162 u46 46),(R Z6676 u46 46),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3359,Z7146,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z560 4),(R Z4859 u78 78),(R Z7792 u46 46),(R u4 Z560 4)⟩,⟨Z1349,Z6044,Z1349,Z1349⟩,⟨(R (R Z2318 u46 46) u47 47),Z6791,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3586,Z7278,Z3586,Z3586⟩⟩,⟨⟨Z735,(R Z5069 u120 120),Z735,Z735⟩,⟨(R u65 Z1700 65),Z6270,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R Z6913 u46 46),Z2659,Z2659⟩,⟨Z3828,(R Z7384 u46 46),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4363 u62 62) u91 91) u126 126),Z7541,(R u68 Z174 68)⟩,⟨(R u4 Z987 4),(R Z5494 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1967,Z6534,Z1967,Z1967⟩,⟨(R u121 Z2937 121),Z7059,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4736 u78 78) u91 91),(R (R Z7693 u46 46) u92 92),(R u68 Z378 68)⟩,⟨Z1165,(R (R Z5798 u112 112) u120 120),Z1165,Z1165⟩,⟨Z2198,Z6726,Z2198,Z2198⟩,⟨Z3418,Z7182,Z3418,Z3418⟩⟩,⟨⟨Z609,(R (R Z4894 u78 78) u120 120),(R Z7828 u46 46),Z609⟩,⟨Z1476,Z6094,Z1476,Z1476⟩,⟨Z2347,(R Z6833 u92 92),Z2347,Z2347⟩,⟨Z3641,Z7300,Z3641,Z3641⟩⟩,⟨⟨Z751,(R Z5173 u112 112),Z751,Z751⟩,⟨Z1762,Z6322,Z1762,Z1762⟩,⟨(R u124 Z2706 124),Z6930,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3884,Z7418,Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35592 ok35592)
