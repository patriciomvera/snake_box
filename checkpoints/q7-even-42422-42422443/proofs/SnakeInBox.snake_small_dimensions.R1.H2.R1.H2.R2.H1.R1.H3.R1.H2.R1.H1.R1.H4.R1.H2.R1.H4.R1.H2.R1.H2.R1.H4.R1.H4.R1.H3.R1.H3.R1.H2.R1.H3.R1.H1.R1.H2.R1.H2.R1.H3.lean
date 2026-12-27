import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s11144 : Store4 := (node (node (node (node (node (lf 90117) (lf 1414164371881812010) (lf 1139548160517701820) (lf 1130506870898262042)) (node (lf 2214731789) (lf 14564270277) (lf 3490135) (lf 8191075026037589147668)) (node (lf 158331889188880) (lf 9224362949183415074970) (lf 126452897726542) (lf 158331889188880)) (node (lf 7010555477762724118670) (lf 2056363) (lf 9371783753541599313964) (lf 7010555477762724118670))) (node (node (lf 303109) (lf 103916399665325) (lf 16712081633) (lf 138003474546720)) (node (lf 10403111059) (lf 8707854107422429315212) (lf 3252619) (lf 8191075029336124031002)) (node (lf 8486322021408760414342) (lf 69825364451415) (lf 1135043454599921784) (lf 8486322021408760414342)) (node (lf 11879686313) (lf 8523735143) (lf 112155823816780) (lf 11879686313))) (node (node (lf 204807) (lf 140200551833775) (lf 3195157) (lf 1130525564877914172)) (node (lf 2214797335) (lf 14698569923) (lf 12214919222) (lf 8191327249606954909756)) (node (lf 11745468587) (lf 15906709669) (lf 119860458373196) (lf 11745468587)) (node (lf 3825639445) (lf 2056439) (lf 1144050653250650190) (lf 3825639445))) (node (node (lf 7379454317793767374980) (lf 56630687948871) (lf 3244337) (lf 6051252709085342334988)) (node (lf 10805797013) (lf 1777753) (lf 17046757502) (lf 10805797013)) (node (lf 130303739076749) (lf 1908841) (lf 131956025983066) (lf 130303739076749)) (node (lf 135802505322647) (lf 17114783959) (lf 1130488178797658132) (lf 135802505322647)))) (node (node (node (lf 155659) (lf 9224227824150620029082) (lf 210015244501054) (lf 138003474497562)) (node (lf 5436088337) (lf 6107537483) (lf 3490139) (lf 8191093041535610290198)) (node (lf 11476983971) (lf 14832853197) (lf 119855827861588) (lf 11476983971)) (node (lf 1450033) (lf 7584194637) (lf 1135006070466002996) (lf 1450033))) (node (node (lf 1351813) (lf 1548469) (lf 1144052860462170336) (lf 1130525563401519142)) (node (lf 10182836929063844724740) (lf 1712209) (lf 3375485) (lf 7969786161343779700768)) (node (lf 3288670245) (lf 139653010940118) (lf 138550143057966) (lf 3288670245)) (node (lf 12282405043) (lf 8523735087) (lf 1080976068271833164) (lf 12282405043))) (node (node (lf 335877) (lf 1548449) (lf 3211543) (lf 1130517868967493702)) (node (lf 3825475609) (lf 119311441748119) (lf 1106004) (lf 3825475609)) (node (lf 12550791339) (lf 15839592612) (lf 15033172046) (lf 12550791339)) (node (lf 103915996881045) (lf 2056371) (lf 8265123247394833252438) (lf 103915996881045))) (node (node (lf 13624270987) (lf 8486466154191170060422) (lf 3227961) (lf 8191029986742780477454)) (node (lf 14832328853) (lf 53332287332377) (lf 1080958476085460999) (lf 14832328853)) (node (lf 8707655931444491223180) (lf 909421) (lf 136354475212896) (lf 8707655931444491223180)) (node (lf 9076626847213796245654) (lf 16577650871) (lf 1130512368053829652) (lf 9076626847213796245654)))) (node (node (node (lf 1204363) (lf 33539064504365) (lf 9408965512754617893054) (lf 1130500274231050272)) (node (lf 14026940559) (lf 14698504331) (lf 3514795) (lf 8191201127926667378710)) (node (lf 12148121765) (lf 1826911) (lf 1117010364392734806) (lf 12148121765)) (node (lf 11215841098488869093392) (lf 16175177901) (lf 8265123228703135580212) (lf 11215841098488869093392))) (node (node (lf 319495) (lf 1564735) (lf 3211529) (lf 1130512370469748792)) (node (lf 10256632912558071889926) (lf 101553901283135817486237712) (lf 3383707) (lf 7969840204539308245024)) (node (lf 11879653543) (lf 53332689952801) (lf 138550679928886) (lf 11879653543)) (node (lf 12282388643) (lf 17114718383) (lf 1008923970718318670) (lf 12282388643))) (node (node (lf 1253511) (lf 855787295642878112) (lf 3178785) (lf 1130525566220091472)) (node (lf 12416393367) (lf 122609976631447) (lf 16107044871) (lf 12416393367)) (node (lf 1417261) (lf 1612349146718330918) (lf 14630469716) (lf 1417261)) (node (lf 1499191) (lf 991317) (lf 9371954915616207143002) (lf 1499191))) (node (node (lf 13758734477) (lf 5973352521) (lf 3309885) (lf 6051252713483388846100)) (node (lf 14832378005) (lf 1008925627905540248) (lf 95666571952174) (lf 14832378005)) (node (lf 1433647) (lf 614443) (lf 136355548954736) (lf 1433647)) (node (lf 11511308765289750265880) (lf 16711884985) (lf 1130525562193559572) (lf 11511308765289750265880)))) (node (node (node (lf 1597603) (lf 1423171021246464044) (lf 2089185) (lf 1130511269347491872)) (node (lf 1543675923) (lf 12249124497688531337228) (lf 3285391) (lf 8191291199919214952470)) (node (lf 127005875298467) (lf 53332690001999) (lf 1135026961925505114) (lf 127005875298467)) (node (lf 11879702701) (lf 16980484301) (lf 981884780365332534) (lf 11879702701))) (node (node (lf 1368199) (lf 69823216672815) (lf 3244301) (lf 1130525564609478712)) (node (lf 963853893275631750) (lf 8855446076609772716176) (lf 3506559) (lf 8191327234213792120864)) (node (lf 15637749925) (lf 1585320401457250336) (lf 123157785346106) (lf 15637749925)) (node (lf 1482805) (lf 13577312605488510795824) (lf 1135026961187029070) (lf 1482805))) (node (node (lf 1384593) (lf 13624729795) (lf 3227941) (lf 138003609256030)) (node (lf 14564139161) (lf 9076798002144061571222) (lf 16912523388) (lf 14564139161)) (node (lf 97318390243469) (lf 1108016365787996358) (lf 16912449620) (lf 97318390243469)) (node (lf 105015777091735) (lf 696373) (lf 1130517865075179532) (lf 105015777091735))) (node (node (lf 95667109314694) (lf 14027399367) (lf 3457357) (lf 7231844334202947633172)) (node (lf 14832607381) (lf 190221820584010) (lf 102263641767994) (lf 14832607381)) (node (lf 97318524477583) (lf 1941675) (lf 139654889193596) (lf 97318524477583)) (node (lf 136901614297269) (lf 2056411) (lf 138003474464790) (lf 136901614297269))))) (node (node (node (node (lf 90119) (lf 1414164371881811994) (lf 2089087) (lf 1130512368456482842)) (node (lf 3288473613) (lf 15638012101) (lf 3359067) (lf 8560009907512451268628)) (node (lf 1319065) (lf 9224371956382669815962) (lf 136348502523982) (lf 1319065)) (node (lf 8781442908838841073806) (lf 1663147) (lf 9372080991117006307372) (lf 8781442908838841073806))) (node (node (lf 565253) (lf 12685107381) (lf 2040049) (lf 1130525562998865952)) (node (lf 12013723795) (lf 52232238784583) (lf 3449251) (lf 990882088712699936)) (node (lf 8486322024707362447494) (lf 69825364451407) (lf 11543412780) (lf 8486322024707362447494)) (node (lf 11879686289) (lf 7449927759) (lf 981896874993238092) (lf 11879686289))) (node (node (lf 335879) (lf 1564849) (lf 3227925) (lf 138003474792510)) (node (lf 3825410071) (lf 14698569875) (lf 12483354682) (lf 8191327255104513048646)) (node (lf 11611234467) (lf 15637979301) (lf 138552156323916) (lf 11611234467)) (node (lf 33538661720085) (lf 2023635) (lf 1008926169741606996) (lf 33538661720085))) (node (node (lf 1812045835) (lf 98530627489893313900199942) (lf 3260721) (lf 7231844329804901122060)) (node (lf 10805797005) (lf 53332287348821) (lf 918828887084204039) (lf 10805797005)) (node (lf 130304812884109) (lf 66528037642343) (lf 136354072559706) (lf 130304812884109)) (node (lf 7010591510958326464662) (lf 17114783927) (lf 1130491477332590612) (lf 7010591510958326464662)))) (node (node (node (lf 548875) (lf 9224227824150619963546) (lf 1720444884026638398) (lf 1130525562596212762)) (node (lf 5436219409) (lf 6107553867) (lf 3318163) (lf 8191102048734865047574)) (node (lf 88253503491431971867082756) (lf 16980353243) (lf 126452897726548) (lf 88253503491431971867082756)) (node (lf 62125695688749) (lf 7584194605) (lf 8043744285419708792884) (lf 62125695688749))) (node (node (lf 1613957) (lf 1548461) (lf 3416479) (lf 1130517867491098672)) (node (lf 12147925139) (lf 53331750412365) (lf 3391869) (lf 8191147090228696973344)) (node (lf 3825606697) (lf 1843297) (lf 12080283700) (lf 3825606697)) (node (lf 12550840499) (lf 16175194343) (lf 9372062994310682837068) (lf 12550840499))) (node (node (lf 598021) (lf 1515697) (lf 3227927) (lf 1130525565549002822)) (node (lf 5973155865) (lf 122610110881943) (lf 14362402902) (lf 5973155865)) (node (lf 11745452171) (lf 15570862244) (lf 16912449614) (lf 11745452171)) (node (lf 846777897163571364) (lf 1728691) (lf 9371927891819419615318) (lf 846777897163571364))) (node (node (lf 9887652990688889487364) (lf 5436416071) (lf 3309881) (lf 8191246159524894654478)) (node (lf 14832328845) (lf 136903762043081) (lf 1116987273641295879) (lf 14832328845)) (node (lf 8707709976289488486540) (lf 892971) (lf 138553498501216) (lf 8707709976289488486540)) (node (lf 9076653869361651826838) (lf 2039929) (lf 1130517865612050452) (lf 9076653869361651826838)))) (node (node (node (lf 1335435) (lf 68723570860085) (lf 2089213) (lf 1130504672277626912)) (node (lf 10805715085) (lf 1679437) (lf 3424615) (lf 8191210135125922136086)) (node (lf 6641602578041397330052) (lf 53332690034775) (lf 1135024762902249558) (lf 6641602578041397330052)) (node (lf 91882494582086001678942224) (lf 2072813) (lf 9371927873127721943092) (lf 91882494582086001678942224))) (node (node (lf 581639) (lf 34638576148527) (lf 3227913) (lf 1130517868027969592)) (node (lf 10256777027746147745798) (lf 1008921229187940496) (lf 3408255) (lf 8191201133424225517600)) (node (lf 12416524455) (lf 53332287299617) (lf 112162668904506) (lf 12416524455)) (node (lf 12282388627) (lf 1974385) (lf 1144031961552699470) (lf 12282388627))) (node (node (lf 1384583) (lf 1597507) (lf 3211553) (lf 1130531063778312272)) (node (lf 14563877015) (lf 135804653068439) (lf 16107233392) (lf 14563877015)) (node (lf 33538393350181) (lf 1612349146650951718) (lf 15033172052) (lf 33538393350181)) (node (lf 34638441930791) (lf 991285) (lf 9372063002007264231514) (lf 34638441930791))) (node (node (lf 7527046280383705464964) (lf 7047094345) (lf 3350935) (lf 6125039689778361270292)) (node (lf 14832377997) (lf 1117015867454570648) (lf 95666572001326) (lf 14832377997)) (node (lf 26941189316623) (lf 1958125) (lf 138554572243056) (lf 26941189316623)) (node (lf 11511308765289616048152) (lf 1121531562716496056) (lf 1130491477466808342) (lf 11511308765289616048152)))) (node (node (node (lf 7158066364012550996100) (lf 1423205656064065580) (lf 2072825) (lf 1130512368859136032)) (node (lf 1812111379) (lf 121509793800333) (lf 3375473) (lf 999920073622405142)) (node (lf 127005875364007) (lf 69825498701911) (lf 1117019160485757030) (lf 127005875364007)) (node (lf 132503030849709) (lf 15906480301) (lf 981886979388588090) (lf 132503030849709))) (node (node (lf 1630343) (lf 12819325111) (lf 3293453) (lf 1130511271226540092)) (node (lf 7896026202252887867526) (lf 14698602707) (lf 11543830572) (lf 999920074293493792)) (node (lf 12416589993) (lf 15101321425) (lf 131953878499386) (lf 12416589993)) (node (lf 33538930286629) (lf 16175145169) (lf 1144034160575987790) (lf 33538930286629))) (node (node (lf 1646737) (lf 1613893) (lf 3457327) (lf 1130531064717836382)) (node (lf 1269787) (lf 9076770979996205891734) (lf 16912449543) (lf 1269787)) (node (lf 130304007577765) (lf 1071984270166769830) (lf 17046683732) (lf 130304007577765)) (node (lf 135802102669463) (lf 17114800375) (lf 1130525561656688652) (lf 135802102669463))) (node (node (lf 1187857) (lf 14564270279) (lf 3457359) (lf 7305631310497920057364)) (node (lf 14832607373) (lf 190221820583962) (lf 1135009369739460666) (lf 14832607373)) (node (lf 96218744414351) (lf 2056431) (lf 810742496161595436) (lf 96218744414351)) (node (lf 16711622839) (lf 2056379) (lf 1130525562327777302) (lf 16711622839))))) (node (node (node (node (lf 155655) (lf 1414164371814563866) (lf 210015244632158) (lf 1130517866014703642)) (node (lf 5435957261) (lf 14564335817) (lf 3391835) (lf 8191048005539336503318)) (node (lf 1319057) (lf 15101305051) (lf 139646433083397) (lf 1319057)) (node (lf 8781505959783715651726) (lf 1126030764565676202) (lf 837768491972378676) (lf 8781505959783715651726))) (node (node (lf 1155205) (lf 12685107373) (lf 2040033) (lf 1130531060557086752)) (node (lf 14161207443) (lf 44535523106831) (lf 3187075) (lf 7969741125347505913888)) (node (lf 1384489) (lf 69825364418639) (lf 138550008840236) (lf 1384489)) (node (lf 16174686381) (lf 7449927727) (lf 1117004865827618892) (lf 16174686381))) (node (node (lf 598023) (lf 1564833) (lf 3293461) (lf 1130525565012131902)) (node (lf 2214797333) (lf 1761367) (lf 1105998) (lf 8191327260602071187536)) (node (lf 12550774955) (lf 15906414757) (lf 688206) (lf 12550774955)) (node (lf 99517816152213) (lf 2023603) (lf 1080983764853276756) (lf 99517816152213))) (node (node (lf 9597722763) (lf 98531217821735768226848774) (lf 3326257) (lf 7969714092754625363980)) (node (lf 14832378011) (lf 66526963769431) (lf 94567060373548) (lf 14832378011)) (node (lf 6936768500368374268044) (lf 13282196226605859799080) (lf 138553095848026) (lf 6936768500368374268044)) (node (lf 9076653869361651925158) (lf 16577781975) (lf 1130506870495608852) (lf 9076653869361651925158)))) (node (node (node (lf 1335431) (lf 9224218816401005428890) (lf 1720444884026638398) (lf 1130493677161185312)) (node (lf 9731956877) (lf 14698520779) (lf 3375457) (lf 8191147084731138834454)) (node (lf 99517413499043) (lf 16980353229) (lf 136348502523988) (lf 99517413499043)) (node (lf 62125695688745) (lf 1974509) (lf 8265105214304626065460) (lf 62125695688745))) (node (node (lf 122887) (lf 2072765) (lf 3514795) (lf 1130525564072607792)) (node (lf 12147957909) (lf 62128917192783) (lf 3416479) (lf 7969822190140798730272)) (node (lf 7046897705) (lf 53332690018385) (lf 138550545711156) (lf 7046897705)) (node (lf 12148170899) (lf 16175194287) (lf 138546787287118) (lf 12148170899))) (node (node (lf 79791760605869320014184452) (lf 1515681) (lf 3293463) (lf 1130522267685158992)) (node (lf 10268893333) (lf 119311441649815) (lf 14630838362) (lf 10268893333)) (node (lf 12550758563) (lf 15839297700) (lf 17046683726) (lf 12550758563)) (node (lf 846777897163571348) (lf 137455463973042) (lf 9371954913417183887446) (lf 846777897163571348))) (node (node (lf 9887797105876965343236) (lf 7047028807) (lf 3359035) (lf 8191327224318187470862)) (node (lf 14832607387) (lf 136903762043033) (lf 1116987274648551468) (lf 14832607387)) (node (lf 8707709974640019669132) (lf 909387) (lf 139653010145376) (lf 8707709974640019669132)) (node (lf 11511025036863824265240) (lf 66527500640313) (lf 1130522263658627092) (lf 11511025036863824265240)))) (node (node (node (lf 1597579) (lf 68723570860077) (lf 2089209) (lf 1130506871300915232)) (node (lf 11879456909) (lf 44535388872717) (lf 3457383) (lf 8191237156723686408214)) (node (lf 1368103) (lf 53332690034767) (lf 1035947770123173978) (lf 1368103)) (node (lf 11216124826914660876304) (lf 1941709) (lf 9371954894725486215220) (lf 11216124826914660876304))) (node (node (lf 1171591) (lf 69823216705591) (lf 3260681) (lf 1130522266074546232)) (node (lf 118209782145171) (lf 1080978823225868432) (lf 3441023) (lf 990899680899006496)) (node (lf 15637749927) (lf 1585320401457315920) (lf 12482887738) (lf 15637749927)) (node (lf 12550824099) (lf 62129454063665) (lf 1008926169741606990) (lf 12550824099))) (node (node (lf 1646727) (lf 4765294659) (lf 3244321) (lf 138003475005528)) (node (lf 14563877013) (lf 9076798002144061571270) (lf 16644104312) (lf 14563877013)) (node (lf 26941055082509) (lf 128108608413863) (lf 16107044948) (lf 26941055082509)) (node (lf 34638441930775) (lf 1024085) (lf 1130491476795719692) (lf 34638441930775))) (node (node (lf 783705509597364358) (lf 7047159881) (lf 3162439) (lf 6493974571253223391252)) (node (lf 14832607393) (lf 9150593986187843141784) (lf 98965106884660) (lf 14832607393)) (node (lf 91277957943850287122169894) (lf 2056429) (lf 138555109113976) (lf 91277957943850287122169894)) (node (lf 12416639157) (lf 2072827) (lf 1130506870629826582) (lf 12416639157)))) (node (node (node (lf 106501) (lf 12685107381) (lf 2072817) (lf 1130517866417356832)) (node (lf 1812127763) (lf 8707800064226900869260) (lf 3457393) (lf 8560289131788860375062)) (node (lf 6715398561535624495238) (lf 69825498701903) (lf 1135033558995271782) (lf 6715398561535624495238)) (node (lf 11879702697) (lf 8523751535) (lf 1144016568389845050) (lf 11879702697))) (node (node (lf 57349) (lf 12819325103) (lf 3326221) (lf 1130517868296405052)) (node (lf 1253401) (lf 14430134467) (lf 11678048302) (lf 8191327237512327004198)) (node (lf 3959791659) (lf 15101272273) (lf 138550948364346) (lf 3959791659)) (node (lf 33538930286613) (lf 16175145137) (lf 1135030259721961550) (lf 33538930286613))) (node (node (lf 1646745) (lf 918844288368394372) (lf 3178801) (lf 5903624713299868942348)) (node (lf 1270046982567772170) (lf 9076798002144061472918) (lf 16912539772) (lf 1270046982567772170)) (node (lf 130304812916909) (lf 1108013067185733798) (lf 138552827412566) (lf 130304812916909)) (node (lf 105015642841239) (lf 16712130775) (lf 1130491476929937422) (lf 105015642841239))) (node (node (lf 2214731791) (lf 15638012103) (lf 3244369) (lf 7969714097152671875092)) (node (lf 990895282853200012) (lf 122610379350227) (lf 1080976068271767559) (lf 990895282853200012)) (node (lf 105015105872015) (lf 1958059) (lf 9297969755648862617644) (lf 105015105872015)) (node (lf 16711622837) (lf 2072701) (lf 1130491477735243802) (lf 16711622837))))) (node (node (node (node (lf 286727) (lf 9224227824150620029098) (lf 210015244632126) (lf 1130522264061280282)) (node (lf 3288604689) (lf 15638143177) (lf 3473755) (lf 8191075027137100775446)) (node (lf 11208532131) (lf 139103053766861) (lf 117656804573268) (lf 11208532131)) (node (lf 8781505959783715618958) (lf 8389533805) (lf 9371783757939645825076) (lf 8781505959783715618958))) (node (node (lf 1220741) (lf 12685058221) (lf 1974497) (lf 1130525563267301412)) (node (lf 1220629) (lf 100949364644900102929465414) (lf 3219847) (lf 8191102054232423186464)) (node (lf 3288670247) (lf 139653010940122) (lf 11677630510) (lf 3288670247)) (node (lf 8855234388183685070992) (lf 8523735119) (lf 981896874993287244) (lf 8855234388183685070992))) (node (node (lf 139269) (lf 1548465) (lf 3162391) (lf 1130525565414785092)) (node (lf 3825410069) (lf 1540282755513507862) (lf 1089620) (lf 8560289168072744091736)) (node (lf 11611234443) (lf 15839592644) (lf 14630469710) (lf 11611234443)) (node (lf 103916265447589) (lf 2056403) (lf 1080987063388209236) (lf 103916265447589))) (node (node (lf 11476787339) (lf 1035937878814244998) (lf 3211577) (lf 8191075021639542636556)) (node (lf 10403094669) (lf 66526963769429) (lf 1035922479140667399) (lf 10403094669)) (node (lf 8707709976289488486564) (lf 16712016103) (lf 139652607492186) (lf 8707709976289488486564)) (node (lf 9076653869361651925142) (lf 16577781943) (lf 1130507970007253012) (lf 9076653869361651925142)))) (node (node (node (lf 1597575) (lf 1548349) (lf 17114587327) (lf 1130494776672829472)) (node (lf 11879456911) (lf 14698504387) (lf 3490145) (lf 8191183113528157863958)) (node (lf 11611218085) (lf 1135030266232520908) (lf 981902375571374166) (lf 11611218085)) (node (lf 62125695688721) (lf 16175177933) (lf 9371909858729212428340) (lf 62125695688721))) (node (node (lf 188423) (lf 16980091061) (lf 3178761) (lf 1130507972423172152)) (node (lf 810731505810817156) (lf 62128917192781) (lf 3359103) (lf 8191183119025716002848)) (node (lf 11342766245) (lf 53332690018337) (lf 12214501430) (lf 11342766245)) (node (lf 12550856883) (lf 16040911023) (lf 981902372551442510) (lf 12550856883))) (node (node (lf 1187975) (lf 1450145) (lf 3162395) (lf 138003474939984)) (node (lf 10805780631) (lf 135804250415255) (lf 15435874309) (lf 10805780631)) (node (lf 12550758539) (lf 57731273252903) (lf 14362001492) (lf 12550758539)) (node (lf 846776247694688404) (lf 1024121) (lf 9298167939321234718810) (lf 846776247694688404))) (node (node (lf 112711552835723) (lf 5436416069) (lf 3391803) (lf 8191029990041315360788)) (node (lf 10805747853) (lf 1117015867454570696) (lf 1144008871808172039) (lf 10805747853)) (node (lf 8707709976289488437388) (lf 909355) (lf 138553901154406) (lf 8707709976289488437388)) (node (lf 11511308765289750364200) (lf 16712016089) (lf 138003474448404) (lf 11511308765289750364200)))) (node (node (node (lf 1597587) (lf 68723570810925) (lf 2089201) (lf 1130507970812559392)) (node (lf 14027202705) (lf 12249124497688531386436) (lf 3342697) (lf 8191246163922941165590)) (node (lf 56628540203047) (lf 69825498701915) (lf 1080983766396960858) (lf 56628540203047)) (node (lf 97318524526761) (lf 1941677) (lf 9372080995515052818484) (lf 97318524526761))) (node (node (lf 1237127) (lf 69823216705583) (lf 3195149) (lf 138003474743352)) (node (lf 819738705199775878) (lf 1080987069898621072) (lf 3473791) (lf 990910676015448096)) (node (lf 11879653541) (lf 1585320401457315872) (lf 12482936890) (lf 11879653541)) (node (lf 12550824083) (lf 13577312605488510992464) (lf 1117012562409111630) (lf 12550824083))) (node (node (lf 1253521) (lf 13356277955) (lf 3277089) (lf 1130525566756962392)) (node (lf 14563942553) (lf 8191327264458147414166) (lf 16912449541) (lf 14563942553)) (node (lf 33538393350157) (lf 131407143297191) (lf 16643981396) (lf 33538393350157)) (node (lf 31339772698647) (lf 1024053) (lf 1130506869958737932) (lf 31339772698647))) (node (node (lf 79174434898054) (lf 13490512069) (lf 3227975) (lf 6789122476433113088020)) (node (lf 14832279693) (lf 1117015867454455960) (lf 1135007170716205110) (lf 14832279693)) (node (lf 105015240155303) (lf 1941707) (lf 139654620758136) (lf 105015240155303)) (node (lf 101717107974297) (lf 2089211) (lf 1130517865746268182) (lf 101717107974297)))) (node (node (node (lf 172037) (lf 1548475) (lf 2072801) (lf 1130522264463933472)) (node (lf 10134659219) (lf 8707854109071898132620) (lf 3482023) (lf 7969714100451206758426)) (node (lf 8486285992611741450374) (lf 52232909938767) (lf 1135039056553410672) (lf 8486285992611741450374)) (node (lf 16174686383) (lf 7584211023) (lf 9372080998813587701818) (lf 16174686383))) (node (node (lf 139271) (lf 12819292335) (lf 3178773) (lf 138003474776124)) (node (lf 1677910037) (lf 14430134419) (lf 12080701492) (lf 7969930291925018607676)) (node (lf 3959808043) (lf 15906709701) (lf 13690896460) (lf 3959808043)) (node (lf 31339638464533) (lf 8892402629997261095088) (lf 1144037459110920270) (lf 31339638464533))) (node (node (lf 1646761) (lf 1630279) (lf 3211569) (lf 8191029985643268849676)) (node (lf 14698373275) (lf 9076798001593970114710) (lf 17046741118) (lf 14698373275)) (node (lf 130304007577741) (lf 1108016365720617126) (lf 123159932829786) (lf 130304007577741)) (node (lf 105015642742935) (lf 16712130743) (lf 1130517865209397262) (lf 105015642742935))) (node (node (lf 5435957263) (lf 14027399365) (lf 3342673) (lf 990879888884105236)) (node (lf 1318945) (lf 9224371956933029609626) (lf 119852807864325) (lf 1318945)) (node (lf 131403384938639) (lf 2056395) (lf 9371756731943835041836) (lf 131403384938639)) (node (lf 34638710399003) (lf 208915598770236) (lf 1130504671874973722) (lf 34638710399003))))))
set_option maxRecDepth 524288 in
private def p11144 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb7a24bc29304ad061e04784968303061c1be818086030e4c20042ff85fe0c0415d8328830b067c0c242a58cda1b1415286c283b316fc05283cc81a303440ec80b684c71b2c229425584aa098a382c2a304c5138613d806086f30a4c229429180c60214252846682df111423581f282cb05941bc816e82270a44089445188a20402220c4410151095e12b827704b9137e14082f088cf021414a806c88a7018c036426384d6098a05cc0a301711106220845302010c0e04f80b883e3138426f80608013020c063812b02ae06f40f886f708ce002418142d185360972083c12f020d0096012809300c1096613e835504b10b2e06982cb017107b623581ec814b0b4405280b88e0705e408f801300e91c060de80c701511bfe05f80990161117e046845e8deb018c03545b581aa0bda22fc06500e9114637a84508797030405942fb86260bea181c6cb00d50b0e201831f0b690a461cb8346804f03340134107820e044a0dac0df061206d2147c3cb051d053e1c1814d029e0b0a147c30305220a3a1b7c111044e072a0c9c06b06de064a203c083032201ac1b7c6cb08bd0806203836f04011bf60d483cc8df70e741c482af076d06b6083811c828f04441cb8166815706b405581cc821b05bc0b5810d028e006a37cc3df03f21b8224dc49b0809173615d85cc8dc70e5c37140a3814a028c1e646f7815207b423584448deb111c0584697803a021421745dd86f20e0c14f43c5806600bc34b41eb835217720f1c1eb078a078a35fc08d0d7d1bc622c843900d51bbe1f782f68dcf02a437380b28ddb095c12e46c1880e1b4c10045dd87be079203fc08900fe177235fc06500e51ac636086bf06621ac2375c641065a18f219cc40b08de0ce22e5c3dd07f6172a374c0a90dcf11042244209835e08ec1044409897210220bac3a902e9081e0d7823b040d073e08881ce894308f425046e5819a02da371c1110691045e24981168943052425046cd80e20e6c0a0819902d510d621a8100844b0e0c0b541a3844a068a2e7c111072e0d322e6c28d06120c022e5c1ab079911f623e82b08b930c3420045bd80ce01e22ddc10d02cd128610e85bc875f0e6c038829e86db1b3c17c836d08090d761ac835d06e60ebc37884a1023916ce06f821f036912860838348814302842df449f87260d1a24ec0d905ed068e0a2820c8343068c0d0806089330a2417c4497806a16ea161c3f90585124619186d4891700bc2d9423384661bb2054c01f0151042e010810a80d70074035406d803a01b2059c02f016502c601780b084c700cc131426580660992231c49908c5112e250844a888712842214477894211da240c491090111fe24f849c88e711cc24b447188e611fa218c48b08e10136218804c885f10bc0264259807609622dfc0370dc5009e01386e88b7b0fec3724121826a048208ec0390239047e01c811e84cf00ec133441187ee10421f1c3f707c5048e01c812285ff0fe417f430387f20c0a180c3f9060101e601a8078817300dc05c40bb806e02ea03ac03500e901de01a807680e7009403940af804e02ba05bc037016d044e014811284bb00ac12e420787f6081a104c3fb041108361fd820c88030fd420045bb80ea019c15fc06907090af60a7814d079a0af415f801a86a30e841a8425984b2099a0c1c0350072060a2dcc03b05ad0e961d2831d062e16e21d2c5bd0646173a08bc3a5022e0d422c0c28b05f111ee24f847a894f0c8420244a58b760132219c4a10866013223ec47d0099111e25284468883129c220457f8afe084c2c045bb8d9610c22d9c099016516c61fb85bb063f0c7c1898315062e16ca18fc5b10b7e0c7c2e645b186420c8c2d845bb87f20fdc2dd85d10b6b16d419285c88b770fe41fb85af0633172c18c85ba8b5f0c6c18e85ae886f040437384368d97129c21b447d8866128423e4459894211620c2c3ad030912c611a8408892b127c24a44ab846a0802105c21f01be082a247c21f041506de1d08404836b0fec247820d0d9a06d40db86ee889f1294227443588ae10d4026448f87f60e0c0a6814f0d9511a6250846888d7122c235428f87f60f2c0da81b7051e0c0a215c42b0955120e14486ea84170fec0a4823d041510b61cd807102d50f0e258848285e710b424742ef873a101216ec2ef00ba0bca16bc2dd07860b5a379c3a90472101a251c4a307fd1bc609a812f069112262168488895b0c8c14583a70dd61012242c4ad09091bbe148828f851e006a36bc405096b1b5c2424493892612d223cc49f08f1126e367849a8dd712cc215848505f112be1ce840689471bac25744938946124a22dc26106a505d6206845b02e91bb609f82048dd712c4254445b88b6127c25b46e9813e02ba21ac49908691b9e25384528dcb06ac10346e3816e0fa405c46e18352079a364c3e70d911b7e13c82b482430d5413e81208dbb0d5c1c24269842a080a090c03902420064134440f881e1a020bbc12f0072041c090400b82ee00e409881228003002c0018001009a098c2178475894a11d2236c4b108d91b6e36984068db311bc19a46d7885612ca161c2c306051b561d3840488df1b3c2464203840611bc21584b308111b4e25986d1895a11ba155c2ab06691b3e25884ae8d9b0c041e5820c8d970c04161c2c10586006a364c3af02360d7a1f1c3e30821) (ReplayFast.packedGroup 6 0x19a41e280030d32024436f40038032197c1e280030d3a001c27e803f0081000e01e80190cbe000c009802d0cd200c43458135067e0d0434a8689052a138c0aa868d011e069a020c0190cbe0f1427e82950dda1a5201ec39700250066001802d08be19a2001c0030082197a001c00302a200f400c81d1005a19a4018868b02f21a34002804302aa1a2408381b9038e072434786db0cdd010602d803c800700f4009802d0cd2000c32f808d00ca058c0338072800700b433480310d1605e434681710006010c203403f84f209dc34c82950d2900f6018868b005a19a40bc868d02e2000c021869100be00f4203865e807b016434380310d1600b433481790d1a017c0b88013007a00fc020804500ce1afc0b080ef0d1219bc0e1812880cf00c43458019023609040098033073613bc1a984e680b300c4345802d0cd205e4346805900bf004c016866902a2055c32f83950d7d0166016866900621a2c0bc868d02e200fc020804306e10066016866900621a2c0be869302f21a340b8803d000a000c01f8041008a010c00c81770d1201640a8805f0d2205940c8812908ba070c227866f01ce1a140ff80dc80bf08ac02cc0310d1600640bb8689005a19a40bc868d00b205540a9865f0d22016e07d869a80b3016400c802d0cd200c4345817d00260dcc1e284e709d2016c2778411044e0f84275812106c61a7202dc03100660d4a02cc0310d1600640bb8689005a19a40bc868d02e2004c1bb8003007e010c2fd83b304460e3c35f865f02aa064a00cc013071a0f14018868b06aa1a74016866902f21a3400984d1076a1a640488279072a0ad2009c02d0cd200c434583c50bf6004c04780910d3200640bd817f070a096434e83bf000e134200cc02d0cd2004c0488699011a197c047868d00b200c434583c50032047409181ad02120d5c1aa868902d21a741df8155000e13a200cc02d0cd2004c02c805b00621a2c1e285fb003200b42de86688033006408f86dd00d201e2009c02d0cd200c434583c50bf601dc0094007800e0ed4346401380ea0054009806700d21b7402f826680ef00b433480310d1617ec0a58076800f00c4345802d0cd217ec1e28187076600c4345802d0cd205e4098808f034e001c125868e800f057c32f802d0cd20544001803f00861bc4018868b078a001c2fd818702a205740ad86910d1206ec085418782f206cc1ab81868aff111c059426384c6013208cc1190aa512c605f84b08af70c741a644e1838611462c28589042a15ea161c5af05850306060809d08a10a1614282f480d7018c041806a89270fc417b437186e2064210bc01f0869084610b859f0422165a10bc57f042e08542c34367837e1b6a1a9c1b709260d4a08cc3d10ad1006600c811904cd0d261cb8367069112a601b803b05bd129e04f86e488c700ec27041b5843e06d2230c6d3094d116e25483fe88b308542314433846a12ba1d1c3a308b50e0e1fc838286330c7c18c41298252064423084590866001c08540ad873602b225ac53d046e14a2226c5990532166a1e1c3170b3507b60f6844c86db0f0c1b641758b0212d4248413f846e04fc0ba440b873a102a2c1c529031614922bec2ef055e1b622b6c3dd07e50f6e18d82ee844f0f6c2084147844e051a108c2110b0500a61c98028893f0e7c15683b684b7096c1b0849e89630264373429987a20f3c14c44ab855a0ee2241c18b055e0e241dc4457873a0eda1d3c2a906690dc622b8100853315642418371074e12ac1e88299033212b42d044ab883e15f2241c371074e10740cc841f0ada0c5c1e884b1090616a21b8c36b0b5a170c11a84af09720bcc1d381990532169c173856b0b450a661c98235095e12cc36884b708fe11e41ce83fd07120abc1db83b906c20d1c12d829705320dc404182050956055c37a843b08620f4c10d45c386d610741e885c48b5b0dac20f83d10b8515f61e88552881b120c206456d87a2171a1d3c3a7079e08b41e9856c874f083c1e7822d07a20e9a2b6c229045615f21d3c13d0d820e9c2d642ab863a0aaa2b5c31d055a0cd2253c3a7064a10321ccc3ab06b50bfe1ea853c851b0a3418482fe8467036c1194199873217220a3c199028d0d761a3825706b9051e0a0814688030e74253430787320c1a180c22d060108be117840086d708b41b543a1835207d40f2419f833e06021a9c3a106a5157e06f8209843e08220d9c1310d9906c60d881b289331b5c24c4307860e10022a4c12f023d0e461ea856a869b15b42af83230a91088e1d6839083ef088c0da40b1813202fc05840ad82da0a82015c1a9015a07dc0e64029805600a41a64581862a160215ec3e905790f8e139843286bf00e401d835e80bf017c08f40b18dd202c2054c09b01510ec603885dd08590e0e15d83cc836706cc00d428f86c21b8a0b6c377070605b2120c3b104820f8a141c5cf0dc60a0c12e4095812a01ca106c0e702d9053e0a7828f041916ee06a80ae8287050c2dd41a38356068a1c8c14107220e1236dc0c70ded0af61fd82bc8d9b023c38140bb81a602ea181c0cd06050b4614082d083d707e40f546c584561b32245c0bf091506b609781ac8d8308d436d84aa88c704f4255436b86160c021b4c36906d61b021b7c1a903ea0dba15fc28705ed02ee16780ba8297052c0bf82be88af118c22b466d87ba)) (q (ReplayFast.packedGroup 6 0x196c0968435008f007c00e85f101ee176a022c3bd07de10a2014c6510c5a00a431c803187e21272014c64b04d600cc04483f907ea04ac064830f052600a42f880e901ee182c02d85da805303240958089042d009e0128375050e0a041a3402580120f1c1e0832b05aa16c431186510666195a004c00907f20fdc19580e7001200c41958029004e009432b82930cb2039407880f301ea182c2f885db0dd6026c042806300da10e42218701049a18e2014c65907f20dfc1ba83f5061e03cc14e402781ae137a004c0090492009c320402587f20fd4195830f0095002600480e501c2038c10783c9049a093c0e6805c8013083c0048047078e0f04254803107f20fdc1e4838107f60fd41958049049e00a4122824d039a009421483eb008a0cb402b86070c1217fc2f082cd061e06f4301842d0546114202bc3eb07f6019402b85e70bda07fc166805f0bd101961fd862f0c6a07fc166863100bf0a8c29a4057837a0244063844508d607cc092810500c1011631686390c1617c40de812b0122031c0b7402587920124107832b078e0f042548047049e00a412681cd048a0fdc1c0837b06ea0fec1fa8423077e015c0498025026a049409c81e502ce084402f86390c1617c43228627008a057202fc3f907f60c5c18e805e80af0f2410781cd07f20fdc1c0837507f60fd40b5821101ba015a02fc44d0b6d015e2ed862d0c72182c2f8864502ae06f406380a88093002401880ff0656002c12780488097196419686548093011c1e383c1095200a4253824d041e0f241e081e5013e02bc08281cb025e0182014c3f707820dec1ba83f500520efc214824d05d60fca014c3c707820a1c13e82d48013093c014832b0092083c07980f1078e0f0416c82df008e0fe41fb83c907020dd41fd83f502d6091412681cd0096084421480dd07d619142fd85db0c5a18e42f881d5001100a602b8049078e0f0416c82df008e09141268105005204942fc85ef0c6e190c021c1bd0085017610783f907ee0e041ba83fb07ea05ac10880dd0cb1015e02483c707820b6416f804700620dfc1ba83fb06560384077829f048a012c0b0860903fe190a025c27b0656108c17b404980620124124863e80930f1c1e082df058a03c407980f501ca17942fa85d70c0202fc04c806301661124365846702b6125c31d4047878e0f0406780d705b101160ea81d30bf618a4067813480631944013c3f907ee008e19580dd00be153200ac26f0521002e00a8023013e00540138245019a0cac15483f506ea0dec1bf83f90c461884074830f01ee17f414985d5053a018c042828102a601b417b82c5059a10e421e83ef0c3611dc238862506b209ac151826502fa0d3c1da860f0c22077c005402783c202ea011c4a703c2064418140218c460cb430f4015848a008407b8243002a091401080e9013e129c06881df00461ae433386a70d561a8435782710062032c07c806b02ae1aca011c4a703be074404f80d10552091401080e9065a1aa433286a50d3e1ab409380f90d62009c0328157037210e421d8469086207bc1e7821a80431adc19686ba802b091400a801d00460cac02280490042199407b86b68043027c0108153059e0b242dd804b01ee188402386a28097007401085d5008e1982024c6b501ee198a023c1c50799011600a801f065619f433f8023003e19e414080d3004219c42f180450536095c1a182f10cf61a0c1a282cf03220d740bb84cf069e19ca00ac01f06560cb4051824502b219fc34080d10cee019c02e8057008a008c00f8679053600843388047009601241a1825d0d0600541f6809500e619d40a883b502520652033c01f0bc602942df8067016d056600e80cd02b2175433384a703ba07620acc0cd094e077407b86bb0c420762051c245013e007c20785e30d02028c1698328812b056404a4193825a0f8a054c0a903fe11142188218808702fc0ea81ed0085046e0d7811a83230b240334187871211fc23c829704b60eda0bfc46d0d9e08d41004117822e1bca0bec273056105ee04c83ca82f30b8c1ed831b0db105b601b803903c504d601c813500c1037619580dc827b04f4102416982d20c5c18d858a82d31644190858c82c716542c983130b1d058629c8533055e14ea073c31f01cd037606e83170a8d039e16180e70ba1057e1e8855a82bb026c1b3415b810a114a016c31d005905560d481ca82a7035426f414f862e10220a2c221034605140d581cf072e0444106414b80e205b41d74131870e128c1ed412986ca11cc232408383ae02c2035c083024e129403540298052118a091c0290369047e014814e823b00a40d8411b80520af2086c02903ed042e01485b2821300a408641078052068200dc02900350186014806081cf0cac18c40dd880615ea048c09b0e01000e0178002811f0a5402c408d87ca0d7a03bc07700f30f54264407780f201dc26e407980f2137420d84d480eb00ec01b82bb00e901e61e984be80ef0e4c117407587ba0b6a034c03b006e0aec336406783ba0f32032c15700d5017e2bd834d062a159a02dc01d04c501660408452808b007c00e865c8087075437f4041843e081a014c02907aa131a01fc4b708fe115a01ec2cd05e100a601484d8805b0aac23786d480330e1c1ff401387d206a41c1400789960c94262400380260e54009838d005a) (ReplayFast.packedGroup 6 0x5e4246836d0a32107428b4047801e006400682a90a1e0c5c00ec01d066900de01b80190806003c19440378232003400c804f00aa010c18d8037045a107418382b88087003c2654037806e0064201800f023201b4028800d050a00ec01c86bd0d8610a41dd80470d8e0d3c1ea850a806f003c08c806d00a200341428019080600ec01c851306361af436184290776011c363834f0a39003e006805f007600dc00782d700a201540348031001a013c02a82b70032010c03b848d0d9e06dc03c83ab011901e628a84910a0101de0068019008600ec01b800f05ae0b841d34043862e1332007c00d009e015403b82b700ee107402180790032100c26e832701b60c4400c80df0986003c13482030976083c10981a500e2059408884be801f00641188237001d010e03b804280f713dc27d82990a4101e603b80190806010c2e6832680ef003402fc33d0676017a003c007003101d636c840480e705040cd83ad0305006600c807a80a70c341804047807600e41dd83988033106420b80188087010c0064019808e0032007c08509790036043800d082a1352006c07b00f2020c1fe8089085201cc269807d073a0c440068405096610ac00783d700320f5427a84f905060854272400d80ee0034007805300aa0c9c19482fd00ea172c12e83ef02260d2a044c08708461352043c3cf0105021601c8035033d020e26e807300f2104c041407d80fa0c9a041c07706160c9a040c22b076101fe115842c80f3107c03c407380e601e603c84dc80d301a417b407d861201da039c41f0826131420d807b0232106c039407b80a2013c029805503e101ce01d803700a2015417b82d7006a0c74152806d80da1434172850680db0f44171851080d70e7c2554067862e121c17c4065896e1242031c36105c215b2018c119083600c202ec11b00b9017e01b85b880bb0874103402985c600a202dc36902fe116a014c48905e6120417d8337066a00a4163403f83ea00fa02cc3a90472103202bc57507a21562026c3230a95012e05080b880930b9c2be4047809e015415b404588460ada021c055009e0aca01fc6e102aa078c1f38548807b0bb41758060806704441a4401582da0052018c3910aa500be20d8118805b09440fd8428805302240604027807e102a012c149047a0612011c2af02f10086173802c803f057c2bb401d86da123200ac11d03cd002e011834c8013126c1dc400586ee0892001c18d086900061fc83f506560004004800500060cbc198800b0c9a17ac07b80e904f6035418782f10bb2181414982c5059a01642fb8439013a112c1e54003800a002400083f907ea0cac32885f101120ccc32b865904f60354074804701ee16d4305830f05e2176c1f783f105260b3432d863900b2000c06481930871001600480010656001400e86510666005432b401d86560cbc198864d002b09ec01840058012001431c83310c650016004832b002a0014198800b003e03ec076801c803f029c1fc83f7079218f40e681bd004d007619885d901020fe4195800b07ea181400e804b08a500760628436800b005400480c5003e0004195865101120ccc32b865904f6001407d80ed0bb6182c00e843905ba0bc41f780d30cb6000c0c9401d811e056c24b8646800b0224062801f0c8206f4080844108aa001404c81930bf6196c1f7801c802b002400082c5002a19441998657059a17ec0e084b0802b0b141fc83f506560cbc198800b0c9a0b342fb817b096211240de86cb0c7a03ec07685d90c0a0c3c04083788013000400483f907ee0f24195861d0c4600843108025002a021404585d50c2203ac07b80fb049617f42f18615039a184c04881bd087e111c01382c5059a122c2f9402782d2058a012c27b017a009401e85f2804b030c05f86130092178a00ac623002a17cc16685b0802b009413d861d002a009c139862507de0afa013c02f004e178c07b80e905e217542fe82c50d2e02742bf4027805e007c217844705e20b142454015804a036406a86130bc6005417685b0802b00bc30e83f706f60dd41fa8429004e0efc00a84b10162020c16281d10242183a00ac01f037e06f4306861501f603b42ea85fd0686005430c40278486091c30b80430c29009613d83f707ea013417b80d90c2604ac0968611008a189200ec27b059a034c17a4001801200a4000862100170cc43274001805200941e083c707f20cac1fb80e705be034c25480270012000430e86490016007402b805b00660174249863280bb0fdc1fa812b025a18ac022865280b701ec043808100fa018431585d90bbe067422f4057818a03242f5863300930fc42da4033806610d200ec01f003a17ac07b85d8801709b43778652800300941e083c707f20cac1fb802901ce0b7c06984a9058a009c00483fb0662186c151804900b6015c00084930c26031c2f1800b01f203a430b86150bfa07fc1e1859c80af034c17b804d87de0fc4312812d0c250006151826b00660cc41958001009a10bc02b86cb08ea0abc036870504aa175412982d10c31016e1e483fb07ea01ec03f8085011601842ea8611027604dc07b80fb08be18340e585e30c2a065c270405784d600cc1fc83f508fa012e149830e80930fe41fb84ff062e1412014c027004a00241fb83f50656188c328864b011200cc13586590052092c31c80c9008a))) (q (q (ReplayFast.packedGroup 5 0x11c1f481f900221be42118425003e0b2c01c8001020a025c016401b87f200ac01f400f8736050c00d800e80bf15ac031849e8033017c1ea8544802f012c02b401587aa1542008c017002202d400a400b8016006202bc00b00ad01c600584b4805b002c016406f8016160a036c00b074901a600584da80cf002c26b40618016157202fc00b0a950176005852880b7002c298405580161592029c00b0ab10146005853c809f002c2b7404d801615ca024c00b0a59010e00585428083002c292403d80160bfc29b403b87aa14da017c5790017107c00540198aca01342bc400d807615d2002c39b00e208ac07e8103049e041400c8081000a0a8413f810f0019007e164803c801708b401d802f00160f4420e801f033214fc02085548017010c20e800b06d61582005c00b06d606642a0400b803e00bc01d804908060dac005401f8826106c00f403f802600fa01dc36b0836158c20d804f0076014c2d2403b895a00ea027c41b083a15c401d841f008215a201dc41b083a107c20980530ad2174c2d585710b820e7c01d401d860a0072025c3d5079e155a023c133025e072a022c23500b500660388165029602b413f8018800f12840034041873a010200dc06f0035010e1b585508077160401d848680830a2401d8066807f06a418180b903b6073201ec3e90df9001e10e800680770a241578186800f0fec02082090476001c015814d009600fa003c00700b900e6003803c806f001c0914035800e047a012c00702190076003810a8037001c0844019800e041a007c00700350036030800780320074007803b000e0094006851f010a08fc210807a804b001c01d80350049003601d8043003200dc0428231001a11842624037800e134a006c0070076006411f84d3098613040398046800f00ec00c8007001a0aa401c8035073a101425986d1008a0e1c0048189030208f411f803709861304023c459097500de00683b30076013c02a803680130e740044025804a134a01dc03b008b003c26e403b803a109c006804f00aa0ad42698019070e0e7400682a9000e0bbc25b847f076e0ee400e84250076140c27883630316011c280403b803a1094006833b00320e1c1ce82a9000e0bbc25b847f07721254022818b008e00ec1e7851a8077010c003803b006a09841d181730cd5011e00e8425001a00641c3839d0552001c17784b708fe0edc1b083b9031200ec01c835b06fa0f3c03f84ec808b0f5427940378d8a0ad2007c41f0039001e0078006803b013c0068055008a003c00c800d055204640368037008e0c6c028801d0a11014608c800f00da00dc023800d0552006418d83d5066a) (ReplayFast.packedGroup 4 0x7a000c425006200bc001803f073a0004027801900ca0ab42c0828b08f61224153814f04be1b240384001884a00c400181fb07be004401781b7096e12541ec80490742000408a803907e5002600180070011000e001800980560122001c0530006015c0fe802f00b600fc0288235095e12e417984b708fe1094018800900860e24011806100be0062004c00900ba000c02b802f00b600fc0288235095e12cc3688425006200440a38041027a036c00c828d02ea0152004c02f00b6000c02b803f00a208d425784b7084a05c4004800b022e00cc027400b80060144017805b00ae00fc11a84af096e10940b8828f0011000e0018053007e002a001c05300061094005c3d10019000e017800300da00c417784b3090a007c02a4003800600dc0214009806211fc020806f071600b2001c00b003a008401882af001601341c4802f073a016c0348067043e082c01a805d00a60c4411c807500120ce4013827505d2063c001400b809a123c02a805b002200bc02e800b00b1013601080df005e01541ce801100161262010c053005e0134018803f001a008400c403f884600fa026c427007d00a61898028808f12b400c403f8aaa0f54026403986c20d42017c011005d00b6035801880570f64029401f8b020062008c41500ad00060f581a90452)) (q (ReplayFast.packedGroup 3 0x4c0038001008a14ba007c03100020034098854e801b000401f804a800f0004006803b0006000400383d50a5d003600480030062000401e84a10016149c1d486f3096e11fc0a28523079e00942ab853f090600fa005c3d50001002600080470029000e00083d707aa14aa000c05700a6000411483d90091000600180010056012400d83df03f206a40f48115005e004c03086e100a60fe437e82c10156002401f8425047e090c018805d0636008c09f8043001e01ba004c0010006157c028400180aa00bc212806d0012014c2128031005e000c01f81d1000201842008029097100062128031005e0004118814f0912) (ReplayFast.packedGroup 2 0x2012c212801700061054005855a800700041ea80070006000400782150a4600141b7852e800b0004003800f042a00340018523001200c421984b7096611fc36880050a7e0a3c37d400586121b1400282330a4d003e004800f0006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11144 : (runProg 5 (evenMask 217) (s11144,get4 s11144 0) p11144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h46 h58 h64 h78 h79 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s11144 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z1469 u25 25) u61 61),(R Z3209 u122 122),Z6256⟩,⟨(R u4 Z345 4),(R u68 Z1859 68),Z3722,Z7079⟩,⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z2346,(R Z4536 u103 103),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1176,(R u117 Z2750 117),Z5114,Z1176⟩⟩,⟨⟨(R u4 (R u1 Z38 1) 4),Z1531,(R u128 Z3307 128),(R Z6336 u46 46)⟩,⟨(R u65 Z424 65),Z1975,Z3854,Z7304⟩,⟨Z967,Z2413,Z4724,Z967⟩,⟨(R u96 Z1219 96),(R u53 Z2817 53),(R (R Z5653 u103 103) u106 106),(R u96 Z1219 96)⟩⟩,⟨⟨(R u4 Z145 4),Z1597,Z3413,Z6560⟩,⟨(R u4 Z551 4),(R u121 Z2126 121),(R (R Z4064 u15 15) u79 79),Z7760⟩,⟨(R u117 Z1053 117),(R u114 Z2599 114),(R (R Z4994 u15 15) u79 79),(R u117 Z1053 117)⟩,⟨(R u58 Z1304 58),(R u121 Z2935 121),(R Z5751 u103 103),(R u58 Z1304 58)⟩⟩,⟨⟨(R u68 Z174 68),Z1782,Z3547,Z6779⟩,⟨(R u78 Z679 78),Z2242,(R (R Z4120 u15 15) u79 79),(R u78 Z679 78)⟩,⟨Z1121,Z2666,(R (R Z5032 u15 15) u79 79),Z1121⟩,⟨Z1386,(R u121 Z3037 121),Z6108,Z1386⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),Z1496,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z6280 u46 46)⟩,⟨(R u4 Z352 4),(R u53 Z1879 53),Z3739,Z7212⟩,⟨(R u65 Z849 65),(R u78 Z2383 78),(R Z4560 u106 106),(R u65 Z849 65)⟩,⟨Z1182,(R u53 Z2756 53),(R Z5371 u103 103),Z1182⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R u96 (R u78 Z1538 78) 96),(R u128 Z3311 128),Z6440⟩,⟨(R Z461 u14 14),Z2030,Z3873,Z7429⟩,⟨(R u4 Z982 4),(R (R Z2452 u79 79) u103 103),(R (R Z4935 u15 15) u79 79),(R u4 Z982 4)⟩,⟨(R u121 Z1265 121),(R u53 Z2821 53),(R Z5668 u106 106),(R u121 Z1265 121)⟩⟩,⟨⟨(R u4 Z150 4),(R u128 (R u96 Z1648 96) 128),Z3424,Z6632⟩,⟨(R u4 Z563 4),Z2219,(R (R (R Z4084 u15 15) u79 79) u106 106),(R u4 Z563 4)⟩,⟨(R u117 Z1064 117),(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R (R Z5005 u15 15) u79 79) u103 103),(R u117 Z1064 117)⟩,⟨Z1331,(R u121 Z2941 121),Z5789,Z1331⟩⟩,⟨⟨(R u65 Z214 65),Z1815,Z3583,Z6914⟩,⟨(R u78 Z685 78),Z2255,Z4175,(R u78 Z685 78)⟩,⟨Z1125,(R u53 Z2721 53),(R (R Z5039 u15 15) u79 79),Z1125⟩,⟨Z1391,(R u121 Z3041 121),Z6144,Z1391⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1505,Z3263,Z6304⟩,⟨(R u68 Z367 68),(R u117 Z1917 117),Z3763,Z7254⟩,⟨(R u114 Z908 114),Z2401,Z4612,(R u114 Z908 114)⟩,⟨(R Z1203 u32 32),(R u117 Z2783 117),Z5390,(R Z1203 u32 32)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),Z1553,Z3352,Z6508⟩,⟨(R Z514 u15 15),Z2053,Z3881,Z7448⟩,⟨(R u68 Z1002 68),Z2463,(R (R Z4964 u15 15) u79 79),(R u68 Z1002 68)⟩,⟨(R u121 Z1276 121),(R u117 Z2847 117),(R Z5718 u103 103),(R u121 Z1276 121)⟩⟩,⟨⟨(R u68 Z161 68),(R u96 Z1653 96),Z3469,Z6664⟩,⟨(R u68 Z580 68),Z2228,(R (R Z4107 u15 15) u79 79),(R u68 Z580 68)⟩,⟨Z1076,(R (R Z2635 u49 49) u59 59),(R (R (R Z5013 u15 15) u79 79) u106 106),Z1076⟩,⟨Z1341,(R u58 (R u57 Z2949 57) 58),Z5822,Z1341⟩⟩,⟨⟨(R u78 Z274 78),(R u4 Z1836 4),Z3603,Z7068⟩,⟨(R u78 Z691 78),(R Z2290 u106 106),(R Z4212 u103 103),(R u78 Z691 78)⟩,⟨Z1129,(R u53 Z2735 53),(R (R Z5051 u15 15) u79 79),Z1129⟩,⟨(R Z1419 u32 32),(R u128 Z3097 128),Z6160,(R Z1419 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1521 u14 14) u32 32),(R u128 (R u96 Z3300 96) 128),Z6320⟩,⟨(R u1 Z389 1),(R Z1950 u46 46),Z3823,Z7280⟩,⟨Z958,Z2406,Z4644,Z958⟩,⟨(R u96 Z1210 96),(R u117 Z2787 117),(R Z5456 u103 103),(R u96 Z1210 96)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z1571,Z3375,Z6524⟩,⟨(R Z541 u79 79),Z2082,Z3885,Z7480⟩,⟨(R u68 Z1012 68),(R (R Z2478 u46 46) u64 64),(R (R Z4972 u15 15) u79 79),(R u68 Z1012 68)⟩,⟨Z1288,(R Z2883 u64 64),(R Z5730 u103 103),Z1288⟩⟩,⟨⟨(R u68 Z169 68),(R u65 Z1698 65),Z3491,(R Z6692 u46 46)⟩,⟨(R u68 Z592 68),Z2238,(R (R Z4114 u15 15) u79 79),(R u68 Z592 68)⟩,⟨Z1114,(R Z2660 u113 113),(R (R (R Z5019 u15 15) u79 79) u106 106),Z1114⟩,⟨Z1373,(R u58 (R u57 Z2956 57) 58),Z6008,Z1373⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R u68 Z1851 68),Z3675,Z7074⟩,⟨(R u78 Z697 78),(R (R (R Z2316 u41 41) u46 46) u61 61),(R Z4384 u106 106),(R u78 Z697 78)⟩,⟨Z1161,(R u117 Z2741 117),(R (R Z5056 u15 15) u79 79),Z1161⟩,⟨Z1424,(R u121 (R u117 Z3148 117) 121),(R Z6220 u46 46),Z1424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1470 u25 25) u61 61),Z3211,Z6268⟩,⟨(R u4 Z346 4),(R u68 Z1860 68),Z3733,Z7080⟩,⟨(R u96 (R u78 Z796 78) 96),Z2347,(R Z4544 u103 103),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1178,(R u117 Z2751 117),Z5192,Z1178⟩⟩,⟨⟨(R u4 (R u1 Z39 1) 4),(R u78 Z1532 78),(R u128 (R u96 Z3308 96) 128),Z6340⟩,⟨(R u65 Z427 65),Z1982,Z3861,(R Z7407 u46 46)⟩,⟨Z968,Z2415,(R (R (R Z4911 u15 15) u79 79) u106 106),Z968⟩,⟨(R u96 Z1222 96),(R u53 Z2818 53),(R Z5655 u103 103),(R u96 Z1222 96)⟩⟩,⟨⟨(R u4 Z146 4),(R u128 (R u96 Z1641 96) 128),Z3415,(R Z6588 u46 46)⟩,⟨(R u4 Z554 4),(R u121 Z2128 121),(R (R Z4068 u15 15) u79 79),Z7824⟩,⟨(R u117 Z1056 117),(R u114 Z2602 114),(R (R Z5000 u15 15) u79 79),(R u117 Z1056 117)⟩,⟨Z1305,(R u121 Z2937 121),(R Z5761 u106 106),Z1305⟩⟩,⟨⟨(R u1 Z180 1),Z1787,Z3548,Z6785⟩,⟨(R u78 Z680 78),Z2243,Z4143,(R u78 Z680 78)⟩,⟨Z1122,Z2671,(R (R Z5033 u15 15) u79 79),Z1122⟩,⟨Z1388,(R u121 Z3038 121),Z6112,Z1388⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),Z1497,(R (R Z3235 u61 61) u64 64),Z6284⟩,⟨(R u4 Z353 4),(R u53 Z1885 53),Z3756,Z7224⟩,⟨Z885,(R u78 Z2384 78),(R Z4572 u106 106),Z885⟩,⟨Z1186,(R u53 Z2757 53),Z5382,Z1186⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),(R u96 (R u78 Z1540 78) 96),Z3331,Z6472⟩,⟨(R u78 Z472 78),Z2032,Z3874,Z7431⟩,⟨(R u4 Z987 4),Z2454,(R (R (R Z4942 u15 15) u79 79) u106 106),(R u4 Z987 4)⟩,⟨(R u121 Z1268 121),(R u117 Z2833 117),Z5706,(R u121 Z1268 121)⟩⟩,⟨⟨(R u4 Z151 4),(R u128 (R u96 Z1650 96) 128),Z3425,Z6644⟩,⟨(R u4 Z566 4),Z2222,(R (R Z4088 u15 15) u79 79),(R u4 Z566 4)⟩,⟨(R u117 Z1065 117),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R (R Z5010 u15 15) u79 79) u103 103),(R u117 Z1065 117)⟩,⟨(R Z1336 u122 122),(R u121 Z2944 121),Z5795,(R Z1336 u122 122)⟩⟩,⟨⟨(R Z249 u14 14),(R u4 Z1825 4),Z3586,Z7019⟩,⟨(R u78 Z687 78),Z2276,Z4179,(R u78 Z687 78)⟩,⟨Z1126,(R u53 Z2725 53),(R (R Z5040 u15 15) u79 79),Z1126⟩,⟨Z1392,Z3052,Z6148,Z1392⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1507,(R u128 (R u96 Z3294 96) 128),Z6308⟩,⟨(R u68 Z371 68),Z1924,Z3787,Z7262⟩,⟨Z911,Z2402,Z4616,Z911⟩,⟨Z1205,(R u117 (R u114 Z2784 114) 117),Z5396,Z1205⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),Z1564,Z3353,Z6512⟩,⟨(R Z515 u15 15),(R Z2078 u103 103),Z3882,Z7450⟩,⟨(R u68 Z1004 68),Z2472,(R (R Z4967 u15 15) u79 79),(R u68 Z1004 68)⟩,⟨(R u121 Z1277 121),Z2859,(R Z5724 u103 103),(R u121 Z1277 121)⟩⟩,⟨⟨(R u68 Z162 68),Z1659,Z3470,Z6668⟩,⟨(R u68 Z581 68),Z2234,(R (R Z4108 u15 15) u79 79),(R u68 Z581 68)⟩,⟨Z1087,(R (R Z2639 u49 49) u59 59),(R (R (R Z5014 u15 15) u79 79) u106 106),Z1087⟩,⟨Z1346,(R u58 (R u57 Z2950 57) 58),Z5836,Z1346⟩⟩,⟨⟨Z277,(R u4 Z1837 4),Z3613,Z7069⟩,⟨(R u78 Z693 78),(R Z2291 u106 106),(R Z4216 u106 106),(R u78 Z693 78)⟩,⟨Z1135,(R u117 Z2737 117),(R (R Z5052 u15 15) u79 79),Z1135⟩,⟨(R Z1420 u32 32),(R Z3102 u122 122),Z6176,(R Z1420 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z1526 u14 14) u32 32),(R u128 (R u96 Z3303 96) 128),Z6324⟩,⟨(R u1 Z392 1),Z1968,Z3826,(R Z7287 u46 46)⟩,⟨Z961,Z2407,Z4700,Z961⟩,⟨Z1212,(R u117 Z2789 117),(R Z5534 u103 103),Z1212⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u96 Z1580 96),Z3378,Z6540⟩,⟨Z543,(R u121 Z2121 121),(R (R Z4052 u15 15) u79 79),(R Z7483 u46 46)⟩,⟨(R u68 Z1013 68),(R u128 Z2488 128),(R (R Z4975 u15 15) u79 79),(R u68 Z1013 68)⟩,⟨Z1299,(R u128 Z2902 128),(R Z5731 u103 103),Z1299⟩⟩,⟨⟨(R u68 Z170 68),Z1712,Z3540,Z6704⟩,⟨Z599,Z2239,(R (R Z4115 u15 15) u79 79),Z599⟩,⟨Z1115,(R Z2662 u113 113),(R (R (R Z5020 u15 15) u79 79) u106 106),Z1115⟩,⟨Z1377,(R u121 Z3026 121),Z6020,Z1377⟩⟩,⟨⟨Z334,(R u68 Z1853 68),Z3684,Z7075⟩,⟨(R u78 Z698 78),(R (R (R Z2318 u41 41) u46 46) u61 61),Z4416,(R u78 Z698 78)⟩,⟨Z1167,(R u117 Z2743 117),(R Z5077 u103 103),Z1167⟩,⟨(R u96 Z1427 96),(R u121 (R u117 Z3149 117) 121),Z6224,(R u96 Z1427 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1473 u25 25) u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64),Z6272⟩,⟨(R u4 Z347 4),(R u68 Z1862 68),Z3735,Z7185⟩,⟨(R u96 (R u78 Z798 78) 96),(R u78 Z2378 78),(R Z4549 u103 103),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1179,(R u117 (R Z2752 u113 113) 117),(R Z5329 u103 103),Z1179⟩⟩,⟨⟨(R u68 (R u65 Z62 65) 68),(R u78 Z1534 78),(R u128 (R u96 Z3309 96) 128),Z6344⟩,⟨(R u65 Z428 65),Z1984,Z3866,Z7418⟩,⟨Z970,Z2418,(R (R Z4919 u15 15) u79 79),Z970⟩,⟨(R u96 Z1223 96),(R u53 Z2819 53),(R Z5660 u103 103),(R u96 Z1223 96)⟩⟩,⟨⟨(R u4 Z147 4),(R u128 (R u96 Z1642 96) 128),Z3418,Z6592⟩,⟨(R u4 Z557 4),Z2189,(R (R (R Z4080 u15 15) u79 79) u103 103),Z7834⟩,⟨(R u117 Z1058 117),(R u114 Z2605 114),(R (R (R (R Z5002 u15 15) u79 79) u103 103) u106 106),(R u117 Z1058 117)⟩,⟨Z1322,(R u121 Z2938 121),(R Z5764 u106 106),Z1322⟩⟩,⟨⟨(R u65 Z202 65),Z1790,Z3551,Z6788⟩,⟨(R u78 Z682 78),Z2248,(R Z4152 u106 106),(R u78 Z682 78)⟩,⟨Z1123,(R Z2692 u50 50),(R (R Z5034 u15 15) u79 79),Z1123⟩,⟨Z1389,(R u121 Z3039 121),Z6132,Z1389⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1498,(R (R Z3237 u59 59) u61 61),Z6296⟩,⟨(R u68 Z361 68),(R u117 Z1905 117),Z3758,Z7235⟩,⟨Z895,(R u78 Z2394 78),(R Z4580 u106 106),Z895⟩,⟨Z1189,(R u117 (R u114 Z2780 114) 117),Z5383,Z1189⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),(R u96 (R u78 Z1542 78) 96),Z3337,Z6484⟩,⟨(R u78 Z478 78),Z2038,Z3875,Z7439⟩,⟨(R u4 Z990 4),Z2459,(R (R Z4950 u15 15) u79 79),(R u4 Z990 4)⟩,⟨(R u121 Z1271 121),(R u117 Z2836 117),(R (R Z5715 u103 103) u106 106),(R u121 Z1271 121)⟩⟩,⟨⟨(R u4 Z158 4),(R u128 (R u96 Z1651 96) 128),Z3428,Z6656⟩,⟨(R u68 Z574 68),Z2224,(R (R Z4092 u15 15) u79 79),(R u68 Z574 68)⟩,⟨(R u117 Z1067 117),(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R (R Z5011 u15 15) u79 79) u103 103),(R u117 Z1067 117)⟩,⟨(R Z1337 u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z5801,(R Z1337 u122 122)⟩⟩,⟨⟨(R Z250 u14 14),(R u4 Z1828 4),Z3589,Z7028⟩,⟨(R u78 Z688 78),Z2278,Z4180,(R u78 Z688 78)⟩,⟨Z1127,(R u53 Z2728 53),(R (R Z5041 u15 15) u79 79),Z1127⟩,⟨(R Z1415 u32 32),Z3072,Z6152,(R Z1415 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1509,(R u128 (R u96 Z3297 96) 128),Z6312⟩,⟨(R u68 Z372 68),Z1937,Z3789,Z7269⟩,⟨Z917,Z2403,Z4632,Z917⟩,⟨(R Z1208 u32 32),(R u117 (R u114 Z2785 114) 117),Z5402,(R Z1208 u32 32)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),Z1566,Z3355,Z6516⟩,⟨Z535,(R Z2079 u103 103),Z3883,(R Z7464 u46 46)⟩,⟨(R u68 Z1006 68),(R (R Z2475 u46 46) u64 64),(R (R (R Z4968 u15 15) u79 79) u103 103),(R u68 Z1006 68)⟩,⟨(R u121 Z1279 121),Z2878,(R Z5725 u103 103),(R u121 Z1279 121)⟩⟩,⟨⟨(R u68 Z163 68),(R u1 Z1663 1),Z3471,(R Z6676 u46 46)⟩,⟨(R u68 Z587 68),Z2236,(R (R Z4112 u15 15) u79 79),(R u68 Z587 68)⟩,⟨Z1088,Z2649,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1088⟩,⟨Z1347,(R u58 (R u57 Z2952 57) 58),Z5972,Z1347⟩⟩,⟨⟨(R Z328 u79 79),(R u4 Z1838 4),Z3642,Z7070⟩,⟨(R u78 Z694 78),Z2293,(R Z4276 u106 106),(R u78 Z694 78)⟩,⟨Z1151,(R u117 Z2739 117),(R (R Z5054 u15 15) u79 79),Z1151⟩,⟨(R u96 Z1421 96),(R u121 (R u117 Z3136 117) 121),Z6196,(R u96 Z1421 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u96 Z1527 96),(R u128 (R u96 Z3305 96) 128),Z6328⟩,⟨(R u1 Z398 1),Z1973,Z3829,Z7290⟩,⟨Z964,Z2409,Z4704,Z964⟩,⟨(R u96 Z1213 96),(R u53 Z2808 53),(R Z5541 u103 103),(R u96 Z1213 96)⟩⟩,⟨⟨(R u4 Z143 4),(R u96 Z1581 96),Z3380,Z6548⟩,⟨Z546,(R u121 Z2123 121),(R (R Z4056 u15 15) u79 79),Z7624⟩,⟨(R u53 Z1032 53),(R u128 Z2497 128),(R (R Z4977 u15 15) u79 79),(R u53 Z1032 53)⟩,⟨Z1300,(R u128 Z2903 128),(R Z5736 u103 103),Z1300⟩⟩,⟨⟨(R u68 Z172 68),(R Z1760 u106 106),Z3545,Z6733⟩,⟨(R (R Z620 u14 14) u15 15),Z2240,(R (R Z4116 u15 15) u79 79),(R (R Z620 u14 14) u15 15)⟩,⟨Z1117,(R Z2663 u113 113),(R (R Z5027 u15 15) u79 79),Z1117⟩,⟨Z1379,(R u121 Z3028 121),Z6044,Z1379⟩⟩,⟨⟨(R u4 Z339 4),(R u68 Z1854 68),Z3691,Z7077⟩,⟨(R u78 Z702 78),Z2322,Z4499,(R u78 Z702 78)⟩,⟨Z1172,(R u117 Z2745 117),Z5086,Z1172⟩,⟨(R u96 Z1433 96),Z3158,Z6236,(R u96 Z1433 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1495,(R (R (R Z3233 u59 59) u61 61) u64 64),Z6276⟩,⟨(R u4 Z351 4),(R u68 Z1864 68),Z3738,Z7199⟩,⟨(R u65 Z840 65),Z2382,(R Z4556 u106 106),(R u65 Z840 65)⟩,⟨Z1180,(R u53 Z2755 53),Z5339,Z1180⟩⟩,⟨⟨(R u68 (R u65 Z63 65) 68),(R u96 Z1537 96),(R u128 (R u96 Z3310 96) 128),Z6392⟩,⟨Z440,Z1998,Z3868,Z7420⟩,⟨(R u4 Z976 4),(R (R Z2451 u79 79) u103 103),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u4 Z976 4)⟩,⟨Z1231,(R u53 Z2820 53),(R Z5664 u106 106),Z1231⟩⟩,⟨⟨(R u4 Z148 4),(R u128 (R u96 Z1647 96) 128),Z3422,Z6620⟩,⟨(R u4 Z560 4),(R (R Z2212 u41 41) u59 59),(R (R (R Z4082 u15 15) u79 79) u106 106),Z7846⟩,⟨(R u117 Z1059 117),(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R (R Z5004 u15 15) u79 79) u103 103),(R u117 Z1059 117)⟩,⟨Z1325,(R u121 Z2940 121),(R Z5770 u106 106),Z1325⟩⟩,⟨⟨(R u65 Z213 65),(R Z1814 u103 103),Z3582,Z6790⟩,⟨(R u78 Z683 78),Z2254,Z4171,(R u78 Z683 78)⟩,⟨Z1124,(R u114 Z2694 114),(R (R Z5035 u15 15) u79 79),Z1124⟩,⟨Z1390,(R u121 Z3040 121),Z6136,Z1390⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1500,(R u128 Z3247 128),Z6300⟩,⟨(R u68 Z366 68),(R u117 Z1914 117),Z3762,Z7245⟩,⟨(R u114 Z903 114),(R Z2395 u106 106),Z4592,(R u114 Z903 114)⟩,⟨Z1192,(R u117 Z2782 117),Z5389,Z1192⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),(R u78 Z1545 78),Z3351,Z6500⟩,⟨(R Z490 u106 106),Z2044,Z3880,Z7441⟩,⟨(R u68 Z999 68),Z2461,(R (R (R Z4956 u15 15) u79 79) u106 106),(R u68 Z999 68)⟩,⟨(R u121 Z1274 121),(R u117 Z2845 117),(R Z5717 u103 103),(R u121 Z1274 121)⟩⟩,⟨⟨(R u68 Z160 68),(R u128 (R u96 Z1652 96) 128),Z3441,(R Z6660 u46 46)⟩,⟨(R u68 Z577 68),Z2225,(R (R Z4101 u15 15) u79 79),(R u68 Z577 68)⟩,⟨(R u117 Z1069 117),Z2623,(R (R (R Z5012 u15 15) u79 79) u106 106),(R u117 Z1069 117)⟩,⟨(R Z1339 u122 122),(R u58 (R u57 Z2947 57) 58),Z5821,(R Z1339 u122 122)⟩⟩,⟨⟨Z264,(R u4 Z1831 4),Z3591,Z7050⟩,⟨(R u78 Z689 78),(R Z2289 u106 106),Z4187,(R u78 Z689 78)⟩,⟨Z1128,(R u53 Z2729 53),(R (R Z5049 u15 15) u79 79),Z1128⟩,⟨(R Z1416 u32 32),(R u128 Z3095 128),(R Z6156 u46 46),(R Z1416 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1518,(R u128 (R u96 Z3299 96) 128),Z6316⟩,⟨(R u68 Z379 68),(R Z1945 u46 46),Z3800,Z7275⟩,⟨Z935,Z2404,Z4636,Z935⟩,⟨Z1209,(R u117 (R u114 Z2786 114) 117),Z5417,Z1209⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),Z1568,Z3373,(R Z6520 u46 46)⟩,⟨(R Z540 u79 79),(R Z2081 u103 103),Z3884,(R Z7479 u46 46)⟩,⟨(R u68 Z1008 68),(R (R Z2477 u46 46) u64 64),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u68 Z1008 68)⟩,⟨(R u121 Z1280 121),(R Z2880 u64 64),(R Z5729 u103 103),(R u121 Z1280 121)⟩⟩,⟨⟨(R u68 Z168 68),(R u65 Z1689 65),Z3472,Z6680⟩,⟨(R u68 Z590 68),Z2237,(R (R Z4113 u15 15) u79 79),(R u68 Z590 68)⟩,⟨Z1090,Z2658,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1090⟩,⟨Z1349,(R u58 (R u57 Z2953 57) 58),Z5992,Z1349⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R u68 Z1848 68),Z3645,Z7071⟩,⟨(R u78 Z696 78),(R Z2294 u106 106),Z4364,(R u78 Z696 78)⟩,⟨Z1160,(R u117 Z2740 117),(R (R Z5055 u15 15) u79 79),Z1160⟩,⟨Z1423,(R u121 (R u117 Z3142 117) 121),Z6212,Z1423⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u96 (R u78 Z1529 78) 96),(R u128 (R u96 Z3306 96) 128),Z6332⟩,⟨(R u65 Z415 65),Z1974,Z3830,Z7302⟩,⟨Z966,Z2412,Z4716,Z966⟩,⟨(R u96 Z1217 96),(R u53 Z2809 53),Z5586,(R u96 Z1217 96)⟩⟩,⟨⟨(R u4 Z144 4),(R u96 Z1584 96),Z3412,(R Z6556 u46 46)⟩,⟨(R u4 Z548 4),(R u121 Z2125 121),(R (R Z4060 u15 15) u79 79),Z7754⟩,⟨(R u53 Z1038 53),(R u114 Z2598 114),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u53 Z1038 53)⟩,⟨Z1302,Z2908,(R Z5737 u103 103),Z1302⟩⟩,⟨⟨(R u68 Z173 68),Z1765,Z3546,Z6761⟩,⟨(R u78 Z635 78),Z2241,(R (R Z4118 u15 15) u79 79),(R u78 Z635 78)⟩,⟨Z1118,(R Z2665 u113 113),(R (R Z5029 u15 15) u79 79),Z1118⟩,⟨Z1384,(R u121 Z3029 121),Z6080,Z1384⟩⟩,⟨⟨(R u4 Z341 4),(R u68 Z1857 68),Z3696,(R Z7078 u46 46)⟩,⟨Z758,Z2345,(R Z4521 u103 103),Z758⟩,⟨Z1174,(R u117 Z2749 117),Z5087,Z1174⟩,⟨Z1450,(R (R (R Z3182 u46 46) u61 61) u64 64),Z6252,Z1450⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11144 ok11144)
