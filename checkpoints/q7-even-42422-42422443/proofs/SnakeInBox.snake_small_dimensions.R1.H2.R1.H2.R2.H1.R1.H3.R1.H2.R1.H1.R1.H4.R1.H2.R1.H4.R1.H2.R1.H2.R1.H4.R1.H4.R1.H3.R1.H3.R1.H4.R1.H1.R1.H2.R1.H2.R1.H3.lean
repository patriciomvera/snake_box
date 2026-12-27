import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s44021 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16712130793) (lf 8191345238716696985614) (lf 90117)) (node (lf 35736342749201) (lf 963864887317676076) (lf 35736342749201) (lf 35736342749201)) (node (lf 35738356260897) (lf 1144034160575987758) (lf 35738356260897) (lf 35738356260897)) (node (lf 1117012018962432152) (lf 1130507970007253012) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 1646725) (lf 3178765) (lf 999887084514967578) (lf 1646725)) (node (lf 1384613) (lf 126452897726518) (lf 1384613) (lf 1384613)) (node (lf 5973286983) (lf 1035945568885194806) (lf 5973286983) (lf 5973286983)) (node (lf 811043) (lf 1022425977802244128) (lf 811043) (lf 811043))) (node (node (lf 11879456909) (lf 3506487) (lf 8191210149419573297200) (lf 11879456909)) (node (lf 12953460881) (lf 16912449541) (lf 12953460881) (lf 12953460881)) (node (lf 44535523139655) (lf 8486430127586663841868) (lf 44535523139655) (lf 44535523139655)) (node (lf 109412288176133264657432618) (lf 1130511271226540092) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 50031738707987) (lf 3506535) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004372998078634) (lf 7084387488397454164012) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832836805) (lf 1022405085738827788) (lf 14832836805) (lf 14832836805)) (node (lf 974947) (lf 7010429357724455305228) (lf 974947) (lf 974947)))) (node (node (node (lf 1335431) (lf 2072701) (lf 8191210134026410508308) (lf 1335431)) (node (lf 11476967587) (lf 102263507337262) (lf 11476967587) (lf 11476967587)) (node (lf 12953559201) (lf 7527109350565335220276) (lf 12953559201) (lf 12953559201)) (node (lf 9224371956933029675210) (lf 1022408384944848918) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 11476787339) (lf 3293461) (lf 8191093047033168429088) (lf 11476787339)) (node (lf 837764100167843978) (lf 1135009369605242938) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15638077641) (lf 8043645209526441345082) (lf 15638077641) (lf 15638077641)) (node (lf 9003074085041039229124) (lf 1022421580024102948) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14161207443) (lf 3162439) (lf 8191291220809935880252) (lf 14161207443)) (node (lf 11363716799950764785684) (lf 1135033558995271782) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 114912858267791) (lf 9298140911126400680014) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 1044959920737026108) (lf 1941613) (lf 1941613))) (node (node (lf 14832607373) (lf 3391859) (lf 14832607373) (lf 14832607373)) (node (lf 103916399665325) (lf 8412643133699505373228) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232775721043) (lf 1130517865075179532) (lf 52232775721043) (lf 52232775721043)) (node (lf 2023603) (lf 8117360102938608271372) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1351813) (lf 8523604031) (lf 6936714444521079078934) (lf 1351813)) (node (lf 125906229502117) (lf 138547391594542) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 117659824472116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 124805307432986) (lf 1826911) (lf 1826911))) (node (node (lf 25840603766799) (lf 3244321) (lf 7231970443788607258660) (lf 25840603766799)) (node (lf 130304007577765) (lf 1144019867529101376) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698504387) (lf 125356808634426) (lf 14698504387) (lf 14698504387)) (node (lf 9076843046387410583718) (lf 1130506871703568422) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 47832447049751) (lf 3244369) (lf 8560289170271767347292) (lf 47832447049751)) (node (lf 11437512784544503578646) (lf 112160789856286) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12396576851988690042896) (lf 139652339056726) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15906480301) (lf 1022438074846249028) (lf 15906480301) (lf 15906480301))) (node (node (lf 52229017165839) (lf 3539325) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564735) (lf 864790088797028398) (lf 1564735) (lf 1564735)) (node (lf 135804653084887) (lf 1130493675953225742) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712114405) (lf 7010438366023221690382) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 598021) (lf 3227907) (lf 7674692293861860409366) (lf 598021)) (node (lf 1035920284480454790) (lf 1144013270459334708) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217821735768226848774) (lf 12482723894) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140202699612367) (lf 124809468690458) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1187857) (lf 3457325) (lf 7231979452087373643814) (lf 1187857)) (node (lf 91277957943850287122169870) (lf 1144031962157006934) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724082885) (lf 9371909865326282195008) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241481) (lf 1130507971886301232) (lf 15638241481) (lf 15638241481))) (node (node (lf 2214797335) (lf 3539291) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 1116987273641312300) (lf 1531963) (lf 1531963)) (node (lf 6107586627) (lf 138553901154406) (lf 6107586627) (lf 6107586627)) (node (lf 16040730801) (lf 1044959922079203408) (lf 16040730801) (lf 16040730801))) (node (node (lf 105014166282391) (lf 10604290078) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216705567) (lf 1116998268757737518) (lf 69823216705567) (lf 69823216705567)) (node (lf 9076798001593970114710) (lf 1022438071222370318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800631) (lf 6125057700878335901710) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 155655) (lf 16712114393) (lf 7010501419716539875348) (lf 155655)) (node (lf 1297071879269629968) (lf 11543830572) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 4362592289) (lf 16912449582) (lf 4362592289) (lf 4362592289)) (node (lf 52232909905995) (lf 1022431474555158548) (lf 52232909905995) (lf 52232909905995))) (node (node (lf 1384601) (lf 3293453) (lf 990888681219162138) (lf 1384601)) (node (lf 1908905) (lf 139646903238710) (lf 1908905) (lf 1908905)) (node (lf 7047028805) (lf 1135026961187029046) (lf 7047028805) (lf 7047028805)) (node (lf 1859747) (lf 1022435873407041568) (lf 1859747) (lf 1859747))) (node (node (lf 14027202705) (lf 3440955) (lf 8560280138883256778800) (lf 14027202705)) (node (lf 3959857203) (lf 17046683653) (lf 3959857203) (lf 3959857203)) (node (lf 52232104534087) (lf 8486484170782192386124) (lf 52232104534087) (lf 52232104534087)) (node (lf 1941707) (lf 936852083230507068) (lf 1941707) (lf 1941707))) (node (node (lf 10404369013426501148690) (lf 3260777) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723839311931) (lf 8412553061706957799468) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564237461) (lf 1022413881831981068) (lf 14564237461) (lf 14564237461)) (node (lf 811091) (lf 6493929530858903093260) (lf 811091) (lf 811091)))) (node (node (node (lf 1597579) (lf 8389501021) (lf 792716001010728982) (lf 1597579)) (node (lf 12013887651) (lf 112159246352430) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 102266661453876) (lf 1597507) (lf 1597507)) (node (lf 1126021967331868874) (lf 1130506870629826582) (lf 1126021967331868874) (lf 1126021967331868874))) (node (node (lf 9887652990688889487364) (lf 3227927) (lf 7010609512704666730528) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 918839886160166976) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 9298023806540972556346) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 1130512369127571492) (lf 1892455) (lf 1892455))) (node (node (lf 1243006692703223812) (lf 3293511) (lf 8191237178713918963774) (lf 1243006692703223812)) (node (lf 12148170917) (lf 1144050653854679160) (lf 12148170917) (lf 12148170917)) (node (lf 122609439694991) (lf 138552290541646) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389501005) (lf 1022431477373730878) (lf 8389501005) (lf 8389501005))) (node (node (lf 120958896832652) (lf 3539315) (lf 120958896832652) (lf 120958896832652)) (node (lf 139100906021037) (lf 117659287601196) (lf 139100906021037) (lf 139100906021037)) (node (lf 52232775720983) (lf 1022439170599796748) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 7305766414088694906892) (lf 1859795) (lf 1859795)))) (node (node (node (lf 188423) (lf 1148555360443678942) (lf 7010510428015306260502) (lf 188423)) (node (lf 8412526040113556504708) (lf 98964972421172) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369543875) (lf 126455917625396) (lf 15369543875) (lf 15369543875)) (node (lf 69825364451407) (lf 124806381305882) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 81605370651179753903570950) (lf 3178789) (lf 8191210142822503530532) (lf 81605370651179753903570950)) (node (lf 6936768500368374268044) (lf 1035940071326973957) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132458688581) (lf 139650460008506) (lf 51132458688581) (lf 51132458688581)) (node (lf 57731273498665) (lf 1022425978204897318) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 84023517546408279781031942) (lf 3473751) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953493657) (lf 119857371365406) (lf 12953493657) (lf 12953493657)) (node (lf 1513254010118275088) (lf 126458467762266) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7449927727) (lf 1130517868967493702) (lf 7449927727) (lf 7449927727))) (node (node (lf 52228882915351) (lf 3441023) (lf 52228882915351) (lf 52228882915351)) (node (lf 69823350956091) (lf 112155286749230) (lf 69823350956091) (lf 69823350956091)) (node (lf 135804250415255) (lf 846754801915494414) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072821) (lf 747675606019424270) (lf 2072821) (lf 2072821)))) (node (node (node (lf 335897) (lf 3416479) (lf 8560136009401529499670) (lf 335897)) (node (lf 1384489) (lf 105562176487478) (lf 1384489) (lf 1384489)) (node (lf 118211393151171) (lf 981890277923356726) (lf 118211393151171) (lf 118211393151171)) (node (lf 122609976598687) (lf 1130493677161185312) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 5435957263) (lf 3457327) (lf 8191210143922015158310) (lf 5435957263)) (node (lf 35737416622125) (lf 1035947769988956250) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510062301381) (lf 125357211287616) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712016041) (lf 1022435874480783408) (lf 16712016041) (lf 16712016041))) (node (node (lf 5972959257) (lf 3318163) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550665770) (lf 6862999537914772619308) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728659) (lf 139654889193596) (lf 1728659) (lf 1728659)) (node (lf 15638077617) (lf 1044959922616074328) (lf 15638077617) (lf 15638077617))) (node (node (lf 122608365609119) (lf 1144001175697211422) (lf 122608365609119) (lf 122608365609119)) (node (lf 69823216607263) (lf 981896874993221678) (lf 69823216607263) (lf 69823216607263)) (node (lf 1549287205854838808) (lf 1044959917650018318) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 17114800375) (lf 6936723447322287325198) (lf 17114800375) (lf 17114800375))))) (node (node (node (node (lf 548899) (lf 1024123) (lf 6936768486617095995412) (lf 548899)) (node (lf 10805829777) (lf 1116987274514333740) (lf 10805829777) (lf 10805829777)) (node (lf 4362477601) (lf 837768490630168628) (lf 4362477601) (lf 4362477601)) (node (lf 104576584825608357357961290) (lf 1022438071625023508) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 1138699) (lf 3244303) (lf 999902477677985818) (lf 1138699)) (node (lf 3959808043) (lf 963872583899070522) (lf 3959808043) (lf 3959808043)) (node (lf 13490512069) (lf 16643981366) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076773038304280644) (lf 1022439171941974048) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 3422724115) (lf 3350935) (lf 7969849227131725791292) (lf 3422724115)) (node (lf 12148170899) (lf 1035953267547095140) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929465358) (lf 136353133035596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958091) (lf 1022435875286089788) (lf 1958091) (lf 1958091))) (node (node (lf 12684894357) (lf 3391851) (lf 12684894357) (lf 12684894357)) (node (lf 35738221977645) (lf 105564659515436) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443285653) (lf 1130506869958737932) (lf 16443285653) (lf 16443285653)) (node (lf 2023669) (lf 6125057699778824273932) (lf 2023669) (lf 2023669)))) (node (node (node (lf 7158066364012550996100) (lf 114852565098911132447113276) (lf 999881586956779542) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 119855693643822) (lf 55528894341157) (lf 55528894341157)) (node (lf 97322144410151951708749891) (lf 105565196386356) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 191323345494092) (lf 1022431474689376278) (lf 191323345494092) (lf 191323345494092))) (node (node (lf 11610988683) (lf 3162395) (lf 8191345248612301635616) (lf 11610988683)) (node (lf 90673421238059478307651620) (lf 12886007872) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107521091) (lf 8043708259921224646714) (lf 6107521091) (lf 6107521091)) (node (lf 108203214782563297027211302) (lf 1022438072698765348) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12147925139) (lf 3457357) (lf 8191291221909447508030) (lf 12147925139)) (node (lf 12685058197) (lf 10603577374) (lf 12685058197) (lf 12685058197)) (node (lf 8191291231262545068174) (lf 9372081009808703979598) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2072813) (lf 1130525565012131902) (lf 2072813) (lf 2072813))) (node (node (lf 18144022454295) (lf 3187075) (lf 18144022454295) (lf 18144022454295)) (node (lf 139101174472885) (lf 125355869110316) (lf 139101174472885) (lf 139101174472885)) (node (lf 47834326425623) (lf 1130484879860072462) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007157) (lf 8191291194421656813580) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1237127) (lf 9408965512754617893054) (lf 7010555464011580047382) (lf 1237127)) (node (lf 56628540153895) (lf 864790093561856052) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412634141899923931268) (lf 8486529193584326639668) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 52232641437727) (lf 138001460477978) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 87420906365067) (lf 3309861) (lf 6936768496512700645414) (lf 87420906365067)) (node (lf 8707709974640019669132) (lf 963883579015348302) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 9298194943326812946490) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257893) (lf 1022438072832983078) (lf 15638257893) (lf 15638257893))) (node (node (lf 118208171532435) (lf 3227993) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711688361) (lf 138549069316126) (lf 16711688361) (lf 16711688361)) (node (lf 14027448465) (lf 8486529214475047567450) (lf 14027448465) (lf 14027448465)) (node (lf 1958119) (lf 1130524466037358662) (lf 1958119) (lf 1958119))) (node (node (lf 34636696838159) (lf 3309953) (lf 34636696838159) (lf 34636696838159)) (node (lf 35738356146207) (lf 138546787041326) (lf 35738356146207) (lf 35738356146207)) (node (lf 122609976533143) (lf 1022424877082640398) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007221) (lf 990869989521309710) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1106053) (lf 3547567) (lf 8560145016600784257046) (lf 1106053)) (node (lf 3288670245) (lf 117656670355510) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 1144019866924613686) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1004422578034032798) (lf 1130500274231050272) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 3288604689) (lf 3309873) (lf 7305757426680649449520) (lf 3288604689)) (node (lf 11215908654132681310224) (lf 15301927012) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 121509793800333) (lf 139650862661696) (lf 121509793800333) (lf 121509793800333)) (node (lf 893003) (lf 1022439173015715888) (lf 893003) (lf 893003))) (node (node (lf 14563877015) (lf 3424613) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124557991190806554) (lf 98967589650476) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14698569923) (lf 9372081021903331885156) (lf 14698569923) (lf 14698569923)) (node (lf 130857723101360) (lf 1044959923018727518) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 122608365592719) (lf 94566925910060) (lf 122608365592719) (lf 122608365592719)) (node (lf 140200551866527) (lf 13825065006) (lf 140200551866527) (lf 140200551866527)) (node (lf 1549304248486395928) (lf 1130491477332590612) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 17114783959) (lf 7010609502809062080526) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 1335429) (lf 2072827) (lf 7010609506107596963860) (lf 1335429)) (node (lf 12953329809) (lf 1144008872412823596) (lf 12953329809) (lf 12953329809)) (node (lf 12953575601) (lf 12080037940) (lf 12953575601) (lf 12953575601)) (node (lf 104576584825607806998102042) (lf 137998775828502) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 5033385995) (lf 3178773) (lf 1044939574134423578) (lf 5033385995)) (node (lf 12550774955) (lf 1026922978548154426) (lf 12550774955) (lf 12550774955)) (node (lf 14027399365) (lf 1144039658134208566) (lf 14027399365) (lf 14027399365)) (node (lf 134705812644037) (lf 1022413883442593828) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10134659219) (lf 3195205) (lf 8191237177614407335996) (lf 10134659219)) (node (lf 1482805) (lf 1144039658604183652) (lf 1482805) (lf 1482805)) (node (lf 122609573945547) (lf 9298194953222417596492) (lf 122609573945547) (lf 122609573945547)) (node (lf 2056395) (lf 1130524465366270012) (lf 2056395) (lf 2056395))) (node (node (lf 14832607393) (lf 3539307) (lf 14832607393) (lf 14832607393)) (node (lf 106115557187765) (lf 9371810775139363586092) (lf 106115557187765) (lf 106115557187765)) (node (lf 1098997070428668052) (lf 1130511268005314572) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007219) (lf 8191093036038052151308) (lf 2007219) (lf 2007219)))) (node (node (node (lf 303109) (lf 1139548160517701820) (lf 7010483406417541988374) (lf 303109)) (node (lf 95119098552483) (lf 125353386082350) (lf 95119098552483) (lf 95119098552483)) (node (lf 14161600707) (lf 112162266251316) (lf 14161600707) (lf 14161600707)) (node (lf 16980353243) (lf 1022438071759241238) (lf 16980353243) (lf 16980353243))) (node (node (lf 13758505101) (lf 3408159) (lf 7010555471708161441828) (lf 13758505101)) (node (lf 97318390292621) (lf 1035933476472012864) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 117660227125306) (lf 13758980235) (lf 13758980235)) (node (lf 128108608413863) (lf 1022413883576811558) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1253525) (lf 3457359) (lf 8191291225207982391364) (lf 1253525)) (node (lf 9002857884217955877012) (lf 10603642910) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8781650092016033906830) (lf 125358687682646) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676941) (lf 1022431477776384068) (lf 15906676941) (lf 15906676941))) (node (node (lf 18144022421519) (lf 3416479) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100905971885) (lf 139649520484396) (lf 139100905971885) (lf 139100905971885)) (node (lf 103367511432038389123694614) (lf 137998238957582) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566565) (lf 5903633721598635327502) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 204807) (lf 8389599297) (lf 8191147084731138834454) (lf 204807)) (node (lf 88859811084653856798556166) (lf 1035926879268028468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 864793387331960886) (lf 56630687948871) (lf 56630687948871)) (node (lf 12913288357382309134366) (lf 138002668584986) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 7600770206283894702214) (lf 3260711) (lf 7010609516003201613862) (lf 7600770206283894702214)) (node (lf 34637904994319) (lf 1144027564110495822) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947140) (lf 9298077853035035983936) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257865) (lf 1022420481317765168) (lf 15638257865) (lf 15638257865))) (node (node (lf 963857191877664902) (lf 3391835) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 136352328220824) (lf 837764092583591980) (lf 136352328220824) (lf 136352328220824)) (node (lf 1728595) (lf 136354743648356) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 1022435876628267088) (lf 16040911055) (lf 16040911055))) (node (node (lf 86441664369572614550798350) (lf 810734803271188510) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 34638576148511) (lf 1144016568389681198) (lf 34638576148511) (lf 34638576148511)) (node (lf 8191327264458147414166) (lf 1130517865209397262) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 6936696425724523053070) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1646727) (lf 3227913) (lf 792721498568917018) (lf 1646727)) (node (lf 11879653543) (lf 1105974) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 1135019264605519926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9371950412022486253726) (lf 1022421579755667488) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 10805715087) (lf 3522869) (lf 8191201142220318539824) (lf 10805715087)) (node (lf 106114751766673) (lf 16643981317) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132620) (lf 9298194946625347829824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909355) (lf 1022421581634715708) (lf 909355) (lf 909355))) (node (node (lf 1319065) (lf 3359079) (lf 1319065) (lf 1319065)) (node (lf 9224227824150620029098) (lf 864785690750533676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564352149) (lf 1130481581190922252) (lf 14564352149) (lf 14564352149)) (node (lf 958563) (lf 6936615359831718608908) (lf 958563) (lf 958563))) (node (node (lf 999903581619609742) (lf 864785695515344940) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1144019871287689374) (lf 1135024762163740718) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 136903762043081) (lf 846758100450377748) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147497) (lf 7674701296663068655630) (lf 8121147497) (lf 8121147497)))))) (node (node (node (node (node (lf 155653) (lf 16712130777) (lf 6936651393026784149524) (lf 155653)) (node (lf 10625612834976808763408) (lf 11543085061) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 4362592317) (lf 15301640238) (lf 4362592317) (lf 4362592317)) (node (lf 1794139) (lf 1022424877485293588) (lf 1794139) (lf 1794139))) (node (node (lf 1253521) (lf 3195149) (lf 846766893925957658) (lf 1253521)) (node (lf 15637749925) (lf 136348502523958) (lf 15637749925) (lf 15637749925)) (node (lf 7047028807) (lf 14630469686) (lf 7047028807) (lf 7047028807)) (node (lf 1876195) (lf 1130512368859136032) (lf 1876195) (lf 1876195))) (node (node (lf 14026940557) (lf 3522871) (lf 8560145030894435418160) (lf 14026940557)) (node (lf 864788446778294416) (lf 16912523388) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 52232238784583) (lf 117661435084876) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958125) (lf 891816086956720188) (lf 1958125) (lf 1958125))) (node (node (lf 50031738707979) (lf 3539303) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548349) (lf 7600896322462261133356) (lf 1548349) (lf 1548349)) (node (lf 16443482329) (lf 1130491476795719692) (lf 16443482329) (lf 16443482329)) (node (lf 974931) (lf 8117234002149041668108) (lf 974931) (lf 974931)))) (node (node (node (lf 1597575) (lf 8389566573) (lf 8560145015501272629268) (lf 1597575)) (node (lf 12013838499) (lf 102263641554990) (lf 12013838499) (lf 12013838499)) (node (lf 106115557105825) (lf 7600896326860307644468) (lf 106115557105825) (lf 106115557105825)) (node (lf 1126021967399051474) (lf 1022413882503069718) (lf 1126021967399051474) (lf 1126021967399051474))) (node (node (lf 13624270987) (lf 3326229) (lf 6936768493214165762080) (lf 13624270987)) (node (lf 1417261) (lf 1135009369739460666) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 105565599039546) (lf 15638143177) (lf 15638143177)) (node (lf 9003074085041039229092) (lf 1130507971080994852) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 945853788350218387) (lf 3211591) (lf 8117540273311982485564) (lf 945853788350218387)) (node (lf 11363716796102272647188) (lf 1144040758115811430) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122609573945487) (lf 125358150811726) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389501029) (lf 1130531062436134972) (lf 8389501029) (lf 8389501029))) (node (node (lf 103364831641740) (lf 3424627) (lf 103364831641740) (lf 103364831641740)) (node (lf 12685107381) (lf 8486430109994477797420) (lf 12685107381) (lf 12685107381)) (node (lf 48934106587159) (lf 1022435872064864268) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056419) (lf 8191147079233580695564) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1613957) (lf 115457101795695841518534718) (lf 7010501420816051503126) (lf 1613957)) (node (lf 6641602578041397330052) (lf 138547525812270) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940559313576148996) (lf 119858847760436) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 52232909938767) (lf 137999446966298) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 43432789811215) (lf 3277089) (lf 8117414159328276348964) (lf 43432789811215)) (node (lf 103915728511117) (lf 927853682484691020) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504331) (lf 126456320278586) (lf 14698504331) (lf 14698504331)) (node (lf 9076870067985174806694) (lf 1022421580158320678) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 84022336846697872777953286) (lf 3260753) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503480342) (lf 113260301500446) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12396576851988690042896) (lf 8486529212276024311894) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1957999) (lf 1022439174357893188) (lf 1957999) (lf 1957999))) (node (node (lf 52231030448159) (lf 3359103) (lf 52231030448159) (lf 52231030448159)) (node (lf 35738356244535) (lf 12080021550) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610110881943) (lf 1022408384407977998) (lf 122610110881943) (lf 122610110881943)) (node (lf 2040053) (lf 8117243010447808053262) (lf 2040053) (lf 2040053)))) (node (node (node (lf 204817) (lf 3260675) (lf 7969840199041750106134) (lf 204817)) (node (lf 1035920284480454790) (lf 102263507337270) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217821735768159698950) (lf 1135009369000722486) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 122610245034143) (lf 138003608223770) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 1140973581) (lf 3522861) (lf 7305766428382346068006) (lf 1140973581)) (node (lf 91277957943849737030778894) (lf 14630469639) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510062301387) (lf 119859653066816) (lf 121510062301387) (lf 121510062301387)) (node (lf 15638241449) (lf 1022424879364341808) (lf 15638241449) (lf 15638241449))) (node (node (lf 5972893719) (lf 3195229) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399003) (lf 1135001672419229740) (lf 34638710399003) (lf 34638710399003)) (node (lf 1761491) (lf 139653412798566) (lf 1761491) (lf 1761491)) (node (lf 15906709713) (lf 1130524467245318232) (lf 15906709713) (lf 15906709713))) (node (node (lf 122606352326807) (lf 10604306462) (lf 122606352326807) (lf 122606352326807)) (node (lf 34638307647519) (lf 1135012667535654958) (lf 34638307647519) (lf 34638307647519)) (node (lf 1777753) (lf 1130524462279262222) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 6493992582353198022670) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 155659) (lf 16712016089) (lf 8117306064141126238228) (lf 155659)) (node (lf 10625612834976808763408) (lf 1026915281966759980) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738221944865) (lf 17046683694) (lf 35738221944865) (lf 35738221944865)) (node (lf 52232909905947) (lf 1130517865612050452) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 1646745) (lf 3326221) (lf 999895880608120858) (lf 1646745)) (node (lf 1400875) (lf 864793391962521658) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 1144034160575987766) (lf 5973352521) (lf 5973352521)) (node (lf 1876069) (lf 1130522264463933472) (lf 1876069) (lf 1876069))) (node (node (lf 1204243) (lf 3473723) (lf 7231979464182001549372) (lf 1204243)) (node (lf 3959873587) (lf 17046741118) (lf 3959873587) (lf 3959873587)) (node (lf 43435743043599) (lf 9298140910026889052236) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941675) (lf 1022431477239513148) (lf 1941675) (lf 1941675))) (node (node (lf 10404369013426501148682) (lf 3309929) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 33539064504365) (lf 9297996777246626889772) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443449493) (lf 1130500272888872972) (lf 16443449493) (lf 16443449493)) (node (lf 811059) (lf 6936651388628737638412) (lf 811059) (lf 811059)))) (node (node (node (lf 1335443) (lf 8389500989) (lf 846759197344481302) (lf 1335443)) (node (lf 8338730055520019054755) (lf 113258757996590) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 8412553066105004310580) (lf 4765294659) (lf 4765294659)) (node (lf 1810525) (lf 1130507970141470742) (lf 1810525) (lf 1810525))) (node (node (lf 9887797105876965343236) (lf 3277079) (lf 8117414157129253093408) (lf 9887797105876965343236)) (node (lf 33538393350157) (lf 927847085414924352) (lf 33538393350157) (lf 33538393350157)) (node (lf 5167996995) (lf 9371810782835944980538) (lf 5167996995) (lf 5167996995)) (node (lf 57731273252903) (lf 1022431475628900388) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10182836929063844724740) (lf 3342663) (lf 8117459209618201296958) (lf 10182836929063844724740)) (node (lf 12148170901) (lf 1144052852743716988) (lf 12148170901) (lf 12148170901)) (node (lf 122609439662223) (lf 139651802185806) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389500973) (lf 1130517868430622782) (lf 8389500973) (lf 8389500973))) (node (node (lf 120958896734348) (lf 3252619) (lf 120958896734348) (lf 120958896734348)) (node (lf 16980091067) (lf 8486466138791496826924) (lf 16980091067) (lf 16980091067)) (node (lf 48934106488855) (lf 1130525561656688652) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 8191210129628363997196) (lf 1859763) (lf 1859763)))) (node (node (node (lf 319495) (lf 1148555360443678910) (lf 7305658333195195957270) (lf 319495)) (node (lf 8412526040113757855876) (lf 837768495663366196) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13758963909) (lf 136351522422836) (lf 13758963909) (lf 13758963909)) (node (lf 52232909873183) (lf 103360737280026) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 81605370723237347941498886) (lf 3195173) (lf 8191327236412815376420) (lf 81605370723237347941498886)) (node (lf 8707709976289488486564) (lf 1035940073541779532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 8486529196882861523002) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282128667113555558440) (lf 1022431475763118118) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 87421443301523) (lf 3490135) (lf 87421443301523) (lf 87421443301523)) (node (lf 16711688373) (lf 125354929586206) (lf 16711688373) (lf 16711688373)) (node (lf 14027448525) (lf 136354072559706) (lf 14027448525) (lf 14027448525)) (node (lf 8523735119) (lf 1022435875957178438) (lf 8523735119) (lf 8523735119))) (node (node (lf 34636696870927) (lf 3473791) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738356211759) (lf 119852807667758) (lf 35738356211759) (lf 35738356211759)) (node (lf 122609976631495) (lf 1130506870092955662) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549813) (lf 792711602964217870) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 598041) (lf 3449251) (lf 7305766419586253045782) (lf 598041)) (node (lf 2751782949) (lf 112159112134710) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173379) (lf 12885426230) (lf 127007486173379) (lf 127007486173379)) (node (lf 140202699579551) (lf 1022408385615937568) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 2214731789) (lf 3522863) (lf 8191246172719034187814) (lf 2214731789)) (node (lf 26941189365777) (lf 1144034161180262490) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306155323589) (lf 126456722931776) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150634525732254580904) (lf 1130522265537675312) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10268893333) (lf 3342687) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 7084360466799689891884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14698602707) (lf 9150621013826612281444) (lf 14698602707) (lf 14698602707)) (node (lf 130857723298000) (lf 999920070199853148) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 105014031999119) (lf 94566925844524) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691405471) (lf 13690830894) (lf 106115691405471) (lf 106115691405471)) (node (lf 1549304248486510616) (lf 1022399588717477908) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16712130791) (lf 8117315068041846112270) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1040507) (lf 7010555462912068419604) (lf 77978150488493595035746308)) (node (lf 12953329823) (lf 1135001673023848492) (lf 12953329823) (lf 12953329823)) (node (lf 12953575613) (lf 864790088797044788) (lf 12953575613) (lf 12953575613)) (node (lf 104576584825608357357961242) (lf 1022439171136667668) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 1006739467) (lf 3260687) (lf 891817184522125338) (lf 1006739467)) (node (lf 3959775267) (lf 12482723845) (lf 3959775267) (lf 3959775267)) (node (lf 14027399367) (lf 16912449590) (lf 14027399367) (lf 14027399367)) (node (lf 107598678076773038304280612) (lf 1130525562998865952) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5570207763) (lf 3547567) (lf 8117423179721670639676) (lf 5570207763)) (node (lf 12550824099) (lf 1035953267681312868) (lf 12550824099) (lf 12550824099)) (node (lf 100949364644900102929432590) (lf 138552156323916) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958059) (lf 1130522266342981692) (lf 1958059) (lf 1958059))) (node (node (lf 14832378005) (lf 3441003) (lf 14832378005) (lf 14832378005)) (node (lf 68723839311925) (lf 8412580083304722071596) (lf 68723839311925) (lf 68723839311925)) (node (lf 1098999269854691524) (lf 1022421578413490188) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2056437) (lf 6493992581253686394892) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1089541) (lf 1139548161054703836) (lf 6125039690877872898070) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 1089582) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13356277955) (lf 8412580087702768582708) (lf 13356277955) (lf 13356277955)) (node (lf 14832853197) (lf 1130517865746268182) (lf 14832853197) (lf 14832853197))) (node (node (lf 13758472331) (lf 3195163) (lf 6936723459416915230756) (lf 13758472331)) (node (lf 90673421238059478307651596) (lf 1026926277083037760) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893214411) (lf 113262180548666) (lf 13893214411) (lf 13893214411)) (node (lf 131407277777095) (lf 1022439172210409508) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1220755) (lf 3490125) (lf 8117540274411494113342) (lf 1220755)) (node (lf 16443220149) (lf 1035914782559289374) (lf 16443220149) (lf 16443220149)) (node (lf 8781587041621250719886) (lf 119861129461846) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941709) (lf 1044959920871243838) (lf 1941709) (lf 1941709))) (node (node (lf 18144022454287) (lf 3219847) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953559213) (lf 126455380754476) (lf 12953559213) (lf 12953559213)) (node (lf 52232641372183) (lf 1022399588314824718) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389599349) (lf 8191345237617185357836) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1368199) (lf 8523849849) (lf 7231916392896497319958) (lf 1368199)) (node (lf 30239724199971) (lf 12080685108) (lf 30239724199971) (lf 30239724199971)) (node (lf 1630279) (lf 9298185932829023305780) (lf 1630279) (lf 1630279)) (node (lf 69825364418591) (lf 124807723647002) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 113810124972175) (lf 3162407) (lf 7010555472807673069606) (lf 113810124972175)) (node (lf 8707709976289488437388) (lf 13825531982) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 9298276008120105762874) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835916005) (lf 1022439172344627238) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 711652314142883974) (lf 3277145) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16711688345) (lf 139648580960286) (lf 16711688345) (lf 16711688345)) (node (lf 14027432137) (lf 9298194960918998990938) (lf 14027432137) (lf 14027432137)) (node (lf 2089199) (lf 1022439174492110918) (lf 2089199) (lf 2089199))) (node (node (lf 52228882882575) (lf 125353251864583) (lf 52228882882575) (lf 52228882882575)) (node (lf 69823350956079) (lf 864793387331960878) (lf 69823350956079) (lf 69823350956079)) (node (lf 135804653068439) (lf 1130511268139532302) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023543) (lf 999877188910268430) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1187975) (lf 3383707) (lf 8560262110191096102934) (lf 1187975)) (node (lf 7046766629) (lf 117656804573238) (lf 7046766629) (lf 7046766629)) (node (lf 8486430125394151096454) (lf 927853678659469366) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1144036915530088606) (lf 846764697520144416) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 5436088337) (lf 3375413) (lf 7674692308155511570480) (lf 5436088337)) (node (lf 11215908654132547092496) (lf 15435874309) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8707854109071898132676) (lf 8486529200181396406336) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 892971) (lf 1130525564072607792) (lf 892971) (lf 892971))) (node (node (lf 10805780629) (lf 3457381) (lf 10805780629) (lf 10805780629)) (node (lf 105016045559987) (lf 8412526040109193527340) (lf 105016045559987) (lf 105016045559987)) (node (lf 14698569875) (lf 9372081023002843512934) (lf 14698569875) (lf 14698569875)) (node (lf 130857454665904) (lf 6051171644292049518604) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 855771900802154638) (lf 837764097616855084) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 105565935583390) (lf 1035941170838618158) (lf 105565935583390) (lf 105565935583390)) (node (lf 14564384969) (lf 1022407285298987028) (lf 14564384969) (lf 14564384969)) (node (lf 16577781975) (lf 8117414147233648443406) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1597573) (lf 2089211) (lf 7969840197942238478356) (lf 1597573)) (node (lf 864779649745617040) (lf 98964972404782) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953575585) (lf 1135006070465806388) (lf 12953575585) (lf 12953575585)) (node (lf 122610379350227) (lf 1022405086409916438) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 9597722763) (lf 3195157) (lf 999920069864292378) (lf 9597722763)) (node (lf 11611234443) (lf 1026922978682372154) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 1144052852273938486) (lf 14564270277) (lf 14564270277)) (node (lf 134705812644005) (lf 846766896543399972) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 12013707411) (lf 3227973) (lf 8117459208518689669180) (lf 12013707411)) (node (lf 33538661834789) (lf 1144039658738401380) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912858300559) (lf 117661569302606) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056363) (lf 999902478013808700) (lf 2056363) (lf 2056363))) (node (node (lf 12684796045) (lf 3285391) (lf 12684796045) (lf 12684796045)) (node (lf 106115557187757) (lf 112161729380396) (lf 106115557187757) (lf 106115557187757)) (node (lf 1098999269451923604) (lf 1022425976460066828) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2056439) (lf 6936723446222775697420) (lf 2056439) (lf 2056439)))) (node (node (node (lf 565253) (lf 9335178535360133824700) (lf 8117288050842128351254) (lf 565253)) (node (lf 99517413499043) (lf 126452897726510) (lf 99517413499043) (lf 99517413499043)) (node (lf 8338874188302428700867) (lf 8043708256622689763380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1810637) (lf 1022439171270885398) (lf 1810637) (lf 1810637))) (node (node (lf 13758734477) (lf 3490079) (lf 8117360116132747804708) (lf 13758734477)) (node (lf 95119232770189) (lf 1116998269630611520) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198019) (lf 8412679170193105797178) (lf 13893198019) (lf 13893198019)) (node (lf 9076870068535266394310) (lf 1130500274633703462) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1482901) (lf 3490127) (lf 8191345268403510935620) (lf 1482901)) (node (lf 34638307680295) (lf 1144001175226859550) (lf 34638307680295) (lf 34638307680295)) (node (lf 1712209) (lf 126458199326806) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 1130517868833275972) (lf 15906676909) (lf 15906676909))) (node (node (lf 34636831121431) (lf 3441021) (lf 34636831121431) (lf 34636831121431)) (node (lf 16980091061) (lf 9150620983040286703660) (lf 16980091061) (lf 16980091061)) (node (lf 122610110882003) (lf 1022405085873045518) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566517) (lf 6124994650483552600078) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 139269) (lf 211114689232960) (lf 7010609507207108591638) (lf 139269)) (node (lf 88859811120682653817520134) (lf 1035926879402246196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98530627489893313900199942) (lf 918836583665713206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 122610245099727) (lf 124809065988122) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 927820697673220230) (lf 3309863) (lf 7231970444888118886438) (lf 927820697673220230)) (node (lf 34637770743847) (lf 14362402902) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827885064449117683724) (lf 113262583201856) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257833) (lf 846773495223779376) (lf 15638257833) (lf 15638257833))) (node (node (lf 963857191810515078) (lf 3440987) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 136351522816152) (lf 864785690750468140) (lf 136351522816152) (lf 136351522816152)) (node (lf 6107619411) (lf 138553766936676) (lf 6107619411) (lf 6107619411)) (node (lf 17114718415) (lf 1130522267685158992) (lf 17114718415) (lf 17114718415))) (node (node (lf 86441664369572614550765582) (lf 86870344515614) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 69823216705591) (lf 918839882200645678) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076798002144061571222) (lf 1022435872199081998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 7010483402019495477262) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1187973) (lf 3260681) (lf 846764694902669338) (lf 1187973)) (node (lf 1384615) (lf 125353251864630) (lf 1384615) (lf 1384615)) (node (lf 1646665) (lf 13825065014) (lf 1646665) (lf 1646665)) (node (lf 827491) (lf 1130507970812559392) (lf 827491) (lf 827491))) (node (node (lf 11879456911) (lf 3408183) (lf 8560136023695180660784) (lf 11879456911)) (node (lf 12953460909) (lf 16644087928) (lf 12953460909) (lf 12953460909)) (node (lf 8707854107422429315212) (lf 9371981922920320254016) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811083) (lf 1130507972691607612) (lf 811083) (lf 811083))) (node (node (lf 14563942553) (lf 3408231) (lf 14563942553) (lf 14563942553)) (node (lf 1126004373065261234) (lf 11543167020) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14832787653) (lf 1022398488668962828) (lf 14832787653) (lf 14832787653)) (node (lf 958547) (lf 7010402336126691033100) (lf 958547) (lf 958547))) (node (node (lf 8191210140627843072142) (lf 918828891043889196) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139650863194270) (lf 14630469678) (lf 139650863194270) (lf 139650863194270)) (node (lf 136903762043033) (lf 1022420479438716948) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121032793) (lf 8117423154432903200782) (lf 8121032793) (lf 8121032793)))))) (node (node (node (node (node (lf 548869) (lf 136905641238745) (lf 855765297221812244) (lf 548869)) (node (lf 1297054836638023696) (lf 11543814188) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 35738356162593) (lf 15435874350) (lf 35738356162593) (lf 35738356162593)) (node (lf 52233044189211) (lf 1022425976996937748) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 1384593) (lf 3244301) (lf 999889283538255898) (lf 1384593)) (node (lf 1450153) (lf 138547391594550) (lf 1450153) (lf 1450153)) (node (lf 5436416069) (lf 1026940568519524406) (lf 5436416069) (lf 5436416069)) (node (lf 1892579) (lf 1022431475360464928) (lf 1892579) (lf 1892579))) (node (node (lf 11879587985) (lf 3359035) (lf 8117450194722365145136) (lf 11879587985)) (node (lf 1466419) (lf 16912449543) (lf 1466419) (lf 1466419)) (node (lf 44535523106831) (lf 119860458373196) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941731) (lf 1022425979681292348) (lf 1941731) (lf 1941731))) (node (node (lf 10404224882845061103626) (lf 3178857) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738222026805) (lf 7896044227642150830124) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832836757) (lf 1022407284762116108) (lf 14832836757) (lf 14832836757)) (node (lf 974899) (lf 8191020978444014092300) (lf 974899) (lf 974899)))) (node (node (node (lf 1204363) (lf 8389566557) (lf 720658405899059222) (lf 1204363)) (node (lf 11476983971) (lf 105562042269742) (lf 11476983971) (lf 11476983971)) (node (lf 12953460897) (lf 7896044232040197341236) (lf 12953460897) (lf 12953460897)) (node (lf 1126021967399051466) (lf 846759199962005526) (lf 1126021967399051466) (lf 1126021967399051466))) (node (node (lf 909820592747806859) (lf 3162391) (lf 8117360113933724549152) (lf 909820592747806859)) (node (lf 24741897609229) (lf 1144016568860000314) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769540) (lf 8412580091001303466042) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8707908163813707907236) (lf 1022424878559035428) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1220629) (lf 3227975) (lf 8191327249606954909756) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 1144040758250029158) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 131405666967695) (lf 126457662455886) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315693645) (lf 1022424880303865918) (lf 7315693645) (lf 7315693645))) (node (node (lf 120957017686156) (lf 3473779) (lf 120957017686156) (lf 120957017686156)) (node (lf 139100906021045) (lf 9150512896649229615148) (lf 139100906021045) (lf 139100906021045)) (node (lf 52232775721031) (lf 1130522263121756172) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056403) (lf 7010609501709550452748) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1105927) (lf 140204310257855) (lf 8191093041535610290198) (lf 1105927)) (node (lf 8412490009117514285188) (lf 139646903238702) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490495683) (lf 9298140896832749518900) (lf 13490495683) (lf 13490495683)) (node (lf 69825364451415) (lf 124805575901210) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 43433863667727) (lf 3293473) (lf 8191201135623248773156) (lf 43433863667727)) (node (lf 130304007577741) (lf 13691297868) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043708269824413548682) (lf 136351925076026) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1908841) (lf 1130507971215212582) (lf 1908841) (lf 1908841))) (node (node (lf 84023517438318590189256710) (lf 3342673) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730988573316399126) (lf 8486430102297896402974) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1513254010252525584) (lf 9372081014206750490710) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 8523735143) (lf 1044959921273897028) (lf 8523735143) (lf 8523735143))) (node (node (lf 17044242358287) (lf 3383707) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738356244527) (lf 102258474139694) (lf 35738356244527) (lf 35738356244527)) (node (lf 135804250415303) (lf 1130494775464869902) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712114357) (lf 8191029986742780477454) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 335889) (lf 3293443) (lf 8117414151631694954518) (lf 335889)) (node (lf 126455112851590) (lf 102263641554998) (lf 126455112851590) (lf 126455112851590)) (node (lf 127007486189767) (lf 1144016568389681206) (lf 127007486189767) (lf 127007486189767)) (node (lf 140202699612319) (lf 127558583386138) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 2214731791) (lf 3408175) (lf 7969849215037097885734) (lf 2214731791)) (node (lf 1450033) (lf 14630838362) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 9298140903429819285568) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899593) (lf 1022425978875985968) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2214797333) (lf 3342685) (lf 2214797333) (lf 2214797333)) (node (lf 33539064487963) (lf 1144008871808188460) (lf 33539064487963) (lf 33539064487963)) (node (lf 1794259) (lf 138555109113976) (lf 1794259) (lf 1794259)) (node (lf 15906709681) (lf 1022439175700070488) (lf 15906709681) (lf 15906709681))) (node (node (lf 105014166282383) (lf 1035914784640122910) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216672815) (lf 1144019866924613678) (lf 69823216672815) (lf 69823216672815)) (node (lf 66526426882121) (lf 1022439170734014478) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986798647) (lf 6936714440123032567822) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 548875) (lf 1121531563521933528) (lf 8191093040436098662420) (lf 548875)) (node (lf 1297071879269580816) (lf 1035922481221517356) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 4362575921) (lf 1144039658134208558) (lf 4362575921) (lf 4362575921)) (node (lf 52232909840411) (lf 1022435872601735188) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1646761) (lf 3162383) (lf 855787287454646298) (lf 1646761)) (node (lf 3154485291) (lf 864793392096739386) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 15301640246) (lf 7047094345) (lf 7047094345)) (node (lf 59930430971973) (lf 1022438072430329888) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1543675923) (lf 3506491) (lf 7305766440476973973564) (lf 1543675923)) (node (lf 12550840499) (lf 17046683655) (lf 12550840499) (lf 12550840499)) (node (lf 52232104501263) (lf 125358016593996) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958115) (lf 1130517868296405052) (lf 1958115) (lf 1958115))) (node (node (lf 10404369013426299748362) (lf 3342697) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 68723570860085) (lf 9371783753541599313964) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443482309) (lf 846753702403866636) (lf 16443482309) (lf 16443482309)) (node (lf 679987) (lf 7010438364923710062604) (lf 679987) (lf 679987)))) (node (node (node (lf 1597587) (lf 8389369917) (lf 855766396733440022) (lf 1597587)) (node (lf 1351717) (lf 117656670355502) (lf 1351717) (lf 1351717)) (node (lf 5570617411) (lf 9297996781644673400884) (lf 5570617411) (lf 5570617411)) (node (lf 68725718605901) (lf 1022424877619511318) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 81000834017446539126980612) (lf 3293463) (lf 8191201133424225517600) (lf 81000834017446539126980612)) (node (lf 33538124849165) (lf 963875882433953856) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107537483) (lf 112162668904506) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563847118798918) (lf 1022435873675477028) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1243022085866012676) (lf 3375437) (lf 8191246185913173721150) (lf 1243022085866012676)) (node (lf 99517816152213) (lf 1144052852877934716) (lf 99517816152213) (lf 99517816152213)) (node (lf 131406606491791) (lf 9298185947122674466894) (lf 131406606491791) (lf 131406606491791)) (node (lf 7315497005) (lf 1130522266477199422) (lf 7315497005) (lf 7315497005))) (node (node (lf 990895282853150860) (lf 3424633) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 106115557138605) (lf 119858310889516) (lf 106115557138605) (lf 106115557138605)) (node (lf 65426915254295) (lf 1044959917515800588) (lf 65426915254295) (lf 65426915254295)) (node (lf 1728691) (lf 8560145011103226118156) (lf 1728691) (lf 1728691)))) (node (node (node (lf 581639) (lf 1148555360443547838) (lf 8191102048734865047574) (lf 581639)) (node (lf 1368103) (lf 837768495797583924) (lf 1368103) (lf 1368103)) (node (lf 15369576645) (lf 138550545711156) (lf 15369576645) (lf 15369576645)) (node (lf 69825364451359) (lf 124807186710554) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 81605370723245044590043142) (lf 3227941) (lf 8191345250811324891172) (lf 81605370723245044590043142)) (node (lf 8707655931444491223180) (lf 1135019265344110668) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132458688525) (lf 9298185936127558189114) (lf 51132458688525) (lf 51132458688525)) (node (lf 13282196222757367775272) (lf 1130517866820010022) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 118207768879251) (lf 3178841) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711590057) (lf 126454441230366) (lf 16711590057) (lf 16711590057)) (node (lf 114912858316945) (lf 138553095848026) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523735087) (lf 1130522267014070342) (lf 8523735087) (lf 8523735087))) (node (node (lf 52228882915343) (lf 3506559) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738356211743) (lf 442414) (lf 35738356211743) (lf 35738356211743)) (node (lf 118211661586583) (lf 1022421578547707918) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007269) (lf 846754799297970190) (lf 2007269) (lf 2007269)))) (node (node (node (lf 598057) (lf 3482023) (lf 8117423158830949711894) (lf 598057)) (node (lf 3288670247) (lf 113258623778870) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044291) (lf 1026926274868150326) (lf 127008023044291) (lf 127008023044291)) (node (lf 140202699514015) (lf 1130494776672829472) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 3288473613) (lf 3211569) (lf 7010609521500759752752) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 15301640197) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912724033677) (lf 136352327729216) (lf 114912724033677) (lf 114912724033677)) (node (lf 893027) (lf 1022438073504071728) (lf 893027) (lf 893027))) (node (node (lf 10805780631) (lf 3514795) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550600218) (lf 7527082324569524437036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14430134467) (lf 9298194966416557129828) (lf 14430134467) (lf 14430134467)) (node (lf 130857723297968) (lf 1022439175968505948) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 122606218043535) (lf 810742499852582956) (lf 122606218043535) (lf 122606218043535)) (node (lf 140200686117051) (lf 1026932871938015278) (lf 140200686117051) (lf 140200686117051)) (node (lf 12691900403601495359512) (lf 124804502077460) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712130775) (lf 6936768483318561112078) (lf 16712130775) (lf 16712130775))))) (node (node (node (node (lf 1138821) (lf 1007707) (lf 8117360107336654782484) (lf 1138821)) (node (lf 106113677910161) (lf 1135001673158066220) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691421873) (lf 918833285130797108) (lf 106115691421873) (lf 106115691421873)) (node (lf 104576584825608357357895706) (lf 1044959918052671508) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 1812045835) (lf 3293455) (lf 990896377800671258) (lf 1812045835)) (node (lf 3959775243) (lf 12483338298) (lf 3959775243) (lf 3959775243)) (node (lf 14564270279) (lf 17046683702) (lf 14564270279) (lf 14564270279)) (node (lf 107598678076771388835266596) (lf 1044959918857977888) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812127763) (lf 3424579) (lf 8191210156016643063868) (lf 1812127763)) (node (lf 12550824083) (lf 1135032459349426276) (lf 12550824083) (lf 12550824083)) (node (lf 100949364644899552838074382) (lf 139651667968076) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859787) (lf 990895278759051324) (lf 1859787) (lf 1859787))) (node (node (lf 12684894349) (lf 3457387) (lf 12684894349) (lf 12684894349)) (node (lf 68723839311917) (lf 8486367059599694495788) (lf 68723839311917) (lf 68723839311917)) (node (lf 990910679371776148) (lf 1130507969470382092) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2007267) (lf 6936714439023520940044) (lf 2007267) (lf 2007267)))) (node (node (node (lf 106501) (lf 1139548161054703804) (lf 6493974572352735019030) (lf 106501)) (node (lf 88255274378863047984037892) (lf 1105966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624713411) (lf 8486367063997741006900) (lf 13624713411) (lf 13624713411)) (node (lf 1810651) (lf 1022435872735952918) (lf 1810651) (lf 1810651))) (node (node (lf 112711552835723) (lf 3244315) (lf 7010510435711887654948) (lf 112711552835723)) (node (lf 90673421238057828838834188) (lf 1026926277217255488) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980291) (lf 8412643141396086767674) (lf 13758980291) (lf 13758980291)) (node (lf 135805324288199) (lf 1130525563267301412) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 12147925139) (lf 3408207) (lf 8191327250706466537534) (lf 12147925139)) (node (lf 12148056213) (lf 98966650126366) (lf 12148056213) (lf 12148056213)) (node (lf 8781650092566125297806) (lf 8412697199984778100822) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941677) (lf 1022425980218163268) (lf 1941677) (lf 1941677))) (node (node (lf 34636831121435) (lf 3375485) (lf 34636831121435) (lf 34636831121435)) (node (lf 16980123837) (lf 136350985551916) (lf 16980123837) (lf 16980123837)) (node (lf 103367511432038939215151174) (lf 1130485979371716622) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121131109) (lf 8560289126291302236172) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1630343) (lf 8523849793) (lf 7674638250666331865110) (lf 1630343)) (node (lf 56628540203047) (lf 1026919680013271092) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834058006599) (lf 9298194940028278063156) (lf 47834058006599) (lf 47834058006599)) (node (lf 69825364353055) (lf 124807857881114) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 113810124955787) (lf 3211559) (lf 8117360117232259432486) (lf 113810124955787)) (node (lf 34637904994343) (lf 1035941173053407310) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132727140365) (lf 9372080998813587701818) (lf 51132727140365) (lf 51132727140365)) (node (lf 128108608659625) (lf 1044959919260631078) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7895918115861830975622) (lf 3342681) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105565197238424) (lf 8486529181489698734110) (lf 105565197238424) (lf 105565197238424)) (node (lf 14027432081) (lf 9372081016405773746266) (lf 14027432081) (lf 14027432081)) (node (lf 1958095) (lf 1130525565549002822) (lf 1958095) (lf 1958095))) (node (node (lf 52231030431767) (lf 86870344450078) (lf 52231030431767) (lf 52231030431767)) (node (lf 69823350956063) (lf 12482723886) (lf 69823350956063) (lf 69823350956063)) (node (lf 135804116066455) (lf 1022425976594284558) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523817079) (lf 6125039686479826386958) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1253511) (lf 3178761) (lf 8191345243114743496726) (lf 1253511)) (node (lf 7046832169) (lf 119855693643830) (lf 7046832169) (lf 7046832169)) (node (lf 8486466154191170060422) (lf 981896874993221686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1144036915530023070) (lf 1022420480244023328) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 5436219409) (lf 3424565) (lf 7969840213335401267248) (lf 5436219409)) (node (lf 106114751766697) (lf 15436128358) (lf 106114751766697) (lf 106114751766697)) (node (lf 8117504253868195217548) (lf 9298185939426093072448) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909411) (lf 1044959919931719728) (lf 909411) (lf 909411))) (node (node (lf 1253525) (lf 3506533) (lf 1253525) (lf 1253525)) (node (lf 105016045559979) (lf 9371756731943835041836) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832836819) (lf 138001326563388) (lf 14832836819) (lf 14832836819)) (node (lf 129757943038128) (lf 6124958620587021942796) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 999887088878010510) (lf 837764097751072812) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 139650863194298) (lf 981902372551442478) (lf 139650863194298) (lf 139650863194298)) (node (lf 16711885015) (lf 1022408384810631188) (lf 16711885015) (lf 16711885015)) (node (lf 1144050661371723990) (lf 8191201123528620867598) (lf 1144050661371723990) (lf 1144050661371723990))))) (node (node (node (node (lf 1138823) (lf 2056411) (lf 8191201126827155750932) (lf 1138823)) (node (lf 2617548835) (lf 8925921326) (lf 2617548835) (lf 2617548835)) (node (lf 106115691323553) (lf 1144013269854765108) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610379350219) (lf 1130491477466808342) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 11476770955) (lf 3227925) (lf 6125057710773940551712) (lf 11476770955)) (node (lf 12550758563) (lf 1035930177937129530) (lf 12550758563) (lf 12550758563)) (node (lf 15638012101) (lf 7527136375461634375738) (lf 15638012101) (lf 15638012101)) (node (lf 128108474179749) (lf 1022420480512458788) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14161191059) (lf 3260741) (lf 8191246184813662093372) (lf 14161191059)) (node (lf 33538661720085) (lf 1117019160485757030) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609573945543) (lf 9298122896727891165262) (lf 122609573945543) (lf 122609573945543)) (node (lf 1663147) (lf 1022439173821022268) (lf 1663147) (lf 1663147))) (node (node (lf 14832279693) (lf 3482023) (lf 14832279693) (lf 14832279693)) (node (lf 12953559227) (lf 9150503889449974857772) (lf 12953559227) (lf 12953559227)) (node (lf 1098999269854576788) (lf 1130512367516958732) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2023651) (lf 7010510422517748121612) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1155205) (lf 2089087) (lf 8191075027137100775446) (lf 1155205)) (node (lf 125905692565667) (lf 136348368306222) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 113261777895476) (lf 1613893) (lf 1613893)) (node (lf 2072797) (lf 1130525562327777302) (lf 2072797) (lf 2072797))) (node (node (lf 7527046280383705464964) (lf 3178785) (lf 8191147092427720228900) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 1135012668274344000) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698537163) (lf 119859250413626) (lf 14698537163) (lf 14698537163)) (node (lf 9076870068535266394278) (lf 846767996055027750) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1237015) (lf 3178833) (lf 8191345275000580702288) (lf 1237015)) (node (lf 34638307581975) (lf 102265185058846) (lf 34638307581975) (lf 34638307581975)) (node (lf 44535523155985) (lf 136353804124246) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980484301) (lf 1022435875822960708) (lf 16980484301) (lf 16980484301))) (node (node (lf 52229017165847) (lf 3473789) (lf 52229017165847) (lf 52229017165847)) (node (lf 16980091053) (lf 9298194935630231552044) (lf 16980091053) (lf 16980091053)) (node (lf 119311441748167) (lf 1130491476929937422) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564533) (lf 6493929531958414721038) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 204805) (lf 3162371) (lf 7231970436092025864214) (lf 204805)) (node (lf 88859811120685952419553286) (lf 1135006071204577332) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217785703672605851654) (lf 963872580610506806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140202699612375) (lf 138003205521434) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 927828394321764486) (lf 3375405) (lf 7305757421183091310630) (lf 927828394321764486)) (node (lf 34637770711055) (lf 1035945571099918422) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947084) (lf 9371873836529263165504) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915977) (lf 1130506872374657072) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1253401) (lf 3473755) (lf 1253401) (lf 1253401)) (node (lf 136352328122520) (lf 981879282806931500) (lf 136352328122520) (lf 136352328122520)) (node (lf 5839151171) (lf 139653278580836) (lf 5839151171) (lf 5839151171)) (node (lf 16040927441) (lf 1022439175163199568) (lf 16040927441) (lf 16040927441))) (node (node (lf 86441664369572064459407374) (lf 86870478733342) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576082975) (lf 981890277923356718) (lf 34638576082975) (lf 34638576082975)) (node (lf 9076770979996205891734) (lf 1130522263255973902) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800679) (lf 8117288046444081840142) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1253509) (lf 3293449) (lf 855771894291628058) (lf 1253509)) (node (lf 15637749927) (lf 125353386082358) (lf 15637749927) (lf 15637749927)) (node (lf 4899528773) (lf 981902372551442486) (lf 4899528773) (lf 4899528773)) (node (lf 843875) (lf 1022424878290599968) (lf 843875) (lf 843875))) (node (node (lf 14026940559) (lf 3424567) (lf 7305766433879904206896) (lf 14026940559)) (node (lf 11879686289) (lf 16643981319) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898083468) (lf 9372081002112122585152) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811051) (lf 882808887701962812) (lf 811051) (lf 811051))) (node (node (lf 1777817) (lf 3424615) (lf 1777817) (lf 1777817)) (node (lf 1126004373065261226) (lf 1135001672419295276) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832787605) (lf 1022399588180606988) (lf 14832787605) (lf 14832787605)) (node (lf 958515) (lf 8190993956846249820172) (lf 958515) (lf 958515))) (node (node (lf 999903581552427150) (lf 927836090164428844) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139650796044446) (lf 1026940568519524398) (lf 139650796044446) (lf 139650796044446)) (node (lf 16711885001) (lf 1130506870495608852) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164312) (lf 8191210130727875624974) (lf 13872496543863466164312) (lf 13872496543863466164312)))))) (node (node (node (node (node (lf 90119) (lf 16712114409) (lf 6936714443421567451156) (lf 90119)) (node (lf 1297071879269629976) (lf 11543085063) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 4362592305) (lf 16643981358) (lf 4362592305) (lf 4362592305)) (node (lf 51133398278171) (lf 1130512368053829652) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 1646737) (lf 3260685) (lf 846773490995822618) (lf 1646737)) (node (lf 15637815465) (lf 138547525812278) (lf 15637815465) (lf 15637815465)) (node (lf 5973286981) (lf 1035947767908483126) (lf 5973286981) (lf 5973286981)) (node (lf 1859779) (lf 1130517866417356832) (lf 1859779) (lf 1859779))) (node (node (lf 14027071633) (lf 3391803) (lf 8191345257408394657840) (lf 14027071633)) (node (lf 3691421747) (lf 16912539772) (lf 3691421747) (lf 3691421747)) (node (lf 52232238784527) (lf 8412697194487219961932) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056429) (lf 1130512370738184252) (lf 2056429) (lf 2056429))) (node (node (lf 10404368998033136959498) (lf 3211625) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738222026797) (lf 102266124582956) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443449541) (lf 1022408384273760268) (lf 16443449541) (lf 16443449541)) (node (lf 1007667) (lf 6124994649384040972300) (lf 1007667) (lf 1007667)))) (node (node (node (lf 1335435) (lf 8389566525) (lf 747680004065935382) (lf 1335435)) (node (lf 12013854883) (lf 105562176487470) (lf 12013854883) (lf 12013854883)) (node (lf 869299194305052832) (lf 8043618184630142189620) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1126020867820241098) (lf 1022420479572934678) (lf 1126020867820241098) (lf 1126020867820241098))) (node (node (lf 1155085) (lf 3211543) (lf 8191147090228696973344) (lf 1155085)) (node (lf 33538393350181) (lf 1144016568994218042) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 8486367067296275890234) (lf 1663051) (lf 1663051)) (node (lf 9003074083391570215076) (lf 1022425978070679588) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10182836929063844724740) (lf 3260743) (lf 8191345264005464424508) (lf 10182836929063844724740)) (node (lf 11363716799950764670996) (lf 1135043454465704056) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 122609439695047) (lf 136353267253326) (lf 122609439695047) (lf 122609439695047)) (node (lf 7315693613) (lf 1022425979815510078) (lf 7315693613) (lf 7315693613))) (node (node (lf 120958896832660) (lf 3506547) (lf 120958896832660) (lf 120958896832660)) (node (lf 12685107373) (lf 9298086849239174463532) (lf 12685107373) (lf 12685107373)) (node (lf 65427317923927) (lf 1022438071088152588) (lf 65427317923927) (lf 65427317923927)) (node (lf 2056371) (lf 8191201122429109239820) (lf 2056371) (lf 2056371)))) (node (node (node (lf 122887) (lf 140203773386943) (lf 6936723451720333836310) (lf 122887)) (node (lf 8412526037914533249156) (lf 139647037456430) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758931139) (lf 125356405981236) (lf 13758931139) (lf 13758931139)) (node (lf 52232909938719) (lf 124805710135322) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 81604190059559036492267526) (lf 3326241) (lf 7305766427282834440228) (lf 81604190059559036492267526)) (node (lf 130303739076749) (lf 13691314252) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 138550948364346) (lf 1679437) (lf 1679437)) (node (lf 66527500755045) (lf 1022424878693253158) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 84023517546404981246148614) (lf 3424599) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953493673) (lf 117658348077086) (lf 12953493673) (lf 12953493673)) (node (lf 1513254010252492816) (lf 125358956118106) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7449927759) (lf 1022431477910601798) (lf 7449927759) (lf 7449927759))) (node (node (lf 34636696870935) (lf 3408255) (lf 34636696870935) (lf 34636696870935)) (node (lf 35738356244511) (lf 105557411676206) (lf 35738356244511) (lf 35738356244511)) (node (lf 119311441649815) (lf 1022413881966198798) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 720654007852548110) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 598033) (lf 3326211) (lf 8191201127926667378710) (lf 598033)) (node (lf 126455045701766) (lf 105562042269750) (lf 126455045701766) (lf 126455045701766)) (node (lf 127008023060679) (lf 963875879145439286) (lf 127008023060679) (lf 127008023060679)) (node (lf 140202699579599) (lf 1022407286104293408) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 3288473615) (lf 3440943) (lf 8117423167627042734118) (lf 3288473615)) (node (lf 26941189365801) (lf 1026940570734198874) (lf 26941189365801) (lf 26941189365801)) (node (lf 112713566560397) (lf 9371927879724791709760) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712016073) (lf 1022431476434206768) (lf 16712016073) (lf 16712016073))) (node (node (lf 5972893717) (lf 3244383) (lf 5972893717) (lf 5972893717)) (node (lf 33539064422427) (lf 810742494550982700) (lf 33539064422427) (lf 33539064422427)) (node (lf 1728707) (lf 139654620758136) (lf 1728707) (lf 1728707)) (node (lf 15906513073) (lf 1130525566756962392) (lf 15906513073) (lf 15906513073))) (node (node (lf 122606352326799) (lf 1035914784774340638) (lf 122606352326799) (lf 122606352326799)) (node (lf 69823216672799) (lf 927853678659469358) (lf 69823216672799) (lf 69823216672799)) (node (lf 66526426882073) (lf 1130525561790906382) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986667575) (lf 7010501416418004992014) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 548883) (lf 2056315) (lf 7010510426915794632724) (lf 548883)) (node (lf 10805829785) (lf 1035922481355735084) (lf 10805829785) (lf 10805829785)) (node (lf 4362575905) (lf 1144052852273938478) (lf 4362575905) (lf 4362575905)) (node (lf 50033349713947) (lf 1130522263658627092) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 7379454317793767374980) (lf 3211535) (lf 990895278289027098) (lf 7379454317793767374980)) (node (lf 3959791659) (lf 927843786880041018) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 15435874358) (lf 7047159881) (lf 7047159881)) (node (lf 57731139018789) (lf 1130524463487221792) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812111379) (lf 3522875) (lf 7674701321951836094524) (lf 1812111379)) (node (lf 12148170915) (lf 17046757502) (lf 12148170915) (lf 12148170915)) (node (lf 100949364644900102929465414) (lf 126457528238156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056431) (lf 972880880249536572) (lf 2056431) (lf 2056431))) (node (node (lf 10805747853) (lf 3359083) (lf 10805747853) (lf 10805747853)) (node (lf 68723570860077) (lf 7527136367765052981292) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832672917) (lf 1022420478901846028) (lf 14832672917) (lf 14832672917)) (node (lf 111830139851395718072385586) (lf 8191029985643268849676) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1597603) (lf 68727329366109) (lf 990874387567820822) (lf 1597603)) (node (lf 55528357437477) (lf 117656804573230) (lf 55528357437477) (lf 55528357437477)) (node (lf 5570650179) (lf 9371783757939645825076) (lf 5570650179) (lf 5570650179)) (node (lf 191321265094732) (lf 1022425977131155478) (lf 191321265094732) (lf 191321265094732))) (node (node (lf 9887797121270329483268) (lf 3326231) (lf 8191210140623480274976) (lf 9887797121270329483268)) (node (lf 59926403915789) (lf 12885991488) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107553867) (lf 9298077849736501100602) (lf 6107553867) (lf 6107553867)) (node (lf 108203214782563847118798886) (lf 1130522264732368932) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1243022086067363844) (lf 3440973) (lf 8117504245614475083838) (lf 1243022086067363844)) (node (lf 12685058213) (lf 94568603549726) (lf 12685058213) (lf 12685058213)) (node (lf 8781650092566125297862) (lf 9298194954321929224270) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941733) (lf 1022439173955239998) (lf 1941733) (lf 1941733))) (node (node (lf 1302559) (lf 3449251) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 9298140892434703007788) (lf 12953559221) (lf 12953559221)) (node (lf 52232641470487) (lf 1022398488803180558) (lf 52232641470487) (lf 52232641470487)) (node (lf 9224480056518695862450) (lf 8191237151226128269324) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1171591) (lf 1148555359906676926) (lf 6936768487716607623190) (lf 1171591)) (node (lf 30239724216359) (lf 864790093427638324) (lf 30239724216359) (lf 30239724216359)) (node (lf 15369609413) (lf 139650057355316) (lf 15369609413) (lf 15369609413)) (node (lf 69825364418639) (lf 124807320944666) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 81605370723245044522893318) (lf 3260709) (lf 8560289139485441769508) (lf 81605370723245044522893318)) (node (lf 8707709976289488486540) (lf 1144026464598868044) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132727140421) (lf 9371972912422530613306) (lf 51132727140421) (lf 51132727140421)) (node (lf 13282196222757233557544) (lf 1022435873809694758) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 118208171548823) (lf 3211609) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711590041) (lf 136350046027806) (lf 16711590041) (lf 16711590041)) (node (lf 14027448521) (lf 139652607492186) (lf 14027448521) (lf 14027448521)) (node (lf 7449731119) (lf 1022438074980466758) (lf 7449731119) (lf 7449731119))) (node (node (lf 52231030431771) (lf 3539327) (lf 52231030431771) (lf 52231030431771)) (node (lf 69823350956087) (lf 126450682740782) (lf 69823350956087) (lf 69823350956087)) (node (lf 135804653068487) (lf 1130507969604599822) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443547829) (lf 855761998686928910) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 79791760605869320014184452) (lf 3514795) (lf 8191210135125922136086) (lf 79791760605869320014184452)) (node (lf 7046766631) (lf 113258757996598) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 1135012667535654966) (lf 127008023109831) (lf 127008023109831)) (node (lf 1144036915530088654) (lf 1022413883174158368) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 5435957261) (lf 3260721) (lf 7231970450385677025328) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 15301910628) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510062301325) (lf 138551351017536) (lf 121510062301325) (lf 121510062301325)) (node (lf 1007725) (lf 1130524464560963632) (lf 1007725) (lf 1007725))) (node (node (lf 1253527) (lf 3375461) (lf 1253527) (lf 1253527)) (node (lf 94905178115550791936065562) (lf 7600869300864496861228) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14430134419) (lf 9371981942711529554020) (lf 14430134419) (lf 14430134419)) (node (lf 1071986469257216176) (lf 1044959922884509788) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 122608365592727) (lf 810742499986800684) (lf 122608365592727) (lf 122608365592727)) (node (lf 140200686117023) (lf 1135019264605519918) (lf 140200686117023) (lf 140200686117023)) (node (lf 12691900403601495359512) (lf 1022405086275698708) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114783975) (lf 8117360104038119899150) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1204357) (lf 1007675) (lf 8191147083631627206676) (lf 1204357)) (node (lf 12953329817) (lf 1144008872278605868) (lf 12953329817) (lf 12953329817)) (node (lf 106115691421857) (lf 981883680853508148) (lf 106115691421857) (lf 106115691421857)) (node (lf 104576584816600607743361050) (lf 124804636295190) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 1812062219) (lf 3326223) (lf 999903577189629978) (lf 1812062219)) (node (lf 11611234467) (lf 12483354682) (lf 11611234467) (lf 11611234467)) (node (lf 15638012103) (lf 1035953265466703926) (lf 15638012103) (lf 15638012103)) (node (lf 130307766132933) (lf 1022408385884373028) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 5570256915) (lf 3178821) (lf 8560145037491505184828) (lf 5570256915)) (node (lf 837768498751226002) (lf 1135032459483644004) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 114912858300615) (lf 9298185946023162839116) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859755) (lf 1022438074309378108) (lf 1859755) (lf 1859755))) (node (node (lf 14832377997) (lf 3506539) (lf 14832377997) (lf 14832377997)) (node (lf 68723570810925) (lf 9298023798844391161900) (lf 68723570810925) (lf 68723570810925)) (node (lf 1098999269854691476) (lf 1022424876948422668) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2007251) (lf 8117306059743079727116) (lf 2007251) (lf 2007251)))) (node (node (node (lf 172037) (lf 1139548161054572732) (lf 6936696430122569564182) (lf 172037)) (node (lf 88255274414891845003001860) (lf 125353251864622) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624729795) (lf 9298023803242437673012) (lf 13624729795) (lf 13624729795)) (node (lf 14832853197) (lf 1130522263792844822) (lf 14832853197) (lf 14832853197))) (node (node (lf 11611021453) (lf 3277083) (lf 6936768495413189017636) (lf 11611021453)) (node (lf 97318390292645) (lf 1035933476337795136) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698520779) (lf 9298086856935755857978) (lf 14698520779) (lf 14698520779)) (node (lf 135805324288167) (lf 1044959919126413348) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 12147957909) (lf 3440975) (lf 8560289153779092930622) (lf 12147957909)) (node (lf 16443154597) (lf 837756396002263070) (lf 16443154597) (lf 16443154597)) (node (lf 8781650092566125265038) (lf 9298140915524447191126) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484325) (lf 1130512371275055172) (lf 16980484325) (lf 16980484325))) (node (node (lf 52229017165851) (lf 3391869) (lf 52229017165851) (lf 52229017165851)) (node (lf 12685058221) (lf 138550008840236) (lf 12685058221) (lf 12685058221)) (node (lf 103367511432038939215151126) (lf 124804099424270) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131061) (lf 675618011176157198) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 139271) (lf 8523817025) (lf 8117360108436166410262) (lf 139271)) (node (lf 88858040197222780681601030) (lf 1026919680147488820) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687899719) (lf 9372080995515052818484) (lf 56630687899719) (lf 56630687899719)) (node (lf 12913148743045081579550) (lf 124808529051674) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 711647915559436422) (lf 3227943) (lf 8191147093527231856678) (lf 711647915559436422)) (node (lf 26941189316623) (lf 1135020364855738446) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132458639373) (lf 112163071557696) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712016103) (lf 846773493613166640) (lf 16712016103) (lf 16712016103))) (node (node (lf 963853893275631750) (lf 3359067) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 136352328220840) (lf 94561624244268) (lf 136352328220840) (lf 136352328220840)) (node (lf 941365585509941392) (lf 126459138850916) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114718439) (lf 1044959921408114758) (lf 17114718439) (lf 17114718439))) (node (node (lf 52231030431759) (lf 86870478667806) (lf 52231030431759) (lf 52231030431759)) (node (lf 34638576148527) (lf 1135009369000722478) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076798002144061571270) (lf 1022431474152505358) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 6493974567954688507918) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1384583) (lf 3211529) (lf 747685501624123418) (lf 1384583)) (node (lf 11342766245) (lf 1089590) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489772093574) (lf 13690830902) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1144036915261587614) (lf 1130506871300915232) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 9731956877) (lf 3473717) (lf 8117414165925346115632) (lf 9731956877)) (node (lf 11879686313) (lf 15436144742) (lf 11879686313) (lf 11879686313)) (node (lf 8707800064226900869260) (lf 9371972915721065496640) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909387) (lf 855787289937690684) (lf 909387) (lf 909387))) (node (node (lf 14563877013) (lf 3539301) (lf 14563877013) (lf 14563877013)) (node (lf 105015911276715) (lf 837764092583657516) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564352197) (lf 1022395190134030348) (lf 14564352197) (lf 14564352197)) (node (lf 974965) (lf 6493893502061884063756) (lf 974965) (lf 974965))) (node (node (lf 999903581619609750) (lf 864785695381127212) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1144019871287689374) (lf 14362001454) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 14564384921) (lf 1022413882368851988) (lf 14564384921) (lf 14564384921)) (node (lf 2039929) (lf 7305766415188206534670) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1204359) (lf 2056379) (lf 7305766418486741418004) (lf 1204359)) (node (lf 11208532131) (lf 9060139054) (lf 11208532131) (lf 11208532131)) (node (lf 12953559217) (lf 7084387492795500675124) (lf 12953559217) (lf 12953559217)) (node (lf 122610245066955) (lf 1022407285433204758) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 13624254603) (lf 3277077) (lf 6936714450018637217824) (lf 13624254603)) (node (lf 12550758539) (lf 1116994971229945914) (lf 12550758539) (lf 12550758539)) (node (lf 14564335817) (lf 7600923351756606799930) (lf 14564335817) (lf 14564335817)) (node (lf 130307497435301) (lf 1130506871569350692) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 12013723795) (lf 3342661) (lf 8117504244514963456060) (lf 12013723795)) (node (lf 11363716799950764785700) (lf 1135033558861054054) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 131405666967751) (lf 119860592590926) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023323630321834) (lf 1044938474623098940) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14832607381) (lf 3359091) (lf 14832607381) (lf 14832607381)) (node (lf 139101174472891) (lf 113261241024556) (lf 139101174472891) (lf 139101174472891)) (node (lf 1761367) (lf 1022431474018287628) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 6936768482219049484300) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1220741) (lf 8523735103) (lf 6125057705276382412822) (lf 1220741)) (node (lf 125905692598437) (lf 136348502523950) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953832472922519257092) (lf 9298086853637220974644) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16980353229) (lf 1044959918186889238) (lf 16980353229) (lf 16980353229))) (node (node (lf 1171471) (lf 3211553) (lf 7010609514903689986084) (lf 1171471)) (node (lf 97318390243469) (lf 1144019867394883648) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893197963) (lf 9298140900131284402234) (lf 13893197963) (lf 13893197963)) (node (lf 8781695141208057757862) (lf 1022420480646676518) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 47832447000599) (lf 3211601) (lf 8191345279398627213400) (lf 47832447000599)) (node (lf 11437512784544503578662) (lf 105563719991326) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1513254010252525640) (lf 138552827412566) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16980484269) (lf 1130522266879852612) (lf 16980484269) (lf 16980484269))) (node (node (lf 34636831121423) (lf 3506557) (lf 34636831121423) (lf 34636831121423)) (node (lf 9298023808194401697964) (lf 9372080991117006307372) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 122610110881991) (lf 1022407284896333838) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980582645) (lf 6936651389728249266190) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 335877) (lf 3195139) (lf 7305757412386998288406) (lf 335877)) (node (lf 92370185240710) (lf 1144013270325116980) (lf 92370185240710) (lf 92370185240710)) (node (lf 98531217821732469624815622) (lf 981886979388424246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 122610245099679) (lf 124809334456346) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 927828394254614662) (lf 3440941) (lf 8191201136722760400934) (lf 927828394254614662)) (node (lf 91277957943850287122169894) (lf 1135024762902249558) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939107644646129676) (lf 117660629778496) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16712016101) (lf 1022421580829409328) (lf 16712016101) (lf 16712016101))) (node (node (lf 1677910037) (lf 3490139) (lf 1677910037) (lf 1677910037)) (node (lf 1116998272785121432) (lf 11543101484) (lf 1116998272785121432) (lf 1116998272785121432)) (node (lf 5839151123) (lf 136354877866086) (lf 5839151123) (lf 5839151123)) (node (lf 16040927409) (lf 1130525566220091472) (lf 16040927409) (lf 16040927409))) (node (node (lf 88521357582479) (lf 927828393717252126) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216705583) (lf 12885426222) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076798002144061472918) (lf 990869989991612430) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800663) (lf 8191075022739054264334) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1384581) (lf 3326217) (lf 990879885126008858) (lf 1384581)) (node (lf 11879653541) (lf 126452763508790) (lf 11879653541) (lf 11879653541)) (node (lf 5436416071) (lf 14362001462) (lf 5436416071) (lf 5436416071)) (node (lf 811075) (lf 1130511269347491872) (lf 811075) (lf 811075))) (node (node (lf 10805715085) (lf 3473719) (lf 8117423173124600873008) (lf 10805715085)) (node (lf 12953460905) (lf 16644104312) (lf 12953460905) (lf 12953460905)) (node (lf 1695823) (lf 113263388508236) (lf 1695823) (lf 1695823)) (node (lf 614443) (lf 1022424880169648188) (lf 614443) (lf 614443))) (node (node (lf 50031738740763) (lf 3457383) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126003273486450858) (lf 1144008871808253996) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14161584277) (lf 124803965206540) (lf 14161584277) (lf 14161584277)) (node (lf 1007735) (lf 6051198665889813790732) (lf 1007735) (lf 1007735))) (node (node (lf 1318945) (lf 963864887183458348) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 1135026961187029038) (lf 1581121) (lf 1581121)) (node (lf 16711884953) (lf 1022421578950361108) (lf 16711884953) (lf 16711884953)) (node (lf 136905775456473) (lf 8191237152325639897102) (lf 136905775456473) (lf 136905775456473)))))))
set_option maxRecDepth 524288 in
private def p44021 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35bc1388cf7082239a48e48e6c99ef0d4c36b86c51036207c6528cf719e6467c33e87450fba1eec184831f0d5e493c47b4d6f8f4a1c6c3c98ebb23920b340d08596993331b420384091ce131b640d881f194a33dc1ed8c6c84a3206c9388413251a2c6c9398d6f193203f41288265181a37166e28ebb05b23b12946c81b24e2207c94180731982355c64683db04a24a2e1328ec4a507465c577808f2506013c51c92899dc23b1416b8dcea4e349c46ae52858dae107c9425287a2b623ea942d1931036207c1fa927119ee333c64c8d6f07860944762528390360d4c939881f230e2a6c1ef8a38a50317c443dc06f10f6254a93cd27910f149fe24581690be249f62a4927b92a249e64d58940a4ef0bf40475275a4d2356c40d879b0e1e1e4c3b6876b101a107c1428109093e05f49389272919b26ac466527396322c6c047527190aa33a2934c7a30e1e207c3c986df24d21db4351841f057a0efa937c81b103e0fe2936c0fd011d49ae0be808e9a3b192468e52698f461f1436f832f0d45499e18082ff011d497e147838f06d916761b6925f0c3116562ca87970b39491640e86250c461c449225265a47e189c38f85730ae20a6c14b8030a2ab0e9c8aa5263862a0c4c25a5261902a0c2c0bf91650c26497e487891312c1497640d87ef0eae212a91ec7e72479496e40c87c90c7a20ca92cc1050435488e911884a928f26bc4a3493b92da24ea92bc17d050a4956084808ea4a7244c487525191fe493e4ce897ea3c71c048f1890aa3c3205c1ed91e0a49b0ba4170524b902e0c2c1ec8368a49311bc35d5247a2f626d2922c79f10a1490e40b83c323c1463640b83c702fe490c1b586ff2319490e1e3914ca3d719f48f5524181f6036291fc7150f52189a91ec141068948ee22c86aca4731e641898593246f111c0185235850a0d7a919c54b0a6548c624e808e931f25644c8898ea45f1b143b5522d896e15943198626a457207c8a3837f22920c4c18a91f8916326c445852299186489e43d806ea28f207c38e829d053e451a2dbc55b0b6d21ce43988dca44b1ccc3b552238f420de24cac9950e0148863a98848a43f1cd425e9204a3ef207c3d68313062a47dc31449b7903e188c3d6838090d321a44db521b8e82486a90ec299074e486e05d82ce92af27144ab52198e9a461290bc81f053e0dfa90ac7c9242718f441b52118ea6213a907c7552365481e40f9206a41b159c2b48030a417034c1815209850e0c0a903c3f1109d177e40f91f08bb3177c3cf85d8a40b1d5438f5203897e12ec01846b18cfa1ac28f7c4b323dd48063f88848a3ff09f413b86a2a3fb1a143448260931f18443c48700925b13748ee892d0f12257e439898f0e01239638082df132226e4472486f90de257a8fdc9b912b147e626191f7898200c225ac4b9096a00c28bcd17912b147d68f689c8a3e71a1c3448030a3e315ac32f86289263267449851ef8e8246ca475c6830e7646ca436c67d0e02264443488e512f6271c17186b10a1a210a285c67d120e242c434886d11ca25ec4ca82e30d62142c380487190e223aa8f4c813051a47a2435c8131086272443588fd06160cfa473c8e723db26bc4be435986b21c028f5c4590d6147a61e982e923cf210c8e982dea3cb1c044ae91e3933a26528f0c30b06d1477e148830b06e1477630884dd23b7255c4e2892ca3b324844c251d792ae27144da51d5933a23a28e9c8e9133a272a8e8c0df01ba00940418154a39f014c12f487b933621ea8e6c43308e5472e021809f09ce02f28e4c04104ee087c12351c780a609e412f412782ca043c0938207238b226c0c5c9b3117d06262b58622823b062c00581888237047408d87aea3870c341bc51c18f421eb42eb45bb8b7617043d751bf807e05d404751bd843e09128ddc055086e12cc23851b98a32155a8dbc6830d0e11428dac527086e11c28d9c81f05321c7a8d5c053235546c6029827b011d46be25b871ea35b26cc47651ab84c600bc23a51a98b9e172c3d751a780aa125c04751a58d0a206c3f787aea3470d741aa87c5067146860c781950671232e4d988caa32b014c8ca519984ee46628cfc34f0dbe30ca8cec1790436466e20d8425084243b28ccc053043e098a8cbc05304f646561318019011d464e029827904c924864d8892083bb0dc40ee8907137222e28c8c811231e18541b589570efa21cc4da8830a31f2044482890d10e621bc4da895f0c2618543bd86f1106107661ee80c503b146363c68616a3170a641bf518990321cdc3e38834a30f0d441a9808ea30b204c3f083e71085460e250808ea30345fc41889b510e624144cf83690dfa1e3a8bfc6ed0de61e3c1b4917d934626bc484517587d645d28bdc9c5120945e643489c6a28b4514314517788d200c28bac81f05320e6c1be51578cf61ef43939156a2e70c3419c51718d061a828b7c8a9135622428b6c2e5056545ae40e84b70c4d45a609d81a6a2cf126c406516582fe0dc232dc81d0ad6196c25e8620a2c720742b5865b097a18a28b0c24122bf1a0c22786a6a2bb271c8adc9b9120d45661848368a2af08c434a515585320df28a9c88d136224f28a8c4bd0ad618a28a7c701138e0d664dc899086af0d640448356a29b20540bf836ca29727144e151498c4e1eb41bf51478c4e45162b885730061450e148828f16c1) (q (ReplayFast.packedGroup 6 0x206c62b8c450c9230fa64cc7a50f36326409e89070c82175c66849079036203c40f8eb525063a7c62b8c550fba241a74fc38b04623a7c2098ea2a507207c66349079de60a3c40d880f19260d0447d89031372244c48389cf06d20e2c62b874510853bce184830b18353ad65c58bbd16fa2efc3f0830b0e8a210c1a089c91b5726bc47e4c99903a206c3d2879b252617743378eb51de636ac1548bb6986f295c11786d70dd228e464c9283186d4a4e3d2879b0c82176c6684c99845e1c3c3b8810700e6295c36b86e9193130de40d808f236230dc596528b8f7a268e4d789a30f1d4a0e03a8179193146564d589509e4722f475dc9b1111935161028d3192a234764d588c099fb3b842088e7a99a3207440d8cd11aaa34c43218d4499a3334468e8d3699a319143278d209933206c40f83f518da3b8473d84111e4508be52b86d70dd2094451c881b103e1da464c8cfd045e01d4041815d02f205d41a9816f19a20c0c1fa8c6d1e5a3cac73d8e2b1c02122c079810d1d760af477d840f1e4733e45f1825518dd3aee700803700963a8c1358cf780de21dc4d9889b025133466688ca907b631ba668c3c9079e318a606c7dd0e8a17742ed864108a6210c8fa86ac845f1ba436b8cfd103e08bc20c926723262a8c5908a43150e263e1ef898e845f1ba436b8cfd0ed2207c1179193186e30346688ca917ae318c1e98cf6981b464c61b808f020a04040708ebb181a33e463783df19ed3aee40d881f07ea0c641e48c6d1e5a3cac73d8d950096122c2078169006a3bec19783311d4638041358d7380de21dc4d9889b025d30de40d881f07ea2c845218abd150e0f4c4c7422f8ed21b1433d880f0f4a1e6c38c870f103e08bc04791a700a2013c5518b2114862af452e85dd0a661d143ee83d305220e141848adf15ae0da491d8c2da49e242a117c68b103e038417e810501f60efc125822f19522e2c616823107223a7a117c81f077e08bc5cb8c3707163aea117c81f077e2edc1e4881b103e0e1c73b8f0d1e263a7c6e58efb02d2122c01c822f008e0fe403781af10f226ac460820499fb206c5968f2324ce206c40f8cd5181e33f41e28d73165a33dc64d4f239036303c6b9881f19aa0d4c8c98cfd19360fd41e2898e9d7708c474f4cf59366220a652c0fb011d32664058a56981b499c5f14b93a4ce0fd25c4c17b14d304140474a6387be2f4252bc25114721c3c3b6876b25160a140848a5716062c1c0474a579036207c52b804117120d2c20f82fb083229a45b98a63149627cc1188ea297132abc42a8b0a94d301040218f231d3e1a3c7804a63903e29a45b98a2107ca298a5b9c38f071a27b2534c81b103e285c1c78aa494af04243cd82852516206c3d1870f103e023c8d8802100aa1af458b8a690696107c17d84191536296c52b881f152e0e3c5044a5b953a2c9452d8a81141e08c41c683db217d2c5e40d8a7d90aa2c3a534c70f0f461e6c8d886bd050a023c4fccab910362b0440f8a8d144e0f7c1fa8a69131f0954762425194721e8c3cd870f103e1e4c1289283131e1b7c3b6876b0d421a8c14281090086023c8d8802100aa1af454d8a7d162e2a3455c8a57071e0e344fc824114a12c5e38787a30f361af402a881b103e2c5c52b885516492c5e1ca8393071227d41208a4c94fb1c3c3d1879b0d7a015440f8b2115462af453e8a5695370a141a582fb048529f61c38385142a090452e4a579e463b043558f06931f28e4387898f050a1ba43b64a398f361c3c3c986e70ed6127c406498fa506094467a898f162e206c40f8a39193230341808ebb083249cc1ef8efa947328e418082fd14ad263e67a928304a21c6c387881f0ee21db436b880b1ab6263c51c8103059e295c1a58a7d171230aa53ec38d16e5295e652838f172528e651c8ab3156a023a51cc34b1472461c54c838d14a928e654d838d14ad263e40d9271131e46547609293162629f412a8a38a5271e943c99187237e010c2cc498f903649c4083898f084d4a46083808e99eb356c1ff8c98962f2c5458b926719e92dce52b8c5314aa30cc1c7808f24ce2dcc947c0b7059d4a0e94586df25054a361c9838918554a2e3cd879302fa20325c4c39717114a0e6ad881b25063572942cedd082239da941c85506a633a24c7c98f1ab949d602488a70289263e1e0881d101e207c6608d5715de2bc46a387450fba023c2a885551a46343432484af0e5218b442189c71372263c1488c02a4d32bbc578808e9d7728e451b9266981b2a6c54c926684a349a46ad881b24ea0a2437386d704a230349384cf784aa31b2606c70f0826107c3b88cf72506207c03980fd181a3b846e7826518060b5c7624cf79036357264cc81b24e1303666083db19190946128927510161b5c14492691ab6206c40f807502ba0d3c0bc8353077e0a8c6068c9919ee3aec8cfc3f51cf53aee078841105e623c410689691189333e208820a98db206c40f83f525153036151881b103e1da416182bd07ea09946068f2d1d763b12606c81b103e31b442a8ccf078a303275dc04b1e563654751848b006a03bc10e806f046a35be465887699ef207c1a9817924d2206c64c8d6e84a349d436b86e7051249a46ad881b0e1e207c942877104a20d3c0bc8353077e326467b826d1adf0fd47704cf785121b9c36b825102ea05e41a7880b0706) (ReplayFast.packedGroup 6 0x23c8df815d02de0fdc4a88e371bba3d9c7078679021a07c47968409041622f446289b112d222944e88c550286216c22c83db194d2546047815d0fee25421fbc81d1036207c0d7867907ee38f40dd8f3095031c6402684ff103a206c40f87f71eb63a1c24081691502023c8df816f1c1638cc2d585ef129a26c44528c55035e06ec0de867907ee3cc2540c169090213fc40e881b01c203ec6ec850d1ebe19e40d78951840a23044d589510be1226e51c8a570dd21c3c201877104a208bc26d879b131e293438c86c50f4a1fdc2cf85dd02de023c07082fd020203ec44d8f5b1d0e12040b485ef12a226ac4608a69880628e452b86e90e1e1dc4128822f09b61c64743820d040a10240d7926f1e55226e3dc87230d1619ec407847f0a0a37746de8d7902d200d42f78951129e26ac4d989411136152426384d509a6378c3488dd312e211444d7858f005e26ec6d88245106204bc18e8dc0949b1b5c2fa84ff1036311442a8cdf08b233aa4c7c4ff149a17d44c74a5ba49e2572526c4031e92094452b822f09b61c3c3b887b90e461ba4362868b0cf628e440787a50f361fdc7a6848b0e323a0c0798169149a167c2ee85ef02de25444a7808f135626cc17e81011282226c6ce8549006a134c26384d50d223cdc7a8897108a226bc2c7802f1376381c1228831025e0c747544a4d89fe263a4fccd450bdd263e40e881b181d1c660bc8a6889b71c3c3b887b90e461b5c362867b1036203c3d2879b0e321e4c028804f00aa14cc26d83831016107c2ee898f1b161d1c4fa87e3247625e44e2896f136a1a44418843d0c56164a4d0c9b913421e3a4facae110aa2ab24c7c81b15b2215455544db8dae206c40f880b09b6263c4fa8aa710aa2a324fac053071227e24c7c7a500a201543cd85dd0e32013c38785331e1a3c4c6e58f071c5214142d58ad089b71e9402880550f361774010881b103e0d2c17d84191536296c4c784db13de3c4c78385ab1c51136e40d881f154e27d45328a4d14460f941cb8efa880709441178a570dae1ba4362868b14721c6c40f87691016136c2018021162e33f41a582471502104c1658ec113de27d41cb8a4c93df0e341c789ee9503014c027881f15222a7451d8a8107ae4a22548ca3500a6013c6e2825514f1263e029881b103e2b845488a73131e28ba760c7a500a21e6c02a85dd00a6013c7898dcb1d823b747838eeb1c5133f602989f888071e4c3dc87230d1619ec40d880f0f4a1c6c40f808f230e46fc1a781790b32165c21e862b09d21a442288971005e26bc12389bb10620e0c16583f516d6100c67e4b6b983e2e041c68b6a983f0e3c1cb8c1e9ddf081468ecd1d11513bae16b85ab145d3abe078820c9d3f00ec747ceb5025239c64a78e699366226a6c5cb2510aa2ae2441c5ab15b5136e51c825114ae08bc40587690a761b5c37486c500e60384081810701fa15442aa87f70f261ee4391868b0cf61e9438d881f1b1618ac41685970b26049421e8451239a1a44017897112e626bc4ce892f11ee136c7388d831cee0cc41238e69059a3a7a26dc125105a207c3fb8eaf10aa136c66b8cad06963a3c61c44db903a18b468f88830952136a757c81d103639fe6a7862d1a29220e4418eeb02d2366473f4883824a1c6c40f888302d23c4c1988247059a3abc74fc2a916e22e1c747c3090641220e01a820d117e23044d989ab1106254473f8ddd1e26024c19880a9048e0aa47574e7f903a206c2f585f10b3e12046074d8b8f4a1e4c6c58f630b263bbc7478169239a10447a884810be236664a889ab1931362e40e881b1cfe36946c58d8302d2104410688c11356254475a85eb0be236642cf8481239a303e3378c0e9cff1a2c3d2871b0f2600d474f8e711b7a024c73f843d0b32067c09d82cf1cee092c155840d1cd202a41388ec5910646b41794e7f9ce200d43dc87230d1619ec407871b1cfe1a442288971005e26bc4dd883107060aac20682cf015209144418e69136609c447682f29d3f1ee4391867b103a206c4078e9f0d2225c44d789bb1062103c7629283041a23044d589510bd617c42cf84810cde11dc607cc0f1ea94a0e1c18f3f0b1e068a762c16902ca3cfc2c78e0e9d3f1e9438d881f0f2610f42cc819f02760b3c74f8ec502d23bac78982ab16e23b861c68b8696eb2dd41c68b8c9d8b00d410688bf118226cc4d5888312a23ad46ee8eeb012602a41558f129d6b121c2f84e9f881e4a1266ac06f0152334667a8876993323041064c55821a0512622cd2b1a8211646b14c0f9036303c61bcc371a56190c6a04c378c8a192468d4c0f903a206c5d7cd4f1547347c3278d32950f33c4671864519bd298e0b8815294bb207440d8a439ad235343228d3e8317062c441490788ea14e2117c22f1036207c4838a4319aa0f945eb4a4387b60f5c60749079036207c6318a63193508be52b880b0e1e08bc3b886d70dd21b14128868b14721c6c61b834b06a6241c52e9187236200845908a87048e290c165825508263b1252ec70f0ee21c6c08180fd059e0b3420991c91dc23b146e782d71811241e345824b120e207c5518a151d3e2972483c68b049619ec40d880f0f4a1e6c04781030aa2326423b8baf120e04f46228cd118ae303462a4c45977a30345df4baf903a206c6228cd1175e2efc3248ba699a33a7c9414c45903a))) (q (ReplayFast.packedGroup 6 0x2c6459183f5154a0f2c33d87490fca095487090b507120a443479243185a1aba4c8cdc10fd2229451980710ea601fc00c825f1b4a010c1fb807b007e01046078a530f8a0c3419c83a106ea0c0c38f876d094e1b1457a8aef0e4619ec40887490fca0954357897b13722644380828d1409303e01f8041181e29226e0c03f0082297c607c7c5181d36f603f83549b7301fc03e831906a936d612a8a809b630a448ac4da58dae1fac3c94da19b2a093417282de9b3b21545574d958dae362e3a8876c9b07138c2ab4d7985220c241b48d6f920a2714479831e9a8b156c32286129a3b347488b4939933a24e268ec68f221533f667e8309152933f654a8a3305220da2668c03f007a068a2dec5bd0f5d2f1e1188bc6994f0c5c3d74ca5902e0a441eb8368955b0bec5564c9fa4a22a02636c5650b35311601f8041181f0c341d18338978f1c9c33d87bd07220c1c3498b93863e25ce4b9899d11ed2cee147838724852c5e3578c2d06d12ab61d982d295030c1c19f4a698e261dc252bd1d5121528e68be878e93a309ac76a497d99a201ba462c06f19a202ba452c75310951e9611890b28f271d4435e46798cd6488226dc5650c6a166a1fbc68307ed100e4be89af126d0fde3e086df0d4109862fa85d684a326744b9422f845e00fc0218a570f4a1e4c4058598845f295c1288a390e1e08bc201877109b60fdc2018a3914ae1ba4387877104a208bc26d87190cf23a1c130868b114a06bc4e886d70dd2206c40f880b118a023c0b78e1d07ea39ec40d881f232639b419e8c71178e0f7c62c49d1835e1ba438c8e870dae206c42a89d110162314047816f1c3a464c736833d1929274637487191036207c8cf48c581c2040407d8b171b0636f449e8093111b011c4d8888d0191229633c82611472295c374870f08061dc4128822f09b61c6440d881f114a215446283f91cf5231637487191d0e1b5c40d881f10163a2c24588c51b7a03a42a3893d136222346648047078e0f1406648c5903a206c40f80fb011e05bc70e91931cda0cf47218b3b191605fc63248a594721c3c3b88719103649bc73d8cf1103e328c1f08b3e8cf3295c405867890b71d1435646798cf2098451c8a570dd21c3c201877104a208bc26d86d70d16206c40f8a8110b6038408080fb114a2c5c49e89431362266c44688c3118a36946ee8047012603240d781bf07f23cb2462c1690419229638784030ee228e4128868b14ae1ba436b822f09b6098433c885b01f60404070881b103e3d6c6d08dd902d2011c0498a69117a26c444680c9035e06fc1fc8f2a90b7023c0b7815d237e2a043fb8b931eb6382c719810d181e03946ec8aad1e5606ec1038049103e22f446289b112d222944e881450286216c2d485ab07b63d7c7a4852b193d303e0b78e33009205745568f2b0376082c45e89b1114a05140a1859f0b560cf47a491ab1d992e4e047815d01e62c5c4a1899b1186083258bc5470a8a122c23f8485098e3d3479f843308a12b462a3820b1286266c4614aad9036207c1fa4a81881e102440d881f150203ec04791bf060605741fa8c6d1e5a3bec7958e010096122c15e80f3006e151c751894104d621e64d5887900dd2a0640d881f1502023c0ae816f07ea3cb46e78f2b1c56122c07481b90a8e2a764a282051222231a540c81b103e020c5568a8117263caa540ca9d150206cc7284aad8106206c40f8b931b9d2a7608080e1008e2a047968d950916024c2a3915301912a06041881b103e2e4a526d27900dd27e60378d6f0465226e4b889af1375098633c8260901f05bc047467984a2295c117840309b61c3c3b88a3907ef0c048c3426189fe28e452b86e90e1e100c3b88251045e136c38c86d707ee11cc01486791d0e09849208e591bb206cc52642618dae473479d86e90e323a1c23b859f08e600bc014881b103e1fdc0d7880f04c23b3402585f51eb605a424385ef129a26c44528b93029e05d47198c551c15203e0d78e870b3e1fdc7958409101e3764072889b1eb616fc2e381fa913705a4243820b1a6217ba33cca3909fe295c36b8251045e100c26d83f708e600a438787710cf2203e07d80da8cf328e452b86e9045e100c387877104a2136c1fb84ff0dae11dc23980290cf2226c5268a3904a219ec52b822f08061c3c3b884db07ee1ba427f86d708ee11cc0148679113603cc2cf86c5103a206c40f87f7150216fc2e8880f10aa2c346648d4f13f238dc72e81610302081468e814493f303cc245816913f1203e40d880f0f4a1e6c40f8cf119d6328c6068a9b87be2f7a540c6e90e32206c40f81f503f2053c5c94a4d90362cfc4c7c85516a5226e44d8507036e36e244dc89b1bce36e42e881b11b69226e0dc81b31c321744731467989fe1c6444d8679035e49047498e431b7a17440e28e1c91371e943cd86410a0e263c2ed871902de226a4c7cb890bf6226e6528dbc8cf3167c3fb880b0e323a2c749848b0ba2387402481630bde25344d888a5028a045472143f789fe094452b822f0806136c38787710dae1ba451c881d10361fdc4c7804d149a1c6444d8a8108fe141428183f71d1636f474980fb0cf2023c8df81af03da05746f88e1d021a16ac2f78145152325344a8c9b111490fde54085030a0a11fc27f881d103603cc1fb80fb0cde379a1fbc04d09fe207440d881f0fee) (q (ReplayFast.packedGroup 6 0x1440aa415780a2055a0adc05102b50566028815881bb013c06e40d7809e035a06cc04f01b102f601e80bc82a701440a946a38d061a8a360c6850d811afe34286be8d7b1a1435e46bb8d0a1aea121c0410485092e020824a848f0104123424980820922228c04308a10de640f837886f7207c1bd437d903e0df21bfc81f06fd1a9634186a48d4f1a0c353483b903220ea41cc819107120d640c8834906720644194dcf809e373a6e2c8111b8933f64088cfc9c8720749164a49808229221fbc72f07ed38f640e923e9c6f014c8fe4e33808646da715c17f231e453242ec85d0025387652b82e29c33035c0508e0f81461c7a705c4750d0e10e43d74e078f5e048c6f14e018e2e0a7c14e87af1be315b42b780309bc71c5c6f14de782ce3a7a6f1c715014a47ca6eec7450d5d373e07e851b1b9d376628b8437886e11ca6e9c7950f3a20326e7c0a301b1371640a8817197d37063e086830d460a0452c4db98e9a1954062918523a60b8a6d2c7c11b071b7c4064d798e4e08c41584d559a9a19345a84cfd902a204c6aa4cd18fda1d5434286d724912ace55980550bb130b633d867d1ad9303e17e89c2963334a43278d3e962f4504866868f22751a863e091670d41241e01484bf120d2ace3f685d90bb610e42394aad8ac61662545cd290c923532536c4bf01aa029252fc495093610ea52cc80d14ab05f41aa4a4f8eaa12cc29a4a4b8f8615943d74a4980ee00841234a1b9ffa44c4282912c93db41fc81d81c51fb927a63aa854b0ee127963e185fd1019270e3aa85510ee126463aa86e70a9e1daa038c991069601c2482c9f113d60f5c4f948fd8cfa1d243f289e884bf28344f889eb13e619f43a487e504aa0a4458b407194a6010c1fb8aef160608bc4c888fd120a270c5338071003201fc4f2825f146627b455b82310082334485a49e5845e2c0c4c888fd120a270c519822f14ce279454a83df151127961188b030f7626444f288111af22a524f6c3d707ca2a92482c22f1606264447e89e5120927a612a86ae93cb00f4020838313b22dcc525839713e5276617d82d2920b23f44e18a5300860fdc577823107821eec4088a9519fa0c246b7487390e624124e1c03d00822ab450248fd869601c403f801904be2adc020803d1516010c1fb88fd14ce29dc4e189d9072e286c52f8a5907ca095485a82ad1f39276601f804113d6285c4f68a0d07ca095485a831d201d270e038807f0032097c01e8041008627644f287e11386286c52a8a590e9a0a341f2867b04aa438485a8f9d0d1e0aa435788e705bd270e038807f0032097c01e8041138628dc58883e504aa42d486c8f9d0552107c86949c38462270c1f28a3293cb01045228a5f16322c8c1188a4e93b327ac50b8a0d07ca09541ce90d893ab42d416b8fe6938701041ce90be91fb01c403f801900fa097c55b8041007a2a2c408804307ee01ec00b801507820fb41f580d702a627a452487e111fa28141cb8a1b13b229643a6828d04aa270c81f8fe11f22074c15591e693870a343a682a7055a479c7c381d31ee923f602183f713aa2bba474c74d0fc226f44dd89b5133a26bc4e288e911fa270c1718c0f0689275603f801900e201f4020803d1516097c55b83eb002e054c5028a53002a01ec03883eb01ae010411889d515662bd412a8a3293ab0fac02089d513ca293e12a839d21652926020803d15160fb41f589e900e2005403d80d7102229ec5248a1d13e2276c53f87230f721d341cb828d04621f74527875514da03142098fe4981f074c4214a4f8782293c4e289c310861904329864d0caa29c453a915114d927a600b807d00e2054c00a807b01ae01fc00c825f0082291452f8b19151227a450b8b23072e08c412a8ab2956f1a146d24ab3a16640fc7f0841703724272545c2fb05320b32533c7e91149293e33d896f11ba1a4c15886c5144b0b943b649f791ee23864ce88e093232c0c408804307ee00fc020822f13221e5434287ab13ee36e46168ab3144a2a2c55b8c0f149e1c8c3dc833914ce0e0c1eb830b04aa1f94418833f1b5626ea616c79d0d0a360c45288551859360e03f879d00fa01ec04083f507e648840f481ef24d201c403f91fd0d0a00fc0198041008637645198a7719a3095457a4c0f8f521e5401f80430c56166a4fbc07100fe26448fe868500f600f40208c0f144a2adc6dc8a4f1b060e84533830313ee095475c8d8705523a5a607c9910f3a1c5c581804307ee08bc6dc88551b8222941f88cd11b9e303c6e28a1a9b9f00f40208383072a360c6e74c0f90aa37041f88c0f00e201fc8fe8ddd1ba60e8c52a4ddd802e01f4038815300fe47f4342803f006601040218c0f1ba6376412a83a314b137663fb8df51d8e3a5c7358e211c8e1a3c0b081151d1e3b544058ece9ba71a1475f8d8304aa29626e7c2d113d9334603e807b04352646581804307ee01c400c804100fe08bc6dc8991107a334442a8ab3144a2a2c33d874d07be097c53383f51b4a1f841858ab704aa438485a868f0d5e25fe4bf899d11fe0cfa668ccd1149e37161d18d83807e01043e2917299a321544c8caaf132201c403f801904be369402183f7185a1fa49108753114a0fcc33681e914a601ec01f803d002a006403f808119a20edc0d2830305421dc46c1871e985b01c403f801904be01040218a89148a) (ReplayFast.packedGroup 6 0x1d3c77552998fa204ec2cc5297853e0df28b0c7cd22c14a56147838f24954a4e062874f05c148a69148202a51321e44485285861648f2941c30506f149fe38e82ce8b6f05043f385b6a4f312bc062874f0a2149be185836aa4cb05c40ac4c1f8ab60a4460f5261863e23e647c878ea4bf12cc338525184f60992924c7030e1626e2920c7910f32212c3898378a47f095486c523b810e086a91cc7d10276165a91bc5970b2a1f34228522d8dfe1862911c5630b2d48860bc835ca43b111c2c95215874e36c2909c16d02a54846120873b0d4d48061c3828f06d947fe14c8378a3fb12dc31b8626a3e30c343d74a4d949a150a8f4c0a709bd479e05080dea3bf0a6472e51dd853a475e14f920ca3a708ec16551d182f2023a8e6c46f0a5d470e3f78757109146f63a080bb09f146de4898940a36b1b1440651ad8aca164a8d5c2230485467e1ce922aa317114c3615181886611c2319c6330aca42747b1844f094618040bb859aa2ff04ec18792370b3545f64a58996a2cf158c2c9516584fa473a8acc17506a91b9639b87c710651a8637286a0a2931fb42fc808d0116021c3e1856313ca469c24e9148a2ab271c8fd8f4c86370c6c349515190de265a8a4c5990bba04640a94f3782de054a559c7ed156605bc0a98f37005a11ca8a2c3a306fd45061428354a1c316d44acc94712b5243e1f0890f12b13d8e39c8f62a19b158c227863b0b2542d68eb8830a13b1594319844f0b253f9e01480d69fc3217c4474f9d92a2219a7c8c73724b53dd631986249ecf1ce43e68f63889e45c27afc0fd01b91cf639e88349eb71d6c7454f558b7e18027a8c73d0c7e20ca7a6c55b0c5a3d2625686109e7f09fc12542f9895e184217ac2f905ea023a79dc4ad0c293cde2ec85d70ade054a796c72310613cae14883709e271fa4786c75b10913c1e49b89470b693bee07d80dc9dd70a344c645318e2214c2766c43308e93b061ac897a920b2174433425f920a097a436c74f10d930364098c0c9c330c5491c450b8e9e142a496c8151259231601a88c491d30f8c4744ddd903a49922cec8170b3936e640a91dc90d70f7c4354db1903e462a0eec81703b93516408918098ab013c70c4907803a241a60fc3d924c1297640e91448ddf1bbc8bf4a4b87c636e2350c6830d412766079927e938b1f8c91d49b99036488a4d9c74d23d126c62458546935f207c8a449ad902e45924d5c67d1bb926a61ca8c1e934f207452549a5902e36c24cfc04918a9216e33e885a8cf3206c33c499d8e6a276238cc2850e31266e4098d449033206452e4999902e497a4cac16f06a9262602891d092f30f5c8ef436d902e0db2348c67b0d211ab633e86ac846b00e411a4237807208da119c0390465110601d8440887f00ec21f44438076110a056c035015902a601a80a8815700d405540af806a02ba0a3c049028d05160248144829301240a441438092050a095c0370255031e02380c68197011c06540c9808e0322067c047019d033602380cc84b3012c12c425b8096096a12bc04b04ad04be01b812e84bb012c12e412d806e04b2094c03702511176026845c88bf013422f445b809a116a231c04d08c5118602684608d5f19f43574915938a24524b6c9c512f1218e4cd8862923b266c48e48d993362362467c99b119d221e4cd88869287266c4c448ef933623ba449c99b1125249e4cd8942924b266c49348619356218248dc9ab1235235e4d588d6915326ac454489d93562272489c9ab1249240e489890291f3244c47c48e39226238a4a5c96d129524ce4b68932917725b445d498d933a2652218c9af086125c64d789ac91eb26bc47a496b935e25c2488c91112d525964888964923f244448f498b922226324aac91112a92516488894492572444495496992d2262a478c96911e1236e4b488da91a325a4468485f9366217a4b1c9b312c524664d98918916726cc459485d93622172469c9b111a51e3e4d4878e932f269c3c74993934a1e3a48ac99f0f1d1c064cc870090ff265c380487d93261c02218c915086101be43f806e90ef21f4037487590ee01ba433c87500dd004e433801290c7218c009486590ca004a430c8610025217e42f8012921f243c48989cf1085256632683e102fe0dac3c6881306da1bfc3c286f91086271c4dc89590c310da640b836886e3205c1b8436b902e0daa1b7c81706dd20c640888309087204c4214615902a185230cc8150c31184640a86108c2720543094617902a185a349c67b0d251a5633d8694886f015421b4dd980aa3762607c735181d297e3438a5e94c701445314a679036299a452c81b11491e4e3428792949f152c52749e98e6627a2754c741243908be40c822e9d47207c8aa4e9f90364842749c81924253a3e40d92209d17206c9004e8784ee473a741c819242939ee34191fe9cdb01548e64e63903a47c20c4c81d0311397640f91c29cb301548da4e5184ee46f2131c05304c5099e029826688eb015423a447980aa11e2239c05508e511c602a847088ef015423b484d90362132425c81b1095213e40d884e9093206c424485190362142132c05304c9091602082448c4b20743124623903a188a1c0c81f070118a640e86288c4320743104627903a189a41bc819106d08ae344822a88771a1c21d40db809e036a06fc04f01bd1b0e34286c282ab)))) (q (q (ReplayFast.packedGroup 6 0x254a2e6c5cd0baa1ebaa1ac8bf1cd204aaa19c21f04853d463e48f50a8630b74868542f86260a741bc542d8d86459435d542b8d4e0a0c8b854298e820b42a07c7e9281d509e0838109084d50967d390c5055243e2a11c101021213daa10c7670ec21c7a8fbc7ad23ed507e38e829d053e29728e6c4b30a964732a0ec4b70c41506e140824aa8332adc6ca941704f25002a0bc7510dae1daa920c773045a4902a0ac6850fe642d2974c59909e2165a85ac56325d123e67a6862d21691dd611888f88ee71dd43818772938b19f44e254138f7e3a4aa08c7ad0c36451c1c0540f87da212aa06c02b239d502e0b78158a3ef18a426191f6993321e464c5409887a1a429a3c29705364d1a8afc7cd22bd501e13f8302a80b03b417680a919ea23b2a01c31102360ce2a00c10906054ffe36887510ed54ff63a98e8a92eb26344c948f9a65a0c1c47c49338d2213644998974a7f70a0c12553f9860e24529fbc79f0ace20349fac49d08a14be60bf92f8a7e71df43bb8dab06814bae49888e109b24bac15853f1851e0da29f7c44f07ed475e3d693c723ae0dfa8b0c74122c14fb625b84c108a14fae34e85989ec718ec2278f630b2a166c25193e98ac618029f3c17b27cb041c10d53e385a60b3c11d829b00614f862b2863524714f7e227859aa7bb1ba49edc071011d4f6608f812127af20143ff87aea7ab071499f5315805600940a6931484af0b7412b530b88ea11c48dd930aa7a7055c9e8c121023e1eba9e7c45b279b24ac44b53cb81d202ac44289130a0a116a9e4c1df01ad13f6086812a89eb13f438484f4953b03cc54e8540a78f0c4c14e837ea78b11f42158129272a10fa9e1c6ab04b14f0639d86a2a77f0cf4355825aa77b25440a193bb835e035a9dcc03501de219a9dbc69709d611429dac6b50b8a11d29bdc28902fa202c9bd475d8e161c7427c44d182f203e491841138ec61d7438f4111881e0832007c06d00d201949db820d117e23047348919276a4654097812909a217c43db800f022604443ec8915088625bc34953b780da01a40328d999b3217a29dac06d00d239a448c8129001e10fa9d9c72f0dd54ec63e786a6a75f24ac4574537885610fa298c5310a6d4eb63ab8850a7570f141e58c64a75310fc48f888aa74f022430053a58942127c046808b06ba0d543e2880ca747020c30053a1a72a04a29cfc565273b18d43114f75896e3dd29cdc7910f3e165a9ccc7030e2213e29cbc63b0b2d4e5648f88a2a72705ec300488d812e22329c8c48310f14e3e384871d05954e363e5883aa717059c08685ab028d4e2630087c30fd61eba9c3c5770b0e1eba9c2c15f021a074c094937501914e0e9278992a70303dc9bfc09b01b54df6188835aa6f70c3c1ad537981ee4c929bbc1cd0a8a04a49bac89d11214dce07e93718a42036a9b7c10d02514db61118246a6d71a6c12353698256002c05453678d6a1baa9b2c52126a54d8e219847b26ad4d860878128a6bf14742e884708143028406d535d933e4d6e45393599cd204a29abd35308a14d563029340a6a71b4423948a191a2228299fc093267d4d4667a888ea69f02f439d871f05761a8a9a6c85319dd4d2e095930d02894d260418556a68f0c4401853458126032a99fc0c9267e223a9a1c5bf08ee1b5c3005341822a061c0a288a911694cfe67a80aaa67b025405481871162220299dc09b01ee036299cc4bd0cc618a28bbcdf1262a175c0a89176a66f0a6490a83a7061a0c4c16782d1266b09fc12353338fa204ec998c339265f0a04122532d860e0c7a995c1e92653041498d5327837205842a28115112222a40a25231808648c2992c09b01794c8e3228d46a6431f9c1858d44a63f05d4198835e8a8b025c064453f8a7e019c2a2531d89163d8298dc179043525a61358a4c90ef3d2c76786ab1ed11b3e43b89690d9d4c660b7835ca62f244445753159be2176a170c29105c13b362488ecca62708741194b6b857e09125b4c0fb060526a65b589a907120e4c5b4531184aa292a97ac29925ea1e641bf530f82da0562986ce69114d4c2e3ac871ea6130fa4983c74d10854c160e28fdaa60723d419043a58f960e9418688350e160dfa97bc3cd25ed4c061399226a5ff0fb41ce92fd86f60df43d0871310954bee443889ea5f30c241c2836aa5ef05043f392f2a5eb1cfc1d48834a5e70c1c1a052f185320e9c1bc52ef82820d02976c29122994bae116843d0d4d4ba63e887aea5cf1d643f9846f0d754b9611887bd0d254b8e18389a2a5c31bfc1b852df8f0a210a96ec38d134949261cd91fea4831b14349439f87da0e7c920924910694b6e3eb89a287631f2c1d88834a5b30f7414889aca5af1bcc41852d581d602ba969c17f06dd4b46118831ea59f090419c52cd87f64b2e1d1929aa59312bc3a78514a58f1d5c36152c5849a0d0a953c30b07b24a9a961d2030e3d4b0606284a905c64afe4388700a57b38041bf52bb8fe61eba8e6c75923994ae63e79170a56f1bec308529f8f761cac94f51498d8a23f2559c5f522922aca95ac09b00614ace3f586c2a5631fcc36152af88a61452956c74b23094aae3948830a16b1ca485a52a982d6054a953c96110de494c4e689ad0df24612952c25505bd4a8e3f292a184aa25fc47e529f872e20c294ec67d0fca268a94dc30d06f5452604091489dd7) (q (ReplayFast.packedGroup 6 0x556e26793c4aab3035c7f65557821e06bc0f181df0426078487c8fed21da181404b8187116a22dc44e8893025a04a418c806328664344aa8c27b06a9160e992817b1db23b7405381ab0b02160c31d90ef2aa206bc0f181df21f23fb4aa990f3093e54bca8d81570eaa00b49e893d92a221db4aaac7090a71554e07184d30a0e4cfaaa8c17b02b154ee04980e3019154e60719384a9c31b7c397876ca64b428c99281af2a7643e4a9c901102665384aa5d04f0362421aa9cc125034e428c992953b21f206bc2c186350ce6421ca9d90f9035e3b6476e81b1036a413c876884502e24f440aa5371835e06c40ac904ea64b428ca9c93710b0a4044992954b117e0812aa5ce692a0a421a992c58121de161480885750c76160c76c8edd01c2019c07580f301ca3e7c8798fed007a127c027809b264a421ca2787550e6a5414291851b0a42226444f90f90e3e43c421d8921123a0aec14b842b2a8642dc01880d70886413c0a5868f27a218043ff90faa6e343dcaa590f926e2069c0bb85790266421c31186051692055c0fb554d82fa46c29b8d0a32a964dc407080eb01e603947cf90f31fda069c87c90f702ee15e4a9f90870c46413c3028d330b6643c4aa4c52126fd4dc685190f72a9654e410288bf1186246449381a702ee15e42c4813321de055c9b8954921e54dc6827804902ee00fc85190f721f2081445e88b1093e55347cf8103210e188c30281151692061c0fa809126e1553645f8cf509ae02ac04880931fda03f49b8554ba146552ca9cc15d2a71552e851954b21e6127caa680e101d603947cf8fed0a464cec2ab81f11c86069c33781772a9f299c300554daa9643cc24f90f7214608140d388bd117e05dc2c48ebb12321804877954d098e135c7cf944f210e13fc29185451fd95536aa6843f085210ac28e90f0aa9b122440590faaa9743dc85180f3040a22fc4618919124e069c2c490ef2a93133c242842909fe1502214c43f085210ac8789547892a11c2aa2c10d298d550e27f852121e2550621585b308b554fe08c81eb02a954f614191a6a6e300ec460804f011e09a443c847d26e243c2a9dc1b7210d54ae67a89192a5554e60b281612022413ca9bc11902ad54d62b28622aa671d6c427553185120d7aa97c49f0c0154b607288910366523c2a2552b89ae10fc00680aaaa5301349c85527802e007c047552584460c5aa91c015003a023a19bc33706521eba9b4ccf526d1548626b80aaaa3f020c04393e8aa3b01240d89228aa37127c0838556aa3310d42285517934225ec3585515893e2adc2395513893e14742df8470aa231fb43f58474aa1f0ca4123550d85121baaa85cd0d1a8e18b46ad5509837a51c2a83c7590d7954160b29360813b027404f871e801300dc10688bf118239a443c80090251540e34e8450aa03141c0e080c8a8670b74063427784ee50caa7fc505019153f60e282d7018d53ee0e2854499ef00dc67b54f9806e059c2458cf6a9ef10ac355845ca8c31cd4a3054f58f9220daa79c5630bc153c601e80ff011d149628d85250e3d53be08a84d7012a4d040c38063116e221c05554ed88fa10ac22d843f29d7246449154e98eb62142a73c385078a26927adc6671eb5539608793c4a9c716ac0a244e58206139404f80bc815b0aa40564d31840a34c42f4469b8d364722a70c1710b860552a6fc10f02ce537609494db9ce217a2a6cc47708f2021c01480daa9af14ac238523b82f648ec9c954d5897a189aa69c26b043a08daa68c28905021a8aa67c5630bea1f0c2cc54cd82be04340e4935c800b2494913800508b5532e2ab94c98e6613eaa63c205238a04a2a62c4910a5646028c1c1092305530e131802701b5530601d8487244d52fe04b80c6a97b07c462a54bb8e7e1e541de8834a97337d43558e04a96f16ac71f532781ca4c9aa58c717296152d665183db079231aaa59c0e51bad52c61689499059d52be0af94ad821a050aa55c12323e55256a488f45090a3d824e8d49513a23adaa54c31d2625529e0b481651c19529644f8128a94703dca50c09b01ad527e020803d05a15276075949b812a02a2a4cc6830d124cd2a4bc08d048d5256139826f1d2d524e01d80391d49524624684891e7127e610e89f8a91f13fca27548d81d603cc6cf53699cd24da2a45c33528915226a448ef504da3b52a44c27504de3ae2a2fc49528bd521e70285ab1bd551ee075809528f5379e0878de6a90b2634485836e90f721ec75a548385ae37a2a40c08b011a0d7aa3fc6051c712a460a28a910bd151f60758095036251ee054818b83160812a3cc951028551263418689289151de8bd88f2a8eb148423954738d1e39f2a38c161028951be0be835ea8db01340248e2ea8d71e743d486850d0e17742ed851d08e551a60698534a8cf1bfc30b54658d061a241418246a8c7148c99d546185fa1dc2719cf511c65517e34286870b7e11d264fc7e5079623f412a8c9ea8bb13a4a2dc49908a1516617b945785121db2a2ac55b253951460be808f050a5142a29c2551d85514614082cca89f040c2ab544d8c9e2d0aa25c6551a3551261408246954720f461b8aa29ecb3d4c7b285ab1c75511e13c8262a88b0a241aa54438f2a20caa20c96124a60daaa1fc3bd0f8e20eaa1ec645197150ee43d85e8a8731cec8b8543782e2171c0ab45d5923a) (ReplayFast.packedGroup 6 0x6bc0db90f11fda50e487c54dba022030c827908702ca4e24007810b005a021c0708cf7298e013402381b721e23fb487c85d129ad4e26061904f023e04840168ed91dba11eca6d90f126ce43bc24390f502e24d962e3938908e9030e8088ed91dba030c878936721de4d9424390f5021600b424290f32a2643e424b9371214606f4033815f298d4dc60bd81072a4d4d9606190f120224d949b8558581c233da9b2c15f0092003c085936519ed55c604194f1020e3e7c26990f2a6cb125c00b802d01c2469c0bc90a301e6039487993651fd94dc606190f12022057c0248037001e00ac123831909fa227c913801701c2469c0158247092e00b476c8edd02f20d3c85186eb01e6039435a90f31fda0cdc290856f08e14d9e24b8025003e005c015869d241a091c18887d10f5e20049b340c3a022057c0248037001e042c012801f002e00ac01694db26e243d406190ef093a1a74a81920d048e0c643e8812b0b2e4ba444f84e91f3e489c9bec0ef21e5030e2d5815f009200dc007810b004a00ac215937d09fa0c64123868b0886245c48c892112a2030c43a537d8b560124007810b004a226444f892112a2489c061c45b29c6038427f80c3035e55b29b8d4db202200ac251937d21de5614ab89371048d561600f80172b07038493555718d1610ac0af8049006e003c037891f0885536e240847d21ea4df487754159f3e4dfc7f653eba75e117a9b8c3110946009400f801700563b6476e920d27ae55cca0a86ea9b3305eca78400f80564dc400f8017005600949068269005a3b6476e81332022003c87884972af6434413590b71b321f4419b86b510024ed49f586ea9b3355fc123936b27d5003e007904f04d2536c18c957f21ea16ac134957f21ea01b40348065021636643fb95709b3355fc87a835b06ae05e41ff8d992145536e092800f209e01b40348269021604ac451895529b643bc9be90f50b5617a29bec49d1dba05f440595730b0e55fc9be8339282a560634e86eaa9b7042c034812b113e2474007904f00da09a476e842b29b6110c87a868b02fa202cab984a32afe1bac9be9414a9b716ac036806929b613f22eac5d50bd155fe0be880b06b555f622f94eb08854dc61349370a2a7454c2a3557b8d72098a9b8d37121f550d6a1a8204aaf353ec843557792aa17a2abac49708e955ce0be956f89461802a1cc52b01b11f161219439048d003e76e8ed904d205bc00787c521ea0d6c3fb806d00d217c408c901100d2042cab755718bda55be9ac894e9db7167c2d2815903c643e23e2c35b1006085640493d0801f05bcab790fb0f8a0c6408c9011210e0484134810b003e005c76c8edd2ae2434413590b7066e1fac3f9835d02b20ffc0078edb011e0854851557184d25032ab7c26900564dc613791cf21a11f16134802b0f8a43ec137826321a11f1618c8119202201b4034806504d2042c0128ed91dba4dc49e887cf0f8a1bac04384970942127487890f321de04ac44f8927123a14dc26784d321ee3e7c0cb90a3298e151c0d7956909fe55b606c8feca6e30c6408c9011210e047c134810b003e005c3c8833902de2004116835d07fe003c0478edb0432428a76dc16f00d201940958e69117e080c0db93710ba643e2007c6c500da01a40858edb1dae125c25084a3093a43c487990f521de04ac44f891d0a6e133c26990f71f3e065c00790a2aad7048401593d1066e4daaab4c1b3210d4d76086815f0b3e4d72ab3c4ed0aad558e0c9956321ed559607784d30155558e0c78f9f210e03bcab0c4d52abf0254055555d82ca06f4aa254e98fe2199ca74555788fe116a992c60516913bbe5a98b5110a62d3a4f0c16103623bbc0a245838512023a214d325210e160c827842913c2071c0e28fed01f24672aa9c6352a73159431354ef8a4603724f0c429210e160c8278115264a2784070810701f203fc8798fed1f3e025ca5680ab267e220427f8507116243e40c386030ce152b626a84d321ee160487749e18852421c2c1904f022a4c940bd821b157e4e4ca56919d067a43444f091b0a95b465c808803f13ba461a55fc4a3093e1dca214c583209e421c99281af0422084ca7790f903ce07a47f690ed012e10a419e90d104f62afc2fe9220957f43b419e90d104f604540bd93930f862afc0c2880b100646c445a803f14b222748088319025910a6843932529de43e40f38fed012e06bc2c1904f022a465c808818f0b0a16247cf90f721de038c26b9521267e221427f88a9123610a40358142a32f057c9ad94ac957f43b419e83c307b643448d8919724ba2afaa77d325042608440d790870b06413c08a817b29de064c0cb90111f3e057c04a81291132254445894ad133e061c0c285b30c8643c424a955321da0794a9c8fecaaa70cf41e190d1155e46c2a77d325042206bc8438583209e04540bd90f70c0a53bc01e818f2022057ca6681290b662264878895111621254a568187012e3fb40f290ed067a46c486854efa10e43dc3028583209e04547cf81ab012a16240c390ef116a22dc26b94ef1236221c2d9952121e2019c07780e3085243cc2908fec8b074c940bd8583031e16142c481331f3e43dc877815509ae06bc10881e303be43e47f6955301c643cc99f849f09fe14342ab94cb237643c22c1d087264a05ec80885831f3e065c87b955702b1))) (q (q (ReplayFast.packedGroup 6 0x20148278171210e549c3698fed008e55a49448544900b03cc007810b009233da35ac0f30b8e16fc82786b521f11b4e07b81a28d6b01240de8699a44e230c10245cd886243c40129373029a10c4878818d018643ec7f68495210e428c0728047202200dc00781a3034e13bc2c0952d21de122443c4431831a030c87d9011001e042c0268483086243cc24f85cd209e05c4ac295268b9b10c4879849f003e005cac1814d214610c487985cd035e00940de956921f23fb429180fd01b110c60a690a301e617340c680c321f6404401b800f029a428c07995291182120c026810b244e227c09583192a96053485180f3031a10c410645eb835e08122e6c04d001e030c87d8483031a404401b9227113e0534851810b025648a418c83ff14a914de0d8820488630ffc4ca414d831a030c87d9011001e007c00b817b095643cc246814d209e012421890f10a6e53c40478f9f01c203e49dc8fed1d761414abc45378216126c877958d091a003c0858cf6886305348278049018643ec25590f3091a05ec0c69011006e003c00f8017092a023c0709227113e4d84843414d82f600b476c8edd0242047c0a690f1092a4d920a6c0c321f612ac879848d02f60634808800f0216007c00b804d029a43bc24d9585011d05360269087091a00dc007814d1f3e0254077897d2ac90536843814d29c90636808815d00d605940af81672146413c87a9087031a3e7c04a843121de0854878842b054a43cc255c49f26e1085676c8edd092a171c15782150c0110c608f8ed91dba126c9c382af9006172430042a589a64ea4ab2418da022057c827816721ea0594851806300d6057406190fb004a007c01580ff29e2125424d849f21e243bc879814b029a0634490893d0a85063621594f708ba43443548262829b133cac5414b89fe140c28290f91fda07b406c40c3a022007c0a680c302ca059c85182d321e9030e0a69587202200dc007810b003e005c0c680c321ea128c16990a302fa023c30080e101ee040c2cf8fed21e655a49ad899f209e171c84390f1012e11fc94494fe81870534ac39011001e042c00b8129113e247421880c3098e0a948778487298214dc87891a702f2428c07280f31fda552487940c3a022561c0a68431021604a444f88cf0bc6003c0a590f329f203cc851819721ee030c24b849d21e2556c87740c3829a00940cb80bd01860abc2ca414b8186053480895870862009405e810b0252227c46785e3001e1284a9382af21de5304012801f002e00ac90685950b32065c3cc90a3024603940a59558855f00b4228868b055d10c6007810b01c2040ca7c90f2855f42dc00782a3046a503410e90d0854b042c09488a312aa561c007801f09da43cca7c848b01d203840798fed0bd248c4851859f02da413c2d485ab21f25314878418d831a202c87a418d8216404409488a312aa1fdc0a6802d031a43bc24e85f10bd61204245859f21e243ccaba84ed0da611420c6d011021604a445189550fee3ad20a6d0112b0e3e7c0c6843121ea059c2e6810b0252227c3c8800f005a12ac0a682a519ee53e4a60848121e643bc878869908e2152c22842a5aa4e43d40b380eb01de038c85190f31fda05b415282af21e11736007810b08f612849be8cf6829b3e7c808818d086243d43cc87970956549c0a681228957042c0b38129113e561c007802d01c253e4a6090f321de1a642aa84508863561c007810b003e005c25188050b0e43bc218904f02be04a444c895102fa023c30080e10b3e33dc23e848521e243cc2df937121f2542485144318946561c007810b003e005c0b8808f01c210c467b847d21e2171c3004431a10e025400b84a3003e05c4047806b02ca428c9b8957101f255cc8798fed0b3e171c878842b279506368088ed91dba06340af8167209e43d49ec958927a106367cf90110216007c00b802d0252063407080eb01de038c85190f31fda12849b8808f21ea05b415790f10a424e2415242afa09e22644a8810b004a4eeca7142a5804a007c00b802d0a4211c406c81e7262906367cf810b202204a444f8887113222c44a89587018642dc01b800f004a007c00b802b005a3b5c76c8edd19ee11eca1c84c7295a178ca7c8487090243cc87790f108a248342cb86970c5617349e8904f210e55ec04a90d10152087415782a510c612ac26c92eb125e242c218855d0ac205140a3924b0319173676c8edd0f421ad423a84730b9a46a427f8521209e43e47f68093270952b68088f9f2872561c085800f19ee11ec094889912a243d4a6d90ef295a160487993710359536e23d810b005a3b6476e847d090a43c487993b526e2544c9e890a321f2413ca84880b0b3e55caa1cc10b0252227c44380ab012a421a9c4c6b508e50b4e2518d9885930b2438582d281874044061904f2ad6561ca1c90a302da4e24007810b003e005ca6d8cf721de038404791a7094243c4879958da78a03bc2678f9f2b17065c87b556b9db23b740b390f527b255acac4c5c92ae5561e0159586a9b7030c8279439214605b49c49011001e042c00f8ed91dba4d9c91890f101c2013467b5439a022030c82781652712003c0858025003e005c01594db287243cc250808f0296561c67b80e52ab1561e026804b21e255ec8685439a9b64e24843901101e60594007810b004a33dca63804d008e) (ReplayFast.packedGroup 6 0x9229c4c47b230239b43f985631c52389c2c4859120c6176c3d7848f25220cb4834844f27f54c56048934f1f16019c27f851d0a42419c7df902b039a03244489315267d4dbe219951320ce4d3c7c5858920064dbc9b9537d839a03229b9c5890b0211ec2ab810703594dbe035806709fe14847df809325d6226475d80c9039a40aa9a7c43308f638a4713936f20c2040c27684512a061f3434f85570a3e145c04e934ea6df10cc02a804308f638a4713848b091a418c83495030d3a0a0c9da9367270e088c12280b500614c56263843308f6540c834848f20c61624801806b113a4bae9b0902aa52311ec21995132a064a26831848f20d147c60848556a353148c07e8556a33b1d5425987330e3d466e18494e7232f51dc19044d98e5212b431684d8a2bf05b494850fb86160d149438368a1eb175421f50f38fe22292878c81f23e143be3998a4f21a303ec62a50b789521362808c6870d0a1ea43ce85d71dbb124c2394edb876a3a0a738c08727451dfe3c0877f0e01201641b87bf0f96312a2e6c6250c4e15ac33b4429847a08aa157c56b0cba188210ac733050e1da491884f2829b1d4435d41498f3e1e5c4064121821a465a061c1e90c49003e0af936e801b003487a81210b3e10a2006c00d090239c4878400d82420524006904f023240440618089001e042c10a90f1009a169487c8cf7029a3b6c8514215855e030c0a4800d209e0464808800f021633dc0258214855f030c006904f010a009415790f301e603a48d490a2855f00b4061808d0242167c23885211fda0a04016800d209e201487c82af01ca428c061827b21f6030c046802d0242167c23a800d209e046408f85cd0f2254443f7833906ae466c3fd88411acd048676e90f5024243c47388149001a413c08c901102165372843c72f0d453b7609090f1001a413c0618089011a00b476c8edd0b8e1804a8887c327a139c6006904f023e030c044808d005a3b6476e82af21f6123c24490f521de171c3009511270d0abe14480c2829713b405e4121801a413c08f8121018602240468ed91dba052c240847d090643d487790fb27ae161c30085c927a1052e061814b042b09ec868414b81860214012814b1fda035c006904f02a2077c8518149001a413c08c9011210e10a487a85e91ce254120a5c00d209e052c15780e52146078c87c850d04290abe0d7800d209e421c04b804d029204648088037001e21e444885452866143487681ef21f1052e006904f01860214012821509fe052c28690f321f2003482781210186021404685570e6647f433a875328ad0856061821508c21aac9be4215801a413c0a481192022042c9ac89228293003482781192022421c0618089010a02340128ed91dba01ac031816721ea09ec10a82af0512434487893d121f61aac40486010b3e05442e190f901ae3fb40e680970a1a03249e68460801b030c044808d1db23b74006859f0292057c0b1901121ea4c543004149801a167c0a4842921e91736238950708e905260a490868863024c00f4149801a16a487c85ab21e200b4061808d0b3e11c428e90f30916535c7f684ff0862012400781c50a8a224443c8039050242da006c0c302164a2400690f502c60a2487d848f210e05240a288af12aa17327cfc0e31f3d095e39c915e829307140e493731fda148c87c401f81c602aa006c00d21464a2409e80c3010a042c0a490ed233646740f281af03d23fb400f814502be04cc808401f804a00ac00b801f018610a46f89087012e43e413d810b005a229c45588b31126061c30290f70326065c0918f9f0f420c4407185e106ae032427f95148293030c13d90d1050242dc10e828921f64a24046800f005a0cf40a488ad11b6096c9df82570d5243c4a3a8fec8293042c0a481c7210d4a2600690a30186042c87992eb02be058c80890f504f6421c86892892712466c0e3833d02914e2676e8ed9262a04c41ab53738186021401281af038a55b2975d37320220034851810b27124baa15dc2bb0e3d4dce061808526e64ea407780e928294ee62819556a75301249dc88ab006e003c9d49226a7734dcc0618085004a267c0d780d91fda071484353a9a772030a9b9c0370092030c00793a926e6489c9dcc48d26fb0a2487d5373a10e03a47f680ef1f3e13fc00690a302164df40a288af12224dcc0f390f92b16181432b537d81d24df47f653a99156267c9c4d087035e030c0428025038a55629bec1af26e7030c042802501ad00368438161021606c4a3888a7115639a4492937d1fda4e24879937300ce4f2427f85230a424ee487c90f121de116c9d4800d26aa43da9e4c0c3010a009406d53b98a46550c87c53a98b1e54148085389821603cc4f0537d81ca4dce08589e0a6e3007c00b8177093e023a0c5c18b0155030e09980c2a6cb1254047535b812e53fa98ac8031012046a975c1452513229c67a9562a3534f247f6418d839653fa0a6c0f301ca03ac8798fed14aa3e7a061c0c321f6053487a848f031a404408581291146255475ac7fb0be129560f69462925f124c2908470900b1744218c431092643cc07980ef01d2428c7cf8fed0da714ac0f3933a8d6b24ac03745cd8ff617ba218c4710a3a535c87980e91fd9053606190fb0b9a43cc246814d214603cc21890f1092a06348088037001e00b435a847109fe)) (q (ReplayFast.packedGroup 6 0x1f3484e49ab8fba26aa4cfc15f133d216e3ee885a8cf31fc433c4979902e25e2050c0fb014148463f793aca3031f3c9084dd989224602383c4931bb108be383822e9d0f087c7434e6d892239b29d1c28f07b60da229fc3110a7d498e931837e8c7f18fca1f52798c9649e241cc3bd10714e663f48e8ea7130844107808ea70f192430a537d87da26e29bdd17910854dde1da8e92a6e719ac9d6526b850a49aa9b7c451005202f29b3c27f04854d8e4d088fb067d466e1c2919aa6b3124c28e8476a6af1274ac045918afe16443d753538b4a140c22d534f811a021c15f8b6b004e02f29a1c1ed1ebd4c56024816310f14ae612192b904894c2e137868f043a08d23e0c7c10d45383e07d80db0142383a975c6690bb141a635c8472a0bf1d543b7905d8e1214d2823c69d048d3e2e08781670251333e39a876e922316942f7401f803e40aa169c4d7267d007e00f905d090e418c23e905f091241a41699003007e05dc66791a70dd211ec00f905d090a4184244906908fa417c243906305a6400c0bb8f8b20ce54bc2c2859f20ca181497584ff0a42411c7df8897039a244432b52eb88f6007c82e848520c21224834847d20be121c83182d3200605dc7c590670b0a4194302953525d654bca8d873327fa20e46a58d4f10a63532975c47b003e41742429061091241a423e905f090e418c169900302ee333c7c59067206e06dc2c2953520ca18145a481a92a9207d27c5c51d2685333e00f905d090a4184083810305a6400c2439063199e16148324ccf8c5606a2169c2d3021e007c82e848520c201ac0338109020e03f482790371f7e06cc9ac88bf199d0b4e00f905d091241a4242906100d6019c16990371f1639a445f87691ca2413a823c01f20ba11f482f848520c2019c2909315012e3efa7c5c2d32a0a40da179c41105e50b4e1698fbf208e227c98542d3803e4174243906308fa417c02a848920d21214830806708f6025c97582d31f164c2c44c889f1d76221c98a80ab098e155a985c10f00d604a2975c01f20ba12241449068a08f221c00f905d08fa417c242906100ce11ec2908557098e557c9bf8f8a803f007c82f848108fe120c831906120d24bac8238fbf009e0a240565047803e417c23f906125d6041c23d8067205612048318589200601ac08785810252227c443930b0aae13fc24190690ed2413c0bd88991d76025c06582d7208e06ac029827d29e14c2e26384ed2abe3e2a975c01f20be1204831858102954a462918f5e9ca310441064e29836652fa477c7030e260b2a011c02308a11a7e179869791de230a056c17b020e48c200fc01f0d3e10cc033847b205602b4834848f20c6544c83386971f16025471484c709d2419430280ab111625943174e29a05611ec34f801f015a41a424790630d2e3e2c04a806b00ce4dcc2c493152006224444e93608d2f13b4948414b8b12069a056c01f086611ec05686971f1613b49ab40ad9ca2009c23d8433003e4edc359902b0d3e41040338e291c4e13fc28e85210a2e419c7df871f039a025c14b85450ed2223c8278cf502963e2c98584c70159052e081814a9ca311ec219801f276e1acc8158055008601ac0338e291c4e1a5c7c584ed013a11440189353021604cc27f851d0a42400c83393771f7d1a5e23d8433003e4edc359902b0d3e4104033806d1c52389c04a92eb0e3e4c2c26386970156400c442888111ae3aec98a91811cda1aa43f986b9208e087412c8769209e394416a8fbf20b615fc2c480fd297a176a98ac4ff0a3a1484833937d1f7d4c2e8158095003e1a7c8208055008601ac033936309fe147429090671f7e07340648891111e3aec44e8cf5117a4d8480180a9040a0aa481b904f02e6460e1439182a5d7007c23d84e12a321b446ec529188661144944c7cd210d1ace359851f08e51a5e03592eb113e221c2188fbf01fa1484050401fa0c2122c831858120ca1624801806b00ce40ac0878129113e221c00f95611f15007e34f90610916418c2469069003e38a4219847b276a389c9c384510b12400c815937b00d6043c09488991d761a5c2c380550086019c9448031013a026c3598fbf1d9a11cc2df84ff20ce07342a2528988f64ed47148e2728064726144957e803f41842459063091a41a402a801f0b02162414482d3034d3946033806d08f60b5c04b825901961aa43aec4ff08e5007e830848b20c6160400f453f861e00c200fc75d098e418424690690916418c219805508f638a471385890e664c2c2fb85bf20ce0a247c592311ca23efc049801f0a0e222c4a2853e9ca303e40d6469f88660154021847b1c52389c9a7869f20c2122c246906320d2540c34e8283276a4e1c2c0822326ce4e643ae8245096a1d0438f469f9ca2152c34f4e51886611eca81936f25111a7e9a7847b230239b42b187f30d3e4a449b985da8d3f11ec8c08e6d0fe61a7c21984eb00aa010c7148e2709c2113c7289069091e418c9c3822300620c448e487929ca310cc02a804305061acc38f822126ce00c234fc47b086613ac9a78e291c4e009c98a91811cda39442b187f305360b3c084827f2a4617dc83185db091e4a4483484e10d661c7a275c4eb0d3e1142728c04308f6460473685630fe64e242ed936f089e091472882830f254e269c4847b2302158c21992912a2613a422785970fa2) (ReplayFast.packedGroup 6 0x26b2b10c25517bd587e3ad961d8cda213ab0dc3d9061605fcabf45d988de1762b0cc3dd1349585e4b98324a8ef0c24147823106de51dc19243b5876a53d29c6c3bb27195856184838b022e584e11894c2906f1cc4b0847cb8c721f2c1dd8836ac231f2c1dd8834ac1f445485481c11fe15836368876cac171d3c254895eab3312bcacc560997720e5c627560787660bec21356058e260b3ab01c72f22e1580639a82ccabff1cd416755fd873a0dea9ffc645168d4bb613c93fe81b303e406c473f87ba4bb21dcc7cb0e7e0ee441a53178e3a1304261949f0061195e98b8656abf71fc43d74625897a1892afcc731106518963318624abef197c0c455f5a5ce34faaf9d15b2b460d62a95c65d27f94a9614682e925490abe15787111d15177e18691452a561c742ef55f1808200fc19c415582d60552af7c3cf07a62f32af6c46f285957ae3f992bc91cb19f43a4825511c957a636892e6abcf194c69955e5a9ce302aaf1c2550d6157863aa95df8a961dbaae0c81722b65702a26c74d1811512ea2586532899512ea258b46abaf1d34aeb5179a2f20be2aeec5552361576e1e98bd4aba7574caecd5d90caa193468f55d99a9e192c69555d78e962fc2aead5d5189a0e445db55d587260e545b855d396a62d243248b42aba30ffc9a688591ad1573e9c081f4ab9b0f24ae5c3c51815572605d81a8ab8f09e418150efa1de27a2ae2c6611e192136335884cab871e5441a4e8b8cba3a2aaa5c66507e2552aae0d5a313414be61e392f8ab7f19947ba55bd878e0db2967c7330a964b3aaddc54b096613da2cec4af02fe0f1c325859cab730a4460455b78a9612cc8de55b58e523432236c46d285956ceab984faab6305ec10d53f98fb64fe293ac85f02be49d2908c66d242156be02180410d4d56b61f892caab570fc475155a9a6f2068a96dc67d25b5569e38a87aea3f30c3c8fc55a58a7e1ebaad1c6fd0f160da2ad0c4bd0c49567e2d389a2a28b0c348a252ef8fce4bbaacec7eb0d75566e254898cab331d3c4c65597894e189246cc8d91185565602980550d85564e4598184ab230324ac7cf230409062e04a80eb031550d608781652869560633e9580ab1b10f425380a709f5329e016802f194d562e40b830b16761f9c51c5589878649baac3c67d0e8e2632ac2c6ff06d9560e48486170df6268aac0c7e31345239e16f88e70d5d53c618794f08d7b1d5c3f786bcaaff205c4ad89611346494c37e8370aaf705fc2ce5579816206a2a78c29729e155ce384871d05a155c6020803d059155b612686bca59f12cc27c47cf8f9e4b3a8d7c733235d4b8e3ed92e2aad71fcc3c953638cfa4d8aab4c08901060c0aab2c1010179558e8539079039240d2ab0c72d1319556e1428302aab33f6481b81d32159131621a84c49fbb3f7481d81d32161477e8ef906703823efa8efc1bd03723fd21d0c3a123bd555e042808306b9507ea0f91f706fd552e1c087130e3a2144aa4c79f0c51551633e87e526c709549b15543860e4542193c973064d54fe142835caa5b1fac35e552b87f60dea236c05508da00c2a8ec7110c51545e028804f03f526de4db871d0c4947068e08a630bc150ae353942b0485545692786b0aa230beca87c7350ee15426148830b04aa541e19f82df2a07475447f51d3852e474a0aac11902a94afe3a782e9051a4afaa80c30b02fe156c51c926ea3f31eb418891f90c5115cea8086230c4a15cc2618030aa0315c42608620a9ff12dc05d94fd8e8213eaa7bc04100fe00fc03e91a2a9e308ec11554e5861a4852a71c4c1098600c409881a681330c2c14889c70132456c1b852bf895e4afc94954dd8e6a0a6416554dba78e485412254d78e6222943c88834a90b205ca4254c787220ba41468d78a8531fa442553f184aa25fc99ac6c711f936866d08ab6a41f1cd425e920e8c1f1d04a149335059d10be409874d05220f7c4c6890b12ba0dc43c68616822f0c241c593f08133272c4e4898d1b56268c04c833f022e183c217825310c622dc0c354c38f7a35baa60c8f5063d4b063a792c090db204c43654bd8cfa545a004c165001152c60b0951ca7bb1b9c9ee51778cd245da95ec81f2579303633e8c0c9c331eb470c492d895a24b287ac48721e952b60b09544800b013400254a982ca531a9fbc57727ed3d8e3e68f629c03207c7004e0b80aa382a474c81311d136e62568db890d71d34435491189022442169c0e305a5278608a89e0831b03a40c6547d81d654aaa3ac09729f914de0b08536a87b50f465e53d581c64f52a31c61b2455516624c85568c671f34319490f8c9a243a093c037024d4e8e18593a290731cc441c535389024d4a8afc05122bd4d6e074935aa8af03a4a7f543f81d25402a1cc48929ed50560b194e2a81b09aca54540382c251f29ffc0fb29854fee39a9458a7b30594094533f81c64cfa268c28909a14f0e13793c2a657106c995534d90ae4d32953c64d254d26c607a89b08c7f1ce431f53738fde4dca9abc28326ad4d0e2919342a0d3125c83450478506411a9dbc4a1276d1ace24b86b289d71264275536b85064daa9ebc17b2a5d4f2e140950ea79305aca9f53bf893a540a9dac27d2af54c4e1359312a75b1c14a5849c58e8e27129d4c72f27fd4d7e249935ea5eb0ea497a534581c64d125b5c27f16d54ab632a92aca13b))))) (q (q (q (ReplayFast.packedGroup 6 0x1b14a0452c38eaa4b0a548c16315214b869708618a9a3084c0d3522f8e52566a496c67b0e4a137242dd4d106b5206617d960c8b5f1c4427d44dd902e1d34148898c88df1ed41858231022e0e2c6b7442d90ae214cb488cef2d22214c1ed87db061611bc1098b51085a35340bf84dd2b72513442d837089bb5a44429846f04262d442168d4d02fe4a9c6aa8217043220f4b2a83db0fb6344c25686190f12156c69f85af176e13744e3915b2d2d137639a82fb16065a144218d290e861d14a88876d1ac2153c26e45af96060f6c1858817051e1cb4b2d83711a52242c4c687451ac24b9c36c84dd8db6023a216d69110a611bc1098b51043210b41ed830b0aca18d426e85af29aa390c39a82fb0c4e1c74388965e8b5f18d42b28bb7022e31343e8813b0c4e06ac8e5859a89bb18d43ed85ae897f126c2cd446f90a65a4441e9655085a0f6c3ed830b097e2d4423795b91c86353426e89ac88df0d8441e8b511a2624b46a68d55095a4a9c0bf86190c2a1e242ad862b1a7e20641ed830b102e0a3c396969d2cb6242c4848d29131a36ac3aa8745067e3584126846e925b0d8441e8b5107b60c2c31a85af2d3a20665db83fd2c0d16be48492531b56273c1a092ad028234a432d8d3e897f214cb48883d2caa10b41ed87db097e18ecb4d8d4d09ba5a74ae48bb689bb1ccc31d9253139e5a140d381a91a5204e405c87550a9627a425982150ed512fe0d788532d222c145818b01107a595421683db0fb60c2c40b8d132d3218ac31a8d4d095a12fc17d87352c7a30243a6829109ba1d5460795110eda153c362808f25420d246b08c4d2c1a1edc6ad867b0e4a5a4a26ec2910e9a5a444298d4d095a0f6c3ed830b102e2a2c694884322f227244e387891b560d6496b87252d1912feb4888531a265a6431a8d4d095a18ac1ed87db176e48bc69484bf0cd2190469f855b0c2221bc4e6944d108512fe18583db2d3218acb4888530c6a353468984ad176e0a3c39687db245e34a43aa842d102e13741728c090e9a23946b086850b5e045c626813b0346029c25f95650a761da43b3809d125a4b9c40c45af9216263433d87791ab616bc36895f489bb0c2c1ed96990c565a4442986351a9a344c2568bb7051e1cb421687db102e30243a696a1022e313409d81a3014e4de40fa813d068223fc498898d09ba19ec33e853b1ab64ea46b056a1921624246d596a0a45f1d2cb429179245e272ab4cc42d0fee5a8c17d963d2d315a8eb488853085a0f6c1858bb72d3a242447a81a7024a04ec62687b707160c82b50d69110a60f6c185881718121d3496b898d1ac219ecb068d5aad3f07d49c081a8ad3b045c8b48c4cad37214cb48842d07b61f6c1858565239a18940d386271a7e34a4092813b2d0631344e489c70f6e23d48ad8323022e08b45db82fb271d45e6b42864922f15a660d3813902760d6a917c7892c4d12fe9bc9565097e14d242dc7331216494c37a924f139e34fcb4288431a5219043aa854b245e216ab4bc97918115a569538614ad2710bc305c09912ea182c4215691885a3a0ab47ce6d0bb9473631a95f6885b5a1c21683af2699216e2a584b30eaa47342978d6108a6216ab46cd5b2c1a358237ad253139e2434437855b0c8a210c37b86188b5f494c4e789090ab6191437a89a2885b214c42b968719de214cb43842d07662eda216c8532d0e0e0c1ed87db0616205c9d1890b1212494c92788f51b5625c44e78c4d0f6e584c190831f0682356c086815f001e08b43e6872f0d46226436286d1124225443fe8d612d1a1d1494e885b108616bc216848108b55a36b4192ad02895a2e2cf9340ad1314ec3b856878e62496aa8ad62712154ac63aa951488df11bc95856858e96192442156838e96193c42156818e121c443b6567f810a020c1ad42c1856e0b0438f42b390e60acab3ec7510d7d59ee6ec86beacf319f49c188fcacef1b643f9875108ce1aeab20c53b2c8159d605981a8897302cc25c84f8ace7031432a8ffcace30a64181566f897a1882b36c291248d4aee34292baaadb1fccab6566b86160dc2b24c75521dd57b63f995ecab071d4cb245467861620540bf961b2b06519ab34c2fb24361c4cb245667823e056ab32c38d1785598e39a876ca9ff1ccc1d982fb2c9253fc3b656618c561892b2fc2cf2a221db4b2ec4a1289d491e9238368acb71d2c9569627139559661c79295248f491c41856579ac658363a8960cacab2c3c4298b06aa93198425e95492b89592639a82fb0eda54442509648a9ff0bec31b80bb243653fc4ce9653852e411ab28c6372b91593e92487a1114958b61f1867d2c59593614291beac970bec754564986920d1c933808f0aaa1dc2234c4690875591e18a837aac8b214c6a7564380a2013c0f95303a60626eab20c0a709b94aee2b592ba876b18e41da563f884e05e41ad963d850223bc9fd563b84aa2424b1ccdab067d58de4e48842ac6b05fc68f52b798c20f945ea4209937626d44d18957256d081e1038063041158ce11682b4ac630f5c60555158a9648924a4d515129158aeb158cc6a5af1f6c12a833e90d3456c43492d706d14c461469310ac1b1cbcb06562f8942155ab05c2912c1558b612a92c0ac57214c66446f58dea210ab14c7550ee1519ea338370ac4f205c147956189525582b12c27d04c9588e37f86fb1472) (q (ReplayFast.packedGroup 6 0x47a63f083a728aa2d3c9208d590e760a643269309139624c492788fd0f9a1b148b88f6705f610f468882cf0e5212b431691e8a92f5bdc92088191ab1515641095ab1d460facb8f52f58fe21fbc69e94551abd49061d3964f248233b497a95d0a48345d45a796411a963244b278d670fc25c84688872529ca312c3de868b05322bfc57d93c706fe47dc3d58c070c824c244e582510e6a0bec907924129ba0b3ca4b944eac833244b278d670fc25c84688872529ca312c3de868b095a193460393091396094449896a31aca18b439a92412c824cdab27d6f707da593ab7bd4e506ad4ff632093fd2ded5c86345874101764cdab8fd5d119d95c7641d8d64ae371d341e98842ae330a3c08b836918960e0c1c787d11d263592b8bc30b10221e3c92983692e2b301c1eb8c90ae270f7c60357118a9a51a2b87c7d102624cbc8b9570d80fe01f41ae565989665962795c8171e5548963a99224aa3b547442855b38e8256cab85c55b02fe1862795c64b117305fc25796f91216257496c878d0c3107660bf84af03b222e48fd915b0c321e3479557098ea250b2b05c8172c15138e271876aa3e31dac8f8876cae0f0d1c8e757058e6a1daa62cc3df07ca3162b81c7550a5d2b460b480f315a15c0695892cf13d256dc0809208adff0f741b656fd87ca301ab7dc28d06b1490617d92412ddd5be61489598adef191c69e557faafe1862b7ac3ed11495bce29990d113d15bc63f08842addf1cd447787709a3b347485f52df90261d2c254898d1216272c96f8368929325242dc56ed90260c2c51c91e0adbf0e64b6f56ebab8a352ab74c6471e995b9e3368f0cadcb11aca1656e38cc25b8625e86288ecb1d9438f56df87d60deab6ec3ef11495b6e1cc837aa6f755a492c499b8c8a4dec4cd56d9883a1dc2b6bd14b2d055b5617d96d38dbe1dca89bc7530fd244dab65c6370cb55b2624a8474ad8f12f43308620aa2f0ecc17d921aa6ef0becaff528f8b26064c2cc51378e5e1b7ca708da50d42495c3b551358e6a4a3a898c5f50ce144b697d800e8b0712842c151298cca4e62880c66d1e2543a62b29338a1930fbc53347bf8f7e4dda810c7cd0d45360e3e687ed0bea360a798c72f0966113c2a5863b09e5286e1f794e893f305ec0478495093e14c24e9c5630bea176a43dc2790d4b08948e7451592721452199c26b13f107ee04980c680371044204840f03fe0ffc88091150666006c07d81f8803706bc14286a5226203cc00d913502d2122c10288bf118239a48ca89d3204204bc18c887b02d20814460919503f60d7a4e9d31f03f71fdc2f8401b83fe545c142801b20424c7c2fe91be803705f489880f303fe545c0d78285006e059410288bd11823aec4e9801b03f6128c24a9137225a54a4139826f219243a419782bd04ed07eea9180da8037545c0d78ffd03f63cc450d84950b8e023c00d84709e6303240498f310605274e4618927117a3aec0be9131035e0a1427f89d31ffa14c406484950126023c01e8faa93a713fcb669129090a151a352c1ff2a2e06bc14287670ed244dcb6391350ff61a9443dc16f2d911a960ff95170d4a1264894887b0662408243dcde7212d1a9689b848f02d2023c0218041006600f489486a521923eac34789d304e603ac43d56c78ed244dc3b38285093e49ac8df8043008200cc01e902122521a948648fab02ca1a3c24489d304e603ac34c4333ad8e0cca798c2c31f550cce20483ff081e44542089101050a5b2c81081651e623cbc8a08319076e0ccc1ae96d120de04340958e69117e5b4c29b9096ada7038418156d182b2054c3f693d0aba357446b288551acd5b3e3df8832ad9b126c021804f01f649aab65c17506630cc41aa56c983fe07dab63c40902de41bc041841122020a14207911507fe0c0c15182c31f56500c84b56c584624322b61c43d0b293a0e1d58e828eeb0e443ba56c18966152c27956bf9eea1a0c31985bb21393b0676088fc935f26bc31c9146ad7b04ecb5dc7d106715ae694f839704625adea6089baa813156c32182f8a2db1c9c259854b259e1d54a0480a722d95ad621e96b3824a166ab58c97d29395abe548800328755a9e32188f8a68f10b467896872ba11f3e1db813b23025a9c3e78449268d5ab60868cf6ad5712b44c6563d85ee58f28d7c81d235d063604b818ca8eb039ca3a56838fbe5a0ab54c81d25755a4e1f595fcab771cccadd52e58e4e4b92268c04f09a14f2e11193ca935f18e41d5837f0f325a4c4d7517f8f3245fab53c73b076e04ec8c0824105a21f3c22480b10a7d2e4e39392e504622e4ab52c7330ed95a8e31e8838ad431b447b3563b861658ec652569d82fa0d728f1c29123c6329243ed29d10f95a6e172960ca5cf0fbc3328e9e88cf1cbc36884668d7724ec48644678fe61d44973876d0ed61aec18084670aad5a5e24f855692c30becb4b46fd92b625844d192530dfa0dba10ac7330ed608543b856598a9614ba73dc72b2cb1099673d8264ad331d4ca8855af8e6e56bab4bd21b0e2653fab34c3af2cd15a361d782fb04825a32b49c70910755a461d9823d271d4dce1f79372ad1b02ec164484d8fe20fbc426546787b2519a652c30b19494d2e086934aacb70a441b455f58c7257daadcc43308a14b868ad91fb25c1566e3aa8532a9ab04ec2278f6302fa1652a04c76f09e6) (ReplayFast.packedGroup 6 0x5ba430a8d3d0c82192c3f88f0d1a4d260631d95b692f72bfc57d966892f30a44b7f48718d0a1a0c37548238eee352c3dd800d198a0e341848aff15f60ecc4b08d110e52208c438924690471ddc6a5800d198a18ac64885650fc2301c96e874d24a6273c42186410c451dde6488c0705f61eec0068cc5071a4b744859253249e27044e78777104620c43168d108d270034662838d0f764b74485924f24a632443bb89c1106209441d9873505f61d4ca88876d09421b1447e8d5f0fde58346ac8693045a267405d8d11289e18b4b7547778e421ca468882fb2a2e1c4c3bb876d2292357a411c7e12d0a27a46934819a5ba301a3bbc7230e563564284c81917690ac66b3800d198a205c4c08979130649044bd87770ef21df441183691216494c8b082571ece2384927898d139e2ed411686c50da2210c1588d5f05ca1ab44f485091a4d260e6b3885519da0034662838f2d1a2ed24c0c74d180d25ee6b3885519da0034662968d176a1cac4bd9247061632424bdc62b29a91a8e4de825125c917661c793a2877325ec6b285d919da1a8c486800d198a0ee462594e7180d25ee2ec8ced001a3314486838912f2490c6484979801a3314438c291180d20be39287b90d7f18b441846539ab219f4b068d5e8bb32604486800d198a205c57f8afb180e0a44648830b12f20f5cb8c8bb50e6a0bec2ec8d670ea61db436288fd1abe1fbcb0696dd1ab22d3c0bf8d4b2dd6349ca7f874f0d7e34422ecc00d198a301c64883d7121a0c2cb8c8bb5194a0e0c4e6874d0fc2210c32085d91a9620bc69e96830ca6349c8748b4e905f0bec39a91630ad618a438e8711105d17663a689cd001a331464883d70fc2210c320890d06165c645da82fb0e6a240457f8afb2d0a19146938d3d0eaa303ca88876d27f6153c3628341011e4a8409e817d0bb2357a417c4b72cbd1afe33d8725095221fa351cbb5121a00346628b3b19210d663a7800d198a0a443f3830b095e156c40b867d08b209548f594bd12f61ec48fd915b06b25024652862b105e0e0cb8e446d8782587a1cfc3d7194a095452b82de826b04d4132c00d2e2a331209ac13529ae359209ac135001a3314625838d21b20e7c5da8277217e08c46ac925d114a1cbc3c8826487530c2496e838d0f7635ba1cfc2fb2c7d04d66488c0704aa593a006caff15f60ea45da9387001a48d49e38c07192204d46b383ed073e0dec6b2830d2dfa312cb928397247d04d61d48bb5246a301c1468c91270e1d3409a8d5f04aa11b4351830d06fe0dec38587132146272c8ea8a2505bd1a8e91a8c07192204d46af82550fc21d349c38c4b060e1a8c3cc837b2c82428a351cc9118960c1c60381351abe09543f093872c7248d46038c91026a357c12a93c704ce1d349c383a9176a272485190d91d260e5c6b2446d801a48d46038c91026a357c12a874d07522ed414693870d8a23f44c191ed10e2272416f90a305ca0dec213830d02f211ae144835a826b48d464887e1180e1d3440983a9176a0a349e38aff15f604d46ac867b0e4e11ac85189cb139209444c68dab094e11b462587d1061a57ac1bf8d3d0e261a8cb90942d0d7e1e7c00683eb169e48d46488141061a0dfc14f83a9176a356439393c7270e2bfc57d86c506821df4348843d08765c3c018517185060912351c00d08d60fac5a79235192211b4625830d15f62bfc3e895eb1a7a05043298c070e9a428c4e489471b561f849c384530b721e341a0446da46a301c3a6846b2146272c12889c907522ed409a8d590cf632443f0881315fe2bec18387bd25ca268c36297230f261fcc69e855b1a9618d4915446b826a20f491a93c715fe2bec1bd837d0f420c541868713053e50b40188c4b2dfa11b42358d651a7a349c32796c5135e19ba09ad23507522bfc57d813506f60c34b924135801a48d457f8afb07d65a6c62587d1061a57aca059235061a0dfc14f87130e162bec57f87d1278e1b4435191711d0e1e4c35f879f086600c409a8122ad37301c3a690a313965a6c39786d123aa23841d48bb5246a301c146938705be09343c987911d261a8c6b2822d0e560e5c1585725a78e0dec1be87990f420c543858713053e50aca16843300615c8e91a93c72e4309ec8e75235873a00328c2c313053a0e02851c00d07d62d3c64892ad230a349c329864d1a7a458c6a5400dae5a301c85183a9176a33b4174800d270e5c841f8837b21da0c34ab49234ae430d5c67683a52ba1428e1d48bb52e4633b2006d72d2e5e0dfc14f83a9176a33b460382e92e4e2d3cb958c4b2aae556c06b9721001a5c94851572187522ed41ca9720ae5b0e8cb9657338c765c02b98c107026e086ab97c30d2e5b312cb95c31906ad410e1549042ae531f4419c828124415c9eaab931aae4b3cdcaab955b209e06e47f6572387220e546259721874a359291fcd5f04ce48fab8fc28d05d22392b7ecd59285e4e1c1d48bb5189609241cb8231217d5b1618c938707522ed46ac82492d894e1e9c38c06adef1d1c8f55387a70e33b41e58c90ac9f49746af54978ab6268aa2acc0707c632429c3d24125fe359a920d6fd192147a62579386875349046ac91e91aca0ea48c4537d8ea64df28f4d4e5189632441839455169e2bfc57d83a72dee593c6b383e70fc2301ca4b8d5f04aa47a46a5941f0c824c24b20d6391391))) (q (ReplayFast.packedGroup 6 0x20e43728bb51ab21c9c1da83b906121ef408b82311216242412888f50d2a0c9421e81250f9231b21dcc1351a9606246b2863918960eec40243b587060e2c4024189826a352c31a818884cb1f74421418981322d3ca2a81351a960ee445d800d198a2bfc57d83b5096e12f46888d2704ca312c3e88189180e1304261853f076e1ca425e88170522031406f850925820934a78857329c600c4320861f03fe04c4091813d03b514266ef882d1b91099609a8d4b076a12f46938711094e1c2404c8b4f28aa0ee449d800d198a09945da828f022e242ca9a91d50c82301c062874f25261444172968884cb04d46a583b50e2202645a7945504ca3a2c69e8c91001a3314184945502821f9c1a088fb22b620621dac1352a72352a132cd6704ca208c6764189976a1cac0068cc5071e0a3c04c8b4f026a352c0c485650769062609a8d4b001a331457f8afb0ad6196c0c491fd0c4e349c320865d1a2213042618d670a7e0f84b5492df0cfa357a1dac1351a960034662828f169e2bfc57d91fd0c46189c68884bd0982130c69386770a7e46946488d5f249619f43a39514813304d46a58aff15f602643d883b51aca1eec3dc8c4b1ab218d49f08565239a04ec3e78e710c4e166c22691cb272606921dac0990f6204d46a586392bf1026609a8d4b076a312c04c87cb1ac9026630b8d67026a352c284865f1a7a1f7c3318d270e9606bc0068cc5102e2bf457c826519da301c1ef96831922271c185915b2cb617644158bb505f6026433d86528a13301c64886171ace003466283db026a352c7ba8d1115f62bfc1da8c4b23f21f4440e82910c16357c95d8d3d0c4a349c25496831396271c496915b1ab247841c191891aca09942ec850919d9189609a90e91a95182e6b3874d0fc2003466283db061604d46a58f751a22205c12a86251a7a182c69393390ab24d8a312c255001a331414887e107b604d46a595f51cc6458c6b284a71a4e1ca44364617826a352c0068cc50cca55248e18c911a4e301c6af830b0e9e1f9412a860b2a5634f2305c1351a960034662881708b252f42ac939c876b04d46a5800d198a0ed467683850c16359c3329715238632446038d5f0c1b1f94b1d460b826a352c0068cc5107a0f241328d650c7257d441c86251a7a2ed42ce8d26876b04d46a5800d198a0ed46b291cd1a7a18d4a9a97150c4a19946938d6710462ed42cec11706cb4574b414135826a5a1c6b243598c961852170c55b2b150ac605984fa826b04d4676826505622d3c64886791a7a1f9c2ad87431a221ccc17088250c5600346628389180e5c041488d272e2e0d6433d8d5f2d423562170c2b1169e04d467682650e8634440068cc507120ee443787530cf234f46b794090f761ee46938c4b1ab219b4259971113d24ac48b0920885630034662813519da0f1c0bf82650e8634441c48817077221bc9fe83650c56209441482b1176a0a3c900890b05c2349c2ce8789257e301a1b2c17f0712463c8c642b1801a331409a8ced02fe09943a18d11102e0ee4437862b105256dc69384af0c9618643c488b9180d099641095d0826b0034662826506ca312c09a8b4f180e0f743bb86931acd04d6132836518960ecc10981351ace1ddc1e09606826b0fbc09a4265976a0034662828f071e0ac4648830b04ca0da492989c10e863444395860b10624a7c3dc8c4b1ab218eca6a460b85621d0c688800d198a32441858265051e0e3c1b4890912161d4c3958817077221bc315882525ea0b8442496dd1a4e19046038b4f095e56640bf87890c310ac60068cc51ace5c4c158862d1a2220943158d670e560034662838f0c161764648460b801a3314147890b24a6273c1708d27095e1d2c217c77f2d090b8647082510e660034662828f1e6245b46ac42b19ace0034662838f077221bc15891e91a4e10bc37b84ad1a2227a41728c0707be2664485918f23aa190417080bf149d10be395838f051e185c30a877b0f1a210492342b1980e359c395800d198a0e3c14788170e9a0f7c1b3842f0efa1eec3dc965b1896356448582b1131a12b4688442f871e0f7c1b3874d0e560a3c40b8831248e26f44da8785131a452c306884286cf1e243bc87810f1635121b2c00d198a2bfc57d8afd15f225ec4268d11095a1ca431687431ace209c920842f06ce0d946488c070c1619ec3e78d588c171d343f0817f102e182a217c3b910de003466286170f1210bc603497b801a3314603897b1a2212b43a18a251ace35644968983937a20ba426c00d198a0e241c7838d19da2ed44bd8c4a8e870034662874307120e3c676884d17691d0e31684ad077221bc0068cc50e862d3c0bf89828e8718b4394800d198a1d0c41890a3136a35bc69e8a1b26e6301c6938d5f0cfa582a6b7c55b1add1d0e3168729095a00346628817077221bc3d8877b0ef21eec3dc8611189635643208a25176a0a3c3a18d3d2812349c3ad846d1922213c8e183ef1abe301cb8f8cec8e871a0c40d800d198a205c3f885630f5e301c1878c91194a242cacc898d1a4e1d0c3a495ed1abd428e394800d198a33b41c4862d106226d48bd8c07194a32426b7c3b910de003466294091a4e11b49908c90944b2bfc57d87ce909b28945a7862d077221bc52b8d272812213469e4a5787de587a512c4ad077221bc0068cc502fe5a8c6b2862d1307) (q (ReplayFast.packedGroup 6 0x109408291a329ee54fc43994610fee202c79a8f3d12223d0c2f7859f0b5638b40f18158a8c31a243418281048a1c34a488f450ed2518479c88732a2952469ec9491090604243bb8f34aa3b05b4a8e553d83c2077c79291891ba1547620e8d66aa2b11fc79a550981ca03ac6e88d9703d6026c07080d6a9ff11ec9ec848323d63cd2a71c1192905535e0ca8efea0bb1c54382905d26f1535699082a3015152e67058f34a93f042c729810f022a380c716803f290701446f153fd90a248d642087d6978b0f3c5e251898d0a1a2416e82671d8d3b5607280f11b8d3ade01f91889b6f1c3438292351fc21db262bc03f1bbd30be0dc8db696eb2dd460ec1b1036636ca5ecce23023237da5dfc3d907c62f625bace1b038a36ea596c30b16530a3c9234a7d9d7622f41014a199c4238fc3558e2e8faf29f49ce8c570f3a1c5c3d586830e0a1e543eb817d177e20d450c8ed51e424ff4142841906f23ccc594949906b6307475b833d16ea38fca4f805113ca0bd2594cbbf14fa4ff417d87ab0d061a249994a1998ae1c34382876d16522862530c7e50e920f5ca844a19850a1f5c0be835b0f562efc38b8a7d08320de417287950e0a20d462b870d0d061dac17d830100e2127c9339273165a28646178a6096530a145df87d702fa29f462b870d0f561a0c38286850f2a0d2caf8876b0602127c9338b2924e54ff63828c570e1a1db25dfca7d18ae2efa3ebc7950f3a315c4068a7d0e1a1c5c3d587050d0a2efc3b682e508320bec3eb538d811602341aa487790ee17c44a78e69025652e470a43bb8f561c143ca83bb27fa4e32a39d41d1e8d4fee9fd8e80a8bb13fc7365455850a1c543d487050f2a13e42cb8101237d4c7698e848f091a3d6298ed31d1ed1514e24184811ed150b6341868728b950767b086ab1d954ff60c98338a7f739ac3558e94a7b312242478f3ca73b1a143448266a54311cc79a52779e6a1a3c7534a7d98ae1c34382876d050a49dcb08939d14fa4a829cecc570f3a1e544068c90a543315c382870d0eda1e743b593a5021249ac0388c90a4ef1e743ca8a5906ad326e8c68e9498cb10342078e6e983b326c60e838d18c932ae2088e7c993f05bca938f369583079498d4a7d958229f45964c5798ae1a14344828904c6327c655834b28ca1eac34186851ac635746058c95189e09547618e9707ae08c46649249177132ae64f86850d120a24131927698e332ac1eb8c70993f1b1464f8c570d8a1c5c34187050f2a0d2c20c841328ca20d41658d5d192a313c6b48bb9060e1ef41cb8b92993f0fd438b8685228a327a93bccf11ac6302c64a83cb28a5327e6788c4f1ac6302c64f8c9498af1a14341828918961bac045835d18ae1c3438b87ab0e0a54443b882e508321f5e1bc800d1772358c6648c0b192a1f5c185828f0e9209541eb95069acb238c15a4a6194c235945534de7a54249dc2088ee31dd2379c6fb538789464d929b9c28918954d961438870a6c71c14386876aa6431a0c3448d6ea607365c26a8f3898af1c34382841f0ee12efe3868705083e1db25bacb75177e315a5bacb75185f0e5c1c78c2ea5831a0c342828925814bd608082c32ab54b7e6c78eff09a63c2a960c49d0dd54afe73f8d68a57736b471f94031cc94aa60838770a543360473782a91ccd4a4e07c931aa50b1eac38b837e904b475441252779c8a39241548d7ea4db09e471b524d810a022410d524182da359a91fceed1d620aa46d352358d0a1a2417f8262a467067c2c952018e1a1c143b84359895e0d628fcc4ed08a147b63418689008209fc93b8244a3d71a1434385c708e947a674b868f1d8d472e38687050ed92ca659286c71651470653e8ac0a31b51cc7335189831e378a6b8c7052b852efe6b88231177d45b63f186ae85631c5438282b0863f0c241c6831ea2931c143ca8195032e20ea851c08100f21e743d487ab0f461e540c98e06a0bb065c2794fe184fa38da745c79d0f521eac3d1879503c2381a6efc1330336378a15ec6830d120af46b7c27f0489359e0f0821a9acb0c243de828f046235e44fb831e9abf3ac43478f409ab31ea43ca8d4b8936165a69ece7d1b2e394c07581652d61349e00593d89a2313fc06e4ced9b8e07047374cc5a9063b52648d5d119e131b69a6800c989712844384c078e161c4c3b64bb582ca080a5a7c1052ab52c9e24f926c95ff1c0c82e4afd90ae21545934af9a60620c252dc5f51019289637386e9011d286e3819554933315aca0e4511897a14424bfc75500aa013c259923292f71d5c3f7959492771d5438485190ed524b636b959c91731cacb7d4873808254f2426c495286e171c016847090730c34b6f4825851a4932411c7a1238120667f080c8900b216400647cbaa961e843d6951c896312c430c47b1812656423c2c66903ed1dfe08c92a88eef01549b2474386160f0c3f382550df325fc0c446f7861a5b6a37ad23d2a060b8a372ca5b03111a560bd85948d27539c43994c68ca756148c846398c7606b2312c68904ce3b4a1cfc749073d187e4ab878905f1185e1ec92848c1706cc7fe45118eb614e21b8c6450ab61bd49708371138e1be44214509892611d21dcc3090f76491a1dac14121f506263f196f6826b1f4440e87150986569204cc81d2b4e18a2006c1351a9600346628099169e51540c48d650c72) (ReplayFast.packedGroup 6 0x39f405482a326420bbc75240c1822237444398d9701260044465939d1d8e051c02580c119ea00dc0b294d51d4a09ac43c88c1040a06cc7294873850a0404439841f05860c0a439c6890d062dac752939d1d8e00444658e691dfe0c74a0682a31ca6043c09581651cfa115e2128b4e82230044465939d1d8e051c734804f10e63a940888e7d02ca115c01e809b23e6042c46a8eff11db0c7409548d58e2a1c1416181a109e64de222bc037273a3b1c00888cb028e21cc752826b0182012c0888d9708ae3bfc20f88d5054634f246ac0fb2ab521ce142801119ea1a0c344824516d60a8c6cb949b1ca5044600888cb273a3b1c75281111b2e0bbe1778eff08af0ab4a0642ef9b2e0044465939d1d8e051c67a81991ca63d04981955e8223065482e81111dfd051e79c86830d1203d407480ef01e63b8c6e88d971cfa06545b5905d1dfe3a94088c2a32819030623d845680234e744538125006e3b1c02581111c5a057c4398c4b10ea004479c80ef11aa365a008c0111d8e0444716815f10e600dc02588a7189621d4070810d0e0a03040a38d9701da03ac0718ee31cfa37441428179084a2d3c027953f29764f6a060c0e1114e248c24f849309423cf479a8f45282a16ac35581af018211846888dd080233b1c0888e2d02be21cc01b804b114e312c43a80e1024a0bbc6cb88d500223ce246ac7ab0d061a2407a80f31dc639f41428b6b032a05e421291a280230bbc6cb88a70222312c7168ec711aa248c0a3849f0926128479e8f351e8a16ac9e186ab0022117a0a3c03d1d8e0444716815f10e600dc02588a7189621d408681250f3a1ea43d587a30d0a1e540a38f3d28d6382c79a938b282a0cf479293291dc6039c6e8804f013652aa0a3cec7022238b40af8873006e012c4538c4b10ea261c3ce87ab0f461a143ca817d168a3d140a3859f1c163cd435586010fee1b320a3c17d021a057c4cf8147035e0cf4792932911da3b8a625ce2d0d0a1a1c23d8457166e2d147a284831e6a11cc23a851d0a42167c7a18dd103a6267a5a2c2891016312a59bc47b0f3a1eac3d186850f2a2d1479e42ef9d8e0444716815f10e6012c01b879d0f561e8c3428795166e0bbc045817d02f23cf473e80eb10ea115c5a2c48128d652e259bc88f010e038443a845701fa041c6e88e7d037207ea22bc6830d0a462479c42ef9d8e0444716815f10e6043402588a7006e0bbc7718457166e3c9222bcc9f1ba203b443a847b114e1e743d587a30d0a1e54a8a81450b3e51847058f431e6a07c423f845708aa3ce42918b44993f03b444781fb03a2545479242ef822238b444782ef1ba2038c0fd81d126523c92177c1111c5a04340af88a7193e3c9499482ef028a07c4a308f42993f3b1c0888e2d114e2cde19e94af038e394a177c28508320d545b494e507e50446447816f02223c9459b82ef1dc632ac64f8d971bce37440f580d7004a054a64fc88f02223c9459b82ef1dc6327c23d808119560a140b7841906aa54fc0288ec70096235401b86830d122dac752821d04d609645128f450d563cd424a84931e7a3ce40b3955510e9379e44781111e4a2cdc1778ee3193e11ec0b784192a7e3b1c025803701c607ec0d781590bf23cf40b39584993f32ac142816f00a2327c04781af03c207ac01e8e7d1ba2365ca8481fa99571a14343808701f604240808dd11e72365c9a284ff0a0a4a82476c0f1292239f2177c1111e4a0bbc07080ed01e2039c6cb8e7d1ba2026c0f080d685df3b1c1368b3702223c940b7804b11da049401b8cab26be0bbc43a81651cfa0784a4842ef8fee0b940b7805108f653fc7a282891016327c04781e1008200f41778de705e14d7e0888f251d8e012c01b86830d0a4d7c43a847b29fe54347a2535f8e2e059473e81e108360fcc8a2835699573b1c1368b3711da01ec042808705ca4804178915f19552cde0888f2502de3b1c02580370d061a1459b8ee304da0b5c6e881eb02a6009406b808701c203e407e8e7d1e72059443a91898916525479e880b2a192cde0888f25050a10644ca8319166e4e943ce870d10912cde1fd81af2a7a39f47299509286904460b78ec70e2e1eac1e0811123120b546e88ee301f64d7ca9387d707ca0fa41ef9591083e0de44208b3703da3d0aac8c2850782556c1aa83a118b1549e3ce870d10954d7e1e083ff07960f4ca9f8a671929044676388ed02223b8c136935f1e7203d420382f0a6bf3b1c0888ee304da1c341e088ed0f3a212c20387d710823d0c9a18dd101ce0bc2088c3c10f3a1c34088825d90961f5a088c3c11d8e235445f87170f561a1434388411e864e94212841f1cfa3bfc1bc816510e604443b4935f04ba3d12088cf3901e604429d2c28502de3b1c0258987006e0d541ae93a51e725554a938f3d02ce122cac2c87310e9549e3fb945f10163cd47a294950d5609bc36653a582de0a141ae879d0ed24e940848dd32a4e170c0ab425d9e6a1aac12e83db198555563d586830d121e5407980ef1cfa365c5b591a0aa97128ca86487380ca09ac136826f1d4a3b8c7a282bd10e554560d794911cfa53de0d88e52a923106c10d54618b3e1a1434385a90b663cf4b648f34a65306bc20c93291ba203ec72981b1263639f2994c1af03724ca473e4911809609bc43a4873824a0a144a788bf1dfe1eac0888e7d02f2)))) (q (q (ReplayFast.packedGroup 6 0x3914611c31d16df308c61f838f16dd34863d486830d0e1e546a58450996f1c5434187050d0e13e422880791ab232c60998eb6987720b473a49638b8619c2211c715012e114c38680bf0a7614cc23f80e90846258c8a9945692c718ac3d486870d06131c3ca84510936165c03c804312c6377c0998eb71ce9258e31587a90e2a189c38b87ab0e0a1e541c1837f1076258c65b817f1a41258e3168cb102760e3461d44238c561ea438a862708a61c3405f853b0a6611fc07487170f56150449e8ebb26b60634211838306fe58d4659442381d2025c2a0893d1d76073449f8cf5015653ec4b18941113a1c5438680bf0a7614cc2118f351e7a39d46c78e271df203fc9204f3d8c561ea43ca8f3d1b0206442cb4f3d832a3a247c5819b1bdd3cd60d7862b0e2a1a0c38286870936114427c862f02fe3cd40ca8b751d223ce62e1940a9e6b1c5c3d5837f1965108e29d870d0e0a3cd42118e79082a1dc2211c70d0e0a108c3b84f359cea106c77c488d81d202fc38687150d0a39b476684ff0a6a15042e8893d16ea2232792caa31b513bfe425866e9dc71c3438293650ee13b1e3418687093247e273ecf6d1e9e16cc71c4e538fae1e743d486851cda17845514e039eba14147a94de79eca379c2d285a91c5d379e7a585b31c69044674a8e890f3a1e540884dd18a0e14347a34d97a6a202a259bc49523d5224e2d589e082232034068c7fb001900460088e0301a204442cf88931e7a37442e88f350902379c0cf8193033a394c77f8e7d1b2e05a459b949d110a38b68ca85e89bcf224c6f34dd191263b8a655c79d0f522bf602880550bb9224e44980531d8e01dc03c811101a2517c79a868515ee17d435588711e89224e08880d10b8638b46558f410022380c01f813b026617cc8f982b1112639f40c781911d6e365c9d68eff23522bf49818b9a9127044406885c31c5a167c72988931b2e03ac4f04893822203442e18e2d02c2167ca7b8cab0022380c01f813323e6394c08a81451156224c15885f328be3cd404d8dd126b64c9ca478f3882233c940088e03022205547168cab1c7a0344a2f8f35273a3b1c088870d0e2a1a14338905d009e14cc57b86ab168a3d1282ec0d128be3cd49ce8ec70022380c09d813323923d1435580111c0604440aa8e2d195600fc8f982b11e821c14342879510663d0e6a48d0f0c5a3582792c0111c0604440aa8ee39c5a32ac6f3c7a90f2a164a655c0111c06064c7298e7d29ee32aa088c0111c06044469ec16b2a6d04460088e031c5a394c0ba80d10022380c01f87170f5604440c7819103ce07a477f837f1e4a0d8c0998a971bc504460d780d10022380c01f87a90e2e1eac34486870f2a39f40b08cab0222066c77f837f1a7a379c79c82050266164c45e945f1d763cd49ad8dd11d4b013c95a4de782c203440088e030d0a4d6479a820513c223042d58f3d193e522c9ce880b29262744a948f449a7b0044701803f0d0a03cc07880e51e723b8c6e89359009e07c42918f3523063c949768f4506c63b1c3558cc2822306bc73e8cab1b2e06a469e80111c0604447718331883e0a141984d3da806365a655c161022a0044701819f033a3bfc6cb809501d62cdca4e8885110233d446688b1117e06141018385273a3b1ca4593131d49327e0bb952e989704648f94b4f8e0a510a068c715169e3d0c7a08e530c0a1ea431080111c061a0c344813b01a209247528d47188608c45d640d1969e1e543d485930022380c099813b1e82394c6258d970e2a1c1427d8f430c0a188401f871705464eb40c88e7d036e03ac99e8ae516923414a4f91f32606034424f945098973d0c5a78f411ca6181438a87a90c42004470187050f2a066c77f883b105a35325a7cf430022380c6258f3d033e064c0ce8e531dfe39f46cb81b702d22d3a284c6850d0e1422625c0110b0a380a5a7d47b166f0a8c57ec2ad05563a949908ee295770aa4499c09501da02a2465c725126521ce0788e50828f09d4a9440c195fa2aea008c873018239f40088cf51ca6051c6cb88cb1dc610940878e69166e04aa439c01119ea394c0a38d97119621cc7714b3780c6526c1518b4e919703b4088949a90e7030473e831928923a9418e8eff08420bbe0bc91408183394c0a38d970182004467a8165293a327c15181111dfe3b8c1428109083e0c0a0a3ce53021e0bbc06080111cd221cc73e816502560c64a248ea51196051c13882731dc61da47a248cb81821a14343847b00ce232c5a28f4529fe120c7168c4b1e6a22ac239889309fe1484a7d8dd09197040c01e8f3d27b22cdc2408f4502de3cd414491a685df012c177487390e63b8c46594d7193f043c0088e6902560c6418e94491d49232e0bc80c1020600f400888cb02ce057c79e8e2d093e46c48af8ec705023a940ca8eff054e5032439c0c1007a043c0088e69050a21cc095816702be3cf4716849f22bd21ce344868316d63a9418e94d6828f394c08780111cd239f40b2812b06325124752831d1dfe051c771841f25e9051e73e81651ca600dc07888791122051c6e88e2905ae0bbe9ce8ec6828f00dc73e816501e2394c01e80c1024a1ea43d586890d0e013c04d8031024629547a181b7082248a2060c0c124010446341868905460aa49978ea481830044465939d1d8e051c67a81111ba221cc6cb80930182) (q (ReplayFast.packedGroup 6 0x6948ca8ec71b02038c01a849900861a0c344858902763a2424080cf1c3616ac98a816304d217b412387f71cce21c41398e94819f04cc05f9482819702fc0088043019e032c740849104ba50b476386c884bb1a0c343849108a2131c3428e6d017e1c3438a8e850a6a517c744848b111a3902065c0110d061a1c2a184991d8e11442638a4d1b36038c049843111023aec065933f035e041c5c18e2f02da097410d841b1e4d2e0e9ea8e54949b1a0c343849908a224f634288a98a9639b2364c0550f3a1ea43d587a30f2a378c099859723d6381a2a1c0bf00221c3438a87a90d061a1434387950a86127422886c91cda2fcc45485348d9300442a180bf0e2a1c3429986830d0e127422887170f561a243ca8df317e646f465b8e0522e206548a48ea723423c141bf8c228a8702fc5f98423017e1c3438a87a90e2e1eac3418685187e14cc7ab8e051706065c69084c7017606548a486271caa3c141bf86c90a8634bc661838f17451b266968ba1071e32d22a1c037091a03a402386c90a86293449e815f02ce3aec7178f4b0a8a06bc0e689631ea52e0e05f8c3f1c0a1c543868533084603a402380430d061a1c6cd80931a9611446908079011a126c7a581670332378c72a9285021618f49b08b83113e0a8c44380a8987f1c3438a87a90d061a1434387951cda124429a84511153517c9cb4423817e1c3438a87a90d061a1434387951e8e39b42488ecd0a6a1144a2f85d1098e38c45f98e0925d2003c6cf889f110e10c2067c0bf0022108c61f8ef9019e22a45f9c18f032632da454cef9019e1c54229870d017e14cc34288a91e523b7c93694731d960b745f948a98e2a1c3405f85330d0a1a244548edf288e51cc3428ad5020a010c38c849b0f521e542cb81971d164c6a76fc70d0e0a1dba662c1e11e6d22a63868705083a1dba067c7a90d061a1c3ca8499285a041c22884c7019e10c499f8881035e3aec9a288a9198a165c0bd821b1dbe09763ce870d04b9331606786830d0e126422884c70862220475d9345267e1e743868cc504bb0f041f4825c998b05cc2c488a91d8e02fc0218edf026604ec6f1807719893b7e212841b1dbd33163ce8795101a0d7a454c0cf0d061a1c24c8451098e10c44408ebb268a4cfc0d78cf501c600d402380bf0d0a1a2416b88a904ce3312454cec7020e50b4241827510ea05744548125043610840d548a99d8e010c34286891e7a01446f1811911513cf676380431e7a16240998de300a63b3c0b18e209e7b1a1434488a984ce37d2067cec71b5a033c4548d8893cf057cb5648a981ce126476380431afe279c6be81c529f6224444e88a91e79279e6bf809701ce041c8af816d23620a046c38d8505ae087406593c3112b236c44a40cf9d8e36b424c80431afe025c79a80cf00c60324448889d11523cf46be80510e31033e763942d1b4e041c02180cf24da361c35582dd1b261074920841d1afe3cd404b80bf0f3a1ea43d587a30d0a1e546be8f451b5207a44f3925902e6381a7a2c6050b664d02067cec7017e010c6bf8f35012e033c448889d11523cf46be80511bc6042c08c81291af53cd608381cb038a364ca8e8d7c9df3114c77c80e301ce3cd476387691b113be63418687093a114426384531df2221444884311e6a3b1c3b48d891e82032c04b8d7e9e830b5c7f08d869e6b1a0c343849d08a202fc7a04ef98d061a1c24e8451098e114c05f870d0e2a3be40d7933f1e6a06bc454889d0f3a1c347638d7f1e7a35f40f081e310a2364c91a8da89e7b003c08a8d7b282a3d9277cc453017e3be404980971e8a3b1c6bf4ef9817e114c79e8ef90d061a1c24e8451098e032c44a888f11e233d40558f45020e3b1c6c4931b07fe0bc46db826d1b0d3d962c48da29e8b1a0c343849d08a23d0638687151e6b14cc6cf84f10e2a1c5c3d586830d121e548de9149032a063c8b88f349e7b1a0c343849d08a21c3438a87170f561a243ca87691be632dc8de9149032a063c2998b6b1e6b0dfc19c8f0b1c12308c7554ef98d061a1c24e84511fc23be476582d705ba3b9c7948287083a37cc792c7150e0a13e407f91bd06053be63b48f251fc23ae416c8ec3020e3be2792c10705ae0b743b48edf1df3106c98d4c3f8d061a1c7428499285a3b1c2288d81098e00d404980e301564cfc4428881035e3aec0658c3f1fc239ac16b87691cdd30fe44e89131d2a30fc74485891bde003c70d939d1d2a120c22993fb08c23ade2cf940a987f120c3d487950bc6165ca458e6704e64c543bf8e1a884700442118c3f1d1a16040888df38d061a1c24e8d678c76114261fc423187e00426acc38f106130fe38a84530e1a02fc29d853301d2011c021879d0e2e1eac34187050d121a1c61f8cb70b0206640c98635014a0dfc6a584510c7a01e4043808b011a1274851803102162e0c15182cf084a49646b381af02a2078c42887d71e4a024c054935128ad2e0e3d586830d0a1a2412293331706356475694f904c627426accc231e223c8413994f8970735ec6fd8df3055a2dbc5d3838d1705352e05f863b196d30fe38a87170f561a0c3448795032e45240ca818f06fe3c5c7088d21237a4cc434186890492308c75844238e2a114c38680bf0a7614cc00887170f561a0c344862b0846390465b9149032a063c1bf8e4d1bda34848de93330492) (ReplayFast.packedGroup 6 0x1a5c75682a9015e222447882f2918b09c413695dd1d2d1a5ea3686970552387c2058ea68d2f51b446284811c5e500c72a42ed819632c4008849d0e0a1a0c34384510e2a13e43b48d2d0f5248e4a328ba30f2a165c09c86851b4636246c2816904e20bb4a358d7d1d9a01246cd840b890230fa176c7691b1251946c28271019605a469680511a9635dc62b8f411b1e102c153820d0d2e0bb26a5c01101fa344614492309963004402193631d8e1ea43ca8597027204cc6588cb58d0e1a24028803102a6055c6f180d503da4042658c01126c612643d487950b2e48e4341868708a23b1c02187170d1232c405f8cb5049229246ef860e996b032c072868500221264a358ecd1a2232dca368ec7174632d46d68da31afa366c6c285ab04e650ea65ac0111d8e2e8c06580e50d061a1c24c8451098e10c44428ba110f132c69b187a90f2a165c09981392472032c0088ec709321a14a358ecd1a22352c0218683196a32c45248de2996b032c07580350d0a004424c946b1d9a51b4341868708a2131c76380430d12013c07e8031011e02441348cb49a97368c6be8d9b0b5635fc697c1b1022134b607880eb1b1132d665b8cb49a23514c7a5848f1ead32de0b481611c6932d69138875118633d410280ab1afa06c46bf4cb1974651b46f48ddb1b7e35dc6d98dd5091e05a413980eb187f16aca1d4c23809a012c7644bf3811a01dc2f64ba3807200d46c24ba184d238dc4e84aa381e652ca54ec5051539293638687152702035c0f8852e8c4b3da4a5b8f568bdb010c3d486830e0a1a1c3ca84510b2e12e409991f2882f38fc2418e2e82a3120c07689e68223045454840cf813603dc06b9381009e1a1c344804300621c3438a87a90f561a0c22884910a5e07b409140cb819600440678dbb02a23b1ca1681110b120692088c15102221264a1680fd009e1ea43ca8b450b2e0cce14491be82a3013c38a86830e0a1a1c9b1849d1dc605442288e330bfe160427c80f727b905463418687093a11442638ee30fee38cc742804f0e1a1c14744848b0ee203eca2a93dd09e205746c085f101de49f2068ca6d23e5033e00880430d0a033c24d80d102a20ccc2fa8ecd0c490cce0a88107093605ec9eb8333082e086a199ce330bd90bc62908e6c82a34d8c068c5810b12348424d870d0e2a1c143428b451dc60bc427c85f501fe3b34299852f0136079c06b40cf802205443d486830e0a1a1c3ca80cf093a114471980d1285a041c2cb81732582152c56993dc81a3127406840cf819e4d8a068c7150f521a0c38286870f2a11449cb863b01a1033e008849900861c3438280ce82a3010c386870502a212645518333019f033c02787190ed90cce0a887a9285a1e5455185970d0a13fc73683331baa1a146588cab15ee116456d43338932041c27f86830d0e11443d4942d0f2a165c0b98e330d0a39b43ce870d0e0a013c9ee8ba1066621245264ba1820e084c6884aa382a2126434284ff1cda010c5a28625820e1c34382876d24d61a1402780531baa37a46e186ab15ed17b633c87d7042631b20a8c4ff02a24d8c178c49b1dc61c142c085891a421c5427c80ff02f6010c3ce870d05e228944248f7500a2013c7298de482a31ea434186870f2a0544228936309a22fcc9cb4151893a4d8a068c18f09f1033e6f48dd301a2376a065c0110196054406743338f3a1c343d4821b03c607a48fe85ec82a3004405f815117e60cca2f6c5dd1dfd0cce34284ff1cda374470180bf0f521a0c34387950bda165c31d81990c6a065c22890a3010e022c04681e3043619d41ff84230666038c0748d9e88471e74386841d10950cce34486830e0a1c5c16782450d0a13fc73682630666141472b8ecb1dce3c2c6cf809704da0aac16b94048667011c6cd8f4b1c0a3b2475384231e0a00d42458167063a0ab419945ed8d0a13fc7368dd105e2380a2a1cf610a0a3d5a178c7a90e0a1a0c343849b08a21c542c084f90f56189c2f6812301fe05ec021879d0e1a1a2425c803100ee0bc42a1821b2db222922a1c17b03d219acaa742f18d061a1433786750bea084c3758f250ee50546008942d0a8638f43d4942d0f2a165c0a8849909fe05ec3428e6d0f3a0bc43208e530bc24e6430042f18f5250b43ca859702a213fc76386851cda0bc43128aa303552e0e1ed87d6954701dc34186891546091c1db824495471ea43ca8597020e05ec10d805300ee13fc5a289d1154607a41ae85f514ce19ba551c0471c761b247a98e131ee2038c24189e6949b31b43eb46258f521e542cb84178e1a1c145a284250ed90bc63d48795017e010c3ce87ab0f46381a0a8c499020e3b1ca16804322be09a4028817b0d061a1c22884c70d0a13fc73680bf00861e7438687150f52189c6f185ed0d92038c2188889110223c475d88b1149a054410d81ab07fe499c20b88512ba63bc431282f0949b038c04984ff0bda02fc0288de3021605ec30093990fae05640d78e8b03f6258c7308f2f07be0612312c6851de20b5c312496389fe2a8a364cd9b0a1a36a22f6c1e312c5150e0088ec7017e010ca7180110b121a1427f8e6d0a86379c3d4879d0bba02fc56d8cb08a8716243428e6d0f521e742ee942d0e1a1c54313866f0ce209760f4884a819f1a1427f8e6d1d02141474286830d0e126422884c71d8e36042188885285a))) (q (q (ReplayFast.packedGroup 6 0x1c142c08d210e2a13e43b48e150212131c02196cd24d636bc028804500aa10c46f58e05110a05849c840078022000c05780cb000e03ac07296cd1aed001e0088003000e032c0b28cf5117e083410281af04c616042c48d21098e222c4b2862f0c0618c43ce870d0016215442c87d7001a44c4424400b8022000c38285810b12348438a80af0a9613e2003c7050022000c2c085891a421c5405784f90d0a13c419780071152366a003c4f1065e0bb406581650022000c24d87050b0216246908715015e13e43b484c7019e10c40558007001633dc2f6955d082e47ac72a44178d0a105c1788db28bdb000c00886850bda0bc472a45ed9baa517c6f244f18022000c38285810b12348438a80af09f21da426380cb1b5a033c732432f809a032c0b287050022000c2c085891a421c5405784f90212131c24d804309060bb44f38cf7001602ac6be805124d50bb63828011000616042c48d210e2a02bc27c81090936010c13782ed2a9a361a176c01100061c142c085891a421c5405784f90ed2131c06592d505464c8493689d084c7004400187050b0216246908715015e13e43b484c7019638446d38f6f04c605940758f4f009a120c17680ab25aa002c151926d19ee4c844e842ed8022000c2c087050b12348438a80af09f21da47b782631e9e120c0658da701d638440b28037110a33d444e9529117e24440078205041a0cbc71c42638022000c2c080af1b4e1c142c48d210e2a13e4263849b0d0a39b4178945f23d613fc6f08f6d1c72074c99f40cf81d6541497d955e815f00447638003019602bcb668aa2815f004476380030b02162469084c7019607fc0578e091bda033c6d781b304c6225c75d8945117a08140358541111a14147024263819606cc00880030b121a14176854528ba3812067c0112d9a000a057c1010022032c02180af009e026c8f9810b277652a2057c10100223b1c001849b008649ac065816500a2015405780cf021a52a460e8c2e819f004400185810b12348426380cb1c5e36cc70b847f0bd902be0658aa31bae38c40dc94ac800b120c9134003802202bc6f986850d12000c13480051ed209bc1318ece800b000c067800488c31a0c344948916d62742002c00308c209bc00280cb09e2000c1348e368bd745bca5744f189e209a434186891b0e274471082450546500c72344f180d2019413486830d124e746fa8d8713a251241228319054652249b488bf040a0834197c3ff273a274415e8ebf08023b0c0d782690e2e1eac3428689288e26544e8832f06fe0fca230c005000601a40328269002202bca16931d01961a0c3448e15174251241228319054611846d69369117e253c102820d035e0ffc95d940b2632167c3fb85ee88c3000c067cba10d061a245b5939d2911002645e8204800b00442c780ae80070044057858f0006383406594a7118a0bcc00880af285a3d64079931d11e2396a001c011015e50b498e88c512d2032c00284c7019e000c17981690d2e2222001c0af002250b498e88c5000a131c06786830d0e1144046858f05e625a406581690d0a068431e9285001237ec230800316022a4c5768af3071a1b1c9ce887688c30bcc0b49281287632643fb948707fe4c62004c169006e23c400489e725020ffc70b87f72631033e008858f285a032c55180cf2919001600880af285a23140658685000a03cc078948d1dce13c493694731a1d00160578011285a4c744b488c5000a0bcc065816908c217ac34b894110ea01bc67a89452abe50b42a48e568bd7032c0b480110d0a163c27885eb1c0a23048ca88790bd21164564494185e6032c0b4869700de25144a045eb89fe0044a1680cb0b1e382470285051b5e17ac99d4461815e0044a16931d118a0bcc0658169006e01bc4a2854908c12506008942d0a92367a449cd2701551a5e01b8039006a224c6bd42f3a73a308a002c0cb02d20044a16800505e611842a08941232a3ad2230c0cb02d20044a168f47009a395c478858f1c110bce008942d01961eac34186890f2a03cc0788aa3291a3d1c773869709e22dac0d08e091d560ce4785831d187100160b485e9129a248400280f301e23d1c773846124da5072002c5e912a60bcc0028f46918b004446280ae92d3032c0b48011015e50b434186850d0e3d8407989691cda124476684ff08a2167c26382f292d33d5c02680cb002202bca168f6101e605a498e858f1c2a00dc43a8e692a0a3992478c10f19ed231634186870922359a449d48b1b09222691389531d691a5e2cf85ab0b4a38c47ae81ed02a917b60d98a9c8817014462542f38916150493d85e885db06cc9ad40af8196004402187a90d061a1c3ca8cb1093a11442cb92390272131ca3280af1d8e02e45f985ed10e2469c028804f008a014c3fb8cb715460bb47ac8ead1e96376c767847f007214144b442ed93b2395c7a388931c6102be65887a90d0e0044341923928ca1e542cb81330272127422880cb0e2a1c1427c8ba30ed234b40578ee91d3205a47f082ed04d63ae2176c49d0ed23ba402186851fc232d475c946b1c46012c766840b1dc902be6588011093a1c14341868708a21c5427c87a90f2a165c0998139008632d4008804319621274341868708a21ea43ca8597027248e4a3287050e2a13e446282ed01961da46968ba3098e1a14a358cb71d9a) (ReplayFast.packedGroup 6 0x446bf800701ca35dc9368d87291a1da46d682331b361aac07080030f3a1c3438b87ab0d061a1405782bd1b0a1a3c009814700af364c1c081b519862d540f688511706325a009c01101d6001c0728d7724da361c6c2821d000652343b48dad0d1e35ec08782331b361aac215805700ce00ec3418685004a02440a18d93036a004c4318b55125622dc0f6943908be061c3218da8828707ac79b40af83fe068a008c00701e60384001843d0d061a2401e8b6b00222a8c46a8eab01363c2c72b80af0816051c7048f29063a10040da8126815f03cc0088e31000e000c344868316d63aac11a868f1ec22a8c027803d013647cc21e88d51e1603843d487ab1cae048c0d8814312a222f413180af1e51098e143809b007a1e743d486850d0e035c52681f12aea469c0bb85da828703cc00880030d12001c3418b6b1d5608d43478f611546013c01e809b23e6042c9368ecb00c603843428687028a050c2cf833d2aea2934794423581e61a24003868316d600447558aa324da3b2c027803d013647cc0858003087a235478580630e2e1eac1318f2906f208d446488cf113e0bc4718840b11da3822178c06301c20cf49de4235843a019407086830f2a534c11a82a3072e0e2c05e873d1999098e003828501e61a243418b6b00223aac551926d1d960874027803d013647cc085806300ca03843d487ab028e10645b480d7149a38c409182a3035e07c48df82351eba12544648f5912a216a40a240118d12001c342944701ca00441788ddb04c6375400180070ed237a4344868316d636fc347879d0d0a1e546e186ab065e20346b5432f8ed21fec6f442f181ca00441318dd50006001c3b48de90d121a0c5b58dbf0d1e00f40708685093e0bb46e186ab162649aa176c05324d5002e03180670015098e00380e100aa142424980cb0a3a098c07080070006142424980cb0a3a0bb421e87a90f2a47ac0ce859885db0154001843d0f521e5413191eb0b25098e01e879d0f5249ac2ed42338a42032a08ec003087a49dc35591e8819f1f8418583708023026c070801101b5032e34286871db90046008804f007a026c8f9810b000e1da4344868316d603843ce870d09fe148c29080cb019e38fc0a38851246a3cca067c689000e1a0c5b5809b002213fc291852101c2033c93680030f3a1c3438b87ab0d0a391c7228e171caa50e410e81470d5624a442883811c9e330c46d87d707be4f0a067c689000e1a0c5b587690136013c01e91f30216004427f85230a42032c3d587950f3a1ea404c926d01c20474067814783d6035a08ec0030f521eac34186850246387c50c819d0d1e51fc6a840cf8d12001c3418b6b0ed2026c027803d23e6042c00884ff0a46148406587ab0f2a1e743d480990e1a1c5c42883810fae033c4208f26819f013c01e809b23e6042c003926d0d121a0c5b58057019e210476140cf800610ac34286ab2872330c49180cf1d420f7c1ed8bce819f000c01d86830d0a0874347885f03063542065c7ab0f2a1e743d48099000e49b402b80e1000600ec38b86830d0a3b4c7598e611c763d4c7b8821d277610ac34786ab28722d546a8892303d6217c1c081831995004600881af036206f499d85231cc10046003809b009e00f48f987a90f5604f4091819b0d121a0c5b5810b033a0044936806300ce038400180db09fe148c29080cb1da63b2421585b30017002c0a240cb8f521eac09e81230216001c07080cb28e2379c14293708197001c0338065115a229c455895111a222cc49288bd0196033c7a98ea71e0a181410e8207023a0e1c1c28232819f000c215845b287216cc3b48f708197000c73095411ca902be20082068023038472f81b101b604f40318067000613fc29185211cfa3d3c0a2842b001722ac492845a800f03c407987a90f563b546968ee7009e026c01e91f3000e04f40058eed033a048a005c0f11daa34b40798ee7000e002c027803d013647cc08580631c92004427f85230a423bc477286050b66195c0a240119a5a3b54070937e801706bc0de933b0a463bc2003c04f007a026c8f98003087a1ea43ca8bd91c46049452a8e491de206dca828e69117e081c2cd81ff0342319476c40038196002c0b28037000e004400185810b12348426380af1d8e34b413182f105da22fc46080cf1b12051c6cd42ed8196004400185890b0202bc76380071a5a002c0b28d21098e08140d782ed1cd2033c094800f02163cdc6be42ed8196002c0b28011015e3b1c0038d2d040a08349ce841105d90bc60578011000616042c4893d1a410bb613180cb000e00440578ec71a5a002c0b28037000607fc3428eb91222120c772945f05e233b477842638196004400185890b0202bc76380071a5a002c0b28d21098e2d146d68ef5019e22fc72840cf99ea39a444940af800e4802005c01100061a140058ecd0bea4b0400880030d0a002c2c085891cda001c690870d0e0a577a005c011000616042c48d21098e032c0038df701e238140058e0908fe15244a288c70e0a1c5427c80af040e37b40d981b51b5e37fc07b809b149902be00880030b12032c00384111bed002e00880030b123b1c065858103fe0692003c011000616042c48d210936010c38a8705015e13e40848769000e3854005826f2a9a37d2005c0cb015e00440018589000e35ec07580350936)) (q (ReplayFast.packedGroup 6 0x63c73780e71b7604cc00840578026002c01e800700c60384001843d0f521eac34186890246004402b8def1b76043407480e71d0a39bc24f8b6b0ed20bb47338c9b1cd6050c0d08e75063a04ac45094d28287000c21e87a90f2a166a02bc7a90016000c21e8795032e166a009c003087a1ea43ca8598802300f434486871d49002e0038003087a1ea43ca800b01da0044009928f1cdd004e009801100ae14240038003087a1a0c342876924da050c70d8e891d2a4fec74085ab1a86463415e948b0345050e3b48179084a374ca9f40d1883a496202bc79d0f52015c2ee40138022002c07680e301de001c0708e851bae3b9c9368ecb1eb238c43ce870d0f521c5c3d58179084a2b0410d8f2903ce0cf47ae85db10a20e042d48c6718ba0f243eb4011801603b407180ef000e03843d580111d0a375c773817b009e004c0688495050a109493591bf043601048d1920b076e0d52068c0130016038c07780111bae001c742817b01da3b9c38687150a5e079c032c42524b1004e008800b01de03b477380e31bae49b476580071d0a05ec71880e10f3a1c343d487ab0d0a1e5400984a3092a51cc2128ac104363ca40f38099067a3d742f08849186e321a009c04f00ca49aa008c0e1000610f438a849f0022004ca8d863b2995019600a80da8027000c009800b01da038c6e382331dca10ac711806709fe148c77885b308b653b449184d71cd23bb400785851bed004e008849f0016038c0708769002601541198de902f603840018683050a49ac0208dbf0d1e49a2009c06524da1da424f80131bd237543558dc280cb1da424f817b0d0a004c6f48af700061a0c342926b23da2c443478dbe802705ec21282850e0a013c93591ed24420d541dd80708023127c00580ed01c6001c0708003087a1a0c3428dbb1cde013c119876924da4fec935804119362c42005c00b1b36001c6c080110026517c0f38d7701d2367c2848057892651aa009c011035e002c6cd80551afa001c6c080e100061e7438687150f521a14344868700ae167c2ed8013092a35ec239899f115a23440688d770a6a039c6c487691b5a0194745841d288e01fc0208d871b0a4c2c151830280cb36a43ce870d00c903466d480071b021e7438681e500cb4ff46c940579b521e7438687150f561e8c34286870f2a142423c8e0b0a6a023424a81e51c6e368c6c98d870b520cf463f40138d0a002c6cd86870f3a1ea42ed849508e6004402a803f0e2e04cc06840118016366c02a8d7d000e36040318003087a1ea434286870f2a004401f81931b4e35fc2c9813328be12548f98da908ea024430281c92d1500460058d9b0d0a1a1c0088da90026142402b84788027002c6cd80111b5235ec0098d7c80af14ac6cf80e91aed004e2cf810d00c6003c44c8951028a35fc07081c51aee14ac06e40118016366c6be80630022167c6bd810d001e22644a88145039235fa008c003087a1e743d487ab0f461a143ca8e0b092a1662005cd7d0f3a1ea422980111af6043400986410bc2002c2d98d7f03922d1a005c5b30c82000c2158453000e36043ce870d0f521eac3ca81af00161b246bb81e510a202644b187d6802700440038d811b52015c6bb81e700ca367c07a8d890026000c21e87a90f2a05ec2cc4013800e3604070801280cb36a40038d8100ae35dc0f380e129dd015e0088d7b000610ac6be806701d2039c6cf8d890ed236b402b806502861a3c6c282bd0355050e0018443123e228c0074065800e36040748d9f01ce36246bd8063033235fc6c78f3526960c6418e94991b09015e0748d9f01ce36243b48dad000e36046bd810d000610ac0318067087a1ea43ca85b10b3618ac6bf8f35012e003c9e28899113e22c448e818708861a346dc40119afa019c03280e1000610f438a803f0022167c2d985ab1b52368c02b8d7701d2039c6cf8d89093e327c3b482ed0fee36b42c28d870d56532c27f943923b21b3202bc59f000e36040b980e10e2a1ea40a181e71b3e064c10d80f50c4e362421186728023000c2158d7d0022367c6bf811500ae36a428181c90015015e0748d7701ea36240038d8102e603840f38013884a086a008c0071b0200fc001842b1afa018c03380111aee039c6c487691b5a35fc08a8f35028a22ac457892512aa117c3558d8700a609e46f184ab0bd2368a008c0071b02000c2158d7d01c235fc08a8011001613fc0c98003087a1c543d487050f2a13eca8d8592802335fc0d781c929de36a2003c06701c2000c07580e5000e0044a468d770ed249b46d68d870466366c21586ab002635f46bf81150362015c0a1845f275e51c20a1c2331b36000c21e87150b6616ac6d48da30a46127c2c294ca80af004407580131afa019ca4680e51aee001c9368d870ed236b41198d9b0d5635fc0d88057000610ac02780e11af6050c2d58da3093e49aa0a1d3eb133d015e00186830d0a01040a18b1080270044075800701ca35dc9368d87291a1da46d682331b361aac02780030f3a1ea438b87ab0d061a146bf8013007e05ac02b8d8f06fe330c1b18d9303d64f249a185d71b522c9c0db827f16aa050e3478d8480af0044075800701ca35dc9368d87291a1da46d682331b361aac00186830d0a0af46c2868f00ae07ac20a8b55040233ca02bcd7f0f3a1c3438b87ab0d061a1402b401381d6) (ReplayFast.packedGroup 6 0x1c0695889e9050e152c399875509664b3c2798101087a000c8f783028ba705bc0a981590ba64f4200cc733111a2adc342822f1b2a505c00c887b2376508236dc6db1b151b6615589328b0700542c145d78362051226dc42b08fa110a266c1c1040912ae01a80e310cd09862b187ed04c1100e35684030a1d11e600a879f101a0a248e843ad8f86165a19cc2d905ae439a170cfef1fd60b547fd42b38fda1f0c52d425f84621ef44dd88f5063d08766368c90818305bcb6887d106a902064ca93190fa25b4203fc039260101f63e88311067101c60b18144808700549354041802a495a01fc72f0dbe1f0201ec01500a2203a019c28f0566329200cc7330ea2154c36c876a802f00d407594b0802b006400a87d1002e0c141d795f0802f006400b80330f721c8c33d88110182087401f803d1512287414880411062491c4dd83c107ba276c97388a50cf229d43e9949714e10106060803d1512087400b8383071e010c4f8403d81822c2c01f821d002e00cc3dc8723007a0e3c147924707ae28ca01ec03f043a006400b80330f721c8c00a803d008201c441889b522f632941d689ea80e30e0c5028043802a1f44af887a1003200f402084cd0832212c381871305a100fe315803f002a1f44255401980322aba01fc019155e0d2c00a4019802a01040218019007e28dc39793b0807f006423c8a3d002e1ee433d8a1d00fa288404083ff14ce01c49cc83f30e6a19ac33289eb145a0b845184019843a006439a8071007d006612f808107fe01f400c807f08f228445339399239e27c41f9866b0cda175c4ff874313f911e642c801684bf087400b82e9072a006403f91cf007e2adc380421d80fa2a52040c0c1148a087450b82e90101087600a808105ca0edcab84081802e01f40608aa5071229141ff801900fe473cb868a89073e2adc591407d802a1f446224071843a01c203dc7bb071a59b201fc01710b22bea00bc21d1605005600a807d1b7900564498a53002a1f0c10e807107060e7426d8b0300fe00648e78ab70e661c8402183f7007e28cc10e8dc5051a01ec53d8a7f002e29aa03dcac5051a08746e2808109921d24661807b15d1020654c8ae700f70f5c31683b8807f1cd4502403388f22bba00ac89314a608740388703007a01044ce80c1002a00cc5958a13281e0e2c5504033818221e41cb89f3281e285a00ac21d00e21ccc02183f7007a01044ce801900fe473c55b8015150a28744f88a7b14d629fc408828d002f1d24264401580fe00648e78ab700860fdc01e8041133a087400a8a4114262c5458f82550f490056183807f0032473c55b821d00e21c0c02183f7007a01044ce80c11022005450b89eb0bae282ca07825504be42cc34790da802b01fc00c91cf043a01c4381804307ee030403e807b007a0104040801524e621dc51b940f04aa2a647cd90b305520e7a00ac07f0032473c55b80c1008208c48598015148a09545914015808201fc00c91cf046242cc025803d1f2a010c860803f200e1eec18383ff00fa01ec0198017002a1fa453396dd01ae054c7f2904101c6106c0af8b93213e12241378c98912701f403f835a843b18f41d5821c8e0329dc57a839f85220e7a2d8c7bd25a10ef61f98a6687571cc431e96ce843b1f2425540c1818208742d8885715de28cc0068731282658441de83ab14a628143498a94846b1c9c11a45b18b6203060608b028b633b6c55744e3877a504a266c3b32ae1132e3e891728467138c8f840c181822084119834b1b3903062d884790182132c51940c1904200f4020873500e203041d9899c8997294c502874d10260a3457784c9872e1ca433d8231099a455c264929f137a2384265898c8993132426b8d650e0113361cb872912de25dc4b5895f11c626ec15a84cd253d132e26582b4911b1d4449645b18b62208403887331589030642980c091130f7c96e487986962dca43bc04307ee2adc58840c1904203021d6c3ad13392146183845a8e7b1fac36b8a588d930f6c1c78b2c8d2f4a7c44d91568d1b1ee447c44db807e010c26d4657849a2ada309c7eb0bdb1b5c40645d7956e28322d8c821046514263f096ec89f3191447c44f1851e0e1c1b444ab80fa00fc02180810b2a4fa42cd44798082010c3e6872f0d4d116e33d928a8847156c8be85b6883b0aac85e4417839a071481e44159fbe07247dc440189a610c21ddc7ad0b310d8e83e930520710cbe0bf94410c250bc60a093f285db3e0c154900a857b1cac594427f8126038c6cb81fa84c71f0c40642358cf6257c46e8d78846700344298b02843b1f1cad74201892256e20a3c1cb297d04ae2bc858b0f5d032e32e8f7480231f94b3c400b800e000c21e87a90f2a002c0088e1b032e063c2cd40578a3a032a008c00b000e0384001843d0e2a1c5c3d586830e0a1a243ca8057031e06740cd8e411d1a20ec73a837f02562dac0088e8509e603a42678dbb187632bc68b83631936098c73c4011800e002c02b818f0d121a0c0958b6b1c82066c73a87050f2a067441d8e8d000610f43b48c9b002236ec5ba8097028e20b434186850d1235b4a2393fa828f001c0318509019614742cf93551d210046344868316d6000c21e818f0ed2326c3d5871703360dfc73a87050f2a067441d868524da004411993fb0262330c628838d1ad904ae0058057000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35725aac0110c7a35a2214c011161e10a4678839d14a910a600886351a9e18ec68a8b0f14b618f46b48c950bda0b6c2bd87ad0c560ffc5aa87d5137626d447a8dab12ae5024b748d2b16a6451452a92150702313c0d08bb907821eec1838a6d0b622a049968a0d1aba0934116842896ab0e4c1ca8c4f135753945dc47d59ad2276c6ae83f72ba117b600885631a810cee243844285b700442b182db1a810c6e1eb807a85b71f6400687e3002215d43cf87970bda358a008cb5505b61f5431a863d19fa15d42b1879f0ab21e5c006880d0d8a0c6c62087bb0dae31fc69d830700222fda18dc5750f3e1e5c3ea800d0c6a18f431d85590af60b6c5aa880d0d8a33f419d87bb06361b5c6418d49060e00445fd431b85b618d431d85590af615d431e8cfd16aa1f5400687970f3e203419d87bb0d8a0c6c36b8c771a1e0c1c0088bea8637191416d86350c7615642bd85750c7a33f45aa87d5001a1e5c3cf880d06761eec3ef86c50e5213e47a68383071a25744ad825106360fdc6608af114a90c6e18d845a86771f7c3628c43187219141fb86d71e9a30646238c4912ba256c43787b90e8a560492789cd10860cec4d54b5596aa1f54006834b05b618d431e8cfd0aea15ec3cf85590f2e18ec42a880d19c6335c63586c50dae19141fb8ceb1e9a49c44ae895b10de1ee49279581139a26ac19d826496ab1f54006834b05b6158c42a8cde85b71f5431a863d19fa15d42b1879f0ab21e5c31d82da90ff0e8c52a47c78612116a16dc62b001a34fc6a68d13165a12b43e3895d10de493c40686c5139a369436b8c2d1ab63584392874504ca45b443f82db18111f5631a863d19fa15ec2b187ad0ab21e5c31d862b0faa214c69f8b2d269a353468987c7095a21bc4e68b731a521d2c8bc83c116aa2edc9248cc7162a30225b9c9cd095a2c1c9a687d50f2e1d545ba8551289a210c1e08b83176e2d563968b7316aa35846ad8b898da2580a5c1c7352c0e0bec3b682170b052dd6a888bb70e5a2dcc6b093a91ab651345aac67b16a92dce33e874516ab21fc1468c08965b19146a647c79a9a3d2468944bf897e165a353c5f5001910a6214822b0e160dd435387c7077d10a614b8428965707bc3bf4b29850a0a041644b2786fe4f1c3d5831515252c8e01b816501e2219a068c1e901a12c7e08a85a90bad033628380cc929f038cac781fa8fff1e8440e894f1ece1ffc84e4b1587be4c1a588c7e10fda17d42b182b30d8a0d0409e8c0c96171fac36e89e496071e341b54b01ad42119a2dac7eb111a1b5c229880d0bc616d2132c74504c92beeac9888e95eb1544a34409d813a02f2577c6b723312bb6259942301f63b342994ae98e5e1dc2573c8152d552b4605d957323792b261f68a66958b086410b8a2495831b7c3b546f18de21842557c28106a923c61d188f0954b0c1c9514aa38f7613e20c4c3e503112a86b0b915693331d6c1f8961c92fb0c944fb82b4926719044cc47cb85b21f2a040c16f08360784040450f81da09b44be893288171f8c22c87470c8612bc2ad8f070a1d005600a840a953b0054b924a25802a289209ac01502692a6600a93888eef00543bb4a95802a44da4fcc01513f126be00a89ae8f9f00543e74a93802a4b0a4b0c01512c12a2600a9668950b0054ac14a7f802a507a2b9c0150ae529ee00a915e94ef0054931453f802a14fa53ac015233d29c600a918294d70054a084a5d802a4f8a52dc01523b9295600a91d694a700548fb4a4d802a518a522c01522ed290600a92bc947b00546f84a37802a45fa519c0151c0128c600a8e06945b00546f142f5802a0bd238cc0150e31288600a9146943b00546ee4a19802a499a50bc0151c31284e00a922a9423005490144b5802a12d2506c0152419282e00a91f2940b005452e49ff802a46c2018c0150061023e00a808e93fb00548c349f3802a1cd49f149f180ea086a0c4c255031127ae15582a71ee5279e3a983fa91e34a1447849db8f723cb24cdc81b2bf525de00a87a7062a0c4c14c92c2831306248fa968292d319ec3de83071341258e00a849f24a9257e2458ad08d931cac36444c99022132203dc30900f50ee61c683b89173204445c43718fbe0dc2411c7ad104507661ee81d892ab1f7c4cd494f8f9a5afa4a0c8152df124f63dd96b8863f1eec18f492d8e563562495c0f9158124a625997108b6f191c2db460d87ae1832462c38b118913f60af84fc923b05e403247cb81ca38a2258c561096115b61f887ca88d315b423445118cc214420fdc0e303f523c63e890f090ef158c43b48ed8fa24daa471c2fb0736537246ec8172a0121b63ee886c8413205410445df8746177a46ac7e527e12346408922e919f1ef45c948c787d259ca462c7bd28ed22de384931691672054acc48ad8f6e4fe2455c7b725c522a63cb93f690d71f8443548a1802a128c1438b88913b50fc79184cc8d371f4434d489b8e761f342278257045a08f419296b3016b00542278569241a12d405a84fa912f06cc7e148938ac617d41d6487b8e061c24299487987a6316243bc05500a217d4407c7ed0bb91f060df81bb1f891e9624e844f0dd517ee95889e90a961ccc25987550d0e1a140019575087a14ccadd94232941176e00a92b113d20a1c2a587550966293c29790ef01f6125c8d387a90f3a21c42fd816f0bb5) (q (ReplayFast.packedGroup 6 0x395e8218f8c9cab06f40e08fc29ca733c466d864919c539460f985c303f1393e33485309c9319cc33b84bd2a71307660e8bb89c8f1f349ef44d589aa44f47d984d3227537ae69c93231ab91b5610086d51d99135626a8faf099e3ec226ac4d509ae44e211fc23f1bd508a6a92831704520b2a5bacb752a71391665e862d198d384e7228e13036e06f48174e45a0fe40ec0e490b09c830e3c1cf4e31a21238c47d04e3b97ba18b45f14e378aca18a2483d379120e02f271ac4e9035937766ee95629c67127c27a4e31a1ee42ec5df91049c5f0cb4141936c9c530804a8c85329c4730245fd862d17d534861488d208a2b0f8c28a4e21876606b270fc4b724bd38763ca87ab0f5228c2381c703034d386605c821103511c0e0d280bb077d16be38185ae9c2f2e441cb8c309c2b2b1c583862d15c938167f79057038a4222700c1010085314603c80750c012d5e99d81a493db0a0c8d5489796ae225c0d981b11f79225e7eb81c520690cbe2ad832e86733804628889713d90b8619c82e11c0a43fa709d09b036241d2708c5652d8d3836382871509e53826382871509f5381e25a8cb51bcd34b6a1796471a59381616e90d49c070a5c5024e0198a240ba16dc7e504aa0b6a6eecddd037a06c48454dff82fa0d6a6fbc08d274d0ce619c82e09beb12cca7e42c58e0a1c5c16842b985720b1438f4df38e0a1c5c1674df18e1249fa6f6c7032c0937ae3e693c0935326a4aea8cee858f0e5c1c98b7885770b1c15d4de78062283421d42c3834a0b0c0d34de5806e00e401a8f7e8d8712547aa45bf8b7e1b0a679cb411bca2d221b1ccf306c537963168b5088e7329c2394d6b812e35aa653c687194d378e0e08fb69bbf14d46e3c531097611d2676c0491b8d0d8e1b18ced1f8e07448124ddda05206dc82c41bb836206ec0de90969bb705f4a984dd7816e023a6eac8a312ca18c26e8cd9b19dd371e026804b209509e60298279011d370e2ad94669b7f414c26990549b7b3a1c6de97069ae700dc6b94dbd861e5aea6ddc485088530fe0278c3e9b67548c05e4cf399da33cc0df81bb1f6d36be19e81209b47426400290928047166c25f8023011d367e0e48f448c5f18143174d7d827635f2218c4c7086123763f388dc9b3b30844214d9b99ae18b46714d97895a5a526c5ccef1b130e3c5c84d8789da4efa6c2c0550922023a6bec2812d7535b60298d6c9af70aa45d84d799b2e54ea13fc2d904fd35de6ec8471087310e42cd4d6d8a7e00c410f96ba9ad729f40644005809a00126b3c097270904be0b2812f238a3aba6b2c7f704392f96a5a8be49ab31cccb604bf397e6313a6a8d35d0c01352e4cf930d001d350e3e8832d0f5d34c69ca84da9a5b4a5c0184823862a208a693c255179d233e184838b119d3486256957a99ef3f6483d81c5206d33ce816907d03723f3a676cced039606d40e38fb899db0d8c0d981b11f81105e20a8417036206dc7e2441599da105c20a4ced9f8e40940e99080999b34946598bf10c1a31ea4f5c9eb1fda3ddc1568fe2999744b4054425d84ba212265ac4470061145612a865108b21452658c55b21c2502264bc17f12ae45ec916914c819f05fc0674c9182f2041c2c146f58ac617cc2cc4515818a1d3c91e86f511fe1bfc28a411189160442643c7990f5a164a640c7150e1a14ca0c6c505031a4f3422e4c6d82061264ab34c6782d234c2632c69d2796158c3d74c5d81fa013c0be858298b31594b7044178366105a5abcfcb20f206e481445fb8bf62d5a628c13d13da06c40dc8fd09747382c5d18474989745749d14c1d983a2eb2617cbf70c8a2fea610c7e10fba1f7c6404c15982a0c2c6104b8d861230ba5abcb571719311624585f0987f03ec047441d883a2d4c6a086471a9d30ee21e93f50006329a617c30718c109f6029827d011d092e1a8824a8447088c1244c2d84ca3122613c28f2cd530763228ba884c3533c100826097e7310c3228c40883b1074af38b48883b19349ff42a7a84a107415382ad1f45107620e8f9892e716c44b99156977f0ab43478bb093a71fb44e949eb93d63f941548f7896b32d6464a8bbf16a52d665ac83db07ce2cf25accc6107c22ce25abcb5907ca2dda2fdc5fb16ad2f665ec8cc92c6232525ecd2b707be0f6c5e64bcf8fc20cfa5d7cc37175d2e8e016802f062d2e8606d81f4972740c40dc8fd29707316c1838c2096ff309c1838c5e96af2dfc1eb8b648bf70f7c1ed8b568bb7176c2fd964896eb13042618030935b09543a483e305220c2c70e89ac96e702148e74b5586120e141b44135898204d2536c7af10ff164c21e80028fab21fc91c46b181060d522f6c3cd060e20542ad8141134223ec979457b8e92578a214d67f01790b6e87d85b30d6108ee43d8770802318f40088d690c5618f42ac857b0c6a33f400882db085208ec2f68cc91aba0e2433d87b90faa26ec4d1830b192917b666483890faa26d48bd95e5189e46045dc8b3b192908ee5aa8429002218ec3158d15192a33246788729047615f6627831b181508ee008842919923254185863b1a2a18d46a78b0f0bda0b6c31e8cfd0af6158c2b4857d0f5a1564315834b075e0034b5d87b30692519c0ab8b5304262dcc3208c3704762ee41c78d45078207da11dc23b141a02c414d8a6c96e73d3447c895b071e268c5dc867b2302) (ReplayFast.packedGroup 6 0xe341c78b6c904b4fd4a2d876e8037006c3e3c7950f5221fa311c7df0fc231fa00dd4f5003515ce18483852b8106b640b87c68037006c50981ac88b71f0c8d641ad835a006c0d48e432a721c2438884c307f31394ab28770835b006c1fc8573052e06b422d43f987f2006c331845b87f2006c22d821c87f30fe4a9a801a87f32a6c76a88c71ed22a6c1fc898f0352188c0d343f98c822edc1478d69079234fc3ef8b5107f2302457d90a90e9a2c540d988251395231e7b48a9b00362c9c2b98027052e06b41fc80df1b7233246598b3d118e2f526dccdb916a60f24a2591149b730f1cb074afb9a7e331c6b48b5118121f7c75295bc9537006ca9a801b1ed2190457d8db9167e198c66d8b9119e2328c66f93e118622a6c2ce4db99722328c678828f1b72492c6354db999be1f7c92989cf26122f7a57dcb270036198c6788cef15f635f6429800c964f1cd400d8677097a1d5450e4afb88b6006a543c34f1d4d2966512880c938715542a9808e904f022c9a446cf84ea1b3a311c15507f2528c1b145ad8f3e1e5c406963d0dce46fa23bc5651c92188a22dc565075a207409c81a92a7202dc38887350f8628942c98c6d0ede383c69e83f503e506b640e921e8037006c22d81ad08ee448c85585ad104e1904339866f035e13fc4e18cdf19c633bc66b895f0ab61ca46dc80a70351270e0d790ab06c21024208911321ee07bc0f8955b20ca3fcc84780e1022a53ec04b8afa904f449c20e81a9034e4de4380cd3d03e916b638085ad224d1c064cb866e8b5b1cd45d78977242911de0d6801b08b611dc2d6821d104e103c85887010cdd209e2d68cdf19c633c46778cd717223d342ad87df072e256c4378c31128e27343e885b518d633ac13283e517bd1c063aa881f2baa45140d4870b053e0274ab289c28b5b2a1c60e8395148511de0d6801b08b633f44cb8baf0cde3dac858840f19be338c6788cef19ae336c7a6855b0fbe209c4ad917913460f0418291fe835b006c22d8cfd0e022ebc33790b11ed6449c2078cdb19be338c6788cef281212bc3a587df0ab620ac413895d12b645e44c689a307820a2c941401b803606b495f88551ba106b622d8b271afa1c043379125215a08743fb8733098e006c4ec91210aaa154c2d68cdf19b606b4a0c8ceb08ee116488e41ad8aa63aa405d8ec702ea06b22d6d0ad043a215420885ad21f21f0c1428769237e4e6c52c4b278e022eba00dccfd1a7e35346778d690fbe19147768d13095a087400d8bb70e5a302464989b31cca093455b8d608037116c6be8d3f1a9a207c14c873522d2006c593866e803735a43228cef215a006cb1e8995132e5a7c1fd4eed9ad234fc6a686450fbe156c6778d7d08b65724380866f1a5242b4257840908225a1487c8285138e2da48fd8ff50c3206cc5a88e192ab535f6416845b1a7e33bc6b48b2d1afa45a4207840d132e19bc85381a705ee0bf49c691be9afb45a4aea49978e6a0a64378c81f164d116e8b4845a8b5b4afc09d92390b2a06b43d6844b017235f41a7808e88b73da422d8f150de23b547b48f150de2448c855821d0822102487b8285132a419477688551eba3504627855b0b5a0c243dd8d448de333f466f8ce3194633c46778c31150e1f7c2ad83090f76265c104886f0de220c222dcf69043a116c7b98ed59daa33227b9cf731ad20f24776c1a9034e029c62681391eee344c7bf8bb71dda0a3cb0a872d1216356c4709633007d3dfeb1e83549eef02ec9f78bb72c2a356a7b9c855189e4afc9f792712b965854ae48bb888b733f466f8ce3194633c46778c311ba2156c3ef830927de49c422d890911122f7a7b4d1691e953d965968d689ebb21546a74f55a87a33227a5cf4b1e8e328c7a9c38d18613d2e6638c4d070a33ba7a3c389072630a276fcedf198d3d167ef81d120793d0607e96969e7b1cd49024f358eaa152cb794f3398d64d1c6514f2f99924d1c64a4f2d9aba33042168c8c9e5358ac793c8531dbf3b7c6b44f2587d607da771c70d0e0a3b8c3b54f05921223d4782890a9e0f272447a89cb1e0b09441188effa2ae5ad41924ef990b22d42722ce4519593bd63a9950e9de335340bf8b509ddb313408b8bb69dd3128c24f876e9dcf214c5a945398eaa14e2719c49b1c653b96001848908fa3d5a76fc42d19253b7600d90ae9dab21546634ed3809e01542984ecf961e3b2642a8ab09d8f0bdc17e808e9d871c2438887709d7321546714eb591c2531a6e0c6df1b8107f61b981fc9d5b1cccaf043c5878a596a753c34d011d305e1858309182d3a968ae8b149d431c8c5d84e9991122faa74bc63516e93a460bd92589cab3f7472a907503724002745c1cd1fb5063623f818c98e310b45e64be5a96a31c45f2489d812e22726f1c42b08fa117a6dfc2272e412e4e6df8f88882b105c20a8b93037a378a2ebc1150bad3a06134808e9cfb15ac8b549778f5625da266c0e509992276079889c8f6305943d84e79a3be5562067c3db019d2bd63aa8af4819b03a40664b1f82d22c7a2ebc1610bad12ae02384aa83b3192c0ec4ddb9016376a495c7552cb115b620d892a897719942b64469897611a2737c1632d5d010624f8040946f1eb451b44038e8e100a57cc7bb15f11ec607587b09ccb0f2cb8f49618766258253bc71d14ed398680682a91f09396e86782a91f69))) (q (ReplayFast.packedGroup 6 0x3b162ad87d90c86116417c8cb112ba493c3fd89c48e731ce476246f98fce09541e586f88abb19fc2ae89a28dfb1d64a9646198dfa1862791c4af23ca5022778c0a72b753b162278ec49dab1a5c6a34ec58f9a50aa201c45908051bf640b86fc9d5f156c6a24a6d8f3a29b2753c30b18312bee2248afa9d4b1eec3dc8c469d4321646514e819ac218346044e0383e6148c0fb48579e5e215c7994be597ca380a279ce0709e51b0e0bb86c29cb30c1c1e595449c931f9c18589a29c5f276c6ae4be597ca5734aed49a587be3a944d24e1990aa328a709c29d062608aa6b7c7ad1add381e38487110ed51b8e37190ec9c07302c9d58cf09be728446f3493b9276566a21cd6c91d9a10e26e3cabf27252c9e83d81c9206d22f659388bd215d35ee462907d03aa40926bcc2fb2cc535be52d83809ad704e409d835494d729ac3134d439be6350c1644a6d8f2a1eac3d48a6c999f080411f8d8484870a0412149f180e627c25bfcb7f1486071c7e246e39a3a42fc6bd8fa48dc31b8c370808e988b08846b74c2fa78e0ddc14f812300612e863b3876121a12dfe0e58a428db30aac76286d88a6b14d45bf905e8a6b1d5429a905f0dae371a5bac7c3251d2c9e45e8ea094873ff484b81c520dd285e9e3837d053e381a4becded29c22ca213ec49d04f9257e07680e71ef5182e87c8ff505ae437a0dac95f036a182a4afd097037e3f4a45ec8bd037640c40e1902c8f6307043d84807900e20043d748c79bda333a39dc2c90e7638ba462c1c9039e40e245ec1b5036241ba1b8c1b303623efa103c81d097a380c79e4111812635e200dc7c729ea044400d820706e229d420e81a71a7a3c92380ca0d243a00c21b8c2070222006c53a8cfd034e06a469e8f25294610545a88b53168e2d245988b390fbe156c3a683e5108627244e391fb1e9a2d0405d87d516a22cd41b887bb060e3c6c4d1469f987a31040c48c488be32eb43168b9a8b5b3ff483781b9215d169ea8c8b268b470a649bb437196a22cbc1cb8b34840f45a400d811106e216b40d387010b4604940d481af07fe54d467e8f5514862fcc18487bb185e17c489190ab1e2a423c10388bd12a22c7c83281eb22260f7c6a085a70b42245447983208be33d54617829114862fcc3dd8309014e17c460e93790e561a7c4be822d046200fc6f5469f9eaa290c006869f0c0a591234fcc1d17e62ebc4628f311bd517c65218baf01762dd495f45a382220dc48b485a28b5b1074ad0845a8b4754d42d64371a2d2044434f90ad224a05a484883710352069c00d83ff0b4606bc10388c1232a231c3fb9125188a17c4890847b020627f2463c1a703520ffc84890ad0b4654d40d79127001a3dac50b8d3d2b9d168e0b48f1b02aa419c0d8811516a22d4c5a38b3d165e2cd410387bb0b460a3c45e850928f11a7e46383718352069c08880bb016202dca9a916906e2424489390ad1ad6055467981b120cd0dc60d480b70162069c08883711c262e8400d811106e242c40d38e13035e44fc0d480b709fe05a415183ff02720bec4af9107227a1a7c2a78e809c2705547098ea686e30444a9a81a9016e02c405d81a706e235ae6b58ba19a7a2e826b5c1a91ed2006a1b8ce451d5e0e3477883711d4d30be6178c0a96ff125c2984a1789fe152c4af91208b5b2fcc7aa8a170b592dd64298f5c942f0e347b24371a57e3914757830907c20e341b845ad9a7e32e41c68c4088b7512c6a08b530ca234aa10acc1716fd0446a7a811083e33c8c2a24111842a006c22d86730cde16b40d381a91a7a07c404d937902222f6450b969283e3069c69e85ad08b619bc27f8673035e085400d83ff03e60fac4639123215605a40f848c7a2d23aa20f8d0ab1fe603945ba4111835e148c0f8852b225e4254899906d225616ac08845ad8036116c33786410ce645d40d480bb0b5a231a5bad08f1fe635ac85548c7801a3bb476f91690f66214c6a08d4f1daa23e2272cc0b10a6302222dc01b14ea08541ff845b0352207472493e12a72390c0d78ea90e121c442729379013a448c855911f1fe6021c4af8e590a0a446a22dc01b08b6069c17d93e12a7204cc5ba8139271e08e41ad46238e4656d21fcc42d1905085600d81a70352085453a86731a7a0facb4991751a5a07cc0148a1726f108563208e4907f219bc00d81a71a7a06a48b481391ed23dcc3118e1909661d5446382148c473aa495f8e451d5e4de40f983c11c46269492989cf0c462c527b9c1a7001a3dac70c84b302721d542a582149ed73b7c95f8e451dda10b43168c829ed302ec95f8f291ebb00342d6c755118e544222dc1a9034e02dc17d85ad0c4e0d4c512968087f3069c00d813316ea54e426187110e12069c09c8e4303520fe426087110e124f8417d938f2d2208e4412845b06b53bb66568d15085a31da770d0a92222257c8874ed599920e3462743719a9a0dc469f4eaf989a310c3168c389d533abc75483971dc13abe6268c29071e2dc2754cbb70716331a753cb3d16a20e3459a469f9d5e03c434f4ea1a102071c81e4db99ab234447564cb58a9e15448df420382c2080a5b6c79f0b250a5e3a08df1243613ec14d829719692ca617d8735133a0b3c5948297048d2c9e1008538845308a43d74afb8e1650aa54dc499092610ea4c7c72b1d41231e2a7855113f91a9613d86a490ff) (q (ReplayFast.packedGroup 6 0x5202347c4ef033e1a369b1854980fe4e1c00944efa39601fc9b99200814b00549a180a486630a2498f42f380fe1a0c342954a857b3d6c10e40d19d96000c21e92df151a03420c5ce4d1e3a06dc0c542ad850a01fc3ce87a90f561e8c3ca931916d228c2068c0d1157a083446189270a923aaa068c003007601bc64c89450a923a1203fc0d105e6000c21e87150e0a5b3c03f84fb1c7a385403f84ef057a04ec9d6868305e6292438b87ab06fe2a5c06887052d9e3c5c6d38eb113de0ab450a42bd81a2050a03fc07f01a2063c0a14279871e0af2068c71704f21eac03f837f032e1a34198879d0e1a2d148e5891d04ba1f5c31d807f123a06bc212833105e601440058075009e1c54a8d84ff1f66034422b88790546364c0888dcc8d1b28b4198c07f000610f43d48795251d0bce03f82f3020e1c3438281790b060cc424f87190ed90bce179807f240222849b145379e3a000c3418f711b522efc759431d8f3a1e8c18e44ef80fe09e40c8814286630cc46e942cd8e2e1a0c38282cd247e2ec2198c07f19220bca18ec1e703c63872179d20100fe1e54082879d02f2296213cc19900fd05d60018e9d0d1e3c8203fc07f027605d40be8a6d00fe363c14281091016522c24f87950f3a0cc438288350e1a04741ff84191af2212c3d5871706f2000c21e868324d213dc5ec8d1c823b05f48a0407f8662363c34186890f5601fcb5d8b6b0d1901fe0a1833100fe29b427781a280ff01fc0ba8d8f050a05f4536849f021236cc346407f82ea202c3868d7902ea363c142817d0662526416281010eee1eac3828db100fe1e5441a880b0d061a142fe8e0104f22ad455c8a51023a3c8203fcd8f050a05d4405870d0e0a0ffc03f94010ed501fe0ba8d8f10160cc4a4c87050f2a20d4142817d000610f43d58683058a36c405b877705e63b9403f8def1cea326c18e8e6680ff0ffc003840f1bf63a747908e4d02ca01fc4ca88c30a6e389a18ed28d063a314a346c1a30663363c346817502ee0cc2744c49f000610f438a94cb1e8201cc62b468d8d1a050a6c7c1750e1a1c14405876c9b1706bc914468d82ea202c1c187150d0629b42fa863d0c7618d48e5804102125a5c7d986410d19308e3de88f88d1b2b6c5838af115ca1a345634a6d82ea28b640593628a1f49b461141758f8e004c0ce906d02e913de754834b1b16328a0bac01329160b1438b87ab06fe13dc0ba879d0e0a1e5440688350ed24e742878ea9026228b45838a9707120d2c5584a2d8b0603f4516450f800600ec7888e4d151a363c74e8ed91d7e121c154804b0a1d13de3d184f714d9276616280030d063a2227bc003087a1c54382901109ee004ca45906d058a27647428e671b0239d426982ad17352766808906d0e2e1eac1bf87050f2a20d4009948b058a000c21e87f702763aa478892df13b23c2a836c19f0025404600987a3033a29b27acc67107e219ba735d011175d386e2e881588317000c21e8e7525be363c0c58e4c957b399c1358e6a951b39d40b48f1094a32a34528838d157932de65b8e1a9d97000c24284871eb13a267338e751b022efc74a4e1b9d12058c70d4eab9d9609ac75542bf857e501a6f3cabf0c0114a629480d51bcd41967778efb06c5417e0068af10d8e2bda438c07900ee21c282ec75320693f6625b8fd8a0ab1d5429190d10ee11d963af8764a0a70f8c1ee8c6095d31d4c574504b8fa21e849e9504386021c4c3858a190dc21dac24c9602a07b270c5344de78a56379a73ec6751cfa19da549c72f2855151e3aa871f0a321dc223fc47f08ba46dc2a3429b804e0074012829b15253be659f8ef9001940ee39483b8a06f022c046835a9f9b40ac0dc8fcca06b1dcc9d98770a05f12f441350258ee21dcc3a886ea893b48dc24e8594a01b56ec2598ecd1e69402e6fb8dfe9ffb1d4c3aa86749f171e447c54fb58592594c1674f899f123ed27fdcc072c011396272800c9fe70acc36b87ed0ac6533c2fa968e9fd725044854fe3889e1f342cc4fe1acee3dea2e5c5cb239d29a63858a6895ff1d5457f87709fbb59540064fd99d861b6eb1796808b9f14342a245cb8db6099a239c5cf0b9611ca273c5dd0402164a262c4e709893f5e2b185dc9f130b547c44fd1a1b243b416b8ff09f9705d42354e6f81d2141c2a245c5809239ba2dec5c50b793f160068c4f183210b46144229823608a27c4c2d91fd12e669e5837e96f32de45cc48799f1221e27e1c307127917be24585ee88e7125c2394fbd87e2299a7dad4311fd91ac604286b08e4f059c80145a18b42567a15ac2310e4e0ad2783c3070df133ee3de8f0699bb337422c8cfa95831cbc5604fb3809e015429c4b7996f20f945ad44098812429a7d8d2090ed5339ea22880c991719f43a48ae69803300464583cb19cd0d1612a83e50e8a19f418387df1f362684a5e88fb0b660d125eecbdd17970f4c1e78bca90a31f9c4284faf87961d249524f9b8e9a0f94183929d2c6d3bae3958eea971f1ca45c746dd8a62125c70344658eb2119436e959c9f1b34f49e98f8b8f3e16625e2c16f27a521e643c8bc529693e261e494b49f0b0b749644f83adae26d27bfc2e52cc53dee0478a190db53ddea0482550dc902d63a080b49ee7352464188fd17f53dae1f895329ed356ec766892a9ecb0fbc74f4f5d8f9a580a7aac3f11149) (ReplayFast.packedGroup 6 0x23a639a854c91bb55a4a9f48c58e5e1b843b540998cf61ef404c488b849a2adc6a9487d8e521c8c6834879a2aa0992438c28d0991212e33e887c90770ecc6f648358fb64bca051c0a30a91201e2b090f48faf312c13247c7a6120a348a747af980e0dfa3d5c7e308051ea620c841f06f11e8e33e82911d810a6e0bf91908007000c14d476580061d923cec00320191e5e001904a8a8f000c2a345bd800616f2114c00304511e560018bc48ebb000c7c642078006081a38fc003100d1c5e0018ba08e2b000c79a42b980060ae2386c0031e791c1600193d28577000c15d46d980063192040c00301010276001809c8183000c06045d38006174a160c00305811b1e001899a8257000c095468f80065b42346c00323dd1a2600190d08d0f000c8d746858006483a2c8c0030b211a0e0018e0e8c63000c8ce45258006149219bc003066d189600194208bdb000c85a45cb80064f42089c003022516ee0018c548b4f000c4d3411b8006046a2d1c0030b75153600191b28a93000c38f454380061eba2a0c77b106114de001881f0f86274c0b796d08a671f847cd450f84aa23a2215c42b08bd0826104883088f3000c3aa870b0e3a11e2277c70b0e261daa262cbcb17ba0f946344497889209121fec3fd084d11e682a853280af1e3402b44618e5e1dba21fcf83253d108e183851487373674132874d16650c761328cc28623238c1cd829917310bce3dd87b918650b366b694f0854b2c9c0db81bd205506ee45e82a51af606ec81641cb838635ea0dac2cd036a073c0e181d71f8d06d616681b52102072c7ef42cd859a0bcc745907c85e706dc0e08fce859b06d485742c5a38e172a15ec93b0a610ade53589b68563293c2d3409b860e026a009c63b00250a960db88c48223038c08842338e6a25da04fc09f098908361cd85a283170adc6224175859238c20a1c7e708450346384823281370f9469340998fce17b203fc54d15d9015e3f18948808b1e5c23c401587b22372009c311146d001e3218cb080071e543828715000610f40098007002a050c0228191031e20ec71e84fb1c290116009807f002a050c438805500a6000c21e86830d0a3b447a78f6f0d562c4ca458d5e802b062c00982f3000e05ec03f879d0e1a1c145a7876b0eda127c50c821d04ba4f92005c0ed0db1001e03f8685000e014c02a887100164fec57b400b800e01fc341868520be01fc003887100aa3b94028800b00e6014c022804f00f2004c001803b087a1c547b78e3f1bd202640b081b9002a13fca6584610d31005603f887100a238fc0278de90372058402980131ede0154772800b00ea011403b800300760b4c6d6846124520ffc1ae40078026000c21e80070562282c0998142800f026c0688015000e004c0a1813b1c7a1b140c58003058a135c6c08175250a4eb402b41758d121a1c0098143026600c471e8e8918ae148c06a8d7f1b5206dc99240d1800e1b149b1409b8d121a1c0098015000e050c0998031027638f4362819b01624a1402bc6890d0609243ca80130e0a20ec75481752a15001e00a818b0026000c34486870286015c74a8007026604ec0188091013636b426b80ab110a222c67a891b12ca22fc068800700fe0034318885904190346001806b02c210fc71f842b166e3d5a04dc6890d0e026c018405781a2062c00a807f0d061a1402b954b1d29015e0098143000610f434286890d0e001c02b94951ec2133c099813b0062024404d8dad054a51f4215893f1eae150424a875c8137004c3828795033602c441d84971e4100560c5801300fe000c01d843d1d1a001c0a1817705e63dbc24482bd098e3834704849f193e040c2cf808f1cbe09a400a8e39009205847ce85d6802b167c00980030b862cdc00a8f6d1e9e026ca76850d1bc10af603f818b0026050c18e8c9f093e05dc1798f6f0d121a1c099813b006213bc28780852d2e0b3450c8b4f05790b36a458013000610f4166450f8026000c21e86830d12091c4b182cd9abe0b32277c0130e0a1e540cd80b110763c5c24bd2851d510c760c582f326c50b1603f800d0d061a1468686c71a1d0ab66ac93808317004c3e34099809e01546408013000610f4706807f10e23d846f484cf0a862b0a02bc07f0e1a1c149c38770802718f4009807f00ea01e402b86010c7601fc03980790132155c7ad8fdc813301fc03c8ee280af004c03f887100aa0144341868519562b6c82f862480271c143ca8013033e20d43d587950f52015c3ce80130132067c0ce84ef031616143ce870d10921da4142948b196a0b1473585368317004c0c9819f033a062c09d93ac8317015c009819f250a161409d8ea91cea2a340c5401389de004c34684ee81a301fc9b940a5ad0e087202bc4ef00ae064c0cb831d1239015e27780d10ed2015c772850f00fe000c01d879d0e1a0a1402082ad07fe107c20c8d711096125ca45819d13b2001c6db8cb513a2029465b8d8b20c9029638a871701490ab627780d102120ab424b948b033a0b14aad449789de0344009c04100250ab6277819f0342125c1db82ac892f01fc1ab40d189de1c3438280d1032615243b540d18e0a1e54347883509de1a3c942936300fe000c21e870d0f524e1c9b284970a1e1e8c1ff95111b6e4c84009819d01a24a6475440d19cea001c06847a380fe000c21e87a92532)))) (q (q (ReplayFast.packedGroup 6 0x493c5a4830b0ea60c6c679862708325a944f486c5168623f44a08b4d0cf65a845a5462794ce497400692d7169914de04f8b3d07ae2cc2224c6410a6e1072192c7cd00621124549409f813e0e8c94d830d29ca4f1c999883716a222b41a583ed1ddd027e04f8e8316a1027e59a86271692278c4108325074e0a643078ea3242a2d0467983c1060a2ce404f899729ba2d0c11687c907262cfc9be8b530cea1f848bc8eef0ab614dc5a347c98e521eecb5b8830864b2cd43138b2f064a2cfc3e48b4b115b2cfc41089e31df2215454a8b528f930e5c5a48b31298e1f24470898316811f2611883970e561eec5a489af11ee4cb459c4325966a2cbc1cb872b0f7620843138b49102a0e749e38b3916620c1c456800d0f922d2c124867b0462420c7e1862b19e6181c4d788f713260c943f3812511262d1a4d7c67b051a094447088b322ae0ad45a1843d1de11f26313839d115a00345978b31051a4f1c3958821166a1f245a48739168233cc94f89bd19162d343f58276915b2cbc598828d16724f1c3958821166a2d244f188ad16961ce45a08cf3253e26f46458b4d135e2a72456c307072e205433d868b046224f42d1824911e6420c30388ac8f931e643e187c9001a2d4442c8b3f073a0dec4d7c3ed1dcd189e4f189770c6a390c2b289af14262d045a883a70e52189c253870916722cc459f8b51165e20447328b4d28323be24d3c7c30bfa12fc2ca8d1102910cb6196859093431e445b6499b9a6204a24cac1e913e123ae3aa944e8a8b4f3c2a248cf8af2150a44ec16f2aa11f1604a8d9e8bd705a42478698899b038c2f544c5898a30020f8c0e503e2133236ec165113910d628e8dd885ef0274397936e841f1cd400140d18a9e1b7204fc2fd05f61cd43e2860f0c7e0a641d38ea3242a4f1c52a86f10f323a5c10789e7013e1664b4b80d10ce21dac37a85f7050503463d082fb1d1e0fea04fc7351d460bec10789e70a9a0e9c9e3863f1d2e0a6437887c50c1e233c04f843505a206ac9df80d0841f18fc1d393c71d2e0bdc39a82990de248543e2881f2b5623ac4678ec71532083c2c082c2919f0e9c9e3863f088a113401880b1266d083e3d082fb2d46083c0d1809f119e0872475d5ab074e4f1c31f8e97242a1e6439a82990de229543e296a30b3223ac10781710bee068c33795ce91d70bec76385fd04391f1647582fd05ee1f12475c139074e29549e392150c7e1cd417e8ec711d600c405893370dc211347ae48eb9d8e111464388eb0946381c52f47c58e6a48543cc83a7278e04e414c858f033a0b4499b86e10f8923ae17b89628c1f0e9c9e3964b0c1d18fe18a92148c1f02ec1d382990c1e18fc53b88eb0e8248543d087531b8208724bbc63514e925d631d82f5052d256612a82e9051a541a42bc7e510ad1d7e3af82b891cf19ec3dc8014857f040415f48cf8f321d9440640eb808e03ac01a86988bd7074419e85eb286522d62518289011d225618d8b3090af1d2412a88e68ff319c49cc47b1828220d23c1d143102e0e3c4158b9d174a2d84b168bba8e8f1f9c6e145cb8b96298a2dfd1c30eae16fa293ce55105a39e223ad31b020a4aa218bd4170ea6264453393991036149c23a8e0b0a9200b40178377062d19a628387b08c23204477545a3872e16c20adc5cb02b50e461c894c713ee16c22a0c3fb1d4514f63f1889489bf3dd431b8e7c875b45ec0bf83c71606325a1d5d3990019097e1828543103e2e347538c28824f049c334865f0cd6190412f8c951a9e0eb46b483ab00190eb61858cf1078634ac257800d0712158c35385410f86313c3dd85a32b122cec5aa81830de61d1c4de89bb136a24c447a8dab12ae0c8409283ad299e4e5c315843d1a2a184485b84df0f0614f466583408e8f1eec6788389106218ac39bc2b311261ba46b545a38f76242492988f513824cb4190822d024a00fc1d68d5d0c56276a2a0cd2b0ac60e2425787d1027648e49cb862b1a2a1ca42d1890d24a621bc4e085410c21168e18583c518150ec66528c0a84bf19ac12f8c9486df205c8f1425f824e00343e186a70cd61efc6b486691a56197c6a784af102e360c15986131aba1b146b187230e8e1e8c6054127ad0e1cdc09383b10cd2197c33588171ad2353c6278309071a35942d18d630ea259dc5808d5d0cf61c3c5dc828f04be08c449694c306de233c30387f924c11c3e1d99511165202eca2745a38fee13943068c9484ef1b443c98277210d049e3fb866b0e6e087464a830b1ad221643348d2b0cbe353c2578b0f06320ec40d783610276084c1d78bd909ca0a443a781270b4609e45dc87cf0e6a3cb41a488d50346358c05b8fe08b471f442b1865f0cd618ac73f92392cea004c2d141278e1e2ee41c7872b1bfa39dc6ba812729091c3e38d870f1af20beca8b95ff2cba544239bc66b1e4d0ec633583610f663b7c3da87b70cd60ec47c88c4687631ed41b08f2d0e6e0ec41b088568ad715ac09a8e62830f06bc45a81868147479c05180de929306a40d394a30efe0ce249ac7ed0f86158c2a1489588b219f440b855b095e2684a5e8975126a3e1437743b585221f8c12a83b4859f22540fd42839d8e1cd414c83a729ba0b3c1418dd6928b4844a748474927f1cac5c7493b852238aa45ec6471e9a25642db41cb8eaa377a0ddc8bd039606ea003c459000d) (q (ReplayFast.packedGroup 6 0xd524e6c3890c1a29e24dbc753158225ec408841907da0fbca888771131e1ccc4cc49af8cf60dba4cccaf7146a2a5c53c8013158e0a44b1648ad9172204427183c100aa22b44468b0f10aa2ac457b87dd146a24ac504872b051a266454b8a7904aa142c2ec499990aa2ac4424809f262229e2495d5110e261cd4495498390423f72495d6d505f60ecc165834b149122e6b438b0689c7138c5694879809e0154acd84a712fe1d545658aa90cfa1d141329511138e28a445c89fa8a631ca429889f515ba54441328a2f1402272c427c28d191514c67a687df10de273442182650e9a28ea271c5311256013c02a8ed30eaa08ecacd84bd09c6260c4bf888d0782213c7278af7161e2b945838ac710f22b6a4c1c04f00aa566c25e82bd0d8a25fc769866700aa223457b8ae5160e2b1c56d8f4d12b325749278a3511fa29e2271c07300ee1efc271830292572b4cb43892b160e24fe0068859156124ae02780550eaa106411d48cb907a22b6b438fdc8a63015402786410a622b4a44dccc314ca095451148958426590a427c8770ce52126027805104260fac0f948378ac62bf22f3c5e7193120ce02a805315b22c943ac92b28f0f07bc2e9446b8e3e11aa398c7e50af518f631e8999050e19b49cc83ab14ae1f243ad8849109e1e7c1e093390e6200343c38859194633ac0598bde8f0f1e1c60440b38616298405992a28f0f2c1c7a58cc71ac21f3c18588d51ab51cc63988e81198d1cc6006873124a627043d9885919ae37449554731801a1cc442c8bde8e63329475046bd8da21af21d5c3ab050f295c33691c3050d11b64958ecd0c7635621d5d687075611b442c87c90e6211b43c3866d238620cc6b0839f181120ce1c4838716c629845de47878f0e0eac42c846c8f0f26642368caf17161cb43e4866d2732266466987db0eb621248e1884f0f3e330c1e08bd70e9225643c393391cca12b465f446d94ae11b4398866d0eb620cc9038c9c9067552452b87c90cda1d6c7b58b8119422f4c3968815095a0a348e1884f19860f04472446daa925a1c419873119b233942368be3102e2e5c147872d095a19b43e488e5238633e2419c73110661f243368a5723862f7c5c88e4119d520ce4cc8a5719451cc633695330e6220cc3369399100920ce398863d10660ba46044833906618f44cc866d0f922e2c5b1860d23862ef2419c40d0e6318f43368f650e6233ba3fcd37903ca068a398c66d1eca26643988ca30cda3d946c44731878218f44cc866d27323d943e4873117c62f845e98bdb16b624fc3d9830b051e491c3158e111c751cc63368c590c7a26643368f650f921fe41d5873119dd1fe64de89b522f632946548c9d1702328449f828d2386322c66147318cda3d9449f87b31b3620c231ec66d1d1e1e44398863d10650ae608180bc850f293c259875b10364ac44f48f5b050e2da415c8f688f935a1c6498a5707561e8e42c8c6a875719b41d5453f8fa214fc2a142079bee5a72001c735103a000c103470f897a198c502469582f20d52313c6350cca54d2310c0bb0c76113c6fa46098f86161409c8ce6862f1ccc3e193990fd2206c3388e1f0a960c5c38a453d852214f22e5c72f1b8114de5b3838f1835139e0e781c920b50e6e3d0922316560c6e2b184e685b7419c0d890ac858b172c2e4926481671b147bf4013ad0e2d4400982c516960b6c59a80b311590b6e1628b4b0e5e027c59e801316a62cc41ef874d05222d441c688891216494c77791d5249e273c6c18da116722d1c1cd82db16990b1604f8b3d00262d4c59883df0e9a0a445a888170cf61c8c3dc8855167e02cc59a838d00f62224315890b131a2ce425382910fc214244d285590c1219043108b4881672d4c04f8b3d167210b41a5800c80272d440098b4b115a2d4459c831b166a004c5a580b313c62a5400687b3013e2cf43e78b2f02760c2c1d78b3107ae09e43158cf3089e3d8c34a81a68167278c54a800d02761f4431a856527c212fc42c8b3f075e0abc9c981a680270c6c59a868b002602cc31a813b0aca1f4425f859b2a3254e2059c01316822d443dc872306362cd409d87d116721d4c04f8b3d102e2d2467984ad01660e0c1c4838f167e2cbc39a82fb2a2235e48e9853b0d8a232c59882c5087a14dc5a687490f4514de3f791c32e12147433885bf155902ce5a4809f167a20bc4da917b0a6d004e18d8b3502761f4459c8b5113c618ec721870f0c4e2d1c2b188930d8e0034009885901662cfc1d781aa8e1f027c59e89e307120e3c59f8a85165d189e33d809f167a205c3f3830b0f722d242ad878f24a614de6528b3086372ce45a8809f167a14dc1c6831b16961f34598860d07522d3411686d1210d0c6e59c831b0c6a38442b28b510a6e1eec04f8b3d071a0c6418587530d16189c3878b2f022e11bc78287c300191c3ea888d7909421c3a313c09f077a3be218dcb51013e2cf418585370c4e0c6c679889486370c6c59f809f167a1f24479917b29ce2cc23e4c09f167a2d44185831b115a2d2c31d87bb071a0c842d88125165e56dc77c88930ff1189e3dd809f167a0e344f186f30e521cac391836916822cbc5a589090c7623d444d431b96a214dc3dd809f167a0e3418589e31662329448488f506361ca4395872316822cbc5a5863b11350c6e5a8838d166232944848dab1216) (ReplayFast.packedGroup 6 0x5932380c01d0e01258600e8db892b3007452c401b803a006a49fc01d13850a5e00e82969257007476348dd803a3802465c01d1a591f5600e87d4917b007456246f1803a1bc245cc01d1a2102d600e80b4808b00740224233803a08ca45bc01d12c522b600e89f2914300746cc489b803a2282020c01d0081160e00e8582866700741994895803a289209ac01d0269220e00e8a9490f300744fc47cf803a1f3a43bc01d12c1212600e8a88906f007453f4833803a22da056c01d0159010e00e80428f4b007453a4783803a29c239cc01d14b91c6600e8a5a8e2b007452a4621803a294a298c01d2461144600e8a448a03007451e44cd803a28ca17ac01d05e912d600e871888f30074510440b803a2872201c01d14310f8600e8a1287bf00745084355803a12d211dc01d1419074600e8a04837b00748df4031803a00c2047c01d011d01ce00e89fc80ab0e8c00e830d0fa201cc0de805480e7007418687d100e606f63f88a4080e74bf400e87530e661db43b884a10aaa01e418687d107e20fb403991a5040e0ccc7f1950c80e700743a987330eda1dc4250855500f21e7c7478a4d00e501e600e8a8680ab007418687d10e664b2c1f880790fd24e6400c88f11c3e4944526805480f34b2c20c94e511b901ce33883a30ea61a344f48073108a4bf2039d6f511b9015640d87e927322adc33889911c161c52029c4ad1a0501460e89030809f06f47ed4021a04e06e47e4401d803a0d5402a83df0476008441e805300a22b6c57b8ae50c8a29e40278a971092004c3398141209a095451a404f94f20f7c56d8021003a2b94322855b06aa015457b867d0fbe08ec3df8b07107a204c0278051019e0f6c185801304ca084c4e489c7134647ec8ad81f50f723d342ec866f15e22b1c3108a08803b0074aa9807300f212f425b855687bf21dc1aac355004220f47ee43c98c7648e21aacedb04775a1c11d405580aa2232150cfd5038a41da131c093099908ee0108ec9160d01d63168e7a8043008458785e3054201d411d826285431fc441b426392f62bdcb438b07003a2b6c131897f0c7a2b1c00989592dd108ee2f186c50ff608ec006426392f62bdc3f1853b00e601e42ab8ad3095e190c20186c504c500860108075161d01de1c68d4480eb0074039807900ee01d42ab40779c862b9203ad54915c900861aa8b0f003a0084b438b0712f6131c03980790aae18f47ad8adb002622f453c402185422b1c03a807300ee01e4934863b00ea008422783f7127e3d8c09d87392a2e02ec38e94c885430a8423c4355803a0f241ef83e106aa102c23cd6871599102e4bd801d0a763d44590840b12fe2b5a1aac4791eb60d5223ccd031ea22b7a1f0c68b003a0f8423c887715b511e64bd807300ee01e4375893f0ea62b6c7ad90f308325a942ab43e1803a14ec3c1897b15a6102c57b43df8a7601545678f511fba152c43b888d15ee2b642058ae087932c3c02a801d098e01cc03c85572d0e0f2444688770c7a3c4c3208b0715b6004c7a6895b128e16dc53c43c98d163f744bd8f5b0c7a01d403c860100ee3f744bd86eb00a22b6c009905f20e6050453c435580e6007403c855705431ccc92d8b0684c725ec7b3905f04771fa4131409f8426004a00ec09f003a22e4280823b1d3e0a841aa866d002629e41f18a3486ab29bc51583d7151d0a8645287a100ee299c4bd80790ea640d474f881b00aa4bc41508849073a26e423c8a6f14560f8c4ef423b80aa013c288875504760f241ef835507c20fa41f38a1e87c3275c1f289dc87bf01cc03b88491d460c0a1e4ca9707c20d541ef83c9144e22544eb451195b228ac1e983e907be2aac4ef8849151d140645c801d013e1404288853115a61e0e4bf8ac68a230154027851115a514c65728a6721e625ec25687a50a621ecc58e8a3f150609543c147a58e5201dc533897b00f21d4c81a82e510220154027828b0e3a566c56a8a6f11ca28aa298ca6721e61e0c2988a348f07015402980512092438c628888321c914c631687291d3e1904879875312f614c447c8f4d0706257443789b9137e226c49682910712322c5079511157114c6539825515b9140645c801d013e14041aac983009e015456c959b148e12f4575897f159e1ca438e84a71da619043aa8811111a2b04419835516361d243dc887715c21f8c47c855b1e9a0e0c4ae895b131a268c148830506f22a9a280c8b9003a2b4c3aa8ed30c82232c42a8055111a21e4027959b097a015444688770a622b92271c1f306c6004a00ec8b9013e138c00e850123823b24280c8950025138e04f801d1d9e20847ee801d00aa22344958af7146a03144088055009e2c3c504865507d20994395828d1fee3fe44e585012b0d0f861f083dd148d00763c19225003a229453390f312f601d403c8adb0c02003403b84e30c561e944d04783803a299c879897b15b6208470a800d09c72bdc7628ae4854301cc03b8302803b25ec03b807914ce41741728e9f0ea600740108665127e544453c92ff0542004c343881109fe138c3d9899914122a5c4148e7a89c72c7454f8a3f0f060e7a04fc07700f222e4456897b013e417420c893e853718b414d43558cf619f4589409f915a4e644bd88b909c601d4029804f00ee26dc4ca8af7156228d44e68a9707e2027c53c80c504aa3f542078fe90746))) (q (q (ReplayFast.packedGroup 6 0x3c6c6e4818d05b2011c04b8f03019a50dc447810b0232217c01b8df88003020476b8d750932000478780391ce629ec1348e4b01f602a201cc0011e1e35d401c80a98b0e0b1201cc0011e1e09ac0408ed701e201640d78205015222fa000c499028e031c01c800102de1dfc047804d8206068a01cc037006a37e46c6816b0013040c047400180023c7c24780811dae09d40d780c7028e39cc0788499009a3c0c2198009029e023c07e8dc9008e17aa004c059125e372402386988003051c73980811dae35d400480011d7a03ac7818039009a09c474d816f043e23b457786d90e0900e66ba867d006e00e457981651bf23a6c35b802f065a411a026c04d035e03c402c867f0cfa489c43388c31242117c2cf85a51a7a3c6c6fc81ef1dee10145da4165807200d474d8d871b1903ae21986b3276e0592000c26d000100260d780811dae051c73980f100b235d403684811e0610cc35993b702ca3af407588d3001105969da86b9044a1c1c2a440eb8d0219f407540c781023b5c0a38e7302ca031c1448f1e81d7096416a82d71dee07ac6e440c784d2123c0758001835e03c402c86810cfa00046e481eb1dee0b54202825911b2082a000c04b0d0219f416b825911a6235c43388910002031a0b2c269011202140a38e730932020476b86810cfe054c3bf8e4b004a042c6fc8037117227fc78f8ebd091e012c06b8b231b92058604b885c828f12640408ed700b21a0433f816d14f6041c1348e4b028e484c3bf8025021637e401b88b913fe3c7c75e848f0096035c6e480e7012e24120a3ce4b04d2020476b80fb8d0219f40f081df1dee372407382d9028e224446b825901d709ec75e408181020a140b040c18212258a057c6810cfe055c0ac810b035e217400440819e1235d433f867d02de0a14075803d1b0a126c78180af1ce61094040835d1c963bdc060818d03be3722057cf0f050a00f423d8f0901e602bc0df8df8815f3c240798285007a11ec33f867d015e363407d8dc90a0a11fa07dd4a31e1e3c2407981af03da3c6c2d28c66815f049405380ae81d73c2402c86810cfe038408280fb020239cc6e48d8d008e024c01a82371e1e122c0b2886710ba042c07581af1e6d08de11b826b8b1237e211bc0350126011c02c86810cfe392c087886282cb01b40808d8d01f637240828e7301c20a140b78f0902ca3af40df8df90cd23c6c11b914108323bdc8e7925124ba50bc5ec42379aea0c643e885d3035e50d472541bf8efe34f42cf8169835e319a0b2cd7504d609bc74d8f1f0d3a4f2c0b28df91a7a0cd449a8fca82cb04046c680fb1b920414739816f00b235d43348f1b02ca3bdc3c384190fa245020b2c1bf05ba253a0b0c499021200f20aec67f0cf60cea098c67f0cf6110a034c5c71e06013402c806909061ad2096c91f00d7228c03540a99cd201aea828e4a80d319fc33e859f0b8e3c0c241845e80c705c433f867b088636ec26d847b09123c247818f1f020e171c44a939280b3016473981611c4a05946fc811902d23c3c035867f0cfa19ec69e94370b3e1624781957d1df90176286854480b3392c0318df902be38940b38f0f021e017402c8d750d0219fc03483190fa20b140ef8dc9012e217444c812c80d3392c0318df902be38940b38f0f021e017402c86810cfe02a46c680ff00d2261442e80971b92077c4f94069a3923c7c03580690cfa19ec36540a99c96018c6fc81671e1e472478f810f00ba016403580690d0219fc33e867b012a217c4c386ca80c7018c02e805902ba1a0433f8193031e3c546c68095015204c47128163022a22047874131831e36343bf8119198a06bc0ef82131dee37248a08aaf1dae3a6c154827e8153063c6c6809500c6017402c806902ba1a0433f832b02620cd411b8e9b1192233442e8885022a16440548e2502a60aa469e82131dae1fb4a9f42378d0219ec18c8335046d16466ba8193031e3c546c680952a42164477e488190ba2204a9085891df927ee04a89f9831e36324fbc0971c9508de11b8e9a93eb045472549f381ae009453149f1948607364f881cd03923f024f8cfcf03a640b24f7c7c30ba50f461e88c0a8f131b5c159478189b2476cb7440578a2a0504328845900ad1d6e8b38e6d1fad0f761ee84af0c9605fc79587890ef21e043c5957e8d1b1d6c34649e78d462ee24f1c54b0eaa1ccc7d889e890c7218ca5249df8c8e5c2a4eec3a729b91a8e351929e93b3056c932877f2735275e2b483150a85274611890c4939b193400944618dbe1182454c5971152165243dc55100f11d6603c808b12b1182609d86088bbb3a8400644738f8619c42b185f50566184c2e983f30bba0d2c23947398eb25b92014c029004a02c439c476f8236068a389cd79094254422bdc2990de10f961d183e085bf29a44d08c06817f493c8ea87550fba1d1414683e504aa15ec47e82e305be114c36280bf05ca21ec3b7453f8e261c2c07e85ba803b007429f4003803a000a387c01d0e1d22d600e88b4934f00744d3460f803a183a4bbc01d12ed0c9600e832492eb00744ba49c3803a3a5a2b5c01d0ad5231600e88c4850700741414997803a265a4dcc01d208514a600e8528936f007481e49a1803a32424ccc01d1ef5265600e8df293070074617497f803a285a4bdc01d1add1b8600e86e0856f007415b4963803a) (ReplayFast.packedGroup 6 0x1760008e250b52017478d407d8002389402486810cfe01c4453807d10bd0206784803b1ce6018c6fc89f700d601f601a89f880d703a401c8efd0002389402480590d0219fc42f806f114e13fc28281451e06167c6ec406380723bf40008e25009200dc086806b1e36018c2cf85ab00ba3c0c6e48dd901d213fc4fb806f8d0219fc40c406380023894245806280d70004712810d091616a454840698ff6134478f403b9e1203cc01d8df901520004a568e2480c7267c45780592aed00ee0008e25010200ea02ec0391dfa0004712859f0b565314781403b9e1203cc245803b002607fc2f180391dfa0004712858f18ce167c2d5801b1e0619b46ec403b81e6122c0008e251e3616a4633403980723c3c33d867f00ba0cea01cc05d0cfe19ec2218063015200e46fc80691e12127c01d80011c4a012402c867b02fa01046a88ed70fee202c0788f1f09121b3a034c05d0cfe19ec6dd403980ba00ec33f867b00d23c7c2448441007239cc03580011c4a012402c867d0cf6010476b827501e201bc4c586ca807319ec33f805d00d23c7c2448441031e363426b803880d3017433f867b00d2110a035cf0909a6133c6c6819d1e2901a6036848508fa3c24781806900c7018c739406980023894040806918ba3722034c1770f063b5c25183330d0219f40818d8d00d23af416b82cf04b101a62a880c080bb00047128917123e3aec451805d1ce601a423d8487090a122423e8f0f1e123c7c781806b1dae01f46fc833301fa040c6e48d8d037207eca9d82d709fe3af4060d069005e4ed203ec0011c4a13f418c91c880d701a42448f1f090a1da4784406980ba39cc03e8f0f00d203c40798ed700823c22034c06b1bf200ec48f805d1ce602a403e8f0f123222fc0008e2500920164037826900d23b5c13a82711e3e3a6c405833528de0ffc1014069800238940248059123e00ec037826900fa3c3c0358df902ee246445b8f0900d2372461f84a31e3e24441398ebd1d0e3a6a034c07d1e1e01ac6fc81771236221448b8921007603047818069020210046c640c18cfe19f4060406b923e01740358e728183141422e40af9aea09b413a82711d7a3c7c74d91c9043e1a6c57783290476150a054c0011c4a02060d88e4a80fb00ec48b805d1ce6392c4a880011c4a0124340867f0bae045458f85ab10ba3c6c7818091012e02546e48d8d0a5603dc06d4069923e0004712804900b212543bb826900de03d40218ed680c712142448f0913423c7a02ec91f11460004712805d001e37e202ec9170076011e0008e2500921a0433f818f1b1a392c04a811510b900b60008e2500921a0433f81e71c96372408a81608003016433f867b00023bf40238df9023234f42cf802d1e0650dc78784870baa110a01cc1931e2900b601680471bf21dfc0ef8dc91a7a167c0d780391e36392c0008efd0cfe11f402e80e313f1011e0168e4b00023bf401d86810cfe043c03481df1b92011c04b885d122e018a034c02d1c96043c0008efd00b219f4987859f00d2248c6f18f030b8e3c3c9d0815c80d300b40008efd1232018e0ae80631e1d00e6016816d00023bf433e81e31c364c3c79c8f030b3e3c3c240842b29d604c2016ce4b00023bf40168f0f090e39cc01c8df902624e54a82403980023bf40168f0f090e016433e8d3d0b3e01a4739803901e203cc76b8f090926030201ccd3d0b3e000477e802d1e1e121c01c81691ce501a62f48f03129a2484215402d807239cc0008efd007601640b880691c9600b478d81ed1b92011c0728097015d00b60b880691c9639cc69e8df902ae042c015802d007206bc0008efd0076016403e8f03109a125427f81f11b9224bc0698f09011e121407982690d32012cb908ebc80fb016433d899a80d300e40d78e7300023bf433f867d0cf6167c2e185c71e363c0c23e842b1246244c48c889112ce11042638e4b00d237240f58ef700fa210432c407d9e0613fc2818f411e1101a607285ce807339cc01c8f0f1e72392c78d81b7002500e63bf8df900023bf4243812d0261000601c877f00023c240408ed70cfa19ec054816d261e484c08f8069128601f478f8275091a1b2a03ecd7500f901a601c80a92426047c987816d0efe35d40348f1f00fb15bc38f846b00fa0cdc3f9935680d3254c01c80a9261e167c3bf8df9006e020476b80011e1203d402c827500d23c3c3fd85ee8153020476b80591ce602a44618872815300e40008f090cfe249405492651e72167c2e38f1b27723c0a054c92500720004784867f0cfa3c3c24580a91e063adc22f40a980023c24787848b124e00e43bf80811dae02a42cf8dd909fe26c2054cf0f1bf2537c7254039835e020476b80011e1203d402c8e4b00723c6c0f181ed03de39cc6e48ef7080a29f43e5403980023c2401c8f0f091606bc0408ed701ea02a40f081df1dee372416c850722a60332054ce4b01523c0c0008f0900723c3c24581af01023b5c07a80591ce6031c0f58dc90dba141c04b8df9019234f4448859f1c59031e21984911e12122c0d78ed701ea016477b88cb080a082c46091950bd2167c6ec894517b102a60008f0900723c3c24580590cfe4d4c2d28921129a17a201cce4b04d6043c01c8e73035e020476b80011e1203d4a544039835e000478480811dae1a0433f867d03c2078c0ef8e4b1dee)) (q (ReplayFast.packedGroup 6 0x31e45f78c1f1a1504a60948bc9127631d2094c12917da2fa43dc87468253050414880fb1c56018432b8d08823f1fa47478a67045e199c23940a99dea598c05481030b05046604987530e661dc42aa96a50dce01ca08ad0c90025024e049841914cd043e3e8875882170e9c2bd4101902e392207fc087134d03ee1f183b481530d2c05440f786ea260a04ec0bb013903d641e8f2881e714b4344406b8f9a01aa077c3f125f900a61db802881d713b447540e5805e1ce2071c7f10b7d038638d853e81b31d4c6bc40cd903e275a064c7a70f2d031e2128e908183539430740bd85921b8a057c815028502b640983448157205479140a985f625f204ec63b052d025e2fe85ff011d024e18080730dce024c27783530696106420f809705f610943e185fd13ca2c2c035801b0f42464c79f822b013a34f42c784a50c6a04cc05481f303ee14a4a6c40a98ce602860dd8012813b0c0403986e70bfa052404b841f084a1f0c1a9841905f6166422581a3017a4de4012815709c5024e18080730dce0d4c20c841f012e08bc17f82fb0f7e10941ff88b70a9e1d9c3b084990d0602743e1875d03e6024a04ec9e50f420dea04bc30100e61b9c159409397b213dc0098ff1215206cc8464091882a004a037c2651aad01b6036806e8103324c6be8c9480fb31841c78b7a80db20840368397071a2dda038cb7b072e3062037cb7d18c60e2c60d406d8a6e3042035c44d0dc2580a034c7990775018e03190672122071c88a406389ce42340ea902a80c31f9c87d405f82a605642b7811f0d8d017605d82c915a256cc24c82f480b702ec4ba40598cce206c4f78ff2808f128c021403ba946068a01cc17d00f2180201ac5c90bd900b60178496804f13b424c810311d60bda000c05d1bf2009c787803b000202a4739802d1b1a011c725402d804e017c78740018002389402e8df9021a009c787803b00e2229c0008e2500ba37e4734800e804f01740168059006a009c6e4805b00723bf471a8f4080b300d40138dc900c63c0c02d8d8d00723bf401680011c4a0164a8d8f5f09d2392c0f38f150f8a3c6a01ac02d004e37240318f0300b636340008e2500ba37e4086803500921a0433f867d09fe148c78d85b308c6248c030885e804f018c781805b1b1a0004712805d1bf2043401a802d00723bf402486810cfe19f4071809310ca217c46d8923004e13fc037846300fa117405481411e3e01b4739825b02f6041c13e8ebc804f19fc34080011c4a01746fc810d006a012402d8d8d0126217c453888f10ba018c781802d00b201a4035899f295e07ec22a84ab04d2093c75e91cf004e02bc0208ed680d700b40008e25006a01746fc810d00b63634024867f0d02024c4308885015239cc218951a80d319fc34080011c4a01746fc810d006a012402d8d8d0126217c49180e300c63c0c01680391dfa19f4037846300fa02a42cf8f1f1ce602b437493d680c7016c6c680011c4a01746fc810d006a00b401c8efd00921a0433f84332a263c6c03495470b3e018c6e4809303a649d2031c06b00723bf4219805b1b1a00b4a898f1b00d2551c2cf80011c4a03f4a2c84c700c60724725406b80b6363401680391dfa10cca898f1b00d235d407080ed01c6516476b8dc909c20284312406380ba37e40008e25133e229c67a806280d30004712805d1bf2043401a802d009213fc2908dc901c6024c0e9806e80b70004712805d1bf2043401c8efd005a126402c8d7509da040c035859f18da23ac27f82f70e6a04a403488991e3e248403e8f030402016c810407d8cfe19f4241845c80d700b408180391dfa13b40008e2500ba37e4086849900b235d433f867d18da23ac27f82f70252352c034889901522484739846302f6333c7814069805a040c0be858280bb00e477e858900b9018e0558061812a392a02ecf0f00ba363402fce4b007600d401680011c4a0124340867f022a025442f88a700e206bc0e481c51e364a446e4405d807600047128e4b00ba063c739403b8b3e00ea02ec9e100ce34ba02dc10309da10cc6ec84eb0a3e145c15d809c807700b401c8efd000200ec7124035805a00e477e80011c4a00dc01a805f00c2016c6fc8d8d031e39cc05485891e1e17142cf803b8b5216ac78d84351e0500b6016803b1e1e00e477e805d0c56052a02ec0391dfa00ec78785811e2900b601c8efd00763c3c24d8f090002389402480590d0219fc0bd8e4b022a00b46c68035012a217444c80631b9203e4047805d26c237e2031c0011c4a04540e2806a80bb19fc34080011c4a392c08a802d1b1a00d4024809510be3c2407780391dfa00ec787849b00b2021413488750666123478f402d805a063c6fc402d80723bf401d8f0f032e3c5424d88a101fe00047128e4b022a012402c86810cfe00dc09488631132228c048809712ca3724023859f005a3c6c2d9862f1e06131c10080bd0daa08fa016c0ff005a035a023c0011c4a012402c8681022a00dc33f8863012e372409488991242024433e8d4b299a06bc78d80d90da613fc2318f02807700ec73980631e12017472580471bf2122ca6f404780fa00e477e80011c4a016472581c51b92011c4a680690bdd01f601b803513f237e202ec0630002389402e8dc9038a392a031c0011c4a27d4784803b1ce6018c6fc80811b92017403e89fb1c95) (ReplayFast.packedGroup 6 0x40e18696bb057e068a07ec02d074a02440b440e1903e013607e806c805b20e43e8809102060134016830d01c2485c09b96bb06920d1c0e6801b29ca0dfc9e3871d048a03ec0a289b92c190736212841b05be397209bc13701c2040c0488677106d04de2a8854f068e04dc04740e181c205862a8854f01df0d1c1a4808e81c30c3407083a11cba50bc1a394270e160d242c1808f09324ae4b5e40e19ebe040c048867328161f44749804d08360582048c09107da4a6a048d5ad02060724a0580ef061a0dec1bf884501c20242077c04d061a03bcb98972883930c343e8881f0e2a150a081c30d0fa206dc08181c682d3013410e410382d24a6c1fd841b02060a6414f81c9127e0ae409d81a2839305a494d834707f505a6965804d074a0fac10e4103874a01341a4821c809b0d3c1a6804c81ef31ac6788bdf19d6336c0c48cde809b0c340268093021259c41bf404d861a5af419a804d112a301c8a2404d820e013201ac66f1eb2299a016c30d008200b440587ae805b127c186813b02fa5aec140808f020601043e8881f2a3e180401a85bd02d2071c38e802d01ee4a6a016c02d0875071e186837e838b22543b940eb893203aa060c01300ab00340e28cf10cf204c4313968719be336c6358ce319de156c25788150f66071c0e48ca3018201541f88bdf172230c492e874f051a1cac183884b19d50726b438cef0f66189c67188150cf2337c3ec855b18d604c466d830b039233a4b508f6719d61b1433e9383138907263d988150fb2156c33d8723132625045ef41c7801a33bc3d9862719c6190c2ad8dd119ae3b1417c96a70e5233ac4ae886f24ba26fc1f88bdf0bba3d2c4a0892d0cf62e443e78ce8838b5a1c9a641bf90364e643e187e90ba6184c0df863b1eb61d6a0dfd3990ce21ccc3a987c30fd20c5c30989e900fe043a0dcc92b2a1d06de2b186c6831b1dfc9114179839a07540eb81cf1f6d05dea14903682d705aca7289dd02db05e4557416b8532106c1be4169853257fa0b2c7330936128c2794161882a3bba0aec5f70be6100a0acc73505a1054e49596628297101c204414787b61f5a0a2c7f511e1050e9f7863282635b9c3f7863c825300fc230822105824d9a08cc4930dce1dca08ad6c30d2103ee30d81d081bb23d42d840a989521eaa036c0dd0eaa16ea029c05301ce3e7a029cfed01da3de2017c11902622fac0a181191592014ca9581311a0600bc09481150f7e03ec1c1834b015201b443f830b0a2a346207dc11502520464029952b0262340c0178c7701f6343a0a1c11900a654ac0988d03005e04a43f48e8f0cc204545f38c73028603ec6804131805e04a4029952b0fd23a3c33081150262050c68d8bf11a4a03ec63d414382521fa474780530cc22b243df8383069602a45b7838d07162e9a098cac90f7e0ffc09881430e4a19ec254802f0252014ca9587e91d1e190453383c10126051436285a7060a051c148828f17ee30145af87ab0a763bd20a3c81706d2242cac3898d0e9e30120a2c05301265a04aa9402f80a654ac3f48e8f0cc204643a980930dae567455b8773092611c42ab802f16e5050e09480532a5604544418093028605145d887351b2a323469c8c0301f6355a0a2c1430252205c029952b022a299c1e08883051e1cb46468d39180658b40a080610cae355a0a1c12911061efc1c1834b01522ec41c7838b18a504c61c180a909ed04a65648bd500a654ac3f48e8f0cc204542d38dbf156e330c1a58c2918c232e42118cb2823f1b1436b92e5198625bc4b688fc80a704a456487bf00a6331c08c90c914ce0d2c20980a9026214ec65e8cad0fd23a3c320862d023e20bc0a189b50f1a255c7a4411f8fd23a3c32088831856047c3dd88f91975050e3f48e8f0c8218b4441898f0f7220bc47c89bd1262136421e8143023e30920a1caf9127a0494a678b8482630d2c564805317aa046453383c101261dcc36286d71986050c09882152546317a0a1cb832546316a098c12906962b243df8053198e1fa474786412192220c08f8cb91d4a23e2029c05302530e0c0548ac90f7e0ffc27b40a986a61d4c04980a880a704a402981150232299c1e090c915921efc08f8e2306960854b2d89091b5634cc64180fb0c2e195c7a141298252014c08a811921922b2444187bf0c5a047c681950b11ce31da094c12900a62b243df8dc5022a04648648883023e388c39f834b121224344378d3f13be156c2568d1718f2214461c4129822a432456487bf17fe322465289091b56047c69b80fb1116185a029c7bf026235340988129022a04643f48e8f0c824324564817f02861cfc486886f0c2a047c0294143a1922b243df811f17f104c608a81190fd23a3c3208a67078204c40bf812d231e25e49378bc8826304a408c8a6707824324564888310fa047c63e8d3517ea0c2c3dc966c825b1ca4256829a82531efc4418a6707821fa474786410232045409481310f1a0c2c0a1812d1a422f420a1c1310efa1efc4418a6707821fa474786410232045409488f90696305a098c11502321fa4747864114ce0f048648ac91106024c117832f025a21f40988bfd0f7209e49238b5d05161cd42a3847282630cbc148965b248e24243dc82f1190904b63df8bff1912050453383c10f7e0a4465280fb00c2242412693f3156e1d1c6a941298252))))) (q (q (q (ReplayFast.packedGroup 6 0x5022133c289244107863a481cb871a1eec184853c81a30d7470b8316811329a490484ee80bf0e8c09b4055a5fe0cbc3f787e9001a024402f84bb00aa56b442c82d705f20b740f082b880bf1fa4006809100be1fbc044918504cd02463d182f081131fa4044800d0fde024442c82d704aa0ae2048c7ef2c4233aa044c0130fd2017c006832f0fe20244635814101120f8c5ef4091802621641788141079a0226a05904880bf1fa40068091065e1fbc3f887d30f3e1e441e0884507e2004c068805f10b20a5c16b82f10572050412a8faf2a060d0a02fc01317be31ac675825500ae336c1aa8c6b19d6004c5ef805719b6050412a87530396017c04580892ad240d21aac81b0bb6335c0098c6b028214ec0e58317002634f493285992a9210f43c08ce283974134323954919c503463f7925081231fa43a988e9065e1fbc3f887d310360034ad5801306aa21141f68bdf062e31ac675805710221ecc33e8cdb0d1a083c3428c0f19ae338c06b96e90ab6191c068895b115623e40e58c31070602421f6c85905ae0bc40a083cd0572015c3a4825505760d0c34288ff12020be4927894b0b6e1fec357435f90b2337a1aac7a125e10cbe3d0832f07da57f2197c7f119be1fa440287f105810ca61aa84fa8647024ca704303911a1fac3e185f50bfa35dcaa3813b194d0b4e3a8872f0f9a580c8108e872ad659ea02bc2550e92015a164c217043222d410b81fb04320d1c29842c7860e0c8205ed399175d021e05e808702e6180405e82ab820e0414153c80b0ee507966748c310d462e4205ec173017a079409d8df706bd09d613a82ce84b70cbc1684249975e13540e9ccd71a2a215415f418f86520b1c60941118cde27a41cd838b07a60e6205ec1730b1204440f281910326063c09d8a670bfa010c0e983f7112a5a0460394cb06fa05b45f280bd045e1c341dd420787c20ed20f2c1e5084a2afc03941e5884a05cc9eb81d2822306440888285083604440f2830302e624ac2fe80a483cb044444d841b2b6207a43a993991bee4f5cb8283028223106cad881e9022205d69cc82068223106cad881930592063c0f281e9035e1624092825b09fe21e45278df70dd20fdc2c585790276115422e83f5278e09244018543060a04444f58c1d20023ffc7be84d7173504460888deb183a2fcc11887bd064623dc1289157054e0b4c0ba82ab21850a9e7cb8f9308be3e52088c44d054e2ec40888b171f46117e206839a88bb37dc37487552cc5115640f871b2bfe0eec6c88f191e020b4c6e5444d9f4e449c88c82d31fe9096e0b98193031e162412d85af2d2e074a12dc17303a64f5c12d951a859307a49cf41d3838a379a004c8ef05925bbcb1e966309420022027c1d3009d110e3a984190ee1110640f817103e905f6251817d011d10d6627885305b910c633c80a4885f04ecad4442b8cca197c00d4423903a174c32f87948813153c43d42db874620da152c2a505b64242202c38904e91006b4384e4878b5a1c7774081ad0e02021dfd6871dbd0eeeb4389a8876b5a1c7a543a5ad0e39121d0d6872c5503d6b4380f487375a1c6e84399ad0e388a1c5d687257d0e1eb43870286f75a1c596435dad0e57521a6d6872a150d16b438d5486775a1c6e24337ad0e2a2a19ad68719f90cbeb438b18865b5a1c779432bad0e356a194d68718dd0c6eb438be2862f5a1c67742f9ad0e353217ad68716090bc6b438c9285bb5a1c62642d9ad0e33e216bd6871ac10b46b438d68859f5a1c66342c1ad0e34fa15fd6871a250aeeb438d2885735a1c60442b7ad0e0efa14bd687176d0a2e0768cd484ff11e48c282b707021304261827d862a00c20b1c16320c6057c80d416382c61c9a0ddc1e9263500ee0da81bb035e1dfc01d40e99cde03a4283915284eb5a1c5db838719dd08264c481ba8157156c3a7864301561de43c5820884e712bc94f89bd136a187c3084271873204da012c0251e6d09be5ab841484d75a1c754425b912a5a9203fc7330eaa01fa12cc16f0d1d01fe4f4807f13c5093e1c29197248509167f583c4848308c43de8aa0847f1f4418684cd228908de3968cc3109e2f52112c67b0fce0892115c72d109d08963de87748297052c76e41f199ba33820b8c1710e0903661f092150c3a1882014c02f0ea62124a8880d90e2607c41a380ef181e02dc4ce824100521fbc37540298fa2206c74780290ce21dbc4568571066d07c610b834703e100a639a802923a6206c7ad85012c5e513c0838d43034506360c6831a84430e2c1849612843f19f43a28ae6843b08c44b588f51dfd07ae40a81ea842b1d2c10a4033871e00ca003c7e3000d085614784af1026045caf99253138e10ba105ca3925a5081605d83b3035206ac10b806502660272101c2f52ac907ee09d9299002216520f8c4a1020e023a0f7c7ed0ad507b605d863883d70c2c1ec855b2c46277c2ad961a83c73e247e8405196fe27c40288fd283c31edc40a855b1cb1077e186972883a305f4405956e839f459c00d41cd87b21ec20e3cbb9001a2dec2168b8683172f546388c0a82d33f643144145871204b202cc7f110364e6453385f51b4a1f0c49a866b00b218241cd413781fa040c53481c6820704ec08140fb861a485c3e8881f06f60dfc9e388370e3a03ec422854282070c343e896bb02061ea41a489b90315) (q (ReplayFast.packedGroup 6 0x407c81186ab055202542418bab16f604fc1454067835e04346a5815f001e226444f88b1110e019c87e90c71f522aec8494067928606bc2d980bd00ce023488190d30d561b3205ecda3000a061404a8fac811b257c07681e71f5501261be879517ca0eec5d191172032416c7d290ed009205448864027810e06540cb802708720df45f283bb2032416c8858d1d221a04340af899a80c7010c02082df020e05ec24f808f050258f40ca960080a7009402189a1056500960048043093e02349c940098086041c0bd849f011e0a044ff804100964f94210807301de4e4c87983c500120b7c200805303c64a4406b802500c5014e1be826a8087014c0bd804300ca1dca021c053008602f42fc84b50ee502f6021808d842610c2021c08d008602940219393084a2afa046c04b14ce37dc1099220810b17c414b4053851205f440581d1009643cc10c80a4809705ec20d804b00a6099c20d953f0ee5014e20d804b014a1d4c0828107134201041f1404b817a15b420d817b10060aac0dd9241043606bc04280530096007c7df902b20ce03a4830849f011e00e49cf8e8f0b9658f41408deb03fa2fcc118904080a7106c15592410376274a025c085083605ec155821b0376202c40180bd0ada021c0468043093e0104025808f13fe172c0b6939f2c7a1e4c02990f91fea407484890df001e4dd4a3a4053975e37ac0fe8bf309fe1d549588231120e401c8418fe500a6359a021c2ab10161dcc2fe8042811b106c15581bb273102161558199083606542fa817b043606ec40588030ada0214046849f093638cc43c8e071d1e030c1244085855606640c885f5101620240bd89ff010a35dc37e8438810b106c0bd82ab043606ec2fa808f050200e44ff84b5033206544058803101215b43608773010a3fecb4094cb056e15dc0b840858ada106c0bd808501f207a499593e50ee503e643c810701f102163aa80870ada106c042828503761db40cc8439143504167ad8131247502f605e841b03e20fd420d8105037605ec10d867902e907c6a72914508ae0b7a082c105020e106c1539556817b106c6ed80bd020e04143b940bd88360e0c0bd816d22820d5c05e800906b902f620d817b070602f41dd8aaf001102f6401841b02f6086c92081bb1bb60e0c2b683c102d60fc441b818f2aa22f7c55b8c072d020b641bf87490fca095418287ad067e23fc6d5924f13921cc422985e10a7202f442181f08097043c24f80788093012c02490d9113a416a114c00707fe101416740f9820a03e457f402d805a09c42128a69228906763e185930a8601a40cf819d0e7608a21b2c7e713250a8636886bd1d0e4a220d9c4dd13962c520d8c28f06c900860d982a1036200820d9d033204e06cc7dd4389886a003216ccb95186a0e5c16c437199ee0dc47e641e583ca0c5a0fecc1d075602f20b8c81f02e207f42a1434f824a0b1a197c3cb079e2d92063c85510b2091c0038bb9001a031c1d586272732220c33c8b9f16f600d44c78bb116be2e1c33d830b04890bf631a8476855f506403f424780ae056642a8bb880af004c00383ff02b2015c1238859175200343239399110619c45d887b911f25ccc5cd424780ae06fe1ff8859001a1a9c0df8058832701642fa81be82b32eb40638057865e01545af801302b203ec5b8863508f22dec3a986871736015c1578ba880af12a43a780c50ca24bdc02b885911fe2ecc0068939255e223207dc3e5074603ea0acd5c5173d031e3138bac800f20140ac80c7000e0e5442a89aa82b3031c1c9813790aa313a08ec2fd2269031e1c4800707060ffc533888307e2031c08e924d0326065c9e38137061a536c265413787060d74123829902b1047602a8e8f07060ffc09b835d0c1e01644cb8034818f001c53383f107fe0d3c08e80c727ce0a9a08ec40d081e20b4003838307fe04dc08e90a4869f001c53383f1002601543a98383081a20b41ff834f06ba252439a8474869f207c3e8834f021e04dc34780f900ca38121ded6750e010e260038393072a0e0c1f088550712539407d8bb887130e0c1f088370c3a0d746278ea3108e23a2003c855000e0e246644007800e0cbe1ff83bd10090b3609d85670ad20b3411d4007872a0e245c388590712001c656838317aa02ecadf82870ea632f40068cb30fd219e412e801918c232e466181a904aa18ac19741ab817618ec09d81aa800f21640038389197a44a40064007800e0e245ea8f470c5a21643e8800d2202184c33c8c611966330c7bb8cb887db0804556400790b20e247a383ed0c5a178c3e881310cf200346598c61197250242ad8643000e1f9c4ad8cc3128e16d21f6c62719790d6e1e583cf18150b96212937a808f107c019c3ab01260bfc1f680330602109427f81af05ca0d6c2178047092a4ac415e435b81160d6a217c08b075607ec45c849108960af621782bc85cb10941ff80ef008609ac5ec8ee080670f041f6830101261d541d5800d0316071c019813b02723f144628f2d2c2a0e82019c0930756071c00683bf0e56109417288530346332464a80a700650fb620c83010a9e109401e8e02820319ec3dc810087c75a94b4b436587b60d948f040838116020c03c4355903e5a4c3cc87a10f290b4e7838cc284ef1f3413b42278da20b4a08dc2270aca165c08d89c28687031c6e3432f8dca) (ReplayFast.packedGroup 6 0x86c21e843b026600c200bc01703f608e49388231044908e619a82c1062e0a5c17882f901ae0caa0fdc1fb05b908965c8815982b20a5a00bd0cf2142432c84290bd208a3e642478411002d086e60e8bf31bd608c48ab87bd064d08464018809119d082e005801302620fd2101c4090149002e0d785510a9e002c0778409014a080c1f9400b835e082c209841b00161e6c3d08211009a0a943aa8d790832301c1bf826a8423082c20d8414837b2ee46be82968017082c20d84151e1a082c20d854f0aa201cc209841907fe06bc3aa854b0a42146ca79900b003600346ee8e37054a10d4040841d001623a4082c3bf071a0e82005c2a526f2041408381bd028209a4005420b835e0d5c78983fa840f004c3bf84148407015474741d78056109a026c7630099070e02781c303ae3ee20fecc8f02ba31aa0fdc137186107e601589e883ef0b446278bb90d2e35720f9c741017618ec7da8df109f507c62a3867483d315949f0939f2aa60bf42e0813483cf0ebc9f08635027600140d341e3903a18dc26f84790c6107861c18635040d075639486be808f0c1c02341d19c523f9c22841bb873a4a5c01584270432085c45e800505be01cc0e2968102920de454d818a832b06545ef40ed832a03b45ef8199873a03e20cac0ed1f7a0ae40c8c855181503b6076802b07d65a4c1ce86f722ea084c019c0f3230a1e643d08315252e069c0d4842901723f2c1de8ead12fe036c01986c308810226a72914500be0844044418b862609f20c2cc77190618b4178417d860a24f20bbc2f905e20b040bb82dc82f70a5c1238b9082ef0264195414f82fe053a0bac309049d05161e3814480bb0ecc02e407d80fa0bc20b8c15d283105b63e690cc809f07540274165876e0b3202cc02f00b1042e39a810a81ff022c07f40fb81f6177a0aec02b1b2903661d380d882a300ac574414fa31e0db43798652806f00dc43141218e520a6a059c3d7016504460d7894882071ccc3ce40b58f8622a2057c8130a65025e32380ae81270c2c1b240778f760d3a02dc3b300b501aeb288635273e554c21594d1035255e4384871d098217fc2fe8133016e080c16580310472025a025c3af0c6a04eca68404787b601da01ec257047a02d4723403b902e156c10540338b120ab4728402b883e040c17f8301007a0bfc18081bd0056106401990f3012610940d194a306c60f12015c4190066109401581030806053c3c2938105fe0c0421281bd034500ae20c80330056024c21281f3029e40dc2014033806600ac17f80931bfd00ce01582fb05fe0c0420c842500d618ec019881b114a1d4c06487910f3e06f42cc82f7034500ce0358635012600cc0798419084a19cc01d4033820601ac31a82ff060210640198673007a012a019c06b0c6a00ac17d8033008e19ba019c2fb083200cc1358bd9175e4452081c02b012640da050c1f7014101ae0158419084a01ac09c8403003603263a9817680d74e6c452801a80570c0420c80ef0056010424c813b02a100ae18080ef024200ac31d816480570bec1a4830101de01ac090815d084a00ac09d82ff0eee05f40d38635020500ae064815700564cca081c42505f61064081804b057a19c2081c42502060c0420c80ef05f600cc0fb866f114a1e8408841218276109420c9169024205467c588a503f504860498419001a18ec2128dbd0c560d2418080ef00d6040c17d88b9092259f409083050f4222940e38bd901023cb40c583bf11aa1ee466186c91ac504862128349060203bc0358111ad764d3c0d1410d8cfa355a021c04305a1041e1608c41072e2ea2074c0e9020e0f540094107820e0f44009410794ce0ffc05288a500aa0432074c0e914ce041a074c3ff014a03a4533810d87fe0034048885907860b3a083d5ef18160f2c64a41058c7656a201dc03b002503e610983eb0126109a079c0ed04260facb49839d11960df4079871d0f5a45d407c8f2503e614ac21d863b0b1e56a207cc0ed07d65a4c3d08313073a232c1be829f01e60d54288858108d103ce07683eb073a0df414f871d11965a4c18a83130f5a1e843cc92ff042620e48ba80f303f207cc07c85d1087618ec192858f088a068cb3f936e81f3108c33740f3acfe036a076c0a501d301547aa40d78ab60892061c4bd2aa502f60798efa812b0e74664408d970e0b3c61488711981021e16b8c490d2e355a038c76b093247c2033cc8f19060bc460c8c7f18f62f340f08c6080c71e7c3c892331f15014e160825b26720dea025c4250141012616782d107b60bc2021c0f50019009e000836e801740c47c7800b20cd009603882f08013190441b841c800b05ec0258043020e127c4d08041011e27fc1348281001206bc01287f71012200c1a8807900a6021c1178a67007e0b7c55b879500c6009c024838303320adc21c827f12f60d841c0859b060a10f4033808d012a035c05e800503ce044417082ed02420d6c5ef40059bca396c73084070242057c0078bdf067a227c175800521d502f604381af018602f206bcbf312e637aa061c08703ce04447d090151fde098c86a40bda1ae36bc80b4095898a025482b90290222181482c4095811a101c05e82a9012a40fa05ecf87012b0b545ef408d96f20cbc5bd406799da019c82890712092395c83586ab1765019e6f28067200a403c80990091f02))) (q (ReplayFast.packedGroup 6 0x335c0a480470222004c8648a570ea65b7401587ef2cfe40dc2ab903505121dca0a4c1110026011c66b811984260fbc1d781d682230444023c0471a29044666b8111195a04640a48d03005e00340658c76829304646568f5b19fe31dc5f580c507ba26b431182a11a1d04660328d048223335c02392ff1a2901ce1ce805b0532485439a811d0f420c443508072808f20f40e981690026011c41e81bf073a00ac088805b053218fc106811d2946086c79b80730dce2afc08c8149101e19dc20a41db873a00b2088c047073a00b415f81690026011c088862b073a4f1c6be972117d631dc5cd8c39156e0a34183929f0a1e343a088c047073a05a400981bf057e06a40d3811126f21dfc416837082d3011c105839d042620e48ba83eb252e03e407984290351022604483a301f9021e3e6839d22ea0fac9e388cb15f60df2023ccad107a076c043821f044a30e463b81d319fe00ac1148b9b0e6a0ecc0ae8d0f008e340c0c48bea808f33fc1148b9b0e960f6c3f082bf0f760e3411d804710d215644e39685255a210c68280130c82398c0b4871d023908ee15f83db0c5608ec4e3915b1d3108ee3f09685255a3414afb801284530f6c15f87bb071a1cac9d186c90b3a0854929862b1a0634144e795f7255a004a112cd7d057d087e15f8853001a076c0438cad057e1d5441e8c3918ee074c1c687bb0646343433d821b17360a3c9d186c90a12242431585590f86087210dc755181e1c4c03942118f8618d42b2881d0fd61b5c181880c83b70afc105834b1af9039e07381da841720f40e9420787662ca2102cbc106360e5c5ad4203847626542c6854280e3207403841e183c20f9c1ea8c6a84031d4c3f4825c83ef024463541e187a233c20efc3f91a9d073e5af8bc305721a8c60141c3896e1d0420541c184522e4418b838f194506fe20d8053835e0e741be802b00a6109a0cfc39d033e0f040eb419f8782109421082df06f906561a282d083171094177415590aa3252048c3ff02aa02440064165841e05920aac15500ca4e6433881bf05e105e639982ae82ab0bc44418c8d2732199c32083ff00fe01940aa41738dae223428e877282ab001c3dc810398ee31fc47c8c8280ff4e6433686671036006495889e9096601fc3af81028287299c1b083f2826b156c098801302fe3c4c3208a6707820c2c97088fb25dd03d693c86bb25b1032e323817f0ab61f64185814107b24b8447d834080bb18ec05d82131c4204e402e40c98746077a05ec0071ea5021e65683091829014e48e82de809f013c02940718d0e40bc2a4406580e20194422939e80cb019403887f10fd21e442b2863502764f8425f8e710071019605e80710c4e1fc43c8881b0c6a27643f48753019201940099553010e0d8a032c5650686019494740c98c6a491205ec0710ffe55243f480c9017a0ecc1ab40bd8e5e01543f48791017a0ada064c0710ffe55243f4835701920544a13855680e303d4038408b894259fc2ab407180e21f3439795490116220c1ab80bd82a2209c42d408b8196050a038c0bd1d1e01c404540a9995a32cc65c80a91985022e31a865d0aca1d4c72195530e12130c260808b104a166c2ca87c31dd239c46fb91b92049022e0d282c32ac901c67478665017a1d4c2b2863500e21f0c2cd80659c86554c38484c127da01944124071817a18d4747865d0cca1d4c1a185950cc2159472195530e12130424e807080cb022c03240bd8c4e004caa4813501ea206c7219553273e130c32e815502e607840bc808706e2062c2d380bc83170dcc1f941798026037c1b140bd82aa1c2400987531036021c1b89481066247c2043c709017a021a0b9c02b005e3f2cb4041358aca05ccb718e430c4e554c0328709026a229410c86db088504d603293e51d8503d62b281352aa500a6015802881df00ac052405180a2004a06ac2f91d72353a028c0a125260142058c2012e05027605096670701021e6e78ec280db190420e966f08b5013e0e1804f1f82070481c405182f20142029c0530b59016ea72806d014a238c1408dff00b601b4052802b053245d440f873512ee07c2036d2ff06ad01a615c80c50575016e40f917505320e9c08e873500da004c9bb80b1005605ac10392150f321e840c58069082a10cc411815a80a71f047a2404585e20b3c6138296807b18ec05d83b3008a388401e813314ce106404e40458c76084c102403d87661f0c31d80bb1c4204e4099805b0bfa112c0e740178c7602ec3a0803d04ae113c099823d0651002e1e0854b0a9e154400580130262005c1f580ef00e63164200800d1f8a0efc77680f507421ca41c5807a802f002c00981310406082c2a8854f0216556c3aa835729c2005c002856d008a0ac45ba40178a96002c009820b021607d49bc854b0016004c1058551021607d406a87552ab60d5ca70941b0a4222349288e130e1e207c09880170022274c3e180870ff20dcc02988030a85014e009854b03ea1fe409880530449021e2c781331329014e0ca828d0a9604c4008862b103e0f041ba819f0a4a1664390843d03ee021c029826503a607ec4e5821f1daa08e2029cbf31bd61a5c02940178016004c105854f0aa2042c0fa80d50eaa556c1ab94e12836148444692511c261c3c28d881f026206a40d2838306e604948ac833304d208449758149002e) (q (ReplayFast.packedGroup 6 0x347c63d814f02fe1f6c41a84b106421ff4666815f105243d458086911a45016614880650e9e031407a82e30a263dcc1268058801f019417c82c10fe20274023873301720aec00792ff21e65b7422182cf171a0ae4009853b01e9003e3fb80b50572027402380b9062e0bc418382bb00ca06bc00782cf021605ec05883910655003e1e6806501320be43db838525f205fc1d68909121a23cc6d5886f058e20d41ac8dd5001d02e633380b8813b3d6c3f8806505f20c6415d809d062e4bfc87996dd059e0cb415c8013010b03d404283dc813b0bc415c83ff0fe21fdc04e829700b610c41f988a4813b0c1c03282f9095a205418c82a30e5a39941c882d704ee0caa02fc0c900bd006604e801881cb1ca4391872b008e323400b8b7a813b02740c9401d8fde0eac072801c81ff0edc0d540ed8fb636d205cc81b050e176a05ac431002502c62b1863b0f9a3d9c12b8e47036e04ec4f6407f8c7604ec032802b023200e44f4939b00fd00e60158e71157e00e200ec81b041e059400e40af8ea600acb5240ab8da22e246ec814c80c71d4c0158a5702325b7410983ef0fde109cb3f90372016018c05585572d4a113ca8640ab80560544a868772813b4e64335801880530ebc08c8028810b1c8429d844280ff19c4747405799660e3461e4051acca2f5200cc01914cd013e0cf8bd880832adc13d873c80334e6432088830ea601941e080411f7a04c41008057076a0064023805100ce1c8439a804f197232f41678bd518c232cc1d281690fce02aa033c6d7111a505c24991f080a3011c1da833b00ce01fc027804d010a049402880a10c560272028c30b008e568c652805117ee2f0c61182b881432434929886f13823d243bd855b03aa0b0204ec0b501fe06942ff944f037100661da833b0032019c03f863b070e0494042c30b0142021404e8cda81432fdc5e18bfb0572300c3f387bb0ab619ec48a88f3058d02763a7808519c60c5c66f8c31039633aa042c2910c1a312416b87bb02e901fe6518cb917aa30a41698cb280af01947de833b040204c49cc86411106015c6518cb9197a0b3c6608bd518c232cc25780070f721c8c47c8047003204ec31d8cc3034e39941db8b8680af08040988fbd27321fa4441875300ca015c023813b0c7603fc0d280b900f1015e32084c7009e0edc09d81a3016e043c2ff85fd2d2e06e2028c32b1a46300c67486230489013e26381c1009a0144027832b1a46300c674834d0c460d9c12240518efa0c2c08182f0809f1c9433d804f062e0aec12282b8809f18b43dc827911f22ea2026c4c71a3e0be46a38c8317f612a43a78623135d010602083f300ca042c010830d07460b9416f837e80834e64032867100fe011c0fb86411106050c0208815009a0c5c66f8ce918620bcc3f3855b1e9a19ecaa1404d82864e64032867100fe011c0fb80130c82220c0bb8ea50c4618b4003883111f226ec65c8d39188223d408583070b46015a020c1f7002601946998ce31886351c65e92f7021623fc5fd8eb5175900d625680bd02410086010803527320fec0204011a7321f0c009881f0f3e004400d940b01da10542bf819b009e0134406404f810a13d40234041804200d400980410412013a020c013131206d2010c00502160084020867300a202744bd87c30142166204ec0510216001401080410ce602bc04e80a18efe028204ec7c3103e4e5c04e805f0eaa1c7409480b0815f01444bd40858b2a066c26a40518216001401083fb00831d543e18013103e0154533888300fe056c406805f0c260f0402386b1271a1b14199955b03a202d42cc862b0e2a06840fb817b03ca073c14682e91726215c0a08d3a80431f0c002810b103e153c2a8854b00424e6402a8a671106147428c80cd00f2256440686132836494409c81131c2602d414f83770405008601086730026502c20a4021883a19cc2a580470216207c38b805f2816002c0a580d1023900160028a67015e49943398050800b02bc00981570216001402f812b0a9e152c0c5867323521474446926524a2010444b8021010a0ce40b781a106e210340c7820504aa0b62042c39b010a0ba41cc412b8256062e9cc83fa8257001402f812b0bfe17f446e86b1038904ae3398055000a05bc40f81a9034a0dcc095416f80aa207c2c285750f86068c1b9854282af0014057803524ca004c02f84151df63d7c6ed877281db09bc00940af9f7a022405788030b9502be085808901a203b40ab816b023a02bc00c804682d7215406bc3351a9e357464a8d411772035c6274157821608e416e40af99e20c5c66f8c3118d633ac6718ea50c8a156c057411d99e20c5c66f8c311546338a085d21500b6042c9cc95ab0466064c01a410ba9ca0e9c085818b02d5042e2a0810b0e6a48543d0805b29ca172c99b93811b7e2adc3d687990532207c08e81f5006a055c406880f271a4f2c21b876513b9055e2fa805a823b0a641d3811d00b618fc0b781570bea25620e4c0ed17a905a65ea828d170d05261ee8bde826b20442ad87e722a25ba204cc64b05f1011e02382be80b31d5c8c54047808e0ffc0e98059100a011a02ccc7711064e640328047000e01647de866d195a0c2c68286231a1a33fc5f5867b0489016602380652732016433880131a06220c3f48d051a1a04d404c8cad187204461d181c8808f) (ReplayFast.packedGroup 6 0x8400e924d0d29007600792cc802b004c00a801d05f20b0416780cf05e1007600a80131d72386442a8cdf019e31aa00ac00f083a004c1688d4f19e235046648007028a011c9f78d5d0cf61ee400a8154803300343538019001e0bc40aa8c6a8033158c3e187ed0032007440f810b11e224d40bd8313005e011c01a818d0c5600dc014831705ba0cac8da8bc6806f003c1688c4f02fa357201ac243007d00be31d87368053003c31681fb10aa36940be8ce8803b003c00e8cc91946007e42a82ce803b003c009856300321f0c0bf801d05a206543f092a7003e0f2491c80470c563cea00fc00f05a20ed4487874500820b5a00ec00f0026158c00c817f03c21f0c00e83b524de24249298dab139e007c01486412bb227344e98cd1189e04f46b187e525e500a600781e102fe0ed4937890911ea00d442a8047189e01dc9cb401f801e0784678864d04ca0104675401d801e05fc2b183c92472011c315801d19e219346cb401d8ac60f24023813b0fda05143208da504c1006606a800f80ca003c006802f0031003e032800f003a004c00f803725fe00a401c803b188632f41c681cd11f6456cb0c8bfa807700e401b92ff00560074009800f019600ec33d867d19825834661403b8072007c01b92ff003a004c00780cb18520c1c2ad80290f66019419d802b0fb2167c09a878f008e240c4f492ef0ce20f0474f4039806e00a43d992ff003e0074009800f0fb201946308c83183205fc1c683090ab6191c30c86ff0df600ea01bc08b003f0074009800f00ca007c17c8029062e024406582cf00aa0442014c06505f20074009800f25fe0b3c06582f0803f04ec18c801d0026003c2cf87f700ca20443d98859006e2b8c6718c8300564bfc1d780290072050465e940b175a0c2c1ec838f252a0a3c03090030002007c0b1904f20c62424486826d025e35cc2d088bb01cd00de3d9801d0026003c3ec859f0fee156c323803725fe00a403f804711f23d3403e895d12b6586c0a08dab128e2e1c5ea85b9046e414c22987ef258a4b1a01bc8590f6604ec00e8013001e1f643fb81f703d6017c651401d8fee06bc01b80c110b2007201bc00f0b3e1fdc031401d857200dc02a82cf062e0bc41e1830b0fde0b5c00786f90c1a0aec0e0801d076900de18b800f00ca0be42ad859f006e0a5c1d582b900b21f44ad68045059e0704034832b0f6a562c1784069ab5a0b3c2cf87d1062e0ba405582d7073e0bc202cc037052e0c5c15c82e9051a0eac15d874f00ca0be42578815001e0b740688235065609dc16b8f0705e1011633d867d065602ac16b4037801e019417c855b102a1fdc02d82cf02620aec01b80ff0f9e011c195867b0e4a1ed4178809312820ae201bc7f700b60c5c16e83b505e2019417c87f700b60b3c18487b7095e003c32187d90ab618640c0818305ea0f0c2b986ef11f62a041a0813f05720c248cd824504a619fc01b401d85721fdc02d82cf0f920c2c3e7801d0656235416b400f80b23d6c02c87f10fee003cb6e8430801f01d415d80591036003c16e87f10ac623c42f68305008a019417c82cf002605fc17883d9057602643a9881b05720fcc034829103b20f740ee81ff0e4204f40518362808b019417c87f10ac623c4167801302fe0bc41ec8029015e0ae414b80450c761d3c1ee890b008e1bb4b13407580b21fc43fb806510b201d4009809d25fe3d6c0428c8318c22f3407283dd18f5021602c87f1013a43cc7ad92ff0fee216403a8013001e01940588c43185230f45e1830b010902c63f88f5b25fe00ac00987b31022206c3e8813b0bda00a4182830f015e18ac31d80470e5202c40b48cb301722f540a887732c5a4594661970901c60fb205ccf5b015e18ec1d7813b016a155ca278219034502c673d80b0816b04ec3e884990de902be1d7813b1eb600ac2b19239034e17dc10c88b5015e5a5c3b940b180ca2e7c5af8bad01ea0f7429d8151131d02763fb80590fe2216403a80130ac6003c0328c3119c623c46518f5b19b602c45c8809d029102c63f8856311e2328c0328ce30e56052203ac1af2dba030202cc00f0fee0b0462087b306be019469982c125fe018c014807f197231fc0098ba900ea011a007c7f700ca1edc00780591a66216466f92ff00c632e463f8b8d00260e343ed83d902fe49bc485890924a6094447a8dab12e2270418f8321106a0754116815f008e02bc12b86c51a721ff439181ad100e1a4204ec7290e46011c00b8ce880b3016418c808b8fee0d5a02cc7f1001e0c643fb875300ca4bfc7ad8e8f0c8201646598cbd17aa02741d28273170e5a640458d78813b1fc497f8bd500ca32f46308f5b19665b7400990f307821edc399863b015e110c362853b0aaa154c5529279198624dc580899912d633042fb81390e46045202cc7f12dba004c747864121e60f0497f8b8d1eb6003c3db8065071a01645fd8bcd17e2053c0bf812d095e1f6c1cc926f0c3202bc48589090ac21b1412888f512e21ff419088290bc6059c87a816d0d22300a02cc00f071a1fc4b6e80131d1e190487983c125fe2e347ad806525ba24246d58059098e04b4641804d25ae119c6a44059a1e60f0400792dd121a21bc48489711b5623d4485924f12724754128838d0fe25b740098e8f0c824bfc5c68f5b0f6e01940238733015e110c362853b00b2)))) (q (q (ReplayFast.packedGroup 6 0x65414f829d0e321f1c02983250cfa0ddc066813302460b5c3f9940a803b003c16882b90e9a001402782f1066e5bc44e48dab0136089c16b40198e5e001401582f1000e0c8c0ae83f70e221d5416b96d3057603ac41d82970572003c16881890582398c9888012800f003c002800d12ee0efa002c00f0032008400780190026001c5ef8cf1000a007407d8ca318d60a4400f8a4b22c6336a00fc00f000a007407d80071e6600346358bdf049a095455b8cea803b003c0038cf117be006400983e9062e0014618801d19460a444449253139e214c006801f0e6a00a466d96cb0cb6011c315903a80531954956826503f9007e0078007062e2f7c6788c31003a328c444890b06120ed400c87bb00260fa40028b91056e1cac13c800109ba18ac253865b0b9900760078007186200146788bdf00321d3418b854103c62e44023828d10a613240068ce90fda172a00cc005239a003c0038c6b062e007461887bb003233ac5ef8cf1000a337c07b80ad0ab24ce200ec00f003a0064003800505b603ec33180f6803b003c0038cf1003233ac3ee867d035e03040028bdf062e2f94651801d17220704395801f186207bc66f8029121626f44e5965b2d061df466d9661125900a60078007000a0c5c6788bdf003233ac33e8ca3003a2e4439584dd094e554a00fc291111226941dc890b0c8218acacb84dc803b003c0038bdf19460a44678801919d61f7433e874d062e00140018cdb003a0ed46188889134a242c32088d11eea011a00ec00f000a000c00c8007035e03040f780f68033001c0d780c1000a1d4400c8735003a000c0334019800e06bc0608029000900562648046800f003c0028015003e001c00c8751005e1cd400e800300ce0292001c663000500be0078005002a007c00c80a5005305c43849552803b18dc0e14019801e0062003c00f003e0054003801990aa358a003c00f005200540028855000e00747978019001900760028015005221540038035005e007413b4035801e1fac797800c805f003c0028015005221540038cc9048e35743498c4f003b003c0f48004800f003c42a8751000e078c00e8247008e313c146802f04ee3574264874f018634aa017c00f0fe60bf2014c00f0322005200fc00f002a0644002801f239a001400f91630d5200bc31a8028805f003c05240298fda17d444987c30efe1d6a00fc01f000a43a4007802185fa001200fc00f002a001400f88551992350469587431929007e00f863507c9007e0078137001e007c42a8d40803f003c42a8d2b1e0e325200ac00f000a0ae40528015003e150434294e501b2398c15d82f1003207ec1608f0705ad007e0078015014a0014167800f05720a4416883d30e9a0bc43f0830b00320b5c3068255081a541a00cc7350ea2223455b94171b2a1a9424980711255005600782b9052e0ba405282d107a60014007828d05a2204c72195530186011c1788709094e1c44033872d11ca0b5a003c0d911d1001600780a5000a00640038bdf18d600543c48cea802b003c67887e10cfa18340078cf119c60c5c1b080bd038220ac04180151ca6336c25781b2802b1cd43aa8c0f132222540a94007801e00641b08be5000a1fdc00a800705a20ae400f82d705e2095443583370eaa18340598274803f003c1688ab719a2093419b886b05e1001e42a8789001e302c0038d63001e0a4409389d3192a04f412a87e521f5006600780050fee00540e480190042007c6644021801e00143fb8015039200640858159000a1fdc00a87ed047e072400c802105ba0bc418383910b960caa010c00f000a1fdc00a87ed047e072400c8855189e325418383910b96357200cc00f0fda0c5c6788ca30e9a042c11f8b9118620a342e58ce9099200bc02340058fee00540108019000a328c0858b90800b1fdc00a80050042006400f810b10aa0a5a010c7f7002a0014014802110aa0b041bd82b90fbe2c5414889c722b6490c17840218052001c160837b05720bc4435824d004100a6007836117ca0c5c66f8ce317be1f7c2ad86450e9a210c4e489c723f6456c7a68889008e30c401481c122c233a40808c6a8053456c6528c6a8033003c00282a3039200643a68cdf19c6328c32280290706034407e929b278e31ac1e097212de22adc4e58ceb017e03da014c00f01120474023873302f205c407b4021956e095416b40198392001400c82c106f61f7cb8d89b3139609348ea8ab705ae3ebc178401990aa00160078d4f1a82156c1688cf1000e00140858cc9192a1f9c18583c300320e2c6a2800f05a21eec3dc8c4f0f9e357200cc00f06160b4400393ef13023574695867b0e4609146054005801e353c0028641186e003c6a78019008e0b4467880c7066a00a46b18ab70dae0084ae381091c0e2bd2014c00f181612b4168872b19e2399464a4021801e302c00c838b008e0b4467880c7000e353c0108d63233208ac01f89bd1c5d00860148465004100a62a880d30a6900860078cf105a23a1c03c803f02d500663aa846d12522adc36b95c71d59001600782d119e2031c6a78d410ab60014664801927de357433d87b92b16325200cc00f1a9e35041688007008e0e2c47c80a10efa13c41e080e8800b003c6a78d4105a233c40038005008e23e43dd8089189d0016007800519e218ec9f787d501ad00560068019002a) (q (ReplayFast.packedGroup 6 0xad408b924b014e012404f81a51c86276c092804709ae090200ec00f0032000c1b08007004e00145dc85fb175200ac00e9683173e159431a90e918b201b40b98265176500760078019004e2ea45dc87df00060d842fd8a0714062dec00d831904d60c2400087bd102e180c4e489c710a215748ad855f06d249bc14a829310c2061c17e401b801e001c00c802700060d8400285650c6a0d2c1358c19189e310416e8b7107b606c42ec8c3d0056494c8748c5902e6273c0368c2c800f003c0018361000a001c0f38fc4800f003c003800306c200640e3838f00020c2406e8309071e0a3c46f89bb056a276c721804709ae25ca00cc735000a0ecc00183610032006c0d7801c80330ecc0168018803b003c01382fc8037003c31a8027000a004c04f801d003500b6109806a804f473440e863522c6009c3f689350bea224c3e1877f02362adc3ad402983660ae2013c00f001a458c0018361000200145ac80070e4600a464a8d2b005a3f14237838d17720ecc72180470952302c3a78026805b003c0f440299afa001a001c00f000a000c00689770741007601586352aa6534438881391dd21802001c00512ee390c0014017a6222f52001c00f18c2000c183831919920004002802b002e004c5ac87c30aca18d400c826b170e33ec9568cb322c63164036817306390066007802b07660ff445e82b305f9005e002802b2aa64e7c8e690e92d023b0c32082110d8a14ec0544003800a0d2c6144001801e006400e800d0002214c6ae400180320074002800103b635f40014009801e077c65e4003801e003466480050006012c3e78bb9192a0c2c09d87b306923d8c0164003801e00143e78bb919923254185800d0056004c5ac9295121258346d58d6325ae302a000c019003a003c6be8c4f00023324001838d001e001464a8b011ac618346054001801e35f4001800d0f6600141ce805b010e25dc6058bb9003e004c6a7828d0e5600040df8009008e07544de822b1166358caf48d2a8013003c009881f0f9a3cc40b68675058a0a92001c00f001a00247e281051afa003c0048fc5171a0014015800d0f663504664802917720ecc00b8047005e000c69596a71a9e18d4aa994d12d2204cc419402f801e350464a87e71992004c0f582fd1a9d000e0078c950fce1ecc002800303be0e2c0278eae8053003c00680091f8a32546a087e719922e343d988110e560a3c0148013006a077c2ad802f1e620e2c5ec8d44805f003c6a08baf0cde00ba01ac00f21d2554c69584a70762003c002802b1216561cb2b402f801e1ecc408939f03be00d42ad88f912124b6c0174035801e0ec464a402f808e5a846b14029839a4a1c94a4009801e0014015800d0f660ffc1ce805b010e25dc00980090ce606fc014800121f242b40788d7d161a2c2464a8c4f1a82302c5dc8d4f060e025c17385e50bcd00a602d8d7d003f003cb04401d8032007c014801c805b0e2c5ec82788053003c408800500561cbc191803f0dbe0fdc6ca87110eaa3a1c11687731cda013c636883b1b0600a4315802f0042313c5dc8c0b1ac634ac6a083970e560a3412a87e508b2142c86e92dd01290086002802b1b2a0084016872b0fc200140158d9510221eec1cb80351a762fdc68d828d04aa142c43692dd095e32e43d28d32806b00140158d95006a2fc469280ad0ab6554c68f4035860e5a0ca6089c8805f003c002804f0eaa00ac5e68c9516f6009463d8c7f183216743278c61073a1e9407c80e11ffa182a014c00f000a013c0148c9516f631ec63f843f183100a60078029189e00b634f8bc28053003c00287bb060e00a46a08bb91816358c6958459072e09e412a809521b900a618387bb00420e5cb5b929e80432ecc5cf8b5f03122ea200ec00f003e00640028ea5188e357464687e1060e007401580210052351c0168bb10e6a086c6ca8d231aae5a148bc89c90ab636ac5888d38805b003c0148d471aba006400286c9253e33044da839d01f2452c6018013139a4862014c00f003a357400c800500522ec4364929f198226d41ce883701f2452c60186412432004a014c005003221dc3118c0300f601cc6604021801e001400f8c8d003a35746238019004233041c68829005200b45d883b3043621dc69180470e9612a40138c02805b003c00f8c47191a007401080191aba330441480290c56001401585d924a6273c2b2802d0cb64ce462c806d02e601ba016c00f0032007c6238c8d005a011c6ae802119821764485828f003a20a401488111a4608443a5810d2ac100b6007801d004200646ae8cc1105200a41c6862b000a00ac39989e91b2a348c6ab859d028e24cc69c4029801e0064660838d000a00ac6ae8d47069a27a4691803d042a2ec2010c00f0c5600140158d5d073a1e9460180f9069a004c399964b13d236545d88d232622355a00fc34b000900760078d5d000a067c1ed8cc080330cac00280190696003c00283af005a010a00cc00f00321cbc16e8005003e1c743888323001a0efc1ce86f10039007e00782d105721d34002804f05e2006416e801f00421d543a8833705760b5cb78818913920b046d58d8301da0032010c00f0e5e0014191854d0085007e00782d105721d3417887e100320be439782dd1026001414b801d0eaa0c8c00687cd1e620efc023881f010e12b439685490026) (ReplayFast.packedGroup 5 0x5744f480131a924c4468f4015800a000c0038cbd00021a2c188800f008e000c6a78007197a2fec3a6800105f22eb414684c9188600260ed8004800f003c00180010cf600141b080150616001c6a782f900121ee40068019175a0a3c1c786c90bb214243158909069615643e1821d1885006600c804700060d840038009001a0be4000868b000a0d2c621821b071a013200cc00306c2001c004800d00322eb405d801b80021a2c002834b040d00660078003002a0d840038009001a000417c87230f72353c19a8005051e0e3c36485d90c56242c0158733069605744f4825111c2310c6a48d1f22ae0ad4ac69586800f003c000801905a21c8c00d80071816007400983dd130234aa00ec00f0032006c002800718160d845ec83b305a2084c02e81ed045a04ec1d48c4e800f003c000801905a21c8c00a8003071615f40078019000e35042b1800500360ecc000868b0fa204ec0158347003a085c10c82c9011e008c05a8197118d007600780050696003400d813b068e0ecc00c80071a82000400a830b06c20d245ec8c0b034602dc04788d52cee358a003c00f000a006c1d9800100320b443dc80150616000c19a867b0b3e1f9c2ad81eb000e268c04f8c4f12b604ec015873503da011c7a68c3702c258a200dc00f00322ee4002804f001e006400d8d2b05a20e3c14780010e460054185867b06d2242c4598c0a8037003c00c8003000a006c0fc838a8037003c00c82d100021ee400a830b000a013c13c4019801e0054185836100060cd4000867b000a10b41ed87e1001a0d2c00c87b9003609ac015801d2d0a009c4f480470c5a13e43648869175223ec3c48b111765009e002834b000230f4b0a8b9e803b27244e389a322b621a4303836a8037006400087230f720054216800d0fc20f6c185867b000a00f4023862d095a086caeb801b10d20dbc4e3968517e1006e0028015085a00341b0803d00020064023821b095a1c8c1a587e10cf6015c0288649036500660028015085a00343f08003000219ec00c803d008e12b400d8725066e00a200dc005002a10b4006821b0033001400a842d001a0d2c16e83db0002585414b401585e2006400a80051afa0d2c60c4019801e000439183610006001400a8bd9179a222403d8081030a088401e8b7a802b003c64a4007801e00141d9838d0632000400181ad1376276c1c5803d017603bc9bb81f3180d000e007800100060d8400c800700360c643de830904d60074147802705e232542b286350f8608744848117107e390c00a4027801e000c00e828f00320d8400d831904d60c2400087bd000e00142b286350f86087446f89091376))) (q (q (ReplayFast.packedGroup 4 0x54316800b000a004c0df839d06a61b9c141880b0dae20040d7822f0f8609640018449069600043dc867b0cea0a945598011004a041c12f81348017003c0028013037e0e740d7822f0f8606ec12c819f0696006401580150006000434582b30ee619cc0058f5f1cf2105c188801f020e575c4aa4013800a004c00e8199001e001400e834b000e00043458cc918c22f543a68021008e023439a801b0436057405b8cb306a6330c44a8189056632e2010c00f000a2f640038bd518c20d2c6148cc9003200ac000803d0c761ccc4f48b870462047cb4082b30041007600780050026001c006801d10720e8200ec00f001a001c1d08005013e004c015839d22ea0fac019969280330014015800700021a2c167819f073a0ae400c8013013e20e48ba80f907d65a4c16e829701e64a5c1be81a7044608c40d4967f0d4a04e485c842912c2036c4ea4019801e001400382cf05720bc40cf82d1002a0004326921913962724128924f1b560064006805b266a002414b82d705ba4b943a883070f621b145e7956d0581006600782d1000a001c16782b905e200543269219139236ac4e387e1033e000c19a800106960b7418389690ab62f3c16082550f120b5a00ac00f002a000c6a78005000e32f45fd8c83073a0be401587332c962eb4429800d01f2) (ReplayFast.packedGroup 3 0x5f45c34011801e001c002800b18c23324009802b007a1ccc4f48b8702ba32cc00b8cc28017003c002822f0f86004c0d780190056000c1ce81bf04b20d4c1a8800b008e18ec39989e9127e26dc25c81f101be149a005c00f000a0d4c1a58019002a0004316800b0d8a1b9c141801113ce313a008c00f00320054316800b0dae0014b12834b00021a2c00983530dce0a0c405824b1c261f0c40080cd00220f7c44a85510d8a073c25681af045e09640018449033e006c2b18c0d04be2ecc49e8c488037003c3a68755002606bc00080190e46000c19a867b0ce63674610852f13961f1c229924f0d5a2eca008c00f0032)) (q (ReplayFast.packedGroup 2 0x3c003800b00b6002400c8015000218b404081bd1f860e22008c81f0c761ccc2a58d590c6212e4223829d006204cc0d34007801e002c00680070741002e009800100321ee4002802b002a001c001868b0cf61fdc1a587c3045e002c6148c61171a004402383a5026a32e42b187ed0d4e24d41598c3b033a) (ReplayFast.packedGroup 1 0x78013035e000c000868b000e00141ce81bf002a011c00895d30cea002c02d8009001a006442981bd0712506c00f89d0802b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44021 : (runProg 6 (evenMask 217) (s44021,get4 s44021 0) p44021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h77 h78 h87 h91 h92 h106 h112 h120
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u28 := (R u92 Z1394 92)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s44021 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u92 Z3087 92),Z7031,(R u1 Z4 1)⟩,⟨Z766,Z4156,Z766,Z766⟩,⟨Z1609,(R Z5291 u87 87),Z1609,Z1609⟩,⟨(R Z2293 u112 112),Z6136,(R Z2293 u112 112),(R Z2293 u112 112)⟩⟩,⟨⟨(R u68 Z167 68),Z3372,(R Z7304 u77 77),(R u68 Z167 68)⟩,⟨(R u92 (R u68 Z1010 68) 92),(R Z4352 u91 91),(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨(R u4 Z1827 4),(R Z5476 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6322,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),Z3578,Z7657,(R u68 Z372 68)⟩,⟨(R u120 Z1228 120),(R (R Z4665 u48 48) u112 112),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1978,Z5658,Z1978,Z1978⟩,⟨(R u53 Z2736 53),Z6540,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z618,Z3791,Z618,Z618⟩,⟨(R Z1499 u77 77),Z5102,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u106 Z2173 106),Z5970,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2920 57),Z6739,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3158,Z7142,(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R Z4198 u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u92 Z1644 92),Z5328,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2342,Z6182,Z2342,Z2342⟩⟩,⟨⟨(R u65 Z213 65),Z3418,Z7408,(R u65 Z213 65)⟩,⟨(R Z1070 u87 87),Z4414,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u68 Z1863 68),Z5513,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2607,Z6366,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z428 65),Z3642,Z7756,(R u65 Z428 65)⟩,⟨(R Z1311 u28 28),Z4704,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2010,Z5730,Z2010,Z2010⟩,⟨Z2753,Z6562,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z698 78),Z3835,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1531,Z5142,Z1531,Z1531⟩,⟨Z2190,Z6008,Z2190,Z2190⟩,⟨(R u121 Z2938 121),Z6825,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u64 Z3221 64),Z7205,(R u68 (R u65 Z64 65) 68)⟩,⟨Z908,(R Z4246 u87 87),Z908,Z908⟩,⟨Z1735,(R (R Z5383 u48 48) u112 112),Z1735,Z1735⟩,⟨Z2401,(R Z6234 u77 77),Z2401,Z2401⟩⟩,⟨⟨Z289,Z3471,Z7523,Z289⟩,⟨Z1115,Z4468,Z1115,Z1115⟩,⟨(R u117 Z1914 117),(R (R Z5566 u48 48) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2663,Z6412,Z2663,Z2663⟩⟩,⟨⟨Z512,Z3691,Z7849,Z512⟩,⟨(R Z1364 u28 28),(R (R Z4995 u48 48) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2052 u48 48),(R (R Z5801 u48 48) u112 112),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2789 117),Z6614,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z714,Z3879,Z714,Z714⟩,⟨Z1553,(R Z5195 u87 87),Z1553,Z1553⟩,⟨Z2221,Z6048,Z2221,Z2221⟩,⟨(R u121 Z2974 121),Z6908,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3321,Z7251,(R u4 Z151 4)⟩,⟨(R Z966 u87 87),Z4312,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1790,(R (R (R Z5424 u48 48) u91 91) u112 112),Z1790,Z1790⟩,⟨Z2441,(R Z6282 u77 77),Z2441,Z2441⟩⟩,⟨⟨Z334,Z3531,Z7597,Z334⟩,⟨Z1153,Z4620,Z1153,Z1153⟩,⟨Z1951,Z5624,Z1951,Z1951⟩,⟨(R u120 Z2704 120),Z6460,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u4 Z551 4),Z3741,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,(R Z5070 u87 87),Z1447,Z1447⟩,⟨(R u57 Z2100 57),(R (R Z5845 u48 48) u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u120 Z2895 120),Z6666,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z737,(R (R Z4094 u48 48) u112 112),Z737,Z737⟩,⟨Z1569,(R Z5244 u87 87),Z1569,Z1569⟩,⟨Z2241,Z6086,Z2241,Z2241⟩,⟨(R u57 Z3012 57),Z6946,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u92 Z3094 92),Z7086,(R u1 Z9 1)⟩,⟨(R (R Z782 u14 14) u48 48),(R (R Z4164 u48 48) u112 112),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u64 Z1616 64),(R (R (R Z5296 u48 48) u87 87) u112 112),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2306,Z6146,Z2306,Z2306⟩⟩,⟨⟨(R u68 Z171 68),Z3378,(R Z7339 u77 77),(R u68 Z171 68)⟩,⟨(R u92 (R u68 Z1016 68) 92),(R Z4366 u91 91),(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨(R u4 Z1834 4),(R Z5486 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6330,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z379 68),Z3593,Z7683,(R u68 Z379 68)⟩,⟨(R u57 Z1242 57),(R (R Z4669 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1988,Z5682,Z1988,Z1988⟩,⟨(R u117 Z2740 117),Z6545,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z622 u14 14),Z3797,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1504,Z5109,Z1504,Z1504⟩,⟨(R u106 Z2177 106),Z5982,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2926 57),Z6752,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3172 64),(R Z7176 u77 77),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z4208 u87 87),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,(R (R Z5333 u48 48) u112 112),Z1659,Z1659⟩,⟨(R Z2347 u77 77),Z6196,(R Z2347 u77 77),(R Z2347 u77 77)⟩⟩,⟨⟨(R Z249 u14 14),Z3425,Z7444,(R Z249 u14 14)⟩,⟨Z1088,Z4424,Z1088,Z1088⟩,⟨(R u53 Z1874 53),Z5519,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2613,Z6376,Z2613,Z2613⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3649,Z7773,(R (R Z462 u14 14) u42 42)⟩,⟨(R u92 Z1316 92),Z4728,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2018,(R (R Z5736 u48 48) u112 112),Z2018,Z2018⟩,⟨(R u53 Z2761 53),Z6578,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 (R Z702 u77 77) 78),Z3841,(R u78 (R Z702 u77 77) 78),(R u78 (R Z702 u77 77) 78)⟩,⟨Z1535,(R (R Z5158 u48 48) u112 112),Z1535,Z1535⟩,⟨Z2196,Z6018,Z2196,Z2196⟩,⟨(R u121 Z2942 121),Z6849,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3258 u128 128),Z7218,(R u4 (R u1 Z90 1) 4)⟩,⟨Z915,(R Z4254 u91 91),Z915,Z915⟩,⟨(R u106 Z1746 106),(R (R Z5398 u48 48) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2415,(R Z6246 u77 77),Z2415,Z2415⟩⟩,⟨⟨Z303,Z3488,Z7536,Z303⟩,⟨Z1123,Z4493,Z1123,Z1123⟩,⟨Z1929,(R (R Z5571 u48 48) u112 112),Z1929,Z1929⟩,⟨Z2670,Z6422,Z2670,Z2670⟩⟩,⟨⟨Z519,Z3721,Z519,Z519⟩,⟨(R u92 Z1432 92),(R (R Z5029 u48 48) u112 112),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R (R Z2056 u48 48) u56 56),(R (R Z5818 u48 48) u112 112),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u53 Z2819 53),Z6632,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z718,Z3883,Z718,Z718⟩,⟨Z1557,(R (R Z5210 u87 87) u91 91),Z1557,Z1557⟩,⟨Z2225,Z6061,Z2225,Z2225⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6919 u77 77),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3331,Z7255,(R u4 Z155 4)⟩,⟨Z970,(R Z4320 u91 91),Z970,Z970⟩,⟨Z1802,(R Z5435 u91 91),Z1802,Z1802⟩,⟨Z2445,Z6296,Z2445,Z2445⟩⟩,⟨⟨(R u4 Z341 4),Z3540,Z7602,(R u4 Z341 4)⟩,⟨Z1184,Z4630,Z1184,Z1184⟩,⟨Z1961,(R (R Z5632 u48 48) u112 112),Z1961,Z1961⟩,⟨(R u120 Z2710 120),Z6474,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u4 Z564 4),Z3756,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1469,Z5074,Z1469,Z1469⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5852 u48 48) u112 112),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u120 Z2904 120),Z6682,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z741,Z4118,Z741,Z741⟩,⟨Z1573,(R Z5250 u87 87),Z1573,Z1573⟩,⟨(R (R Z2264 u42 42) u48 48),Z6094,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 Z3026 121),Z6961,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 (R u53 Z3110 53) 57),Z7108,(R u1 Z17 1)⟩,⟨(R u78 Z786 78),Z4178,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u64 Z1626 64),(R Z5313 u91 91),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2316,Z6154,Z2316,Z2316⟩⟩,⟨⟨Z175,Z3385,(R Z7359 u77 77),Z175⟩,⟨(R u53 Z1038 53),Z4388,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1848 68),(R (R (R Z5491 u48 48) u91 91) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2581,Z6338,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z395 1),Z3613,Z7736,(R u1 Z395 1)⟩,⟨(R u121 Z1271 121),Z4674,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2001,(R (R Z5690 u48 48) u112 112),Z2001,Z2001⟩,⟨(R u117 Z2744 117),Z6550,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z690 78),Z3803,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1511,(R (R Z5120 u48 48) u112 112),Z1511,Z1511⟩,⟨(R u106 Z2182 106),Z5992,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2930 121),Z6793,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3183,(R Z7185 u77 77),(R u65 Z34 65)⟩,⟨Z882,(R Z4222 u87 87),Z882,Z882⟩,⟨Z1680,(R (R Z5345 u48 48) u112 112),Z1680,Z1680⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6210,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩⟩,⟨⟨(R u78 Z262 78),Z3441,Z7483,(R u78 Z262 78)⟩,⟨Z1098,(R (R Z4444 u48 48) u112 112),Z1098,Z1098⟩,⟨(R u53 Z1888 53),Z5534,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2639,Z6386,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z472 78),Z3675,Z7784,(R u78 Z472 78)⟩,⟨(R u92 Z1326 92),(R (R (R Z4930 u48 48) u87 87) u112 112),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2025,Z5752,Z2025,Z2025⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6592,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z706,Z3866,Z706,Z706⟩,⟨Z1539,(R (R Z5172 u48 48) u112 112),Z1539,Z1539⟩,⟨Z2204,Z6032,Z2204,Z2204⟩,⟨Z2946,Z6871,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3263,Z7229,(R u68 (R u65 Z116 65) 68)⟩,⟨Z926,Z4264,Z926,Z926⟩,⟨Z1761,Z5403,Z1761,Z1761⟩,⟨Z2419,(R Z6260 u77 77),Z2419,Z2419⟩⟩,⟨⟨Z309,Z3495,Z7568,Z309⟩,⟨Z1127,Z4520,Z1127,Z1127⟩,⟨Z1936,Z5579,Z1936,Z1936⟩,⟨(R u120 Z2693 120),Z6434,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z532,Z3727,Z532,Z532⟩,⟨(R u92 Z1438 92),(R (R Z5040 u48 48) u112 112),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u120 Z2066 120),Z5823,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6640,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z722,Z3891,Z722,Z722⟩,⟨Z1561,(R (R Z5220 u87 87) u91 91),Z1561,Z1561⟩,⟨Z2233,Z6070,Z2233,Z2233⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6928 u77 77),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3339,Z7263,(R u68 Z159 68)⟩,⟨(R u4 Z982 4),(R Z4334 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1813,(R Z5442 u91 91),Z1813,Z1813⟩,⟨(R Z2449 u112 112),Z6304,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u4 Z351 4),Z3550,Z7645,(R u4 Z351 4)⟩,⟨(R Z1207 u56 56),(R (R Z4652 u48 48) u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z1968,(R (R Z5637 u48 48) u112 112),Z1968,Z1968⟩,⟨(R u53 Z2724 53),Z6482,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3778,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1473,(R (R Z5081 u48 48) u112 112),Z1473,Z1473⟩,⟨(R u121 Z2126 121),Z5862,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u120 Z2909 120) u128 128),Z6702,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨Z751,(R Z4130 u91 91),Z751,Z751⟩,⟨Z1595,(R (R (R Z5261 u48 48) u87 87) u112 112),Z1595,Z1595⟩,⟨(R (R Z2268 u42 42) u48 48),Z6112,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 Z3037 121),Z6992,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 (R u117 Z3136 117) 121),Z7128,(R u65 Z22 65)⟩,⟨(R u78 Z798 78),Z4188,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u92 Z1637 92),(R (R (R Z5320 u48 48) u91 91) u112 112),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2321,(R Z6172 u77 77),Z2321,Z2321⟩⟩,⟨⟨(R u1 Z193 1),Z3412,(R Z7368 u77 77),(R u1 Z193 1)⟩,⟨(R u117 Z1058 117),Z4398,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1857 68),(R Z5498 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2600,Z6354,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z415 65),Z3633,Z7745,(R u65 Z415 65)⟩,⟨Z1288,Z4690,Z1288,Z1288⟩,⟨Z2005,Z5700,Z2005,Z2005⟩,⟨(R u117 Z2749 117),Z6556,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z694 78),Z3809,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1527,Z5126,Z1527,Z1527⟩,⟨(R u106 Z2186 106),Z6000,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2934 121),Z6803,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3208 u128 128),Z7193,(R u4 (R u1 Z38 1) 4)⟩,⟨Z891,(R Z4232 u87 87),Z891,Z891⟩,⟨(R u65 Z1700 65),(R (R Z5356 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u78 Z2384 78),Z6218,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u78 Z269 78),Z3462,Z7503,(R u78 Z269 78)⟩,⟨Z1105,Z4452,Z1105,Z1105⟩,⟨(R u117 Z1907 117),(R (R Z5552 u48 48) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2649,Z6402,Z2649,Z2649⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3684,Z7805,(R u106 (R u78 Z479 78) 106)⟩,⟨Z1339,(R (R (R Z4959 u48 48) u91 91) u112 112),Z1339,Z1339⟩,⟨Z2029,(R (R Z5796 u48 48) u112 112),Z2029,Z2029⟩,⟨(R u117 Z2785 117),Z6606,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z710,Z3875,Z710,Z710⟩,⟨Z1544,(R (R Z5177 u48 48) u112 112),Z1544,Z1544⟩,⟨Z2215,(R Z6040 u77 77),Z2215,Z2215⟩,⟨(R u57 Z2951 57),Z6902,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R u64 Z3277 64),Z7235,(R u4 Z145 4)⟩,⟨Z940,Z4294,Z940,Z940⟩,⟨Z1782,(R Z5418 u91 91),Z1782,Z1782⟩,⟨(R Z2426 u48 48),(R Z6272 u77 77),(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨Z329,Z3503,Z7588,Z329⟩,⟨Z1137,Z4552,Z1137,Z1137⟩,⟨Z1945,Z5596,Z1945,Z1945⟩,⟨(R u120 Z2698 120),Z6454,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R Z544 u91 91),Z3735,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u92 (R Z1443 u91 91) 92),(R Z5059 u87 87),(R u92 (R Z1443 u91 91) 92),(R u92 (R Z1443 u91 91) 92)⟩,⟨Z2083,(R (R Z5840 u48 48) u112 112),Z2083,Z2083⟩,⟨(R u117 Z2844 117),Z6654,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z729,Z4058,Z729,Z729⟩,⟨Z1565,(R Z5234 u87 87),Z1565,Z1565⟩,⟨Z2237,Z6080,Z2237,Z2237⟩,⟨(R u57 Z3002 57),Z6936,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3353,(R Z7295 u77 77),(R u68 Z163 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4344 u48 48) u91 91) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1817,(R Z5452 u91 91),Z1817,Z1817⟩,⟨Z2453,Z6314,Z2453,Z2453⟩⟩,⟨⟨(R u68 Z365 68),Z3570,Z7649,(R u68 Z365 68)⟩,⟨Z1222,(R (R Z4661 u48 48) u112 112),Z1222,Z1222⟩,⟨Z1974,Z5645,Z1974,Z1974⟩,⟨(R u53 Z2729 53),Z6534,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u92 (R u68 Z589 68) 92),Z3784,(R u92 (R u68 Z589 68) 92),(R u92 (R u68 Z589 68) 92)⟩,⟨Z1495,(R Z5089 u91 91),Z1495,Z1495⟩,⟨(R u106 Z2166 106),Z5956,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2916 57),Z6721,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z755 u77 77),Z4140,(R Z755 u77 77),(R Z755 u77 77)⟩,⟨(R Z1603 u87 87),(R Z5283 u87 87),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2276,Z6129,Z2276,Z2276⟩,⟨(R u64 Z3057 64),Z7003,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u92 Z3088 92),Z7043,(R u1 Z5 1)⟩,⟨(R Z779 u14 14),(R (R Z4161 u48 48) u112 112),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u64 Z1610 64),(R (R (R Z5292 u48 48) u87 87) u112 112),(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨Z2295,Z6138,Z2295,Z2295⟩⟩,⟨⟨(R u68 Z168 68),Z3373,(R Z7310 u77 77),(R u68 Z168 68)⟩,⟨(R u68 Z1012 68),(R Z4360 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1828 4),(R (R (R Z5481 u48 48) u91 91) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6324,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z373 68),Z3579,Z7658,(R u68 Z373 68)⟩,⟨(R Z1229 u87 87),(R (R Z4666 u48 48) u112 112),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z1982,(R (R Z5673 u48 48) u112 112),Z1982,Z1982⟩,⟨(R u117 Z2737 117),Z6541,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z619,Z3792,Z619,Z619⟩,⟨Z1500,Z5104,Z1500,Z1500⟩,⟨(R u106 Z2174 106),Z5972,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2921 57),Z6744,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 Z3169 64),Z7143,(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R Z4200 u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1646,Z5329,Z1646,Z1646⟩,⟨(R Z2344 u77 77),Z6186,(R Z2344 u77 77),(R Z2344 u77 77)⟩⟩,⟨⟨(R u65 Z214 65),Z3420,Z7424,(R u65 Z214 65)⟩,⟨Z1076,Z4416,Z1076,Z1076⟩,⟨(R u68 Z1864 68),(R (R Z5514 u48 48) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2608,Z6368,Z2608,Z2608⟩⟩,⟨⟨(R Z436 u77 77),Z3644,Z7759,(R Z436 u77 77)⟩,⟨(R Z1312 u28 28),Z4706,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2012,(R (R Z5732 u48 48) u112 112),Z2012,Z2012⟩,⟨(R u53 Z2758 53),Z6564,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 (R Z699 u77 77) 78),Z3837,(R u78 (R Z699 u77 77) 78),(R u78 (R Z699 u77 77) 78)⟩,⟨(R u78 Z1532 78),Z5143,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2193,Z6010,Z2193,Z2193⟩,⟨(R u121 Z2939 121),Z6826,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3237,Z7206,(R u68 (R u65 Z65 65) 68)⟩,⟨Z911,(R Z4248 u87 87),Z911,Z911⟩,⟨(R Z1736 u42 42),(R (R Z5390 u48 48) u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2412,(R Z6236 u77 77),Z2412,Z2412⟩⟩,⟨⟨Z290,Z3472,Z7527,Z290⟩,⟨Z1116,Z4472,Z1116,Z1116⟩,⟨(R u117 Z1917 117),(R (R Z5567 u48 48) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2665,Z6414,Z2665,Z2665⟩⟩,⟨⟨Z514,Z3692,Z514,Z514⟩,⟨(R Z1366 u28 28),(R (R Z5005 u48 48) u112 112),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2053 u56 56),Z5802,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2806,Z6618,Z2806,Z2806⟩⟩,⟨⟨Z715,Z3880,Z715,Z715⟩,⟨Z1554,(R (R (R Z5201 u48 48) u87 87) u112 112),Z1554,Z1554⟩,⟨Z2222,Z6050,Z2222,Z2222⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6913,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3323,Z7252,(R u4 Z152 4)⟩,⟨(R Z967 u91 91),(R Z4314 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1791,(R Z5429 u91 91),Z1791,Z1791⟩,⟨Z2442,(R Z6284 u77 77),Z2442,Z2442⟩⟩,⟨⟨(R u4 Z335 4),Z3534,Z7598,(R u4 Z335 4)⟩,⟨Z1155,(R (R Z4623 u48 48) u112 112),Z1155,Z1155⟩,⟨Z1952,(R (R Z5625 u48 48) u112 112),Z1952,Z1952⟩,⟨(R u120 Z2705 120),Z6462,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u4 Z555 4),Z3743,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1450,(R Z5071 u87 87),Z1450,Z1450⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5846 u48 48) u112 112),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u120 Z2897 120),Z6676,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z738,(R (R Z4096 u48 48) u112 112),Z738,Z738⟩,⟨Z1570,(R Z5245 u87 87),Z1570,Z1570⟩,⟨Z2242,Z6088,Z2242,Z2242⟩,⟨(R u57 Z3013 57),Z6947,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u92 Z3098 92),Z7091,(R u1 Z12 1)⟩,⟨(R Z783 u48 48),Z4166,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1620,(R (R (R Z5297 u48 48) u87 87) u112 112),Z1620,Z1620⟩,⟨Z2308,Z6148,Z2308,Z2308⟩⟩,⟨⟨(R u68 Z172 68),Z3380,(R Z7340 u77 77),(R u68 Z172 68)⟩,⟨Z1023,Z4370,Z1023,Z1023⟩,⟨(R u4 Z1836 4),(R Z5487 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2560,Z6332,Z2560,Z2560⟩⟩,⟨⟨Z387,Z3594,Z7733,Z387⟩,⟨(R u57 Z1248 57),(R (R Z4670 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1990,Z5685,Z1990,Z1990⟩,⟨(R u117 Z2741 117),Z6546,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z623 u14 14),Z3799,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1505,Z5113,Z1505,Z1505⟩,⟨(R u106 Z2178 106),Z5984,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2927 57),Z6754,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3173 64),(R Z7178 u77 77),(R u65 Z31 65)⟩,⟨Z859,(R Z4212 u87 87),Z859,Z859⟩,⟨(R u1 Z1663 1),Z5334,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2348,Z6200,Z2348,Z2348⟩⟩,⟨⟨(R Z250 u14 14),Z3427,Z7449,(R Z250 u14 14)⟩,⟨Z1090,Z4428,Z1090,Z1090⟩,⟨(R u53 Z1877 53),Z5520,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2623,Z6378,Z2623,Z2623⟩⟩,⟨⟨(R Z464 u42 42),Z3651,Z7778,(R Z464 u42 42)⟩,⟨(R u92 Z1317 92),Z4730,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2021,(R (R Z5737 u48 48) u112 112),Z2021,Z2021⟩,⟨(R u53 Z2762 53),Z6580,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 (R Z703 u77 77) 78),Z3854,(R u78 (R Z703 u77 77) 78),(R u78 (R Z703 u77 77) 78)⟩,⟨(R u78 Z1536 78),Z5160,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2198,Z6020,Z2198,Z2198⟩,⟨(R u121 Z2943 121),Z6853,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3259 u128 128),Z7220,(R u4 (R u1 Z91 1) 4)⟩,⟨Z916,Z4258,Z916,Z916⟩,⟨(R u106 Z1749 106),(R (R Z5400 u48 48) u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2416,(R Z6253 u77 77),Z2416,Z2416⟩⟩,⟨⟨Z304,Z3489,Z7558,Z304⟩,⟨Z1124,Z4496,Z1124,Z1124⟩,⟨Z1931,Z5572,Z1931,Z1931⟩,⟨(R Z2689 u56 56),Z6426,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z520,Z3722,Z520,Z520⟩,⟨(R u92 Z1433 92),(R (R Z5036 u48 48) u112 112),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u120 Z2059 120),(R (R Z5820 u48 48) u112 112),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u53 Z2820 53),Z6634,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z719,Z3884,Z719,Z719⟩,⟨Z1558,(R (R Z5214 u87 87) u91 91),Z1558,Z1558⟩,⟨Z2226,Z6064,Z2226,Z2226⟩,⟨(R u121 Z2979 121),(R Z6920 u77 77),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3333,Z7258,(R u4 Z156 4)⟩,⟨(R u4 Z973 4),(R Z4322 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1803,(R (R (R Z5436 u48 48) u91 91) u112 112),Z1803,Z1803⟩,⟨Z2446,Z6298,Z2446,Z2446⟩⟩,⟨⟨(R u4 Z345 4),Z3543,Z7615,(R u4 Z345 4)⟩,⟨Z1185,Z4648,Z1185,Z1185⟩,⟨Z1962,(R (R Z5633 u48 48) u112 112),Z1962,Z1962⟩,⟨Z2716,Z6476,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z574 68),Z3757,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1470,Z5075,Z1470,Z1470⟩,⟨(R u121 Z2121 121),Z5854,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u120 Z2906 120) u128 128),Z6689,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨Z748,(R Z4122 u87 87),Z748,Z748⟩,⟨Z1582,(R (R (R Z5251 u48 48) u87 87) u112 112),Z1582,Z1582⟩,⟨(R (R Z2265 u42 42) u48 48),Z6102,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u121 Z3027 121),Z6967,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 (R u53 Z3116 53) 57),Z7109,(R u1 Z18 1)⟩,⟨(R u78 Z787 78),Z4182,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u92 Z1633 92),(R Z5314 u91 91),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2318,Z6158,Z2318,Z2318⟩⟩,⟨⟨(R u1 Z176 1),Z3386,(R Z7363 u77 77),(R u1 Z176 1)⟩,⟨(R u53 Z1041 53),(R (R Z4393 u48 48) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1851 68),(R (R (R Z5492 u48 48) u91 91) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2582,Z6340,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z396 1),Z3620,Z7737,(R u1 Z396 1)⟩,⟨(R u121 Z1279 121),Z4676,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2002,(R (R Z5691 u48 48) u112 112),Z2002,Z2002⟩,⟨(R u117 Z2745 117),Z6552,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z691 78),Z3805,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1513,Z5121,Z1513,Z1513⟩,⟨(R u106 Z2183 106),Z5994,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2931 121),Z6794,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨Z35,(R Z3205 u128 128),Z7189,Z35⟩,⟨Z885,(R (R (R Z4226 u48 48) u87 87) u112 112),Z885,Z885⟩,⟨(R u65 Z1689 65),Z5346,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u106 Z2379 106),Z6212,(R u106 Z2379 106),(R u106 Z2379 106)⟩⟩,⟨⟨(R u78 Z263 78),Z3443,Z7491,(R u78 Z263 78)⟩,⟨Z1100,Z4446,Z1100,Z1100⟩,⟨(R u117 Z1900 117),(R (R Z5535 u48 48) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2645,Z6390,Z2645,Z2645⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3677,Z7787,(R u106 (R u78 Z473 78) 106)⟩,⟨(R u92 Z1327 92),(R Z4932 u87 87),(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨Z2026,(R (R Z5789 u48 48) u112 112),Z2026,Z2026⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6594,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z707,Z3868,Z707,Z707⟩,⟨(R u78 Z1540 78),(R (R Z5173 u48 48) u112 112),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2207,Z6034,Z2207,Z2207⟩,⟨(R u57 Z2947 57),Z6878,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u64 Z3265 64),Z7230,(R u68 (R u65 Z117 65) 68)⟩,⟨Z928,(R (R Z4286 u48 48) u112 112),Z928,Z928⟩,⟨Z1765,Z5406,Z1765,Z1765⟩,⟨Z2420,(R Z6262 u77 77),Z2420,Z2420⟩⟩,⟨⟨Z316,Z3498,Z7569,Z316⟩,⟨Z1128,(R (R Z4528 u48 48) u112 112),Z1128,Z1128⟩,⟨Z1937,Z5584,Z1937,Z1937⟩,⟨Z2694,Z6438,Z2694,Z2694⟩⟩,⟨⟨(R Z540 u91 91),Z3729,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u92 Z1439 92),(R (R Z5041 u48 48) u112 112),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u120 Z2068 120),Z5830,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6642,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z723,Z3951,Z723,Z723⟩,⟨Z1562,(R Z5222 u87 87),Z1562,Z1562⟩,⟨Z2234,Z6072,Z2234,Z2234⟩,⟨Z2999,(R Z6929 u77 77),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3341,Z7285,(R u68 Z160 68)⟩,⟨(R u4 Z986 4),(R Z4336 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1814,(R Z5443 u91 91),Z1814,Z1814⟩,⟨(R Z2450 u112 112),Z6309,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u4 Z352 4),Z3563,Z7646,(R u4 Z352 4)⟩,⟨(R Z1208 u56 56),(R (R Z4653 u48 48) u112 112),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z1971,Z5638,Z1971,Z1971⟩,⟨(R u53 Z2725 53),Z6484,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3780,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1474,Z5082,Z1474,Z1474⟩,⟨(R u121 Z2128 121),Z5868,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u120 Z2910 120) u128 128),Z6717,(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R Z752 u77 77),Z4134,(R Z752 u77 77),(R Z752 u77 77)⟩,⟨(R (R Z1600 u87 87) u91 91),(R Z5263 u87 87),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R u106 Z2270 106),Z6114,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3039 121),Z6997,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 (R u117 Z3142 117) 121),Z7132,(R u65 Z23 65)⟩,⟨(R Z809 u112 112),(R Z4190 u87 87),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u92 Z1638 92),(R Z5325 u91 91),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2322,Z6174,Z2322,Z2322⟩⟩,⟨⟨(R u65 Z202 65),Z3413,(R Z7392 u77 77),(R u65 Z202 65)⟩,⟨(R u117 Z1059 117),Z4400,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1859 68),(R Z5508 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2601,Z6361,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z421 65),Z3635,Z7750,(R u65 Z421 65)⟩,⟨Z1293,Z4692,Z1293,Z1293⟩,⟨Z2007,(R (R Z5718 u48 48) u112 112),Z2007,Z2007⟩,⟨(R u117 Z2750 117),Z6557,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z695 78),Z3823,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1528,(R (R Z5131 u48 48) u112 112),Z1528,Z1528⟩,⟨(R u106 Z2187 106),Z6002,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2935 121),Z6808,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3209,Z7198,(R u4 (R u1 Z39 1) 4)⟩,⟨Z895,(R Z4236 u87 87),Z895,Z895⟩,⟨Z1706,Z5365,Z1706,Z1706⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6222,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩⟩,⟨⟨(R u78 Z274 78),Z3465,Z7508,(R u78 Z274 78)⟩,⟨Z1108,Z4458,Z1108,Z1108⟩,⟨(R u117 Z1909 117),Z5553,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2660,Z6404,Z2660,Z2660⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z3686,Z7812,(R u106 (R u78 Z485 78) 106)⟩,⟨Z1352,(R Z4965 u91 91),Z1352,Z1352⟩,⟨Z2030,(R (R Z5797 u48 48) u112 112),Z2030,Z2030⟩,⟨(R u117 Z2786 117),Z6608,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z711,Z3876,Z711,Z711⟩,⟨(R u78 Z1545 78),Z5184,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2216,Z6042,Z2216,Z2216⟩,⟨(R u57 Z2953 57),Z6904,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R u64 (R (R Z3289 u48 48) u56 56) 64),Z7248,(R u4 Z148 4)⟩,⟨Z941,Z4296,Z941,Z941⟩,⟨Z1787,(R Z5419 u91 91),Z1787,Z1787⟩,⟨Z2438,(R Z6274 u77 77),Z2438,Z2438⟩⟩,⟨⟨(R Z330 u87 87),Z3505,Z7589,(R Z330 u87 87)⟩,⟨Z1140,(R (R Z4596 u48 48) u112 112),Z1140,Z1140⟩,⟨Z1947,(R (R Z5601 u48 48) u112 112),Z1947,Z1947⟩,⟨(R u120 Z2699 120),Z6455,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R Z545 u91 91),Z3737,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u92 (R Z1444 u91 91) 92),(R Z5060 u87 87),(R u92 (R Z1444 u91 91) 92),(R u92 (R Z1444 u91 91) 92)⟩,⟨(R u57 Z2095 57),(R (R Z5841 u48 48) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2846 117),Z6656,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z730,(R Z4062 u91 91),Z730,Z730⟩,⟨Z1566,(R Z5235 u87 87),Z1566,Z1566⟩,⟨Z2238,Z6082,Z2238,Z2238⟩,⟨(R u57 Z3003 57),Z6937,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3355,(R Z7297 u77 77),(R u68 Z164 68)⟩,⟨(R u92 (R u68 Z1004 68) 92),(R Z4346 u91 91),(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨Z1818,(R (R (R Z5457 u48 48) u91 91) u112 112),Z1818,Z1818⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6316,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z366 68),Z3574,Z7650,(R u68 Z366 68)⟩,⟨(R u120 Z1223 120),(R (R Z4662 u48 48) u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1975,Z5646,Z1975,Z1975⟩,⟨(R u53 Z2731 53),Z6536,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3786,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1496 u77 77),(R (R (R Z5095 u48 48) u91 91) u112 112),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u106 Z2167 106),Z5958,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2917 57),Z6722,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z756,Z4144,Z756,Z756⟩,⟨(R (R Z1604 u87 87) u91 91),(R (R (R Z5285 u48 48) u87 87) u112 112),(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,⟨Z2278,Z6130,Z2278,Z2278⟩,⟨(R u64 Z3069 64),Z7005,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3092,(R Z7059 u77 77),(R u1 Z7 1)⟩,⟨(R (R Z780 u14 14) u48 48),(R (R Z4162 u48 48) u112 112),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1614,(R (R (R Z5293 u48 48) u87 87) u112 112),Z1614,Z1614⟩,⟨Z2299,Z6142,Z2299,Z2299⟩⟩,⟨⟨(R u68 Z169 68),Z3375,(R Z7317 u77 77),(R u68 Z169 68)⟩,⟨(R u92 (R u68 Z1013 68) 92),(R Z4362 u91 91),(R u92 (R u68 Z1013 68) 92),(R u92 (R u68 Z1013 68) 92)⟩,⟨(R u4 Z1831 4),(R Z5482 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6326,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z377 68),Z3589,Z7663,(R u68 Z377 68)⟩,⟨Z1235,(R (R Z4667 u48 48) u112 112),Z1235,Z1235⟩,⟨Z1984,(R (R Z5680 u48 48) u112 112),Z1984,Z1984⟩,⟨(R u117 Z2738 117),Z6542,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z620 u14 14),Z3793,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1501,Z5106,Z1501,Z1501⟩,⟨(R u106 Z2175 106),Z5974,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2922 57),Z6745,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 Z3170 64),(R Z7173 u77 77),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R Z4202 u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u92 Z1649 92),Z5331,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R Z2345 u77 77),Z6193,(R Z2345 u77 77),(R Z2345 u77 77)⟩⟩,⟨⟨(R Z225 u77 77),Z3422,Z7430,(R Z225 u77 77)⟩,⟨Z1082,Z4418,Z1082,Z1082⟩,⟨Z1865,Z5515,Z1865,Z1865⟩,⟨Z2609,Z6370,Z2609,Z2609⟩⟩,⟨⟨Z440,Z3645,Z7760,Z440⟩,⟨Z1313,Z4708,Z1313,Z1313⟩,⟨Z2013,(R (R Z5733 u48 48) u112 112),Z2013,Z2013⟩,⟨(R u53 Z2759 53),Z6570,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 (R Z700 u77 77) 78),Z3839,(R u78 (R Z700 u77 77) 78),(R u78 (R Z700 u77 77) 78)⟩,⟨Z1533,Z5145,Z1533,Z1533⟩,⟨Z2194,Z6012,Z2194,Z2194⟩,⟨(R u121 Z2940 121),Z6839,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨Z88,Z3256,Z7212,Z88⟩,⟨Z913,(R Z4250 u87 87),Z913,Z913⟩,⟨(R u106 Z1740 106),Z5395,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2413,(R Z6238 u77 77),Z2413,Z2413⟩⟩,⟨⟨Z301,Z3473,Z7528,Z301⟩,⟨Z1118,(R (R Z4486 u48 48) u112 112),Z1118,Z1118⟩,⟨Z1919,(R (R Z5569 u48 48) u112 112),Z1919,Z1919⟩,⟨Z2666,Z6416,Z2666,Z2666⟩⟩,⟨⟨Z515,Z3696,Z515,Z515⟩,⟨Z1367,Z5007,Z1367,Z1367⟩,⟨(R (R Z2054 u48 48) u56 56),Z5816,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u53 Z2817 53),Z6622,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z716,Z3881,Z716,Z716⟩,⟨Z1555,(R (R Z5208 u87 87) u91 91),Z1555,Z1555⟩,⟨Z2223,Z6052,Z2223,Z2223⟩,⟨(R u121 Z2976 121),Z6914,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3325,Z7253,(R u4 Z153 4)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z4316 u91 91),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1797,(R Z5430 u91 91),Z1797,Z1797⟩,⟨Z2443,(R Z6286 u77 77),Z2443,Z2443⟩⟩,⟨⟨(R u4 Z339 4),Z3538,Z7600,(R u4 Z339 4)⟩,⟨Z1182,(R (R Z4624 u48 48) u112 112),Z1182,Z1182⟩,⟨Z1954,Z5630,Z1954,Z1954⟩,⟨Z2706,Z6466,Z2706,Z2706⟩⟩,⟨⟨(R u4 Z557 4),Z3749,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1453,(R Z5072 u87 87),Z1453,Z1453⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5850 u48 48) u112 112),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u120 Z2898 120),Z6678,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z739,Z4102,Z739,Z739⟩,⟨Z1571,(R Z5246 u87 87),Z1571,Z1571⟩,⟨Z2250,Z6090,Z2250,Z2250⟩,⟨(R u57 Z3014 57),Z6949,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3099 u128 128),Z7092,(R u1 Z14 1)⟩,⟨(R (R Z784 u14 14) u48 48),Z4170,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u64 Z1621 64),(R Z5302 u87 87),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2310,Z6150,Z2310,Z2310⟩⟩,⟨⟨(R u68 Z173 68),Z3382,(R Z7353 u77 77),(R u68 Z173 68)⟩,⟨(R u53 Z1027 53),Z4372,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1837 4),(R (R (R Z5488 u48 48) u91 91) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2572,Z6334,Z2572,Z2572⟩⟩,⟨⟨(R u1 Z389 1),Z3595,Z7734,(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R (R Z4671 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1995,(R (R Z5687 u48 48) u112 112),Z1995,Z1995⟩,⟨(R u117 Z2742 117),Z6548,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z624 u14 14),Z3800,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1507,Z5114,Z1507,Z1507⟩,⟨(R u106 Z2179 106),Z5989,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2928 57),Z6755,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3174 64),(R Z7179 u77 77),(R u65 Z32 65)⟩,⟨Z864,(R Z4218 u87 87),Z864,Z864⟩,⟨(R u1 Z1674 1),Z5338,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2356,Z6202,Z2356,Z2356⟩⟩,⟨⟨Z251,Z3428,Z7450,Z251⟩,⟨Z1093,Z4436,Z1093,Z1093⟩,⟨(R u53 Z1879 53),(R (R Z5525 u48 48) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2634,Z6382,Z2634,Z2634⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3671,Z7779,(R (R Z465 u14 14) u42 42)⟩,⟨Z1322,Z4732,Z1322,Z1322⟩,⟨Z2023,Z5741,Z2023,Z2023⟩,⟨(R u53 Z2763 53),Z6584,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z704 78),Z3860,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1537,(R (R Z5165 u48 48) u112 112),Z1537,Z1537⟩,⟨Z2199,Z6022,Z2199,Z2199⟩,⟨(R u121 Z2944 121),Z6854,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3260 u128 128),Z7224,(R u4 (R u1 Z92 1) 4)⟩,⟨Z917,Z4260,Z917,Z917⟩,⟨(R u106 Z1752 106),(R (R Z5401 u48 48) u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2417,(R Z6254 u77 77),Z2417,Z2417⟩⟩,⟨⟨Z306,Z3491,Z7561,Z306⟩,⟨Z1125,Z4508,Z1125,Z1125⟩,⟨Z1933,Z5575,Z1933,Z1933⟩,⟨(R Z2691 u56 56),Z6428,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z523,Z3725,Z523,Z523⟩,⟨(R u92 Z1435 92),(R (R Z5037 u48 48) u112 112),(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨Z2060,(R (R Z5821 u48 48) u112 112),Z2060,Z2060⟩,⟨(R u53 Z2821 53),Z6636,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z720,Z3885,Z720,Z720⟩,⟨Z1559,(R (R (R (R Z5215 u48 48) u87 87) u91 91) u112 112),Z1559,Z1559⟩,⟨Z2230,Z6066,Z2230,Z2230⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6922 u77 77),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3335,Z7261,(R u4 Z157 4)⟩,⟨(R u4 Z976 4),(R Z4326 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1805,(R Z5437 u91 91),Z1805,Z1805⟩,⟨Z2447,Z6300,Z2447,Z2447⟩⟩,⟨⟨(R u4 Z346 4),Z3546,Z7643,(R u4 Z346 4)⟩,⟨Z1203,(R (R Z4649 u48 48) u112 112),Z1203,Z1203⟩,⟨Z1963,(R (R Z5635 u48 48) u112 112),Z1963,Z1963⟩,⟨(R u53 Z2722 53),Z6478,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3763,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1471,Z5076,Z1471,Z1471⟩,⟨(R u121 Z2123 121),Z5855,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u120 Z2907 120) u128 128),Z6690,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z749,Z4126,Z749,Z749⟩,⟨Z1583,(R Z5252 u87 87),Z1583,Z1583⟩,⟨(R Z2266 u42 42),(R Z6106 u77 77),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3028 121),Z6972,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 (R u53 Z3122 53) 57),Z7114,(R u65 Z20 65)⟩,⟨Z792,Z4184,Z792,Z792⟩,⟨Z1634,(R Z5315 u91 91),Z1634,Z1634⟩,⟨Z2319,Z6162,Z2319,Z2319⟩⟩,⟨⟨(R u1 Z180 1),Z3388,(R Z7366 u77 77),(R u1 Z180 1)⟩,⟨(R u53 Z1043 53),(R (R Z4394 u48 48) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1853 68),(R (R (R Z5493 u48 48) u91 91) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2585,Z6342,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z398 1),Z3625,Z7738,(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z4686,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2003,(R (R Z5692 u48 48) u112 112),Z2003,Z2003⟩,⟨(R u117 Z2747 117),Z6553,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z692 78),Z3806,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1515,Z5122,Z1515,Z1515⟩,⟨(R u106 Z2184 106),Z5996,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2932 121),Z6796,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3206 u128 128),Z7190,(R u4 (R u1 Z36 1) 4)⟩,⟨Z887,(R (R (R Z4228 u48 48) u87 87) u112 112),Z887,Z887⟩,⟨(R u65 Z1692 65),Z5347,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6214,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩⟩,⟨⟨Z264,Z3445,Z7492,Z264⟩,⟨Z1101,Z4448,Z1101,Z1101⟩,⟨(R u117 Z1903 117),Z5536,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2647,Z6392,Z2647,Z2647⟩⟩,⟨⟨(R u106 Z476 106),Z3682,Z7788,(R u106 Z476 106)⟩,⟨(R u92 Z1328 92),(R (R Z4945 u48 48) u112 112),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2027,Z5790,Z2027,Z2027⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6602,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z708,Z3873,Z708,Z708⟩,⟨(R u78 Z1542 78),(R (R Z5175 u48 48) u112 112),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2210,Z6036,Z2210,Z2210⟩,⟨(R u57 Z2948 57),Z6881,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u64 Z3268 64),Z7232,(R u68 (R u65 Z118 65) 68)⟩,⟨Z935,Z4290,Z935,Z935⟩,⟨Z1770,Z5410,Z1770,Z1770⟩,⟨Z2421,(R Z6266 u77 77),Z2421,Z2421⟩⟩,⟨⟨Z322,Z3500,Z7574,Z322⟩,⟨Z1134,Z4536,Z1134,Z1134⟩,⟨Z1939,Z5586,Z1939,Z1939⟩,⟨Z2696,Z6442,Z2696,Z2696⟩⟩,⟨⟨Z541,Z3732,Z541,Z541⟩,⟨(R u92 (R Z1441 u91 91) 92),Z5042,(R u92 (R Z1441 u91 91) 92),(R u92 (R Z1441 u91 91) 92)⟩,⟨(R u120 Z2072 120),Z5837,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6644,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z724,(R Z4054 u87 87),Z724,Z724⟩,⟨Z1563,(R (R (R Z5228 u48 48) u87 87) u112 112),Z1563,Z1563⟩,⟨Z2235,Z6074,Z2235,Z2235⟩,⟨(R u57 Z3000 57),Z6933,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3351,Z7287,(R u68 Z161 68)⟩,⟨(R u4 Z989 4),(R Z4338 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1815,(R Z5446 u91 91),Z1815,Z1815⟩,⟨(R Z2451 u112 112),Z6310,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u4 Z353 4),Z3566,Z7647,(R u4 Z353 4)⟩,⟨Z1219,(R (R Z4654 u48 48) u112 112),Z1219,Z1219⟩,⟨Z1972,Z5641,Z1972,Z1972⟩,⟨(R u53 Z2726 53),Z6486,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u92 (R u68 Z586 68) 92),Z3782,(R u92 (R u68 Z586 68) 92),(R u92 (R u68 Z586 68) 92)⟩,⟨Z1475,Z5087,Z1475,Z1475⟩,⟨(R u106 Z2163 106),Z5914,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R u120 Z2911 120) u128 128),Z6718,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨(R Z753 u77 77),Z4136,(R Z753 u77 77),(R Z753 u77 77)⟩,⟨(R (R Z1601 u87 87) u91 91),(R Z5277 u87 87),(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨(R u106 Z2271 106),Z6118,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3050 u91 91),Z6998,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u121 (R u117 Z3148 117) 121),Z7134,(R u65 Z24 65)⟩,⟨(R u1 Z814 1),(R (R Z4194 u87 87) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1640,(R Z5326 u91 91),Z1640,Z1640⟩,⟨Z2323,Z6176,Z2323,Z2323⟩⟩,⟨⟨(R u65 Z207 65),Z3415,Z7398,(R u65 Z207 65)⟩,⟨(R u117 Z1067 117),Z4404,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1860 68),Z5509,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2602,Z6362,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z422 65),Z3637,Z7751,(R u65 Z422 65)⟩,⟨Z1305,Z4700,Z1305,Z1305⟩,⟨Z2008,Z5723,Z2008,Z2008⟩,⟨(R u117 Z2751 117),Z6558,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z696 78),Z3830,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u78 Z1529 78),Z5135,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u106 Z2188 106),Z6004,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2936 121),Z6809,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3211,Z7199,(R u68 (R u65 Z62 65) 68)⟩,⟨Z897,(R Z4242 u87 87),Z897,Z897⟩,⟨Z1712,(R (R Z5366 u48 48) u112 112),Z1712,Z1712⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6224,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩⟩,⟨⟨Z277,Z3469,Z7509,Z277⟩,⟨Z1113,Z4464,Z1113,Z1113⟩,⟨(R u117 Z1911 117),(R (R Z5559 u48 48) u112 112),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2661,Z6409,Z2661,Z2661⟩⟩,⟨⟨Z493,Z3689,Z7837,Z493⟩,⟨Z1358,(R (R Z4972 u48 48) u112 112),Z1358,Z1358⟩,⟨Z2034,(R (R Z5799 u48 48) u112 112),Z2034,Z2034⟩,⟨(R u117 Z2787 117),Z6610,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z712,Z3877,Z712,Z712⟩,⟨(R u78 Z1546 78),Z5185,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2217,Z6044,Z2217,Z2217⟩,⟨(R u57 Z2955 57),Z6905,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3317,Z7249,(R u4 Z149 4)⟩,⟨Z942,Z4308,Z942,Z942⟩,⟨Z1788,(R Z5422 u91 91),Z1788,Z1788⟩,⟨Z2439,(R Z6276 u77 77),Z2439,Z2439⟩⟩,⟨⟨(R Z332 u87 87),Z3527,Z7590,(R Z332 u87 87)⟩,⟨Z1146,Z4604,Z1146,Z1146⟩,⟨Z1948,Z5607,Z1948,Z1948⟩,⟨Z2700,Z6456,Z2700,Z2700⟩⟩,⟨⟨Z546,Z3738,Z546,Z546⟩,⟨(R u92 (R Z1445 u91 91) 92),(R Z5065 u87 87),(R u92 (R Z1445 u91 91) 92),(R u92 (R Z1445 u91 91) 92)⟩,⟨(R u57 Z2097 57),(R (R Z5842 u48 48) u112 112),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u120 Z2891 120),Z6662,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z731,(R Z4064 u91 91),Z731,Z731⟩,⟨Z1567,(R Z5239 u87 87),Z1567,Z1567⟩,⟨Z2239,Z6084,Z2239,Z2239⟩,⟨(R u57 Z3010 57),Z6942,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3357,(R Z7298 u77 77),(R u68 Z165 68)⟩,⟨(R u68 Z1006 68),(R Z4348 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),(R Z5473 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6318,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z367 68),Z3575,Z7653,(R u68 Z367 68)⟩,⟨(R u120 Z1224 120),(R (R Z4663 u48 48) u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1976,Z5652,Z1976,Z1976⟩,⟨(R u53 Z2732 53),Z6537,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u92 (R u68 Z592 68) 92),Z3787,(R u92 (R u68 Z592 68) 92),(R u92 (R u68 Z592 68) 92)⟩,⟨(R Z1497 u77 77),(R Z5100 u91 91),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u106 Z2169 106),Z5962,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2918 57),Z6728,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z757 u77 77),Z4146,(R Z757 u77 77),(R Z757 u77 77)⟩,⟨(R (R Z1605 u87 87) u91 91),(R Z5286 u87 87),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨(R u106 Z2282 106),Z6132,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3076 u28 28),Z7006,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u92 Z3093 92),Z7085,(R u1 Z8 1)⟩,⟨(R (R Z781 u14 14) u48 48),(R (R Z4163 u48 48) u112 112),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R u64 Z1615 64),(R (R (R Z5295 u48 48) u87 87) u112 112),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2302,Z6144,Z2302,Z2302⟩⟩,⟨⟨(R u68 Z170 68),Z3376,(R Z7333 u77 77),(R u68 Z170 68)⟩,⟨(R u68 Z1015 68),(R Z4364 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1833 4),(R Z5483 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6328,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z378 68),Z3591,Z7682,(R u68 Z378 68)⟩,⟨(R u57 Z1239 57),(R (R Z4668 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1986,Z5681,Z1986,Z1986⟩,⟨(R u117 Z2739 117),Z6544,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z621 u14 14),Z3794,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1502,(R (R Z5108 u48 48) u112 112),Z1502,Z1502⟩,⟨(R u106 Z2176 106),Z5978,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2925 57),Z6751,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3171 64),(R Z7175 u77 77),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R Z4204 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1656 u128 128),Z5332,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2346 u77 77),Z6194,(R Z2346 u77 77),(R Z2346 u77 77)⟩⟩,⟨⟨Z228,Z3424,Z7431,Z228⟩,⟨Z1087,Z4420,Z1087,Z1087⟩,⟨Z1871,Z5516,Z1871,Z1871⟩,⟨Z2611,Z6374,Z2611,Z2611⟩⟩,⟨⟨(R Z461 u14 14),Z3647,Z7763,(R Z461 u14 14)⟩,⟨(R Z1314 u28 28),Z4722,(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2014,(R (R Z5735 u48 48) u112 112),Z2014,Z2014⟩,⟨(R u53 Z2760 53),Z6574,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 (R Z701 u77 77) 78),Z3840,(R u78 (R Z701 u77 77) 78),(R u78 (R Z701 u77 77) 78)⟩,⟨(R u78 Z1534 78),Z5146,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2195,Z6014,Z2195,Z2195⟩,⟨(R u121 Z2941 121),Z6845,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3257,Z7217,(R u4 (R u1 Z89 1) 4)⟩,⟨Z914,(R Z4252 u87 87),Z914,Z914⟩,⟨(R u106 Z1743 106),(R (R Z5397 u48 48) u112 112),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2414,(R Z6242 u77 77),Z2414,Z2414⟩⟩,⟨⟨Z302,Z3475,Z7532,Z302⟩,⟨Z1121,(R (R Z4488 u48 48) u112 112),Z1121,Z1121⟩,⟨Z1924,(R (R Z5570 u48 48) u112 112),Z1924,Z1924⟩,⟨Z2668,Z6418,Z2668,Z2668⟩⟩,⟨⟨Z517,Z3719,Z517,Z517⟩,⟨(R u92 Z1431 92),(R (R Z5022 u48 48) u112 112),(R u92 Z1431 92),(R u92 Z1431 92)⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z5817 u48 48) u112 112),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u53 Z2818 53),Z6630,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z717,Z3882,Z717,Z717⟩,⟨Z1556,(R (R Z5209 u87 87) u91 91),Z1556,Z1556⟩,⟨Z2224,Z6054,Z2224,Z2224⟩,⟨(R u121 Z2977 121),(R Z6917 u77 77),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3327,Z7254,(R u4 Z154 4)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4318 u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1799,(R Z5434 u91 91),Z1799,Z1799⟩,⟨Z2444,Z6294,Z2444,Z2444⟩⟩,⟨⟨(R u4 Z340 4),Z3539,Z7601,(R u4 Z340 4)⟩,⟨Z1183,Z4626,Z1183,Z1183⟩,⟨Z1957,Z5631,Z1957,Z1957⟩,⟨(R u120 Z2709 120),Z6470,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u4 Z561 4),Z3753,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1455,(R Z5073 u91 91),Z1455,Z1455⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5851 u48 48) u112 112),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u120 Z2901 120),Z6680,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z740,Z4104,Z740,Z740⟩,⟨Z1572,(R Z5247 u87 87),Z1572,Z1572⟩,⟨Z2252,Z6092,Z2252,Z2252⟩,⟨(R u57 Z3015 57),Z6950,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3105,Z7098,(R u1 Z16 1)⟩,⟨(R u78 Z785 78),Z4172,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u64 Z1622 64),(R Z5312 u87 87),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2313,Z6152,Z2313,Z2313⟩⟩,⟨⟨(R u68 Z174 68),Z3384,(R Z7358 u77 77),(R u68 Z174 68)⟩,⟨(R u53 Z1032 53),Z4380,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),(R (R (R Z5489 u48 48) u91 91) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2576,Z6336,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z392 1),Z3596,Z7735,(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R (R Z4672 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1998,(R (R Z5688 u48 48) u112 112),Z1998,Z1998⟩,⟨(R u117 Z2743 117),Z6549,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z689 78),Z3801,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1509,Z5115,Z1509,Z1509⟩,⟨(R u106 Z2180 106),Z5990,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2929 57),Z6761,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3175,(R Z7184 u77 77),(R u65 Z33 65)⟩,⟨Z877,(R Z4220 u87 87),Z877,Z877⟩,⟨(R u1 Z1677 1),Z5339,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6206,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩⟩,⟨⟨(R Z254 u14 14),Z3430,Z7458,(R Z254 u14 14)⟩,⟨Z1095,(R (R Z4442 u48 48) u112 112),Z1095,Z1095⟩,⟨(R u53 Z1885 53),Z5530,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2635,Z6384,Z2635,Z2635⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3674,Z7783,(R (R Z466 u14 14) u42 42)⟩,⟨(R u92 Z1325 92),(R (R Z4914 u48 48) u112 112),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2024,Z5745,Z2024,Z2024⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6590,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z705,Z3861,Z705,Z705⟩,⟨(R u78 Z1538 78),Z5170,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2202,Z6030,Z2202,Z2202⟩,⟨(R u121 Z2945 121),Z6860,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3261 u128 128),Z7228,(R u68 (R u65 Z115 65) 68)⟩,⟨Z922,Z4262,Z922,Z922⟩,⟨(R u106 Z1755 106),(R (R Z5402 u48 48) u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2418,(R Z6258 u77 77),Z2418,Z2418⟩⟩,⟨⟨Z307,Z3493,Z7564,Z307⟩,⟨Z1126,Z4512,Z1126,Z1126⟩,⟨Z1935,Z5576,Z1935,Z1935⟩,⟨(R Z2692 u56 56),Z6430,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z526,Z3726,Z526,Z526⟩,⟨(R u92 Z1436 92),(R (R Z5039 u48 48) u112 112),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R u120 Z2062 120),(R (R Z5822 u48 48) u112 112),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u53 Z2822 53),Z6638,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z721,Z3886,Z721,Z721⟩,⟨Z1560,(R (R Z5217 u87 87) u91 91),Z1560,Z1560⟩,⟨Z2232,Z6068,Z2232,Z2232⟩,⟨(R u121 Z2981 121),(R Z6923 u77 77),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3337,Z7262,(R u4 Z158 4)⟩,⟨(R u4 Z980 4),(R Z4328 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,(R Z5441 u91 91),Z1808,Z1808⟩,⟨(R Z2448 u112 112),Z6302,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u4 Z347 4),Z3548,Z7644,(R u4 Z347 4)⟩,⟨(R Z1205 u56 56),(R (R Z4650 u48 48) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1965,(R (R Z5636 u48 48) u112 112),Z1965,Z1965⟩,⟨(R u53 Z2723 53),Z6480,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u92 (R u68 Z580 68) 92),Z3775,(R u92 (R u68 Z580 68) 92),(R u92 (R u68 Z580 68) 92)⟩,⟨Z1472,Z5077,Z1472,Z1472⟩,⟨(R u121 Z2125 121),Z5856,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u120 Z2908 120),Z6694,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z750,Z4128,Z750,Z750⟩,⟨Z1589,(R Z5256 u87 87),Z1589,Z1589⟩,⟨(R Z2267 u48 48),Z6110,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z3036 121),Z6978,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 (R u53 Z3123 53) 57),Z7115,(R u65 Z21 65)⟩,⟨(R u78 Z796 78),Z4186,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1635,(R Z5319 u91 91),Z1635,Z1635⟩,⟨Z2320,(R Z6170 u77 77),Z2320,Z2320⟩⟩,⟨⟨(R u1 Z186 1),Z3390,(R Z7367 u77 77),(R u1 Z186 1)⟩,⟨(R u117 Z1056 117),(R (R Z4396 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1854 68),(R Z5494 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2598,Z6350,Z2598,Z2598⟩⟩,⟨⟨(R u1 Z405 1),Z3632,Z7739,(R u1 Z405 1)⟩,⟨(R Z1282 u91 91),Z4688,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2004,Z5696,Z2004,Z2004⟩,⟨(R u117 Z2748 117),Z6554,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z693 78),Z3808,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1518,Z5125,Z1518,Z1518⟩,⟨(R u106 Z2185 106),Z5998,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2933 121),Z6802,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3207 u128 128),Z7192,(R u4 (R u1 Z37 1) 4)⟩,⟨Z888,(R Z4230 u87 87),Z888,Z888⟩,⟨(R u65 Z1698 65),Z5350,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u78 Z2383 78),Z6216,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u78 Z268 78),Z3446,Z7502,(R u78 Z268 78)⟩,⟨Z1103,Z4450,Z1103,Z1103⟩,⟨(R u117 Z1905 117),Z5540,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2648,Z6394,Z2648,Z2648⟩⟩,⟨⟨(R u78 Z478 78),Z3683,Z7794,(R u78 Z478 78)⟩,⟨(R u92 Z1329 92),(R Z4952 u91 91),(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨Z2028,Z5794,Z2028,Z2028⟩,⟨(R u117 Z2784 117),Z6604,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z709,Z3874,Z709,Z709⟩,⟨(R u78 Z1543 78),(R (R Z5176 u48 48) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2212,(R Z6038 u77 77),Z2212,Z2212⟩,⟨(R u57 Z2950 57),(R Z6901 u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u64 Z3271 64),Z7234,(R u4 Z144 4)⟩,⟨Z938,Z4292,Z938,Z938⟩,⟨Z1773,Z5417,Z1773,Z1773⟩,⟨(R Z2423 u48 48),(R Z6270 u77 77),(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R Z328 u87 87),Z3501,Z7575,(R Z328 u87 87)⟩,⟨Z1135,Z4548,Z1135,Z1135⟩,⟨Z1942,(R (R Z5591 u48 48) u112 112),Z1942,Z1942⟩,⟨(R u120 Z2697 120),Z6453,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R Z543 u91 91),Z3733,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u92 (R Z1442 u91 91) 92),(R (R Z5058 u87 87) u91 91),(R u92 (R Z1442 u91 91) 92),(R u92 (R Z1442 u91 91) 92)⟩,⟨(R Z2078 u112 112),(R (R Z5838 u48 48) u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u117 Z2843 117),Z6646,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z725,(R Z4056 u87 87),Z725,Z725⟩,⟨Z1564,(R Z5233 u87 87),Z1564,Z1564⟩,⟨Z2236,Z6078,Z2236,Z2236⟩,⟨(R u57 Z3001 57),Z6934,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3352,(R Z7294 u77 77),(R u68 Z162 68)⟩,⟨(R u68 Z999 68),(R (R (R Z4342 u48 48) u91 91) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1816,(R (R (R Z5447 u48 48) u91 91) u112 112),Z1816,Z1816⟩,⟨(R Z2452 u112 112),Z6312,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u68 Z361 68),Z3568,Z7648,(R u68 Z361 68)⟩,⟨(R u120 Z1221 120),(R (R Z4656 u48 48) u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1973,Z5642,Z1973,Z1973⟩,⟨(R u53 Z2728 53),Z6533,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3783,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1484,(R Z5088 u91 91),Z1484,Z1484⟩,⟨(R u106 Z2164 106),Z5954,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2914 57),Z6719,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z754 u77 77),Z4138,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R Z1602 u91 91),(R (R (R Z5278 u48 48) u87 87) u112 112),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u106 Z2272 106),Z6122,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3052,Z7002,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 (R u117 Z3149 117) 121),Z7138,(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R (R Z4196 u87 87) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u92 Z1643 92),Z5327,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2332,Z6178,Z2332,Z2332⟩⟩,⟨⟨(R u65 Z208 65),Z3417,Z7401,(R u65 Z208 65)⟩,⟨(R u117 Z1069 117),Z4412,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1862 68),Z5510,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2605,Z6364,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z427 65),Z3641,Z7755,(R u65 Z427 65)⟩,⟨(R Z1310 u28 28),Z4702,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2009,(R (R Z5725 u48 48) u112 112),Z2009,Z2009⟩,⟨(R u117 Z2752 117),Z6561,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z697 78),Z3833,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1530,(R (R Z5141 u48 48) u112 112),Z1530,Z1530⟩,⟨Z2189,Z6006,Z2189,Z2189⟩,⟨(R u121 Z2937 121),Z6819,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u64 Z3220 64),Z7202,(R u68 (R u65 Z63 65) 68)⟩,⟨Z903,(R Z4244 u87 87),Z903,Z903⟩,⟨(R Z1734 u42 42),Z5371,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u78 Z2394 78),Z6226,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨Z281,Z3470,Z7522,Z281⟩,⟨Z1114,Z4466,Z1114,Z1114⟩,⟨(R u117 Z1913 117),Z5564,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2662,Z6410,Z2662,Z2662⟩⟩,⟨⟨Z503,Z3690,Z7843,Z503⟩,⟨(R Z1363 u28 28),(R (R Z4984 u48 48) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2051 u48 48) u56 56),(R (R Z5800 u48 48) u112 112),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u117 Z2788 117),Z6612,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z713,Z3878,Z713,Z713⟩,⟨Z1548,Z5192,Z1548,Z1548⟩,⟨Z2220,Z6046,Z2220,Z2220⟩,⟨(R u121 Z2973 121),Z6907,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3319,Z7250,(R u4 Z150 4)⟩,⟨(R (R Z964 u87 87) u91 91),Z4310,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1789,(R Z5423 u91 91),Z1789,Z1789⟩,⟨Z2440,(R Z6278 u77 77),Z2440,Z2440⟩⟩,⟨⟨(R Z333 u87 87),Z3530,Z7594,(R Z333 u87 87)⟩,⟨Z1151,Z4616,Z1151,Z1151⟩,⟨Z1949,(R (R Z5618 u48 48) u112 112),Z1949,Z1949⟩,⟨(R u120 Z2703 120),Z6458,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u4 Z548 4),Z3739,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u92 Z1446 92),(R (R (R Z5066 u48 48) u87 87) u112 112),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u57 Z2099 57),(R (R Z5844 u48 48) u112 112),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u120 Z2892 120),Z6664,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z736,Z4080,Z736,Z736⟩,⟨Z1568,(R (R (R Z5240 u48 48) u87 87) u112 112),Z1568,Z1568⟩,⟨Z2240,Z6085,Z2240,Z2240⟩,⟨(R u57 Z3011 57),Z6943,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3359,(R Z7303 u77 77),(R u68 Z166 68)⟩,⟨(R u68 Z1008 68),(R Z4350 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1825 4),(R (R (R Z5474 u48 48) u91 91) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6320,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),Z3577,Z7656,(R u68 Z371 68)⟩,⟨(R u120 Z1226 120),(R (R Z4664 u48 48) u112 112),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1977,(R (R Z5656 u48 48) u112 112),Z1977,Z1977⟩,⟨(R u53 Z2735 53),Z6538,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z615,Z3789,Z615,Z615⟩,⟨(R Z1498 u77 77),(R Z5101 u91 91),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u106 Z2171 106),(R Z5966 u77 77),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2919 57),Z6734,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z758,Z4154,Z758,Z758⟩,⟨Z1606,(R Z5290 u87 87),Z1606,Z1606⟩,⟨(R u106 Z2284 106),Z6134,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3086,Z7013,Z3086,Z3086⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44021 ok44021)
