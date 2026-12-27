import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s33751 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178841) (lf 936836688792485920) (lf 90117)) (node (lf 7046897705) (lf 9371729710346070769708) (lf 7046897705) (lf 7046897705)) (node (lf 16174948553) (lf 9150593986731289870426) (lf 16174948553) (lf 16174948553)) (node (lf 8523751535) (lf 140746884087820) (lf 8523751535) (lf 8523751535))) (node (node (lf 1646737) (lf 9060139013) (lf 1044926379994873894) (lf 1646737)) (node (lf 62125695688749) (lf 9297969756748374245422) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101272279) (lf 1022399588314824718) (lf 15101272279) (lf 15101272279)) (node (lf 8121131061) (lf 1153029266276384782) (lf 8121131061) (lf 8121131061))) (node (node (lf 945853788618670227) (lf 102263641554998) (lf 1044953867785797692) (lf 945853788618670227)) (node (lf 136901614280857) (lf 8043618184630142189620) (lf 136901614280857) (lf 136901614280857)) (node (lf 12986944728738600517664) (lf 87967574491168) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1007675) (lf 122052099407892) (lf 1007675) (lf 1007675))) (node (node (lf 188431) (lf 1026940570868416602) (lf 188431) (lf 188431)) (node (lf 14430036163) (lf 1144039658134208566) (lf 14430036163) (lf 14430036163)) (node (lf 66527500754985) (lf 140754334285892) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293461) (lf 140747555176470) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1138823) (lf 3514795) (lf 1153035864554209312) (lf 1138823)) (node (lf 11745468587) (lf 1080958476085542956) (lf 11745468587) (lf 11745468587)) (node (lf 14430134419) (lf 9150621011627589025888) (lf 14430134419) (lf 14430134419)) (node (lf 62129856716849) (lf 5903633721598635327502) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 765696608578928779) (lf 1116987273641295879) (lf 8191183127821809025072) (lf 765696608578928779)) (node (lf 8855234388183685070992) (lf 8486340039101441851438) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1794139) (lf 1022439170734014478) (lf 1794139) (lf 1794139)) (node (lf 8121147495) (lf 720658405899026452) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910037) (lf 131950455947318) (lf 140750776664134) (lf 1677910037)) (node (lf 1423171021246464044) (lf 9371927873127721943092) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1153045214564843680) (lf 1022425978070679588) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2089087) (lf 8191048005539336503318) (lf 2089087) (lf 2089087))) (node (node (lf 1335331) (lf 1080987063388209159) (lf 1335331) (lf 1335331)) (node (lf 13490512069) (lf 9150548933142830039098) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388489) (lf 17181728860) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211559) (lf 8560289131788860375062) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1613957) (lf 3457387) (lf 8191147092427720228900) (lf 1613957)) (node (lf 90673421184014633310388236) (lf 9298122878036193493036) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 52232641372183) (lf 9372063007504822370404) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303419117745) (lf 6493974567954688507918) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11745222795) (lf 1026916381478387758) (lf 1153040263674527792) (lf 11745222795)) (node (lf 33538930286613) (lf 9150566940944269787182) (lf 33538930286613) (lf 33538930286613)) (node (lf 1826911) (lf 124809468690452) (lf 1826911) (lf 1826911)) (node (lf 2039929) (lf 792721498568917012) (lf 2039929) (lf 2039929))) (node (node (lf 972878685320454294) (lf 1026922978548154426) (lf 140752387293276) (lf 972878685320454294)) (node (lf 12349472928) (lf 9372026952319524274228) (lf 12349472928) (lf 12349472928)) (node (lf 130307766132901) (lf 1022418282294476848) (lf 130307766132901) (lf 130307766132901)) (node (lf 17249050849) (lf 738672806287671318) (lf 17249050849) (lf 17249050849))) (node (node (lf 125906229436579) (lf 1135032459483644004) (lf 125906229436579) (lf 125906229436579)) (node (lf 129756332327052) (lf 8855464078357723643962) (lf 129756332327052) (lf 129756332327052)) (node (lf 811083) (lf 7969633027961332547596) (lf 811083) (lf 811083)) (node (lf 3277113) (lf 972862187813437466) (lf 3277113) (lf 3277113)))) (node (node (node (lf 598033) (lf 3473785) (lf 1044925280483508260) (lf 598033)) (node (lf 26941189316623) (lf 9371972904725949218860) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798002144061571270) (lf 1022399588180606988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007251) (lf 792711603769704462) (lf 2007251) (lf 2007251))) (node (node (lf 14026940559) (lf 1008905281503756340) (lf 1153040264211398712) (lf 14026940559)) (node (lf 3825655831) (lf 9150666020136072118318) (lf 3825655831) (lf 3825655831)) (node (lf 140202699612375) (lf 140752723296278) (lf 140202699612375) (lf 140202699612375)) (node (lf 136905641238745) (lf 140748628738068) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2214813719) (lf 981902375571374166) (lf 2214813719) (lf 2214813719)) (node (lf 1614019) (lf 1080981565829988406) (lf 1614019) (lf 1614019)) (node (lf 135805324288167) (lf 1044959920468590648) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293449) (lf 7969786155846221561878) (lf 3293449) (lf 3293449))) (node (node (lf 127005338427555) (lf 1135043454465704056) (lf 127005338427555) (lf 127005338427555)) (node (lf 130856783577230) (lf 9150566962934502342742) (lf 130856783577230) (lf 130856783577230)) (node (lf 7584194605) (lf 720652910220017676) (lf 7584194605) (lf 7584194605)) (node (lf 3162439) (lf 7305658338692754096160) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286727) (lf 3293529) (lf 140748226265120) (lf 286727)) (node (lf 15637749927) (lf 8264952087519248678956) (lf 15637749927) (lf 15637749927)) (node (lf 15101206729) (lf 9371972930014716657754) (lf 15101206729) (lf 15101206729)) (node (lf 8523735087) (lf 1153040261258608652) (lf 8523735087) (lf 8523735087))) (node (node (lf 7379454317793767374980) (lf 810742499852582956) (lf 1153030367398641702) (lf 7379454317793767374980)) (node (lf 11215841098488869093392) (lf 981880382318624814) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136904298930391) (lf 1022408384407977998) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980582645) (lf 7969930266636251168782) (lf 16980582645) (lf 16980582645))) (node (node (lf 1243022085866012676) (lf 119855827861558) (lf 17180622908) (lf 1243022085866012676)) (node (lf 1531963) (lf 8855274923874838855732) (lf 1531963) (lf 1531963)) (node (lf 141302345490649) (lf 1022435873407041568) (lf 141302345490649) (lf 141302345490649)) (node (lf 2056379) (lf 999907975236206612) (lf 2056379) (lf 2056379))) (node (node (lf 10551960966120767406094) (lf 1080983766396960858) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 8486466154191170060422) (lf 1144040757645852726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 1044959921408114758) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277079) (lf 8560181045397803286550) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3457381) (lf 1153040262600785952) (lf 1335435)) (node (lf 11745452195) (lf 7896044227642150830124) (lf 11745452195) (lf 11745452195)) (node (lf 16443449541) (lf 9298240000213807661152) (lf 16443449541) (lf 16443449541)) (node (lf 13577312605488510795824) (lf 675618013457858574) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1206988890263601156) (lf 1144008872278605868) (lf 891809487940714544) (lf 1206988890263601156)) (node (lf 3959873587) (lf 9371783754641110941742) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 124804636262420) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8523800663) (lf 82467398795284) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797333) (lf 136348502523958) (lf 8191327260602071187536) (lf 2214797333)) (node (lf 483375) (lf 9298167918430513791028) (lf 483375) (lf 483375)) (node (lf 811075) (lf 1044959919126413348) (lf 811075) (lf 811075)) (node (lf 9445881521099734106334) (lf 6125039690877872898070) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12013838499) (lf 1135030260460388448) (lf 12013838499) (lf 12013838499)) (node (lf 14027399365) (lf 8486484160886587736122) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803241) (lf 140754334498910) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375405) (lf 8191075029336124031002) (lf 3375405) (lf 3375405)))) (node (node (node (lf 319495) (lf 3441009) (lf 7674674287159932289060) (lf 319495)) (node (lf 95119232770189) (lf 9150566939844758159404) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441748167) (lf 9372026979807314968678) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445818464107209818288) (lf 7969714093854136991758) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2214731791) (lf 1080959577141149742) (lf 1153049059767681072) (lf 2214731791)) (node (lf 93091568025198314593337364) (lf 9150593962542034059310) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 69825498701911) (lf 1022405086409916438) (lf 69825498701911) (lf 69825498701911)) (node (lf 13872496543863466164280) (lf 936836688792256532) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627475) (lf 1035930175722176519) (lf 12550627475) (lf 12550627475)) (node (lf 140749837828256) (lf 963872580610506806) (lf 140749837828256) (lf 140749837828256)) (node (lf 9003074085041039229124) (lf 1022425978875985968) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 9482770506747171700960) (lf 8560027923010472411158) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 8412490009117514285188) (lf 1117019160351539302) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14966988999) (lf 8855473085556978401338) (lf 14966988999) (lf 14966988999)) (node (lf 1941731) (lf 1152999579327774732) (lf 1941731) (lf 1941731)) (node (lf 3506491) (lf 8191246166121964421146) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79791760605869320014184452) (lf 3375485) (lf 6789194543922755797030) (lf 79791760605869320014184452)) (node (lf 97318524510351) (lf 9372026947921477763116) (lf 97318524510351) (lf 97318524510351)) (node (lf 9076798002144061472918) (lf 1022408384273760268) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023635) (lf 1153018271159943182) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 1026919680147488820) (lf 8560289150480558047288) (lf 11879587985)) (node (lf 31339772813353) (lf 9372062977818008420398) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843297) (lf 84669039607834) (lf 1843297) (lf 1843297)) (node (lf 141303956185273) (lf 972874282441244692) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214780943) (lf 1026938371845161046) (lf 2214780943) (lf 2214780943)) (node (lf 15369576645) (lf 1080983764853276726) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266394310) (lf 108858295500860) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244301) (lf 1153018271696814102) (lf 3244301) (lf 3244301))) (node (node (lf 1035923583082487942) (lf 1144050653854679160) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 62128917192777) (lf 9150593984532266614870) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177957) (lf 6789194529629104635916) (lf 16175177957) (lf 16175177957)) (node (lf 3293511) (lf 1153012774809681952) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 891800693324169248) (lf 548875)) (node (lf 12416589993) (lf 9150395803058917769260) (lf 12416589993) (lf 12416589993)) (node (lf 1728595) (lf 9372026973210245202010) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 1153049057351761932) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033271307) (lf 981879285827190828) (lf 1153040263003439142) (lf 5033271307)) (node (lf 11879702697) (lf 1080959575597170734) (lf 11879702697) (lf 11879702697)) (node (lf 15101272265) (lf 124804099702798) (lf 15101272265) (lf 15101272265)) (node (lf 16980549861) (lf 1153035863346249742) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838659603) (lf 125353251864630) (lf 1153030369411907652) (lf 5838659603)) (node (lf 137451504287914) (lf 8265105214304626065460) (lf 137451504287914) (lf 137451504287914)) (node (lf 141302345490593) (lf 140752723378208) (lf 141302345490593) (lf 141302345490593)) (node (lf 14020088513050675216444) (lf 122052099670036) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1297089471455625232) (lf 1144034161046044762) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5973286983) (lf 1135043453861691446) (lf 5973286983) (lf 5973286983)) (node (lf 108807751456828358694338600) (lf 1022439175163199568) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277089) (lf 1153035863883120662) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3424615) (lf 8560289137286418513952) (lf 1597603)) (node (lf 12550758539) (lf 8486340038001930223660) (lf 12550758539) (lf 12550758539)) (node (lf 134154915823812) (lf 9372081019704308629600) (lf 134154915823812) (lf 134154915823812)) (node (lf 132507192074417) (lf 8191029986742780477454) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1155211) (lf 95666437537838) (lf 999895880608219184) (lf 1155211)) (node (lf 12550824099) (lf 8855401021365870575662) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 124805710135316) (lf 122610245066907) (lf 122610245066907)) (node (lf 7986667575) (lf 999881586956746772) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972959257) (lf 139646432886791) (lf 140751447752784) (lf 5972959257)) (node (lf 8523276335) (lf 9150611980239078457396) (lf 8523276335) (lf 8523276335)) (node (lf 1859779) (lf 1022418281623388198) (lf 1859779) (lf 1859779)) (node (lf 1148555360443678942) (lf 7231844335302459260950) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8338730055520019054755) (lf 1035953267547095140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077641) (lf 9371927876426256826426) (lf 15638077641) (lf 15638077641)) (node (lf 9150634525732254580904) (lf 639588114242846732) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3244337) (lf 1153012774407028762) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3391859) (lf 936838887815741476) (lf 1368199)) (node (lf 792728653582860428) (lf 8855446056262632734764) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610110881943) (lf 9298276037806919712880) (lf 122610110881943) (lf 122610110881943)) (node (lf 958547) (lf 1153009475066789902) (lf 958547) (lf 958547))) (node (node (lf 3288473613) (lf 1144009971790233646) (lf 140749836877880) (lf 3288473613)) (node (lf 101167217918116) (lf 8855464071760653877294) (lf 101167217918116) (lf 101167217918116)) (node (lf 6376087639) (lf 124804636573718) (lf 6376087639) (lf 6376087639)) (node (lf 141303956299993) (lf 828752495148040212) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14698373275) (lf 1116994971229945914) (lf 14698373275) (lf 14698373275)) (node (lf 14161600707) (lf 1035930175722176566) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 1044959919931719728) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293443) (lf 747680005542428694) (lf 3293443) (lf 3293443))) (node (node (lf 1368103) (lf 1144040758250029158) (lf 1368103) (lf 1368103)) (node (lf 14966988943) (lf 9150666026733141884986) (lf 14966988943) (lf 14966988943)) (node (lf 2056431) (lf 76969840640012) (lf 2056431) (lf 2056431)) (node (lf 3350935) (lf 1153043560733065242) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384583) (lf 3473789) (lf 8560081975002093977638) (lf 1384583)) (node (lf 96218744414351) (lf 810743594062610478) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526963769431) (lf 124803965485068) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056371) (lf 1153022669206519822) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 1116991672560844852) (lf 1044943972181000252) (lf 1543675923)) (node (lf 11511025036863824265240) (lf 981883680853508148) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690018385) (lf 1022439171539320858) (lf 53332690018385) (lf 53332690018385)) (node (lf 9445854497302812360888) (lf 140749299908628) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6375612431) (lf 1080981567373705302) (lf 6375612431) (lf 6375612431)) (node (lf 56630687899719) (lf 1080987063388209206) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 118753900298300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162383) (lf 8191183113528157863958) (lf 3162383) (lf 3162383))) (node (node (lf 3288670247) (lf 783720896786710572) (lf 3288670247) (lf 3288670247)) (node (lf 1513271052884049936) (lf 9298194958719975735382) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16980484325) (lf 792710506405560332) (lf 16980484325) (lf 16980484325)) (node (lf 3260753) (lf 8560081971703559094304) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 7969930276531855818784) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 963864884029079596) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 8855464099248444571744) (lf 1728707) (lf 1728707)) (node (lf 2089199) (lf 936826793187508238) (lf 2089199) (lf 2089199))) (node (node (lf 11476770955) (lf 1035922479140667399) (lf 1153043561538371622) (lf 11476770955)) (node (lf 11879686289) (lf 7896044228741662457902) (lf 11879686289) (lf 11879686289)) (node (lf 16711884953) (lf 1130517865209397262) (lf 16711884953) (lf 16711884953)) (node (lf 16443547829) (lf 140747018567694) (lf 16443547829) (lf 16443547829))) (node (node (lf 963853893275631750) (lf 126452897726518) (lf 7969930297422576746566) (lf 963853893275631750)) (node (lf 33539064504365) (lf 8486484157588052852788) (lf 33539064504365) (lf 33539064504365)) (node (lf 141302345375905) (lf 1022413883442593828) (lf 141302345375905) (lf 141302345375905)) (node (lf 1153060609606975724) (lf 140753058463764) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 15100813457) (lf 1026943869403299936) (lf 15100813457) (lf 15100813457)) (node (lf 7047028805) (lf 8265105217603160948794) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803303) (lf 140752723837016) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227941) (lf 1153040261929697302) (lf 3227941) (lf 3227941)))) (node (node (node (lf 303109) (lf 3228009) (lf 1153012775078117412) (lf 303109)) (node (lf 26941055082509) (lf 9371783753541599313964) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106587207) (lf 9371981942711529554020) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303419347153) (lf 7674539167076483022862) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1417357) (lf 837765192095219719) (lf 1153029268558086192) (lf 1417357)) (node (lf 33538930286643) (lf 8265123225404600696878) (lf 33538930286643) (lf 33538930286643)) (node (lf 1126021967331868826) (lf 15234203668) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17114783975) (lf 999883785980035092) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877015) (lf 981886982408585274) (lf 140751984623704) (lf 14563877015)) (node (lf 12416589985) (lf 9150620987438333214772) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076773038304280644) (lf 124805710577702) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 17249067249) (lf 8191075027137100775446) (lf 17249067249) (lf 17249067249))) (node (node (lf 88253503491431971867082756) (lf 1080989263955099748) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15906513037) (lf 9150593969139103825978) (lf 15906513037) (lf 15906513037)) (node (lf 893003) (lf 6493893502061884063756) (lf 893003) (lf 893003)) (node (lf 3522869) (lf 828746997858500634) (lf 3522869) (lf 3522869)))) (node (node (node (lf 204807) (lf 3375481) (lf 140748494700580) (lf 204807)) (node (lf 1062944631225090188) (lf 8486529189186280128556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 118211661586583) (lf 16845135932) (lf 118211661586583) (lf 118211661586583)) (node (lf 111830139851395718072385586) (lf 747675607495917582) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436219409) (lf 98959670804487) (lf 1153030368606601272) (lf 5436219409)) (node (lf 134152566751396) (lf 8855473078959908634670) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101321435) (lf 124804636835862) (lf 15101321435) (lf 15101321435)) (node (lf 136905775325369) (lf 999889283538255892) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10738679948) (lf 1144016568860000314) (lf 10738679948) (lf 10738679948)) (node (lf 11953940559313576148996) (lf 1144016568389681206) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798886) (lf 124806918275128) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178761) (lf 8560036930209727168534) (lf 3178761) (lf 3178761))) (node (node (lf 88859811084653856798556166) (lf 1135039056553410672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040845455) (lf 9372062984415078187066) (lf 16040845455) (lf 16040845455)) (node (lf 1126030764565872810) (lf 6124994649384040972300) (lf 1126030764565872810) (lf 1126030764565872810)) (node (lf 3227973) (lf 738678303845810208) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384581) (lf 3383707) (lf 7674674288259443916838) (lf 1384581)) (node (lf 1071953480082866318) (lf 8412526041208705155118) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 66526963769369) (lf 1044959917515800588) (lf 66526963769369) (lf 66526963769369)) (node (lf 9224480056518695862450) (lf 1044913185855340558) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013723795) (lf 1144013270325116980) (lf 1044949469739221052) (lf 12013723795)) (node (lf 12416622761) (lf 1116991671687888948) (lf 12416622761) (lf 12416622761)) (node (lf 53332555800609) (lf 1022407286104293408) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445854496202495295672) (lf 1044936275599491092) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6375563287) (lf 1144031962157006934) (lf 6375563287) (lf 6375563287)) (node (lf 12027736550504451858438) (lf 1035953265466703926) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 66528037642343) (lf 127558583386172) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178773) (lf 972859988790181910) (lf 3178773) (lf 3178773))) (node (node (lf 3825541157) (lf 8412499018511429255212) (lf 3825541157) (lf 3825541157)) (node (lf 1712329) (lf 9298276023513268551766) (lf 1712329) (lf 1712329)) (node (lf 16980484269) (lf 8191183108030599725068) (lf 16980484269) (lf 16980484269)) (node (lf 3408215) (lf 7305739403486046912544) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 548869) (lf 3211609) (lf 972865486348320800) (lf 548869)) (node (lf 11342766245) (lf 810742494550982700) (lf 11342766245) (lf 11342766245)) (node (lf 16175079633) (lf 9298167939321234718810) (lf 16175079633) (lf 16175079633)) (node (lf 7584210991) (lf 8191237151226128269324) (lf 7584210991) (lf 7584210991))) (node (node (lf 1384601) (lf 117656804573189) (lf 140748628918310) (lf 1384601)) (node (lf 62125695688745) (lf 9371756733043346669614) (lf 62125695688745) (lf 62125695688745)) (node (lf 14564384969) (lf 1130485979371716622) (lf 14564384969) (lf 14564384969)) (node (lf 8389566565) (lf 7674737325460087685134) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182836929063844724740) (lf 117656670355510) (lf 140751984590908) (lf 10182836929063844724740)) (node (lf 16711622825) (lf 8264979113515059462196) (lf 16711622825) (lf 16711622825)) (node (lf 12986944728738600452128) (lf 124805307662368) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2072827) (lf 127550328635412) (lf 2072827) (lf 2072827))) (node (node (lf 6375530511) (lf 1035947769988956250) (lf 6375530511) (lf 6375530511)) (node (lf 15503777987) (lf 1080990361923141686) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642341) (lf 1022431477910601798) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326229) (lf 8191237156723686408214) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204359) (lf 3375461) (lf 972865486616985632) (lf 1204359)) (node (lf 11611234467) (lf 1116987273641377836) (lf 11611234467) (lf 11611234467)) (node (lf 14698569923) (lf 9298194964217533874272) (lf 14698569923) (lf 14698569923)) (node (lf 62129454063665) (lf 6124994650483552600078) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155085) (lf 1116987274648551468) (lf 8560118009296671146032) (lf 1155085)) (node (lf 1466419) (lf 8855274920576303972398) (lf 1466419) (lf 1466419)) (node (lf 52233044189211) (lf 1044959917650018318) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121147479) (lf 747680004065902612) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797335) (lf 136347495350277) (lf 1153043563685855302) (lf 2214797335)) (node (lf 3959873583) (lf 8486511179185817124916) (lf 3959873583) (lf 3959873583)) (node (lf 1153045214162190496) (lf 1022431475628900388) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 14093884496544902529118) (lf 8559982887014198624278) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2617548835) (lf 1080987064931844192) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 9298122885732774887482) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388457) (lf 17181925468) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227943) (lf 1153043560464629782) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3285391) (lf 8560081973902582349860) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 9371909854331165917228) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 103367511432038939215151174) (lf 9372081021903331885156) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445818464107210014928) (lf 6789122473134578204686) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 783705509597364358) (lf 1026916381612605486) (lf 999895880608481328) (lf 783705509597364358)) (node (lf 31339638464533) (lf 9298140893534214635566) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332690034775) (lf 127558583386132) (lf 53332690034775) (lf 53332690034775)) (node (lf 66528305946681) (lf 828750296124751892) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1269787) (lf 1026922978682372154) (lf 140753058463836) (lf 1269787)) (node (lf 17181376688) (lf 9298276004821570879540) (lf 17181376688) (lf 17181376688)) (node (lf 134705812644037) (lf 96763667513392) (lf 134705812644037) (lf 134705812644037)) (node (lf 17249018097) (lf 7674584207470803320854) (lf 17249018097) (lf 17249018097))) (node (node (lf 99517413531813) (lf 1144039658604183652) (lf 99517413531813) (lf 99517413531813)) (node (lf 15839395980) (lf 9150611983537613340730) (lf 15839395980) (lf 15839395980)) (node (lf 614443) (lf 639588119074684940) (lf 614443) (lf 614443)) (node (lf 3309881) (lf 999883785980313626) (lf 3309881) (lf 3309881)))) (node (node (node (lf 335897) (lf 3506553) (lf 140748494962724) (lf 335897)) (node (lf 3288719375) (lf 8855473077860397006892) (lf 3288719375) (lf 3288719375)) (node (lf 8191327264458147414166) (lf 1022401787203895308) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007219) (lf 7674638246268285353998) (lf 2007219) (lf 2007219))) (node (node (lf 10805715085) (lf 1008905281637974068) (lf 999900278654992440) (lf 10805715085)) (node (lf 31339772698647) (lf 9298239972726016966702) (lf 31339772698647) (lf 31339772698647)) (node (lf 17114587355) (lf 140754333909014) (lf 17114587355) (lf 17114587355)) (node (lf 136905641238713) (lf 828759092217905172) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2214813711) (lf 1008923973201428566) (lf 2214813711) (lf 2214813711)) (node (lf 15369543875) (lf 1117010363385823286) (lf 15369543875) (lf 15369543875)) (node (lf 128108608413863) (lf 140752723574840) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326217) (lf 792716003963699222) (lf 3326217) (lf 3326217))) (node (node (lf 783718705347707014) (lf 1135043454599921784) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1071978771065127054) (lf 9298140915524447191126) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8389501029) (lf 7969732107153134878732) (lf 8389501029) (lf 8389501029)) (node (lf 3211591) (lf 7674593220167616217120) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548871) (lf 3342681) (lf 7674728328156437577760) (lf 548871)) (node (lf 11879653541) (lf 8412526040109193527340) (lf 11879653541) (lf 11879653541)) (node (lf 16175079633) (lf 9371981937213971415130) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 999876089399181324) (lf 16175194343) (lf 16175194343))) (node (node (lf 1138699) (lf 810742494416699399) (lf 8560226090190170095654) (lf 1138699)) (node (lf 11216124826914795094032) (lf 1008901980485500974) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709622509721) (lf 1022413881966198798) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712114405) (lf 936826793993306126) (lf 16712114405) (lf 16712114405))) (node (node (lf 1243022086067363844) (lf 123154228576310) (lf 140752387293244) (lf 1243022086067363844)) (node (lf 4094124059) (lf 9150422829054728552500) (lf 4094124059) (lf 4094124059)) (node (lf 123710025179297) (lf 124805307924512) (lf 123710025179297) (lf 123710025179297)) (node (lf 2072701) (lf 1044949469739221012) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 1117012563281772634) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 1117024657037197366) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 140752723689542) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 1153030366324899862) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3539301) (lf 999887084515459104) (lf 1597579)) (node (lf 12550791339) (lf 8043618180232095678508) (lf 12550791339) (lf 12550791339)) (node (lf 134154915823812) (lf 9372026976508780085344) (lf 134154915823812) (lf 134154915823812)) (node (lf 13577312605488242360368) (lf 7674521152677973508110) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1206988890464952324) (lf 1144008871808172039) (lf 936845484885508144) (lf 1206988890464952324)) (node (lf 12550840499) (lf 8043744282121173909550) (lf 12550840499) (lf 12550840499)) (node (lf 104576584825608357357895706) (lf 124804904730644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523800631) (lf 936831191234035732) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825410069) (lf 138547391594550) (lf 1153040265822011472) (lf 3825410069)) (node (lf 8523309103) (lf 9371954894725486215220) (lf 8523309103) (lf 8523309103)) (node (lf 811043) (lf 140752723410980) (lf 811043) (lf 811043)) (node (lf 1153061709118619886) (lf 6493974572352735019030) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 11476983971) (lf 1144037459580928096) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 8855419042361449857082) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052579048063176) (lf 140753058463843) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457325) (lf 1153009475872096282) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3457393) (lf 828752497564123172) (lf 581639)) (node (lf 97318390243469) (lf 9298140892434703007788) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311441748119) (lf 9298276032309361573990) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445818464106941382832) (lf 720654011879129102) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3288473615) (lf 1116988374160179246) (lf 936849882932019256) (lf 3288473615)) (node (lf 93091568025196665124454420) (lf 9298167915131978907694) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510338135) (lf 1022413882503069718) (lf 6510338135) (lf 6510338135)) (node (lf 13872496543863466033208) (lf 972865486348091412) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14698111123) (lf 1035930177937129530) (lf 14698111123) (lf 14698111123)) (node (lf 140749837828256) (lf 981886979388424246) (lf 140749837828256) (lf 140749837828256)) (node (lf 9003074085041039229092) (lf 1022431476434206768) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162371) (lf 1153011674626949142) (lf 3162371) (lf 3162371))) (node (node (lf 8412526037914533249156) (lf 1135033558861054054) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16040730823) (lf 9150620990736868098106) (lf 16040730823) (lf 16040730823)) (node (lf 2056429) (lf 675616911396077580) (lf 2056429) (lf 2056429)) (node (lf 3522875) (lf 1153035864151556122) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1106053) (lf 3391869) (lf 792724797909237798) (lf 1106053)) (node (lf 97318524477583) (lf 9298276000423524368428) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798001593970114710) (lf 1022413881831981068) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 828740400788733966) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 1035926879402246196) (lf 1153043562746331192) (lf 14027071633)) (node (lf 66524279136309) (lf 9372080992216517935150) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332690051161) (lf 1022425977399590938) (lf 53332690051161) (lf 53332690051161)) (node (lf 141303956054201) (lf 96763197653012) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 270359) (lf 1035945570965700694) (lf 270359) (lf 270359)) (node (lf 15369576645) (lf 1117012562409111606) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266394278) (lf 124807857881148) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260685) (lf 828744798835245078) (lf 3260685) (lf 3260685))) (node (node (lf 1035923583015338118) (lf 1144052852743716988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62128917192721) (lf 9371954913417183887446) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980517101) (lf 792710504258076684) (lf 16980517101) (lf 16980517101)) (node (lf 3342663) (lf 792721499374354464) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3195229) (lf 8191246169420499304480) (lf 286739)) (node (lf 15637815465) (lf 9297969755648862617644) (lf 15637815465) (lf 15637815465)) (node (lf 6107619411) (lf 9372063002007264231514) (lf 6107619411) (lf 6107619411)) (node (lf 17114718439) (lf 675618010907705358) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812062219) (lf 1008900883591462956) (lf 999890383050342438) (lf 1812062219)) (node (lf 11879702673) (lf 1116988373153005614) (lf 11879702673) (lf 11879702673)) (node (lf 16711950553) (lf 137998239236110) (lf 16711950553) (lf 16711950553)) (node (lf 2072821) (lf 8560262105793049591822) (lf 2072821) (lf 2072821))) (node (node (lf 5838921751) (lf 125353386082358) (lf 140750642446404) (lf 5838921751)) (node (lf 137451504287898) (lf 8855401024664405458996) (lf 137451504287898) (lf 137451504287898)) (node (lf 141302345441489) (lf 140754333990944) (lf 141302345441489) (lf 141302345441489)) (node (lf 14020088513050138345532) (lf 127550328897556) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1319065) (lf 1144034160575987719) (lf 1319065) (lf 1319065)) (node (lf 7047028807) (lf 1144050653250650166) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205487591464) (lf 1044959922079203408) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326241) (lf 972859989058846742) (lf 3326241) (lf 3326241)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 1153043561135718432) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 8855274919476792344620) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16376283332) (lf 8855473108646722584676) (lf 16376283332) (lf 16376283332)) (node (lf 141303419363537) (lf 8559964868217642598414) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11611021453) (lf 95661135872007) (lf 1044931877553012784) (lf 11611021453)) (node (lf 12550824083) (lf 9150548926545760272430) (lf 12550824083) (lf 12550824083)) (node (lf 137453853434066) (lf 124806381305876) (lf 137453853434066) (lf 137453853434066)) (node (lf 17114800375) (lf 1044917583901540372) (lf 17114800375) (lf 17114800375))) (node (node (lf 5973155865) (lf 139647037456438) (lf 1153043564356943952) (lf 5973155865)) (node (lf 1040439) (lf 9298185932829023305780) (lf 1040439) (lf 1040439)) (node (lf 1859747) (lf 91266109374502) (lf 1859747) (lf 1859747)) (node (lf 17249067261) (lf 7674566193072293806102) (lf 17249067261) (lf 17249067261))) (node (node (lf 1351717) (lf 1035953267681312868) (lf 1351717) (lf 1351717)) (node (lf 15638143177) (lf 8412724206189379584058) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579047833768) (lf 5534662810227242549260) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3309873) (lf 792718200839471130) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 3424627) (lf 972867685371576356) (lf 1630343)) (node (lf 1062946280693907620) (lf 9150593961442522431532) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 135804250415303) (lf 9372063014101892137072) (lf 135804250415303) (lf 135804250415303)) (node (lf 958515) (lf 7674584203072756809742) (lf 958515) (lf 958515))) (node (node (lf 5435957261) (lf 1144009971319816199) (lf 8191237175415384080440) (lf 5435957261)) (node (lf 1098979476296319140) (lf 9150611976940543574062) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8523604059) (lf 1022425977131155478) (lf 8523604059) (lf 8523604059)) (node (lf 141303956299961) (lf 90163980304404) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 981886983751221386) (lf 1135009369605242938) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1017928977795809475) (lf 1080966172666970166) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 1892455) (lf 140752723509296) (lf 1892455) (lf 1892455)) (node (lf 3416479) (lf 7305658333195195957270) (lf 3416479) (lf 3416479))) (node (node (lf 56628540153895) (lf 1117024657909678192) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040730767) (lf 9298239979323086733370) (lf 16040730767) (lf 16040730767)) (node (lf 1958059) (lf 936825693675880460) (lf 1958059) (lf 1958059)) (node (lf 3547567) (lf 1153049058291286042) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646727) (lf 3506557) (lf 1153018272770555942) (lf 1646727)) (node (lf 792729753094504590) (lf 6862999539014284247086) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 53332287348761) (lf 1022425976460066828) (lf 53332287348761) (lf 53332287348761)) (node (lf 1859795) (lf 936826793187835918) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 1116991671687872519) (lf 140750776483900) (lf 1812111379)) (node (lf 94300641405253634983526424) (lf 1008905279020384308) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332690018337) (lf 1044959918455324698) (lf 53332690018337) (lf 53332690018337)) (node (lf 9445854497302812229816) (lf 101159096746004) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 778273) (lf 1117010364392734806) (lf 778273) (lf 778273)) (node (lf 12027664485213765386246) (lf 1117015860944044086) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1908841) (lf 6644531260) (lf 1908841) (lf 1908841)) (node (lf 3211535) (lf 8560117995003019984918) (lf 3211535) (lf 3211535))) (node (node (lf 3825541159) (lf 6862972516317008347180) (lf 3825541159) (lf 3825541159)) (node (lf 1513271053890756624) (lf 9150666042126304673878) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1941733) (lf 8191147079233580695564) (lf 1941733) (lf 1941733)) (node (lf 3293521) (lf 1153018272367902752) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 936836689597956128) (lf 1138821)) (node (lf 3154485291) (lf 981879282806997036) (lf 3154485291) (lf 3154485291)) (node (lf 1728659) (lf 9150612004428334268512) (lf 1728659) (lf 1728659)) (node (lf 17114718383) (lf 999877188910219278) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403045515) (lf 1080958476085460999) (lf 1153049059096592422) (lf 10403045515)) (node (lf 16174686381) (lf 8043618181331607306286) (lf 16174686381) (lf 16174686381)) (node (lf 136904298930377) (lf 1130522263255973902) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007221) (lf 8560289127390813863950) (lf 2007221) (lf 2007221))) (node (node (lf 117657945956486) (lf 131948911968261) (lf 936857580318883910) (lf 117657945956486)) (node (lf 68723570860085) (lf 8855419039062914973748) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564909264) (lf 1022418281489170468) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 140754468946164) (lf 5903651740395191353366) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1843361) (lf 1035951068523839584) (lf 1843361) (lf 1843361)) (node (lf 5973352521) (lf 8412679170193105797178) (lf 5973352521) (lf 5973352521)) (node (lf 136904835915977) (lf 140754334449752) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260709) (lf 999881586957320214) (lf 3260709) (lf 3260709)))) (node (node (node (lf 565253) (lf 3260777) (lf 792723698397610020) (lf 565253)) (node (lf 33538393350157) (lf 8043744281021662281772) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232775721031) (lf 9298240002412830916708) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303419314385) (lf 7969687072256372719630) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1171471) (lf 963865986829303854) (lf 1153030368069730352) (lf 1171471)) (node (lf 31339638579237) (lf 8412697177994545545262) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725987057755) (lf 124807857881108) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114783959) (lf 1044919782924828692) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416458905) (lf 1008908580038639674) (lf 8560289168072744091736) (lf 12416458905)) (node (lf 17248493745) (lf 9371981916323250487348) (lf 17248493745) (lf 17248493745)) (node (lf 107598678076773038304280612) (lf 1044959919260631078) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17249067233) (lf 8560009908611962896406) (lf 17249067233) (lf 17249067233))) (node (node (lf 88255274378863047984037892) (lf 1117018060839911524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15906414733) (lf 9298167921729048674362) (lf 15906414733) (lf 15906414733)) (node (lf 892971) (lf 6789041407241773760524) (lf 892971) (lf 892971)) (node (lf 3178809) (lf 8191183115727181119514) (lf 3178809) (lf 3178809)))) (node (node (node (lf 335879) (lf 3408249) (lf 8191246171619522560036) (lf 335879)) (node (lf 1062946280693858444) (lf 8855464070661142249516) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609976533143) (lf 1022395190134030348) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023669) (lf 747675609643401230) (lf 2023669) (lf 2023669))) (node (node (lf 9731956877) (lf 98965106638900) (lf 8560226100085774745656) (lf 9731956877)) (node (lf 134152768102564) (lf 9150620984139798331438) (lf 134152768102564) (lf 134152768102564)) (node (lf 15101321431) (lf 1022439171270885398) (lf 15101321431) (lf 15101321431)) (node (lf 141303956283625) (lf 1044925280483049492) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1310874) (lf 1144016568389681159) (lf 1310874) (lf 1310874)) (node (lf 1459221259480481796) (lf 981902372551442486) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 108203214782563297027211302) (lf 1022425979412856888) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211529) (lf 1153012774138593302) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120682653817520134) (lf 1144046255673950320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130856783577286) (lf 9372080998813587701818) (lf 130856783577286) (lf 130856783577286)) (node (lf 1941613) (lf 6493929530858903093260) (lf 1941613) (lf 1941613)) (node (lf 3260741) (lf 8560027928508030550048) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1646725) (lf 3408255) (lf 8560118003799113007142) (lf 1646725)) (node (lf 1071953480082833550) (lf 8486313017503677579310) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12691792317210438467608) (lf 140752723214348) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2007157) (lf 140747018305550) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 1144013269854748679) (lf 140751447654460) (lf 14161207443)) (node (lf 12416622745) (lf 1135006070465806388) (lf 12416622745) (lf 12416622745)) (node (lf 53332555735073) (lf 1022408385615937568) (lf 53332555735073) (lf 53332555735073)) (node (lf 1024123) (lf 140749836845076) (lf 1024123) (lf 1024123))) (node (node (lf 221199) (lf 1008926172224684122) (lf 221199) (lf 221199)) (node (lf 12027736550504384708614) (lf 1080989262411497526) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129454243913) (lf 17180680252) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195157) (lf 82469546590230) (lf 3195157) (lf 3195157))) (node (node (lf 7046766629) (lf 8855220876281263800364) (lf 7046766629) (lf 7046766629)) (node (lf 1843409) (lf 9372062999808240975958) (lf 1843409) (lf 1843409)) (node (lf 1941677) (lf 8560117989505461846028) (lf 1941677) (lf 1941677)) (node (lf 3424599) (lf 7674674284960909033504) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 90119) (lf 3227993) (lf 87967104729120) (lf 90119)) (node (lf 11879653543) (lf 7896017206044386557996) (lf 11879653543) (lf 11879653543)) (node (lf 15101206673) (lf 9371954915616207143002) (lf 15101206673) (lf 15101206673)) (node (lf 8523735143) (lf 1153030365653811212) (lf 8523735143) (lf 8523735143))) (node (node (lf 1646745) (lf 139647037456389) (lf 8191246172719034187814) (lf 1646745)) (node (lf 62125695688721) (lf 837765192095285294) (lf 62125695688721) (lf 62125695688721)) (node (lf 16711885015) (lf 1022405085873045518) (lf 16711885015) (lf 16711885015)) (node (lf 8389566517) (lf 8560181040999756775438) (lf 8389566517) (lf 8389566517))) (node (node (lf 1243006692703223812) (lf 117656804573238) (lf 122052099670076) (lf 1243006692703223812)) (node (lf 16711622809) (lf 8412553066105004310580) (lf 16711622809) (lf 16711622809)) (node (lf 12986944728738332016672) (lf 1022425977802244128) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 2089211) (lf 17180360724) (lf 2089211) (lf 2089211))) (node (node (lf 778263) (lf 1035947770123173978) (lf 778263) (lf 778263)) (node (lf 127008023044291) (lf 1117019159478976566) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227529) (lf 124807858061382) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162391) (lf 7674737329858134196246) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3391845) (lf 8191327234213792120864) (lf 1335431)) (node (lf 12550774955) (lf 1135001672419295276) (lf 12550774955) (lf 12550774955)) (node (lf 14698569875) (lf 9371981940512506298464) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510992464) (lf 6493929531958414721038) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887652990688889487364) (lf 1135001673023848492) (lf 1153022671488221232) (lf 9887652990688889487364)) (node (lf 3691421747) (lf 9150422825756193669166) (lf 3691421747) (lf 3691421747)) (node (lf 51133398278171) (lf 140752723230734) (lf 51133398278171) (lf 51133398278171)) (node (lf 8121147447) (lf 792716001010696212) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825410071) (lf 136348368306230) (lf 1153049061244076102) (lf 3825410071)) (node (lf 483383) (lf 8855446060660679245876) (lf 483383) (lf 483383)) (node (lf 827491) (lf 124805576359972) (lf 827491) (lf 827491)) (node (lf 141304358953183) (lf 1153006177068728342) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 11208532131) (lf 1117015861816655968) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 8265123232001670463546) (lf 14564270279) (lf 14564270279)) (node (lf 136904835899561) (lf 1044959923018727518) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309863) (lf 1153049058022850582) (lf 3309863) (lf 3309863)))) (node (node (node (lf 122887) (lf 3375473) (lf 1153018272636338212) (lf 122887)) (node (lf 90673421238057828838834188) (lf 8412697176895033917484) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 103367511432038939215151126) (lf 9150666050922397696102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445818464107210014896) (lf 720654009731645454) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1187857) (lf 1035923580867362862) (lf 140749300269104) (lf 1187857)) (node (lf 33538661720085) (lf 9371927869829187059758) (lf 33538661720085) (lf 33538661720085)) (node (lf 69825498701915) (lf 17181728788) (lf 69825498701915) (lf 69825498701915)) (node (lf 66527500640313) (lf 87964957016084) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6107127827) (lf 1035930175722176517) (lf 1153049062854688862) (lf 6107127827)) (node (lf 17181376672) (lf 9372062981116543303732) (lf 17181376672) (lf 17181376672)) (node (lf 134705812644005) (lf 124806381404208) (lf 134705812644005) (lf 134705812644005)) (node (lf 17249018081) (lf 7969732112650693017622) (lf 17249018081) (lf 17249018081))) (node (node (lf 125906229502117) (lf 1144039658738401380) (lf 125906229502117) (lf 125906229502117)) (node (lf 15839297676) (lf 9298185936127558189114) (lf 15839297676) (lf 15839297676)) (node (lf 109412288176133264657432618) (lf 8190993956846249820172) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359035) (lf 1044919782925107226) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598041) (lf 3187075) (lf 1153043561404153892) (lf 598041)) (node (lf 3154436111) (lf 9150666019036560490540) (lf 3154436111) (lf 3154436111)) (node (lf 9076798002144061571222) (lf 1022405085738827788) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056439) (lf 792711605917188110) (lf 2056439) (lf 2056439))) (node (node (lf 11879456909) (lf 1026919680013271092) (lf 1044936275599786040) (lf 11879456909)) (node (lf 3691307031) (lf 9372026949020989390894) (lf 3691307031) (lf 3691307031)) (node (lf 17114587351) (lf 1022405086678351898) (lf 17114587351) (lf 17114587351)) (node (lf 136905641107641) (lf 96761050169364) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 270363) (lf 1008923973335646294) (lf 270363) (lf 270363)) (node (lf 15369543875) (lf 1135024762163740726) (lf 15369543875) (lf 15369543875)) (node (lf 131407143297191) (lf 140754334187576) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178765) (lf 8191147084731138834454) (lf 3178765) (lf 3178765))) (node (node (lf 8486285992611741450374) (lf 1144050653720461432) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130856783495310) (lf 9371927891819419615318) (lf 130856783495310) (lf 130856783495310)) (node (lf 7315693613) (lf 8191093036038052151308) (lf 7315693613) (lf 7315693613)) (node (lf 3227975) (lf 8191102054232423186464) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 8560172043696106668064) (lf 155659)) (node (lf 12416524453) (lf 8486313016404165951532) (lf 12416524453) (lf 12416524453)) (node (lf 15101206673) (lf 9150666044325327929434) (lf 15101206673) (lf 15101206673)) (node (lf 17114734831) (lf 140746884349964) (lf 17114734831) (lf 17114734831))) (node (node (lf 1006739467) (lf 94566925910060) (lf 1153035864956862502) (lf 1006739467)) (node (lf 11879702701) (lf 1026916379263418414) (lf 11879702701) (lf 11879702701)) (node (lf 136903762043081) (lf 1022418280012775438) (lf 136903762043081) (lf 136903762043081)) (node (lf 2040053) (lf 8191291195521168441358) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 123151745204231) (lf 140753058463804) (lf 1237015)) (node (lf 94905178115550791936065562) (lf 9297996781644673400884) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 141302345490641) (lf 1022439171941974048) (lf 141302345490641) (lf 141302345490641)) (node (lf 14020088513050675347548) (lf 140751447654420) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6509830169) (lf 1117012563415990362) (lf 6509830169) (lf 6509830169)) (node (lf 4899528773) (lf 1135039055815114806) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642281) (lf 140754334302278) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211553) (lf 8191291199919214952470) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3359079) (lf 1044923081460252704) (lf 1335443)) (node (lf 11745452171) (lf 8264979109117012951084) (lf 11745452171) (lf 11745452171)) (node (lf 14497235140) (lf 9298276029010826690656) (lf 14497235140) (lf 14497235140)) (node (lf 13577312604388730732592) (lf 7969669057857863204878) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9731940491) (lf 1144008872412823596) (lf 972874282441343024) (lf 9731940491)) (node (lf 12148170915) (lf 8265105211006091182126) (lf 12148170915) (lf 12148170915)) (node (lf 104576584816600607743361050) (lf 124805307432980) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 7986798679) (lf 972859988789870612) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893717) (lf 138547525812278) (lf 999913472794525776) (lf 5972893717)) (node (lf 1040443) (lf 8486529193584326639668) (lf 1040443) (lf 1040443)) (node (lf 1876195) (lf 140754334023716) (lf 1876195) (lf 1876195)) (node (lf 1153061709118619870) (lf 6789122477532624715798) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 12013854883) (lf 1144037459110920199) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 9150566947541339553850) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063144) (lf 140753059471464) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522861) (lf 8191093043734633545754) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1171591) (lf 3482023) (lf 8560118002699601379364) (lf 1171591)) (node (lf 130304007577765) (lf 9371927868729675431980) (lf 130304007577765) (lf 130304007577765)) (node (lf 122610110881991) (lf 9372063008604333998182) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445818463007429755056) (lf 8191075022739054264334) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5435957263) (lf 1135002772535476270) (lf 999900278654730296) (lf 5435957263)) (node (lf 101716973740197) (lf 9371954891426951331886) (lf 101716973740197) (lf 101716973740197)) (node (lf 8523620447) (lf 1022418280549646358) (lf 8523620447) (lf 8523620447)) (node (lf 13872496543862660726840) (lf 999887084514967572) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12550627467) (lf 1080966174210916410) (lf 12550627467) (lf 12550627467)) (node (lf 4765294659) (lf 1008908577555300406) (lf 4765294659) (lf 4765294659)) (node (lf 8707908163813707907236) (lf 124806381666352) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195139) (lf 6494001593950499291158) (lf 3195139) (lf 3195139))) (node (node (lf 8412526040113556504708) (lf 1135033558995271782) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027382927) (lf 9298194943326812946490) (lf 14027382927) (lf 14027382927)) (node (lf 1941675) (lf 792710503452540940) (lf 1941675) (lf 1941675)) (node (lf 3309885) (lf 999883785980575770) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1187975) (lf 3416479) (lf 7969786164642314584102) (lf 1187975)) (node (lf 131403519221927) (lf 9372062976718496792620) (lf 131403519221927) (lf 131403519221927)) (node (lf 1777753) (lf 1022418279878557708) (lf 1777753) (lf 1777753)) (node (lf 2056419) (lf 7674674275065304383502) (lf 2056419) (lf 2056419))) (node (node (lf 14027202705) (lf 1080962875541815348) (lf 1153049060304551992) (lf 14027202705)) (node (lf 66524279119913) (lf 837768490630168628) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332690051153) (lf 1022431474957811738) (lf 53332690051153) (lf 53332690051153)) (node (lf 136904835801273) (lf 999895880608120852) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6375612439) (lf 1035945571099918422) (lf 6375612439) (lf 6375612439)) (node (lf 1876165) (lf 1144034160575987766) (lf 1876165) (lf 1876165)) (node (lf 8781695141208057757862) (lf 114355853721660) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293453) (lf 7674674279463350894614) (lf 3293453) (lf 3293453))) (node (node (lf 1384489) (lf 1144052852877934716) (lf 1384489) (lf 1384489)) (node (lf 1513271053890756680) (lf 8855464093750886432854) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1974509) (lf 7674638245168773726220) (lf 1974509) (lf 1974509)) (node (lf 3211601) (lf 7674638256163890004000) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 3342685) (lf 8560181050895361425440) (lf 548883)) (node (lf 15637881001) (lf 9371756731943835041836) (lf 15637881001) (lf 15637881001)) (node (lf 1761491) (lf 9372081016405773746266) (lf 1761491) (lf 1761491)) (node (lf 1958119) (lf 720654007852498958) (lf 1958119) (lf 1958119))) (node (node (lf 9597722763) (lf 1026915281966759980) (lf 1044926379995136038) (lf 9597722763)) (node (lf 16174686383) (lf 1135002771930923054) (lf 16174686383) (lf 16174686383)) (node (lf 15101272217) (lf 1022425976594284558) (lf 15101272217) (lf 15101272217)) (node (lf 16980549813) (lf 1153040261392826382) (lf 16980549813) (lf 16980549813))) (node (node (lf 84023517546404981246148614) (lf 126450682740741) (lf 1153043563551637572) (lf 84023517546404981246148614)) (node (lf 137451504222362) (lf 9150548929844295155764) (lf 137451504222362) (lf 137451504222362)) (node (lf 123709622460577) (lf 1022408385884373028) (lf 123709622460577) (lf 123709622460577)) (node (lf 114852565098911132447113276) (lf 17180622868) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15100813465) (lf 1144034161180262490) (lf 15100813465) (lf 15100813465)) (node (lf 5436416069) (lf 1144052852273938486) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404901) (lf 140752723771472) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178789) (lf 8191327228716233981974) (lf 3178789) (lf 3178789)))) (node (node (node (lf 106501) (lf 3178857) (lf 1153049058693939232) (lf 106501)) (node (lf 1417261) (lf 9150422824656682041388) (lf 1417261) (lf 1417261)) (node (lf 16376332484) (lf 9150621013826612281444) (lf 16376332484) (lf 16376332484)) (node (lf 141303419347177) (lf 1153003977508569102) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1187981) (lf 95666571755566) (lf 140749300006960) (lf 1187981)) (node (lf 837768498751226002) (lf 9298122879135705120814) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 137453853434010) (lf 124806918242324) (lf 137453853434010) (lf 137453853434010)) (node (lf 16712130791) (lf 140747554865172) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780631) (lf 963872583899070522) (lf 1153049061915164752) (lf 10805780631)) (node (lf 1040431) (lf 9371972909123995729972) (lf 1040431) (lf 1040431)) (node (lf 1876069) (lf 1022425978204897318) (lf 1876069) (lf 1876069)) (node (lf 141304358969569) (lf 7969714098252183502870) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 29140078370853) (lf 1080989263820882020) (lf 29140078370853) (lf 29140078370853)) (node (lf 15906513093) (lf 8486511182484352008250) (lf 15906513093) (lf 15906513093)) (node (lf 9150666052578913616040) (lf 5682236762817187397644) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3424565) (lf 8560081968405024210970) (lf 3424565) (lf 3424565)))) (node (node (node (lf 57349) (lf 3539315) (lf 999889283538452516) (lf 57349)) (node (lf 8707655931444491223180) (lf 9298167914032467279916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311441649815) (lf 9372081028500401651824) (lf 119311441649815) (lf 119311441649815)) (node (lf 974931) (lf 8191093037137563779086) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 1144009971924451374) (lf 7674737348549831868472) (lf 3288604689)) (node (lf 134152768102578) (lf 9298185929530488422446) (lf 134152768102578) (lf 134152768102578)) (node (lf 8523604055) (lf 1022431474689376278) (lf 8523604055) (lf 8523604055)) (node (lf 136905775456473) (lf 882795691481792532) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805797005) (lf 1135009369000722439) (lf 10805797005) (lf 10805797005)) (node (lf 1613893) (lf 1116994970222805046) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 140754334122032) (lf 57731273252903) (lf 57731273252903)) (node (lf 3514795) (lf 7674593214670058078230) (lf 3514795) (lf 3514795))) (node (node (lf 56628540203047) (lf 1117024658043895920) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966907023) (lf 9372026955618059157562) (lf 14966907023) (lf 14966907023)) (node (lf 1859755) (lf 999876089398591500) (lf 1859755) (lf 1859755)) (node (lf 3178821) (lf 6493992592248802672672) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1187973) (lf 3539325) (lf 828753594928267302) (lf 1187973)) (node (lf 1071953480082866342) (lf 8043591159733843034158) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 66526426882073) (lf 124803965747212) (lf 66526426882073) (lf 66526426882073)) (node (lf 1859763) (lf 972855590743670798) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 1116991672695062580) (lf 972891874627551292) (lf 1812127763)) (node (lf 11511308765289750265880) (lf 1026919677798301748) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332689952801) (lf 140752723329050) (lf 53332689952801) (lf 53332689952801)) (node (lf 9187586568371679461560) (lf 936849882931986452) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1812127759) (lf 1135024762902249558) (lf 1812127759) (lf 1812127759)) (node (lf 12027736542807803314182) (lf 1135030259721961526) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129454243941) (lf 122052435230780) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244303) (lf 1153022669743390742) (lf 3244303) (lf 3244303))) (node (node (lf 7046766631) (lf 8043564137036567134252) (lf 7046766631) (lf 7046766631)) (node (lf 12396716473473078722576) (lf 9298239994716249522262) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 15906676909) (lf 8560081960708442816524) (lf 15906676909) (lf 15906676909)) (node (lf 3342673) (lf 828750296393383968) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 8191291205416773091360) (lf 1204357)) (node (lf 3959791659) (lf 1008900880973873196) (lf 3959791659) (lf 3959791659)) (node (lf 14698602707) (lf 9371972933313251541088) (lf 14698602707) (lf 14698602707)) (node (lf 1958063) (lf 140747017977870) (lf 1958063) (lf 1958063))) (node (node (lf 11476787339) (lf 1080958477629521964) (lf 828759092486406192) (lf 11476787339)) (node (lf 16174686377) (lf 8264979110216524578862) (lf 16174686377) (lf 16174686377)) (node (lf 136904298930329) (lf 124804099964942) (lf 136904298930329) (lf 136904298930329)) (node (lf 2023543) (lf 1153043559927758862) (lf 2023543) (lf 2023543))) (node (node (lf 117657878806662) (lf 131950321729590) (lf 1153035867104346182) (lf 117657878806662)) (node (lf 68723570860077) (lf 9150566944242804670516) (lf 68723570860077) (lf 68723570860077)) (node (lf 1013431976446263456) (lf 90166597746724) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 140754468946156) (lf 693636810013884438) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 15100813465) (lf 1035951068658057312) (lf 15100813465) (lf 15100813465)) (node (lf 7047094345) (lf 8486466146488078221370) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915945) (lf 124809468690524) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309861) (lf 1044917583902113814) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155205) (lf 3309929) (lf 7969786163542802956324) (lf 1155205)) (node (lf 33538124849165) (lf 8412679162496524402732) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232775720983) (lf 9372026978707803340900) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303419314353) (lf 8191048001141289992206) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 9961448974183116652550) (lf 981880385338818606) (lf 1153035865627951152) (lf 9961448974183116652550)) (node (lf 33538661834789) (lf 8486484154289517969454) (lf 33538661834789) (lf 33538661834789)) (node (lf 191321466445914) (lf 124808529051668) (lf 191321466445914) (lf 191321466445914)) (node (lf 16577781975) (lf 140747823333396) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563942553) (lf 1008908577555300359) (lf 1153043564893814872) (lf 14563942553)) (node (lf 17248493729) (lf 9150666023434607001652) (lf 17248493729) (lf 17248493729)) (node (lf 107598678076771388835266596) (lf 140752723427366) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 17249050873) (lf 1153009475603660822) (lf 17249050873) (lf 17249050873))) (node (node (lf 88255274414891845003001860) (lf 1117018060974129252) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15839396036) (lf 9371954898024021098554) (lf 15839396036) (lf 15839396036)) (node (lf 909387) (lf 639588116927201292) (lf 909387) (lf 909387)) (node (lf 3211577) (lf 8560117997202043240474) (lf 3211577) (lf 3211577)))) (node (node (node (lf 598023) (lf 3424633) (lf 8560226089090658467876) (lf 598023)) (node (lf 1433647) (lf 9150611975841031946284) (lf 1433647) (lf 1433647)) (node (lf 135804653068439) (lf 1130481581190922252) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056437) (lf 8191102044336818536462) (lf 2056437) (lf 2056437))) (node (node (lf 10805715087) (lf 837768495663366196) (lf 1153035866164822072) (lf 10805715087)) (node (lf 31339772796967) (lf 9298194936729743179822) (lf 31339772796967) (lf 31339772796967)) (node (lf 17114603743) (lf 1130525562327777302) (lf 17114603743) (lf 17114603743)) (node (lf 141303956283609) (lf 828753594659684372) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1261708) (lf 1144016568994218042) (lf 1261708) (lf 1261708)) (node (lf 1459221259681832964) (lf 1026938369496236086) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 131407277777063) (lf 1022431476971077688) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227913) (lf 6789194535126662774806) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120685952419553286) (lf 1144046255204073479) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 122059750949006) (lf 8265123247394833252438) (lf 122059750949006) (lf 122059750949006)) (node (lf 7584194661) (lf 8191029985643268849676) (lf 7584194661) (lf 7584194661)) (node (lf 3293509) (lf 6494001599448057430048) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1253521) (lf 3441023) (lf 1153022670817132582) (lf 1253521)) (node (lf 1071952929991475342) (lf 8855247898978539700270) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12691900403601495359512) (lf 124804099375118) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8389599349) (lf 7674728318260832927758) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013756563) (lf 1144013270459334708) (lf 118753430536252) (lf 12013756563)) (node (lf 16711622837) (lf 1144013269854765108) (lf 16711622837) (lf 16711622837)) (node (lf 53332287299617) (lf 1022413883174158368) (lf 53332287299617) (lf 53332287299617)) (node (lf 1040507) (lf 114354578489364) (lf 1040507) (lf 1040507))) (node (node (lf 6375563279) (lf 1008926172358901850) (lf 6375563279) (lf 6375563279)) (node (lf 14430052551) (lf 1117018059967332406) (lf 14430052551) (lf 14430052551)) (node (lf 62129454243881) (lf 17181728828) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227925) (lf 999881586957058070) (lf 3227925) (lf 3227925))) (node (node (lf 3825606697) (lf 9150368781461153497132) (lf 3825606697) (lf 3825606697)) (node (lf 1974481) (lf 9372081014206750490710) (lf 1974481) (lf 1974481)) (node (lf 1957999) (lf 972854491232043020) (lf 1957999) (lf 1957999)) (node (lf 3473751) (lf 8560118000500578123808) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 155655) (lf 3277145) (lf 999887084515196960) (lf 155655)) (node (lf 12416524455) (lf 8043591158634331406380) (lf 12416524455) (lf 12416524455)) (node (lf 16174948497) (lf 8855464095949909688410) (lf 16174948497) (lf 16174948497)) (node (lf 7449927727) (lf 1153035863212032012) (lf 7449927727) (lf 7449927727))) (node (node (lf 1646761) (lf 783720902088310828) (lf 8560181054193896308774) (lf 1646761)) (node (lf 62125695672337) (lf 963865983540707374) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564384921) (lf 1022407284896333838) (lf 14564384921) (lf 14564384921)) (node (lf 7852564533) (lf 1153030365788028942) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182836929063844724740) (lf 119855693643830) (lf 127550328897596) (lf 10182836929063844724740)) (node (lf 1116994424494424216) (lf 8486340042399976734772) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123710025179345) (lf 1022431475360464928) (lf 123710025179345) (lf 123710025179345)) (node (lf 2056411) (lf 999906875724562452) (lf 2056411) (lf 2056411))) (node (node (lf 778255) (lf 1080983766262743130) (lf 778255) (lf 778255)) (node (lf 15503909063) (lf 1135033558256894006) (lf 15503909063) (lf 15503909063)) (node (lf 62129454227497) (lf 1022439174492110918) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211543) (lf 8191246163922941165590) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3424613) (lf 8560262115688654241824) (lf 1204363)) (node (lf 11611234443) (lf 1144008871808253996) (lf 11611234443) (lf 11611234443)) (node (lf 14564352197) (lf 9150666047623862812768) (lf 14564352197) (lf 14564352197)) (node (lf 13577312605488510992432) (lf 6789077437138304417806) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1206973497100812292) (lf 1135001673158066220) (lf 882802288551755824) (lf 1206973497100812292)) (node (lf 3959857203) (lf 9297996778346138517550) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357961290) (lf 140754333843470) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523800679) (lf 828744798566531092) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893719) (lf 136347495350279) (lf 972891874896052304) (lf 5972893719)) (node (lf 8523309111) (lf 9150593965840568942644) (lf 8523309111) (lf 8523309111)) (node (lf 843875) (lf 1022439172210409508) (lf 843875) (lf 843875)) (node (lf 141304358887647) (lf 6051252714582900473878) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11476967587) (lf 1117015861950873696) (lf 11476967587) (lf 11476967587)) (node (lf 15638012103) (lf 8412697184591615311930) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803273) (lf 140752723886174) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326247) (lf 720660606801412122) (lf 3326247) (lf 3326247)))) (node (node (node (lf 188423) (lf 3408241) (lf 828752495416639524) (lf 188423)) (node (lf 97318390292645) (lf 8855419034664868462636) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610110882003) (lf 9298240003512342544486) (lf 122610110882003) (lf 122610110882003)) (node (lf 8892402629997261095088) (lf 7674566188674247294990) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1140973581) (lf 1080959577006932014) (lf 1153043562209460272) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 8486511175887282241582) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510338139) (lf 17181925396) (lf 6510338139) (lf 6510338139)) (node (lf 13872496543863466164312) (lf 882793492458504212) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6107389979) (lf 1035930177802911802) (lf 6107389979) (lf 6107389979)) (node (lf 17181311136) (lf 9372080995515052818484) (lf 17181311136) (lf 17181311136)) (node (lf 128108474179749) (lf 138000520937520) (lf 128108474179749) (lf 128108474179749)) (node (lf 17248952545) (lf 8191093041535610290198) (lf 17248952545) (lf 17248952545))) (node (node (lf 6641602578041397330052) (lf 1080990361923141639) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 129756332327052) (lf 9371972912422530613306) (lf 129756332327052) (lf 129756332327052)) (node (lf 1958125) (lf 8559928838321111941132) (lf 1958125) (lf 1958125)) (node (lf 3440955) (lf 140747823611930) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598057) (lf 3219847) (lf 1153049058962374692) (lf 598057)) (node (lf 97318524510375) (lf 9298239971626505338924) (lf 97318524510375) (lf 97318524510375)) (node (lf 9076770979996205891734) (lf 1022407284762116108) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023651) (lf 8560081961807954444302) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 1026919677798285319) (lf 140749837140024) (lf 14026940557)) (node (lf 1515577) (lf 9298276001523035996206) (lf 1515577) (lf 1515577)) (node (lf 1144037465621479638) (lf 1022413882771505178) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141303956185305) (lf 936845484885409812) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 6375612443) (lf 1026938371710943318) (lf 6375612443) (lf 6375612443)) (node (lf 1646789) (lf 1026940568519524406) (lf 1646789) (lf 1646789)) (node (lf 135805189808295) (lf 107758783856700) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195149) (lf 8560081966206000955414) (lf 3195149) (lf 3195149))) (node (node (lf 1035920284480454790) (lf 1144050653250650119) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1712209) (lf 8855446079352376918102) (lf 1712209) (lf 1712209)) (node (lf 8389500973) (lf 1153011673955860492) (lf 8389500973) (lf 8389500973)) (node (lf 3260743) (lf 8560036935707285307424) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3391835) (lf 7674737335355692335136) (lf 286731)) (node (lf 15637749925) (lf 8855247897879028072492) (lf 15637749925) (lf 15637749925)) (node (lf 16174948497) (lf 9298239996915272777818) (lf 16174948497) (lf 16174948497)) (node (lf 1974511) (lf 1153043559793541132) (lf 1974511) (lf 1974511))) (node (node (lf 1812045835) (lf 837764097616855084) (lf 8560262118987189125158) (lf 1812045835)) (node (lf 132503030849709) (lf 1035923578652377134) (lf 132503030849709) (lf 132503030849709)) (node (lf 136903762043033) (lf 78071969841166) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712114357) (lf 8560226076996030562318) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838675991) (lf 123154362794038) (lf 8560181070686570725444) (lf 5838675991)) (node (lf 102816351084699) (lf 9371783757939645825076) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025113761) (lf 1044959918857977888) (lf 123710025113761) (lf 123710025113761)) (node (lf 14020088513050675347516) (lf 1044953867785797652) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6509830161) (lf 1144034160575987717) (lf 6509830161) (lf 6509830161)) (node (lf 5436416071) (lf 1144046255204073526) (lf 5436416071) (lf 5436416071)) (node (lf 108807456308923179341512744) (lf 124808529150032) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244321) (lf 8560226081394077073430) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3408231) (lf 140748226527264) (lf 1597587)) (node (lf 12550758563) (lf 8412553061706957799468) (lf 12550758563) (lf 12550758563)) (node (lf 16376332498) (lf 9372063005305799114848) (lf 16376332498) (lf 16376332498)) (node (lf 132507192074449) (lf 675618015605342222) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11610988683) (lf 810743599364210734) (lf 96763197751344) (lf 11610988683)) (node (lf 12148170899) (lf 8486466139891008454702) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825607806998102042) (lf 124805575901204) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7986798647) (lf 82469546278932) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825475609) (lf 139646903238710) (lf 1044949469739319376) (lf 3825475609)) (node (lf 450607) (lf 8855464075059188760628) (lf 450607) (lf 450607)) (node (lf 1892579) (lf 1022413883576811558) (lf 1892579) (lf 1892579)) (node (lf 1153061709118554334) (lf 720658407778156566) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 12013887651) (lf 1144037459715145824) (lf 12013887651) (lf 12013887651)) (node (lf 14564335817) (lf 9298140900131284402234) (lf 14564335817) (lf 14564335817)) (node (lf 8855486620552901755048) (lf 140754334580840) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3211569) (lf 8191102050933888303130) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3359091) (lf 1153022670682914852) (lf 1237127)) (node (lf 130304007577741) (lf 8412724198492798189612) (lf 130304007577741) (lf 130304007577741)) (node (lf 135804653084887) (lf 9372081023002843512934) (lf 135804653084887) (lf 135804653084887)) (node (lf 974965) (lf 8560009904213916385294) (lf 974965) (lf 974965))) (node (node (lf 2214731789) (lf 1135002772669693998) (lf 1044936275599523896) (lf 2214731789)) (node (lf 134702591025317) (lf 8486529190285791756334) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825364451415) (lf 82470016352278) (lf 69825364451415) (lf 69825364451415)) (node (lf 141303956300009) (lf 1044923081459761172) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14698111115) (lf 1116994970222804999) (lf 14698111115) (lf 14698111115)) (node (lf 13356277955) (lf 1026922976333217846) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 1022439173015715888) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260675) (lf 6789149499130388987926) (lf 3260675) (lf 3260675))) (node (node (lf 8412526040113757855876) (lf 1144040758115811430) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 16040845521) (lf 9371981919621785370682) (lf 16040845521) (lf 16040845521)) (node (lf 1958115) (lf 828739301008375820) (lf 1958115) (lf 1958115)) (node (lf 3244351) (lf 140747823874074) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1253511) (lf 3441021) (lf 792724800056721446) (lf 1253511)) (node (lf 131403519221903) (lf 9372080991117006307372) (lf 131403519221903) (lf 131403519221903)) (node (lf 53332287348809) (lf 76972458213388) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056403) (lf 8560117990604973473806) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 1080962875676033076) (lf 140750642249788) (lf 1204243)) (node (lf 66524279119897) (lf 963869282075590708) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332690051105) (lf 124804905271322) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445854497302812360920) (lf 1044931877552914452) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270351) (lf 1080981567239487574) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 1026943867054456886) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 124808529051708) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326221) (lf 7969822184643240591382) (lf 3326221) (lf 3326221))) (node (node (lf 2751782949) (lf 6641611587432091074604) (lf 2751782949) (lf 2751782949)) (node (lf 1513262256791027728) (lf 8855473100950141190230) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16175177901) (lf 7969786150348663422988) (lf 16175177901) (lf 16175177901)) (node (lf 3244369) (lf 8191147090228696973344) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 1153030366995988512) (lf 548899)) (node (lf 8560118009301034123428) (lf 837764092583657516) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1794259) (lf 8486529217773582450784) (lf 1794259) (lf 1794259)) (node (lf 16040911023) (lf 792711602964168718) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 1026915279751708679) (lf 140748629180454) (lf 10403029131)) (node (lf 11879686313) (lf 1144009971319881774) (lf 11879686313) (lf 11879686313)) (node (lf 16711885001) (lf 1022431474152505358) (lf 16711885001) (lf 16711885001)) (node (lf 2007269) (lf 999877188910809102) (lf 2007269) (lf 2007269))) (node (node (lf 83573018345606) (lf 126452763508790) (lf 1153049061109858372) (lf 83573018345606)) (node (lf 1126002723126591642) (lf 9298122882434240004148) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 141302345441441) (lf 747687706351681572) (lf 141302345441441) (lf 141302345441441)) (node (lf 1153060609606975724) (lf 140752387293204) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1319057) (lf 1026943869269082208) (lf 1319057) (lf 1319057)) (node (lf 5973286981) (lf 8043744288718243676218) (lf 5973286981) (lf 5973286981)) (node (lf 136904835916005) (lf 140754334384208) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195173) (lf 8560262110191096102934) (lf 3195173) (lf 3195173)))) (node (node (node (lf 172037) (lf 3211625) (lf 747687702123823140) (lf 172037)) (node (lf 33538393350181) (lf 9297996777246626889772) (lf 33538393350181) (lf 33538393350181)) (node (lf 1761367) (lf 9298194966416557129828) (lf 1761367) (lf 1761367)) (node (lf 132507057856689) (lf 5903651735997144842254) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11611021453) (lf 837765197128482862) (lf 8191237171017337569328) (lf 11611021453)) (node (lf 1482805) (lf 9371909855430677545006) (lf 1482805) (lf 1482805)) (node (lf 137453652033690) (lf 6644269076) (lf 137453652033690) (lf 137453652033690)) (node (lf 16712130775) (lf 936833390257324052) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416393367) (lf 981886979388424199) (lf 999917870841036888) (lf 12416393367)) (node (lf 1432213954629124142) (lf 8855473082258443518004) (lf 1432213954629124142) (lf 1432213954629124142)) (node (lf 57731139018789) (lf 1022431475763118118) (lf 57731139018789) (lf 57731139018789)) (node (lf 17249067257) (lf 720658409925640214) (lf 17249067257) (lf 17249067257))) (node (node (lf 55528894341157) (lf 1080989262411497479) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027366541) (lf 8855446063959214129210) (lf 14027366541) (lf 14027366541)) (node (lf 909421) (lf 6051171644292049518604) (lf 909421) (lf 909421)) (node (lf 3473717) (lf 1153018271965249562) (lf 3473717) (lf 3473717)))) (node (node (node (lf 139271) (lf 3252619) (lf 1044925280483246116) (lf 139271)) (node (lf 1062946280693907596) (lf 9371954890327439704108) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135804250415255) (lf 9372081032898448162936) (lf 135804250415255) (lf 135804250415255)) (node (lf 679987) (lf 1153011674090078222) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 98964972421172) (lf 8191246182614638837816) (lf 5436088337)) (node (lf 1098979476296319140) (lf 9371972905825460846638) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123710025195735) (lf 1130517865746268182) (lf 123710025195735) (lf 123710025195735)) (node (lf 136905775456441) (lf 936838887815544852) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10738679948) (lf 1135009369739460666) (lf 10738679948) (lf 10738679948)) (node (lf 1459205866317692932) (lf 1135009369000722486) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 108203214782563847118798918) (lf 101161714024504) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3383707) (lf 8191102048734865047574) (lf 3383707) (lf 3383707))) (node (node (lf 88858040197222780681601030) (lf 1135039056419192944) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040648847) (lf 9298276008120105762874) (lf 16040648847) (lf 16040648847)) (node (lf 2056363) (lf 1044912086343385100) (lf 2056363) (lf 2056363)) (node (lf 3195205) (lf 6789140497428692369440) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253509) (lf 3359103) (lf 7305739406784581795878) (lf 1253509)) (node (lf 8781442908838841073806) (lf 8264952088618760306734) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 66526963769417) (lf 1022439170599796748) (lf 66526963769417) (lf 66526963769417)) (node (lf 1728691) (lf 999877188910546958) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 1135006071070359604) (lf 114355383959612) (lf 10403111059)) (node (lf 11511308765289616048152) (lf 1080962874132054068) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332555800657) (lf 140754333941786) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445854497302006923448) (lf 999900278654697492) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 221207) (lf 1144031962022789206) (lf 221207) (lf 221207)) (node (lf 98531217821732469624815622) (lf 1144037459110920246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 127550328954940) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293455) (lf 936831191234347030) (lf 3293455) (lf 3293455))) (node (node (lf 3288670245) (lf 8264925065921484406828) (lf 3288670245) (lf 3288670245)) (node (lf 12396716473473078722576) (lf 9372026971011221946454) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2072813) (lf 1153018271025725452) (lf 2072813) (lf 2072813)) (node (lf 3359063) (lf 7231952427191074488352) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 8560226086891635212320) (lf 1335429)) (node (lf 3959808043) (lf 1026915279751790636) (lf 3959808043) (lf 3959808043)) (node (lf 14430134467) (lf 8855473106447699329120) (lf 14430134467) (lf 14430134467)) (node (lf 1974385) (lf 5682272792713718054926) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 1116987274514333740) (lf 7674674293757002055728) (lf 11476885643)) (node (lf 16174686353) (lf 8412553062806469427246) (lf 16174686353) (lf 16174686353)) (node (lf 9150593986187843141784) (lf 137998239498254) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8523817079) (lf 1153049057485979662) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253401) (lf 131948911968263) (lf 1153040265150922822) (lf 1253401)) (node (lf 68723570810925) (lf 9298140896832749518900) (lf 68723570810925) (lf 68723570810925)) (node (lf 1153045214564909216) (lf 124805576097828) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 139105000128748) (lf 7969687076654419230742) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 15100813457) (lf 1080987064797626464) (lf 15100813457) (lf 15100813457)) (node (lf 7047159881) (lf 8855401027962940342330) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803301) (lf 127558583386204) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162407) (lf 140747555438614) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1351813) (lf 3342697) (lf 792723700545093668) (lf 1351813)) (node (lf 90673421238059478307651620) (lf 8855401020266358947884) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48934106488855) (lf 9298276031209849946212) (lf 48934106488855) (lf 48934106488855)) (node (lf 132506789224625) (lf 1153006176531857422) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11745239183) (lf 1008901983103090734) (lf 8560262124484747264048) (lf 11745239183)) (node (lf 33538930286629) (lf 8855419035764380090414) (lf 33538930286629) (lf 33538930286629)) (node (lf 191323345518685) (lf 15234465812) (lf 191323345518685) (lf 191323345518685)) (node (lf 1144050661371723990) (lf 738678302235164692) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14564139161) (lf 1008908580172857402) (lf 1153049062452035672) (lf 14564139161)) (node (lf 17248428193) (lf 9298239976024551850036) (lf 17248428193) (lf 17248428193)) (node (lf 130307766132933) (lf 140754334040102) (lf 130307766132933) (lf 130307766132933)) (node (lf 17249050865) (lf 6789140491931134230550) (lf 17249050865) (lf 17249050865))) (node (node (lf 99517413499043) (lf 1135032459349426276) (lf 99517413499043) (lf 99517413499043)) (node (lf 13960249484) (lf 8486529196882861523002) (lf 13960249484) (lf 13960249484)) (node (lf 909355) (lf 7674485122781442850828) (lf 909355) (lf 909355)) (node (lf 3227961) (lf 1153022670011826202) (lf 3227961) (lf 3227961)))) (node (node (node (lf 335889) (lf 3449251) (lf 1153035864822644772) (lf 335889)) (node (lf 3288719399) (lf 9298185928430976794668) (lf 3288719399) (lf 3288719399)) (node (lf 135804116066455) (lf 124803965157388) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007267) (lf 1153012773601722382) (lf 2007267) (lf 2007267))) (node (node (lf 11879456911) (lf 981883683739484212) (lf 8560262128882793775160) (lf 11879456911)) (node (lf 3825655847) (lf 9371981913024715604014) (lf 3825655847) (lf 3825655847)) (node (lf 14967070935) (lf 1044959918186889238) (lf 14967070935) (lf 14967070935)) (node (lf 141303956283577) (lf 1044926379994693652) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1310860) (lf 981902375437156438) (lf 1310860) (lf 1310860)) (node (lf 13490495683) (lf 1035945568885194806) (lf 13490495683) (lf 13490495683)) (node (lf 135805324288199) (lf 124806918537272) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260681) (lf 792716001816215574) (lf 3260681) (lf 3260681))) (node (node (lf 127005338443943) (lf 1144046255808168048) (lf 127005338443943) (lf 127005338443943)) (node (lf 130855843971214) (lf 8855419057754612645974) (lf 130855843971214) (lf 130855843971214)) (node (lf 8389533805) (lf 1153003977374351372) (lf 8389533805) (lf 8389533805)) (node (lf 3342661) (lf 7231871362397781671968) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1384593) (lf 3473791) (lf 999890383050080294) (lf 1384593)) (node (lf 1450033) (lf 9150395804158429397038) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987383320) (lf 137998238908430) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8121131109) (lf 8560172033800502018062) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161240211) (lf 102258474139655) (lf 999917870841004092) (lf 14161240211)) (node (lf 136901614280873) (lf 7896044232040197341236) (lf 136901614280873) (lf 136901614280873)) (node (lf 12986944728738600517712) (lf 1022418281220735008) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1007707) (lf 118753161871380) (lf 1007707) (lf 1007707))) (node (node (lf 778267) (lf 1026940570734198874) (lf 778267) (lf 778267)) (node (lf 15503794375) (lf 1135032458745249846) (lf 15503794375) (lf 15503794375)) (node (lf 66527500755017) (lf 17181925436) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277077) (lf 1044917583901851670) (lf 3277077) (lf 3277077))) (node (node (lf 7046832169) (lf 9297942734051098345516) (lf 7046832169) (lf 7046832169)) (node (lf 15101206729) (lf 8855446081551400173658) (lf 15101206729) (lf 15101206729)) (node (lf 7584211047) (lf 999876089398919180) (lf 7584211047) (lf 7584211047)) (node (lf 3490135) (lf 891800691847692320) (lf 3490135) (lf 3490135)))))))
set_option maxRecDepth 524288 in
private def p33751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49c633885d70cba0b54936526f8c9203ac1a5526d91d22ccc472831d0112452450580b38166095a935c6710cca1c2432e92690b3e35fc18286f31aca04f416a8cc705822ccc582834b063a0a6c50552698cca1974377813f0de128be18f8a2ea4cf12643795265880e19224c0c98112fe0222931c99713320222930c943128245223afc75f020a210c3bf51c980d24724403525da4ba1d7292fc80524bb215c3f7479990ae1e6292dc9c3138a022292cc0e10111495e09f8088a2930a7c14e8088886b1c0c8a4442d885a198421a524b8e0e18643988669096512d638384b4a47f1c1435c86130e55474638191d088d3492c585923f168a11a42e685cb0b8e489e913872a8ff7217c3fd525581da02223e5c7d30f95494e1468278a4a32134419524b864a2be2234c4692477478c5a251d58d521354391446988d22c742718469163a172c406c417096511a62348b0b23aa1ccc5a1923b10d221e4406886f10be214c38085f316621494341924b0982139458a8147082612a2925c7010b96171c398869d0d762be458a82a90826196291dc7010bb61c343898683063a2cc42fa8a10a40f104c26184a689571c040a384c70955475639d8b27097648ea234d25124962d0c58e91d5097611a28eac5cd0b9647540a18314a3ab492c58e920709ca2c54209925116861bec8ea85db0952203443c88690e1a1a0c2f98b30a4a348fc5a2920b8e66482a927c151243d492e903923f09c62d1291fd24b247d493635386050e45492e19a8a7f04561c2447a88f10292053418886630cee0ac4924c033248f0d8421952458ce612da8f7c80f23dd490e33182b108560d8401952418c3a176291fc335243e29fa91ec3fd07bd48ee2fb8b42a473066c0ad45ad875a0222211c709084616b291bd1c900d1108e384822f0462108a3dfc78f10ae1efa91ac20f0b6548ce40487c3902e1f0a918c413088948be240851ea45b066c28f522b8ac616c2914c5ed0c85483e300920ea44f19ac18852258c021c8a420c6110c91171642085c4a443054491052238d761ca2910c70909691d4e3a9886a8eaf1d5c434870ea43f1c241158314a43b08ac2ec521b86da0ef2907c6ff101e483c8f7521987f6147290bc6630cee10ba90ac7090456186c188866b0e6148462fd9210a4270894908c0b904ad483e40687230eae193c434870ca41b21e440651ef8dfe12ac25485bd23dd482e384871ca40b1834397481f8316056a407c6fb10ee21ec3ab875310d2203c90247558eaa207a903d20714fe48261978af8a40f1c2411583110cd62be41998b450c361cc2902c4ab095216e4328870ca40703dc08e52018d2610ba8fdc5e723f61c8a8ffc419083600ca8ead201162a47542688b1ca3ab1304384920323aa47fc5a284c10e1219a439851d5a3fe4752901c151097148068ff8b450d76130438486190e6111a639d8b2688c711a43348462a3ff134c2668b1d23062c9a2adc5270ab547f62978615070e1af42b851fba39e1c4a8fcc2090406152a8fbc52f0a660792408c755102147d6436880ea3e715d42ac51f1906221f28f7c6550e4547b6298853300651c762fb871ca3d7189c8f4c86b10da211a8f3d14d108947962fd91a8a3c70ccc57c51e18be617628efc33514fd477629685f52351473e8e788769063217c41851db8ba6174418851d9906621343fe51d7817209628eac6191689474e20e84b28e471bf439151d18d261c5a8e7c87910d147360f1861703cd472e02881e30c2e46523e0c2f500d21f048e4c8430ebd09b6028855d04da079216dc03f040606940e542d185a2198c16d51c78ef64716433878ca3870aac18851c18cd619dc2304447888e113c33c51bfa37e409c1ce9018a37f0e7c1cd901ea37b158c1d3919ea37714bc2b285d8a3731a6416a51b7834a07228dac69b05a946ce0288221044607928d6d1ad201a0e5480f51b18be617b42d751af9a0a0e3c68351ad873a0e6480551ab87420e8c1de51a98e1208942ec51a78c2a17628d2c1f103fe3f9a8cfc051233d3f560ff81fb1fa9468e0288207011146860fe82f0a32f08842fd85d8800307dc0078001046e06e48cb8288a33f079c0188388a33b014c1d38088a33740d43119020a33314bc38286b90cf1465e3d7879790ce1e5a8c8c051232146561018051034a079a8c9c051040e46460f3801f0111463e028820503d11f8643287e0a31b1c14359918888131024044518b8df61f143e487570eaa21a440884a9095619442dc8714a313186c39547198e0617c434887188d131c0c344871aa30f0c0c1828088a30b0ec40445183882e1c1c26c84b2a30318741f2517f90f21f128bed17509fd45563849154a2bf149434385e522bd45ee15582d8a2f314b42a451778e0e12da8bad14d103145ce15582d4a2e31a24381873d0e3545be0c981c3011145b6383841d09be12ca8b5c707083a137c25c5169838a459e296836d0aa1459634285e7063e1c3a8b1c0b906da0f1238fc7030e3d4586292915f836e14f28aec417096d456e3848310a2b30eb42d951578dfa455a8a3d1471891455e406880f0eae1d4c434887b0e1a16dc3915155844a0c528a9c7030bee45228a8c2a90619453e15881e6a29b21e443b514b85fa0b528a4c6930e3d451e1998b828b5b12dc33b8316884712dc2118425006516ae2d580870b59) (ReplayFast.packedGroup 6 0xf82336c68d082e19e22ccc071004a072a252c60f07fa1922188c68d092e1bba035c66d00f200fc03588510f7249742cc8311094a4a8444344a5807e4a8425244b78df61d5a252c66d00f201ac3dc925d0b320c448c68851008247ec44784a51282244419389c2894b01d403c807724ba166403d919100d60a543088649062215cc8c68275043222dc35784a5064e235a252c6830a4a179c37d81b7054e14ec3d48327104e21e448b885f0f8a213c353886f061a196438a8143094a104425b89068d5f1a0c29285e70df624bc47c89cf054a1abc0db853b0f52209c43c885f0f8a213c43791510cb21c540a184a5082212dc4c848b788061a0c29285e711ba251c4ac893b036e133429d924d11634534411488f8cda01e403587b924ba166418892a9231a22a4196888e86230a54308822b04ea453c188488d8a4e181c357888c8f7319b442887b9253e22c445b832d11a122c6336929f06520cd44ac488d83aa1562443c03d007e4aac93088dd063e223a42ac04124e91ee66c6806b00f2007c0f18d17007e00f4951804123f64a7c44687b9110e0c7c457833111f11ee60358079003e078c44388b10f720cc445747b98f720cc446047b9836e0a9434286ab00d601e400f81e3007e1ee416382df20711ee629286fb00821ee43e98855254922c601f88d111f2270c81b89ce910f221c19888a8911b00fc01e92a31222235c458888d0bc606dc10d831f255e08fc458806b00f2007c0f1803f04be40e2957c6fb0f5a1f4c43a9164a55b1a0c2f192a78df61c3a81bc1b703aa40da68bc52f1a2d4a8e14d822504a94a7e35992968f53149441187a90a7608fc2b9827f0c8949ee8238f4105c640da3dbc7b70f5721343d55275892610b21e3c03d0082102c1e34d8d807e1a3c8bd47118df61c4268bc5990d6a49ea4e5c60f08061922452c4cf0e451d5e3ab87c48893112433c4851808247ec4df852524ea15cc2cc89cb10a2197c33a85d50b9e254c47b8687254e4aa414a918d114a27ac2f281b70d4e181429d882310f220b42ac81d104e9254e01f8d8c90a349d42cc89cb0ae601048fd89bf007e214430892a9114a0a548c689eb1a2e4a8c30286a70bca1494343853b104621e4416855903a209d4115832d12a5345e01f81b72545214693a8599139615cc02091fb137e1494035801f007e01e433688cd03ca181c94f892b0d5e075468b8559105a20bc43c886d104621449508599139624ac3578573008247ec4df8525007a007400f803f11ee1a1c152853b0cb2179420888a5053609543468431044a1b5415a8678a5570a6c12d4829858e20a442687b6a55300f401f828f04420952953d2750b3201ac00f803f00f223340f2929f254649d42cc89cb0c0e15cc02091fb137e149401f868712561abc0ea82a51a2e1564417886d10a24a9632c84110d1a10ca94fc03f253e4a8e47b92a185fa0b4294fc04123f626fc0db88a5053600fc01e825aa53b174c324529b836e347a94cc1ef1a754a06034928101554a5e306872aa527100c321527b8c1615aa93ac60f07fa190a935c4170865497630882950c8947ee296868b0b3e1522336c3fd0cd9363617e82d69b0321344144d138976344a336c66d007a01041e04d13898a47ea671c6050aad331e42b875d00d128be1fa88e9a4ba01a2472c36f07bd19b632e866511d228bc2d485d124f61924472927524d6166429a86710cda175c30f86c11b2e344c06b92930dda0a7c044848f0272331c01b8d811b1a0e3c16a829b052a073c671918f03614a56413885f10dd3606663803701ae0e24018834f1b020e5414a8ce399c6011c6b2812f03ca34fc17181f30f814a4e6cb865d0cca49ac68980d70d82366c1cd813109fa0fd43f7880590ae201423f5291826e0222935d26d24d61bca3c2c8650f094a3e24e8088a4d704ec935528d90da214432c527b945e23a4203927a91d7252c18d88eaa4f7199432e927b0de618fc94691868ebf1d7c034528d9b36355433786650bae1744027804d00a2014c6718ca71a7e09dc6c6846704c210fc45d528b90064a26433877aa50f0c6c5165285942a0c6c51c5283872e11fa940d2730eb549fe402885724fb1e3c0c8527b880e1bb431f85a9093202242e8804d0bae014413b804f1aca35546718ca71a7e0b8c13088b4a38b04e408b4767a38a1d9a93cc68710a7217c4298658a4ef215c402477190ca1dc28ecc6ad088647642ab52758ba249a2939c8670ecd49be06687c0a4db04f4935c0e9011149a60268d2d80a60f7a517c8e511d217443228643145e00fc0208daf1a5a14dc6c05261863a0c6c4444a2f81da197433286f1042249a4382866d0ba21c2404491a300a615ac517894b13a20c9c48c4a2f9b5e34fc2aa8d8c91cb23a433686650ba2197493588e50b3e191432185490de2152c10880ed00820224012821105fa0a6c0e348e591d2174493088e5042216a432248e98cca174432e85a70c860ebc37748e5a4c249ac474926f0e1235fc14f88e491d3498493585d70ba21c2432492731afe2394073825705fa23a45178b0491d30c6c93648e585fa23a48c3894106362392474c943063623a2939c9bf1382101c044527181d60222930d26b0cca197437885a90b4e4982937c9bf13824522930cd651afe498493882c1198d49862e8870912862504930926f0111)) (q (ReplayFast.packedGroup 6 0x250637d894091bb1bec46e4bf18e0e45722ccc03f0b312fbe2f491fa96cb17bc954474b8e0e4912387c05123ed188639b918c821f2e0c08789230c4215cc43b8b648c43248c3878621123a02245c585c715222d843bd849f16e21d2c238913f0412097c848462180fe18842d990c88e1f172c2e3870e8ef713741f0877b07b5188603f862096cb2e2c2bb85f316f528be11d82371bcd043e0878a910c321602087c10f0eba248e2c08a90922b0d541de475d8e0a1c3e359872a82230584280410f821e2e0c5b08a91171a247408d8b8b022219f403f870f0b560824296875d122a34fc7ad809d1067060472f475d823635547b4809d030239a23a5cb8b16c2127c5b8847121811c3e35686070a4e36bc6d690c91f4a027474f8261213615640f5882d006221e41c48859224a10fc363410f821e15cc54888770b030cd45c745498e960062087c8330ae62d845c1891d123e246c08d8b8b022215dc2c08b7b0a5a152408786970eb915265c1857716f614b438786c50a924242387c52d20fa152634b91f8821f14b424f869709d215248fc810f06ca42347ad81250712036438790888ebb47e43ae410f8a5a1a5c2a491f906ca41e47a7838901b2043c3879076906715cc5b08b83123e246c08d81f50aaa20cc360891510ee2e3c26a90c7214a42f47b490bb024a0e741ea926f1cd1245612f8a9090ef1acc435c68d0de120ce54881d10ae62e2c12f875c8ef7030c01583888507035406c8ffa822316cc5b2811103d2046c044828310661dec8644833988a2e2c5708f4d17e51dee08d81e90b663ec43aecb830aee2dec29690730aaa1dec85d4283823607a41418c4517162b8494f8bf2850718840ff80c5023607a4141891b123e2e0c5b08a910afe097c7ad908d20fa043c362806921221d7424f885709d21fbc1fa42838c42046c0f485b3106621ac56c82830aee15547ba8ce115a23e2c175838914fa0d3c34c854890d707541308bef02263fa471a4833a0fa1b1493a90908ef71a5c1c4834f0a9118860f485b30c422a448a8909a8e1f0e3c517462183d216cc611428382262ac2088c1e902221c3c03e811f0c422a4c5c28923124e0a0c864857b0afa07a483990bd0aaa42ec1c4802b005e030c08e8e69019a1dea141cb87050a0a0c13088330c4615ec3e090dc906744d48768e9f0f82030c1c7802b07124492310c07d0c42480c09a811d005e009c1c480c310663fcc7db81631cd120ce5c3919b2072188c88e8e910aaa098456d470f822207a408d8089018a18845498b851246249c38790c90af615f43bdd0a50ef63da2387c11b0c42249c4918b85018a2e1c14182610e1e188c2bd90dd1f221dee09287c08e1f3a7c06d83c28c4318847b392a08c432e1c7b390ed05c63e92088c1e9022201f43109037027a04e47f98f6902d205847348bf11f6d188603e8fb5170e1c3c3109203026a2fe408e470f8af2188c5478d971b2a0984748809d818602742ec462183e2012408f807d0bbe36ac89a90ed1f4a188406c877b08da04f481a8f1901e21c3c547826102c23a7c5f88fd28e1f00dc33e86fb0d421b1c430885b109a21b4419886b0aae1c3c1c782c1020701a408192890eb51dee03e877b0502098474f92670186286404e809504ad1dee89f8fa5150e499c2388169151606748cd411183d23ed408d8089018a21dc83990c9214a3da4024858d0b1615e4092891516be01a4088875b10ce1dec0828ef090ef3ed45c388770af2188c54782611fd23a4243bc11b10ee2a3c9478b5e90ef21dc8a8c2611d3e3fa606e834a90ef1a8489a862102363e946d5867d150e3fa4236849f0d8e218442c884d10f220cc43b85570882451491284dd152d3fa65438fa524ce44fc0b484712336067c5454fb598463d9c08d8139206e188c86e86c522553d9e7b38fb1a0e642941718f689ecf2e1c31190dd05c63e42611d09b21da0b8c7d29203023604d408e807d17f34a9481a4b6583d216cc5fc807d16ca311c5718b8d24c207549018135023a009c0618fb11fd2058c72f4b6596ca2b9c5c88c4b03aa41cc5c3d09b0c4642325b2c07d16ca40dc09e813925462e1c2bc8f671fe205840b48fb51cce2fc604d80c296cb2fc454a8b870af2426c13092af170e15e45b29267027a0d2a5f8d15117e2044c61192af826a0d2a611c34b033a04f4611515180fa15e48a89203026a04748cd92a5804e030c81cce9f02c63f4a5fcc1e90b66046c044926117f240e49518b870af24322951d2a10af22fc40898f68a54341c485182e31ecd49866238ae3171a4a7c5fa4bf9823649845738bf91722312c94fc1d502263d6a930c11b24c22a545c38b650af2426c947c26124ce49d624f819f0695499e7d2913f1d3e10f421f914507aa4492930d15117e2044c1a5819f093e308e611919188e23e628a8c5792136075455a81131f4940e65738bf91722312c7a6c11303aa3d3281bd0c921821b148524d8d883e10840194d17a01243ec27e91028143175405091ec980741ac84e82e31ebd250637f8701175d24ee2f281b7047d245e26684d31805237637f86fd182922de029846287c702248ce804d07c5223e29985d503960952443c68d24cd214635b868d090a1bca37cc41508611bde37b865b0df11f163d485228f730e941d583528f53126c9474757827204dc37946af8c1e) (ReplayFast.packedGroup 6 0x2e3438c92a197162e0c5bd85ab0cfe15dc671529f97162e0c926887d102e21fc92886050cfa0fec9018ce30b564a5e2f9921aa40b104c260924d24ce0dbc344861d10fe3604490891d09261bdc2b983fb0d1a0f7c37980bf0cd2022421585a506aa2dec3419204a51f13748fc528187f60f6a93ac61b0d661ca2933c6ad10fe499c43e526f85260a440445267a4a21fec42184430ae611b437b521389b647e65b891f72426499c8e9875d082a1c645c6924b23f1499e909868916e2492c930c80d16d1492e8fb9245897645027d8c61b1f61490e30d872ea4272dc4087921316c2490c5c5849f08e2491424f8b6116e22e2c8ec909988e236646cd861d0be642642ec524597162e0c5bd85ab0aee44fa84cd0992205490e909810f0c422e3c91384e6a133088411590991441489e5f8815124470cb45a95213821e18745b891f71706139426f8b8f16d249344288b8b2122481e43d87530cfa12ec407870d028e178c2f38b5316f6477451052058bc614e2901c5730aee2dec8b3c5f322cd160635d8d3e821f043c2c091f707f62dc28fdc4d123f312cc5b451f78982133426591f3971e475c5b04581821e0fec2c051d98e322e323aecb8b17062dec2d58577228916063ae810f16e216048e984152122450425984bb16d1475e30c8fb0a3a72dc45c58b61093e4736238913c8b030f9c54883d1212216045b88b8b09ca138c08d8b61093e2da4238841309763a547cc84ff02ea206c8fa84a89247113424f475d8eba21dc49146898d122e323aeca910b02043c1e7875ca397186426e8728a38b39440b58e34821f043c49191c38d76139439651bd842616ba14cc299052e02228dbc0f7022d46368e88b8ca3132dec8b3c69722cb0db48bc515d8d2e459a427c46308c2108408b477b8d1616ba087c10f0ef6213c848c71d17191dee5b08921098213542658b8f16e218641f080df0ef5213e087884f11ca2e2c33e811b17062a44303892322ba15dc5bd85f32121426618e8b52a1232e0c5c5857716f623948c7909922ca23945c58b610c3213745b8849f08e2447c1c48867006242428b2cb8b06de155483e86c509ba127c43c5099a31e2e0c39690990cb615548bc8867224545765c58b61228a3e948ae843f227e137424f515d97062d84356855724a213744308b7122a311c436350918a5a45e42a6865d0d32082c2ec8247038d344e0b4901699c71ab42ab86c7087e3e92472c2130b65213e5b0884f098213545c788778d661cb2427c10f17062d8454886071242247449186b30e5a186443b84e30ae6084c2d78b6901121a2c20980df0de611b4472884e911f460c5b44879a122155488f486da1d61b1489e4867869e0e22087c9210e3a043a432c5490e9d217e159924290bb00d4940409d809a027242bc52d111d213e29391d8909b1bec689484b8e0a489a336c7070cd9210e2938ce2907f17bc955483d8dfe481a41dc5fb23ad20e60aa8ec48a73149429c45578a4e155a0ddc039037506f601c81bc837300e40dc435b80760d6a1abc03b06ad0d6601d8358815300d405440a5806a0292053c035014d02ae01a80aa822b011c08a4107806e041a05ec0450179076602481d883b701240ed41d78092075a085c03702150d7601d835c83bb01240ee4109806e0422082c03702090dd6025837486ef012c1bb437380960dca1bdc04b06f50de602583788ab3149c2ac482590da209232cc8790cb120b643c882c8fef21e43fb478b90f21e2a00cc84300311f6e42187da8f37210c3cd476b90861daa410c84310751fc642187f08fcf210c3f347e590ae20e23ecc8570fb11e8e42b87a28efb215c3be47d390ae1f923d6c7d30f591ffe41087fe8b8b21342e24827909a212a40bc85f10b91ed642f87b4902b217c41347d18fa220523efc7d10fbd204e3e8883e90171f4440547f58fa21fd23f5c7d10fd51f5e40b883c8f9b205c3e647b3902e1eca3d2c8170f491e7640b879c8e9b219c3a6479f90ce204a3b1c8670fad152643285488ec321943cf4659909e1962034c76300d11d6e3b080688eb31d6c034474f8eb201a200cc74f00311d463a880188e9b1d3400c514f8bfe149c8f9430d8e020c32386c6fb0e191c5637d87148e271bec38944af8dfe12ba253c6ff094d12a637f84a8895b1bfc256453b8a4a14ea29ec5250a791ee629887b8a193013c8e2508d8e0a4a5a4a9c68f12a51abe1fe86ae894b17b425250898bf6484a1e3c5ed078d41de38391d29fd31c149024fb589c6492a7d8c705244509b6102826c9ecf080c8e54f4f80a247327a6c52d23f1379e02792028e3b1c0c38e4daf8e12470a6d5c203236d365e10491bc9a7f1c148c441e380a2078a0f2c05103c9079e02881e683d701440f5438980a60e22396c7050e591cae382872a8e5f1c1439747298e0a1ca2398c7050e6107a602881e8839300fc0e44c2380a2453a25cc707097112ce38384b2901b1c1c406471b8e061c6a0d8c53303610d4e29883528ae314bc2b84119809e046208ec04f0239046e027811a818701340614117809e045a2a5c52d0a95153e296854e8adf14bc2b7456d8a5e15b22b5c52f0ad515a62978568838f00fc0e341cf807e073a0e5c03f0395073601f81cc86271c2418943158e120c5218bc709062d2fe637d91648a9b14b42a645518a5a154238bc7030e2d))) (q (q (ReplayFast.packedGroup 6 0x1d744288b8f0936198432d868925622d841c3871a893702dc3ae8851171e126c95a86888e371204230449b816e1ad424d86898eba2dc4344871b16d2198425951f7870e0f6a38dd24b240d1a263ae880d16e247dc05b875d10a22e3c5b486150e361d743448b70a56f165c24548518d72184c394475d89821d7442884dd09b62e3c5b0920725631aa433d83fb0d2e1a6c9528b7b15ee28842f1831f036e2fe443888691b021eac8a6853d0e460d542df83bf01460912428c75d10a2481e3498b8c90a32dc405b875d0c2a13043468b8b240e2e3c4288cf716d1481e33d865b0c2a130427284e316c22da420986a308e212ec6d487f910b64ac23aec75d09ba2e3c90392b587f60cb419a8b531522066c930822b068a0d1c24a8daf04220c1a952c5fb01720f0a913d157094e16e42de870d239e1c8a903c75d016e1ad424dc49b09264a94379475d8eba33de2719227171d1d765b880b70c2a13045b4923f171e139c3ae871b9716214438d8b8c90a31a7c25d867d240e455c39191ef0c120cb40a18a91243e2d4a3aec415016e1af41c3875d090a2144384846716a604dc0a3811701ee33da959c81b10321d4c8a6870d0b6e1c8a958d2b10d8d1d7635a852f070e105442884850eb94ac6221857306de15a286cd0d9087e3dd2957c46d0d8d4aae8e792a6a54306a40e3442382a2108a946c417245b0db421951fb855a49228f9c6130d720e941d98568a31b184c35c85710ad2424610485b48937126c2cd86ee9b531d4c38685e30d2e2dea3ecc20903c51d7633c846701f2474a05bd091230636a45b4918d016e42441ff84e91b5244cc916875d0a6a0e2c1f683690fde44543ec835ca31b134426991f2a12342446d4880ca1232dc46d48b69231a47dc3ae924b212217c45c6518d96d22dc46d48688a123492c8c64da99b52424284cc67f0a7136a626080b7010a2e0c6d4909916c2046c8fd84dd07fe2e3c302924d10fe21f4928881725420da42f983bca3f736a405b849b23f30d9c216509989b636a62608b8316e24a345c586a10cfa36a45b0847121322e3c926887d102e47ea84ccda916c24a345c58b71016e021c0428081123a1c1430c84e323f20ec42d5919d076614b484c85f3255302741ef52a3905a21626d4d28d17162dc426080b71706139426f8b8f16d249349038da90b8e0f3c1d683bca51b02dc946868d092e48142738417253f0d9c2155017a052405c21f8f3ca51b02dc35b848d0d1a105418883ad086149860cd8522a3af4a3443d410f8136030a05bc0b724c2043c5c7886d89aa134c94f8b60821f498408791d710d94a3e3a9885aa3af02dc8eb5261a4c2043c05b928ea4c34aa4087522d892648b28ecc0f723a704dc08b410f816e043c5b891f723b22e2c9518b8f23ae2d848e98471027e44f28eccb71016e4984344d24b0d1102de08782e71706130405b92ab17161a8426e8b8f249a21f440b91d8a55702dc954c10f254b248448e849307f6148c0cfc19f230d499e10a85ae816f13040878b8324ce2e3c926887b0ea64a8c05b8688a5472e0c926887d102e1a9c1738b8b23b34a8c5bd91d90cfa480c36452a38cfe15dc3645165844a0c5a05bc2fd15ee2474490918717f21a1451080b70bf645941e292a706da178c5bd526789c6043c90291f9244708542d952058d66462630c872aa2cb248448e82fd060a461c57b8299016e0c6c12b822516a5338e3d9875a911f221c5484719a04e05ac7cb457f8b5e1bba245c5f322c9043e2bf8719021e122c436cb6109a2223a245d1d7171e134c447410f8e32043c041848b171616cc8a2886d027a04e43bdd03302d63e8a24ec75b0f660a2a245cb83021e15fc38c848b16c21ab424e88770dee44f45c785730c0a493443f92510aae10fc7d181350a3d122e041877b09162e2c2d9886d22891c662bf810f01062e0c26084dd09b62e3c5b08605249a21fc43e9251102e46245c585b30d7e338c5c687030e322dec9508577023a36b407c80fb0d2619e2671c4c109ba2e3c926887d102e21fc928860509b62d8433e83fb092a480c291813519c546262bf810f093a0fec0ce8522910f08ac8ad457f821e020c5b8857f110e16cc40691f8910f020c24c86f70b5e1c645c6924b23122da22bfcb830afe2d843568b7123ee043c0418887171616cc23891f909c62e3c302924d10fe21f49288817082e48145c6871922ee379c95052058cfa47ee90186c6a3f32dc45c58b8316d2424425d92032285221e2bf810f110e139c8c4c0830d1a126437b85af082e0db42154887821e1acc443457f96e247dc087811f01062e0c48d891f086e1dec5c585b3231243ac8a2886d040215fc09e813920663c5c7d1818f01e204543c2874ea3132dc48fb8b83021e020c3bd8b8b0b66470c5c7924d09be2da48488da990f61d4c33e84bb0e1a176c2f191888ef71adc041848f0dee1dec379410f9706043c8fc920523f62e3c6d4811b16c213549478fa3111e49342099267087e124c89e4da9821e47e490291fb171e21446d484d3253d36a68fd8b8f1b52369c911875ca53f41dc5b452238c3a17cc2ec822b244549d61b6841509021a5c21551fb8c363ec493a872916c219a48fd928f8eba484e1fd9296a40b47e426c84c123f2043c5c18b69251e2e3c302924d10fe21f492888172426046c5b09205253e) (ReplayFast.packedGroup 6 0x135e26b84b2a79f034414480a50f5f49cc3d753cda75a1b1a9e5c2af05b14f26364881710914f1e35e8568a78b083c0e753c3854a19629e0c27f0c4d2fbe1b68beea77f15cc8b353bd834a078a8b4c5fb22d14eee2a38430a773209442353b7a62a21f29dac5830a764ece9d686c889170db4245842d08660ecc9d8c415093d4ebe2c18538a75b209442d53ab855e0b529d4c25b04ae06fc1138032a74f105c5b453a58aea14e29d1d14d0e454e86342831b254d479e8f38722a73f05445f8539d8aaa450a9cdc5a900d602229ccc0f901f61b5637086d50cf14e5e032806705e64df40835395858606e29c9d1a707114e4609b86e50db24e3e08c938d81f603e433c51978c3a465a9c5c0cd014e1da43e98372a71300b44745387a6e61d3a9c2c0f1020d4e0e2d792cd0b694e06158822f062d4dfe08382f126fb1f0c3c0537b871a0d34082935506ad1f763ce87dca6f315540ec537781ae1fbc1f75375826e081c18347a78aaa07641bc87eb0f4d4dce3b081d704ba030a9b8c03501a61d3a9b7c3b50bb14db62af845307114dae0678035008e03c43af53698b9a0f0a9b3c06700c6017c93fd27f08f54cfe37693510bd216c27c3c34d06ad234e02580471f0d22e630987309167234c45c832711651e5699f8794a6cb0d5c3ef876ea6c716cc9b0c083093d4d7e03e849e90f321e489f535da6aa04129adc61907c14d6632d8669085d4d5e2e383c2a6ab1f7c3c15353827a127a9a8c6ed0b6547ae2ef91eaa69f0e4c66346958d2a1c7a9a6c3b90bb14d2e0fc8039008e049491b5349842a0ecc37685b4a68f04b4078843f02294d1624f868d0d6a19e29a1c427085219e29a0c2af060d4cfe3b081d8a67b03f433c533b81e2041299cc6d50b6a16c435e840b093d4cde2a281caa66b151c2da476d80ca018403381b90f3a1e043b6932b820e0034052401380ca0184007801326554cce22a8118a663157c2d8532f8dda0c1a996c7990ed20292995c0a525f20412994c0f302094c9e07d811ca6470b0c9915325a5120412991c06500ce06f408593218f3a1e0298fc2e30346076a98ec08d01794c6e10581caa3d747ac38653198d360b5416c820d039116b602085aca62f10742324ed39dca3b4c11c8dd0a62b205c3645163899e458a989c4c51555110e35184710986110a988c65910b14c3e94a8538a61b032c0648fec9dab035c0668e4087e700dc01d80391da907760f881dc87db0fb403083f2a61719ac33b846490cf0e844335309902e21f2983c1a303714c1612581c8a60704d408d5301820e4a243c342c98f6a0b2297fc3170566047297ec67d0e214bee18983150cd6174c39552f98ed61dfa97bc0f702314bd62de84a6a5e71a6c33c52f18c2a1af41c38568a5df0ecc2da52ed836e1a1c29d52eb8d42214a974c22104ad4b9e1108278a5cb033c05552e3828e0c32970c1b7058d4b7e2f185e714b54b760e282d8a5b70f9c1ef52d98c321cba8fbc61523ed4b5e2f992d58d3245e22e0c5c1094d4b1e34285e7258d4b4e30d8730a5a3179c38652cf8e6e21da966c6b50ae14b2e0e282d0a5931acc96452078552481a964c68f05fa1bca8abd15723dd4b1e18f8714a58b1a3c17e9172a5870aac18952c1864a2f5295fc69b08614af61188314a2d31a5c8b452bb845636ba95cc0b90bf608841468256a56b04746f380f906254ac632c8868a49309fc8445239832e0222903c2a51611480e0899230a2971a3c8a551db82261ac49184da98272046a67bc32f064a2a8a5c6c20703d12e0e32d866323b61caa5b8c61b0456212a05bd153016d2da634d842e8223105421740b7822202dc39d8b8f12422474196833516a62a44443921f0cc619dc15982b1029a49225b0c3610855246e117915a901f02e40af44af828648e2088c111101a2dc45c680b716d2131c25d891b171e1d24257880e92372da45b884c7171a12ec08880b70e6e2e2c33e8cf70d3a1aec35c8b6112362e0c23892030d8e14043aa886299ef044457bc6190e61246e0b2816b1f9a379c7cd48e9826a045a447d2890eb121b6219813d0756127a088ccf702211436112915a87e30aac33c4111816e04441f892b509821cec5c784db25622d821f8c11116d22dc41f884bb240d0fc60889207022202dc38583f1095f1a343a443f18982044433d80b71b52216c40d8b711236247c39b8b8b09ca2d8435184710a0213fc36586c7031a063c1ce820111d20fc2088c0b716d2044439d850d0a22142426084db16c21d1495a8b8b171e248448e867d10da4a94510888f102212bc43d8753254e2fe418e8af716a60aac216815f05aa0d9c05a82fb05f20222257c4130d521c8c19683350b7a2d4c54884af0286487a447c873254e2fe418e8af7066a2d4c155888ea56b1d045c651638d3e19f4913411196d213045b8811122c612ec925516396d202dc8b1924ba2a62e328b1cb8f0e161d24407c80f0286051c5a9921f066a2a42407cb8f23de203c408924d10e6451c95b8b7b0e37178c341870c888b17dc38f4111816e04443998b8c82232dc45b484c109761c6c5c5867d09ca2d8420986a308e221b4386886f10d221cc3fd920d0eaa111408884a890db176c2f185e716f6458c510475d844a36ba38dc737016d1a26117823123fd126e373842c816f02dc3ae8851171e21b424d9207016e)) (q (ReplayFast.packedGroup 6 0xf5485454b582c2046c7af54b3827e468aa58c3d11cc152be1ca83eea947528c8588509216952b63c68190a9471204a5194a51fd552ae107919ca9530f3485454a582ce05b4a5254a782523b92a52cf5f28f63ecaa51c517216952861d78515093d527e025934ea83b0344a0e549d803a008c04441a983520ad200dc01b00420222167c2cf059a19e2a4dc38f07dd4cae939932aa83b04ac0fe823b05820bd49bf87bd001a5072a4cc12b05824684a4bd37d021506ee35b86b50711004e0338239002606ec3cc879b0ed21dfc052800d0209525610a85b0a927219ca48c6150ad5523e0949328a91b02642ec548b88a251eaa44c03703221e343c79289290f331c0038104a46711fc91982f6a90b035c0668e42a817080ca0554838106046a3afc0370ebd520601b812d07361d7aa3fc34d0aaa0dd2a3ec08d014951ee09c92f6a8f310542355477807a038c0445475871a0d341b9947386ae1d8c3f1547187ba0f6c9ab946f8c3a50f2a36c67d254d51ae27292d2a8d30f5c2ec426984d209bc2ec546781e64deaa32c7790209518e07994618586041aa2fc083010a158c2d9544583e6511299ac3ad266915162a282daa8bb0124a2dc75b28b31f0c178545781e64a2e0968105251611eaa2ac0f72191514e0fc82e105e151460f781a30379513e20a84850d1a10c2001c7e7246e000c1b9544d8bda0f128c2c0ed230900ee01d8397246d20be29d8825105d356604d91ec997332e468d8d59058a32d264bc0c9192d512e3118d06a89317e432f871ea88f034c055544585be0bc2a1dc52d0a5e2cb45988579165d4a66a1d92991a51510e1629306a8831dfc082543f81b650f604a80c284b300fc01e8258a86314b4299931a967350c459c4cb9a87a32e415f8caea87b0b041618d1ea87707ec0fa8d14a87350e43ac532ba5124caaa1cd289021550dea1a8d5103e234eaa1ac1ff03ea34baa0fc3a5283d50ce31f9266a86315d459e542f8a5a14cca06542da85a305c2c18c1ea85b15dc2bc8c18a8571f6c3c454298096011c66954278a5a14cca12c20f0395508e26184130951215e03a807f01ce03b442b54218fae1d6aa0fc52f0a6211341c4541da4e602926cccd991b2a13f4688541b9a52330c1618d60a83301a43ef835ca82f14b4297807300e216ba671cce30511504616d8274a81b08340e55391825207d49b5537599fe33e41618cac8d231a4438f522b829e052c01951c9899e13145cc4fb1972e13245d249e7874e48aa22cc04708b238d2479d1c908f5239e3ad87c32341117e2e385cd04f111666538ca5009601247438e5f08b2158c2b388e708be1bbc37884552721117e6528ca70092397c0258e8708b2159c473938d08be279c74a445f91e614d422f80491cbe4dd47388ca5194e012c74384590ace239c9c685631d3e154c02e805b0d8a164441088072832503408c48f388be012472f93751ce2012c74384590ac63a7c16d8e571f6223cc74a5333835a0ad27d8c0491cbe3294653804b1d0e11642b388e7271a279a473c04b1d0e012472f84590ac63a7c2b3845f194e3294331868d0d2e4dd416d8e711cae3ec474a93431d02239c70e494f8bea45e222cc0491cbe012c7438ca7194a253c0f3802d035a4ccc22c941102314cce0258e870092397c4a781e7005a279c74a91951cae117c346869726ea39c47d88e9f074e16c27d8c68d11e71b1447949e782724cca4a7c0491cbe465472b804b1d0e021c041894f1d2a11541c4802f0231253e0248e5f040e39c41048e9f08be11b436286f711e723cc1618e1c88bf012472f804b1d0e329c652869b2836117c22d845508b23a540d682ab282e079c0f58209040e3ec474f8e710d8a249c4a7832713cd505e0258e87070e117e0248e5f00963a1ca0b845f026e04e4a088e711d2a158c3628e9ea82f0adc003805908be503470e94131005117ea0b869b0092397c0258e87194e329422f540d80b2017409a81391ca23a54a06847ea837505c34d82b70092397c0258e87000e01646538ca50d8238740838783101650646cb845f026e04e437b541980963a1c02c805d086e115423e8e94a82f012c74383a50742021434d8431082a106c08c522b841248aaa0ac7db100d239e161853711cd117e08c802f271a159c1c4445988b2117c33c5413a512041aa08c0850106467aa07c20703cd50360258e8709fa13cc74883c91d39502e0d281c6a813099483544438826110aa03c6850d0629e2a02c1cb05b6083c2b5491b8562246a3ecc5710fb215a2a01c551041e45e2a00c5f306c615429ffc5fb04b14ebe33f93aea7d71acc9f54dff9bfe415411c90b0a7fb0d041a393fb8da61b7c33c4641868a19041a053f981ba043a7f4c7391fd14fde0898f9aa7eb461c04485a90ded4e8e9d18858a7e714bc35e92f3882a4bca9f8c6a908261932955d2ab0e45193625d92268c9719342e3864aa52717b494953ef830239129f6c13502314fae39b872aa7d31a8c25d847127cf1c3494786c68cb30a94358865888c3155c363836f08da11829f2c38725e24f6c23585712192082401681e2a7c704dc08d53e1905a21a29efc871104e18929eec07d022d4f6e1c386bd08c1229635488a4a4fb331c93e53d987ce15cc31253d78b061b1a9eac2bf0a75469e29791a6a7a70d5429c53d1a29a49329d6d3ad0a75) (q (ReplayFast.packedGroup 6 0x42b484e939929ae52ee22b94dca37300b48dc459785d23d7c40f8feb026a159c77281d301de008c6a28d470b2e16b485480c52947012c3af481f85d23d7c07b881ea373012c02490a929ca41aa347c0d70252074c077875f009601140b3868f2151159e1748f5f01f203ec0178d451a8e0e2c2b390a90b2e429c1cb8395215a42ac09c8455293a0e24202934485d335146a382e92152165c85391b9072e42b41ca90ab079242c41d393bb27e705b47f553bb827a03aca4e51b985d242a41d38ee50242011c01b81d3004600b401793bb26da528c03e80c5198e1da4a5d93f31fd651dc06e8deb1cc251f411a81c703920abc8dc54bb804e008c00e802d1a8a351c37694dd1b1a0b3c18354a3803a4674a15c13d1fd64fce0b690b107aa53429ddcd471a8a0ba4854859708594d06062875ea66f3fac06b9331819252ea2cbc3a7004e008c00e802d0a8e47fc0e582af0d3646d433c86d726610ba6772802700460074016856705d242b42cb90a70a8e47fc5b481ca929f034c8554597887e0484016834d0aba4e1415b81cb0a6a0d642a287d48abb10fc3bc85458fc20dca174c56705d23b9401683b30a8a429c4a785970aba072a4a7c023003a0314044813f0f130b8484e45978a6a0d340908047006e074c03487df06b1159e1c8838d215a151485342e99dca0484023803703a60ba485683b30a8a429c1a68597088242c43c480690fbe159c29a83588acf00b42b381ca8f13008c00e80c5011204f47f580d7019252c48554597869a03bc2cb45679dca0ba4856855d855e0ecc0138023003a00b46a28d4723fe1a6c36a82d529ba4fcc2d84545805a151c0e582af268246d2174c12101de00b49a3878725120ba4853854703960adc08342e9a68e1e1c94481210ace4e1429a82b70395074e01681ed00ce15147af81d3213a07e4100903b216615741d383b3075a42a485690a71dca538415b82e9039614d42b34597822a1e243f383728acf0d349a3942b06b1158609e94768abb074c2ae855f855e46d22aec023003a00b401391ff1dca074c84e8201216607e481d81f320d607b40e593370a8e10c40f394a303a642740fc903b040242cc2a390a70a6a008c00e802d004e47fc0f9906b00ce35146a385530ac615842cb90a90cf20d3407e83591f661f543ef87e10f060ddca47843726a63faa1b5c55d03ca18442d941d39dca157c85981fb207600b40f681d3038e072c2fa81f520d6078c11082571e9e1a5c4a7836b0ace4eec09d8feb215a15147af94d302da42c29ddd49d01b64b9a2b3c1ed03a604fca60830683a707b4016855f216607d483581e703f640ec011801d004e47fc03180ef1a8a351c15b82af059e4fcc7728567020e42a43bc81d307c70f8c85641d38a8a3d7c033806303a5157e011801d005a009c8ff81ed005e35146a38ee529d242a41d394e520d607bc81d94ed0d360b3c2af86d726da4eec2d854eda65e072c99b93baa9d315147af81ed29d20adc99790ad087e07b499790ad00ce018c02f80ef29da1b04a77c47d264a200aa76d32f215a0c1c09d8feb24fe13e485754e98a8a3d7c033806303da03bc083877929d2429c9a081d321594d061d68d47027e1bb4a6e8429265e4d0416c93f329d7151c2d854e981de018c083877f0fb615147af806703da351c1a694e106b242b429a813f0dda53741d9932f0b624d049f954e1887e018c9c287790fc25382a0ad41508f54cbe09f932ea9cf1ba485a54e58ac6079aa71c4fd09e642ac1e490b0a9c3019ca6fc34d06e5537609f83b329b7528c24f494f838e253c0e554c18dd642d29fec1750d1f42c41ea8e608a8b03e407d81ed0a8a427409b868f060e53046a28d4727f952d621b811a8a8b07b40168d451a8e07cc0fc820120d640ec85981e70ac24e3434d8544a8271b949c6468f826e1a3c07d8d451a8e504c83581ef20760b3c35e811aa82704dca5a90b30d1e158c8548553056e3b94033806301de046c21b837928261f8aa5ac0f71f6603ec6a28d4703f6080481d909d059e52d4a6cd4c11fd51a3e0f6802d0d1e42cc0fa94d48d1f0adc772806700c607b40778d451a8e536c9c686990d1e53642d854db856e3b9407b8fb301f207b4011801d0cb60b5409b94db011252d40cb8feaa96b04dc0b394b508ba42c2a6dc06700c603bca6cc3a7075a42a485381070efe1f6c7c354d781f600b49c682cf266d074e0f687850fc203bc016843f022a0de42a981d329ab079c83554d3825a03bc08292890f1a017c0c884fd21560f44a68ce61299f05a40b18f5f01ee3ecaa66c1551f65531636294c4a997034c05354c9811e029aa63c6bb09ca2bdaa62d4c12139530e1c78372a94b085404443e387c63ecca5281771ebd530619e90b4a97742aca57c3cd1cc15296a52813d02350f8ea52813d02aa37ac1f192f71ebd0f8e77290af027a011c0788121020a1dfc3f8876b297642ac06980a701160234730804d01ba030c30e83e307aa42a41c7937b0ebe429c0f6949b80820eac04443e3a15604f4a5190b109da0fbca57949b07160e7485390a926a642cc02088670b3a0f8aa5dcee529763984a5fc3d1297b061485854bb824203c4a5cc1050efe1daca53c08d018e029aa52cee51fd6529485894a7215e056ca458f5f02d203c473083d521520f4485584fb071e04143be9376a96f) (ReplayFast.packedGroup 6 0x37aa347c5f322b900ee01d81811cc100eea5f90ab007604360908ee480773b9401b80470016074c077810d0d1e00ec91b8787073a4a24859820f042a40eca30909c8d1f05ac7f580d31bd605dca66410d81de510201dc0ef022a00dc01d8fb301fe03f4086403b808e002c0e9803b21520e3c3f5868e821b03bc08a803702d63fac023810d03a600bc080825b198e1d3c3b487e10dc239844a7c1551bd6023405346e180161a3c85483d529791a3e08683790aa61a3c8358c030aaa0854859468f810601fc04391930f110ba61d2808884b70e2c1ce838f216642a46a28d47072a0e6c85390ad08524db433c403b82f24ff2005c94f0dc204d4347803b21660ba4856839f04b63b940e980ef004600743af810500960114005877f215239843ed80dd01120e841ab90a68dc31a3c01d90b305d242b41cf825b1dca074c7f586e1215613f4a44476f8ede279e3fa83ee8dc33b94347803b21660ba4856839f04b6074c077875f00960114a5790a88d1f1a3c85480c5129e00ec85982e9215a0e7c12d8ee501de008c00e86e1011204dc09a909d1fd61b1406b80c929de42ac730843b07a242c2370c03b21660ba4856839f04b63b9407786e12156035c7f590af09ee04143c1880b298a11fa370c0850d1e42a401d90b305d242b41cf825b1dca03bc01683a9214e0d34a3287e113ce1b841bb49e7a96a253a347c25b1dca03bc08280c5129e00ec85982e9215a0e7c12d8023003a1e0c405868f214e0e840448137026a42747f586c529c611fa347c94f01ee3ecc01d90b305d242b41cf8ee513ce3fac347933093cf1e0c405877f0fb61fc44a7847d2162031401d90b305d242b41cf825b026a52741d190ab09e24a0c1ae858307d9253e01d90b305d242b41cf825b1dca074c0778f5f008e1d7c4a7843d087e42c423e90a8929f04143c1880b073e53bc23d86c5031e536484e47eb8fd601a2370c5530aaa535223ec3c907aa42ac0668e6085d300ec85986e121560e741748feb08fa42a41d2825b1dca279c7af8139293a253ca6849e781ae074c07780470ebd253e06d8feb07aa42c40b68f5f103f03dc0ab46e188fa42a41e682e929a23faa23ec2e91fd611f485583af0dc23d7c09c949d01c25342370c2e91fd611f4855816d299e52c4858447d84b600ec8598ee503a60ba47f580d70726012c23e46d98dba1b449c642e984b63b94011801d027a0ba4854923901de0eac9bd90a688fb03bc3af42e985d23d7c09e8023003a00bc6a28d47074a022406e8e6102ea3ecc07f80fd08fa060c858447d874a04f4226850b268a0e22174c13d004600740178d451a8e03ec07c82e921520e9422a8089071206649a242e9807642cc2ae90ab073a04f412d8ee503a603bc011801d00960ba485383ab26820222174c0f728ce3eca12dcee5023e01940948121025a04ac7f58f5f215a427407b8fb304b637ac047847d214e150c854834d05d242ac2aec3af2775150e6a28d47074a11541b5941329b511f607c8d451a8e0eac9a1836b8db2115ca6d42e9a6ca532a12dcee5025a42b40948feb00ca047c01d90b3004600b4a3b83a5075642a4853834d28e60d34a3f837520d6154c0f3403b9dca008c12d803b025204b47f5855d215900ee12d82e920763b94011801d007642b41d9855d1fd60dac04480db29a10dae0778139027e3d7c84e82c3020e1e043e1945280770dac12d91b91dca074c077801d020a1de43bf87610fb6150c23e90a7072e00ec7c3835d06ae42a429a8017074e46744f385b120d6154c0ed9337026a04ec601454383a603bc06280e7290242aa23ec0ef020a1e0c40591b903a6008c1db90af215652041cd80cd09ee031406b8e6108f616b47f581351ebe10f421f94b721610dae17486c129ce03bc77281050f021f0c81d81d3213a0b0c17b425b86d6096c36d90b484b73b948dc8deb06d611f4856812d129e03bc082877f03a61b8412d9481007642ac8538543103d096ea4e90ad025a018406780d3018e3fac855825b1cc1253e0e980ef07160ec44a7875e8dc303bc09681050efe46e40e980c5290200ec85590a70a86103c2da447da372074c0778023003a0ecc3708429214e11f47af8121268e0224a6d80c50ebe0e341ca90a9215611349dd93f321614d1e09081d3027a50ac7f590a9071a4daa23ec3b32372074c0778023003a04e404480c508fa1d7c1c690a90b2f1154a6d447d81ee3ecc047801d0766008c09c808900ca04a40958feb213a4eec06e94dd2156398421b845521520d349c5436b9dca35146a3836b024204b40958f5f215a42749cc94bb27190dae6f58ee501de008c00e81050b2e031403080cf01a6031c7f590ab1cc20ec49dd8089215a096e09a813b29523d7c1d8878310161de43c28027005a35146a3843f268e096c23e8c03069a1b04061836b04e24dbc85345979bd63b94174903b237203bc0e9875f071604143bf879b0ed6008c00e802f1a8a351c053800f0022023c0468fb31cc203dc07f80fd1ebe19e42cb90ad0daa4db4854838f21560384044813f213a0b0c0de8535103f0ff42da459781de074c082948104b652a485545678f860bda2aec3b30ac1096e1c8855c84a309442e6825a85d33b941748f5f298246e440f8feb026a159c0e980ef003a165c3af90a7018a46749bd90a8a98335146a3812d0256))))) (q (q (q (ReplayFast.packedGroup 6 0xf9c28e54ed8d6e4c5aa75c39d198d53a61ce83eea9cf1ad42b454e580a2014c2b854b78bfe52daa71c86707b515662ff85790d421562a70c3e7254953760798106a9b715e435086c8a9b32a649788aa0a997149ca65536981724da4908436386c65182a6bc5f70d29535604280830b69534e99894d1a7721892a65c6ad10a5096605c94cb04b1533e30986b90ad5533630c8c46a997065440742598bf6174c9ab93ff04b2070c20454c589ba2bdaa60d0311c9e060c79d54bf807e00f412854bd81fe054a96ec0b5077d1a6634c92dc9c8b39147978183200d35166a2816d02d239da766cea11d9a060c70a54bb83aa518aa5bc5790c4d311e1fd83e09877314461d8577188d312e2c18c4aa9630eec2ec54af8316057a9dac5dd276952a62e383bca943180c31354898d6a15aa4f3c9e700d151fe2c18c38870b014c1c28032a8e7081c0f24c4f8aea313aa37c82d108951ae30e8274a553174c2ea92a8987315e461c41b18c2e07840d893c50ad551968e090c908d5518e35085ff0af2156495186c8a8c31544a0181c6a8b30a6c2f78648a8a73604413853b046e189aa21c5730c4d50ae2f186830a75505605c94138bf60f128b2c2ab22c910262068408a7fb08542da488d8aee2232147c61104420a3c2f7827505b6094a9e4c3fb2549135e20e84d6a63717ec9ff931b04ad4ef69e48626905f17742ba882f27794fd618f821b05022fe449d93f38f5a21d29dec57511194eee17586a50d914ebe0949488a46704cc919539b8e864fd29ccc5a72735217e33b885ea11b084c8464357872e0d5a9cac1f928b14dfe09694ee8007012c001533982564dfa245c697091547261d5933883771a7c0dd4fb1a3923ec29b5c12326d54d8e1d99362a51b1a5c946538b8e821c72225c139089542a61cf90a8a0d704ac83546e5809e1b922a1c2110a854de60959462a6df0e64a3f536d83de510a9b2c12902094d7e1c88f86a6a3049c9c2534783ea4de29a2c1f927294cfe1d9933ea68308549a85239827248e28d4c20f235142ce10790b2a67b04f4a505335841e4cd2997c215265d4cee10494e4a66f1aeca35530783de4c1a42bc5c910ad4cc62ee93aea63b031c98e530584164c12986c0cd26193b5606c8ed4a56f1a2c95b52df8bbe4b7a964c7372591210e3538842a64b036ca3752d584064ef222cc04508b122e635c88b89ecf06947b34dab807e36aa601c2af1805071634c81c5107650041138223279600ca425c2251095495e1089256a507082c0e35271876218fc10985b4a473115c08c444b889604628dcc6970a9d46a61d694eaa327187406151858d7a15ba8bac1c725aa07228aec61d07bd42ce2a381caa15703cc0968104a15304cc362847ea14f037c087509d8ba60f92846c63f0d1e16d2835c2c302151d9e3b38190a07746342d540658b8e174c129401380ca01840094fb384264612772c09f0bb137ae1fe85aa9a8f105c0a94d459efa05c47144c03855a00ca4a7c60f0f4f17b42ec46e5826a49c21abd41506ad0fc638483f08dab45948d48691829a05248f645f181be02722cbc6610cd21bca2a1c20d04a109ee040935e84e709ec2e9827288fb17c434843e3a44a45d4282436b883a1384259425b8bda084c31f85ad0779074e2ef93a0837719f4955403b82424cea00bc7392119002e0058017086e00eca418f5e802f0dac77280370016074c07780172152096c0dd90b30412083c10a83e320d640ec84e90ad00920b0c083877f0f0648dc405847d0a8611ea0ddc1bb215a005c854825b06d63b9401b800b03a603bc08294ef0efe1e0c362880b213a11ec103906b009248dc23e8543a16213ac85741bb802e42a401d8f5f0016020c043802f1a8a351c22a94db03761a349c6425b80763d7c07c800b0106021c0178d451a8e096c859839f073242b4853845529b606ec9a1425b805e00ec7af80fb01f2096c855806106d63b9407b8fb3001603bc10782152076427416183e3215a041c3bf876b29920e5c6f583b7214d0f8e01d8f5f01f203ec0058083010e35146a386d50b2d005e01d8f5f01f203ec0058083010e35146a3801707220e341c990ad214e42cc36a842929b6115c9c6401780763d7c772836b00160f8c83582032076081c84e80f71f66518c77281d306d61dfc3c087c30f361de43f0800b07c641ac103909d040640ec161820921660de41b98017037a15dc17b43e38dca42741b5803b1ebe3b9407b8fb300160f8c107903b28c6002c1f1820f2076068c372909d0a86398403f8027018609740e987790ec20b7c0eb43e3a16615541f183788f0f03bc08246e58a863984013800b00fe030c12e81d3041a085481d90b303461e9a2a1c04b06d600ec7af8ee5006e03dc7d9800b03a60f8c1bc83730aaa0d3485990a7041e085481d909d0a8648dc3bf94628a87033406390ab076e37aa1f1c36b1dca03bc99287e286d700ec7af8ee501ee3ecc005808300fe021c0e980271a8a351c032812d025642b484e82070a860dac106821520d642a49c6903b2166068c37294db086e1144858810d02fa3982086c0c304ba1e9a01dc10d007610dc3c383e281ff03fc99e47878076011c0e9843f087a42a4858847d07aa0f2473090ab07361e1c7d98ee5006e331c3b494cf129e3faa3c3c03b087a42c421f90a907aa05d473046e1818e) (ReplayFast.packedGroup 6 0x12740fe81ff0d910cde77294bc83134be401d414586922ed42639153179a12ec0a29141066e40bc21584e5173a06247cf81651bce3f3a24dc47122710cde0a28349176a454c5e684bb066e10ae5e7833316a10cde0c98b5123862e7408d81131f3d06260898b50828b0d245da9153179a12ec2638949128a10ac24d886910e648343c5875513ce062c19e833f032e140428190e321860e6c0fe813301b2331c3b487cf1c163a5c0c48fcd028a520478841898286043c8f7818904ba0b8419b4e0b82f6529c7e681551c15279e2508349176a131c8a98bcd097610ac81589e71d2e058c0b48fcd1f362fbe07b952493cf0d245da84c722a62f3421584bb093621a4906815b028647bc2548bcf08262e740af86bb25a650fa32ac0f7094f026c0a9442b86922ed426384bb093621a4906914d08561944327867d094e2f2c2de87370e462f3a215c349176a12ec24d886f102e21a4906865510e236044f38bbf08562f242f68739179e0cd430783fd15420a549e9442b86922ed425d849b10de205c434920d0caa21c46c0870b0942187c5f78bcf09ce1d2419a8415090a1a345508b6908564ae4583916114612fbe1a48bb50e6e13945e58b9d2b524fa24f3c349176a12ec24d88730eaa131c2f9836d077a0f9c27f846d085919561a48bb50976131c2dc85df0bc6129c5e48bbf0822194432a8bef255e2f2a24dc71b177e459c1b6849b0e1a4b442ef8a31179202e431d83be893719f424d8bca869325244a284e906921d0439d87450e8e2f345e78bcb1792177c300869f0cfa480ca99887f10fa209c40b95a90c4a1b1c3648627073607f409980d913cd480e1a4873b179e134cada4349ab6a56dc5e795b10982066cadc8aa12b762e743549203244a2f2420182950a462104325933f069156ee26d95b0ab7356dc19a8bcea40756c4260887d0ff6066cadb8bcf0d520fec291846d24062d42adbc4dd2b6145861aa836d22c22efaa52c3b1294956d68c18ba8ab673a740b48fa2ab63066cac055a98ae6160cad455af899256b63549224ab571ccc38e55a9a2ce2efaacfc87110de360440b959eab4f124c29155a58bd20db4ac755a389761c6a15ac1af056956861d89266ab3f55849578bbeab3b10542428464ab37139c1ed5599840a06ac13381e2ab2f1acc39855958236045c35b938cab270eac020804d01be495aac8c2b3062d040e09680f30205563e1fe83bcab1b1a6c16c5545a58e0c7c0db954510dd45ce34d9172a4530ff43079228a48308ac920558ba8564a5438d558981e21d7a3cac1ef0f2954be296952eaa231c24a8847a78e0e1e9a9f8c4c527e1156e353855aa5db1794976444b81f6112a9a0c3b326814e1e0249386a3f7198c8fd410d83ea0432a2ec03928b9561617c9584aab70a34aad48298bca4bb40db88288bf317e421a55878aee30f2a7bc6b929ed165614d8594ab0b083c1685583863229baac0c3fb0a4155fe27184b2aafb06ac0f547d987061f62597c5790aee2cba2f7d1f51079165690885d30bdd15362ca854ca7c317fc312488d8e364f84446557b8e76470aabcc19b2433136c90c53118a4a4c449eb55578d7a555aabbc60f07bd55d63008624aae708ec9e747af8f5e0a22ab8c3cf0bb14f4e32383bd0ae64f4aab7d16d093d55b640b92af8d2e459c1b68573255e10aaab5c1432ad302e40ae556786da5052ab2c39324f9558e383924122ee052c8f653bb8d024eeaab0d33127ae0d54236842aa7af19fc9eb555f875610ca059c29901654cfe10a933eaabb0d54219555b8442094a5f1c4d517c5556620a848116d11e560d187950379555e1c3846aaaab102c291555380fe01f4183555183360d1aaa7c247049a1762a77c6c70c4a11b4a77554d81620f0aaa4c75325bd51662bc8842a78f044c7cc52658c2e4f1a8b7c0f9023917be2f6829b0bde552432245ef8bde0a6c3229459076202e42079265107e45bc1a5554b8e72470aa69c58329a5109608e8de70849552614d80b92422505441f9547844642caaa2c7b5058d494e30d9252aa87177c386554180fa0a82a9fc29b2111499617d82f92292499404452b18a4a4ac438d553b87020d4a8b5c041007a0f12164c2c910dd1706437886910a648342e0441d883a137ca9d916aaa7b465413a53cd8b064f34998553b8d7a0e1c9ed945508d554e610481e8aa6f07542ac55358af2155aa99c69f2449229630088a4aa630a54252552f8a5e16ac6d64841852a210215dc53b05761b228e8c7f107dd17ae2f5873f23a154b6186917f104554ae14a8272aa53174c12b51798bd245e2a93c5ef04ad156e302855a982f160c60b48e783fa239aa92c15b02be025c0a95523840a0a8296fd2df0e195486881910d0d8a4342a8fc0e1021d547635d8678aa3700fc16c551989c62bdaa8bc3870d7a18543ec55158b2a4bc25eec4d517b9544e30783fd0c8d5446308921caa0317b4020803d2a01543e382861b2439543635d84e10e59542e8148e9502d23e62a84d10b1cf6060c7c05507aa0a138ca1f86aeaa0b17b41fe83c2aa0702d405880c307bd54061fe83c0a9ff088490854fd87fa4a9236ac2ab0da953ee1c287d894c7296c2bb8a62a9f3062c0ac53c38d4a4f0aa7bc6130ad153d6020803f0aa153ce2b992f0884b10948bb52eb8a4e4baaa78c77d0fdd453e356914ea9df)) (q (ReplayFast.packedGroup 6 0x24ec3db82c6a55f00349b2528f8aee54ba6acc0f71ab14966333852d0a5e197c2d582090de60ecc2d7524787622c9a913c5cd0ba6191290dc3af24b147c698a886e8ab749348f8855aa3ab40bc89884f522814666817913909fa44c28b5c5c707c1458e27d84f92255209620991628b53169c2d480889033206449f882500a601344a2c3fb07b924e633e8944903320648a989569033206449c88251019314e029804d180120664128053009a20642628c0112b9206625d882500a6013423683dd07ce0f9427f86190c2a20648cc895c904b11b4629893f22d6255c41291d51271480e9268144a3ab12ec2608053009a24544a685df24060f7c1f384ff103a206c41391f50ea61c3432892f523a9480e25d84c10b8e186430a83cf12ba0514926887b0ea61c6c90d8942904b45ac4ab84c109be138c49a895d0d5224544a685df244a180443f887b104e47542e38615079e0ef40a2836d128615d441251d5922a25340298051009a0f7c1f386250ae6459c2b69151128546669e88144a2d745ac629807300de45c424f516b8bd6253423e8943098211b4272895d176a12144a849158c1e014c026923c904b178c3418825122a14e28a8c575028940e630986b929c9314e284850b0a0e008c01084d902a6124c6298145009a01c4039895124d2183c4a685b30af240e481a4c5380a60134628c61507bd311626e9242985f00fca554c0d8cd651925f9c3fb077d2fa6134809c97a310ec21f8fa285d3014c1744b8b8b9a45aa5b9c0dd2aa60d025a8c3612a75299619983351525275626384cd1825274e8a88bd114ca30344ea89d308452cf627184b495c304dc97b4a6594ca1a4c2228a65985e131c5708a6517d2480c5e8822522b619d48ea4ae198a62cf46288be9185e12ec963886922fe483418f8ae117a2087432b4ae197162b843428c2f09764b1c4378b5110d2483490f92150e4a2dca5c5c32f17152d4637f8b510d761ae45c58bf3188a0a9420994ca98a730bc27489d513a6489c8a88bd117d20aac1898149029a246c0198daf0baa173434d917326321a248bd82f906ca0fc48cc9175257e1aec9b14be997d2314a913c75d17a2480e19492b915c1475630c91e4985f30bc5c55165890248628b0c12f24f930be1998c2ea2a30c945c54c2f98a630b60598bb989ba2ee2613c2110541308618f92aa9837030c08792bc980318641f24be986662e2a5dcc73b25b12dce0a1861b0e6213040a88c0d097612a420994c717e51f1e3e392e2896f12dc1864b278a5e14b42d840b396e602cc1928bb8959336049764a538bbe4a9a4d3c215060d269610781c8905f3e040b48e7a85b31a5c1b28432816702cc59392bb15920cbc5b940b385b22dcca638be9105e30b434280b314a60c7c37d82a5065e1ac40898ac9242a4ad466784e317f23004437841310a520ee20984cf0d52489a417d20b05b330bc1998b72816702ccab38c1a816717ec0598225107606cc59386870e1254fc95c8b73184e2b2441791a7184102ce2fd89a7134a45940a6814905561a6c112917305b206fc0e1803323fe10cc5b4835f027e02cc04450e3812e00ca861c69b007e0b5a4a5c571129615aa7e7c7392451392672481811e691e660fb82890f621e6466380090371195e0a392e30cae12a2788c15125f53a5e351915088c31a842304e0b8bda0ef261fd28f28d9182e2b9860a979f183c1ed4bcd848a034411f4bcb9796144c28a9032979744cc28b901c8c17182c3a3929297930e041ed4bbf88da0f9c29147bf825e06443df82f0976b1a7ca99930927ad2ea69788144973b03c4090930096a334fc5704b078aea4f82550c6110f4d28c639d8d3e84b317ec12c494b874e083c2da46d58c2a4f9231bc6370bb1096612c86d492930e0423549478bda54424a2c6a10bbe15e49f34863824a516a3c5c0dd018516fe34f93b72a6516262bc8575187d1386249868d0de51276a108592889f18641ed442b8c0247521a4c3db074a0e22177c6b70de905160a28ba906922ed44a48945089e19ec34b869b0d1a1a4c5df8b0717962f342f1880d098212745e7869f22da2e7423884e1282a28c40db8bf9063e0cd4438886f037636043d588170b7e180497682450d9608fc2c480d105de10aa270c349176a113c3468bcb028a2ea48b68b9d08e212745e7869f17e21a5c5df867b0cbe1c1c4a3894b06aa0d8443393cd24562f244a7950507fa183c1149502893b05145d4844f101a13043498bcd06922ed43468bcb0d362c1c33d84e1173a11c4351849d10b6218c3a9875517f228c495280b907ce52bc282449d8d960bac5a8444f828a2ea420b89471296113c518849d044645dc915869d86c2505224ec44f146205145d48707128e252c4068bf1254a17ec0a5814f23da55c2227c1451752105c383894712962fc40a7814b23da1e2c5e485e122a62f341a48e0b0cf21a744068aa1093a2c1c9d3844f0866452c16a836705f6127a24ec1451752203426084170d0a2fe4434959f229a2f2c912849c9c1705145d48bf1029e052c20b8947129647ec583868517f221c46c0916108652a8655081451752203419a84e3179d279e14d92108f17279c5e7878b066a2a824f3c14517521e2ca8347cf8536549a3c5c1451752251c4a58611082e2fc40a5814f23da1e9c1149247245512763108bce8857) (q (ReplayFast.packedGroup 6 0x215c38b80af065e0c94554873f0a5e0514587852d17121a4451c8607036e0bac41482d297130c945e347b7809a014413e473f8b9e17542979195286209d2303ca390a5a2f1c3488533039a1edc58742d39a3634a416f8c491a2902be34886750cbe02bc3039449144e52f438b82d30e7e2d6418c8afc8c0f2e54057871716b2181c5c7829b144e52f418e873e8c0f02bc38b852f171234ac54b86070a5a2e045ca85e304fe1a4433a865f0aea189c4248847102a1d4ca1592ad03660b4c5954d2b815e1a4433a865f051a289ca5e871705a62cac39fc52d17021a4433a865f05a635f2057cd2b0a5e2e242968b810e7e2e5469d8b8f0e862e4c2bb8d53015d34ee39f8b950a5e2e242968b810aea35e4057c0af1aa2173c2ea82751a76097c54b4d798a5e354e8ca8d788e7f02bc69586910b9e175429794490e7e1cf45138b8f1b3235441408a9704ea4654a2540af9a5614b429780af172a1cfc39e85aa9a5714bc2998d2b03d6354c54b4d2b8d22199c2e785d50b92197c13a8c490de2191469540af815e35e62968b810d22175433a85c90cbe35e26bed29b15f902be4998691015e509a6bcc25305a6289c9f28afc9a5714bc5c4852d17024a3c5c94d1f8a5e14cc10281e6911f042c0258393111d20a65ec857510521a4433385c90cbe15cc92e86f11b3131262978533187308240f34b3b81de045a52bd28517b6560c5a348578d224f323dbc1b71a351c5e2ea867522b51a463db885706461c5c2e786910676175461282750a5a14bc9cc8adf15ae1d0c2bb8ae890af1c5c33a86910baa456c296852f178e05142bb857517b220a63a18bd48f6f1c5c348852d0a5e2e045c485770aea2e4c3a18b8e8e2f19d434885d522b6173c19d8c2504ea20a469d8d791aa2097c5548a9706160b9467991d919bd1a464148dad184a20a42e785d50a5a172429788570f6e1a443228d9918922e3c17e81d5285e34541298d2a8d231edc42b85d50cea456c3488717171e0c8c5ea471784224af409f83070cea17548ad827f0cbe172438b882905ce173c296864305360a7c03583af2292496c4f688ad295e540a348c211257a04fc41485cf0cea14b42e4852f0cbe0bf4a8d8d990c860a7c1d791490d22496a3dbc857257a04fc41485cf0cea172432f8b3b04221edc17e951b1b32190c92e829f075e235404447b78cea17548ad821104fe197c2e48717257a04fc173852d2862295c1838c39187a2b945ea8b41051a0c6c3db8a689873197c2e48717257a20a42e7864324ba0a7c03583af11aa461a59dc8570cbe172438b88290b9e175429685330c8a3664a0b8ae506060bf49f081cb16822f54129831b1a56347a42bcc3905fa2cec296865f0b921c5c42b85d50cea14bc8ad8d7d063645445e34d539aa634f2a0bc85718a94e66296852f15be2b942ba8ad6a57b20a4333865f0dde4e6495e53e18cea221a9ccc82924514af66cc8daca18734346608c7726d6336a627cc4f1a09366661c852d0a5e274cac38c48989f33ec2aa8d0e983b30746d64c258a5e14cca074c1d9a7a15546c548578a5a14bc62748299052541c17e94270a5a14bc42b9267282e1ba42ea85c90cbe1c5c1298c1d184a35f2695cc3d257a2d02612c52d27c1307603d83178baa19d418b482990ae541c374852d0a5e499c1d888290dda0ce42914b2b972a2bf418d8b5894af14b45758b4717b60a348614857aa0e1ba42e4865f10ae34ac52b8305053e4e6252bc5cf24d1215ea8388290dd217244e548298b9e215c2ea852f0a6608540f38275184a2ddc2968c1d2a0e1ba42b982e70cea172432f82fd051a2cac38b915b14ae0a943438c31250a20a2695c52d0a5e34aa612cc2510ad34ae1d89432984b14bc299821503ce173c2ea852d04ea366414a95a090af541c37486ed0a5e14cc10a81e70a5a0bf41829427184a36641d892672a22549c2968ad711a2215c69555278a5a14bc1d892670c7e1ba46a9c25f1aa54e6638b9398aa2314bca8386e90a6608540f38d3c984b19d4296852f184a30745668b771656075468a8323036e2ef42868a569b33541c17e94270dd21bb42ea86750a5a172432f8d9906721c5c8ad82531afa4f869f08d2a90af2a0c46a81b72736215c50055078a5e085429685b1295602141d983070ce64afaa81c8fd0f6e2572a65c213164d52f6296853325b14f8694293e1168d4a1694294af863e0c7458754ab8a5a14bc10a83ad0b612d965b288a8a8cb319467e823919f1517612b81c8987f30fc36441e584120792a25c5c90baa094ca258d50a8b714bc299829d052a0792a25c65f0cea0b4c6b08d291af20afc11b8a14a843361427d8d82a7cf14bc298845507114f9618f929a8d2327442bb89e8862f1a4418b4c4f989e310a861d3e114de0c6468f40af8cea430c2ea852d0b9214cc32f82d3275626948f680af04ad4f8662181b714dd4f4ea4b82f0967714b42978b3aa7a30344a2e53cd8cea197c16a44e18e8a1382620c5330a62310259dcb350aea2cea9dbc0d50f7d4cfe06d8088858f0a9c18d82c6a62b34ac6a9823918f54c266958d6305863312980c2090e1d3136296852f010201fc2d74c398a5e30e2620d22b0e9530e661c85830aea313261cc52d0a5e30e462052f58c46354a96cc20b03914b1e687944b19f94af60db8a688f6f0a9c343821d036e) (ReplayFast.packedGroup 6 0x164e6878d07073a32b42c98c6501a61dcc4db812b025a33fcac98d08936f127467c870f19f6068c0248d0f03f600e40208759251226dc9948ce4936f1c3c67d80df009a026c6ac8cc905ca4e1a3b9cd070b2631940698cad1a1e0e7424e8cf903f6013402085cf0baa1724963864728ca095444d81591ab21dd46644593995a341c02680410b9e1724299853101b6025401980ef0ee6047c0958121025a33fc6648d090756564c3758d0b19fa4b1c323859309d213b424f84511a191dce02685310a66010404a803301de32b46838d0f093a33e40fd86730cbe26dc06c8cfd0e1e33ec0d1943f04ba271c53181070ef21d849a387731a09298e19d9374938f33e43878cfb034603bc04a80db195a332417293731a061de462449b79a1e127467c81fb1a0e0e744db804d0a6214cc0208095006603bc3af8cac936f19cc32f804b008e3414664877387421dca24ecd0f009a01042e7852d0b9214bc299853114c6341c1ce8b3919fe08046568829006e04ac67e92c70c8e0f0c06c80db012a00cc0778ca51a121274360875f138e0b4c4db449d8756341c67e80d9258e343c1ce80410a5e30cc242849910ce022468282030096313c24e4ca599fe343c333865f08da1b1437a8c338b9e1724963864713a52ce66878a630a5a14cc10692a50391298e02680410ce60ea40708a63041a50bc044813f16d1298e1db8c6514c608d4a5e8cfd0476340a531ccff04020f34682839300960edc6328cad105204ac67e80d110b9181e00086071a2102a66568c650082298c3bf876b0f3602ac05480d1001e33f49a2959319fd298e656804d007633246ac81588fa70edc1d4863f0fa6319467e80d1171232b467f812b01561da43be810b056e509c9ba47d38a5a14cc11a89a528c9164e6838d0f073a14b429780d903fe0fdc3f7877d0fca0424082803b023e04ac664808919fe4f9c103820d189e33e46198593036e4a945314645a5ea36b2303cb8f0082354c1d586070c8a03ac3e986670cbe1bc48c3804d19491f4e32283b70082199c339933d194a0f341e8804d08d635640ae46458c0e0eac02085cf0b9214bc1e186450fa6142c24094e28fa7173c33986750a6614c49a98ca5009a0254019815502024f9c3b6c45107b519162e483c301c60eac02086670b9e14bc32f84850de2219c1ef804d230d181e1d580410b9e19cc2ea85c90a5e181c32283c309261214071886707be013404a80c32ac61884acd46078a5a14bc6f58b89075618fc1db85d50cea14b42e4852f0cbe1b04242886707fa16bc30381ed041e0b5c12a876d07a21f4ca3d815c8fa7338469e8d630baa172412a86750cbe0b5c3e98d8b262a4c242208a048fa70b8c0928cc118ee353c69382c301e24e5c9e847778a5e2ce4a1d476d98fa316c6468c8b190e04ac83582c301a24be43b646458b9e14b42e4852f0b56532c32440bd8c061774a694001971e19cc32f8001017a34141d08645079234340c18cc90ee74f9c21746458176028205ecb8f0ee60edc3bb8c73018e0234a5387650ee202f4339865f0c891dde1d4852f10ce0f241fd83fd0cce19cc2e4865f0e3e10bc9f3848515ee1d2467081831b4d1dce05d85cf07be02862e786730cbe0f84a0f842e80032e3c6cc87d3000202841b78772814319cc32f80a1294e1d943b8931d0c8b10bc33385cf066a02bc3958737298e4cf2050c3b7008a31e41c9864518d6032c0ff80a10eee31c609a91b68eef0edc6308c5f0eeb0484ac440a187520edc0208c63014205d463040a198c6024c0ff80cb072603ac02280bb009e1b9409a80a101de317c3af812b18da468c1068c6918ce09840d180bd268e1e943bb4645876e0cfc63d400186de0eb400080c701961dcc1db863f18d5000629683ad06de19cc2ea85c90a66197c32287690eea529c3b983b70c7e31ac69780bd085e095c6388b89134a32e40008c669a5f0974130930118d11dce05d91508c8b1df4296836f017619cc2ea85c90a66197c8718645001a02348a883b7085e317c12b8b890212269465c464581760dbc8718d2f017a1ddc3b987b324e6029c8a883b718d6491c31d861f051619140f88c68a48f1df429683ad0a5e16bc933820f18da319c8358c5ea2a3173c1ef50e3875a173c31f83de9a5f09749808d2f04ca34da697c3ad1a5e18fe296852f0c7d34be132825d2602098c69747d38a5a14bc68383a9076e319401a808d018e029c3b487650ee202f412e87d3260233ec1308cfd0c7f18fc8de47d38efa1f4c0228d0f072632b401d8cc921c633fc0958201198d438e6128d0f07260dbc6278379086e4f8a6ccc36f0176173c96d4715863a1c526bec13525ed34a602780f71a5135e637385aa9aa719cc32f842e9a5734ac0594d3b875e127a695c52d0a5e50b2694c5330a6200f4871470f840a09ac387488b811e0344052476d806e08e4052932b1116003c3b687589a371e34944906a9a2b07fca4f4c49858a041a5c7c6730cbe10ca5c4c2150dda491a42bc3b32929210602481f50eb120a633a865f05aa50c239fc2130c7a16ba38bc23d260d1a460f982e303ad19162e785c928b61a4498086448d231a442e4925d1082082492346918cce197c3a18c2518921bc2303c6670cbe496437842d38aee15d44e940af815e1c5c42b85d50b920c941978aa90e7e0b4c146825285a7)))) (q (q (ReplayFast.packedGroup 6 0x33c01a83ab0b920f0c31f8cc301da0104ac9925718fa013c0218053294e32a465d876902464d3a006c7bf171e354c1d585c901520f0c31f80010cea14bc32f800d019e032463c8c5b079a1c3cac98c7318d220a416b8c6d0aaa319c1618b230816124c050400d801a1d9c0004b398f7e2e3c6a983ab0b9202a41e1863f0a5e219c9f383fd07f612146958cde801b1efc2e48b8f1aa602a41e1852f18922ce40068c730fa7219c1fe83fb090a34aa006cc4916721f4c0008129171e354c1d585c901520f0c31f8041189e529c053808b000a00343af8c4d02da319402793e723da03dc6754c658eee0f346404c4d9aa6313464a941f194131361e683d11b0d31265c78d530756172405483c30c7e00040208c79189e529c6798ca3009a0f446ac8c419b4a05b466f4b398096000409480370b922e3c6a980a9078603b41d5804107261f4c3ba87590ebe4a24006810b014e0adc6309431009e319c92b906b18d91f4e2e48b8f1aa602a41e180ed0756010410081fb03ea1f4c63694b318d11f4e5c78d530756172405483c30c7e0004a5392e5046a52f494c870f190d1d9e09487670f7f02a400087bf0fa631d40678c411b0a2ce46268cee98832e3c6a980a90b920f0c1d583cd283e4f9c64e8d9d0306336259cc001171e354c05487d318ea033c1d585c9078618fc6cf87bf025200dc1c98b39193a529c3b49273293e21041008d39184a357a59ccb8f1aa60eac2e480a9078618fc3e98d9f18ea1efc0008041009a1c3c6ac8d39272233623e9cb8f1aa60eac2e480a9078618fc000818b008213bc59c804d079a1c3cac9882925321f4c1e88d591b4a361c1c990c28fa72e3c6a983ab0b9202a41e1863f16721c3cac9882925320f3400084ef0f7e04a41e88da519e231dc6c380cf07261f4a59ccc4116723122627c0cf189b523c97c94c8989302a4a7c80009883000427787bf171e354c05483ab0b9e328463b94a70ed20f943be93e70076336a59cc7bf171e354c1d585c901520f0c31f80ed00020104a0f948b1672316c6518c9519020e4c9b5820103ea3234a598c88967305bc00047bf8b92354c05483c3000232fc2778cc107a231f40b48163020f32a4a458caa815303945c783b71aa60eac02085cf0152564c696925682032c6401d40a980021efc0948d530a6614b498280a91972042c3bf87810f862ce4080810709f613d46928d5f1b3a07e4a0f8d850096164e1c79236820f00043df81290a6614b49828b8f1aa632e408587810f862ce4080877f01520edc1d58d8f1aba348c27781f91b223654a0f85931a3e041c6c18d9318670e4c91b4101971e0edc080800096732e3c3df8001025214cc29693051972042c3c087c3076e2ce4080c05f01ae04046ae870f05e20b7c69b4b398f7e000409485330a5a4c1465c8b3782162c6694494ac8f7f2e3c6a985330a5a4c1405480e5076e0eac0008041197e32f427d80d70f7e013c09c93e724ae022465d8cb503da012c1c791608f7f00045c783b7197a035c65f84fb0a6614b49828caf19522c6465c8cb51a3e07e465882e30f7d2c660008b8f1aa6564c531c16918f9284e2968533286e4c1494c49c78baa14b42e4853328ba34624dbd2af014d23ae077811891cf03cc3af47d381e6528a207c40f18991db610a85ac8ccf10fc23d460787360fbc92f847a8a6303540678c6a862f10fc47941078096012469a410181ae325a054c037007232ba000cb8f0c0e02a408380011aa6013402085cf0baa14b429983ab0a2e0cfc19e93cd2422073465c81011ab24f9c0ae9303076e1db2080c04d00821dcc8f680ef062e04f406e83ab011207b462086670b9e19cc33a85c9020205541e183cd07a211aca148731093e02bc36085310eee1f4c1c98d871ad635246ad8cbb18e6239c7d847d39ac21f4c661477799be0e4c66945318cce173c39880af0a623ec43bb8ca919a233346658c6111cf0c9ca0e47778eee317c63687d385c24ce23bbc0350eee32d465982e1024a034447347778eea048401d80d10f02159c6a0453199b6330463b85311a9d1dce04a809b02b914c60688774814314bca1d877705a6160c59b4001820e02a43038001171e14c428c851101422512298cca30a62327463e85d50a5a1724299865f067e0cf49e68c910e3e322c9088c8d039a0b04643823714261d2e50384bb141114c602085c90a5e14cc298865f0e9648ac0a88c910e3e01440298c89192a155419e93cd11d62732083cb8f0002181c0838d53075a164c645873f191a14b429786e718fa16c41048c891922127616f9498820f181c5c783ad0b2602a42e785d50b92013406e81071aa604f41e185ad012a082413a80c2820f181c29686730a5e197c31d849d0b5502a63038001171e19cc32f8c8501520eb42c9873f020e1f4c217473f8dd252aa2c9c52d0a5e1cfa083cb8f0c0e000464280a9075a19cc32f8107164e1276373842e820f33fc67e81fd1a0e0364656812b006e14c41d6804d008217242998209041e33ec67c93750092127468483c3012a00cc07781070efe1e0491b9395235e0b8c9f38cc8893b11b46a940a9893a33e42c980a90e1e33ec0d1852f079a313c6878d05072603841db86730cea197c21785132b264dd416b83d11646343425981591632026c261810c81530edc24e8cf90ce6197ca3280a9085d) (ReplayFast.packedGroup 6 0x3364027948b1ab236740b88c9c814302540838d9f01420a2c63a806300024dac0b683930ba9041e04a8d53051617241e1840f1b4102866a9800d012a35342e4828b078618fc0508b891b3d02560008d53051617241e1809500c604a4006852d0a6613bc2ea810703da0fdc627863f081a1da43be810b00760adc29781cb081e4a64612941a8c7f07b40ff81fb138d0fde2e48d530786003463581ff07ed175614580631aa600042ea8c4f18ee507c63945d580020a2c2e483c3189a05a45c78d53075617546c393e719b51756a0f8cd3291633aa083c001012a13bc6a9828b020e17241e18063025200dc025836f0eb20e4c1fb8c4f081a1da43be803b0a5e103c6798da529161dda297cda719c2522c67a440d8002354c2e483c3012a0fdc277800d0a5a14cca5392e5046a103420789a52629103e296852f081d103665183d11b490fde296852f18f6103c63c428b812a13a40008063025200345c78d5307560edc1fb813927ce34a4a10828b0096041ca4787bd0efe18fc27d84ef1a9636446ca84510baa127c6ae86c103fa103417b463f971e354c0318001076e0fdc694828b291e1dfc04a83ab27ce50840258139009e04a401b80411b1e0e3c0b19237193a07b499f43f7971e0edc04a800100c604a401b800d1aa60fdc3bf863f1b1e353466c84f5008e36746d0941f28420e3c91b81ff03fa367c39f8d5e8c7f2e3c1db8095000213ec0b58cd48bab00040318129006e2e3c39f8d930c7e30ca206c2c11add0fde04a806300020fdc27d803b19a90fde031803b19b1041e5c7806300024a24a47809504ee00ec08383b7051634a466a84fb19b10a2e04a800119da13ec6774107812a354c0008c7518c63184277948b18ed02560008063025200dc0068b8f012a0edc298828b07ee041c3c6878f04ee31ac68a8c72820f00045c78095076e0034298810687ef0a2c04a8b8f1aa614bc3e9428b80022e3c04a83b7001a14c4031812907ee0a2c20694ac881f18ec6bc440d80020034298806302524a2413b810b18da0adc161942718cd0a2e0008b8f012a0edc006853100c604a414543f780022e3c6a98095076e0034298806302522e24145cc79295a09de9399289136d02860f68b8f1aa60eac0fe81f11ac234c42078b2700a212642d64095801a17241e180bb012a0a2c0508d931aa20fdc0fe8d6081430a2c00680a1081a08040ff8d4081430e741c982771b061e3c02980a0881b02ec03193af00010a2e2e4809501760f0c206863f05160fde2ea804b071e0fda31fc00d0a5e14cc0f681e7286d0fde00080630252239c3ba8cf31a52337a145c40d05160e3c0258d53027e1724006809501762e3c1e1800100c604a41d58041016a468c50988e70eea0fdc6738d2919950a2e206828b1aa604fc2e785c9001a025432380bb171e0f0c000806302520eac020852f0baa02d48d18d2b286a0fdc24088671a9117565c78d53075600046c4941f27ce31021fbc037073a188c1fb87ef0efa521a206c28b1aa604fc2e785c9001a02543238b8f07860eac020852f1a96364c0ff80b5234634dc024840d0726360c43384811a55103600080bb0b920f0c031812911ce1dd46768d2919a90a2e6a986eb1b2a14bc5c78d53090a219c2e486eb092604fc2e7800d012a191c1e183ab0082191460f80b52346307204acd53171e025437694aa812b02ec5c78d53075614b429780950b5616bc24281ed041e219c206800100c604a40c893af0f1a0e3c944828a881b018c6ae8d231a3609da04ac00d171e354c1d585cf0a5a1724297861f0c921b9c2d8807101290a2e0318d2120d6356a13bc0bb0002041e0318129032102ee006800101ae03546a540958002018c094800d012a1e3c3f783ed1a9602a606a8190812b17245c783c30002018c09480410b9e1df4050809507bd02863be85c9171e354c1e1800100c604a402085cf283e0f8404ac0950f0e47b2031cb8f1aa60eac0008063283e4f9c660816d1951018e000800d1966035465d80a1197a0e3c65f84fb01520fdc3fa87930fe61ecc2e483c30322018c091828b195209746948cab02c650fc63e40a9801a354c659852d0a5e187c3118cc51af2330a050c001001a2e3c6a98cb301aa14b429983b718be02846618b89196a04bc05481910f1a49cc05582350472269465740a9971e354c00083b718be2e2465a812f015231f465f84ef07a23302054c001001a354c65980d5197e529c939878d032213bc0b48163020e3302050cb8f076e317c01a80010096003465980d50b9e175429781ff072602a465a8c25014232c4070840d0aaa09dc63e94a704c21da4563818d198d02a61c9800d171e32cc0ff83b718be00d4000804b01aa32fc097949f24fa1da427794a719820f4463e40a1872600345c78d53196607fc1db8c5f0002012c06a818b008204fc0508c7d009a486c1068caf047221740ac81231ab232a2050cb8f1aa60eac09f8041234632c42aa8c5f001a32cc2e785d50a5e02eca53826104ee1da446287a301124d1c10681a3195d00365c78d53075601042e480a9078603b431f800d1986197c65d80a1040207d465a94b31961197e054800d0b920f0c00083cd14c62ce2050c001001a2e3c6a980a1196a04bc0548c5f019e00d41d585c9078618fc66187bf00965592050c00101522e3c6a9800d18be)) (q (ReplayFast.packedGroup 6 0x513c3a486490b6a19ec34d80570cbe093c1e3858324c5197e2ef803f0c4a3c648338847058a1d4c529428b80f61cfc30f8693008200f41df803f0d1e10b4236870b0e4201dc03c828b0d1a1d2424f85b5086e197c8a29117079251d4892465f807e1a3c349873f00ee01d403c807b049e0f1c5da92628517010401e83bf07ce00fc34786930e7e177c3248433289e105c32f95750ae60a2a32fc73f0c3e211c4228753229a56b432f89632b46257a145c0410866105c33b86930c92513c03a873f0c3e015403c803d077e0f142fd82a10b8e00fc347828b085a01dc00e87770f0e1a0c2c285750b0e1e4c2b483c9079a37948208ed91caa0344022877502323d1a3c3c0750c3e015403c82a1007e265c4bf88c1112a12ec140903e8eef01d439f861f00aa01e4150803d0eee1e1c4cb897f1182225425d82811be11e1e39f803d00821a0c2ba85370f26380c1e485688eef1cfc30f80410eee1a0c2ba85370f2615a41e487871e0d1e4e4cd896b27e2260a3c3c07500aa01e41508041222a42dc375823912a6434c16188888eef1cfc300899712ce25fc44a86a9047a21323b3c6a909924aaa39fc0550e7e540419888c68e7f540448e406b8e8617b4035454d8bd200fc020854c8e7b4894398d1cf2a85197e4da95ad12cd015602a865f007e1a3c488470f871a02be023877480ab02bc42a8054815f01540578041289e1a3432f890312161aa426484330822105c48385d512561a0c32646578cae258c262895e8cbf0ccc05746578992133c4bd463f84f23d3c13940558d2601522fbc1b72b1514c6262953280ab02bc390803d0082195c02a944d0e91015632b803f0d1e01542b9824f0bee26fc2c1853113ad17de02a824f0ae600fc34785f7132e160c298899e8bef02bc1e380548a6317b492e43c7849e15cc01f868f0e4200f4020944d0bee0f1c25d88250a62259c4da92f10af226c2298c5730b0615dc4b792f1228d0f1e4c3858312fd093e2b9803f0d1e01dc01e804100f626eca2682d313924bc424f842c80ab00f4020944d00a9027618f81ba80ab01e403d803f0d1e16d432b80770082015405989e1085a450c24f84bb22da262a02ac03f00f201ec34785b520ce3c6432b80af0d3e01544eb89b50bc6093c29888ec80ab00fc8338f19007a384432b80550c921a6c04e83c680ab02bc300869f0bbe093c02a85318d36192202ac0af0e4214c40dd823d00aa2222298c4c1101a015a1e3c07700f20c1c876424f8cfa0b141618c3e815f00fc03c807b0a62093c4f280af13b60f1c34789c30b6a19fc31f865713d6197c34d88f90d261d2478c9067058a0b0c8f892ac8d2700f40208bf28cbf00f40208bf30c9301dc020807b0c91195e03b803d008201ec349871d085a10cc1df84150a26127a322cef9058a433a31fc531049e2794352892e878f01dc03a803f008201e403d85730b0646e492d40af8a62184432b869b0d2623e44f58645015e18fc1e38991097626aa32bc24f00ee010403d842d08660f1c9d84649885a4ec421946458a62093c4f28551138619fc5b2892f054a0bacaa24551807e010434b85e90aa118fe5c587a68bef01dc020807b2ade10b22eac03d008217dc1e245c98a4a49e2127c8550a62093c2ea871d0b911756298824f0e7a17264f585310082513c4bb89ab0996007403b81191322139c25d93f7125d170e11d90408a6701dc020807b0cb614ca2b2c5df0e2514ce33486bb093e10c2298c28b008210b403b807b0c4228c4297d4c7093d12ae25585c30cad05f60be81751e71103e72681791c4110367eb82c51fe90fde33b84328517010412ac65b0cd210ca127c0410d1a49aa0dcc67d27d1027649588f705d6278202ec19b02bd01663a2851e80af23e447084c511bd015614694be8013012402288d31eae38c404e805500ae377402e85ed0be636ac02c8f471f42041c7b282391136225c00485371f1a0ed47c1410781be548a02ec5fb0139016610483a70ac616ba02bc0451c6250fc02ac0451c6201247ab826b1eca097402a805700b2017408391951e8e06e411a8f7d0f320b1475841b980923d5c08391951e8e0114718826b1eca06e411b8f7c837306e408380491eae02742e388d31132226c12788ab0e62565c35d88a11b2e15e47d0424f8092012c2ad41b98bda0272083c09d0bda234c0248f570ac63e840228e31117209ac7b281070c460f347c64107923e0ccc4ee409d808a38c404e80bf008a38c404e80e11f1a036c6ee80df1eca01fc0248f5711a6078c0f492d5035615942b18f4704aa3e8432382390012226a04ec0451c62234c66e8cdb020e0f5c04e40098012188c7b24107808a38c40248f5711a6337466d827128d1002630f80451c6201247ab88d319ba336c06f820504d60a840049469236601247ab80451c62037c1358cdb19ba234c00485650139002630f80491eae0114718826b040a037c15080091ee20cec7d14009849e37740228e31046a001402b805b265a234c0048cdd19b608d40dc9469048e041a0dcc235049a041e7be8f47057e06e205dd32126f102860fe93b6812b0b0c78140638b0618042f1869f244a21fc0dd85bf1b024f52006c1a300c2017c3d2879d0fae076ca2882eb0b2100065c78001001a018c29883b70175018e04a8b8f1aa60004031828b18ea313c67780410142) (q (ReplayFast.packedGroup 6 0x54dc84d9251171a07ac6d58861035a4eec16b8a0a92ff07f493e497b8556246c98c491186ce2442418c4812af1155e2ba92ec88731a8c418881725d6155c21c86c692ef19fc40a88170a761b240d982e705ad25be78082c320a925ae17586a50d950d7e1af84970861259e1cb835892c719dc8a547b1940e0c7458047318e6256ba3d1d55f085d0a2612f80cf03e24f3c144800f0f621e8c0eb495f85ae0ab40f149598416071c0e781a70be60f624a9c03501a248da1abc4f902620d5a49dc037025203543a743118d6a166c188492f8e6e470a495c22f0065249614094a0923f247c80884f7201d247e27c84fd223524760cb81930b5114f62f1853c922302d404446f38d661bca485cddf1c1210fc702419f860a0c0c3a2819f0812148a29ec6830a79241e9b682c50f361dfc44c490385824ce200ec01d243516a600e85a885d300741744259803a09622cac01d0b2923e600e94fa870b00741c24409803a1022372c01d0dc9071600e81c491ef007460148f1803a495a211c01d084523b600e922a91cf00747d948e1803a4e6a46fc01d27511a2600e868891af00746c648d5803a47ea469c01d24dd067e00e819e8533007414c47c5803a1f123d4c01d0f51234600e926c919b00748a4485f803a217a464c01d23fd231e00e91a2918700748ce4033803a00ca044c01d01110c5e09383169183380411c90588f4f4eec3d38858915f1c14a8e48ab803a0ebc92a48a9a38a06040b78f3c9143037c5b945938096164a13bc0cf04ed1f4e33b8c0c8dff1a0c37f45d78bae1f4a44fc70924811c562f38714913713448ed489982424e1244bc38d29bd041e1358106912b1cec622441f883e54ea445c41f16a122262718c0087e31a6c1f84009808e0022426c5dd28a504361c9810c8dff1bec95845c18dfe17020d8c22903611f4e2e692a88dab1af436a47a78d024f0a3c3c67f27691c7e1d8908c8c9b1314326464f8442494a313c01d0766084c936459381ae164a2a5cac910fd090602680530f0e0f7c8ae860f109a013402987d30f0e0f743d384e70482152c260924d10fe36043138bf102a2193c21a89568c9f10d4193892c8c4f177c1de8355274a22222a5c7870f4e014c02683dd09ce0f7c30a8bf102a2111619681448483014c02683df0c2a1f4c33d8241088a1c7c4e644458d064a5c4d942418c9e014c02683dd09821e1c912887f104e1eac33d87a709ce0f7c2fe915d0fa60f0c0518445254a222c46788a70bc2086c14082410c4e06cc2b985750a962702445c68311132fc40a89297065a250a43ac61529c9217635e94e48f4f4a5c029804d0fa60ef41aa915d122a1e1c1ee84c1082a1e9c42683351196230c42ad53311624cc2426c335119120a619a88ce8feb105424285328f0f26bc3fa916d132a20a425d8786905349a430789df0c3a2354026806d009e01c495288ad05420a0473281811ec51fd6934804d00a6187446a83dd09ce4e7c194895c8fe7014c02786b7090a1fbe20a84668fa7171c1ef47cb82de060479947c981e21efe090937a8f67196c33084668f4f014c02784850d6e119a3ccc16f02d638c23c9c4f720391e1e8a989ec8eef1c744f6477587f64a041ee932526ad1d6e07b93dd021d0f661ec85d885af1a6c16b473f88a236a222ec137022e046c22e938c8e6b08ec445472f803a461a349c01d2949195e2ee85df16fd19261a6838d06b1175601a80d30eb51546040807f0b65153636986df01fd14ce346842e895b0e541ce910e8597399412f8e5a80cb4b9c1398f6700c90b1e18c821d054e06dc34385e510e221bc4348d810f561ed48bf915f047e2f3416382cb061a0e640fe812b11cd0b56338921c85170a941758644849f1a6c9e5421f8f921f2c4088875095a16e438941d3845609d203dc25104ae069c0e54079803a013c9484075803a1a6c16a93ab0cee47ea020c13908aa046a00ec01d0d3601041fb951a80af1cdc37840559c9e09847f3403d8d0a550a00ec54d003a175402b807513d6276c03c895903a6015c03a854d003a276c02a88d1007a22a4140807912b2087c2ea89eb0636180c43887ab104e24ec32489c2807b00f413f94be807b015c03a807912b2153400e89db0baa015c4f585df00aa2344301803d00824e8443888270cad01e602b801d00ea276c2a6807900f6093c454407b8baa015c4f585df00aa23443018bf927ea21c44e188270c4e15cc145407980ae0154468827f050252fc45440778c324faa03ac61900ea137439d872e80eb01d4359853280eb1864a6294c700ee01ec9f5849f008210b2035c16f007f0604795401f8d661cd48e5401d8baa01ac01e803f107e175402a8077003a007c03c807511e2227c4f0831f03c60c1c4928551137606dc08b927a80eb01d42a6c8d700aa0cbc457407580ea1a4c299801680eb00f401f883f00ae22a42ea805713d60c7c02a88d100ee01d400f803f00f201ec0f1892f060e0bac8239075036e075492d854d139d191634392e0812b0254322465fa08a37dc11e90b48caf18a41f385fb0781192634b803f008253d42a785db2885015e19a8056878f1a6c8bd405780aa015c8a988cc812b0afc04a428b807e01048dc424f807a00fc11293fe80af1a4c39f86010c3e1c2c390807700ea00f401f804100f201ec34783bf07ce0a2c260880d0cae) (ReplayFast.packedGroup 6 0x12c002891316ca0edc59c82031bb23d4411d80a4922746d44898b3904063d52489c7bb201d0bc6007862316e646d433b869b08662f345c48b8f001e188c0ff91b50cee2dcc34d8433179a2e240af8b3904062e2c09282b705c20bc43de927302be080c8da866b22ce52445ee8075123215d44894bdd81161dcc05381811b612f368da86770d3610cc0ad815d16720edc75581771d6d2e3e06580d11b62013404d80749717372c7548ea304761ebe055825f0f5d2e260aa83b71d91159e08580af0f02162c2b34b73831609fc1a04b658d36057c1db8432801f003c15b91b50abe19dc5b28ffd1df20354094810b25121e340c88b731ee605b40b490e91cde0f4486d84fb21c92d968da800f16ca2e2409281fd0cee1a6c15b815f08661eec1db8b8b006e2c9c01d82e30efe3f9c843859321152e2e7678f0b1e2613ec0fe8edf1d9e0b8c9db4b89801e056c007815f056e07f40078b890256042c3bf8037236a19dc34d8b6908661eeca2a8f3b1f12164c1db8f8e8f77014c3dd4b89a36a19dc2af8eb316e743245b44b65801e46d433582d100a23d9c8ca85690f77057c3dd815a96a3116c08e47bb8cee1a6c04b8433069e23da007c203001d127634d87a30ac22da2101c051032e064c8da82d1232a19ac33b8f67040615a404482e907424afa0ebc51716d1003e24e827f14c61eec77c907b219e00ec3bc876105ca097c0eb8177001e3ef40aa8dfb047603440c447bb893a09fc53182b70f760b8459347bb893a09fc53182b71dbe3c0c09282e323421eec3b0825f0d22003c0bb8ebb02aa55cc6eb449d893a3acc59cc1350abe045a593c12b27a512760c9855f022e3d647b9849d1efd2c8e76780af1e752b262f6958e958f0e9422a8139093d2ab6382870709cd298e5318aad03fe07c483d4aad94c641a40fa90a294c707cc10081fd20e11c0e9aa864886af04e4174424d840253aa020c2e7040a078c028805f00c2035c06482e100821c0c32e86650e0a320c64c8295049a324c1fd87490d820d5c45588e70de90d5e09c8c7f1936327c16084f9246509360648ca70083010417080c901ae031410281e71e9e566468f824d269a38ac744813905d23142126c04105c2032406b82051e9e566468f824d269a38aa126c041049a032406b820503ce01441ab91b7155a239c978811a86af01041028f4f2b32347c9a680410192035c1ab8e82849b032406b820503ce154c7a795991a3e4cec9a68a631d1d010617080c9019e035c030805f040a3d3cacc8d1f1b7e31746d98ac726760f240208dc71b8a17646e086c509e636c41269232958f032406782e11b66035c6df806100be03145638ac901ee05946da4ac9827237046d88c5d040a079cacc91a71592370c27c824d24661b042f99270849b0adc1618db7049a4a0a564d2f102392b1e10281e71e9e014404488e711560ea42b4865b0cd210c21abc0c901ae0b84715812f040a3d3cacc8d1f06ad2ab60b28e3886af035c06481391d12386464c94b11cfa3a2c1a6946706ae38e421b8de694c71b1406b80c91932018402f94b11cfa3a2c27c90a910121f5c2c885350a6e4c147294a6184d61f3610281e28643537418587810f9a0c8252fc4711135297615987d294b71af42334a2f82f605940bb8e2082fb103c0be816102ce38c2207ca2f02fa103a517ce371e36060c7d448c18246048476041898312029232fc65f145e230252cc3610065015e335866305fa015a2a7c3650a9d293e0648e72935b039461344618af21182349c13b01d61a4a254c41309a212a24d0c2210ceb14b42fa85d885ab19d416a490d97f20b1c4d089ad064e2432163c8711b020b1c97649a197f221c46c092ed0e721cdc059858313420b1a522c04d003909261248a3d834e071a518c0270185287e04d809f04f1285609c820705d2079c7a792390ad109b60d2826d0a8e553c6d54a13a71a4fb24afd2d50412257a505c0b705d6274a0bec16302f9260e04195408d9b1b344c14a07835a079a4fccfbb1d720b0c7d649eb854e0aa457e49e5955a133c55c49e18d561a9c3548b5e9307260c51c49dd81be02224edc9db1ba6034477349db81a603646e649d780ee139a4e4c9b513922fac2688c04939f014410480889393134c5ee45c39bfe170c11b823d1be5170e2e18de493630cb44d849c7866628524e1c081010e0a824dfc6b72b3926ee7db8fcb0c463f4a4dbc2391bf926c64d88b76936b133426584c717c926c61928bbc8f6f17342e387b68ffb0ccc19a8a708d9b1b343fe49ab865e0ca419a8b58933f2aa44cdc3331509265e53889f106322a124c8c18b0a01262e79081691c79261e5ac82a5161d260e19a89f28ffb289c1918a008d9b0cac19389f088870ab40e441eb943e07ac1998a6083d707ac221873b149d110e36681eb0e721ccc52f873714ba19f43fe92df10de205c3fd8a5b08e23a5c49c857314b253dc35c836f0886546452247fd83d61ccc52f84bb130655fc52246cda98e28f20f5c1eb0d76261c69f89f883d707ac51e86cd09c62912366c1eb0d9a137452746cd943e1ac44c389f91a7e188435c8a5d14b211c444d87fd0fee494442c898b2a62296c2ac82df0d99262e2b985792452296a4c3c32f143d260e25d8417148907ae50f81eb10ee29720f5cfe90d82490c4fc885114b2075452d85ab0af2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40e002861f236a0b4433b80138d362da421986e72669001613f82b70506004c14289bb000a040c3118f0d01e604243bf876b11bd040e15b8e111e3203cc084877f0ed61cd488640058506004c13f82851376001408a813b056e038c0c4862303fe3c3487d803701e604243bf879b06ae3e44090810308960834174911d06420bc2225d0fb1e1a1a6cac6866720bd040e0c48623050a0a0c78683571f220484023803721f607fc009827f13760adc895839f02060c86143832086af0adc0c48623050a0a0c786801304fe26ec07981090efe1e6c08a80e3000a013c28c8357041a112c24e4357a1f63c34ac6824f111e417a0c4c11501c60a0c009827f050a26ec002813b056e3c6407981090efe1e6c3ed818906ae44d406c8fa5136608341749125071e3e1c057911703e20eac2b749b3a21a3c6434d958d20ce199e33b823726da1e8c2b7c8c7170d0d5e0c482b705060a1478c801304fe26ec07981090efe1f6c3cd811501c6001409d804f0ade199c4d9820d0ac20d5c1d591251f0e445a4d9d10d1e3256341279067111f0ab411b936d142a2e1a333c38b071e0e5403c88c7224a445c10684552926093c91c456f85060a1489a4189856e0a0c1428f19002609fc4dd80f302121e0c405811501c6001409d8b69085a19dcac6820d031215bc89a9143227e44947d284f7025a0e6c333456f822a14665b4841508364fb20c4c05307420222009c005022a04ec1418155050a146431181ff1e1a381c87d80d1047646dc7c880af03120e2c1c98585011a44740098e9100a6417c06e820d0111146615b8e111e320344886823b01561da43be889902122cec7d2428597e604560ad8283022a466c2b782b7050a14643118f0d2262223c277911d2266522c7c8816907aa3a4228cd13509f6450a142d19b050a188c28c8f0c850b466c28c8f188343281c8ca958c822b056c0af856f000a1bac09f8283012e26cc57086231d922f2c5f58f33024203c401d87790f0a068424f8437022a3ccc3e582e51c8e30347f141a18c463b2401d877f0fb61de43b081ff0d3601cc1c583a507561e8c057900f2016106420d88c9050a19245c781a10aea07647f14beba8aa15ba5e5c005050615bc4d98ae10c4655642848bcb17d606147994beb800a15bc09f92f695c31bac09f8ecf28aa3cec09080f100761de43bf87850fb62b845f5849f086e04540c082e51c9e3f9c606c0db118d2fae1c583a5075640547c3900c95c314240c29030936715bc00286eb027e0a0c15b89b30c462fac612888f15c205ac0008cd71f0a1eec1d2849f08a64bca5afc69b000204fc02881a511921e8c167849f0d7a46524d9c00505060adc8ec8c0d1366146427d816b1f392b862748518936705ac7c7491f847602aa2b7c15f02b6025c5b4841908362e3c4d9862316d21054141800515c24d6421694930ade0adc6198c27123e223c7998fe32032155421f82e516bd223e01b81ff01aa04a4447491f923e44624d9c283183a2da420a9359085a524c00282b715c226cc60f871909fa13e48974c33984e1464799900f237e4064078843f2515309e7648c2582d63aaa60fc51918192e3e0288b8e983b035406c901e981b3b3c0b58eb2980b03c408a4c03872602ba18bc047062d2fce19e800497d747640024bdd9f4a05a474f428984760a225e6c17102d23e825c7c8f700660694ac64b8b82e205a47584b8985fa1d225b9c12d02423cd259bc16f02d6384a509c12302623ab24d9d1a5204e40541c88b228507001413f828308d605743d79167116b0ebc075813b05fa0be499e949d003602248b68153004a0f1c84481c88f5f11ac0ae80eb02764e9c5b4842d0cee106c1d4958d22ce083400d8089004a0724844815288d71a6c00783af076e459c05c84330cee563498c820d004a1582141c00502be039c0eb83af027e2d9433b91670172563498c820d004a02220eec1d7027e0ebc28986eb27622d920ebc15f001f0edc2164005801e188c00281d703ba032c736804d0ee601d20eec283001e188c00281d71dea07fc59c82031eda41e401d80af05ca097c3bc857b0ec20772141c00f0c4600140eb8ef5006e07fc15b8ffb050604a4085877f05e243543dd91b485e3012c61941d785e2075c4d98005001e07fc34d91b50ce219dc59c820308660edc0ae87af08d6032c0688dbb009a0f4c2b3446b8d3646d433b8433076e45cc13f846b009a20641398329064a22d2235c15d0d3646d433b843306c20ab4335867111da159c03a861907960f3c045846b139243346fc8f71047606223d7cef31b9e3b7411d80d10f5d26ce4208b688a3304a408591c70151075e002800f0c46146486e89b31082075a4d9c00f0c46001477a84e9056e3fec14189128a335564274869b0002001400782f10a3214542878d651df64d6487090eb14260e7c7ba80f1087a4a2a489c129166d237e311827f1c0e43ec39a89ba908319dc8da4567855e1a6c2198001076a3b9446a42f1a36a19dc5b24005801e0adc0ff82f10256042c3c087c305ee15e42c18b27236a19dc335855f0c4609fc34d8433000a0a1c2b38b65076e080c8b38361076a52444d988df03d5159e1a08b3904060b84052c2df1ea900160078b7305e246d433b869b08660adc0ff812b02161e043e182f70b161dfc3b59289006e188c2b392371082) (ReplayFast.packedGroup 6 0xce419e803f0d31004e00e80570bf20004002846d00260f9c1d781150316064c0cd81970aba0ba45228089003602e42fd92b902ba0f1421381c32422422484e815310321304abf853f0bbe26c4282881d104e18a4301860103bb0c9454b41c3867245cc8da82d102a619c4aa783cf1019004e00e8013022a4da40cb819b0326015c34d8339067e02e48b991b50abe057433586770de21e8c24f801b11a2054c1b58240822b203c00e405783860be4168403f809a1dcc464401d8026001430f803f049a015c25984a303260134156801d022a057202bc03f049a03743b980c32576015c9d38b690cee106c8da815306ad015e01f824d01ba1dcc06192bb0c3e1dbc0c9804d0026001434d846b02ba31c402b8ef11bee077404487a30836351a0eec19b056e021c0f682f903ba157c360815322da4d4a02bc15d2576066c15b833d00ae157c101946b03da054c2e68fb50d2a1d24360849d006a07747528ee71dde276c7718047073a12f6170886283bb0bdc851909f03ba3d7224ecdcd05ee37a2235c0dd0ee6030c30e819b032601340aa811500ea2fc41748089093a0f6c19e84830cd21cac27342f385c60bca0eec0d303b9093601f8013000a187c235815d049a12cc15684a396d21ebc42042ad8966066c34d82b722ce535c45a91b50abe080c16886710cee0ab45318343086607241b0807111da128c30c83cb079e1d243e986c113923bb417b90a089670ce42b385b6849b00fc2358013000a187c3b7824d16d219dc20a9327236a12cc19e84bd0e6909360ae8013000a515412684b300ae12f47784057832e066c0c9869b067a45cc8da855f0cee1e8c044801b0482054c02b836b26a512ce0028df709660cf41018a62849b004c00282b703da0be425986730a8219cc1268e631cce0774712476f832e066c34d8339067e159c8da82a10cd619dc69f8b690f46090446847358ce63ba47738eeb1c2e0e6c27b876f294d1a6677884bd1bed19ce06380d31cc512f625e87690efa00ec7b445419c2e093601a8045294e1da43be85411d4a3b9c7778ee3024a09322b3c20b04220b422a0c03b021604ac7ae44b38966373225ed4a71cd112ce6dc8df51bda376c06681dc88d700fc0098155022a16dc1ab846b09650d5e19e8339033600149d38b6926b210541ab44b3807e004c08a85b7067a0ce40cd8155000a1a6c25987a3090619a420b8357a64e46242738356896700fc0c980e3022a055400985b706720cf44dd92c3000a022440c833d06720c2c85a403f807e057a251c6770acd0f1e3e58e468507128c25e403f807e045603881150a8100fe01f815e83bb0e7405741c59d5613ec75741039d2205a47c84097825e048c753406b809a036c044403f80261a6c2db82fb007e013406d84b30112459c98c87a3005a105ca1f92bb2a4900fe0ad8097007e040c00985b7038a01ac45440c581923a42035c0130b6e0bf40818005056e0cec0ee83c70e0a18b4141862d018a01ac7208f2b1fda3fc402288c101e20fa43af8fd503ea2d7c7ee4283850602ca316d30d1daa398a141c62d0b1a162c1418913015e3caa316cff112263bba315c579182d0f1e30f82fd29ae1d22035c06b1cc613ec73241c585f60bf40ad8ac725ee522c20a8b6507b903167758ee709f63b0201fc01302b616dc0818005056e13a4aac8491092a4bdc1e382cd038a022406280e501b60a0c489803f1c810f1eac683c70967013408a43c78206125434d958d0cee10cc1db83c7049e55640ad92f7002616dc00284b3089656343dd861f22ba26b2259c509096654922dbc2d1236a0ab48b381c882072da433b81030a830be48da41038026040a141cec102de385a081cb690cee10b40af8103122207160128199a2ce4c62081cb690cee0bec8da40138c3e004c08180b902be066437683b309324b2c168820f0b5e065c4e788c30c2a4e0a0ccc96316d1040e0818012832b06540cc808882071a6c17e914b05a219dc15684330a8e2692009c61f00260a0c081934926821a640e2866b10e914fe496832713d9144e1d9849e831318b42db862a815b177c33e85130c59004e29f8189000a187c17d82830766150433b841b082a563408c849f0336056c0af89ad002602b4087844a8a830a0c9a4869b245914fe30f81028a3313ec85e4513a3d24a9a225ce691fe605a47b441898c3e06221abcfb71ed205e4863418985060ecc34d95850b6a16cc081813f031210cc33b84152b1a127c2a081c10336144a0c4c283076656142d986170b6a000499a853f2b1a146433883571dca0572081c69b236a0b4433b844a800b040c17e81890ce6187c0028103269204fc1d984152426127a374c5df0bc2229a339c0050c3e0a0a0c4c0050206187c5b4934903120b3434741898c3e001434d818908650e161c283528a2719cc334866f0c2e144c464948d1dca0562333d2ad0d064c3a2b7cec91d5605a470c45198cd619c42da85b306ca185c289948d11ed040e081827f0685144e30b94e488974cd421943578cd60eb4a7288f7069e0d948488570864304a45b942f78256525c17b422d845a1762081c0050206187c00940ad810201b405693fd03822322142c0cb1c8d004e374828307664d2409f868f0026105424f8513252d0a0e5b4842d0cee062699a958c822b0abc33b80b111a904262d990390111)) (q (ReplayFast.packedGroup 6 0x98c16541a38b8e54a204bc0970345071645c861b2a7904262fd83c2812b177433f93ad27ad007600e833d298e025200dd49d0035025639b84bd003a04f428b827b26a647cc1d58087267a144c124835d08da0cfc7da86192b5600141ab87730186221c24588c1077a073c13a81d1021202540d841098bb611a41fb81090d4a07141928b0c838b0fdc33e86c710c2216c92887530ab20714529831d141904265788afb15de06e4579409582120fa404a8f4905c241321f4c1e70c46128c18d831f07d228d2084c40d1072042404a83f320ad144e00e851301ba1dcc95c80c28a271cdc25ec619003a145c9a9933d074a0f7a256c623220d128e3c48f5e88373dac1729074881b2dbc5a68a1d121a2dd21fbc61f165e160c59643f3812a3b6c826949920850fa60f38579063605121aec01d057f531c981427d94d60c6c51a424d806623241a942498dce144a00ec01d28aa056a0d8c24903623bf41619050849306c416082bf1dad080e58c948e83cf16246258c36838b0514582914f15fd06fe3428a528363412477a82c5219506be1d9923480bf04fc002805e8347080c75081251d8502b61d985b52076020c056411f979a05cc74d410b9fde061479541098aea160c5c2401d803a057a07ece4f03023cea056c3a51245007600e83f70e761cdc00284e5014b04fc02fc49f0083021c183401d87ee1c9c392873b01fa1cdc382800502b60d5c000834101ca04240428083023e121c02083d107aa50fc5f4825d051a221c1358fb5094e15c44ac929701de46c402f80a5003a309408587810f8605ac7b68f550b9e511200ec3f3035e00741c784ac80bf46b40d140418212047c041808507ee1c9407e815b0e4e1cec39b80b90682039400083570e0a001430f82a1110e01041e4934d1f6a099c12495250f9615c41f9868f0e3e03bc02f8b3702161dfc0d880ad037e071491b40ad82de02b20e2c5850b1615ec61a41b18192063c25180ad9c663a143df8e7e80bf103402f8ea10302385202fc10b049a1e049bd87c31ff251147f0404186ae187c1a080e50542221c13f95ab000a230413e940b0d1e16d40e280410c3e0014a05868f0b6a0fcc460870503ce46348dd8b3702164a243c6819100be02b427d88df040205ac7b640ad8b6e07e4100906080bf042c944877f06ba0fa402f81eb036211a45998b050b160c74056435d8ace13ec29f41b182d61cd202fc58511bd0106a05805f01ae032445a88750ade394c73681b1058a010459341c586ae221c002940b081a187c34785b5235a15041f988c10e0a079c8c691bb08d207141ae87af0b1a3ff21aec75909662c8c3b18ec70b060d720e2c3c700be1a44a4280cd164e0b84710410987ee056c1a080fd06ae000439d87370e0a00142978109009a0f54a1f88d304ba0a34443826b07160ecc24191f31f6a129c0d7916712b203bc1f981a3012e029400e8c2502161d7c3bf81bf20ba3e3c9a590da803b025c0e281bf0d32042c3bc877d0ec24ddc27d90950b6e3e7400e9060838b1d7c93e816b0389029606b80a5031e128c579809520b9068e1f99167035e00142068863103a068c20d84bd0fa5106e431841a903b403c764900b0f7e3cca20dc1a307d62c440898af282131cdc39d83f70682042405c861f1039042630f87370e760fdc297834101ca03f41ab87272b56221c14882e902122304a7b827d03cf079c016841b2afe549246fc16f1d1d14fe3ac80af0a7d20e65b38b7f16f220e45be40a591be02947b648df85c20b9483c4839897624e240ec4e51071004e009881c87ef03f412a8af686af198c1fb423386ae08ca20dc41b082e5492297c3af0a5d23062e683bc90c7187c2d587af037e3ff241cc9c31306127a3eec1771f4d1f4e7fb8ec3072a02ba085c03b02151f2e02387d2884f05c470f41ad835a00ca15ac7cb1c5506be02387dc81fb02e405880010e0a218c39394b10852109c3928679035e20e4119800507761c1433c80fd056918b606a862c916b035c527488f8bbe160c3334863876e531c45c886710c521d606b80c9031e128c7474863816a51c2420c867180103f607e815a90730c3c0ad481d945e38dc0c08f1a8d2b0a14316440d881a1a52085c7350215025e0948096850b036414242f785820bda29bc0390a6e0e64a0c4819869e4e4a15ac7050cf2543c15a85d88fbb012c0248f528fa701240228e228f771ebc7fe81fb1fad16de82581fb21c9068e1f391ad1e7616dc0d147af83f208047ed4541808e15023b7c051040a02220d1cf271e523cc40d18537037a1f741ae47358b9e3cfc1628f6a881b103416082c31fb11a6634c8ef903f63b4234cc1f904023b6a34ac8391d860afc75f4691819a035c70a46739ee605a473745cf85820b0c7a045b79e4e3cb415f8f2e8b0f05ac7134567806e48dc05780451c5d157e1ea90ba8abb1734114822122e915060228e208a7f0114715450581a6031c74844b3806e50e2084c3b30dce04243a444a38c5602ca24ec5cf0e5511ae0148357805a054a156c17b1d3909367988ff71fbe03c417181f32671031606b80c4840704ac09481211e59006e00d815283870e541ac41bf8b1a161c2be8c34822b381ca3e8e90807f01344ee401d83461a42009ca2f02de05ac70f4005800a00740098b69017219dc20a815f02ba56348da8d7d037e) (q (ReplayFast.packedGroup 6 0x2e3e7d381791e5d2e2e0bf81851e352dd641c83211d952dce34880c71ca12d961d3945f139d2d8601b80351ba12d7e0fe81ff219d08ce10681c6813f027c119452d8a5a1a5c07f4b3b967605dc0bd8e2c934305ec0bb8e308b47268411094108b43168c2d08088834f069c96c4b3b9c76060478f46e3808e011471641d18dc6074259bcfcd02ee3e6a597d381062a08c42514b2d875a273a4cbc9971c912ca602480451cb92c9e0b2816f1c791b8e0b286e296470a5485346e382d605cc79046d78dc61b5c33c49e19716386a007cd53001d1f3e4648b610065003e007815a845f08943e7400f801e057c0a681490e122c8c21683b7016a0d9c1dd8361006608bc9c99470815b1d0c05645bf8cfe160c30095330b7e21fc173882727820d022a5c5830a9512f64f084bc9647139c211800f801e26c64d88bbd06662d32531c3b52ae129567c0816b201128265048a55063e4a1a504cb2916060c745044a5594aa0c645dd44b78d0a0a9c25b49b7aa9e0d223c9ca6320a626dc8564279a2723e7c21f912083a33ea40bb8f38801f057c0e8800f0f2507460e884e6845308a430e827892b30ea41e246db95de2562367c6db0d9e19e2588c4170a6507460e884b8949f289c1928a3892b34b0405b492594660c7c58444b192b224920e8c1d70f2612c429981d70f2612c452781d124021d22577c333016d110e1ae84429543454c3a44a6394c637bc11e903c94c708ec11b8de2932f05ac0b78e2c8d3b088c34e88ec92c73e6c172909283bb07744cf494f82d23e720e8c42303a10e8e1d483a306a51b362f3896289f70cb41998b5683a353f420b85eb0e0e4e9c8bb894f159254141fe8361016a293c4769359154206ac2eb943f292618f427d8a6303a2295c47b899689f713ec52b8ae10d9a0c7c3fe4ae1865a0cd45534a598d3e4e8c3644a2f882e10ba3c9c793145d08e611c8fd8949f293c8cc4a15942a2962550c22915410bfe18082fe94c743f480284fd21ed19a633086690ddd28be5178ae109e613d48934a2fa04640ac278901a8f27298c3c944fb945e13e427d90f495c344b427e913694b340bc89c84f3228112e620b87810971293e8b1902909ee40823c9ca590f26409250aca15149d298e27584ef09da406252cc4f909f644a2527d03309f244f2517d00309ee400250ac4eb09de40a2509ce4d03023ce231cc6330c7125661968958941b55748af46398c7217622aacf8b1f4a15547ad4a078bda553440e49eb8bce087425b49e182d605bc71749dd87660ebc3254541875615024edd11328ea44824d9c04d00a60f724d2d121273a425a456c21d1159262e37e86a723ae49324c3c5ed2a250bfe17f808892c7178c0f54959866a2a8a492cbd506522b92491c381006524461708efa921b4754486902109de44ca486c4ed09f640ca47cc5df241d23de1928331133d237e12f82631cbd235646a817702f638d246ace3f03023c92213c34d071a0dda207c7e106ed05f60be840f131605b421346998d32148629095b291833e7c0c08e98916b3514722417d828605f2333c5e30ccd10664f5898686bf10641af48758bc22492431c1ef263d214626e94cc9083048460242d988320b62142c0d50509153e34b854e907304a4509482f8cfe4c4240ec67711a912ae26384aa80c71a0403147d38d7a23e23e1cfb702fe431a3dfc335065a267a3d7c5d107c906a60d482168f133c5c01d8fa28f032fc4273474b873a1642396d4d10a750d3e029803311920d3c219472b8d2e48b2394c5c70b9a09d236ed0311fde188c80e469581ae0324746434984160d222e7c6dd0e9106b60299491070606b2221c60113c2479c314435d8bba17840f543498886073a056c2fd069500766d487290692039400e80ad10a20d74396452182e205b471a43498e5202b400e83490e561cb21a4c01d015a1ca42e7834910a2187c29093630d2a490ca1f435d86ba1cae1db825486bb0d74a384729803a02b41a49581003a0d2439485cf015a490c13d872a8e6b033c0534729803a02b442886190e52210412a4349803a02b492185cf10a20d22395c10f02b10d2630c933d26b60374061802b06911c7e08f94c08d333cf481981831ca118b606880d32179173e056801d10ed15061d783be881b20bc80440ad8b9e00742db8699081a1374043943f09ba138c06d83d1009a1c1430f9297000202b40aa91970a8200141f483408b1328f42ec454185420d142a08b7107d20eaca92846b25ae0724127440d8d32007431685b7003a173ca4585890756103445446998b6e1a6499e815e8d3316dc0af840d07560efa2facbdd20690cde34b85f5066d1a562978bdd0896188c08146918192033c6e44103820640820f1c1ab03c518b61db82552311173e00e8da90b6e173c29f86690cb61e8c20645cf803a46222dbc01d240916362c6831b0e95163651684bb14551626a5482550e5516162fd82568af73e947b486231f2115be31686948acf07cc8404541868e0d1407288f08a7f14fc7d581771e7914fe0b2816b1e490b2e1658ef0881b142c9a942cb9e32188c78641d183a21034165452fa3363fca28bc16b02de38a2289c5ff028912f679b81811c95110e22191b489472964126444388860b42206c26520dd0fce47b91b487d304fc1834087810e4d821aec86704a90926109803e83a3) (ReplayFast.packedGroup 6 0x174c40c94a8803f02d405893c92306096c3a0873b11ba1d140ce801f24260fec260850926b210b41aa836107760b4c04f88670212175c04e409f8c2a469ca72809f029224aa169c65d0cde10ba04ec09d15462b444fd8daf0cce0c7c53e409d8d9a0014a03809d0b9214e44588c4c821304241698ad90b062b6a12dc19d2426460c1fd943f10a2113c2e385d10ba652a430a836706c2146c26084db0336148c23684930b56102c12d90351d3e058c7e9816928f63e9228dc3fb0eea146c2408c6a889f50fc42893c90336460c38e88dd07f650fc62384db09820674909852308da124c205844f0bde2b44002809c8bdf17242f78333152517be5da8aee8b9314945728ae9156e00142c18413152e1e9c541409d8d9a2b5c56881eb15a629e4300809c889f2b545718ae7176a2baa205cabb157e2b045da8ac484b704241698adf15b22b6c2e48aae82132b4c2f78ad0803f484c1fd8109033a4e2c56a8ae304b6007c26e885115ce113ca1f836f077e0d549988823105a316c45c8adc84b70c245708aea833b102c3a385ed0c1e24544e5929301ca096c24a819d2aa90426084921307f6223c429840b159250fc1aa86af2aee136c433832d15ae4f24500831d0c16199a447c109111e0cb44f793c9140127be0a385df043a12dc0028a8290a70c242584109a4260fec30c801f09ba21441ed943f06de04241df840b06aa27bc42983251521214e18e885315a6199c2ba88b915b5214e33e885310e23604928933118b622e456749ef93f607ac4fe85830cce0c6c00289ee911f460c1fd8bf710a2223ca1f831d021227d25fbd183065a2b12447d21323062aec1fd801f10a22b04a1f83bf08160d544478abe8d3b1a745f84945928a464c9404b8b840e51aa4d5cbf709a613545ef41dd935607720e8cb8b03a12f265e4803298c30cd46304c85828612da491d21f110e246c0a4814d12462972641c14318bd320635b88d707e12ea62b98579175118c6089855483a718740e94001800218c20e7c001039d09160008244889300042244beb80022faa36bc0010dad298e0008a628d9f00043674639800218e263fc00127f526de00089b698fb00049c7433780020cda40cc001103108b6000822c84db0004136445d800211722a6c0010a9931ee00094b087b300041ec489f8002227a4a3c001128d31e6000959498ef00047724c758002543a2f8c0010be131ce000919687e300041f84269800209a207fc00101fd1b6600086d8859f00041674c6d80024e32635c001272531a6000934298cf00049a6466d800219b2632c00123c9111e00084468bb300042ec4679800219e2631c34d06ed2f8e5f18c6297ef30442688bf68bd317a43234c6397fa134460a4c6186662a222cdc59b18b71a8462d446188c2051262fc4d311f1317609881271e7927864f08ecc97c7134c5f14c5b8bfe54d23dfc7210f7d313e0ff8ce2971f2e3c0b3816d1e393136a9995ad1565312e34f86c8971705cc5c54b27964e05fc0b981871c6d2c9e5938fa902f6393225bc31b096d2dce26491cc86bf028c5b942f3824a0bca123c68d06bd077e30b81de834f091c0d3481d867a462218bc391062d1d3e157881c835b19ac0d642f383e60bca207c40f0e9d23c607683af11e1312609f8a44988b0c7c0f54a2f88b6046a436c41710da28ba31bd35126aa4d7a318c6310c6d230e1978329169905060a088c2986b33dc05b4643853e174c2e688cd0b42190c1d49178825f04bc61a4c41919210ba0e5c1a304a247740e54c3f95262a1c2388a8a987717a4a304c35824a04cc79a46738ce63ff23eecc350fba3cba61bd109220613dc87d4041810a010261ac16b02ca3c72256c4ad215d30ce243814083ef07f40fb9046915f0944aa38256893b1aec24e88ae839f28f48f081ce895b12b487b45e58b46502a131c2630bc90bc60fa82f0984f0b9483e4a4994920a0456048df91be41cc1328e6897e7173494e4b8589e243025bac391072e44422b3c2010acd106e20d82e105be3d4229bc6b7090a2fca0f2c56303c907ee0fd853696cb105421944538d3e1aac229426384be098a41cc12b16c90f062f683c0864320e41904b65824a3aa20d4d3330351252601988d71291114e3538b848893114c224432186422dd40938ea08aa32d942b18550891f123c85f81f1211d123e0fa81ff20d91236247848d0111309602380451c5108e66f082391fd5098e1318e5892d7083c0e345ef8af2160c56745e5a81239822c4c12d1d5101ee2fd807a848b4f1410785f30b1106de0db85e5048916e6238896a83733a5c0dc885b0b7217ba4c8c46d1321079e2b981e6983f104c26185c0983b1a044b54c178d3e19f439e4c0da2ce4f6494b4c05887e13fa600c24907c11cb62ee872c871300c41c44bf38d1a1bd20f3d16703cd102e20585ed0785090e2f082810436090a4c5c583174d02562c180948b3b149c4c5459ba546536a0f3c1e718750dfe30a837f0b36539a0efc1df0b3a52222e4c4cf17690aee40b86810bba160c15d85c897bb17cc5ee4beb9b5e1a241f84be9a8de18925eec36d17b90b5630882d497bb1a5ca304bcd8b064bb25e5d1031f0210f48854853a55a4a9c2f381ea9087177c33e860114a64aac438886f24a2205c2bc884308761b1a154c6b10552214a4b7c96f21992ef624c849711a5)))) (q (q (ReplayFast.packedGroup 6 0x11a447a891b0c32531c2ec8b15003a08c425481430626198c15987ce85e31cec1298b4505e62c743a08b43095e317a129c2f3163a11a412984bb086a2d0a129c0b30e7648ea0e2c1c522a62d0a0e2c2f106960c745088469038a0ca453f41c58e0a193c110828d07b20714129434b85e62c741a6832d028e2d141a582f3163a02cc25d870b0c3e15943a48869241a508ca638b14869b1cec17842f385e6460c059434b8e72274a179c80d059a23d4274842316160bcc271874885e71ce4178c32d16890b362348434856b0f1c0b582b484ef1efc0ee41619efa0584803424b8cba115c6d441f58d2e00cc1b28c3a83931a3424b87a3085a19a43b68596822b0e4494540c59cf60314728811502aa048e02788d4822b37240628e5105e639c40288e5f009e38d470e82771cae04540e485990496048a0e4c04f1c6a014472f8e1d04ee395c0628e5105e639c40128071056e22643bf876b03ea072411a80ab0497034416641f59c3a013c71a82b711321dfc0288e5f04ee395c1798e710242031472880531d0e11642a38e9f03ea0e4c4a982cc822b37240628e5105e639c412582b7022a08ec166c339015d092e0278e3500a2397c13b8e570496166208ac0531d0e3a040278e351b9222643bc877f0fc21dac08a82cd0c6e3a52166c0531d0e0d341c6804f1c6a0bcc73880511cbe01bc28a837326de0d7c74f4277847a241a125ce81009e38d409080f100a63a1c29a81ef8e060412062c18b018a057a091c0511cbe151c74f81f503dd031606281231cae16640388025038e014472f824b015e07c406a8e1d009e38d40298e8703de1c3c74041ef80a63a1c0278e350a8e300c74f4123809e38d409180531d0e014472f803903de09dc74082cd1c3a0d2c3bf83b70b263a42166c0511cbe013c71a8dc9047a241c70e42779c3a013c71a80530f923a1a062c0531d0e013c71a8e1d04ee1a4406283b70f923a0213bc2b7009e38d470e88990efe1f6c3b59289006e048c0c582f31ce2014c74380511cbe009422c82f11d3e0e2c72b82cd07d61d640f880af08963a041c480511cbe07c405782f31ce2014c743802500e2072498282351b92045413b92710dda3a52225c547260a057a1f5c0531d0e01bc0388ca7071a0e3c1c88e811d223a542a391c918d10e2e15b804f1c6a387444c877f0f3600dc09180531d0e014472f845903de1c5c2c992371b923a441c683b71d010bce028804f1c6a1e9c17983eb071638721f5c3eb1c390bce70e82f307d70b0473d42f3809e38d417983eb0efe112a1f5c0531d0e3a441c78051009e1e9c4408e3508823a7421f8e951cbe07cc09284590b2648dc728850b121e0facabb892085e701440278e3500a63a1c2208e9d087e3a5421b8e5f00de141c69d86c105e61ef4944844b913238721c5cb9d10810d7e21b843f1d2a1bb469d427783da09dc0f88e71015e0ec40768079115109de1c881f308b20d7c7288129006a09dc3ac43898a6a19221a5c2c5113102be1a58ff3071602bc7b481771f6d02be1a58ff307163da40578185218d02be1a58ff307163da41c490bb0896431422e8e69009a03740aa83d11bee42f4316838f1de2048428c937b015e13dc85c81ed218204f4a4d445d86963fcc1c581811ed1112e1a5844b1fe50e261a58ff308960d2c7f9850507aa39a4778834b1fe60e2c7b48121297107961d381e50ac60e22225c38b1ed203c4778438b826a46dc778838b0256112a1c5c38b089742947db90b5026a355408b80f906261a2c22e87c287173bc47db80f3089642f4173849d07160ebc1d890c1206e4dfc21b9302893b3edc24e87790fc2112c85e80eb026a013c04488532172219ca41843708aa225c85d4867885a214e22590bd076e057224ed3291de1112e1a190b518e23edc09a844b1aaa045c98180f901f60c4c3458679093a117422b89b1170a431a345c135022e00b4981830b1de21a6c3459045058a2bb419994c7161d1a2e34d820d281a1a2c18345a384a2068c2d148518272120497b48058762273a2afc78f05da2012225c19b089514661f794f1020914160aa8df688973fcc1a5c18b0696112c7b4816d218e0f4485e855f10a214148628519032247443c8455f871e157a1a5c8530316474c1a5485381ee05947db485181ae0f4485e450582523bc208ac505288e0452416c4f72279208e48d82250172559c98d48198c0615e45f495368c4b21fc43e8827102e18945df86c683c718548fe85d91e9a078a3ffcc39281e1bd23d8c3b32b0a02223d3ce5f05c638d23bacc2908e2274a3abc2eb1edd1be624a849111991abe0028a108cbb31b48644645a3861374305c01d0a3d17be2bc8575178517466f3815a8b931d5c63e454b8a961ec418f831b1455152e5d78a4b06322c7a11fc31f0c8904262f3810927e608fa28dc04f116d14068e1801c89570db437c444f897612aa205d24d228d0eee35b868d082a19e2169c8110eaa1ffca11850102c248c2164c33b067222a212dc68517f20c7c16441098bce4a9a00fc05d033645949e4825b0e821cec3a2819d2426460c00f8ad515862b8c57589ff156a2b9c00288a50a962a0200fd3c904b61d140ce92132306007c55d89f5157e2b040028a75013b2fe494a8bcc803f066ca1f809d003e056a04fc00500c629ca04ec3fb0eea0f848b591ab0ba2) (ReplayFast.packedGroup 6 0x24540108aa100850086021806f00a601440118021009a013c038807320720664399873b0e721cdc62985b3111213940a9849f00262cec19f827904e603f449488cb0646254207ec67d01fa11c44b68971120a0f6445d41998086086412082ab2072009403880730e721cdc3ae85b30331090639c8285207201541f3806f00da014c028804d009e01c462988890c32130463282a10e661cdc1838341031609044ec892111de227418f841a8483009437482dd05da09044ce890f117e206405942ed939a24b4467881913c5090625d824085bb261448488bd10322632120c50310361d4caa1803d0cfa0d2a10cc73b008708645dc804283e326342098972818b044c3ab40438086086402a804d009e03140f882410a0e3e640b490288483010c0f8804d009e1a620f8c04d018a086402a804f0a1e14547cc81832279010e10c805508060864236804f033607c462e804283e3147c02680c500a6013c064901703e1010e4ef8219000a23f4274819b048227a416e846d110a01bc0298043009e01c41a6901724fa0bb418390d8869b277c10c84e9033609044f482dd08da2214021807100e6115c47985530af24d9c2d9903485bb01340628053009e0e446898f8a84830864236805509d2066c02680c500a6013c36087f312f2405c09880c903221e343c7927324ee529c23f890b076e2dd210cc241043109e64d4897508e2278a120d0390e0a01c403982410c32470c48a95ab139a27644ba801d06be09e44e04241a38609044b29039133a1c1403880730c3224544d1835f003a266413cc5af0aea0dc2120d1c3048209e481c896d00a601340388073111224544b085b3086a12ec8a142798d1a1acc12090390e0a01c4039891512e218641af801d0afd090602a8053009a09e4444804f1f3e014c890844107ce10fc27f881b0ea61c6c8fa843700de090469d85b720720134062806d00a201c4039834d05ba26144c0859f13490b7627f881b23ea0b721a6c98905bb05d4a114279886e015403784bb04f234ec2db887709c624544c442798976014c02782dd1f163e6427c8bd108e209e479e42dd89760b74220843f227a40e4382805300a201c4039861909c6261448a887913120d7c2d742dd80a6013c88f84eb09f211c4891901704f3138c4c686b30d1a2074379424180a6013c13c4219935e08644ca871d13da015412082dd0976014c1b689da85bb015410c89950e3a27b412089af0976368c2619141122a0f3c1af89de848326bc25d80532242013c7cf83e7138a1c6c439875504821fcc4bc84c3180909064d7806f00e627a41208979093e126a120c07100e609042da85b10c5e2172120c05300a246144d289d0843301541fe880d00aa0f3c38389df0eee090410c939f069a22b44ae42418bbe00149cf8bf111fa32144ae405585ba090402a804d009e066c454437180a60144027912510f210fc2aa42dd8c3249a2142c7b718e904be27b899680ab26cc029804d00aa1c9c1ef405580aa090207ec9a3133a243c1ec88be81430144026952a80ab015405087410e8e2762050c74500aa112c4d984db00e211742a980fd0e8a01cc30f85b300aa1304926887f104e4944288850909d251642ac8579014252dc0c485dd025e25d423e8968825f0e3c027812f019a0fbc3f6879f097e253c81640a180a601348ae80a1025e09843a088ce825f01340278e33087e3a4a050c74112e901564d9845d01fa1d14260924d10fa205c43f882724a21a9c2a985110a1213a4029805100860134027807100e60dc430f85df0b66136c234867d28b21564a6d8579296e04bc363828522ba02841c888bb110625fc02a40a18cfa205c35385790d8e536c30286fd108610e416e82b9087e028479d44698bbe493443f88271b0218149e48c0d000a228c4de855703890dc64d9837109b624544b84371936613644d9845d01fa1d14260924d10f61d4c0298025009a55dc4e989890cfa104c9e4859d113a0a8c94b8bf9263223ba07ec745136603f426e846881fb1cec4d980fd03e3136c4bc40fd8e8e277c00289b308ba1d1c4f4867d13be15e435085df0bfe2214038855300e616cc288850909d2010c026804f11fa12bc173833b28c6166c9de871901fa15bc0f8837108ea49f2257c4af05d624ca257c04d009e19ca24ec05300a2274430a92cc88bb26cc029804d18a21172234c74113d9117626e89d10666246222bc053009e27444bc841514b5112e3a089e2886b25c42bc8972884717742df43eb8d0a30821eec4810a350f662bc8051009e0754a5d82e11eb1082636b89a6817b0d541f380bc817f4bc41d991fd04121af430a94e5082a555c09c808907b20f7405f86d487b31054aab813925e2121435e861529ca0ecc8fe82090112101c52292ef0f5e1a5c12543c78cde198497891fd0c2a53542f983e50bb209c40f1438b8bde05121c4c2d310e50d7e002956706bd0d96340867f000a2cca1afd167048a1a3a1a6c5fb0bb10bce35882f18976307a166c80d0e0e5054952869d14c5094e501831d15f5071657c81c5064a2c2a0e2c1c5241229fc8f18b71168907161298a11038a208c585425384a6274c0e28b0b08d21ce45a2889f23bd094e30f82f104a60b343a4425384a608d40e28b0b05e62044439920b1686246c1a5c71b17ba2cc2179c2f3163a094c0e28b0b0e12)) (q (ReplayFast.packedGroup 6 0x14941ad412b825634040948cb68257143c6ab812b196d143e19e8d7a8a0b3ae40bb8eb089ff13fc199832f159913fe545833516ed138640b88150d36558433b89768007035c001428583361d141a3834505220a4c182828500e1006600c944089b3134c2668bfe897f08c40a68314895f11b496444a38b3e17a224ed52501fe056a230c5770af22f0220ec6850cfa071400289d28823104454d899b1f6a2aa2208c99b1552027c54c849d003e2a7423886a32b562a9c0dc85730822459c54f44118976130c1c495a2813f027c8a98aa6878f1af42728387017e1b541e3884e813f027c54e84111546177c24e867d082a45b454d84bb0e1a21c4437886924a2205c8a685311552139420e86d50a25107635d84e50daa118204fc49d083a104455191831536134c93a809f153d1076abd8aa88823104454e84db08222a740cd8747245d1046208954b1551104624e867d0d3e107454d84c50c9a10442518a9f095e55b443e44a3894629cc24e841d1536131421b95a310de21a440b914d249a53642b993bb1509128e24e841d153612ec262867d09462a7c8b489f325a221a48a684afaa2a480a251c4c5093a1a7c33e84372b4621bc4348817229a49340a294d923fa15cc36482e712bd1076383841d10f61d4c4068bf1029e128c34d93a70142111a251ca7317f253f44f9441d883a0514266924c893b2a9403b899e8937138c96744938c2a1f62171d0df211e0b8c7cb43f787ee0712246c3e726d111f65f98435244d0f0e1f383c284b30964411434b8d0a1d9a188c4db017f0e1c05f42cd82720d2a0cfc74509261ad4188819f09c106563a381952aa906e625d867d0371006e00d82cc88eb006c3d841c980360722234c01b0df107d600d81f488bb006c5e4445780363202225c01b1245111600d88f08883006c321443580361a4a217c01b1881106e00d848c8817006c4a4440980362ef2201c01b17d50fce00d8b2e87cb006c2d043e380361f3a17fc01b05fd003e00d800e87bb006c50343d980360fca126c01b04990f3e00d84a2832b006c0ca4371803624721a6c01b0ed9067e00d819e8697006c4554075803601d2187c01b0ac10bb600d862685bb006c2d442598036096214cc01b0b290a1600d840884f3006ca3b4241803623b20f8c01b11cd066600d88e082fb006c3444123803616b207ec01b11ad028600d874e8113006c469407380360a62038c01b0f8901be00d87a880ab006c468405380362332028c01b10bd013e00d88c88067006c019404d80360222021c01b0e5d00965c4834080474f7ca36402183023c8200dc02300420cb4021801b120200840918025009a45c4484892d27e21a1496288da8037006c482404386660082012c021009e0084029805100aa01340cc841707fa01bc43f8d81004a1a3417e800508661cac16889b906aa06cc29e402580420154026819900a2014c1fe806f10fe209c5f8815107ce009407e80710bbe010c0a28b07128501c6196894c80df132439095af0815014e029804c80db17745834053a2e20084199892c80a32fc4010801b00a5013600d8021009a014420b917700a70544196893480a3008400d804d12e61a7c8a989750cfa2594390805507ce258426284bb2566455c28181430316139c0be404d80420134059805112fa133c48a8053000a268a029c8e322a626a40108025122a268c03180fd13310146010804f8e42006c406878102a20cb449f404d809a013c026915313c60084354801b00de07c44c6864d0d06122c4de404f80360084390880d0f0205441968950809b008400d806f00aa34ec390805300a201c40398471009a20341e7878102a224548a9928d0e9216d42b6887908890136238802109921aa402a83e7009a13fc10c881b0b7a182430091f5107a22f40508988809b454c02684710042132400d806f00aa34ec390806d00e201cc48a87491312366c5b98bb5079e0d7c4c0404d80aa12ec8a983fd08e20084264801b00de015469d87210e9227646cd8b73176a0f3c1af89c0803701348a98053009e006c01094790cd609044438828809b006c1ee801b101a0134091c0210666243a026c70b00a6013c00d846308da0084390805507ce014402684cd122a47f41f291810bfa048c3538219061e0f8c3f987490a41048e01083351189006e48a82790336454c010872100aa01b40298025009e01c41e782850cc61a6c3d9801b18ca221c0e382a10b9e048c16e81550cbe229a16ec27900aa0f3c036819b0036319403882850cc6221c15080250d36071c8b6812302aa0bb432f88910976224a00dc04f00da01cc8b6806f009a01c400d428580da01cc8b6806f009a013c03882850037006c16e88d4861f268c4c484bb13b10a1613c819b22a60084390830f050a048e0268122861f1c2402a8415085e2d94223830f14c50bb6026804f11810b7613c819b22a60b7213cd15304f2136c48a82dd80421c84142c7f30e9109e6026804f11510906496832712ad05f6026804f02f908668be87228333185402980512599010e19680218042008e1fd80548043010c01187430042008c24e89af033245c44f641998042277c2a9805507ce177c0cc9167138a1a0c58385751092211c40a87530a724ab4ad18355132a5054002939f2509066601089df004a01c403985af000a03f6ab38bdc8047) (q (ReplayFast.packedGroup 6 0xd404785490ef24ca465b408b996e03b46b88d73001a333c02a8ce901ea35b4023812b0a5614a401b810500321e0c04580930fa2323c08c843701c635d4276828281c701146b383ab061e038c28580870f0218840614119801a333c023812b0a5603d401b85290032024c64781050ef21f8429381791aea0f5428d405580aa03b46b880451ace00346678cb701e204f41d58d6d008e04ac295852701a652e40828c8f0ef203749fc8761009a09740f681d90ebe34cc1ce8b2d1aed03b60068ccf01da03c465b40ed9ada02a468080ed19d232dc095815518de35cc069839b09ee1462076c00d02ee333a02ac15518dd01160228557008a14a4292835901da35b41d781191a0204f4075804d03da32dc1cc838d00aa35dc6b487a1086a30bc3cb8d57037a347208cc0ed019e35b2076c0450a5214940e140cf801a333c0b4816d01da323a05dc5290a4e0dd2054c00d02d6333a02ac00d199e149c1cb839507320e346b88d6d1aee35a409e80eb100a10d46178d331aae218c68e40458fbe1e0c0068ccf007632da006ccb7008a31c467480f3001a359c0958527260610dc02a87e3084e35a422a8d7126ba14f202ac00d1ace1d8c1ad40459a0201146b894550e7e33a40b38d74808b011465b800d1ace04ac1cb85210ec61f7c401878308f6523c21b8138808b32dc0068d670a4e01146b8839709e614846ba87d50fbe1f843c1948f26ca33a40778de716a210dc6318d68808b32dc0068d67025614948648da908aa03bc0f78d68801b01146b680a9001a340427e84f51ae21cfc6ba400d80aa33a465b800d1a86316409a930311d200bc016802701f202ec6bb80cf0236355c1ec879b21661dfc08c40bba60610dc09a80a9196e00dc0068d43008a35b406c85290a4e14940ff839d0c4614542c78d71106a13c43f08d7506ee28bc6b440a9808a35b40068d430a4e14940548135260623a407c80bb10421e6c08d8d7703fe0e74311858e8237009c016802f196e31640678d5707b207f40de90b31a3902ee05488e901f2009c016802f260604d402a8ce9196e31643bf80bb1aee033c6ab83d9216604669bc8d1c819f108436b8209049e0b3c35e91a88177201c0549303086e32dc01b800d1a8601146b680d9025607fc1ce851508f635c2054c00d1a8604ac68080bb0f2202a205dc0451ada14a43f380bb1b5210dc22a94c31ad102ee0228d6d1ae20e6c3cd88210fe2015465b800d1a86036462c80bb086e4c9c8b793e31aae0fd40fe8539037a187c6bd8d771a3a1b3c99a40bb9ae232dca2b8ce880ab32dc01b800d1a8601146b680d9025631c48ec94551bce34046ab8d71086e13f40fe839b04262024403879d0fae164c91b81bd0a7235a40248d1d1aee34cc0d2933a808b01146b88c590852092a022c3b7001a350c1d480cf00aa043408c81371aae07f468080d50256011464780bb1ad2012c08d843b01db0f446ba40bb81da0116637800d1a860ea40678055021a046409b8d5703fa340406a812b008a081408e8437023635a41e480ba823714a42938391081d046602691b701ce055a086c037196d01a61e583b5267606ac2ec405583da020c03f80cf1a020ea40068d430a5614a48db8117023633a401380ef086e32dc02a80371aae0d344638d771a660e7c02480691276323c0498548819f0ea40068d43025614ac29481350dca31c407581ed19d24c0c4748437004e03bc65b803700aa355c1a688c71aee34cc1cf804900d2323c065809310c901a629583cd021a35a202accb7004e149c29280551aee083c4028d1d1a660b0c3ca825d04c2030c6474055996e33a429c8837251242aa006c0550752033c6ab80691a0204d437281f103da082c6bb8d1d001a35c429c88370f2e06f465b400d826a31640068119267a1b646bd406980d2062c2e841399bce33a2076c3cd191d01a602a80cf1aae0ea40068d7100d213e46b9400d81da04e416681f10ede07b41058d771a66003468e40cf84221582034c43700d2084c1cf80cf1aed084e095847a819f0b9c65b805518b214ac29283911ad2033c9918d1c819f0f2c2a389b680d311b421b812b24ee1e3c0348061032101a60c580550492033c1db8c6e80ab01540348213086e34046b68d7109fa0e6c06b82499ae23404095927e84270154680811d01ee059467442058146207a034c0551a02144c6ab8d6d025614ac2948139075601a46bb82130492048c64780e5008a31bc01a808d040a04640778019196d081622880bb82e235d2034c13901ae04ac295852904020e740348d1d0416013401f80e5191e31bc022803526e2023428a88eb0a9101a610080390a2a51ec6748cb7017606f202ac5131aae01a46b883ab05da01541028d770ace082c6998d1d1b52003601c85270a4a143c28a800d0fd101a607481350a26355c6b6812b0a56149c1cd83a10ede013469981ed0426082c0248d771a3a14e401c883510261f5c03487610baa03340ec8c6f191e0974a1e43a1873604d42948527075a0e846bb8d690a7220d43f094b506ed15861d480ed00f106f62958525058606f22acc2130245155e6b8853d8a5214944b345398a4e14943628201073e1642290c5290a4a0d6228dc37b1ad1081610280548a2b11546b4804b0256143c1c987ea8a270cec6bd450f8a52149c21b84551ad20e4c1bb435b8a52) (ReplayFast.packedGroup 6 0x1a413b8295011f001405b4069804e0cfc01b8b2b011e0a3403440a984a62bb2047c7bf165501a619684fb142e0c7c57640619e2a0b04873404598e20182013c0e906720cfc0228069011e00040548c7111d2009c07c80c3062641f47df8e710616099420840a9867e0ce40228069011e02a2055ca8315d60c7c500409f8d66027c37940a9984e3dd2047c7cd231e246c91f88f703b901a619f8001052a0ce419f8069236a45cc3358d3f0117001436d4069851a01140348339067e023c162904f01164a0c83e802d05ca23a47ba409f85da1bc2047c33f0672027c7ba82e520fa09ac0c08e70808b01a419c833f05c2023c14680450582027c05491731236487c5b8928302aa271c7a5823d1bbd02a619f8339011e01a402282c1013e0a54170819b015216043108d3f0cd646d40e2832516062c2457f801d232102a60478069008a0b0414a86db000a024a04fcc7126062ce490f858101270ccc1928b0e811f01a404782c10089023e16f82e106720cfc046917312361ff43e6832f15064bec6388f5a811b0c94197841080d301a419c833f05be3bea034c069067e3b82034c33f006e01a46388ebd0616566418a9303065e05ec04f826b1c39022e96a828d281501a619f8eb506720cfc4884067866a0cbc5c9406186260acc474405580aa3df40bb8fc280ab05fc0c28f1c808f06140c38e28808b0cfc000401189062da2001c3b3139d00060018f81000200dc804808b002100de00a910300063e0401b8bcb087e43cc05d80152206000c7c08037087e43cc5e58055000100de00080031f0200dc73d80c702ea033c70040378002018400a910300063e0478280f1006e0554700910901a643ec94583d109d6442a01bc00100c200548818f0500063e047e3817922160f4461b9456800300540008c37006e000c00a91031f02019c879843f1e0a01a420680eb01e20484023875f008a03248774067806e000c0334069806e00548818003072243cc033c3c92a1100de00a9103000200dc88584eb221101161d48044806f000400a8036808b07b4046813b0099000600080152206000c7c08f0501e204846bf928b020a0e6c1cb839f07221de487d90ef221a43cc3c2884100d20b948414001802a440c0018f811e0a03c40238bcb087e43cc0009481011d00060018f811e0a03c409081050f06202c00a9103087e43cc5e584371afe019c23f86c1008a402404990d12a4207f40f990b5210607942a882670001024e0f680a9221a07fc04940a98276000c7c08f0501e204841d383d504f20462022c18b002a440c0018f81087e43cc0548bca802b03fc88580031f02038c07f910b00063e0400a811b01fe442c07690fb00063e0478280f1024235fc9fc81551c021874069810522121dfc27687f10ed602ac1f794e907da08d4022910d000a091432f411b81fe000ca8441199cf652e4700410da87e055a07fc0031f0203fc0bb8fc681ff03fc0aa8e0100063e0478280f1024204143bf87db01da43ec069813d008e52e473d80dd07aa43cc1c78f870ebe43bc0f683ab009903fe0018a5481eb03fc0a940ed80063e0407681811cf503b60018f8107a2061488540e382f23f1a067c1551f8d02a61ea840c802b05b4804401182da442a001c015221602a480481671f8e379c00190fb002a442c0549009019e440c279813101ae10dc3034003800643cc0549009002a442c1e681711cf5000e0549009019e440c0988015221613cc21b839108f6200440187e124e6225c1b990ef0022000c87d9009076e1cd47004003886e033c8818391015240240988015221613cc23d88010fc20de42a9889721de201c3f8836f238235fc06b800307ea07b42be861f221a0eec8ac40cf8152402400a910b02ce51547e340c9820a1de43f08896815331c47e3801502fe442a02ac0cd011d005602a8e7b002a05ec7e34093867242d200acc710029015600a9303002a1144881845b21e60e4421b8c711f8e00dca2b8f04806f0f4461b4015802a379c80480370e7e345c7e3816300a900de00a93e3015243cc1ea80a921e6032488180932012022c22c8036819302a4879948b1f8e40240b180bb87aa39ea054c73f22060e44804804b002a022c9f180379e0a00dc881408da1a207e40464037a01200dc098927d21a2402409881910abe244a046c08d20b1005678284512206116c8798391201204c421b80a908f64a2c40080150a8902a62289103201213e488440938736023e1e490fa811b43446bf81f303fa080484190b504da4432045c0d7019243ec02ac3d11cf501161ce839b221a0bb48814035827e0bfc24f40198be61a5c1b6940322ce56941e283bd01ce0ec42d9804d093210b2006c035196e01146b88055019e34040068c6f02aa0464674400d808a35c465b803500aa003466780f1021a011c095852b0a52149c01d80190ef202343f08c8f079a146a022c035008a323c0068ccf07a206146ba4045812635a40478c6f001a333c65b80f1021a00d40228d67008e14ac2948527011a1d443a687a50fc60dec0458375019e044c6bb80671a02076c09e80eb165a34ca049c035079235d40068ccf006a0f340c18c8e811f01146b383b70069022e1c980ba80ab00d40068ccf087a10fc6ba83c91ad100d601a80a91a0100d60068ccf008e04ac295852900aa33a407a808b18de))))) (q (q (q (ReplayFast.packedGroup 6 0x315215cd15314dd0abe8a98bd28553454c60a42a1a2a6303a14cd153168d0a168a98b168507454c5204279a2a628da13ad15314cd09968a98bc484b73d147a184fd1e4d0826159803283c70cf437587450e6e1b7c383830518f2099400741dda2a62f6c51c825b161d049e0938f7902423bfa093c1270b1103b68a98274815b454c51280ad143a03b43a38a210bbe1cec51381e30e8a288c30081bb041207ac002803712362f72076c0ed144202b40ce8a1c81db02b450e80ed03360fecad340ed81da289c05681dd143903b68a980ed1432288c3518a250cfa177c0568a1d0c02078cad6820903d6066c9df86248413454c5128a230bbe03b450c86a303c656b443e858300c6138450141e381da135450c40ed815a20c450e40ad815a531c07640ad83c6286c056916d1431078e8a98a250976289c10488690e3607ac1968a17015a078c50c4209a2a628941968a17098a12ec90691ef066a050c90f89f083c71c2434b85f30032227c0f140ada2a6289c5128209144209e450d84bb065a209441d8a1714461a0c342860f03d6280c0568061094509e613c8a268413454c5138a252b5e21ec3a982090976286c13cc32d273e285a076d153144a28640768a211f6a286c0dc8077144508268a98a25007a08220dcc4bb099619f435184710712550a076c0ed1f6a286a076ca1901da454c51281b90ae63f3a13aca09098e152a136d141105a44ca116c61b045909a697681a684cf132c2638be084cb137ca7640ed81da288a02cc19b00b109869be82f484af105412b412f856a04bc25e4257902a28320b7c16f1e5a06047214253875a40ea127c35507ce4cc49dc8188849313542698136835b06b42b44245883e00ca0b1c16302b908f601980fd070908d63bd818502e63cf210fc089214d084e38887130ca2194c2dd821f0619082e2d586b91295060e2c181828413001450140238bbe008a102c361006500864d080211c7907fe1d983b10a3905be0b7858683f308441fe83b9017209a415040cd8d2a40740668e4c83c3078401940a38146069a0dbc69f1092211440b914d0d8e13aca9940a3843a0c645e681ef1056050c3d6815d014606da0f7c2a7179a087418c952c83b300140e241cb92de0c2c4fc41a783f22dfc0f781a703962e020d3c1d916f61ce414c81d916f61ce40fc8b7f034e2d3c0f5831d0001069e0ec8b7b0e72183442581a703d6000418f8af483f307642f58b7a83df2dbc0ec819d16f507660ec8b8103de07cea63801c83df07e40ec8b8103e6130439b8b7d0e662dfc33e865703de2dbca6384e316ba2d9c351847109760e2438641f983de2dbc0fc84c709962d9c8b68b5c83f307645c094c703b22e040f9873716fa07bc5b7861f16ba11c445c8b790b5615e489d41f383b22e0428081ef16de07645c0861f247e2de40f98b7d0b5615e489f847123862d720f9c1d900ee2e020f7c1d91702079639d81dd833619120edc48900b107668a98b7f03962dbc0ec8b6709a6001457a81db03d609641968b4e83b718042ef81cb16de0c7c19a81bb151a0a145be41d98396460c5b741cb865a2d3c0e5939f16cd072e25d832d169e0cd45468947243e320c05b41c9870e0c44a8b8463271214720d3c1bd034e2fcc6d741a785561a6c8da958d22b60bec22081a6838705f45b441bd880e10048b981ab85f60be402640ad815a0c048b9413b8276132498940ad85fa02b40d582dd0e861bda056c0eb015906ae1d782ab236a04fcac6820d080e01320d2c2dd0c95064633283bb0d66003a0c1d3b3213105fe0c2818702fe387a0bcc91b039505c6139932504e905b619e800082d3088412b85cb0b45059e112858482c731c40af41578bda0eac1de413b958a130c55b41398e92000209bcbe506662d6a09ac13509a6135451d4135949a134452141318d7e0fc2095c21d063a131c0a3918b089e0c34408865310e61c5208dd18b10d248342274119a56e006207fd2f702ad032e07f80cb0dc103fe73080d11b7902b603080ac81db1d0c03084a481d303c448140e38e020aa2067c0810391031e15783dc806300c424940a98bda0b5204fc0bf27b5023e1a18027068901ce40a82ba80c30a7c14e806100d3125c24c804c80c31d0c03085970a6501863a1829f0086169c24b86690d1a4a7a01bc0a9011d009e19f833900d2009c34d809f00e6064c0cd82d109160d22013c07300d20cfc01b802703360ce406380e30152246c97d8f112506055406784bb00c102a638580a9063e0c6c50b40e3943a0c7c57940cf95e20c7c50d40c780d20cfc063891b25f62e0c0a4814d01930d3c1e740c780e60cfc01b80270e3a023e5128b5706322bea039c069067e00dc013819b06720a3414d85f9016e023c03980bb018e0c6c1948a70818f09fc5a68aed0822180c0638b550d1a027a063c685247e05142ef86fb0d4215e4a5b91eb277a212425d82b908722d2ca868b48811f009c14d808e81772d5c1948a9480d30cfc38e806880c301847069063047a280a034c069017601ce28686630cee064c3d18072817701a405d80cf067e00dc013819b0672031c06440cf867245ca064c02703362bcc57e84cd0ffa0a5490f924f016e050c57884bb11f1031e18f8a1d144e0cd44f8924f143612ec03040bb80d2009c5ca8193066a2a5444380890cc619dc3d14069804e) (ReplayFast.packedGroup 6 0x23a0eec1dd02aa15020eec01d092e274c8f983ab0766066c00a82550cee105c8da916703b909560cd801d23e6125c4e983ab167a10cc34b869b03bb02dc1ab83130e0a30d46398325028a11840ee4219850628a418d8a04824b0d641418319050904862609221139103ae15882ea807b04940908ef6802b066c01e80eb075e0cf40219353238604f401e833d088a03ac1d788c7086a013412a846d00864d4c10c83cd11be0f9c978916d0116068409e803d067a111407583af118e013412a846d008606ac9a9801504320f3446f8ac705fe150c19980aa84ab00541d781ab041a111439481d306e5086621a9185067a03ac1f38277008a4e7c60d88df011615540d082e51065068654b8a8b06222a2426684530c0a12ec10c408b951e0ccc56f403d807a0aac9a983ab067a068404582d3004e192c05280050962095420142ab86060be20d0c077007a007419e923f01160b4c09e80270c9609ec04382e903424c0c5c680b711be2b643188ab0834309ec00e80270c96306c61a408b807a009c19e82d3011648fc69f866b0d664d4c04380a507560684155408b804e0cf401e82d30c960c9c05292bb01150c9e17e833d002a04f401382d3074e09cc39480dd060601340e983ab064e0dca1d6c333006d0e9e10382f9832e01a2155c3272b1900f601e82f9067a0aaa17fc155287e2352155d1c30d3609dc38492c31b5e0aac223844927f2427201ec2f905a60cf4013819705fe081c18183a7238602bc32583ad170e09dc9cf8045007a15ec1728a9714e22a2454583110d3e1a0403943ad816e0ccc57243a7840e237c60d94c704ed0be60cb82f9067a160416980270c960bfc106820706061ca40e9813906e7556c01b833307110bfe20d83e885f304f417c82ff01ba120c02643278aba51aa17fc2f9027a009c1698273032e0ba493281a085a708540cb839684cf078c2a684a684870cf48b94241863a27aa10dcf7d05c243320dac24122ed04261c48327006d034e173808e80cf133460b403da49200e44fe8067149200f419a8a6c807b0dcc30f8bb9015a02cc25d86af083a0a9401e94c705e6053a033c03913fa4e7c1948a34807300e403340a7a87e057a033ca6500ce2ba2048c31f06320dba01cc03906520bfa01cc091298e00e2048c08d16a900e606480390806071201cc0c905fe086c3018281177202cc2f083a70df62fe4342831f27ea21c44398109001a1eac4138039036a171412188750c52024406980a7073a1da43f2874b029e1ab4a8c8267065e249c5b58cc7097611cc16943a7865e0c0217fca93074e104406482ff177202cc30f9519298e2b040a784bb0d621074178c0052a860bc415281c4874f0c94549414f829e2e841928b6287430324201414f829e2fec064801716c6274c00e891b065e2acc90f8887029a052433183e2873f032400b414f86662d8a050cbf1029e02821cdd1d92b22474a1ccc75d0a8605e2175c67705660d4c01942c580023cbc3928185200d0326335865b22b6246c189823102920322147c347214e0b2204ec6850d062c12039c4c509761cf2031d353004e277202ec7450e8e1cec9e4805d17b228e41688bd5161e02749098bc680bb4f243a2874700ba28cc4e982af16122fe418f886f0f6a484c5e0828b16a501769e4874500ba07141b78a3517f221a48a68063175a135c2158ba080c71d1402e81c506de4f2451a8bf910d245340cd88a522ca2e8202ed3c9033601748c1834300c6133c8b2835880c709e41a4953310fe36045e6921304c9017602e93c9033601cc1c9928d101a13041478063188901ce33e85df0d3e180495381bb10e221bc2608827102e2034a779213131501769e4805d0336484c8b28aff145202745cd405d8bbe18040cd88a50826133c43f887d104e017405c8c0d0c02177c0dd869f0dfa0a3c0398c44851f108c582418397b22f540c18b588007000c0c9819708ea0b12001c003051e2ec2001c003158a0cbc5b64003832e064c013888703a6000c90b428f8552066c0cb81931642264c18d813907ca30249568329058e2b141478a4c858b064c21681972b0a048a15bc2a916420c6c18f8bb11046293213ac4c7185507ee5238a51097609d20eecbab176e0abc5198b09178212ec2fb412b897604aa0c8c1fb20c905762ac8b2d04e5031e33586d1032102c62f691b500ea19c406380b10c6631dc0ae4183800a2c3c17582b7054a0b140ee82d10bbe1a9434280b92826559c1aa8182858b1a9417582d1056e0e642368c1d10b61d4c0df8389058a1e1cab38bc687330b442ef86a505d61a14216835506da060e0c18bc6872f0ecc09f804c82f706040bd8f2282c32e3c0b08fc28273454c09c40aba2a602aa05dd153017500de8a9803686cb454c1b24025a2a600921cad1530ee90e4e8a9854a8723454c5f1438fa2a613ea0f3d15303cd0e368a98a0884fb454c13e4389a2a6295a1c3d153122d0e168a9894086f7454c6214379a2a62b0a1bbd15315b90dd68a98a8086e7454c535436fa2a62f5a1add15318510d668a98ba28693454c5864345a2a625521a1d153175d0cfe8a98b3e8673454c6184311a2a62a52187d15317290c368a98bba8603454c5c842ffa2a62b9a176d15318ad0b7e8a98aca85bb454c57542d5a2a62ff2168d15317b50b3e8a98bf4859b454c57142bba2a6)) (q (ReplayFast.packedGroup 6 0x24e0378061019a1a0c292809310de1fec43480970df62edca638b9f082602dc32c8a5f11362c2425789d28127016c03792ad0199022639d800080e3016c04b806f0e224a9c25d809280b702dc192806f15de025c02d84bb00e22f54615825900d229a418f897b168101c602d8071019201bc04b84bb1772100c098407180de025c02d84bb17722eda02dc06f012e12840ab81650e0a022402d862113a610745dc806925722edc0d4807110de21cc34d87fb0eaa02dc52f8b9f0d7604444c8849c80b7055c0b2808900b6059c5cf8077078d059e02d86130d7202dc04b806f08261ac40b380cd00d21bfc15192072b1a4b544a54167822610dc38287370d1a17247cf405b816e1044382814503aa05bc21b811302ce274c35987370d1a172402d8f5a82cf059c037416f816e01bc5cf892f13a6059e44680cc81130e84037807713a619f404b80b70d4a531c04488870546227c2ed870d0b82104c5898823063e28fa044d4c7074201dc4e98bb9016e01bc33e80970262022452f87f900d2208caa4408981122ac20b2caef17aa01bc0b2809195de02420b2cb41063e208c5344157812e128409e803d106226aa09ec09709a2131c5dc94c717cd04c60378b2510460c7c528411f80de2c4c51f82a5047d047637d8bf90cb221a207fc1c31b5d0386930840507fe010c04740dd80de4ab404c40cd80d22f0204cc0691879025e04b8fb50db64e7c04bc0dd13a601bc0668bff0cfa02645ef80b701c2025c43788170b722c6c1d083251755038603780611756032420180e0819b460c5dc80cc81bb03fc9cf80dc821b054425c40ff8db6126c06e40fd870615c207cc4c10279038658d831f1046291a06ec0b7066601dc6084099a2da0264066c0b70666304204cd16d01324cdc55f4099a2da0264a638c1081330cc405b409780de4ab40348c06812701bc2f180691831024695d8ae501130cbc05b406980d21a3c8b3820f06da17cc00c9567252e0f143958615147a19bc6334071924a0c6c18e8a0e80d31a3c0e09167041e0db42f9872b085a19bc0279297078a039c04c8069234e06ba037c06f298e01c203cc88b006501c615d8333249501be925806f06660aec5dc835b059e01c431092bb13a60e5419f8c1d10b2493c3fb8a5f054101c619782cc80df0abc030c325016d014e182833b0422009c1498887011201c403786630cd60ec437740178126005c591829d053e009c030807900a630cc00b8b23004e0a7c14e8061067622a203cc017164610041be957680c30244307806100f2116c32083de812302148db40618c1e01e432083e0802f0a740308091002e0384234829b052a0a7c01383e91b52023c320863d01f2246c9cf812118364a0c3e684e70f96033404b89e1056a05bc38f88b5073a037207cc061053a038414a827681c31ce41f4808e81bb0b0425987bb0402047a00bc29d004e10b49ac8367002e0654007409181220cec0584091853e023c0d58091088a0ea42164091853e023c0d58157053e023c8fc81aa81070244041409b8912136c28f4093804e056a048c0910389020e13e81c4810307c4600405baa722e34435404b8c3e2a82004c0090e0a1c2413b40098012306c06f834102b6012c04d943f02ce038448d805b00fb02b4199832f1401016e2e182331b5e0bf42e983db029200cc22e838306a204c2025c0c915ed0026004943f02b6547c853810f06820d1c04082670092023413b8fe9117230d49118b8d0dba05ac6ee8f5705123d92024cf7d02d6401a004d43f02b6043c32a807d20ee03fa003c0490012203402d80071f5e01240258345126e05947f2819b127a12ec849404b80920c2c83f4009800e002402580831f92043404991d3005a03ec04f940e8127016c0258083000e3f2408694c7037e03040048f0921ae03749c488e901fa03e404f919505ae416c161809281bb012c06e410d8096002498180dd82ca404a041c00901064f8c981811d005a29841a04083879a002402d8007298e47dc8ca8083005a03e4a0782d701ba072c049c09311b10376024804b028a156c4ad4083879a47dc00488e923a6045c04181e904d60d0202dc0070012487c02d80dd146223a202dc007243e0432003c0070012203432a805b07ae03de04d80f7123611746f3405b8012001c1ed861d0eb5001e004880d0caa1c24003805b0092012c1e683d32a3e42141358271242a47646d78f0921ae179482d82c311f60ccc99c41bf916606fc47f832b126106fe45983310646256a0d4c6cd0e19052e95681bf166904f640689b481430054047819b154200ec226860f2479018e5d884bb05a100f626c8275182100ee0cd813d03ba4d4c0cb804d00c6009c00a808f0da21b9c01d89d70f024e7c0a5866d014206a201dc19b027a07749a98015032e01340f686c100c620344e48da9007a3c048668f7d043620e4130803a807b018c0cd81dd26a604f40cb804d101a27240f686c1004e00541418ef71dda3ac401e82e105ea1ef493982551baa0554282428380c6066c0ee9353027a065c026880d139207b43608027002a0bdc7b890a100761dfc3b582551bf205540bb8fba84ab034448f41dd80c6066c00a849703ba2a8404741dd874a0ebc031819b03ba2fc42738bce83bb0ebc1d581550781018e0cd8255092e077439c806284ab066c00a93530e6e) (q (ReplayFast.packedGroup 6 0x139c0c441c3aaa2023c013839b115106ce3fe8afd065e2a0a0c4c799142505965f7815a80db01b4055c0b902be02e401385850446089c055406d9046559c0368b0525720ca453c406daace071403885830bba07b403681b30a76360443092b92792012c0c48a8302ca5384396418981a6312a036c1c52ace01c405c85fb03da0f0c0e285830bba06cc29d881510920b6c396806d031217f4301827f038653fca678a7a83db160c05c825128264a9413f824e82cb180c0b240238bfe15e401141e98cfa1a041a441e1a33e0e0c0f041e78a2e079a023c0471efa060473b41e7a7de3cba0d1c1a304a219d4a124187830a05cc0c38e2083bb0ce426382a882eb3dac7dc81751cd50456263811b0ac903c6078843f09ee04520cec5fb017222bc1e240d5829a0392067c26901590266067921f113e221c25f814901aa02620b8c2210e5205c497440cd819a0fec025403d833a00f2012c61f0049047e30f811e80a3187c0284017802e00f20c1c61f03050756705803c816302c401e41cb8c3e094a0e1c61f041506f60de803c8273187c09c41c18c3e10720dfc61f03cd02a6054803c835f187c2a841ad87ca00f20d4c639007906965e7803c8343261c01e41998c3e26b20cac61f130505f630f89c2820f187c083417993ce00f20b7d44d0079059ea82803c82cb53f401e414b8c3e4d0209ec61f11c904ee30f91bc825320fc01e4121894a00f2084c7430079040631d803c81ab18d401e40cf8c2200f2066c3fd0079031e39c803c8187187c2d540a18e8e00f2045c67d0d0a0712037c4e90a4614bc24a8481015e03541658129011604a4037408b8af64bdc10189ba80df0354080404f873e014200fc06f097e1c24050801f22aa0c4c18a82b30b9a174c0278017130617c408b8012809f0d04aa991d30186004a00fc06f009e007c067404f923612fc0a480a100de005c1a383410e8e013c8ad866307c6246c25f8149006602941b0891b097e0524122404f8142052403785cd0ba608940668017068e1d1c1a0813f123612fc02780330f72127c0fa839f273e0d84126844d027e246c25f804f00661ee424f846d049a031c11e8ac710ae51cc045864709fe0f9c0d08963021212ec19982dc8213318456240c7883e0482050c06f097e246c0cd81970326033c063814902aa00cc05081090276023c48d822f00660b640e680270076120c02685d3123600cc3e9957d042e18ec1b083c08143066c067839f097e065c061891b22b60114331866b242e0d3c01d80a128f104ee013833d002a11f490b915a818f0c4c1598663097e246c1a783f280df12fc48d814b00de02ae34687f5007610ba037d39f00de1d14055891b097e1c24346804f018e19e2055c34104fe01bc3a2813d023e00f403b84bf12361c2433182a30cd619dc07287cd10464a0c4c189c318f20594273813b001213fc2e380810a9e059c0558ac482cf171ca44854f08860f9c8b54165890a055a0a5c06f0e8a01dc25f87090da61bac36f8305067a31e40a5867701ca003c0abc38108cd052e384915b02fa31fa037c08f02960c4c8ec806f032e0a3a037c08f00de010a0a5c08f0cc619ac33b83050e1231e40a5834702ae037c1644157897e030c164414b860a065c00a86ef069a10c209ec4bf002e1d0c1a3808f032e064c1b8801508fa06640d2866922b60e8c072402580a200941a3413b82762b3416f8a8b14ee27dc30089e50bbe1aac1f5413b82760d8c1ae80ab158a0de453a89f515561804a03831f0ecd02ae0558131280e12ec39e8731027902ae16e8a9701562adc0a5940705e504f63558a86823f047c26984c12442318208fc051003e130456684c7101a2b12067c0cf023b1d7441140cf807a001401e80cf023a13040288aa1027a1804a99887d102e023c173811f06ea1a049cf8a5929b6139c2b992f106ed047e260803d019e54cc43e88170d3e1804028867d14b2536c2b9939f09ce047c9788073157904f6028813c823b4884028811c827b02ac09c411f807a0b7c0598ab9159a27dc2ef841d000a1a7c2698601184229da08ec4ff154200f408e811f02630ccc188411f899a299463084bb182d047616e8ac5098e4912088c7090496246c18a915b097e0524335840a819f00e44fe4051819e12fc189803d298e007402840cfa98e246c25f803d003a033a084c36108590396158820881bb104c08e40cf885a052410240cd829a052448d8205085903261848108816f03940fc40998cd606b204bc2111715024e3ae817881231a5c25540898e0a08b2038c67d06c901be04280ce80d31c841244061842a0e5a003c0071651016e013833d015d00f6034805b00e2025c2508061007a04e488287f509cd0186030807101220184044882300dd022657780710a6a0262037c07115de29a45a0805b00021d144e980dd10de1ed40448c3c80d3016c577807101ba21bc3da8061012e01bc25d8c2b01324f240348a6900021d144e9897b1682022614580b680e3018402d8097094201bc5dc807713a619f404484bb074201c40348823016e2c944378c1903f61ed414540898112018402d94c7256a05dc7bd408980c20e8402d806f00ee274c97e8869241a21bc3da80970952531c5898069104602dc505811f17d9018636d805b012e01bc0308093097602245db4093827a024c39d84dd2281) (ReplayFast.packedGroup 6 0x39d202dc6e30c32014412e864f04e605741c685e5220242b40658b61024e1e4c2c58c4e801b001401384e7007218640288aad00be01a4035838d12d600340ba86c300ba0014347805a80d700140ce4069800a139c02880652ad20e32032c1750d8a05ec73c405f804e017c03288c300a5017e002838d001a230c0298a1f02a603d433d805d0a5a016a02ec325174a2e645168b0301ba0c3202dcaf3169a028c0564053811a30fa022c4e700a2079c0028045101e0e32022c03103ae04ba018c01d009e0114018850909cd00c601d8031030e51ec59340319b52011401d801d0062037c0e8810f08120a44025815f092212540354031808a0014027803b003a016c09f86eb009600240e8849108d6050c0af943f01b6231c0b88bdd006201241c48053071d00c60188069026a022c02e84190481016e01d8340808b36a4022803b0469011601d804528f6056a022c04f003a139c283803b011e14fc2488045092a001410f932f00dd0116002932f0089013e027805b081200ec0f1405b803a460c0868276809f00748c1804b00be023a022c5f502060b240fc4043898e00fa020c1b72aea13dc2768bb4807f051c25d811b042500ce19692028063460c1c8402b8d3e11c4ad7887d102e034c36540259f8a05dc7bf401f9f8205dc7bc4013a202437c7cb80e91e1d002600f802b00124b0c18982b3004a005c1a383410212554c8e98c1b0025009600f800922aa4b0c18982b30056013c08a807d03660c7c3ee811723a601e2004c91b003e0024015804f00621d6c27f943f021e547c853811500fe0d1c1a0809300fa059c012804b0366071c375831f04721e4c0b584fd1eed00c600f802b006246dc8ec8341023a065400b4031809e00ac08a891b003e00240f3811d00fa0c7c0d98daf02a207b411881491b5e174c00f8009009e00cc1c083df08ae06f402588a8803f0024015804f007e246c0228115048612fc0d9878b003e04740a8814900fa00cc18f81fb008d007e01584bf06260c5433580e5003e00c4abe401f809e00ac08a803f048606cc8aa807d063e12fc3c5802704c6007a01fc08f004e00ac027804505fe016c00084bf07321e2c03e823b031100260cd803d008200ac0ad80090a3a547c0c3811d01090026020815b0056010c09883410082061c015815b026200f401f891b001251cc0b98185023e3ca412f810a808721440ad403f807a010c020802b009e00fc19e833b023a056c04091d9030d02060ad91830012547c0b98185023e18540e480f71e560a0409a40438336023c08e80a1008200ac1a0819502fa010c04b866b01020c540428130812f028408e802b02fa0654020831322b6020435e92f7026102062e980810ad5010e015834112361f32020c03f0e8a047428480a1033600ac027811500fa010c0d9831f02b60474015804103ce02168ec91b700f306541a04043807e142407f40418056043c07f88a0807f00f408e819b005655440478195042205f40cc803f02c622a2015d24f00f200ac02082910086221c33b866b0cc60cec1498027002e013c0428509242d021602584e708360bbc0a0846680f300ac0208043243e0a3444382b30cd6198c48d833b004e005c0c3814d020e09bc072840b01fa01e404284090de902160208043243e221c0a6891b0566198c027834f0109014e03480530091021600b804b0526251203cc017004e013c03c874503fe04f203cc04b0dce003a015c0410086221c3358663243e0cec00b822b009e1c2403c817f012e012c37a802b14ba05341c080e48057487c1158079110e116c06a802b243e46dc0428291051a4aec44392a10cc6005c1158709280203ac09d861718f6058a04bc041110e1c240bf822b00f2009c90c4053866602b40d3831f08460712021c22b00860e6c04740438082010c0478053004e023c14892bb04561c241f48523038602dc0af404380820a4401392bb009e023c443921f0cd619dc0a8814d01ca010c1f4815709ce08d2021c887243e0534072808f0526091c02140799bce4bfa020c07900824aecaa887450456066c1a0809707d2227c28e83b902bd010603c88870456013c020809906820d1c1cd86eb2616003a04cc887032e064c0e98099009a0dfc611409983a6246c11588870cd6198c0ef87ff022200ea020c88700f2013c02081d30132081c047804b015102660e98193110e4aec02783071846023c02580988083221c159921f029a4aec115804f0e120d041a380970082012c22581d3035207840d240798182487c44382b31236013c0a8814d00f2139a060c887056619dc48d822b0e12554428881d90c3a03041ea803306a631ec0af41d983b20d020fdc88b09cd07761c381dc822b0454187832f05b9078e1a381e3068107e631180ae83b3025c31f41899b9206046ef414f8e76182a098d0a7030d045619a813081673dac0bb8fb88073531c0c4803903ca02cc08a84bb029e177c00281f110d24834ab584a8822b01445d6811506522b0208ad2b90073062402881fb007228d46168147097607e408a403983f60624028803903b222540598b550382053c35884bb05e107662ef8147043a12dc0ec41fb80a22eb41928b6a83f30c7418d86ae831301441b783250601061e0c3818883eb027403941f181161c320bfc6630495041658c8104804305fc01041ed9392)))) (q (q (ReplayFast.packedGroup 6 0xe4c0418095097601c41968015975201041324013800a137c00f846d017a0e4c04180950a621a7c43e8817014e2ea40f486c6801700140018007086e1304025801f0016113489080bd28ea020c04a911310aa0cb4033836d04c9002e0028003000e137c00f8091017a0e4c0418095065a14c4038860100ce2ea41328279109a21fa003c003006201e400d800f273e012c00f800510da19ec05e8083002600ac04a40038016012c0019141000e383c0af8193004e002400080af04aa08ec3b4877d002a4bdc3c44015832601ec025916d000a1054245858d013e030c0df91448017012c0018007096a3f4400581590096450421b8e0f004e002405780d129921d943b88415002a027c88a8019018651d48a2912307160efc70783cd06524c7474e40158096007c20a836d013e030c8a281bf071612ec19680bb00f9002e001804b006244f40048005003e01ec05e801308e2020a001c015101a002400f84cb099a131c02580a30126002c00192f100d215e48a184ed00f6008c00280ec802b007c26684c7009628542368031017e45b4034808f0126002c2bc8939029613bc81a40078096007c00384c7099a005405e808f003e2854016890d22da039c1d781ab0151005600f8007099a131c0048155017a12d4005806f063a0c6c022805700d9001e025801f002a40cc0c6818f011e2854025801f121a012c05a8061228a04fc1db83f9222a0134463820d000e064200ac04b011e05547e88f1701e6007c00a82ad227a09b41e6812d076e448c9bd911480f702e403d82970a864da405580c1011d01ee05c807b018e057c2fd80b9032e01341b483c4818f064c0af407b8172015c03d802702bd015e2fd80b900ae057c0c98197004e01344ac93688017002c0ee40c58016060a060c00b019902f600581388177002ca3f404b8016012a05bc00b01f102ce00584b880c7002c03140a980160ada001c00b0005029e00580c88147002c09b40a1801609da04cc00b149d003e005800e812f002c20c409580160e22049c00b13a9023600589928113002c4c74085801628e2040c00b06f501fe0058bd880fb002c60940798016139a03bc00b16b101be0058bb080db002c590406b80162f92034c00b181501960058b6c80bf002c187405d80160bb202dc00b05a9014e00582d080a3002c15c404f80160aa2024c00b0531011e0058b0e808b002c526403980162f1a01bc00b181100be0028aec805b002c018800e805302d40d54025a2da007200fc009001626c200ec04f1621003600b81208017002c00b80c70241002e0168001001a1394028802d001607cc39d84e3003a01143ee83d107aa129c0778321003e3cbc7548f771ef2035c27e8104803f05ac76290011ffe400c0789004801b002c016800d003e4b4c02481730589007e005802d001a029c45a400d801a007600585d0801b07cc005802d00a21aec006801d06d62fba00ec00b02b5003698b88b508ca058421084a6801700bc272801d00ee138c01c802d02da009c0288005006e00341e883d50052011c02994f7003e129c0aa846b001605a45b084ad16be073401290f922023dfc87880d909ee0c5a012c62303620fda00fc0b3003e1b140124053808e003401783d509ca007403b81cb0859011e30c870506bd00a6017800d07aa0f4401b8005005a01dc272801d09c600e40b68027032e1c149fc943f0f16175c059801f00521b1401281a317ba072c1df400d806e0014017802d00ee000439284e509c605b40cd800c806f00bc2729302805f0afc016804700aa4fe4a6392d3003a4d62016c0051f6a00b4017805300a24f2401b830c80a7014401794c7070a00b401b835906920d0c20980ab2ace00e413284710d4620bc15e8094806f4ae41928329062100be016802f015600e2017c1e5298e00b402880530316009c01780372572559c9b49415082202f45d9402f8d8200dc017805b09764ae4ab39369282a104405e8ba680b7177c0f888730eaa12342814053901e00b201bc31b00d900be26584c7172d00b6a6380510026014c03b808308e200dc02d805d27da00bc01680fb037206d41c9405b80b60176028801300a601dc0418471006e10940b2405380a2014a01bc051003a00dc1c6873b0336053c29183d12a1500de0288013003a01740418737278e00da02ec0510026007402e9191022600da02ec05d003a014400984cb006e044c7ca84e3072612ec7c9405d80a2004c00e805b132e00dc02e8113064a0cec7b08279046e017c1068f4480bf014400984cb00b6007438291911f2a0cec39383d11ec2073c11b825a80bb0144009801d011e1cdc0418325018a0d2202dc051002600740cd838d00ba1cdc19e805b01060d242389303018a00da02ec05103360e34009801d260600dc089919100ee020a02dc051064a00da009c0130249014e0f2838c8027086418f831d15fd00360068027032e064c27380390c32014455684c10062309402e847908ee004c12e845f04e602242f2805300ca20140d7915c80a705540a980cb16c203bc00581f70ebe3b4c671401380620174238808d01762d2401f8b5a801b009c2738051006200342358b3b118608a4029400d800a009c0cb819309ce00e430c8051155a00c40068b3b02aa10b402d805d071a0cdc035825125aa5014247862b05c6004a02ecf790302) (ReplayFast.packedGroup 5 0x2400080030212005c00292b902f202e41118129034205bca8b91a8800b001c0028065064a01ba002c00b003e131c006803f000a0252006c0010016007c25d8003021201fc03b80850cfa179c386886f0f6a00340028039012a0a2c0234007800e00160008003000a0cf4058400780364ae4001800d00020024003801f099a000c08486cd002212ec19681f110e221a41998d81229a2bb401994f3019d0046199832d16950036000809122ce0db4243810125ba06b2002c001082a000c05880110052057a001c00d0003001400a8001000600940274003800200540248003003202ac02840198002005400c800900a5006600c8015000200ac02d84130d0e149400e80e300bd007618c821d054e1f1a00cc001002a008c0404001801201ec00a8005012a000c00c801d00021d14016401da2da000c24286b7004e1fbc4df83d50039009e004801902c9007603d8009002a001404a801902ca079a00cc019001201ec00a8005012a066c00f816d032e064c001868d0a6e121420a857308620d5409186670b4a07ac01c812b22da00da00cc00900f6005400280950336007c0b68027000600ec00e80b700f242c486690ff0032018c882401983fa04cc0cd801f00f6005400186c100860c940358045011a022423782870f81005603d80250056001c2ef8019002a1804004832d172e00141c9834b1601006e19a801a804b0094001402b8fea000a00ac009002a0e3a00cc003003e066c3a2809b00061d1401880e0802b0cd400a86a70012000c0028019005e00c4020801f023200aa020c059000500be00c80150d4e00140048003004600ac00f819b03b5006600a86a7000a00242508019004600ac26d801e80570cb40fa401980f2066c00c40238232000a00cc003006201e43a283fb0a45005600a86ab065a002400181450032007c0398119000a027200cc19f0005005600d800300124ae4056832d028a00bc0cf92b70d1a1a145fc801f034e4fc443782571691000e00c92b9000a008c0098003002a00ac020887b0ea6294c00483ac808300241999533065a134c8c18b4a8057002400a832d06662d52011c1c10025006600c801500370024196841080330cd400ac005002a4ae400480970006004c045809514a621a48bf8099018a0c9410e92e32306019200ac009018a0c240504013800e002e0048053064a017a003c009071d000e03d80090006001c26f84c1003e002c009809100320054031801b00fa12ec02e401b800a01c400d84bb14a602340368045058e00da00dc04901020144027814703dd005600c835d065a00545d684bb06dd005630080710376005200cc35d000a)) (q (ReplayFast.packedGroup 2 0x2cc000801700160d02003c00900f6001a006c33d014a003a003c001002e001c1a080052606003400f80b7002612d40108055166e1dcc25d8075072500360008017000e0d04000800b82aa059a003c001000a000c084833d0016001c13d8087027e312417481a480174f8c0c3400780060cf40078005a2da) (q (ReplayFast.packedGroup 1 0xf400280070012000c01d93a700f1000e00080170682000417d800500060424007827b006a34ec1d581d480130004002800302120034003800500f2) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33751 : (runProg 6 (evenMask 217) (s33751,get4 s33751 0) p33751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h64 h74 h78 h91 h94 h96 h102 h103 h106
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u106 (R u102 (R u78 Z2392 78) 102) 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u101 := (R u117 (R u103 (R u102 Z1900 102) 103) 117)
  have good : Claims4 f s33751 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,(R Z7447 u94 94),(R u1 Z4 1)⟩,⟨(R u4 Z990 4),Z5072,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2062 103),Z5820,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2808 53),(R (R Z6847 u64 64) u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z170 68),(R Z3914 u91 91),(R Z7595 u94 94),(R u68 Z170 68)⟩,⟨Z1186,Z5206,Z1186,Z1186⟩,⟨(R u106 Z2269 106),Z6034,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z2950 57),(R Z7015 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4316 u91 91),(R Z7761 u94 94),(R Z436 u74 74)⟩,⟨Z1436,Z5332,Z1436,Z1436⟩,⟨(R Z2477 u64 64),(R Z6309 u94 94),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7134 u74 74) u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u31 (R u15 Z722 15) 31),Z4628,(R u31 (R u15 Z722 15) 31),(R u31 (R u15 Z722 15) 31)⟩,⟨(R u103 Z1802 103),(R Z5498 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2675,(R Z6628 u64 64),Z2675,Z2675⟩,⟨Z3418,(R (R Z7256 u64 64) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3763,(R Z7478 u64 64),(R u65 Z24 65)⟩,⟨(R u117 Z1053 117),(R Z5098 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2125 121),Z5844,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2869,Z6902,Z2869,Z2869⟩⟩,⟨⟨(R Z225 u101 101),Z4179,Z7640,(R Z225 u101 101)⟩,⟨Z1231,Z5230,Z1231,Z1231⟩,⟨Z2295,Z6090,Z2295,Z2295⟩,⟨(R u57 Z3001 57),(R Z7038 u74 74),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4356 u91 91),(R (R Z7829 u64 64) u110 110),(R u4 Z548 4)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5396,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2504 u110 110),Z6374,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3211,Z7185,Z3211,Z3211⟩⟩,⟨⟨Z811,Z4659,Z811,Z811⟩,⟨(R u68 Z1848 68),Z5556,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2704,(R (R Z6698 u64 64) u110 110),Z2704,Z2704⟩,⟨Z3500,Z7290,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3806,Z7509,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1099,Z5163,Z1099,Z1099⟩,⟨Z2207,Z5861,Z2207,Z2207⟩,⟨Z2905,Z6934,Z2905,Z2905⟩⟩,⟨⟨(R u103 Z323 103),Z4230,(R Z7681 u64 64),(R u103 Z323 103)⟩,⟨Z1300,Z5289,Z1300,Z1300⟩,⟨Z2401,(R Z6158 u74 74),Z2401,Z2401⟩,⟨Z3052,(R Z7070 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R Z595 u74 74),Z4398,(R (R Z7850 u64 64) u110 110),(R Z595 u74 74)⟩,⟨(R u96 (R (R Z1653 u94 94) u95 95) 96),Z5414,(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u96 (R (R Z1653 u94 94) u95 95) 96)⟩,⟨Z2599,Z6450,Z2599,Z2599⟩,⟨(R u96 Z3306 96),(R Z7205 u94 94),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z899,Z4688,Z899,Z899⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5573,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u53 Z2731 53),Z6726,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3585,(R Z7357 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3862,(R Z7562 u110 110),(R u4 Z154 4)⟩,⟨Z1135,Z5182,Z1135,Z1135⟩,⟨Z2236,Z5962,Z2236,Z2236⟩,⟨(R u121 Z2933 121),(R Z6972 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4286,(R Z7726 u64 64),(R u68 Z367 68)⟩,⟨(R u31 Z1347 31),Z5307,(R u31 Z1347 31),(R u31 Z1347 31)⟩,⟨Z2439,(R Z6230 u64 64),Z2439,Z2439⟩,⟨Z3092,(R (R Z7106 u64 64) u74 74),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z706 15),Z4592,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5477 u91 91),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2648,Z6526,Z2648,Z2648⟩,⟨Z3357,Z7233,Z3357,Z3357⟩⟩,⟨⟨Z956,Z4722,Z956,Z956⟩,⟨(R u103 (R Z2027 u101 101) 103),Z5793,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u53 Z2757 53),(R Z6783 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3642,Z7416,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3730,(R (R Z7452 u64 64) u94 94),(R u1 Z10 1)⟩,⟨(R u68 Z1006 68),Z5081,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u102 Z2067 102),Z5827,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u53 Z2821 53),(R Z6877 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z174 68),Z4126,(R Z7617 u64 64),(R u68 Z174 68)⟩,⟨(R Z1203 u32 32),(R Z5214 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2274,Z6050,Z2274,Z2274⟩,⟨(R u121 Z2973 121),Z7022,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4340 u91 91),(R (R (R Z7765 u64 64) u94 94) u110 110),(R (R Z465 u14 14) u42 42)⟩,⟨Z1447,Z5336,Z1447,Z1447⟩,⟨Z2486,Z6330,Z2486,Z2486⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7155 u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z727 15),Z4636,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1815,(R Z5502 u91 91),Z1815,Z1815⟩,⟨Z2680,Z6646,Z2680,Z2680⟩,⟨Z3427,Z7276,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R Z7482 u64 64),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),Z5106,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u106 Z2176 106),Z5848,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2883 u64 64),(R Z6907 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z4186,(R Z7645 u94 94),(R (R Z253 u14 14) u38 38)⟩,⟨(R u57 Z1248 57),Z5234,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2318,(R Z6102 u74 74),Z2318,Z2318⟩,⟨(R u57 Z3011 57),(R (R Z7043 u74 74) u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4360 u91 91),Z7834,(R u4 Z557 4)⟩,⟨(R u31 (R u15 Z1567 15) 31),Z5401,(R u31 (R u15 Z1567 15) 31),(R u31 (R u15 Z1567 15) 31)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6394,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3258,Z7189,Z3258,Z3258⟩⟩,⟨⟨(R u65 Z845 65),Z4668,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1857 68),Z5561,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2710,(R Z6708 u64 64),Z2710,Z2710⟩,⟨Z3527,Z7304,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3828,Z7516,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,Z5169,Z1108,Z1108⟩,⟨Z2217,Z5865,Z2217,Z2217⟩,⟨Z2909,Z6941,Z2909,Z2909⟩⟩,⟨⟨(R u4 Z339 4),Z4240,(R Z7687 u64 64),(R u4 Z339 4)⟩,⟨Z1311,Z5295,Z1311,Z1311⟩,⟨Z2407,Z6174,Z2407,Z2407⟩,⟨(R Z3074 u64 64),(R Z7076 u74 74),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4403,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 (R Z1657 u95 95) 96),(R Z5422 u91 91),(R u96 (R Z1657 u95 95) 96),(R u96 (R Z1657 u95 95) 96)⟩,⟨Z2607,Z6466,Z2607,Z2607⟩,⟨Z3311,Z7213,Z3311,Z3311⟩⟩,⟨⟨Z913,Z4698,Z913,Z913⟩,⟨(R u103 Z2008 103),Z5577,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2738 117),(R Z6730 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3595,Z7380,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3873,Z7567,(R u4 Z158 4)⟩,⟨Z1158,Z5189,Z1158,Z1158⟩,⟨Z2240,Z5978,Z2240,Z2240⟩,⟨(R u121 Z2937 121),(R Z6981 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4292,Z7730,(R u68 Z377 68)⟩,⟨Z1396,Z5311,Z1396,Z1396⟩,⟨Z2454,(R Z6253 u94 94),Z2454,Z2454⟩,⟨Z3096,(R Z7113 u74 74),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z710 15),Z4600,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u102 Z1750 102),(R Z5484 u91 91),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2660,(R Z6541 u94 94),Z2660,Z2660⟩,⟨Z3375,(R Z7237 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z968 u91 91),Z4728,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2047,Z5799,Z2047,Z2047⟩,⟨(R u117 Z2780 117),Z6818,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3649,(R Z7422 u64 64),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R Z7470 u110 110),(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),Z5085,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2083,Z5834,Z2083,Z2083⟩,⟨(R u117 Z2836 117),(R Z6883 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z182 1),Z4160,(R Z7626 u64 64),(R u1 Z182 1)⟩,⟨(R u96 Z1213 96),(R Z5218 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2279 106),(R Z6062 u94 94),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z2977 121),(R Z7026 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4346 u91 91),(R Z7802 u64 64),(R u15 Z506 15)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5383,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2490,(R Z6346 u64 64),Z2490,Z2490⟩,⟨(R Z3181 u64 64),(R (R Z7167 u74 74) u110 110),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4646,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1827 4),(R Z5506 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2690,Z6662,Z2690,Z2690⟩,⟨Z3472,(R Z7282 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,Z7486,(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),Z5110,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z5852,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨Z2892,Z6914,Z2892,Z2892⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R Z4194 u91 91),(R Z7649 u94 94),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u121 Z1279 121),Z5281,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,(R Z6118 u74 74),Z2334,Z2334⟩,⟨(R u57 Z3015 57),(R Z7050 u74 74),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4367 u91 91),(R (R Z7839 u64 64) u110 110),(R u4 Z564 4)⟩,⟨(R u31 Z1571 31),Z5405,(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6406,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3263 u95 95),Z7194,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z859,Z4674,Z859,Z859⟩,⟨(R u68 Z1863 68),Z5565,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2716,(R Z6713 u74 74),Z2716,Z2716⟩,⟨Z3547,(R Z7331 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3835,(R Z7525 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1123 u94 94),Z5174,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2222,Z5869,Z2222,Z2222⟩,⟨(R u57 Z2917 57),(R Z6945 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4250,(R (R Z7696 u64 64) u94 94),(R u4 Z346 4)⟩,⟨(R (R Z1335 u74 74) u94 94),Z5299,(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R u15 Z2414 15),(R Z6194 u94 94),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3084,(R Z7084 u74 74),Z3084,Z3084⟩⟩,⟨⟨(R u78 Z635 78),Z4412,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1700 65),(R Z5426 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z6486,Z2611,Z2611⟩,⟨Z3325,(R Z7217 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z917,Z4708,Z917,Z917⟩,⟨(R u103 Z2012 103),Z5581,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2743 117),(R (R Z6738 u74 74) u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3613,(R Z7396 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3877,Z7576,(R u68 Z162 68)⟩,⟨Z1167,(R Z5193 u91 91),Z1167,Z1167⟩,⟨Z2248,(R Z5990 u94 94),Z2248,Z2248⟩,⟨(R u121 Z2941 121),(R Z6991 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4302,(R Z7752 u94 94),(R u1 Z389 1)⟩,⟨(R Z1415 u32 32),(R Z5319 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2459,Z6282,Z2459,Z2459⟩,⟨Z3100,(R (R Z7117 u64 64) u74 74),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z714 15),Z4608,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1773,(R Z5490 u91 91),Z1773,Z1773⟩,⟨Z2665,(R Z6549 u94 94),Z2665,Z2665⟩,⟨Z3382,Z7245,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z976 4),(R Z5058 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2053 u38 38) u39 39),Z5809,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u117 Z2784 117),(R Z6825 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3692,Z7432,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,Z7474,(R u1 Z18 1)⟩,⟨Z1023,(R Z5093 u91 91),Z1023,Z1023⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5839,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6895 u74 74),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4171,(R Z7631 u64 64),(R u65 Z207 65)⟩,⟨(R u96 Z1222 96),Z5226,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2284 106),Z6080,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z2981 121),(R (R Z7033 u64 64) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4352 u91 91),Z7818,(R Z543 u91 91)⟩,⟨Z1505,Z5392,Z1505,Z1505⟩,⟨Z2500,Z6354,Z2500,Z2500⟩,⟨(R Z3206 u94 94),(R (R Z7172 u64 64) u74 74),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u78 Z799 78),Z4652,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1834 4),Z5552,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2697,(R Z6686 u64 64),Z2697,Z2697⟩,⟨Z3491,(R Z7286 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3795,(R Z7500 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,Z5114,Z1088,Z1088⟩,⟨Z2191,Z5856,Z2191,Z2191⟩,⟨Z2899,Z6926,Z2899,Z2899⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z4199,(R Z7666 u64 64),(R u102 (R u78 Z274 78) 102)⟩,⟨Z1289,Z5285,Z1289,Z1289⟩,⟨(R Z2347 u101 101),(R (R Z6130 u74 74) u94 94),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨(R u121 Z3036 121),(R Z7065 u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4392,(R (R Z7845 u64 64) u110 110),(R u68 Z581 68)⟩,⟨(R u96 Z1649 96),Z5409,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2581,(R Z6434 u110 110),Z2581,Z2581⟩,⟨(R u96 Z3299 96),Z7199,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z885,Z4680,Z885,Z885⟩,⟨(R u102 Z1966 102),Z5569,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2724 53),Z6719,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3570,(R Z7343 u94 94),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3858,(R (R Z7530 u64 64) u94 94),(R u4 Z145 4)⟩,⟨(R Z1127 u94 94),Z5178,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2230,(R Z5914 u94 94),Z2230,Z2230⟩,⟨(R u57 Z2929 57),(R Z6961 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4255 u91 91),(R Z7717 u64 64),(R u4 Z353 4)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5303,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u103 Z2429 103),(R Z6218 u110 110),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3088,(R Z7092 u74 74),Z3088,Z3088⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z4418,(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R Z1736 u42 42),(R Z5430 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2635,(R Z6494 u94 94),Z2635,Z2635⟩,⟨Z3351,Z7225,Z3351,Z3351⟩⟩,⟨⟨Z940,Z4716,Z940,Z940⟩,⟨(R u103 Z2023 103),Z5585,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 (R Z2752 u101 101) 117),Z6751,(R u117 (R Z2752 u101 101) 117),(R u117 (R Z2752 u101 101) 117)⟩,⟨Z3635,(R Z7401 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3881,Z7582,(R u68 Z166 68)⟩,⟨(R Z1179 u95 95),Z5202,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2261,Z6022,Z2261,Z2261⟩,⟨(R u121 Z2945 121),(R Z6999 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4310,(R Z7757 u94 94),(R u65 Z427 65)⟩,⟨(R u96 Z1431 96),(R Z5324 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2467,Z6294,Z2467,Z2467⟩,⟨Z3104,(R Z7126 u74 74),Z3104,Z3104⟩⟩,⟨⟨(R u15 Z718 15),Z4620,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z1790 u39 39),(R Z5494 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2671,(R Z6562 u94 94),Z2671,Z2671⟩,⟨Z3412,(R Z7252 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z984 4),Z5067,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 (R u102 Z2057 102) 103),Z5814,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u117 Z2788 117),Z6836,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3718,Z7437,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3726,(R Z7448 u94 94),(R u1 Z7 1)⟩,⟨(R u68 Z999 68),(R Z5073 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2064 103),Z5821,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2810 53),Z6860,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3938,(R (R Z7596 u64 64) u94 94),(R u68 Z171 68)⟩,⟨Z1189,Z5207,Z1189,Z1189⟩,⟨(R u106 Z2270 106),Z6036,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z2951 57),Z7016,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4334 u91 91),(R (R Z7762 u64 64) u94 94),(R Z461 u14 14)⟩,⟨(R u96 Z1438 96),Z5333,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2478 u64 64),(R Z6310 u94 94),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7135 u74 74) u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4630,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u103 Z1803 103),(R Z5499 u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2677,Z6630,Z2677,Z2677⟩,⟨Z3420,Z7269,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3775,(R Z7479 u110 110),(R u65 Z25 65)⟩,⟨(R u117 Z1056 117),(R Z5099 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2126 121),Z5845,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2878,Z6904,Z2878,Z2878⟩⟩,⟨⟨Z228,Z4180,Z7641,Z228⟩,⟨Z1235,Z5231,Z1235,Z1235⟩,⟨Z2299,Z6094,Z2299,Z2299⟩,⟨(R u57 Z3002 57),(R Z7040 u74 74),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4357 u91 91),(R Z7831 u64 64),(R u4 Z551 4)⟩,⟨(R u31 Z1564 31),Z5398,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R Z2506 u110 110),Z6378,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨(R Z3232 u64 64),Z7186,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4660,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1851 68),Z5557,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2705,(R (R Z6700 u64 64) u110 110),Z2705,Z2705⟩,⟨Z3501,(R Z7291 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z7510,Z88⟩,⟨Z1100,Z5164,Z1100,Z1100⟩,⟨Z2210,Z5862,Z2210,Z2210⟩,⟨Z2906,Z6935,Z2906,Z2906⟩⟩,⟨⟨(R Z328 u79 79),Z4232,(R Z7682 u110 110),(R Z328 u79 79)⟩,⟨Z1302,Z5290,Z1302,Z1302⟩,⟨Z2402,(R Z6162 u74 74),Z2402,Z2402⟩,⟨Z3068,(R Z7071 u74 74),Z3068,Z3068⟩⟩,⟨⟨Z599,Z4400,(R (R Z7851 u64 64) u110 110),Z599⟩,⟨(R u96 (R (R Z1654 u94 94) u95 95) 96),Z5415,(R u96 (R (R Z1654 u94 94) u95 95) 96),(R u96 (R (R Z1654 u94 94) u95 95) 96)⟩,⟨Z2600,(R Z6453 u94 94),Z2600,Z2600⟩,⟨(R u96 Z3308 96),Z7209,(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨Z901,Z4690,Z901,Z901⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),Z5574,(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨(R u53 Z2735 53),(R Z6727 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3586,(R Z7359 u94 94),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3863,(R (R Z7563 u64 64) u110 110),(R u4 Z155 4)⟩,⟨(R u31 Z1137 31),Z5183,(R u31 Z1137 31),(R u31 Z1137 31)⟩,⟨Z2237,Z5966,Z2237,Z2237⟩,⟨(R u121 Z2934 121),Z6976,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4288,(R Z7727 u110 110),(R u68 Z371 68)⟩,⟨Z1349,Z5308,Z1349,Z1349⟩,⟨(R u103 Z2441 103),(R Z6232 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3093,(R Z7107 u74 74),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z707 15),Z4594,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u102 Z1744 102),(R Z5478 u91 91),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2649,(R Z6530 u64 64),Z2649,Z2649⟩,⟨Z3359,(R Z7234 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R Z964 u91 91),Z4724,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u103 Z2028 103),Z5794,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2758 53),Z6801,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3644,Z7417,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3732,Z7462,(R u1 Z11 1)⟩,⟨(R u68 Z1008 68),Z5082,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u102 Z2070 102),Z5831,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u117 Z2833 117),(R Z6878 u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z175,Z4127,Z7621,Z175⟩,⟨(R Z1207 u32 32),(R Z5215 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2275,Z6054,Z2275,Z2275⟩,⟨(R u121 Z2974 121),(R Z7023 u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4342 u91 91),(R (R Z7767 u64 64) u94 94),(R (R Z466 u14 14) u42 42)⟩,⟨(R u31 Z1450 31),Z5337,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2487,(R Z6334 u110 110),Z2487,Z2487⟩,⟨Z3158,(R Z7161 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z758,Z4638,Z758,Z758⟩,⟨Z1818,(R Z5503 u91 91),Z1818,Z1818⟩,⟨Z2683,(R Z6650 u64 64),Z2683,Z2683⟩,⟨Z3460,(R Z7277 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3783,(R Z7483 u110 110),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),Z5107,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R u106 Z2183 106) u110 110),Z5849,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z2884 u64 64),Z6911,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z4187,(R Z7646 u94 94),(R (R Z254 u14 14) u38 38)⟩,⟨(R u121 Z1268 121),Z5277,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2319,(R Z6106 u74 74),Z2319,Z2319⟩,⟨(R u57 Z3012 57),(R Z7047 u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4362 u91 91),(R Z7836 u64 64),(R u4 Z560 4)⟩,⟨(R u31 Z1568 31),Z5402,(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6398 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3259 u95 95),Z7190,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u65 Z849 65),Z4670,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1859 68),Z5562,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2713,(R Z6709 u64 64),Z2713,Z2713⟩,⟨Z3531,(R Z7306 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3829,(R Z7518 u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1114,Z5170,Z1114,Z1114⟩,⟨Z2219,Z5866,Z2219,Z2219⟩,⟨Z2910,(R Z6942 u110 110),Z2910,Z2910⟩⟩,⟨⟨(R u4 Z340 4),Z4244,(R Z7691 u94 94),(R u4 Z340 4)⟩,⟨Z1313,Z5296,Z1313,Z1313⟩,⟨(R u15 Z2408 15),Z6186,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3075 u64 64),(R Z7077 u74 74),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4404,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z5423 u91 91),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2608,Z6470,Z2608,Z2608⟩,⟨Z3317,(R Z7214 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z914,Z4702,Z914,Z914⟩,⟨(R u103 Z2009 103),Z5578,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2739 117),(R Z6731 u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3596,(R Z7387 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3874,(R Z7568 u94 94),(R u68 Z159 68)⟩,⟨Z1161,Z5190,Z1161,Z1161⟩,⟨Z2241,Z5982,Z2241,Z2241⟩,⟨(R u121 Z2938 121),(R Z6982 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4296,(R Z7731 u64 64),(R u68 Z378 68)⟩,⟨Z1398,Z5312,Z1398,Z1398⟩,⟨Z2455,Z6266,Z2455,Z2455⟩,⟨Z3097,(R (R Z7114 u74 74) u110 110),Z3097,Z3097⟩⟩,⟨⟨(R u31 (R u15 Z711 15) 31),Z4602,(R u31 (R u15 Z711 15) 31),(R u31 (R u15 Z711 15) 31)⟩,⟨(R u106 Z1752 106),(R Z5485 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2661,(R Z6542 u94 94),Z2661,Z2661⟩,⟨Z3376,(R Z7238 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R Z969 u91 91),Z4730,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2050,Z5801,Z2050,Z2050⟩,⟨(R u117 Z2781 117),(R Z6819 u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3651,(R Z7424 u94 94),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3743,Z7471,(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),Z5086,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2095 57),Z5836,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2843 117),(R Z6884 u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4164,(R Z7627 u110 110),(R u1 Z186 1)⟩,⟨(R u96 Z1216 96),(R Z5219 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2280 106),(R Z6064 u94 94),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7029,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4348 u91 91),(R (R Z7814 u64 64) u110 110),(R u15 Z512 15)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5386,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2497,(R Z6348 u64 64),Z2497,Z2497⟩,⟨(R Z3182 u64 64),(R (R Z7168 u74 74) u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4647,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u4 Z1828 4),(R Z5507 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2691,Z6666,Z2691,Z2691⟩,⟨Z3475,(R Z7283 u110 110),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,(R Z7487 u64 64),(R u65 Z34 65)⟩,⟨Z1070,Z5111,Z1070,Z1070⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),Z5853,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨Z2893,Z6915,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z268 78),(R Z4195 u91 91),(R Z7650 u94 94),(R u78 Z268 78)⟩,⟨(R u121 Z1280 121),Z5282,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2342 u101 101) u110 110),(R Z6122 u74 74),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,⟨(R u121 Z3026 121),(R Z7051 u74 74),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4368 u91 91),(R Z7841 u64 64),(R u4 Z566 4)⟩,⟨(R u31 (R u15 Z1572 15) 31),Z5406,(R u31 (R u15 Z1572 15) 31),(R u31 (R u15 Z1572 15) 31)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6409 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u96 Z3294 96),Z7196,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨Z864,Z4676,Z864,Z864⟩,⟨(R u68 Z1864 68),Z5566,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2717,Z6714,Z2717,Z2717⟩,⟨Z3550,(R Z7333 u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3837,(R Z7526 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1124 u94 94),Z5175,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2223,Z5870,Z2223,Z2223⟩,⟨(R u57 Z2918 57),Z6953,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4251,Z7709,(R u4 Z347 4)⟩,⟨(R Z1336 u94 94),Z5300,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u15 Z2417 15),Z6206,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3085,(R (R Z7085 u74 74) u94 94),Z3085,Z3085⟩⟩,⟨⟨(R Z651 u79 79),Z4414,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1706 u101 101),(R Z5427 u91 91),(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨Z2613,(R Z6490 u64 64),Z2613,Z2613⟩,⟨Z3331,Z7220,Z3331,Z3331⟩⟩,⟨⟨Z926,Z4710,Z926,Z926⟩,⟨(R u103 Z2013 103),Z5582,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2745 117),(R Z6742 u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3620,(R Z7397 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3878,(R Z7577 u64 64),(R u68 Z163 68)⟩,⟨(R Z1176 u95 95),Z5194,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2249,Z6002,Z2249,Z2249⟩,⟨(R u121 Z2942 121),(R Z6995 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4303,(R (R Z7753 u64 64) u94 94),(R u1 Z392 1)⟩,⟨Z1418,(R Z5320 u91 91),Z1418,Z1418⟩,⟨Z2461,Z6286,Z2461,Z2461⟩,⟨Z3101,(R (R Z7118 u74 74) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u31 (R u15 Z715 15) 31),Z4612,(R u31 (R u15 Z715 15) 31),(R u31 (R u15 Z715 15) 31)⟩,⟨(R Z1787 u39 39),(R Z5491 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2666,(R (R Z6553 u94 94) u110 110),Z2666,Z2666⟩,⟨Z3384,Z7246,Z3384,Z3384⟩⟩,⟨⟨(R u4 Z978 4),Z5059,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z2054 u38 38) u39 39),Z5811,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6826,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,⟨Z3694,(R Z7433 u64 64),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R Z7475 u110 110),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),(R Z5094 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5840,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u117 Z2847 117),(R Z6898 u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4175,(R Z7632 u64 64),(R u65 Z212 65)⟩,⟨(R u96 Z1223 96),Z5227,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2285,Z6084,Z2285,Z2285⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7034,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4353 u91 91),(R Z7819 u110 110),(R (R Z544 u79 79) u91 91)⟩,⟨Z1507,Z5393,Z1507,Z1507⟩,⟨(R Z2501 u110 110),Z6358,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨(R (R Z3207 u94 94) u110 110),Z7173,(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4654,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u4 Z1836 4),Z5553,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2700,(R Z6688 u64 64),Z2700,Z2700⟩,⟨Z3493,(R Z7287 u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3797,(R Z7502 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1090,Z5157,Z1090,Z1090⟩,⟨Z2194,Z5858,Z2194,Z2194⟩,⟨Z2902,Z6927,Z2902,Z2902⟩⟩,⟨⟨Z281,Z4220,(R Z7672 u64 64),Z281⟩,⟨Z1290,Z5286,Z1290,Z1290⟩,⟨Z2351,(R Z6142 u74 74),Z2351,Z2351⟩,⟨(R u121 Z3037 121),(R Z7066 u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4394,Z7846,(R u68 Z589 68)⟩,⟨(R u96 Z1650 96),Z5411,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2582,Z6442,Z2582,Z2582⟩,⟨(R u96 Z3300 96),Z7200,(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨Z887,Z4682,Z887,Z887⟩,⟨(R u102 Z1969 102),Z5570,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2725 53),Z6720,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3581,Z7350,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3859,Z7549,(R u4 Z146 4)⟩,⟨(R Z1128 u94 94),Z5179,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2233,Z5954,Z2233,Z2233⟩,⟨(R u121 Z2930 121),(R Z6967 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4256 u91 91),Z7721,(R u68 Z361 68)⟩,⟨(R (R Z1340 u74 74) u94 94),Z5304,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u103 Z2432 103),Z6222,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3089,(R Z7093 u74 74),Z3089,Z3089⟩⟩,⟨⟨(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110),Z4419,(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5473 u91 91),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2639,Z6506,Z2639,Z2639⟩,⟨Z3352,(R Z7226 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z941,Z4718,Z941,Z941⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5586,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2753,Z6752,Z2753,Z2753⟩,⟨Z3637,Z7409,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3882,Z7586,(R u68 Z167 68)⟩,⟨(R Z1180 u95 95),Z5203,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2264 u42 42),(R Z6026 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z2946,(R (R Z7000 u64 64) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z428 65),Z4311,(R (R Z7758 u64 64) u94 94),(R u65 Z428 65)⟩,⟨(R u96 Z1432 96),(R Z5325 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2469,Z6298,Z2469,Z2469⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7127 u64 64) u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u31 (R u15 Z719 15) 31),Z4622,(R u31 (R u15 Z719 15) 31),(R u31 (R u15 Z719 15) 31)⟩,⟨(R Z1791 u39 39),(R Z5495 u91 91),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2672,(R (R Z6565 u64 64) u94 94),Z2672,Z2672⟩,⟨Z3413,(R (R Z7253 u94 94) u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z986 4),Z5069,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5815,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6837,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩,⟨Z3719,Z7438,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3727,(R (R Z7449 u94 94) u110 110),(R u1 Z8 1)⟩,⟨(R u68 Z1002 68),Z5079,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2065 103),Z5822,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2817 53),(R Z6868 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3970,Z7615,(R u68 Z172 68)⟩,⟨Z1192,(R Z5208 u91 91),Z1192,Z1192⟩,⟨(R u106 Z2271 106),Z6042,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z2953 57),Z7020,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4336 u91 91),(R (R Z7763 u94 94) u110 110),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 Z1439 96),Z5334,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2479 u64 64),Z6322,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7136 u64 64) u74 74) u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u31 (R u15 Z724 15) 31),Z4632,(R u31 (R u15 Z724 15) 31),(R u31 (R u15 Z724 15) 31)⟩,⟨Z1805,(R Z5500 u91 91),Z1805,Z1805⟩,⟨Z2678,(R Z6638 u110 110),Z2678,Z2678⟩,⟨Z3422,Z7272,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,Z7480,(R u65 Z26 65)⟩,⟨(R u117 Z1058 117),(R Z5100 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2128 121),Z5846,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2880 u64 64),Z6905,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z249 u14 14),Z4182,(R Z7642 u64 64),(R Z249 u14 14)⟩,⟨(R u57 Z1239 57),Z5232,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2302,(R Z6098 u64 64),Z2302,Z2302⟩,⟨(R u57 Z3003 57),(R Z7041 u74 74),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4358 u91 91),(R Z7832 u64 64),(R u4 Z554 4)⟩,⟨(R u31 (R u15 Z1565 15) 31),Z5399,(R u31 (R u15 Z1565 15) 31),(R u31 (R u15 Z1565 15) 31)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6386 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3243,(R Z7187 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u65 Z840 65),Z4662,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),Z5559,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2707,Z6702,Z2707,Z2707⟩,⟨Z3505,(R Z7292 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3826,(R Z7511 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,Z5166,Z1101,Z1101⟩,⟨Z2212,Z5863,Z2212,Z2212⟩,⟨Z2907,(R Z6936 u94 94),Z2907,Z2907⟩⟩,⟨⟨Z334,Z4236,(R (R Z7684 u64 64) u110 110),Z334⟩,⟨Z1305,Z5291,Z1305,Z1305⟩,⟨Z2404,(R (R Z6166 u64 64) u74 74),Z2404,Z2404⟩,⟨Z3072,(R (R Z7072 u74 74) u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z612 15),Z4401,(R Z7852 u64 64),(R u15 Z612 15)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5416,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨Z2601,(R Z6454 u94 94),Z2601,Z2601⟩,⟨(R u96 Z3309 96),Z7210,(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩,⟨⟨Z908,Z4692,Z908,Z908⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z5575,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R u53 Z2736 53),Z6728,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3589,(R Z7360 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3866,(R Z7565 u64 64),(R u4 Z156 4)⟩,⟨(R u31 Z1146 31),Z5187,(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨Z2238,Z5970,Z2238,Z2238⟩,⟨(R u121 Z2935 121),(R Z6978 u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4290,(R Z7728 u110 110),(R u68 Z372 68)⟩,⟨(R u31 Z1358 31),Z5309,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u103 Z2444 103),Z6234,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3094,(R (R Z7108 u74 74) u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u31 (R u15 Z708 15) 31),Z4596,(R u31 (R u15 Z708 15) 31),(R u31 (R u15 Z708 15) 31)⟩,⟨(R u106 Z1746 106),(R Z5479 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2658,(R Z6532 u64 64),Z2658,Z2658⟩,⟨Z3372,Z7235,Z3372,Z3372⟩⟩,⟨⟨Z966,Z4726,Z966,Z966⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5795,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u53 Z2760 53),Z6803,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3645,Z7420,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,Z7466,(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),Z5083,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u102 Z2071 102),Z5832,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u117 Z2834 117),(R (R Z6880 u64 64) u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4130 u91 91),(R Z7622 u64 64),(R u1 Z176 1)⟩,⟨(R u96 Z1210 96),(R Z5216 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2276,Z6058,Z2276,Z2276⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7024,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z493,(R Z4343 u91 91),(R (R Z7768 u64 64) u94 94),Z493⟩,⟨Z1472,Z5338,Z1472,Z1472⟩,⟨Z2488,Z6338,Z2488,Z2488⟩,⟨(R Z3179 u64 64),(R (R Z7162 u64 64) u74 74),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z765 15),Z4640,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1822 4),(R Z5504 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2684,(R Z6652 u64 64),Z2684,Z2684⟩,⟨Z3470,Z7280,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R Z7484 u110 110),(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),Z5108,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),Z5850,(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨(R Z2885 u64 64),Z6912,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z256 78),Z4188,(R Z7647 u94 94),(R u78 Z256 78)⟩,⟨(R u121 Z1270 121),Z5278,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2320,(R Z6110 u74 74),Z2320,Z2320⟩,⟨(R u57 Z3013 57),(R Z7048 u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4364 u91 91),(R Z7837 u110 110),(R u4 Z561 4)⟩,⟨(R u31 (R u15 Z1569 15) 31),Z5403,(R u31 (R u15 Z1569 15) 31),(R u31 (R u15 Z1569 15) 31)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6400 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3260 u95 95),Z7191,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u65 Z851 65),Z4671,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1860 68),Z5563,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2714,(R Z6710 u64 64),Z2714,Z2714⟩,⟨Z3534,Z7317,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3830,Z7520,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1115,Z5171,Z1115,Z1115⟩,⟨Z2220,Z5867,Z2220,Z2220⟩,⟨Z2911,Z6943,Z2911,Z2911⟩⟩,⟨⟨(R u4 Z341 4),Z4246,(R Z7694 u94 94),(R u4 Z341 4)⟩,⟨Z1316,Z5297,Z1316,Z1316⟩,⟨(R u15 Z2411 15),Z6190,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3077 u64 64),(R Z7079 u74 74),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4408,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u1 Z1663 1),(R Z5424 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2609,(R Z6478 u110 110),Z2609,Z2609⟩,⟨Z3319,Z7215,Z3319,Z3319⟩⟩,⟨⟨Z915,Z4704,Z915,Z915⟩,⟨(R u103 Z2010 103),Z5579,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2741 117),(R Z6736 u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3603,(R Z7392 u110 110),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3875,Z7573,(R u68 Z160 68)⟩,⟨Z1162,Z5191,Z1162,Z1162⟩,⟨Z2242,Z5986,Z2242,Z2242⟩,⟨(R u121 Z2939 121),Z6986,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4298,(R Z7732 u64 64),(R u68 Z379 68)⟩,⟨Z1409,(R Z5313 u91 91),Z1409,Z1409⟩,⟨Z2456,Z6270,Z2456,Z2456⟩,⟨Z3098,(R Z7115 u74 74),Z3098,Z3098⟩⟩,⟨⟨(R u15 Z712 15),Z4604,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5487 u91 91),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2662,(R Z6545 u94 94),Z2662,Z2662⟩,⟨Z3378,Z7242,Z3378,Z3378⟩⟩,⟨⟨Z970,Z4732,Z970,Z970⟩,⟨(R (R Z2051 u38 38) u39 39),Z5803,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6823,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,⟨Z3690,Z7428,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3749,Z7472,(R u1 Z16 1)⟩,⟨(R u68 Z1016 68),Z5087,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5837,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6886 u74 74),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4166,(R Z7628 u110 110),(R u65 Z202 65)⟩,⟨(R u96 Z1217 96),(R Z5220 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2281 106),Z6074,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z2979 121),(R Z7030 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z517,(R Z4349 u91 91),(R Z7816 u64 64),Z517⟩,⟨(R (R Z1497 u94 94) u95 95),Z5387,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2498,Z6350,Z2498,Z2498⟩,⟨Z3183,(R (R (R Z7169 u64 64) u74 74) u110 110),Z3183,Z3183⟩⟩,⟨⟨(R u78 Z797 78),Z4648,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1831 4),(R Z5508 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2693,(R Z6670 u64 64),Z2693,Z2693⟩,⟨Z3488,Z7284,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3793,(R Z7488 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,Z5112,Z1076,Z1076⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),Z5854,(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨Z2896,(R Z6916 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R Z4196 u91 91),(R (R Z7651 u64 64) u94 94),(R u102 (R u78 Z269 78) 102)⟩,⟨(R Z1282 u91 91),Z5283,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2345 u101 101) u110 110),(R Z6126 u74 74),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,⟨(R u121 Z3027 121),(R (R Z7052 u64 64) u74 74),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4388,(R Z7842 u64 64),(R u68 Z577 68)⟩,⟨(R u31 (R u15 Z1573 15) 31),Z5407,(R u31 (R u15 Z1573 15) 31),(R u31 (R u15 Z1573 15) 31)⟩,⟨Z2560,Z6422,Z2560,Z2560⟩,⟨Z3296,Z7197,Z3296,Z3296⟩⟩,⟨⟨Z875,Z4678,Z875,Z875⟩,⟨(R u102 Z1962 102),Z5567,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2718,Z6715,Z2718,Z2718⟩,⟨Z3566,Z7341,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3841,(R Z7528 u94 94),(R u4 Z143 4)⟩,⟨Z1125,Z5176,Z1125,Z1125⟩,⟨Z2224,Z5871,Z2224,Z2224⟩,⟨(R u57 Z2921 57),Z6956,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4252,Z7712,(R u4 Z351 4)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5301,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u15 Z2420 15),Z6210,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3086,(R Z7087 u74 74),Z3086,Z3086⟩⟩,⟨⟨(R u78 Z680 78),Z4415,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1712,(R Z5428 u91 91),Z1712,Z1712⟩,⟨Z2623,(R Z6492 u64 64),Z2623,Z2623⟩,⟨Z3337,Z7221,Z3337,Z3337⟩⟩,⟨⟨Z935,Z4712,Z935,Z935⟩,⟨(R u103 Z2021 103),Z5583,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2748 117),(R Z6745 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3632,Z7399,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3879,(R Z7578 u94 94),(R u68 Z164 68)⟩,⟨(R Z1177 u95 95),Z5200,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2252,(R Z6014 u110 110),Z2252,Z2252⟩,⟨(R u121 Z2943 121),(R Z6996 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4304,(R Z7754 u94 94),(R u1 Z398 1)⟩,⟨(R Z1419 u32 32),(R Z5321 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2463,(R Z6290 u64 64),Z2463,Z2463⟩,⟨Z3102,(R Z7122 u74 74),Z3102,Z3102⟩⟩,⟨⟨(R u15 Z716 15),Z4616,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1788 u39 39),(R Z5492 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2667,(R Z6557 u94 94),Z2667,Z2667⟩,⟨Z3385,(R Z7247 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z980 4),Z5065,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2055 u39 39),Z5812,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2786 117),Z6827,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3696,(R Z7434 u94 94),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,Z7476,(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R Z5095 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2121 121),Z5842,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z6900 u64 64) u74 74),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4176,(R Z7633 u94 94),(R u65 Z213 65)⟩,⟨(R u96 Z1226 96),Z5228,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2287,(R Z6086 u110 110),Z2287,Z2287⟩,⟨Z2999,(R Z7035 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4354 u91 91),(R Z7822 u64 64),(R (R Z545 u79 79) u91 91)⟩,⟨Z1509,Z5394,Z1509,Z1509⟩,⟨(R Z2502 u110 110),(R Z6361 u94 94),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z7178 u94 94),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R u96 Z803 96),Z4656,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1837 4),Z5554,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2701,(R Z6690 u110 110),Z2701,Z2701⟩,⟨Z3495,(R Z7288 u110 110),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3799,Z7507,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1093,Z5159,Z1093,Z1093⟩,⟨Z2196,Z5859,Z2196,Z2196⟩,⟨Z2903,Z6929,Z2903,Z2903⟩⟩,⟨⟨(R Z304 u39 39),Z4224,(R Z7677 u64 64),(R Z304 u39 39)⟩,⟨Z1293,Z5287,Z1293,Z1293⟩,⟨(R (R (R Z2370 u14 14) u38 38) u42 42),(R Z6146 u74 74),(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R (R Z2370 u14 14) u38 38) u42 42)⟩,⟨(R u121 Z3039 121),(R (R Z7067 u64 64) u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4395,(R Z7847 u64 64),(R u68 Z590 68)⟩,⟨(R u96 Z1651 96),Z5412,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2585,(R Z6446 u64 64),Z2585,Z2585⟩,⟨(R u96 Z3303 96),(R Z7201 u64 64),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨Z888,Z4684,Z888,Z888⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z5571,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨(R u53 Z2728 53),(R Z6721 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3582,Z7351,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3860,Z7555,(R u4 Z147 4)⟩,⟨Z1129,Z5180,Z1129,Z1129⟩,⟨Z2234,Z5956,Z2234,Z2234⟩,⟨(R u121 Z2931 121),Z6968,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4258,(R Z7722 u64 64),(R u68 Z365 68)⟩,⟨Z1343,Z5305,Z1343,Z1343⟩,⟨(R u103 Z2435 103),Z6224,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3090,(R Z7096 u74 74),Z3090,Z3090⟩⟩,⟨⟨(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110),Z4420,(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5475 u91 91),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2646,Z6510,Z2646,Z2646⟩,⟨Z3353,Z7227,Z3353,Z3353⟩⟩,⟨⟨Z942,Z4719,Z942,Z942⟩,⟨(R u103 (R Z2025 u101 101) 103),Z5789,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u53 Z2754 53),Z6761,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3639,Z7411,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3883,(R Z7587 u64 64),(R u68 Z168 68)⟩,⟨(R Z1181 u95 95),Z5204,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2266 u42 42),(R Z6030 u74 74),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z2947 57),Z7010,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4312,(R (R Z7759 u94 94) u110 110),(R u65 Z430 65)⟩,⟨(R u96 Z1433 96),(R Z5326 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2472,Z6302,Z2472,Z2472⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7131 u74 74) u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z720 15),Z4624,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u103 Z1796 103),(R Z5496 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2673,(R (R Z6566 u64 64) u94 94),Z2673,Z2673⟩,⟨Z3415,(R Z7254 u94 94),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z987 4),Z5070,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5816,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2806,(R Z6843 u94 94),Z2806,Z2806⟩,⟨Z3721,Z7442,Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3729,(R Z7450 u94 94),(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),Z5080,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2066 103),Z5824,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2819 53),(R Z6873 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4122,Z7616,(R u68 Z173 68)⟩,⟨Z1198,(R Z5213 u91 91),Z1198,Z1198⟩,⟨(R u106 Z2272 106),Z6046,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z2955 57),(R Z7021 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4338 u91 91),(R (R Z7764 u94 94) u110 110),(R Z464 u42 42)⟩,⟨(R Z1444 u91 91),Z5335,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2485,Z6326,Z2485,Z2485⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7149 u74 74),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u31 (R u15 Z725 15) 31),Z4634,(R u31 (R u15 Z725 15) 31),(R u31 (R u15 Z725 15) 31)⟩,⟨(R u103 Z1808 103),(R Z5501 u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2679,Z6642,Z2679,Z2679⟩,⟨Z3424,Z7275,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,Z7481,(R u65 Z28 65)⟩,⟨(R u117 Z1059 117),(R Z5101 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u106 Z2164 106),Z5847,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2881 u64 64),Z6906,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4184,(R Z7644 u94 94),(R (R Z250 u14 14) u38 38)⟩,⟨(R u57 Z1242 57),Z5233,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2316,(R Z6100 u64 64),Z2316,Z2316⟩,⟨(R u57 Z3010 57),(R Z7042 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4359 u91 91),(R Z7833 u110 110),(R u4 Z555 4)⟩,⟨(R u31 Z1566 31),Z5400,(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6390,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3245,Z7188,Z3245,Z3245⟩⟩,⟨⟨(R u65 Z843 65),Z4664,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1854 68),Z5560,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2709,(R Z6706 u64 64),Z2709,Z2709⟩,⟨Z3506,(R Z7297 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3827,(R Z7512 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1103,Z5168,Z1103,Z1103⟩,⟨Z2216,Z5864,Z2216,Z2216⟩,⟨Z2908,Z6940,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z335 4),Z4238,(R Z7686 u64 64),(R u4 Z335 4)⟩,⟨Z1310,Z5293,Z1310,Z1310⟩,⟨(R u15 Z2405 15),(R (R Z6168 u64 64) u74 74),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3073 u64 64),(R Z7074 u74 74),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z615 15),Z4402,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 (R (R Z1656 u94 94) u95 95) 96),Z5417,(R u96 (R (R Z1656 u94 94) u95 95) 96),(R u96 (R (R Z1656 u94 94) u95 95) 96)⟩,⟨Z2602,(R Z6456 u94 94),Z2602,Z2602⟩,⟨(R u96 Z3310 96),Z7212,(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨Z911,Z4695,Z911,Z911⟩,⟨(R (R u102 Z1976 102) u110 110),Z5576,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u117 Z2737 117),Z6729,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3593,(R (R Z7361 u64 64) u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3868,(R Z7566 u64 64),(R u4 Z157 4)⟩,⟨Z1156,Z5188,Z1156,Z1156⟩,⟨Z2239,Z5974,Z2239,Z2239⟩,⟨(R u121 Z2936 121),Z6980,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4291,(R (R Z7729 u64 64) u110 110),(R u68 Z373 68)⟩,⟨Z1394,Z5310,Z1394,Z1394⟩,⟨(R Z2450 u79 79),Z6246,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3095,(R Z7112 u74 74),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z709 15),Z4598,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5482 u91 91),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2659,(R Z6537 u94 94),Z2659,Z2659⟩,⟨Z3373,Z7236,Z3373,Z3373⟩⟩,⟨⟨(R Z967 u91 91),Z4727,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2030,Z5798,Z2030,Z2030⟩,⟨(R u53 Z2762 53),(R Z6805 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3647,Z7421,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3735,Z7468,(R u1 Z13 1)⟩,⟨(R u68 Z1012 68),Z5084,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z2072 102),Z5833,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6882 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4134,Z7625,(R u1 Z180 1)⟩,⟨Z1212,(R Z5217 u91 91),Z1212,Z1212⟩,⟨Z2278,(R Z6061 u94 94),Z2278,Z2278⟩,⟨(R u121 Z2976 121),Z7025,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4344 u91 91),Z7801,(R u15 Z500 15)⟩,⟨Z1490,Z5339,Z1490,Z1490⟩,⟨Z2489,Z6342,Z2489,Z2489⟩,⟨(R Z3180 u64 64),(R Z7165 u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z767 15),Z4645,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1825 4),(R Z5505 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2689,(R Z6658 u110 110),Z2689,Z2689⟩,⟨Z3471,Z7281,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,(R (R Z7485 u64 64) u110 110),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),Z5109,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),Z5851,(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨Z2891,(R Z6913 u110 110),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z262 78),Z4190,(R (R Z7648 u94 94) u110 110),(R u78 Z262 78)⟩,⟨(R u121 Z1271 121),Z5280,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2321,(R Z6114 u74 74),Z2321,Z2321⟩,⟨(R u57 Z3014 57),(R (R Z7049 u74 74) u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4366 u91 91),(R Z7838 u110 110),(R u4 Z563 4)⟩,⟨(R u31 (R u15 Z1570 15) 31),Z5404,(R u31 (R u15 Z1570 15) 31),(R u31 (R u15 Z1570 15) 31)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6402,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3261 u95 95),(R Z7192 u94 94),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u65 Z854 65),Z4672,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1862 68),Z5564,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2715,(R Z6712 u64 64),Z2715,Z2715⟩,⟨Z3546,Z7329,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3833,(R Z7521 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1118,Z5172,Z1118,Z1118⟩,⟨Z2221,Z5868,Z2221,Z2221⟩,⟨(R u57 Z2914 57),Z6944,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4248,(R Z7695 u94 94),(R u4 Z345 4)⟩,⟨Z1329,Z5298,Z1329,Z1329⟩,⟨Z2413,(R Z6193 u94 94),Z2413,Z2413⟩,⟨Z3083,(R Z7080 u74 74),Z3083,Z3083⟩⟩,⟨⟨(R u78 Z634 78),Z4411,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1689 65),(R Z5425 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,Z6482,Z2610,Z2610⟩,⟨Z3323,Z7216,Z3323,Z3323⟩⟩,⟨⟨Z916,Z4706,Z916,Z916⟩,⟨(R u103 Z2011 103),Z5580,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2742 117),(R Z6737 u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3609,(R (R Z7394 u64 64) u110 110),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3876,(R Z7574 u110 110),(R u68 Z161 68)⟩,⟨Z1165,Z5192,Z1165,Z1165⟩,⟨Z2247,(R Z5989 u94 94),Z2247,Z2247⟩,⟨(R u121 Z2940 121),Z6990,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z387,Z4300,(R (R Z7747 u64 64) u94 94),Z387⟩,⟨Z1410,(R Z5318 u91 91),Z1410,Z1410⟩,⟨Z2458,(R Z6278 u110 110),Z2458,Z2458⟩,⟨Z3099,(R Z7116 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R u31 (R u15 Z713 15) 31),Z4606,(R u31 (R u15 Z713 15) 31),(R u31 (R u15 Z713 15) 31)⟩,⟨Z1765,(R Z5488 u91 91),Z1765,Z1765⟩,⟨Z2663,(R Z6546 u94 94),Z2663,Z2663⟩,⟨Z3380,Z7243,Z3380,Z3380⟩⟩,⟨⟨(R u4 Z973 4),Z5057,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z2052 u38 38) u39 39),Z5807,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u117 Z2783 117),Z6824,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3691,Z7431,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R Z7473 u64 64),(R u1 Z17 1)⟩,⟨Z1018,(R Z5088 u91 91),Z1018,Z1018⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5838,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2845 117),(R Z6889 u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4167,(R (R Z7629 u64 64) u110 110),(R u65 Z206 65)⟩,⟨(R u96 Z1219 96),(R Z5221 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2282 106),Z6078,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7031 u110 110),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4350 u91 91),(R Z7817 u64 64),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1498 u94 94),Z5388,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2499,Z6351,Z2499,Z2499⟩,⟨(R Z3205 u110 110),(R (R Z7171 u64 64) u74 74),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4650,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1833 4),Z5551,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2694,(R Z6672 u64 64),Z2694,Z2694⟩,⟨Z3489,Z7285,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3794,(R Z7491 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1087,Z5113,Z1087,Z1087⟩,⟨Z2189,Z5855,Z2189,Z2189⟩,⟨Z2898,Z6917,Z2898,Z2898⟩⟩,⟨⟨(R u102 Z270 102),Z4198,Z7664,(R u102 Z270 102)⟩,⟨Z1288,Z5284,Z1288,Z1288⟩,⟨(R (R Z2346 u101 101) u110 110),(R (R Z6129 u74 74) u94 94),(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,⟨(R u121 Z3028 121),(R Z7062 u74 74),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4391,(R Z7843 u110 110),(R u68 Z580 68)⟩,⟨(R (R u31 Z1575 31) u32 32),Z5408,(R (R u31 Z1575 31) u32 32),(R (R u31 Z1575 31) u32 32)⟩,⟨Z2576,Z6426,Z2576,Z2576⟩,⟨(R u96 Z3297 96),(R Z7198 u110 110),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨Z882,Z4679,Z882,Z882⟩,⟨(R u102 Z1963 102),Z5568,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2721 53),Z6717,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3568,(R Z7342 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3854,(R Z7529 u94 94),(R u4 Z144 4)⟩,⟨(R Z1126 u94 94),Z5177,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2225,Z5872,Z2225,Z2225⟩,⟨(R u57 Z2928 57),(R Z6958 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4254 u91 91),Z7715,(R u4 Z352 4)⟩,⟨(R Z1338 u74 74),Z5302,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2428,Z6212,Z2428,Z2428⟩,⟨Z3087,(R Z7089 u74 74),Z3087,Z3087⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),Z4416,(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5429 u91 91),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2634,(R Z6493 u94 94),Z2634,Z2634⟩,⟨Z3341,Z7224,Z3341,Z3341⟩⟩,⟨⟨Z938,Z4714,Z938,Z938⟩,⟨(R u103 Z2022 103),Z5584,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2750 117),(R Z6746 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3633,Z7400,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3880,Z7581,(R u68 Z165 68)⟩,⟨Z1178,Z5201,Z1178,Z1178⟩,⟨Z2259,Z6018,Z2259,Z2259⟩,⟨(R u121 Z2944 121),(R Z6998 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4306,(R (R Z7755 u94 94) u110 110),(R u65 Z424 65)⟩,⟨(R Z1420 u32 32),(R Z5323 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2465,(R Z6292 u64 64),Z2465,Z2465⟩,⟨Z3103,(R Z7125 u74 74),Z3103,Z3103⟩⟩,⟨⟨(R u31 (R u15 Z717 15) 31),Z4618,(R u31 (R u15 Z717 15) 31),(R u31 (R u15 Z717 15) 31)⟩,⟨Z1789,(R Z5493 u91 91),Z1789,Z1789⟩,⟨Z2668,(R Z6561 u94 94),Z2668,Z2668⟩,⟨Z3388,(R Z7251 u94 94),Z3388,Z3388⟩⟩,⟨⟨(R u4 Z982 4),Z5066,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2056 u38 38),Z5813,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z6828 u64 64),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,⟨Z3716,Z7436,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,Z7477,(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R Z5096 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2123 121),Z5843,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2859,Z6901,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z218 65),Z4178,Z7637,(R u65 Z218 65)⟩,⟨(R u96 Z1228 96),Z5229,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2293,(R Z6088 u110 110),Z2293,Z2293⟩,⟨(R u57 Z3000 57),(R Z7036 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z546,(R Z4355 u91 91),(R Z7826 u64 64),Z546⟩,⟨Z1518,Z5395,Z1518,Z1518⟩,⟨(R Z2503 u110 110),(R Z6362 u94 94),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7183,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R u96 Z804 96),Z4658,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1838 4),Z5555,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2703,(R Z6694 u110 110),Z2703,Z2703⟩,⟨Z3498,(R (R Z7289 u64 64) u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3800,(R Z7508 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1098,Z5161,Z1098,Z1098⟩,⟨Z2198,Z5860,Z2198,Z2198⟩,⟨Z2904,(R Z6931 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u103 Z317 103),Z4228,Z7680,(R u103 Z317 103)⟩,⟨Z1299,Z5288,Z1299,Z1299⟩,⟨(R (R (R Z2374 u14 14) u38 38) u42 42),(R (R Z6154 u74 74) u110 110),(R (R (R Z2374 u14 14) u38 38) u42 42),(R (R (R Z2374 u14 14) u38 38) u42 42)⟩,⟨(R Z3050 u91 91),(R Z7068 u74 74),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u68 Z592 68),Z4396,(R Z7848 u64 64),(R u68 Z592 68)⟩,⟨(R u96 Z1652 96),Z5413,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2598,(R Z6448 u64 64),Z2598,Z2598⟩,⟨(R u96 Z3305 96),Z7204,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨Z895,Z4686,Z895,Z895⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),Z5572,(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨(R u53 Z2729 53),Z6725,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3583,(R Z7352 u64 64),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3861,(R Z7556 u64 64),(R u4 Z153 4)⟩,⟨(R u31 Z1134 31),Z5181,(R u31 Z1134 31),(R u31 Z1134 31)⟩,⟨Z2235,(R Z5958 u74 74),Z2235,Z2235⟩,⟨(R u121 Z2932 121),(R Z6970 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4282,Z7725,(R u68 Z366 68)⟩,⟨(R u31 Z1346 31),Z5306,(R u31 Z1346 31),(R u31 Z1346 31)⟩,⟨(R u103 Z2438 103),Z6226,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3091,(R Z7105 u74 74),Z3091,Z3091⟩⟩,⟨⟨(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110),Z4590,(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110)⟩,⟨(R u106 Z1740 106),(R Z5476 u91 91),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2647,(R Z6518 u110 110),Z2647,Z2647⟩,⟨Z3355,(R Z7228 u94 94),Z3355,Z3355⟩⟩,⟨⟨Z950,Z4720,Z950,Z950⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5792,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u53 Z2755 53),(R Z6763 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3641,Z7415,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3884,(R Z7594 u94 94),(R u68 Z169 68)⟩,⟨Z1182,Z5205,Z1182,Z1182⟩,⟨(R Z2268 u42 42),(R Z6032 u74 74),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z2948 57),Z7014,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4315 u91 91),(R Z7760 u94 94),(R u65 Z431 65)⟩,⟨Z1435,Z5331,Z1435,Z1435⟩,⟨(R Z2475 u64 64),Z6306,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7132 u74 74) u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u31 (R u15 Z721 15) 31),Z4626,(R u31 (R u15 Z721 15) 31),(R u31 (R u15 Z721 15) 31)⟩,⟨(R u103 Z1797 103),(R Z5497 u91 91),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2674,(R (R Z6568 u64 64) u94 94),Z2674,Z2674⟩,⟨Z3417,(R Z7255 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z989 4),Z5071,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2061 103),Z5819,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2807 53),(R Z6845 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3722,(R Z7446 u94 94),Z3722,Z3722⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33751 ok33751)
