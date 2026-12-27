import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s37217 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3506473) (lf 8117504223624242528278) (lf 548869)) (node (lf 100067236438178) (lf 963857188119035934) (lf 100067236438178) (lf 100067236438178)) (node (lf 516153) (lf 9372026973210245202010) (lf 516153) (lf 516153)) (node (lf 53332690018337) (lf 127558583386206) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 113810124955787) (lf 3440987) (lf 7674638256163890004000) (lf 113810124955787)) (node (lf 25841409253391) (lf 9371981911925203976236) (lf 25841409253391) (lf 25841409253391)) (node (lf 6107537483) (lf 1130522263255973902) (lf 6107537483) (lf 6107537483)) (node (lf 1958125) (lf 792710506539778060) (lf 1958125) (lf 1958125))) (node (node (lf 1269787) (lf 139646433230853) (lf 936839988267057190) (lf 1269787)) (node (lf 103915996995733) (lf 9371927873127721943092) (lf 103915996995733) (lf 103915996995733)) (node (lf 62128917192781) (lf 1022408385615937568) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074417) (lf 6936768483318561112078) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 52231030431759) (lf 1135019264605519900) (lf 882809986878046270) (lf 52231030431759)) (node (lf 68723570860085) (lf 8412643151291691417676) (lf 68723570860085) (lf 68723570860085)) (node (lf 1549287205854838808) (lf 1044959919931719728) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 17114808510) (lf 7674674278363839266836) (lf 17114808510) (lf 17114808510)))) (node (node (node (lf 303109) (lf 3473717) (lf 720660609083113498) (lf 303109)) (node (lf 1400875) (lf 9372080983420424912926) (lf 1400875) (lf 1400875)) (node (lf 5570617411) (lf 9372026979807314968678) (lf 5570617411) (lf 5570617411)) (node (lf 843875) (lf 8117234002149041668108) (lf 843875) (lf 843875))) (node (node (lf 1543675923) (lf 3506535) (lf 8560136014899087638560) (lf 1543675923)) (node (lf 105015105872015) (lf 9297996778346138517550) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132458639373) (lf 1130512368053829652) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194637) (lf 882782499087351820) (lf 7584194637) (lf 7584194637))) (node (node (lf 981886983952621714) (lf 783720896249823260) (lf 7969849220534656024624) (lf 981886983952621714)) (node (lf 34638307581975) (lf 8855355989767643299894) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794259) (lf 1022438072430329888) (lf 1794259) (lf 1794259)) (node (lf 679987) (lf 8117423154432903200782) (lf 679987) (lf 679987))) (node (node (lf 855771900802187406) (lf 119853210615836) (lf 972891875030270032) (lf 855771900802187406)) (node (lf 139100905971885) (lf 8855464088253328293964) (lf 139100905971885) (lf 139100905971885)) (node (lf 1126020867820175514) (lf 1022425979681292348) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3514795) (lf 936830092662407188) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11476770955) (lf 3424579) (lf 7674692296060883664922) (lf 11476770955)) (node (lf 24741897609229) (lf 8855256905078282829868) (lf 24741897609229) (lf 24741897609229)) (node (lf 15369543875) (lf 1022421578413490188) (lf 15369543875) (lf 15369543875)) (node (lf 1044961022799544484) (lf 6936669403027247153164) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 83417800140907063963435012) (lf 3252619) (lf 936836689732173856) (lf 83417800140907063963435012)) (node (lf 132503030849709) (lf 9371927869829187059758) (lf 132503030849709) (lf 132503030849709)) (node (lf 8117504253868195217548) (lf 1022425977131155478) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484269) (lf 8117234003248553295886) (lf 16980484269) (lf 16980484269))) (node (node (lf 51129505521685) (lf 981880382318559260) (lf 7010609525898806263864) (lf 51129505521685)) (node (lf 855785096552431766) (lf 9371981917422762115126) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564237461) (lf 124805576376356) (lf 14564237461) (lf 14564237461)) (node (lf 7986798647) (lf 6493947549655459119124) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013838499) (lf 1144046255204073500) (lf 12013838499) (lf 12013838499)) (node (lf 8523341871) (lf 1035941170838765646) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 1022425980218163268) (lf 16980353243) (lf 16980353243)) (node (lf 3211535) (lf 6936696430122569564182) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13758472331) (lf 3490127) (lf 6789140497428692369440) (lf 13758472331)) (node (lf 103915728511141) (lf 8855364991469339918380) (lf 103915728511141) (lf 103915728511141)) (node (lf 126458200178887) (lf 1022405085873045518) (lf 126458200178887) (lf 126458200178887)) (node (lf 62129454243913) (lf 720652912501719052) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 118209782210711) (lf 3539327) (lf 855774095462613028) (lf 118209782210711)) (node (lf 12550824099) (lf 9297996781644673400884) (lf 12550824099) (lf 12550824099)) (node (lf 114912858267791) (lf 1130506870898262042) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194287) (lf 7010456380421731205134) (lf 16175194287) (lf 16175194287))) (node (node (lf 52229017165851) (lf 100062001020956) (lf 8117423179721670639676) (lf 52229017165851)) (node (lf 105016045559963) (lf 981886979791339578) (lf 105016045559963) (lf 105016045559963)) (node (lf 103367511432038939215151126) (lf 1022418282294476848) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056379) (lf 720657310548230164) (lf 2056379) (lf 2056379))) (node (node (lf 125906229502117) (lf 8855256897381701435422) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551866543) (lf 1135024762163822678) (lf 140200551866543) (lf 140200551866543)) (node (lf 52232909938719) (lf 138001997611078) (lf 52232909938719) (lf 52232909938719)) (node (lf 3490077) (lf 8117396137233185439766) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286739) (lf 3457325) (lf 990874387702579222) (lf 286739)) (node (lf 1035927981531652258) (lf 8855419026968287068190) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4094107697) (lf 1144039658134208608) (lf 4094107697) (lf 4094107697)) (node (lf 53332555800657) (lf 6493893502061884063756) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1171597) (lf 3342685) (lf 8560081971703559094304) (lf 1171597)) (node (lf 91277957943849737030778894) (lf 8855247898978539700270) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698520779) (lf 137998239514638) (lf 14698520779) (lf 14698520779)) (node (lf 1941675) (lf 828739303558807564) (lf 1941675) (lf 1941675))) (node (node (lf 50031738740763) (lf 783713199668314140) (lf 7674674293757002055728) (lf 50031738740763)) (node (lf 101716973625493) (lf 1144013269855109172) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716473473078771784) (lf 1130504672277626912) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507057660081) (lf 8117360104038119899150) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88521357615247) (lf 113256140750876) (lf 8117504245614475083838) (lf 88521357615247)) (node (lf 4094074909) (lf 963882476886474828) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 1022424879901212728) (lf 1794139) (lf 1794139)) (node (lf 1040509) (lf 7674692292762348781588) (lf 1040509) (lf 1040509)))) (node (node (node (lf 319495) (lf 3473719) (lf 6936768489915630878746) (lf 319495)) (node (lf 3959775243) (lf 9297942734051098345516) (lf 3959775243) (lf 3959775243)) (node (lf 13624729795) (lf 1130481581190922252) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 5903633720499123699724) (lf 1859747) (lf 1859747))) (node (node (lf 10403094675) (lf 3457387) (lf 7969849211738563002400) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 918829987938271278) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082885) (lf 124804502634516) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693613) (lf 8117540246923703418892) (lf 7315693613) (lf 7315693613))) (node (node (lf 18143888236565) (lf 918828887084204060) (lf 8560172052492199690288) (lf 18143888236565)) (node (lf 105015777091763) (lf 9298086854736732602422) (lf 105015777091763) (lf 105015777091763)) (node (lf 14430134467) (lf 1044959918857977888) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 972855591146553358) (lf 2056371) (lf 2056371))) (node (node (lf 2214846493) (lf 1144034160575987740) (lf 990910671586295896) (lf 2214846493)) (node (lf 138551150198956) (lf 9372026965513663807564) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332555817037) (lf 1130522266342981692) (lf 53332555817037) (lf 53332555817037)) (node (lf 3211529) (lf 6493947550754970746902) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13624270987) (lf 3211591) (lf 7674701303260138422298) (lf 13624270987)) (node (lf 33538124849165) (lf 837764095133827116) (lf 33538124849165) (lf 33538124849165)) (node (lf 56630151028807) (lf 1130512367516958732) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118798918) (lf 8117261023746805940236) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12147925139) (lf 3375485) (lf 990879885260718112) (lf 12147925139)) (node (lf 1466419) (lf 1144009971320225838) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 1022438071759241238) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523751535) (lf 6493929531958414721038) (lf 8523751535) (lf 8523751535))) (node (node (lf 33537050976269) (lf 1144009971319816220) (lf 7969849224932702535736) (lf 33537050976269)) (node (lf 3825639465) (lf 7600977394952135344186) (lf 3825639465) (lf 3825639465)) (node (lf 118761350267028) (lf 1022420480646676518) (lf 118761350267028) (lf 118761350267028)) (node (lf 1900728) (lf 7674539170375017906196) (lf 1900728) (lf 1900728))) (node (node (lf 8338730055520019054755) (lf 8043555122140730982430) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216705591) (lf 9371972923417646891086) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034775) (lf 1022435875822960708) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 7674566193072293806102) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1171471) (lf 3260753) (lf 8560027928508030550048) (lf 1171471)) (node (lf 103915460010125) (lf 9298122878036193493036) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973286983) (lf 1022408384407977998) (lf 5973286983) (lf 5973286983)) (node (lf 16175145191) (lf 7969732107153134878732) (lf 16175145191) (lf 16175145191))) (node (node (lf 117659959279767) (lf 131948911755271) (lf 8117360117232259432486) (lf 117659959279767)) (node (lf 29140480991253) (lf 9298077846437966217268) (lf 29140480991253) (lf 29140480991253)) (node (lf 936862535504150670) (lf 1022425977399590938) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17114718415) (lf 693632414249074702) (lf 17114718415) (lf 17114718415))) (node (node (lf 34636831121423) (lf 1144014369366392860) (lf 7674737350748855124028) (lf 34636831121423)) (node (lf 9224227824150620029098) (lf 1035930175722487866) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 119311441649815) (lf 1022421580829409328) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389369917) (lf 7010510426915794632724) (lf 8389369917) (lf 8389369917))) (node (node (lf 1026919682631049378) (lf 9297996769550045495326) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 140200551833759) (lf 9298239994716249522262) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825364418639) (lf 1022438075651555408) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522847) (lf 7674692293861860409366) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335435) (lf 3440943) (lf 6493974574551758274586) (lf 1335435)) (node (lf 7046766631) (lf 1035914782559698974) (lf 7046766631) (lf 7046766631)) (node (lf 499761) (lf 1135039055815114848) (lf 499761) (lf 499761)) (node (lf 53332555735073) (lf 5682263784414951669772) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1319053) (lf 3375457) (lf 7969822190140798730272) (lf 1319053)) (node (lf 105015240155303) (lf 7896026214343152943150) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893197963) (lf 1022407285298987028) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 8117414146134136815628) (lf 1958059) (lf 1958059))) (node (node (lf 120407194820755) (lf 927828389891653660) (lf 7231970450385677025328) (lf 120407194820755)) (node (lf 828761849185206420) (lf 9372026952319524274228) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16174948559) (lf 1130507970812559392) (lf 16174948559) (lf 16174948559)) (node (lf 8892402629997261095088) (lf 828740403070435342) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 105014166282383) (lf 1135020364117164060) (lf 990896377935134782) (lf 105014166282383)) (node (lf 8389107741) (lf 8855419052257054507084) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357895706) (lf 1022435875017654328) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389533793) (lf 8560136008302017871892) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 598057) (lf 3391803) (lf 7674638252865355120666) (lf 598057)) (node (lf 11611234443) (lf 810742497369554988) (lf 11611234443) (lf 11611234443)) (node (lf 1613893) (lf 1022405085738827788) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 7010438364923710062604) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 12013723795) (lf 3375473) (lf 7674728328156437577760) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 927837187193028654) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 1022407285433204758) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177957) (lf 5682263785514463297550) (lf 16175177957) (lf 16175177957))) (node (node (lf 15944730714125) (lf 1035922479140667420) (lf 8117504237917893689392) (lf 15944730714125)) (node (lf 105015777091735) (lf 981884780768084022) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832836819) (lf 1022420480512458788) (lf 14832836819) (lf 14832836819)) (node (lf 137454121795762) (lf 6789077440436839301140) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 6509830173) (lf 138546787385372) (lf 6509830173) (lf 6509830173)) (node (lf 4228341815) (lf 8855401038958056620110) (lf 4228341815) (lf 4228341815)) (node (lf 51133398229021) (lf 1044959920737026108) (lf 51133398229021) (lf 51133398229021)) (node (lf 3326217) (lf 7231817313704694988822) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1155085) (lf 3408201) (lf 7969930273233320935450) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 7600977387255553949740) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821735768226848774) (lf 1130524462145044492) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 6789122472035066576908) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 47832447049751) (lf 3506557) (lf 8117360116132747804708) (lf 47832447049751)) (node (lf 3959873587) (lf 9372026949020989390894) (lf 3959873587) (lf 3959873587)) (node (lf 44535523106831) (lf 1022405086678351898) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 7674521152677973508110) (lf 7449927759) (lf 7449927759))) (node (node (lf 85837127663781805736280084) (lf 98962489376796) (lf 7674737348549831868472) (lf 85837127663781805736280084)) (node (lf 1531963) (lf 927843784262795322) (lf 1531963) (lf 1531963)) (node (lf 48934106587207) (lf 1022424878693253158) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056315) (lf 6051252713483388846100) (lf 2056315) (lf 2056315))) (node (node (lf 55528357437477) (lf 6862972508620426952734) (lf 55528357437477) (lf 55528357437477)) (node (lf 34638307647519) (lf 981902372954128470) (lf 34638307647519) (lf 34638307647519)) (node (lf 53332690001999) (lf 1044959921273897028) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277077) (lf 738672808569372694) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9961593105863866925062) (lf 3490135) (lf 7010510433512864399392) (lf 9961593105863866925062)) (node (lf 8707655931444491223180) (lf 9371927868729675431980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7047028805) (lf 1022420479036063758) (lf 7047028805) (lf 7047028805)) (node (lf 893003) (lf 7010510422517748121612) (lf 893003) (lf 893003))) (node (node (lf 3825410071) (lf 1026915279751708679) (lf 7010609516003201613862) (lf 3825410071)) (node (lf 33538661720085) (lf 9298086853637220974644) (lf 33538661720085) (lf 33538661720085)) (node (lf 1071970524325265550) (lf 1130522264061280282) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129722695761) (lf 7231844330904412749838) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 34636696870935) (lf 1135009369000722460) (lf 7969930291925018607676) (lf 34636696870935)) (node (lf 9224227823600260169882) (lf 8855464078357723643962) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 972895731106496662) (lf 1022431476434206768) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 139105000063164) (lf 7231916391796985692180) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 88858040197222780681601030) (lf 918821191845249054) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1144019321196298398) (lf 1035947767908532314) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 105784551419033653416149022) (lf 990910671921840216) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277089) (lf 7674701301061115166742) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1597603) (lf 3309873) (lf 7231844337501482516506) (lf 1597603)) (node (lf 3825606697) (lf 9371972897029367824414) (lf 3825606697) (lf 3825606697)) (node (lf 466977) (lf 9371981942711529554020) (lf 466977) (lf 466977)) (node (lf 6510288929) (lf 6936642381429482881036) (lf 6510288929) (lf 6510288929))) (node (node (lf 1712289) (lf 3457381) (lf 7674692299359418548256) (lf 1712289)) (node (lf 131404458762415) (lf 9371765740242601426990) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679437) (lf 1022420479438716948) (lf 1679437) (lf 1679437)) (node (lf 2056363) (lf 7674701295563557027852) (lf 2056363) (lf 2056363))) (node (node (lf 120409073868947) (lf 1035914782559158300) (lf 8117414165925346115632) (lf 120409073868947)) (node (lf 31339772796967) (lf 837769592691966006) (lf 31339772796967) (lf 31339772796967)) (node (lf 6107619411) (lf 1022431475360464928) (lf 6107619411) (lf 6107619411)) (node (lf 958563) (lf 846754801579950094) (lf 958563) (lf 958563))) (node (node (lf 105014031999119) (lf 1026938369496236060) (lf 990899676470018116) (lf 105014031999119)) (node (lf 68723570745373) (lf 1035940071327137868) (lf 68723570745373) (lf 68723570745373)) (node (lf 121510733439131) (lf 1044959920468590648) (lf 121510733439131) (lf 121510733439131)) (node (lf 1729451534465237088) (lf 855765299369590804) (lf 1729451534465237088) (lf 1729451534465237088)))) (node (node (node (lf 1812045835) (lf 3522875) (lf 7231952423892539605018) (lf 1812045835)) (node (lf 12550758563) (lf 7600878308063751618604) (lf 12550758563) (lf 12550758563)) (node (lf 11953940559313576148996) (lf 792710506875322380) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108474179749) (lf 675616916227932172) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7748434236364146507923) (lf 3391859) (lf 7969885240535582031904) (lf 7748434236364146507923)) (node (lf 7583703087) (lf 963865984212058158) (lf 7583703087) (lf 7583703087)) (node (lf 130306155323533) (lf 1022418280549646358) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484325) (lf 6789068429939049660430) (lf 16980484325) (lf 16980484325))) (node (node (lf 51129237069837) (lf 819750793317302300) (lf 972874282844225584) (lf 51129237069837)) (node (lf 105015642742935) (lf 1080963973644025910) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832787605) (lf 1130512369127571492) (lf 14832787605) (lf 14832787605)) (node (lf 8523800679) (lf 7969669061156398088212) (lf 8523800679) (lf 8523800679))) (node (node (lf 1335331) (lf 1080990361923141660) (lf 1335331) (lf 1335331)) (node (lf 4228309039) (lf 8855419053356566134862) (lf 4228309039) (lf 4228309039)) (node (lf 68725987057693) (lf 1130522266477199422) (lf 68725987057693) (lf 68725987057693)) (node (lf 3260685) (lf 693636812295585814) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9887797112474035109892) (lf 3490125) (lf 8117540254620284813338) (lf 9887797112474035109892)) (node (lf 103915728511147) (lf 8855355984270085161004) (lf 103915728511147) (lf 103915728511147)) (node (lf 127008023109831) (lf 1130484879860072462) (lf 127008023109831) (lf 127008023109831)) (node (lf 1044962122311188646) (lf 7305631306099873546252) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 84023517546408279848181766) (lf 3408255) (lf 7010609514903689986084) (lf 84023517546408279848181766)) (node (lf 12148170899) (lf 9371765743541136310324) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929465358) (lf 792718203456716826) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 6125012664882062114830) (lf 7449731119) (lf 7449731119))) (node (node (lf 1302559) (lf 837769590141796380) (lf 972878680890736696) (lf 1302559)) (node (lf 94905178115550791936065562) (lf 8043744288718243676218) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 65426915254295) (lf 1022435873809694758) (lf 65426915254295) (lf 65426915254295)) (node (lf 1007675) (lf 7010483405318030360596) (lf 1007675) (lf 1007675))) (node (node (lf 88255274378863047984037892) (lf 810734800788160542) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015911309487) (lf 9371927891819419615318) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332689936415) (lf 1130522267014070342) (lf 53332689936415) (lf 53332689936415)) (node (lf 3277079) (lf 7674638250666331865110) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11745353871) (lf 3277145) (lf 6789194540624220913696) (lf 11745353871)) (node (lf 1433647) (lf 1135001672419639340) (lf 1433647) (lf 1433647)) (node (lf 99135754527527676485877828) (lf 1022424877082640398) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 811083) (lf 7305703363693911605260) (lf 811083) (lf 811083))) (node (node (lf 5972893717) (lf 1026932871938015239) (lf 7969849215037097885734) (lf 5972893717)) (node (lf 103916265447603) (lf 8855401024664405458996) (lf 103916265447603) (lf 103916265447603)) (node (lf 62127843434573) (lf 137999044821018) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 720654012013346830) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 52231030431771) (lf 112156629106716) (lf 8117540273311982485564) (lf 52231030431771)) (node (lf 4094124061) (lf 9298239979323086733370) (lf 4094124061) (lf 4094124061)) (node (lf 53332287348761) (lf 1022438073504071728) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523604031) (lf 792714904586289172) (lf 8523604031) (lf 8523604031))) (node (node (lf 100617059360931) (lf 927828391100006430) (lf 100617059360931) (lf 100617059360931)) (node (lf 4228358193) (lf 8855464095949909688410) (lf 4228358193) (lf 4228358193)) (node (lf 6510338141) (lf 1044959922616074328) (lf 6510338141) (lf 6510338141)) (node (lf 3162407) (lf 7674728322658879438870) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155659) (lf 3375405) (lf 936831192174034966) (lf 155659)) (node (lf 126455515504802) (lf 8855401012569777553438) (lf 126455515504802) (lf 126455515504802)) (node (lf 4228259873) (lf 9372081016405773746266) (lf 4228259873) (lf 4228259873)) (node (lf 6510338129) (lf 5460875833932270125068) (lf 6510338129) (lf 6510338129))) (node (node (lf 113811198697611) (lf 3473755) (lf 7969786161343779700768) (lf 113811198697611)) (node (lf 34637770711055) (lf 9298239971626505338924) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107553867) (lf 1022438071222370318) (lf 6107553867) (lf 6107553867)) (node (lf 1941731) (lf 6936804511016068513804) (lf 1941731) (lf 1941731))) (node (node (lf 32437673631771) (lf 139646433230855) (lf 972868785286086694) (lf 32437673631771)) (node (lf 99517816152213) (lf 1026919677798645812) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396644407632502292552) (lf 1022413883174158368) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 132507191877809) (lf 7010555459613533536270) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 86441664369572614550798358) (lf 1144026463994478620) (lf 7674737351848366751806) (lf 86441664369572614550798358)) (node (lf 33539064438813) (lf 8855365009061525962828) (lf 33539064438813) (lf 33539064438813)) (node (lf 12691792317210438467608) (lf 1022420481854636088) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140204511707326) (lf 8117396136133673811988) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 565253) (lf 3522869) (lf 6494001596149522546714) (lf 565253)) (node (lf 3154485291) (lf 7527055302971760164908) (lf 3154485291) (lf 3154485291)) (node (lf 97322144410151951708749891) (lf 9372081023002843512934) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1876195) (lf 666609716973174796) (lf 1876195) (lf 1876195))) (node (node (lf 1812111379) (lf 3539303) (lf 7231979448788838760480) (lf 1812111379)) (node (lf 131404458746023) (lf 9371783754641110941742) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947140) (lf 1022431474555158548) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194605) (lf 891789698342109196) (lf 7584194605) (lf 7584194605))) (node (node (lf 981886983952621706) (lf 810742494416699420) (lf 8117423173124600873008) (lf 981886983952621706)) (node (lf 93696104730989123407855654) (lf 9371864823832450269238) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728707) (lf 1130524463487221792) (lf 1728707) (lf 1728707)) (node (lf 111830139851395718072385586) (lf 855762000834707470) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 855771900802154638) (lf 1035947767908483100) (lf 990906273539784784) (lf 855771900802154638)) (node (lf 103916332548268) (lf 9371972922318135263308) (lf 103916332548268) (lf 103916332548268)) (node (lf 9224362949183415074970) (lf 1022431477239513148) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3547567) (lf 972858889681436692) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13624254603) (lf 3195205) (lf 7969840201240773361690) (lf 13624254603)) (node (lf 33538393350181) (lf 9297978762848117375020) (lf 33538393350181) (lf 33538393350181)) (node (lf 15369609413) (lf 1130507969470382092) (lf 15369609413) (lf 15369609413)) (node (lf 1062975421309026468) (lf 7010456379322219577356) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10182728842672787832836) (lf 3449251) (lf 8560226086891635212320) (lf 10182728842672787832836)) (node (lf 16174686383) (lf 1035923578652721198) (lf 16174686383) (lf 16174686383)) (node (lf 8707800064226900869260) (lf 1022431474689376278) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 666610816484802574) (lf 15906480301) (lf 15906480301))) (node (node (lf 33537319477261) (lf 95663954444316) (lf 7674692312553558081592) (lf 33537319477261)) (node (lf 855784546461073558) (lf 9298239977124063477814) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832672917) (lf 1044959919126413348) (lf 14832672917) (lf 14832672917)) (node (lf 7986667575) (lf 6789095454835348815892) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476983971) (lf 1144052852273938460) (lf 11476983971) (lf 11476983971)) (node (lf 8523341855) (lf 1080977167783559246) (lf 8523341855) (lf 8523341855)) (node (lf 139103053766861) (lf 1130512371275055172) (lf 139103053766861) (lf 139103053766861)) (node (lf 3244303) (lf 7010483406417541988374) (lf 3244303) (lf 3244303)))) (node (node (node (lf 112711552835723) (lf 3178833) (lf 6936714450018637217824) (lf 112711552835723)) (node (lf 97318390243469) (lf 9371873825534146887724) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035945575865442498) (lf 1130491476929937422) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129454243881) (lf 8560009903114404757516) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 100066162565266) (lf 3211649) (lf 990882084283973668) (lf 100066162565266)) (node (lf 12550824083) (lf 9371783757939645825076) (lf 12550824083) (lf 12550824083)) (node (lf 113813078204559) (lf 1022421579353014298) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718439) (lf 7231817309306648477710) (lf 17114718439) (lf 17114718439))) (node (node (lf 18144022421519) (lf 1035927976698888220) (lf 855787289602146364) (lf 18144022421519)) (node (lf 103916399648923) (lf 8855419042361449857082) (lf 103916399648923) (lf 103916399648923)) (node (lf 103367511432038389123694614) (lf 846773493613166640) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072701) (lf 8560009907512451268628) (lf 2072701) (lf 2072701))) (node (node (lf 98967590576290) (lf 9371765731446508404766) (lf 98967590576290) (lf 98967590576290)) (node (lf 140200551866527) (lf 1144031961552781398) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364451407) (lf 1044959921408114758) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522845) (lf 828744801116946454) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548883) (lf 3506477) (lf 1044917583902130198) (lf 548883)) (node (lf 2751782949) (lf 9298140884738121613342) (lf 2751782949) (lf 2751782949)) (node (lf 4094107681) (lf 1080990361923141728) (lf 4094107681) (lf 4094107681)) (node (lf 6510321753) (lf 6789041407241773760524) (lf 6510321753) (lf 6510321753))) (node (node (lf 1319055) (lf 3211615) (lf 6936804522011184791584) (lf 1319055)) (node (lf 97318524510375) (lf 9371756733043346669614) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980235) (lf 1044959917650018318) (lf 13758980235) (lf 13758980235)) (node (lf 1958115) (lf 7010609501709550452748) (lf 1958115) (lf 1958115))) (node (node (lf 85232590831888008332066826) (lf 819741997224149020) (lf 8117396151526836600880) (lf 85232590831888008332066826)) (node (lf 103915996881045) (lf 9371972909123995729972) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396716473473078755400) (lf 1022420480244023328) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132506789224625) (lf 792711606051405838) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 105014166282395) (lf 1026933971449659420) (lf 936853182406590526) (lf 105014166282395)) (node (lf 8389107765) (lf 8855401037858544992332) (lf 8389107765) (lf 8389107765)) (node (lf 52233044189211) (lf 1130512370469748792) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523751521) (lf 7969840197942238478356) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 581639) (lf 3522871) (lf 7010555466210603302938) (lf 581639)) (node (lf 11745468587) (lf 9371729710346070769708) (lf 11745468587) (lf 11745468587)) (node (lf 14161600707) (lf 1022398488668962828) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 6493929530858903093260) (lf 1876069) (lf 1876069))) (node (node (lf 12013707411) (lf 3506539) (lf 8117423164328507850784) (lf 12013707411)) (node (lf 8781442908838841073806) (lf 8855355985369596788782) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301387) (lf 1044959918052671508) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389501005) (lf 972854491634925580) (lf 8389501005) (lf 8389501005))) (node (node (lf 18143888236557) (lf 927836086473162780) (lf 7674737344151785357360) (lf 18143888236557)) (node (lf 101717107957927) (lf 9371873831031705026614) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134419) (lf 1022408385884373028) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 990869989656068110) (lf 1859795) (lf 1859795))) (node (node (lf 53328528793629) (lf 125351037239324) (lf 53328528793629) (lf 53328528793629)) (node (lf 1135011022429913260) (lf 9372081008709192351820) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68725987057755) (lf 1022438074309378108) (lf 68725987057755) (lf 68725987057755)) (node (lf 3227913) (lf 6789095455934860443670) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11476885643) (lf 3227975) (lf 7969849208440028119066) (lf 11476885643)) (node (lf 59926403915789) (lf 8855274919476792344620) (lf 59926403915789) (lf 59926403915789)) (node (lf 56630687899719) (lf 1022431474018287628) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 693631314737446924) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12080816274) (lf 3416479) (lf 1044923081460269088) (lf 12080816274)) (node (lf 3691421747) (lf 9371972905825460846638) (lf 3691421747) (lf 3691421747)) (node (lf 1695823) (lf 124804636852246) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 6936651389728249266190) (lf 7584211023) (lf 7584211023))) (node (node (lf 51129237020685) (lf 837768490630152220) (lf 8117423177522647384120) (lf 51129237020685)) (node (lf 11511025036863824265240) (lf 918836585008037946) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 120960373522580) (lf 1130506871703568422) (lf 120960373522580) (lf 120960373522580)) (node (lf 1769656) (lf 7969687075554907602964) (lf 1769656) (lf 1769656))) (node (node (lf 1351717) (lf 774706003769131038) (lf 1351717) (lf 1351717)) (node (lf 34638576082975) (lf 9298239990318203011150) (lf 34638576082975) (lf 34638576082975)) (node (lf 53332690034767) (lf 1130522266879852612) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178773) (lf 7969714098252183502870) (lf 3178773) (lf 3178773)))) (node (node (node (lf 43433863667727) (lf 3342673) (lf 6494001599448057430048) (lf 43433863667727)) (node (lf 130304812884109) (lf 9371909854331165917228) (lf 130304812884109) (lf 130304812884109)) (node (lf 7047028807) (lf 1022413881966198798) (lf 7047028807) (lf 7047028807)) (node (lf 16175145189) (lf 738667311011233804) (lf 16175145189) (lf 16175145189))) (node (node (lf 963870386419851410) (lf 86867861291013) (lf 792724800190939174) (lf 963870386419851410)) (node (lf 33538930286629) (lf 9371864822732938641460) (lf 33538930286629) (lf 33538930286629)) (node (lf 8781587041621250719886) (lf 1022431474957811738) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718383) (lf 6493974567954688507918) (lf 17114718383) (lf 17114718383))) (node (node (lf 52229017165839) (lf 981886979388424220) (lf 7969885255928744820796) (lf 52229017165839)) (node (lf 9224227824150620029082) (lf 1080966172667281466) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 118211661586583) (lf 1130507971886301232) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852565098911132447113276) (lf 6789194534027151147028) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125356406571173) (lf 9371783745845017919518) (lf 125356406571173) (lf 125356406571173)) (node (lf 140200551768223) (lf 9372026971011221946454) (lf 140200551768223) (lf 140200551768223)) (node (lf 52232641437727) (lf 124808529166416) (lf 52232641437727) (lf 52232641437727)) (node (lf 3178785) (lf 7969840199041750106134) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597579) (lf 3457327) (lf 6789122479731647971354) (lf 1597579)) (node (lf 3288670245) (lf 1080950779504492574) (lf 3288670245) (lf 3288670245)) (node (lf 499745) (lf 1144046255204073568) (lf 499745) (lf 499745)) (node (lf 6510321697) (lf 5903624713299868942348) (lf 6510321697) (lf 6510321697))) (node (node (lf 1450125) (lf 3514795) (lf 8117396142730743578656) (lf 1450125)) (node (lf 97318524477583) (lf 8043600166933097791534) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698504387) (lf 1022408384810631188) (lf 14698504387) (lf 14698504387)) (node (lf 1859787) (lf 846753702068322316) (lf 1859787) (lf 1859787))) (node (node (lf 102815008776331) (lf 963857187447488540) (lf 7305757426680649449520) (lf 102815008776331)) (node (lf 846776247694688404) (lf 9372080995515052818484) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16174948557) (lf 1022424878290599968) (lf 16174948557) (lf 16174948557)) (node (lf 1085498367919390896) (lf 7010609502809062080526) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 87421577519247) (lf 1144027563506122780) (lf 1044939574134685758) (lf 87421577519247)) (node (lf 33538661785629) (lf 9298140910026889052236) (lf 33538661785629) (lf 33538661785629)) (node (lf 104576584816600607743361050) (lf 1022438074040942648) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1024113) (lf 7674701299961603538964) (lf 1024113) (lf 1024113)))) (node (node (node (lf 9740205152083657146372) (lf 3440955) (lf 8117360110635189665818) (lf 9740205152083657146372)) (node (lf 11745452195) (lf 9297969755648862617644) (lf 11745452195) (lf 11745452195)) (node (lf 55530505150531) (lf 1130491476795719692) (lf 55530505150531) (lf 55530505150531)) (node (lf 107598678076771388835266596) (lf 7674521151578461880332) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14161207443) (lf 3457393) (lf 7969876233336327274528) (lf 14161207443)) (node (lf 1450033) (lf 8486430111093989425198) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 1022408384944848918) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980517101) (lf 5903624714399380570126) (lf 16980517101) (lf 16980517101))) (node (node (lf 33537051025429) (lf 1080958476085461020) (lf 936845485825196080) (lf 33537051025429)) (node (lf 101717107859607) (lf 8855419040162426601526) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564352197) (lf 1130506871569350692) (lf 14564352197) (lf 14564352197)) (node (lf 8389566565) (lf 6936651393026784149524) (lf 8389566565) (lf 8389566565))) (node (node (lf 6509830169) (lf 139646433230876) (lf 6509830169) (lf 6509830169)) (node (lf 4228341807) (lf 9298122896727891165262) (lf 4228341807) (lf 4228341807)) (node (lf 68725718605853) (lf 1022424880303865918) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178765) (lf 7305604289999667413014) (lf 3178765) (lf 3178765)))) (node (node (node (lf 42333143932939) (lf 3375437) (lf 8117504225823265783834) (lf 42333143932939)) (node (lf 90673421238057828838834188) (lf 7896125292435443646508) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 118211393151171) (lf 124803965763596) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143297191) (lf 6936696424625011425292) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 84022336846697872777953286) (lf 3539325) (lf 792723700679311396) (lf 84022336846697872777953286)) (node (lf 12282405043) (lf 9372080992216517935150) (lf 12282405043) (lf 12282405043)) (node (lf 52232238784527) (lf 1130491477735243802) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449927727) (lf 8117243010447808053262) (lf 7449927727) (lf 7449927727))) (node (node (lf 85837127663781805736280076) (lf 1080962874132037660) (lf 891813887597920312) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665770) (lf 8855364999165921312826) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232775721031) (lf 1022425978204897318) (lf 52232775721031) (lf 52232775721031)) (node (lf 1024123) (lf 6493974571253223391252) (lf 1024123) (lf 1024123))) (node (node (lf 55528894308389) (lf 783713203023888414) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216672815) (lf 8412697199984778100822) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701911) (lf 1022431477910601798) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162391) (lf 8117315072439892623382) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9961593105864873598982) (lf 3178841) (lf 7969741125347505913888) (lf 9961593105864873598982)) (node (lf 8707709976289488486540) (lf 1026915279752134700) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973352521) (lf 1130506870092955662) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 6789194529629104635916) (lf 892971) (lf 892971))) (node (node (lf 5972893719) (lf 1080958476085460999) (lf 7674692302657953431590) (lf 5972893719)) (node (lf 64324987297813) (lf 9371873829932193398836) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 1022438072027676698) (lf 1712209) (lf 1712209)) (node (lf 7584194641) (lf 7674566188674247294990) (lf 7584194641) (lf 7584194641))) (node (node (lf 52228882915351) (lf 1144016568389681180) (lf 8117504244514963456060) (lf 52228882915351)) (node (lf 1548349) (lf 8855473085556978401338) (lf 1548349) (lf 1548349)) (node (lf 118761685827734) (lf 1130517867491098672) (lf 118761685827734) (lf 118761685827734)) (node (lf 139104999932092) (lf 7305703368091958116372) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 88859811084653856798556166) (lf 9298077834343338311710) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1144019321196232862) (lf 1080983764853325914) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 105785658228184424395685918) (lf 1022438076188426328) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178789) (lf 7969849206241004863510) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 106663500726410) (lf 3375413) (lf 7674566195271317061658) (lf 106663500726410)) (node (lf 7046832169) (lf 9371981904228622581790) (lf 7046832169) (lf 7046832169)) (node (lf 401441) (lf 9372026978707803340900) (lf 401441) (lf 401441)) (node (lf 6510223393) (lf 7010429357724455305228) (lf 6510223393) (lf 6510223393))) (node (node (lf 1712305) (lf 3408231) (lf 7969840204539308245024) (lf 1712305)) (node (lf 131403519221903) (lf 8043618181331607306286) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132727140421) (lf 1022421578950361108) (lf 51132727140421) (lf 51132727140421)) (node (lf 1663147) (lf 7969849200743446724620) (lf 1663147) (lf 1663147))) (node (node (lf 120409073868939) (lf 1080950779503951900) (lf 846773493277622320) (lf 120409073868939)) (node (lf 34638441930791) (lf 9297996782744185028662) (lf 34638441930791) (lf 34638441930791)) (node (lf 5839151171) (lf 1130517866417356832) (lf 5839151171) (lf 5839151171)) (node (lf 958547) (lf 7305766415188206534670) (lf 958547) (lf 958547))) (node (node (lf 7010483411371519295630) (lf 1080981565829988380) (lf 936857580453101638) (lf 7010483411371519295630)) (node (lf 103916399665325) (lf 1080976068271931468) (lf 103916399665325) (lf 103916399665325)) (node (lf 121510733373595) (lf 1022421581634715708) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 882786897133862932) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1812062219) (lf 3350935) (lf 7305739400187512029210) (lf 1812062219)) (node (lf 12550758539) (lf 7896026213243641315372) (lf 12550758539) (lf 12550758539)) (node (lf 11953940561512800755716) (lf 1022413881831981068) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 130307497435301) (lf 5903651734897633214476) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1220629) (lf 3424627) (lf 891800693458386976) (lf 1220629)) (node (lf 7583703085) (lf 9371909855430677545006) (lf 7583703085) (lf 7583703085)) (node (lf 130306960629957) (lf 1022420479572934678) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676941) (lf 6936642382528994508814) (lf 15906676941) (lf 15906676941))) (node (node (lf 51131384569883) (lf 918829986595848220) (lf 990888681353740336) (lf 51131384569883)) (node (lf 855785096552530086) (lf 1135007169977778230) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14161584277) (lf 1022431475628900388) (lf 14161584277) (lf 14161584277)) (node (lf 8523800663) (lf 8117243013746342936596) (lf 8523800663) (lf 8523800663))) (node (node (lf 2617548835) (lf 1135033558256893980) (lf 2617548835) (lf 2617548835)) (node (lf 4228309023) (lf 9298140911126400680014) (lf 4228309023) (lf 4228309023)) (node (lf 68725718491165) (lf 124807321206846) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293453) (lf 6125039690877872898070) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9887797121270128132100) (lf 3408207) (lf 990876586725834778) (lf 9887797121270128132100)) (node (lf 97318390292621) (lf 9298077842039919706156) (lf 97318390292621) (lf 97318390292621)) (node (lf 117661570228418) (lf 1022399588314824718) (lf 117661570228418) (lf 117661570228418)) (node (lf 1071983720075411622) (lf 7674566187574735667212) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 100615985488019) (lf 3441023) (lf 7674692301558441803812) (lf 100615985488019)) (node (lf 12550856883) (lf 7600896326860307644468) (lf 12550856883) (lf 12550856883)) (node (lf 100949364644899552838074382) (lf 1022413882771505178) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194343) (lf 6493947546356924235790) (lf 16175194343) (lf 16175194343))) (node (node (lf 18144022454295) (lf 927841584031383580) (lf 990893079400251448) (lf 18144022454295)) (node (lf 94905178124557991190806554) (lf 963872581281824826) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 47834326425623) (lf 1022438072832983078) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072827) (lf 7674566191972782178324) (lf 2072827) (lf 2072827))) (node (node (lf 99517413499043) (lf 9371756724247253647390) (lf 99517413499043) (lf 99517413499043)) (node (lf 105015911309471) (lf 1026938369496318038) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825498701855) (lf 1022438074980466758) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326231) (lf 792716004097916950) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13892837519) (lf 3342681) (lf 6936768493214165762080) (lf 13892837519)) (node (lf 34637904994343) (lf 1144008871808598060) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663051) (lf 1130511268139532302) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 7674638245168773726220) (lf 811051) (lf 811051))) (node (node (lf 3825475609) (lf 1080976068271767559) (lf 8117423167627042734118) (lf 3825475609)) (node (lf 101716973740197) (lf 9371909858729212428340) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843434569) (lf 1044959918455324698) (lf 62127843434569) (lf 62127843434569)) (node (lf 7583965233) (lf 738668410522861582) (lf 7583965233) (lf 7583965233))) (node (node (lf 34636696838159) (lf 1026932871938015260) (lf 972880879913992252) (lf 34636696838159)) (node (lf 8389107771) (lf 9372026955618059157562) (lf 8389107771) (lf 8389107771)) (node (lf 1549291054346977352) (lf 1130524464560963632) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 115457101795695841518534718) (lf 6936804515414115024916) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 127005338427555) (lf 8855364983772758523934) (lf 127005338427555) (lf 127005338427555)) (node (lf 4228358177) (lf 9371972930014716657754) (lf 4228358177) (lf 4228358177)) (node (lf 53332690051105) (lf 124809334472796) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211559) (lf 882787996645490710) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286731) (lf 3391789) (lf 8560226081394077073430) (lf 286731)) (node (lf 126456052375714) (lf 9371909846634584522782) (lf 126456052375714) (lf 126456052375714)) (node (lf 516145) (lf 1080989262411497568) (lf 516145) (lf 516145)) (node (lf 53332689952801) (lf 5903597691702104670220) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 113811198828687) (lf 3490139) (lf 8117360113933724549152) (lf 113811198828687)) (node (lf 91277957943850287122169894) (lf 9372026947921477763116) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893214411) (lf 1130524462279262222) (lf 13893214411) (lf 13893214411)) (node (lf 2056429) (lf 7305739392490930634764) (lf 2056429) (lf 2056429))) (node (node (lf 50029859676187) (lf 1080989262411497479) (lf 990883183795601446) (lf 50029859676187)) (node (lf 103916265447589) (lf 1080962874132398132) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396716465226540220488) (lf 1130500274231050272) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507057856721) (lf 7305703364793423233038) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 86441664369572614550798350) (lf 963883575726948380) (lf 891817186132803646) (lf 86441664369572614550798350)) (node (lf 68723570860061) (lf 9298086866831360507980) (lf 68723570860061) (lf 68723570860061)) (node (lf 1549291054346862616) (lf 1130506872911527992) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 140204511707326) (lf 828743701605318676) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 122887) (lf 3408183) (lf 7010510430214329516058) (lf 122887)) (node (lf 3959791659) (lf 8043564137036567134252) (lf 3959791659) (lf 3959791659)) (node (lf 13356277955) (lf 9372081028500401651824) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 8559955859918876213260) (lf 1892579) (lf 1892579))) (node (node (lf 1812127763) (lf 3359083) (lf 7305766425083811184672) (lf 1812127763)) (node (lf 131403384938639) (lf 7600977388355065577518) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 1022435872601735188) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501029) (lf 8117504218126684389388) (lf 8389501029) (lf 8389501029))) (node (node (lf 981886983751221386) (lf 819749693805658140) (lf 855780692532379696) (lf 981886983751221386)) (node (lf 93696104730989123407855638) (lf 927841585239539766) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 124805307940896) (lf 1728659) (lf 1728659)) (node (lf 2056419) (lf 8117504219226196017166) (lf 2056419) (lf 2056419))) (node (node (lf 855771350710796430) (lf 1080983764853276700) (lf 8560280156475442823248) (lf 855771350710796430)) (node (lf 1135011022429913260) (lf 9371981929517390020684) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1126020317460381850) (lf 1130517868296405052) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3383707) (lf 990873288190951444) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10403045515) (lf 3342661) (lf 8117414153830718210074) (lf 10403045515)) (node (lf 26941055082509) (lf 9371765739143089799212) (lf 26941055082509) (lf 26941055082509)) (node (lf 125358017388738) (lf 1022424876948422668) (lf 125358017388738) (lf 125358017388738)) (node (lf 1892455) (lf 7674539165976971395084) (lf 1892455) (lf 1892455))) (node (node (lf 10182836929063844724740) (lf 3187075) (lf 8117540257918819696672) (lf 10182836929063844724740)) (node (lf 16174686381) (lf 1080959575597514798) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898132620) (lf 1130517865746268182) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 5682272792713718054926) (lf 1957999) (lf 1957999))) (node (node (lf 51129505521677) (lf 1035923578652311580) (lf 8117414170323392626744) (lf 51129505521677)) (node (lf 1515577) (lf 9372026953419035902006) (lf 1515577) (lf 1515577)) (node (lf 120960776290500) (lf 1022413883576811558) (lf 120960776290500) (lf 120960776290500)) (node (lf 15638143161) (lf 6936669407425293664276) (lf 15638143161) (lf 15638143161))) (node (node (lf 12013854883) (lf 6420241643651337650206) (lf 12013854883) (lf 12013854883)) (node (lf 34638576148527) (lf 1135020364117311566) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980353229) (lf 1022431477776384068) (lf 16980353229) (lf 16980353229)) (node (lf 3260687) (lf 7231844335302459260950) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13758734477) (lf 3211601) (lf 7010501426313609642016) (lf 13758734477)) (node (lf 103915728511117) (lf 8043744281021662281772) (lf 103915728511117) (lf 103915728511117)) (node (lf 4899528773) (lf 1022407284896333838) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404901) (lf 6936714439023520940044) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 117658348609682) (lf 86863432089607) (lf 6936768496512700645414) (lf 117658348609682)) (node (lf 6863008549520194945170) (lf 7600977391653600460852) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 131405532684431) (lf 1130507970409906202) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 7674539167076483022862) (lf 16040911055) (lf 16040911055))) (node (node (lf 34636831121431) (lf 1080963973643681820) (lf 8560145037491505184828) (lf 34636831121431)) (node (lf 103916399583387) (lf 9298140900131284402234) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311441748167) (lf 1022420481317765168) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566557) (lf 7674584206371291693076) (lf 8389566557) (lf 8389566557))) (node (node (lf 125355869642914) (lf 837756398552432670) (lf 125355869642914) (lf 125355869642914)) (node (lf 105015642808479) (lf 9371972927815693402198) (lf 105015642808479) (lf 105015642808479)) (node (lf 52232909873183) (lf 1022435876628267088) (lf 52232909873183) (lf 52232909873183)) (node (lf 3408159) (lf 7010609507207108591638) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522861) (lf 6051252716781923729434) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 9371927861033094037534) (lf 3288670247) (lf 3288670247)) (node (lf 499769) (lf 1135033558256894048) (lf 499769) (lf 499769)) (node (lf 53332555800609) (lf 7010402336126691033100) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1450127) (lf 3277151) (lf 7010591498306157215776) (lf 1450127)) (node (lf 105015240155307) (lf 6863008546213539004462) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893198019) (lf 1022401787740766228) (lf 13893198019) (lf 13893198019)) (node (lf 2056431) (lf 7674692288364302270476) (lf 2056431) (lf 2056431))) (node (node (lf 85232590957988797898440714) (lf 837756396002066460) (lf 828759094768107568) (lf 85232590957988797898440714)) (node (lf 846777897163571364) (lf 8855473082258443518004) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 132505178595533) (lf 1130506871300915232) (lf 132505178595533) (lf 132505178595533)) (node (lf 1085498367919587536) (lf 7305739393590442262542) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 88521357582479) (lf 1035941170838618140) (lf 8117540274411494113342) (lf 88521357582479)) (node (lf 4094009373) (lf 9371909871923351961676) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357961290) (lf 1022431476971077688) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1040497) (lf 8117414150532183326740) (lf 1040497) (lf 1040497)))) (node (node (node (lf 335897) (lf 3227961) (lf 7231916395095520575514) (lf 335897)) (node (lf 11611234467) (lf 6862999537914772619308) (lf 11611234467) (lf 11611234467)) (node (lf 14161633475) (lf 1022399588180606988) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 6789077436038792790028) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14161191059) (lf 3539307) (lf 855771896439357472) (lf 14161191059)) (node (lf 8781505959783715651726) (lf 9371864819434403758126) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082829) (lf 1022401787874983958) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389500973) (lf 990868890144440332) (lf 8389500973) (lf 8389500973))) (node (node (lf 33537319477275) (lf 963864884028997660) (lf 891809489551409200) (lf 33537319477275)) (node (lf 101717107957911) (lf 963870382258569270) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569923) (lf 1022413883442593828) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 5903633724897170210836) (lf 1859763) (lf 1859763))) (node (node (lf 6509830175) (lf 126450683084828) (lf 6509830175) (lf 6509830175)) (node (lf 138551150149804) (lf 8043744299713359953998) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332555816989) (lf 1130524465366270012) (lf 53332555816989) (lf 53332555816989)) (node (lf 3260681) (lf 6936669408524805292054) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13624369291) (lf 3260743) (lf 8117423161029972967450) (lf 13624369291)) (node (lf 90671650296583557193433100) (lf 9297996777246626889772) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 56630687948871) (lf 1022435872064864268) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563297027211302) (lf 6051252709085342334988) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1237015) (lf 3441021) (lf 6936768495413189017636) (lf 1237015)) (node (lf 3959857203) (lf 9371981913024715604014) (lf 3959857203) (lf 3959857203)) (node (lf 44535523139599) (lf 137998776385558) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584210991) (lf 7010438366023221690382) (lf 7584210991) (lf 7584210991))) (node (node (lf 51131384569877) (lf 918833285130780700) (lf 855785090578890808) (lf 51131384569877)) (node (lf 12416639157) (lf 8855355991966666555450) (lf 12416639157) (lf 12416639157)) (node (lf 120960776175764) (lf 1022421580158320678) (lf 120960776175764) (lf 120960776175764)) (node (lf 15571026104) (lf 8117261028144852451348) (lf 15571026104) (lf 15571026104))) (node (node (lf 55528894275619) (lf 8855211861385427648542) (lf 55528894275619) (lf 55528894275619)) (node (lf 69823216705583) (lf 9372026966613175435342) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701915) (lf 1022438074846249028) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 8117288050842128351254) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9961448981879698046982) (lf 3424599) (lf 6789149504627947126816) (lf 9961448981879698046982)) (node (lf 6936768500368374268044) (lf 981879283209945132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436416069) (lf 1022418280012775438) (lf 5436416069) (lf 5436416069)) (node (lf 131957033582820) (lf 6789149493632830849036) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1677910037) (lf 1080950779503951879) (lf 7674674288259443916838) (lf 1677910037)) (node (lf 33538930286613) (lf 927840485727911988) (lf 33538930286613) (lf 33538930286613)) (node (lf 1071971074416656526) (lf 1130517866014703642) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040714415) (lf 6936696425724523053070) (lf 16040714415) (lf 16040714415))) (node (node (lf 52231030448159) (lf 102261024309276) (lf 8117459208518689669180) (lf 52231030448159)) (node (lf 9224227824150619963546) (lf 1135009369001033786) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 118761685926086) (lf 1022424879364341808) (lf 118761685926086) (lf 118761685926086)) (node (lf 139104127525053) (lf 6936768486617095995412) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1368103) (lf 7600977379558972555294) (lf 1368103) (lf 1368103)) (node (lf 860289795624386718) (lf 9372081014206750490710) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 69825364418591) (lf 138002668699728) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211553) (lf 8117414151631694954518) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1335443) (lf 3522863) (lf 6936696432321592819738) (lf 1335443)) (node (lf 3825541157) (lf 1134993975838244894) (lf 3825541157) (lf 3825541157)) (node (lf 3825606689) (lf 1144052852273938528) (lf 3825606689) (lf 3825606689)) (node (lf 6510288977) (lf 6493920523659648335884) (lf 6510288977) (lf 6510288977))) (node (node (lf 1712269) (lf 3375461) (lf 828750298675085344) (lf 1712269)) (node (lf 131403519221927) (lf 819750796135940142) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698504331) (lf 1022413882368851988) (lf 14698504331) (lf 14698504331)) (node (lf 1859755) (lf 8560136003903971360780) (lf 1859755) (lf 1859755))) (node (node (lf 120407194820747) (lf 981871586225405980) (lf 7674692308155511570480) (lf 120407194820747)) (node (lf 846777897163456660) (lf 7600896327959819272246) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 131955422773452) (lf 1022425977802244128) (lf 131955422773452) (lf 131955422773452)) (node (lf 1085498367650955440) (lf 7674692289463813898254) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 105014032031895) (lf 981902372551442460) (lf 936856480941473860) (lf 105014032031895)) (node (lf 68723570810925) (lf 9371927886321861476428) (lf 68723570810925) (lf 68723570810925)) (node (lf 104576584825607806998102042) (lf 124806918553656) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1024097) (lf 7969849205141493235732) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1138699) (lf 3473723) (lf 792718203121172506) (lf 1138699)) (node (lf 12550791339) (lf 9371756731943835041836) (lf 12550791339) (lf 12550791339)) (node (lf 55530505183301) (lf 1022407284762116108) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132933) (lf 7969669056758351577100) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 12013756563) (lf 3482023) (lf 882793494203629600) (lf 12013756563)) (node (lf 3288719405) (lf 8855364992568851546158) (lf 3288719405) (lf 3288719405)) (node (lf 114912724033677) (lf 792716004433461270) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177933) (lf 6124985643284297842702) (lf 16175177933) (lf 16175177933))) (node (node (lf 51129237069845) (lf 1135001672419213340) (lf 8560226095687728234544) (lf 51129237069845)) (node (lf 105015642841239) (lf 9371927874227233570870) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564352149) (lf 1022421580024102948) (lf 14564352149) (lf 14564352149)) (node (lf 8389566517) (lf 7305586274501646270484) (lf 8389566517) (lf 8389566517))) (node (node (lf 10625756950164884652056) (lf 1080989262411497500) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228341791) (lf 9371909873022863589454) (lf 4228341791) (lf 4228341791)) (node (lf 68725987057741) (lf 1130517868430622782) (lf 68725987057741) (lf 68725987057741)) (node (lf 3195149) (lf 7674539171474529533974) (lf 3195149) (lf 3195149)))) (node (node (node (lf 42334217805837) (lf 3440973) (lf 936833391197290522) (lf 42334217805837)) (node (lf 90673421238059478307602444) (lf 918828888426643500) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127007486173379) (lf 137998105296908) (lf 127007486173379) (lf 127007486173379)) (node (lf 1071984270166999238) (lf 7010483400919983849484) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 84023517438318590189256710) (lf 3359103) (lf 7674674287159932289060) (lf 84023517438318590189256710)) (node (lf 12550840499) (lf 819754094670823476) (lf 12550840499) (lf 12550840499)) (node (lf 52232104501263) (lf 1022407285701640218) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735119) (lf 675618015739559950) (lf 8523735119) (lf 8523735119))) (node (node (lf 85837127663780156267462668) (lf 1135006070465789980) (lf 8117504242315940200504) (lf 85837127663780156267462668)) (node (lf 94905178124558541550665754) (lf 9298086856935755857978) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232775720983) (lf 1022431475763118118) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040507) (lf 6789122476433113088020) (lf 1040507) (lf 1040507))) (node (node (lf 55528894341157) (lf 8855220868584682405918) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216672799) (lf 8855419057754612645974) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690001951) (lf 1130517868967493702) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211543) (lf 747680007824130070) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10671480971) (lf 3211609) (lf 747685505382268960) (lf 10671480971)) (node (lf 8707709974640019669132) (lf 1035922479141093420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047094345) (lf 1022421578547707918) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 6936768482219049484300) (lf 909387) (lf 909387))) (node (node (lf 2214797333) (lf 1144008871808172037) (lf 8117414160427787976742) (lf 2214797333)) (node (lf 93091568025198314593337380) (lf 8043744285419708792884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535523156041) (lf 1130524463084568602) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584161873) (lf 7969714093854136991758) (lf 7584161873) (lf 7584161873))) (node (node (lf 34636696870927) (lf 927853678659469340) (lf 936852082894962748) (lf 34636696870927)) (node (lf 4094124085) (lf 9298194943326812946490) (lf 4094124085) (lf 4094124085)) (node (lf 118211594469526) (lf 1022435874480783408) (lf 118211594469526) (lf 118211594469526)) (node (lf 1139548160517701820) (lf 7674638249566820237332) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88859811120682653817520134) (lf 7896134291938117009438) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1144019320927797406) (lf 1135026961187078234) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332690051161) (lf 124809066037336) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227941) (lf 8117423158830949711894) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 106501) (lf 3391797) (lf 7969714100451206758426) (lf 106501)) (node (lf 7046897705) (lf 9298239963929923944478) (lf 7046897705) (lf 7046897705)) (node (lf 11806195463340117327904) (lf 9372081021903331885156) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 106389051217826615441096736) (lf 7674512144379207122956) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 936845490254889100) (lf 3424615) (lf 8117414157129253093408) (lf 936845490254889100)) (node (lf 96218744414351) (lf 837765194645454894) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 1022424877485293588) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023323630321834) (lf 8117423153333391573004) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 837756402512576650) (lf 1134993975837704220) (lf 8560136023695180660784) (lf 837756402512576650)) (node (lf 34638441930775) (lf 9371783759039157452854) (lf 34638441930775) (lf 34638441930775)) (node (lf 6107586627) (lf 1022435873407041568) (lf 6107586627) (lf 6107586627)) (node (lf 974899) (lf 7674701296663068655630) (lf 974899) (lf 974899))) (node (node (lf 720663361889681550) (lf 1135024762163740700) (lf 990900775981645894) (lf 720663361889681550)) (node (lf 139100906021045) (lf 1135019264605683788) (lf 139100906021045) (lf 139100906021045)) (node (lf 1126020867820241098) (lf 1130507972691607612) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3260675) (lf 7969930269934786052116) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597722763) (lf 3408193) (lf 8117396139432208695322) (lf 9597722763)) (node (lf 6862972516324592599178) (lf 819749696624312364) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758931139) (lf 1022418279878557708) (lf 13758931139) (lf 13758931139)) (node (lf 1062977070778040516) (lf 6493947545257412608012) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 29139004465171) (lf 3506547) (lf 7969930276531855818784) (lf 29139004465171)) (node (lf 11216124826914795126824) (lf 981880382721572910) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 121509793800333) (lf 1130507970141470742) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676909) (lf 7010429358823966933006) (lf 15906676909) (lf 15906676909))) (node (node (lf 18143888187405) (lf 927837185984806940) (lf 8560280138883256778800) (lf 18143888187405)) (node (lf 855785096552530070) (lf 1144014369366736950) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14832836805) (lf 1022435873675477028) (lf 14832836805) (lf 14832836805)) (node (lf 8523800631) (lf 675621314274443284) (lf 8523800631) (lf 8523800631))) (node (node (lf 11208532131) (lf 1144040757645852700) (lf 11208532131) (lf 11208532131)) (node (lf 8523341879) (lf 9371927887421373104206) (lf 8523341879) (lf 8523341879)) (node (lf 12839492374438441746460) (lf 138001460740158) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3326221) (lf 6493974572352735019030) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9887797121271134789636) (lf 3440975) (lf 6125057710773940551712) (lf 9887797121271134789636)) (node (lf 95119232770189) (lf 9371864818334892130348) (lf 95119232770189) (lf 95119232770189)) (node (lf 126457663250626) (lf 1022401787338113038) (lf 126457663250626) (lf 126457663250626)) (node (lf 1908841) (lf 7969714092754625363980) (lf 1908841) (lf 1908841))) (node (node (lf 118208171532435) (lf 3473791) (lf 7969840206738331500580) (lf 118208171532435)) (node (lf 12282388643) (lf 837768493180338228) (lf 12282388643) (lf 12282388643)) (node (lf 114912858300615) (lf 1022418280818081818) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114734831) (lf 6789095451536813932558) (lf 17114734831) (lf 17114734831))) (node (node (lf 18144022454287) (lf 963870381587218460) (lf 7231979464182001549372) (lf 18144022454287)) (node (lf 105016045559987) (lf 9298122885732774887482) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232641372183) (lf 124805710594086) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089211) (lf 7969714097152671875092) (lf 2089211) (lf 2089211))) (node (node (lf 125905692565667) (lf 6863008537417445982238) (lf 125905692565667) (lf 125905692565667)) (node (lf 140200551866551) (lf 1035945568885276758) (lf 140200551866551) (lf 140200551866551)) (node (lf 52232909938767) (lf 1130524466037358662) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162395) (lf 8560081966206000955414) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13892968591) (lf 3359067) (lf 7010555469509138186272) (lf 13892968591)) (node (lf 26941189316623) (lf 8855464070661142249516) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 1130517865209397262) (lf 5302231115) (lf 5302231115)) (node (lf 614443) (lf 7969786150348663422988) (lf 614443) (lf 614443))) (node (node (lf 5972959257) (lf 131948912312325) (lf 855775194974240806) (lf 5972959257)) (node (lf 101716973740181) (lf 981883681256456244) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192783) (lf 1022407286104293408) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225344864161882050265136) (lf 8117315068041846112270) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 52228882882575) (lf 1035940071326973980) (lf 990895278423507004) (lf 52228882882575)) (node (lf 33539064504365) (lf 9372080998813587701818) (lf 33539064504365) (lf 33539064504365)) (node (lf 12691792317210438467608) (lf 124806381682736) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114808558) (lf 7231952420594004721684) (lf 17114808558) (lf 17114808558))) (node (node (lf 127005875298467) (lf 9371873817837565493278) (lf 127005875298467) (lf 127005875298467)) (node (lf 4228325425) (lf 9371981937213971415130) (lf 4228325425) (lf 4228325425)) (node (lf 53332690018385) (lf 138003474006108) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227943) (lf 7674737329858134196246) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 548875) (lf 3440941) (lf 972859989193064470) (lf 548875)) (node (lf 126456052433063) (lf 981871586628550686) (lf 126456052433063) (lf 126456052433063)) (node (lf 516129) (lf 1135032458745249888) (lf 516129) (lf 516129)) (node (lf 6510338081) (lf 6124958620587021942796) (lf 6510338081) (lf 6510338081))) (node (node (lf 927837191354310794) (lf 3539291) (lf 792721501656055840) (lf 927837191354310794)) (node (lf 91277957943850287122169870) (lf 9372080991117006307372) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980291) (lf 124804099981326) (lf 13758980291) (lf 13758980291)) (node (lf 1941707) (lf 8117396131735627300876) (lf 1941707) (lf 1941707))) (node (node (lf 50031738724379) (lf 1144046255204073479) (lf 6936804530807277813808) (lf 50031738724379)) (node (lf 103916265447573) (lf 1135006070466150452) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716473473078771788) (lf 1022418281220735008) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 132507057856689) (lf 7674638246268285353998) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88521357615255) (lf 981897974504865820) (lf 7969930293024530235454) (lf 88521357615255)) (node (lf 4094074925) (lf 9371873843126332932172) (lf 4094074925) (lf 4094074925)) (node (lf 1777879) (lf 1022421581366280248) (lf 1777879) (lf 1777879)) (node (lf 8523849825) (lf 7010609506107596963860) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 188423) (lf 3424567) (lf 6789194537325686030362) (lf 188423)) (node (lf 3959808043) (lf 783720899605282860) (lf 3959808043) (lf 3959808043)) (node (lf 14161584323) (lf 1022395190134030348) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 5682272791614206427148) (lf 1859779) (lf 1859779))) (node (node (lf 10134659219) (lf 3391851) (lf 7674701306558673305632) (lf 10134659219)) (node (lf 7010555477762724118670) (lf 8043699246124900122670) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939107644646129676) (lf 1022438071625023508) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 936825694615896076) (lf 7315693645) (lf 7315693645))) (node (node (lf 8043618172539877081226) (lf 837764092583575580) (lf 7674728336952530599984) (lf 8043618172539877081226)) (node (lf 93696104730988573316399126) (lf 8855364996966898057270) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14698602707) (lf 137999447474208) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 936826794127523854) (lf 2056403) (lf 2056403))) (node (node (lf 1318945) (lf 1135026961187029020) (lf 1044949469739335760) (lf 1318945)) (node (lf 138551150198964) (lf 9298239989218691383372) (lf 138551150198964) (lf 138551150198964)) (node (lf 1810525) (lf 1022435875286089788) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 5903651740395191353366) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11476787339) (lf 3162439) (lf 846761398649716762) (lf 11476787339)) (node (lf 33538393350157) (lf 8043618180232095678508) (lf 33538393350157) (lf 33538393350157)) (node (lf 1630279) (lf 1022425976460066828) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 7969687071156861091852) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10182836931263069331460) (lf 3219847) (lf 972865486751203360) (lf 10182836931263069331460)) (node (lf 131953275027628) (lf 1135002771931267118) (lf 131953275027628) (lf 131953275027628)) (node (lf 8707854107422429315212) (lf 1022435872735952918) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211047) (lf 5903633721598635327502) (lf 7584211047) (lf 7584211047))) (node (node (lf 51131384602653) (lf 1080959575597105180) (lf 7674701319752812838968) (lf 51131384602653)) (node (lf 3825655861) (lf 9372080996614564446262) (lf 3825655861) (lf 3825655861)) (node (lf 120960776290452) (lf 1022418281623388198) (lf 120960776290452) (lf 120960776290452)) (node (lf 1900760) (lf 7010456383720266088468) (lf 1900760) (lf 1900760))) (node (node (lf 12013887651) (lf 6862963501421172195358) (lf 12013887651) (lf 12013887651)) (node (lf 34638576148511) (lf 1144027563506270286) (lf 34638576148511) (lf 34638576148511)) (node (lf 138553297944780) (lf 1130517868833275972) (lf 138553297944780) (lf 138553297944780)) (node (lf 3293455) (lf 7305631311597431685142) (lf 3293455) (lf 3293455)))) (node (node (node (lf 112161729912970) (lf 3244369) (lf 738678306127511584) (lf 112161729912970)) (node (lf 130304812916909) (lf 963864884700430380) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436416071) (lf 1130493675953225742) (lf 5436416071) (lf 5436416071)) (node (lf 15638257893) (lf 7674584201973245181964) (lf 15638257893) (lf 15638257893))) (node (node (lf 117659959222418) (lf 6442680327) (lf 7674638259462424887334) (lf 117659959222418)) (node (lf 1482805) (lf 918833286473154612) (lf 1482805) (lf 1482805)) (node (lf 1071971074416656582) (lf 1022424877887946778) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040911023) (lf 8117261024846317568014) (lf 16040911023) (lf 16040911023))) (node (node (lf 52229017165847) (lf 1135007169977434140) (lf 882808887366418492) (lf 52229017165847)) (node (lf 105015911276699) (lf 9371927876426256826426) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441748119) (lf 1130506872374657072) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566525) (lf 6936723450620822208532) (lf 8389566525) (lf 8389566525))) (node (node (lf 125356406513826) (lf 8855274911780210950174) (lf 125356406513826) (lf 125356406513826)) (node (lf 140200551833775) (lf 9371981935014948159574) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364451359) (lf 1130522267685158992) (lf 69825364451359) (lf 69825364451359)) (node (lf 3490079) (lf 7305757412386998288406) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3408175) (lf 6125039693076896153626) (lf 1204363)) (node (lf 3825541159) (lf 1026907583170740254) (lf 3825541159) (lf 3825541159)) (node (lf 4094042145) (lf 1144040757645852768) (lf 4094042145) (lf 4094042145)) (node (lf 6510321745) (lf 8117206980551277395980) (lf 6510321745) (lf 6510321745))) (node (node (lf 1712271) (lf 3318163) (lf 7674674284960909033504) (lf 1712271)) (node (lf 97318524510351) (lf 7600878309163263246382) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698537163) (lf 1022405086275698708) (lf 14698537163) (lf 14698537163)) (node (lf 1958091) (lf 7969840193544191967244) (lf 1958091) (lf 1958091))) (node (node (lf 102815008776339) (lf 918821190502694940) (lf 7010609521500759752752) (lf 102815008776339)) (node (lf 846777897163571348) (lf 9371981916323250487348) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14027448525) (lf 1022421579755667488) (lf 14027448525) (lf 14027448525)) (node (lf 1085498367919587504) (lf 7674674275065304383502) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 105014166282391) (lf 1080977167783411740) (lf 972881979425620030) (lf 105014166282391)) (node (lf 8389107757) (lf 981896875395989580) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357961242) (lf 1130517868027969592) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1040481) (lf 846758100114833428) (lf 1040481) (lf 1040481)))) (node (node (node (lf 598041) (lf 3359035) (lf 7305703371390492999706) (lf 598041)) (node (lf 12550774955) (lf 7527082324569524437036) (lf 12550774955) (lf 12550774955)) (node (lf 8338874188302428700867) (lf 1022401787203895308) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 6936651388628737638412) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10403111059) (lf 3285391) (lf 8560145022098342395936) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 8043708253324154880046) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793849541) (lf 1022405086409916438) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315497005) (lf 5534689832924518449166) (lf 7315497005) (lf 7315497005))) (node (node (lf 51129505521691) (lf 94564442800156) (lf 7969930285327948841008) (lf 51129505521691)) (node (lf 105015777091751) (lf 9371909859828724056118) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569875) (lf 1022418281489170468) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 6493929535256949604372) (lf 1728691) (lf 1728691))) (node (node (lf 2214830105) (lf 131948912312348) (lf 2214830105) (lf 2214830105)) (node (lf 1564735) (lf 963883576398102606) (lf 1564735) (lf 1564735)) (node (lf 68725718605901) (lf 124807186989116) (lf 68725718605901) (lf 68725718605901)) (node (lf 3293449) (lf 7010456384819777716246) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7453250302387237781643) (lf 3342663) (lf 855768597904474138) (lf 7453250302387237781643)) (node (lf 90673421238059478307651620) (lf 9371783753541599313964) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98530627489893313900199942) (lf 1022438071088152588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 6493974566855176880140) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 47832447000599) (lf 3473789) (lf 7969786163542802956324) (lf 47832447000599)) (node (lf 3557187603) (lf 9298239972726016966702) (lf 3557187603) (lf 3557187603)) (node (lf 52232238784583) (lf 1044959918186889238) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735143) (lf 7231799294908138962958) (lf 8523735143) (lf 8523735143))) (node (node (lf 51131384569869) (lf 963869282075574300) (lf 7674728341350577111096) (lf 51131384569869)) (node (lf 12416630964) (lf 9371864826031473524794) (lf 12416630964) (lf 12416630964)) (node (lf 1761367) (lf 1130507971215212582) (lf 1761367) (lf 1761367)) (node (lf 15571026104) (lf 693635712783958036) (lf 15571026104) (lf 15571026104))) (node (node (lf 29140078370853) (lf 9371720695450234617886) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216705567) (lf 9372081009808703979598) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690034719) (lf 124807723860036) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227925) (lf 720658410059857942) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9961593097067773902854) (lf 3473751) (lf 6936723457217891975200) (lf 9961593097067773902854)) (node (lf 8707709976289488486564) (lf 8855419034664868462636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5973286981) (lf 1130504671069667342) (lf 5973286981) (lf 5973286981)) (node (lf 893027) (lf 6936723446222775697420) (lf 893027) (lf 893027))) (node (node (lf 2214797335) (lf 918828887084204039) (lf 8117396146029278461990) (lf 2214797335)) (node (lf 31339638464533) (lf 8855364995867386429492) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071971074416623758) (lf 1022435873004388378) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1974385) (lf 7010483402019495477262) (lf 1974385) (lf 1974385))) (node (node (lf 17044242358287) (lf 1080966172666970140) (lf 891816086621175868) (lf 17044242358287)) (node (lf 9224218816401005428890) (lf 1144016568389992506) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 118761685926038) (lf 1022425978875985968) (lf 118761685926038) (lf 118761685926038)) (node (lf 139105000063196) (lf 7010555462912068419604) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 56628540203047) (lf 8043699237328807100446) (lf 56628540203047) (lf 56628540203047)) (node (lf 1144019321196298414) (lf 1026940568519573594) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 69825364353055) (lf 1044959922079203408) (lf 69825364353055) (lf 69825364353055)) (node (lf 3244321) (lf 846759199626461206) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1597587) (lf 3244337) (lf 7010483408616565243930) (lf 1597587)) (node (lf 7046766629) (lf 1144001175227203614) (lf 7046766629) (lf 7046766629)) (node (lf 466993) (lf 9298194966416557129828) (lf 466993) (lf 466993)) (node (lf 53332287299617) (lf 6789068428839538032652) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1450145) (lf 3424613) (lf 7010609512704666730528) (lf 1450145)) (node (lf 105015240155279) (lf 8855256906177794457646) (lf 105015240155279) (lf 105015240155279)) (node (lf 8043708269824413548682) (lf 1022418280415428628) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056395) (lf 7305766414088694906892) (lf 2056395) (lf 2056395))) (node (node (lf 120409073901723) (lf 86867861291036) (lf 7969840213335401267248) (lf 120409073901723)) (node (lf 1499191) (lf 8043618185729653817398) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 1130512368859136032) (lf 1728595) (lf 1728595)) (node (lf 1085497268139327664) (lf 8117414147233648443406) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 105014032031887) (lf 117654187327516) (lf 8560226106682844512324) (lf 105014032031887)) (node (lf 68723570810909) (lf 1026932871938179148) (lf 68723570810909) (lf 68723570810909)) (node (lf 121510733439179) (lf 138001058086968) (lf 121510733439179) (lf 121510733439179)) (node (lf 925793) (lf 8117423157731438084116) (lf 925793) (lf 925793)))) (node (node (node (lf 1006739467) (lf 3506491) (lf 8560081968405024210970) (lf 1006739467)) (node (lf 11745452171) (lf 7527091331768779194412) (lf 11745452171) (lf 11745452171)) (node (lf 11953832472922519257092) (lf 1022408384273760268) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130307766132901) (lf 8117243009348296425484) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14161240211) (lf 3359091) (lf 7674737335355692335136) (lf 14161240211)) (node (lf 62125695688749) (lf 9371873826633658515502) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510062301325) (lf 1022413882503069718) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177901) (lf 6493920524759159963662) (lf 16175177901) (lf 16175177901))) (node (node (lf 33537051025421) (lf 1144008871808172060) (lf 8117540266714912718896) (lf 33537051025421)) (node (lf 100617327796375) (lf 1035927976699232310) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832787653) (lf 1022424878559035428) (lf 14832787653) (lf 14832787653)) (node (lf 7852564533) (lf 7674521155976508391444) (lf 7852564533) (lf 7852564533))) (node (node (lf 1319070) (lf 1144039658134208540) (lf 1319070) (lf 1319070)) (node (lf 8523341883) (lf 981897974907617358) (lf 8523341883) (lf 8523341883)) (node (lf 53332555702301) (lf 1022435875420307518) (lf 53332555702301) (lf 53332555702301)) (node (lf 3244301) (lf 8117261029244364079126) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9887652997285959254020) (lf 3457357) (lf 8560226083593100328986) (lf 9887652997285959254020)) (node (lf 97318390292645) (lf 8486421102795223040044) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023044291) (lf 1044959917515800588) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071984270166999206) (lf 7231844329804901122060) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 84023517546404981246148614) (lf 3383707) (lf 8117396144929766834212) (lf 84023517546404981246148614)) (node (lf 12148170915) (lf 8855256909476329340980) (lf 12148170915) (lf 12148170915)) (node (lf 100949364644900102929465414) (lf 1022408385213284378) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735087) (lf 5903651735997144842254) (lf 8523735087) (lf 8523735087))) (node (node (lf 85837127663781805736230924) (lf 1144013269854748700) (lf 936849883871707192) (lf 85837127663781805736230924)) (node (lf 94905178124558541550600218) (lf 9371873833230728282170) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48934106488855) (lf 1130517866820010022) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 6936696429023057936404) (lf 1007707) (lf 1007707))) (node (node (lf 88253503491431971867082756) (lf 9371729702649489375262) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216607263) (lf 9298140915524447191126) (lf 69823216607263) (lf 69823216607263)) (node (lf 69825498701903) (lf 1022435875957178438) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227927) (lf 6936768487716607623190) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11745222795) (lf 3227993) (lf 8560036935707285307424) (lf 11745222795)) (node (lf 8707709976289488437388) (lf 1080958476085887020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047159881) (lf 1130507969604599822) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 7010555458514021908492) (lf 909355) (lf 909355))) (node (node (lf 3825410069) (lf 1144008871808172039) (lf 7674701309857208188966) (lf 3825410069)) (node (lf 93091568025198314593337364) (lf 963869282746941492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750412365) (lf 124804905287706) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584161841) (lf 8117288046444081840142) (lf 7584161841) (lf 7584161841))) (node (node (lf 52228882915343) (lf 981896874993221660) (lf 8560226102284798001212) (lf 52228882915343)) (node (lf 4094124077) (lf 9371981919621785370682) (lf 4094124077) (lf 4094124077)) (node (lf 1777753) (lf 990888681689284656) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 8117360107336654782484) (lf 2089087) (lf 2089087))) (node (node (lf 88859811120685952419553286) (lf 8043708244528061857822) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 9371806279240076607646) (lf 1144034160576036954) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 53332690051153) (lf 138003205570648) (lf 53332690051153) (lf 53332690051153)) (node (lf 3309861) (lf 855766398881218582) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 172037) (lf 3424565) (lf 8117288053041151606810) (lf 172037)) (node (lf 89464347826477860678582308) (lf 9372026940224896368670) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 4765294659) (lf 9298240003512342544486) (lf 4765294659) (lf 4765294659)) (node (lf 827491) (lf 7969660049559096819724) (lf 827491) (lf 827491))) (node (node (lf 1204243) (lf 3457383) (lf 846764697184600096) (lf 1204243)) (node (lf 105015105904783) (lf 8855274920576303972398) (lf 105015105904783) (lf 105015105904783)) (node (lf 51132727140365) (lf 1022425976996937748) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389533805) (lf 855760901323079692) (lf 8389533805) (lf 8389533805))) (node (node (lf 981871590588432522) (lf 1144001175226662940) (lf 7674701315354766327856) (lf 981871590588432522)) (node (lf 31339772698647) (lf 918834385984782390) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761491) (lf 1130522264463933472) (lf 1761491) (lf 1761491)) (node (lf 811059) (lf 7969849201842958352398) (lf 811059) (lf 811059))) (node (node (lf 855771900802187414) (lf 1144031961552699420) (lf 8117540284307098763344) (lf 855771900802187414)) (node (lf 139100906021037) (lf 1144026463994642508) (lf 139100906021037) (lf 139100906021037)) (node (lf 1126020867820241050) (lf 1022424880169648188) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3416479) (lf 8117504222524730900500) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10403029131) (lf 3547567) (lf 7010609509406131847194) (lf 10403029131)) (node (lf 1417261) (lf 8486322023603420708908) (lf 1417261) (lf 1417261)) (node (lf 125907840311491) (lf 1022420478901846028) (lf 125907840311491) (lf 125907840311491)) (node (lf 1062977070778040484) (lf 6789095450437302304780) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 29139004497941) (lf 3539315) (lf 8117504229121800667168) (lf 29139004497941)) (node (lf 11879702701) (lf 8855419035764380090414) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898132676) (lf 1022424877619511318) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484301) (lf 7674512145478718750734) (lf 16980484301) (lf 16980484301))) (node (node (lf 33537319477269) (lf 963865983540641820) (lf 1044931877553291312) (lf 33537319477269)) (node (lf 828762948696850582) (lf 9371972910223507357750) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832836757) (lf 1022438072698765348) (lf 14832836757) (lf 14832836757)) (node (lf 7986798679) (lf 5903651739295679725588) (lf 7986798679) (lf 7986798679))) (node (node (lf 11476967587) (lf 1135039055815114780) (lf 11476967587) (lf 11476967587)) (node (lf 4228243487) (lf 1026933971449806926) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 1044959920871243838) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 6789122477532624715798) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11610988683) (lf 3457359) (lf 6493992592248802672672) (lf 11610988683)) (node (lf 103915460059277) (lf 927836087681400876) (lf 103915460059277) (lf 103915460059277)) (node (lf 126458200121538) (lf 1130488178395004942) (lf 126458200121538) (lf 126458200121538)) (node (lf 62129454243941) (lf 8117288045344570212364) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 118209782145171) (lf 3506559) (lf 846766896207855652) (lf 118209782145171)) (node (lf 12282388627) (lf 8855274923874838855732) (lf 12282388627) (lf 12282388627)) (node (lf 131405666967751) (lf 1022420479841370138) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 6936669404126758780942) (lf 16175194319) (lf 16175194319))) (node (node (lf 34636831121435) (lf 981884780365135900) (lf 7969849227131725791292) (lf 34636831121435)) (node (lf 105016045559979) (lf 9371909862027747311674) (lf 105016045559979) (lf 105016045559979)) (node (lf 103367511432038939215151174) (lf 1044959919260631078) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056411) (lf 8117288049742616723476) (lf 2056411) (lf 2056411))) (node (node (lf 125906229436579) (lf 819742000042917918) (lf 125906229436579) (lf 125906229436579)) (node (lf 105015911243935) (lf 1080981565830070358) (lf 105015911243935) (lf 105015911243935)) (node (lf 69825364451415) (lf 124807858077766) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375389) (lf 7674674279463350894614) (lf 3375389) (lf 3375389)))) (node (node (node (lf 96217938911371) (lf 3391835) (lf 7305703374689027883040) (lf 96217938911371)) (node (lf 34637904994319) (lf 9371972904725949218860) (lf 34637904994319) (lf 34637904994319)) (node (lf 5167996995) (lf 1022435872199081998) (lf 5167996995) (lf 5167996995)) (node (lf 109412288176133264657432618) (lf 8117360102938608271372) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5973155865) (lf 131948912312327) (lf 8117504232420335550502) (lf 5973155865)) (node (lf 103915996995749) (lf 8855419039062914973748) (lf 103915996995749) (lf 103915996995749)) (node (lf 62127843418185) (lf 1130493677161185312) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192074449) (lf 747675609777618958) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 52231030431767) (lf 1080976068271767580) (lf 1044938474623057980) (lf 52231030431767)) (node (lf 33539064504349) (lf 927853679867445324) (lf 33539064504349) (lf 33539064504349)) (node (lf 1549291054346977304) (lf 138000521216048) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 140204511707326) (lf 7305739396888977145876) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 127005875364007) (lf 8043744273325080887326) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228325409) (lf 9298239996915272777818) (lf 4228325409) (lf 4228325409)) (node (lf 6510338137) (lf 1044959922884509788) (lf 6510338137) (lf 6510338137)) (node (lf 3260711) (lf 891795195900248086) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p37217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b6646287bea5a306d443b92b791821fba6bfcd6b1a9f353c6934d6b8ebe1d746b58c03179e17745f64d6b9ad64adc5eb4d6b8bbe17a45dd4d4f883635fa5bac75d0ec20fbc436cd6b083634422b0d2bf257215844364b1b876e0ef458d486d858619a43a5886d0ec24b441a692d916ea2a8458d83c11a9d4b6604b82c50eba1d841f783b71a22104c1d48d9ca5a318ac3b082c5074a07ac9688a4d15c207541c38d32a5a31d841d292d10f1e29e2968c3771a661e3c0ea8b0690db18ac3ae876116fa0b0c1628a8706ee4b441a6886ca5a31d743b08b7d15a60ecc6118d4f168d21b61d281eb162607546994561a57e1c2c3ae8561012e30543ae875f18061a5c34692d10b9621b45e752d790ca4b5646387b490db023427645618ebe15843c78bf48ac34afc3a2870b0cd21d4439486970d1a1d843c78c0d011a15842f184ed178915865b683b705862b1c1628a790e721b3c2bb922d0ef607b40f788db1676230c19f886d019a161c2b08be0a5a70b0c1f752d19bda186c69352b98d1a4ae4966c66b25792f4e2e68bd29a9f07bc6a752b9a59a4ae2967c2c50e254b363ae92ca9a9f1d743b083ef040e353a965c7890f2a3022964d1d110494b1e2c287ad80661eb443c52c1a5821eaa962c47301fa185c2c2850b258721dc960c8c110cd4afe34692bd8e1e4aee04d870c8feb23043fa48858b0e15ba091c73b0bbe14642c78885112620dc46f83570cee1dea090c123001e04828f1c6d70e76478a95cc75d183a1e3c60352b78bc62eca95ac26507514ace16092b18dc20ab2957c35710721652956c42b08b54aae1a192a9815e0392953c2e305c2494241cc839107e221a3bfc75d0dc61dfa94ac743252948ce3af9232a54b230c43651ad8a4246b2430c89310c147d63ac81070b6247d2951c83f10714a86414889f916a227a94fc75905a20f1c1a9529da3d2232291bc759076248da94dc5190b92163294cc7590212173c2c8523d8c4248f294bc6930e56168a94ac0d1064d4a4e2268648a52310f400d528f8d661dc28f3c5b70d5e01548f3528d825e05047a351bd891214842df85a2a36f1d848db836f237a0b8417192548fbb23143ee528b8f5a00ca8dbc7610d3608e411d91b68ac314642b047a58f4a200a944c6b50e194a1e3708712915322a433f52858dba1df2941c6b7091e498a929c7610e5e0b8417192530b494a061c6911aa4ff08d434e527da4a21a7293dc08509d949e63978546a4ef1d841f086eb0f0921f646b887ca4eb1d8411d811b06dd1e0e36e8782a4e703447fb5271815e03aa91cc76105b648e2937c1371d3d49b63b082db07b60daa935c5230a4a006a934c76107c61e12933c76107c61e02932c0e10685498e36f869ca4c31244246801a8c9b1884326525f87ce1dfa92ec6250c52080a452c7a5114a19fa453c67f050a229c465880ea4b71dac33f88c911ae229292cc8591126202a3d0c7a11109495e465887ea4ab1254929c49300354946245848700351e7e3cf887ea49f005c08f442d809a10b405b801aa483490446d524d8c4e18a400d4857916a215a925c10f0226006a924c6c320ed491e31186b90c7d4916042823507be0ab240ac23505591e8e3d18814a45b1d54916524388120c8a408c8112483230c44e523f844e0a1291ec44d0c9948ee0849020a45b088c1e082b50ef648b4142523987b60da28f1c757044e0f3408391e30ef548de1688352a46b089c168835aa46717043b752318b1a129443e88d710a544fe37d86f5227d48be43e88d71191204e45a8812a45b204c45a88dca457021c914c00f01c9489e10086e70409489610086e710611eb645787aca4470b7c39880b306794886212845ca43f06f40f3521d86620d3a90dc7cd2433231c3f65217815a02ac398521585aa0da2909c2d30679484616982df0195483e397856ca173483c85c84672179483e2348473216d47f632891fca41b06f40f2520b8852121422d52098c46189c2225207a14a11ac85750778ec208bc34e505d841a084c82e5069a40e41dc1059068a40f084410b905ca40b0fb437583f0a40702a4065520184561b0c8ffc4890d3947f6102801908bd430e37b86fb218547ee05b8521023d47e63ae8730908f02a418480ca906306f410247e5918a211a38dc83111961f92338c753105e20dc3d287a1119222142c785910e3619c43b551f7879601ac0c251e18eb2120408391e10f4a20bc43e91f586b21c842c951e18fbe214c8f08152a3e71d6c35c87708cdf19bc3b588c90f4a20bc45b83530cf61c8a337c66f0ce61c8c1a991f19176230c41951ef84a619f425351ed8dda13c28f5c111022a006a8f4c8d7105d1e7e3cf88d8a3cf13dc23e84a4a36b46d42d251e588a6006a129c6af04a5478e8e98356a39b187c39b86a92399478630d84a4a3bf188c31e51dd8fae23043e151db82120d6a8ecc0d1030510fe21f801aa3931d7c8e451d783c2475631184430c8530863c78c20a3a723648e8c8cb1061094e02a8252a39f0b341a951cd83aa18ca8e5c7bf118a218a8e4c48f238f149c2d251c585b60b8410251c38eae04241ab48d591ae23528e0c03f00cd46fe1c680551ca546f62d1872f06dd46ee1c691b980aa054a8dbc5a3236b14b48d9c52f003546c631286e703fe196a8d7c42908c546b62e0859ca357174423e844d09ad) (ReplayFast.packedGroup 6 0x39547ac814b21553766791918b09a246126eacef11f8a05bc80c4dcba03e3f340b78ef69b8f371c0d481ad1361371e50a81b11239370e36f850d0e2536e636f85110e2520be31086d30e8207bc32547a58f4a20ba40dc61f103536a631287be90432084404c8b5101136960d48c8f186236760988cd09b2f40447a981311c9d363e11392369b1707bc63d4d85844e473a3dfc6690f7d352e33486db0e1d206e44a881b0c620bd432e83450e9134e628c85df0b1d34ce699916490bf22d442f4d338c5a457268fcd171ca604c480a4d17825204f47204d099e7e3acc0bb8f6099ff1594398480783aa201a65ecc9b188204f46874ca185ca1cc2642d2a118f5226617a8899116a2082640c22506ee48da403c7370c3e1aa415a8223070e18c412788971186201a3a8c2b50ea131ee1658347064531de348871298e71cbc2a44c6f902620d262cd1f10e453126169834d062130ce0ea8d309853082c6af489da5ca00ca147c28f052e0dc2431c03325ca0172416c69104e11efe36d86568ea3088c14245618c46158231ec89d118621722b0c66b0c79141e2c3856c869722d444c412799fe4afc3468713257215843a881270c5630a40ac80971a361bbc3ca834b0802141c684434b8f2a056404b86ef0696141e3a28093011a141c6198c6310c600dc01288c50f7e01ba1a5c0971a221e540ac875d0ec21bbc684840d1a1a4b4c1628093011a0c5c1d28c3318c60b9c01b802500de1f0c3df88c1118a20b44318509006200bc1a54c298ea2049c95f868d19fe1c4c2b080970eba1d843c48795185231bc6884c29812e346c3af875d0ec21bbc2008d090e8a347c239808d18c6142443188c50f7e31244f581751851312601283b5076601ca614c12119a51d4695f8cff0d1a1c4c61484190ea130a6093868d19fe1c4c95c85610c5630a43a545078a12141c239846708da12646ec8dcb188710942224c298f2a104c203808d18511eae46087ab006530a63ae8761058a31646148db518923692614c025058a1d846218c2902b2058c0ae8d9d197a33941d280af069a038a62cc2c50eba1d846398c7718930e941a692d29887024c3778025185236e46218473006e14248e5806e98530b143ae87610dde4b4c1a6832f03d60e946a58da91a66082c23980fd00421f4e28492c100651d463b08745058a104c1d48d84824f132c95f868d19fe1c4c2b080970cd21d7c3b0875108ba004c00b8c291a361f4c093808d19da31f40ae8ded0c0e31623e9c6692442371c04b8d1b08c2153c22e80190eba1d840ac8c4918ce355c01485870e96379c07e861908de160c43988c50fa64b4c18b833101b23312633c2910405312668d84071b6930a667f868d0e26023495f856119fe1a343898751099619a422e8013002e30a430d8c4918ce3162637c2c307e5319e95f856119fe1a343898751099619a42308c2918de025c3ae87270ec2319c63d856f032a101c6de4c7b8e8a10646cb4c6f899619a4230845d0026005c624861b012e1d74393876109a631646338c7b0ade1d1420c8c6e98f706542038c7698cf06740d080e125a531663ae8789142d31263af876102b2049c62484d302c2317a624cc8902ba33e2614cc2909a6025c0468c629853025c6934751a5724afc2b08cff0d1a1c4c334865d189232843a8487790e61f3646287d28ea31f3426880970eba1d8437782c5012602343a8844d25ce0ea463947cd811a31f426a8dec8ea31ccc352862b0c3e1d4423384d11902318c614861501fa00742c1887710ea230446388670f9a142c24c849f093a32143178c7b112e111446185430032233462c81e50ed604f406382f118cd32863a280971942363c20c8d1a9943025c2678d27011a106495b4c49a57e33fc346871318921d1404b8d8b0832345a624ccff1baa4ae495f85610d1a1c4c39986a50cba18ac30f87510dde376430a8473012e345c07e8de10a9e160c43b88751182231c162809310ce1f34624850b003a127424c849f0c5e370c6ee8897088a230c2a18019119a32840f2876b027a031c1788d389bc3132c6f052e78f120dec5bb48b9919622e439152b79b1e13446374d7b836a4adc3eb4d4f918e1f3267fd2b9257e15846a7870b0cba025404c85130e960d1439986a50c56187c39386990ec235ec2d387690a8e151405d8431088a18bc00c8899116a20849748d1f1a0a30cc686860b060e079c67f827125cd4ba630987890ebe1d745fb85af173d4b9e1228a3114920b3417b4d7ba5ce35ec20d8d22a5cf1d7c2e34de19ad63782972d2d50f51353e38580990a22161c6a747c79032223c3e352e3814203526a7cd6b1a9d4b862268c0e9ad71d746b592dfa5be17242e585cd17694b7e96f8bc70bba2f8a96fc5df0bc62eba6b5c75f0eba35ac5fb9219976e17a45e84d6b8ebe1d744368bad97b217445de486d8ba6175c5d645618d1a1584389886d1ad602646a74d6b8a221d2c2c38d6a954330545fa85df17c11ed690c87b490db1a342b087130d3221b41d7808f055a1d743b08d7f16fa0f045504d7f876e0ecc5694b7587622d1a413c8c3104d28ce1c4838d146521b634685610e2614440478099257e1d14334886d16ea0cc46a787270ade35aa5bac7270d321a345ba82ab040a006422e856d1afd4b7639b88bb918622ec391481d9196207296dc8c110ed)) (q (ReplayFast.packedGroup 6 0x23229b6c7ab0f854dae34d8272a6d30b441aa46718ce20d529b3c7e9110d208e04884c28e47208c3915365887a15129b1c10306a94d8616a830ea6bf427c856902126bb0d84090535b83c24d6635e8642a6af0e743ba535586ee4d4e1128356a6a31bb434e534f845e0da29a6c2d50e614d2e1b7823507e94d260238086a68f08bc90a534584724d0e11d926aa683076c137533f8b62164299ec7e102a54cee3339310a67346b43439232a66f1b8c986532f80220b928dcc5a9020a46e232cc6670caa196434086e7265e080299ac5210a894cce0e081e2a663023c156532f837a18fa996c42508b54cae28f854480ef08dc03b82aca5c70714100525ba42e0bf40655231872e1daa8d5c437108a00ca593c6b90edd2c8611a82b090031e844004a97873a0fb24f0c47d24b51b1659c92e313c246ac7789313261a1e045938a970d021b141d7806b0f2a2d0c3b78b2124614ca615682af04660812993c55f254a2202992c23506d14c8e0228086a643485c065522fa45e1daa98fc6bf0edd4c76057811ca63716a42408892a63316fc98bc5210b394c563758784a6271bac98651b9835646e2988c6bb0886477a45bc4f7116d4c061139300a357176c2ec91ab16894c061c2876b253a0d5a979c85f11054bb635f8770a5c71e3c5a252af8d7e17143b7529b8a3216bc949c4810b19497e347930ca4b71d4c113838524b548de33687489667120c2c64b219106221c42f87e925da2c842e18b3312ca06ac0828184a46b02bc07152318b4e48cc2e2896516662c84082922d890216428fdc5270b3947d6352876aa3c3089c1ad485d90ba4a942af51db84462222274c68f09d146d6212845ea3572c9c778c6e92619206e39b881a9b0b16c48f04a8380562a0a431c01d10c534e63ac92ae9a2f1d5c918466f8ea619ba46bc2bf2601232e31192f2918f0b7c77848c5890247d2091c7590245230e3af91b491831cfc94948bf8dae48b245ec75923b522de36891aa916b1d7c8ae48b38eba497a457c141246d0a3e3b0828e915b04fc68b48ab8eb23612454c02725c5225e3aa8d3891271d5c94d488f878a48d2434c03f23f50d5e3ac83568c5f187c31740c1803e0302324c6210c91076601081d883af00840eb4437804610da21cc0230871016e00e805a80af007402b4059803a016202ec01d00b9035e01380d681ab009c06a40d9804e0362069c02701a5031600f80c480db00940364071804a01c2037c02500dd01ce012807283e700a40f941f5805207d20f8c02903e1031e00f80c68877008c21d41f7805207da061c01f0185113e015844e88a300ac228464b8c42192a402c8cb10091ec646b87b0801b22bc00647ff915e1ffa3dcc8af0f711f1645787c4909b22bc434484b915e21323fec8c10ff91f5e46087d68f9f23043e7483f9182212a415c83f1055208e41f8822901b20fc40647e9907e1fa23f1c83f0fc521c6449887090b3224c42c47e791261f9a3f0c8930fc1222645a88a890f722d445944239186108a40fc8c3103d21ae4618896907720ec444484590762112428c83b10f5213e41d886a908720ec4274819911e20623fbc88f0fed1e6e463879a9083231c42147f9918a1fe2391c8bf0e45200645e87228f6322dc391467f915a19fa3d7c8ab0cfd11e6428847888472104211421f9002087a019c7b100651ea63d780328f4f1ea4019479d8f4e00ca006c79d00191e6e3cd800c90ff2364465887f0b290d4e3ac835286b71d641ad43558eb20d521acc75906b11dae3a9876a8ef71d543bd45918eae16422cac7570b2916363ab858c8b1f1d5c2c745938eae164a318c61f0c6118ce30f8632a5d71adc97551cb8a1a472a6e1c6b51b85049e3ad8126a56708ac95947838eba1e0a947c75b251d4a163ae9284a48b1bb492251c78ebe471a90ac76124291e063ae87808f0b1d743c245a18ebe16822cfc75f0b3d0dc63b083708b4b1d7c2d2459d8ebe16722d1c75f0b4546b63af91ac8ee71d6c3b941c98c520722217c627085d196e312865a8c7f188c31f46418c46190232cc6250cb1195e31286568cab189432a43698ec20da21b5c76106d50db63b0836c86df1d841b746438c46190a3bac75b0ee91dc63ad87708edf1d6c3b752f58ea64bd28dec75f237915863588560a52f1d7c94b51c38bc2042433891c28efb1a14340877ca61f1e5459c530d8eba1df2541c4670fa528a654182b9057628a2541cacf056a2a0a985c45f0c4e10ac39853098e6202e4983452b8d2a08ec11c87310a5314a4295801aa2e345c484c8615213545c630d861922e14c1e34a8693009e4932982d0e5220e0c7c7eb5303a606422c20b907aa607106420d9106a60308ac0478095055620c413852ff89ba4bf6214845ca5f708d41ec82ac8f7f18940ff87bea5f319ac3a352f78d52075412752f58eae1d5460152f38c521a54978c1e704e14bbe20c9084a5db11f427b84d8a5d70b146dc52e9882e106c84a52c1a582175c2e98bb2a5832f142f48be0a57f4b0495f52e78b0e1d2a2b9c5730ade10ac22e52e58a3e1522960c5d70b9a2eea95fcbc50bc62fd295cce9d1f2e04f485552b7892202040275237825204f472451f1869e1d228e7c5370e61472e36f9165890a13b28aec5210e613bc600a80af1bcf080c1a14de19bc205040a28e229bc33e9409e8eac9bbb) (q (ReplayFast.packedGroup 6 0x14cc31c8731037307040f34031806e507c0ec906500a2071c85480311a1e344400c81b9037a0704838873104fa14c42b290ab1bba117c250864500b21fec0f9541f83b241940e390a91a1e3444a0ec535242e1cc418180ca8f7703040018056866f00bc0028009066d076612287bb215e481c23a8471214e428c0478eef006e10940e390a90a8212a40ec8f59014218ac7e184450ad2143c99647bb8f76428ca06c46d214e071ca0690a8a83319b428887f78b0e11823f9c3010e611eee12287bb000600dc777808f214e017602881c7215200bc2a0853d1eb2377485580c3093e1f443dc805c8f77091402881c7215200bc2a0853d1eb2377402b87b70f9e031c17787452119193e196873083b301440e390a90062150429e84a91bba002402b81d90fee1eea254c051038e42a401785410a7a3d646ee833780ae4f5406141c7805e00c423b847308d211bc85790a7214a428c21281c71f86023c04a809b1dde395483e80370952111419b862b0c72132c83290ad048a15540be806f0f861f5c3fa80d500120762254c473214e025472a808f1dde00dc04d907d038e3f0c23790a308d242942128477215e00bc6878d11093212a4259850f08b611742a786450c9e194434e90710fe6506c02d81b9001206ec3db90650fae18e40f280d5046205bc28f801b25ff1cc405a90168fe708fc12290650c72137e0df81e4838f11cc85381c7011e3bba0e3c46f214611cc8539419215612c419b84cb038e00dc04a8e54866f11dc857846f214611a48528425088a18e4832862b08e6429c018845d0c8a194404a809b20e2395483e81bb04fa1fca0e3c1c70f8611bc8518473214e50648558537215a343c688806f00e205640bb9017015e038c398833720e209f404d907c838f11dc857846f214611a4852842508e6429ca0c90ab0962111431c90650c5600c43e787f5038e194483881bb012a026c0ec8e55048a41f20e3d419215611bc8518469214a109423990a70962150c7ac8477215e111431a8537005e343c688922125fe137c34e87310162071c00d80410096395480b80a30262030aa0cc469214a11bc8518473214e5064910850f08e6429c23490a508de428ca0c922109c23bbc26f84cb236a15ac2a792ff084a42b42fa85a708ee42bc2bb8d0f1a22111431a85470e621a7405381c7003600d402590170b1605dc2f8806f111b1f1444647f3848a07cc3f981d8a83700c413e803703e6016c3fdd2d50ff5506685685f5283211cc8538469214a11dc857846f2146109428786670889506623490a508ee42bc3278473214e11bc85184250f0a19448388645215a00c422d808f012a026c77782af1caa41f401b827d15622b242f785e313a601b455e81a101ba1f0c08a801b0ffa06e40f954178096047a3f9c7f90fe5505601b806f00b2504e96a87c0a8233d640178499096a39546ee803701864f5402c540f806e01c2a06c09b20fa502e3a28417211913d601784cb1a1e344423384f508e64294854842508b6153c2b285691f8642b42698eef0e625034a07940b202d503e0179323008a02d40ac801b011a02240e0907d1caa4194122805b0f6e1f5c45485411eb150366888d0f08ce429423990a9084a116c2b28475215e4884398864f0ca2503480b8045016a006c119808d0551503623390a508e642a4212845b215a15a47e1854f005e502e052817301aa02243ea8e5525aa016409c853d21555026396833ea80f123c2d253e5a4c24f92a02c2cb068e0bd2a01c5af0b6625e2a00c4730c2e1f4a9ffca49071e2db29fed26b0a912fbe2e985df17dd4fee01d806ea7f311cc6f753f79bae35643238df8a32f11bc23b8473232d4fd619880e8a7e702e400d4287844e0a1a0ebc1bb03ad098e13181e4a7e30dd41c38389124d2f4e5f28bd317b547de1c7837b071628b2148c32f0522081a38dc3cb044e47dc38d8356a7df1e3c4e053a78ec24e9a9f6c22f06d94fae02a8156a79b0b6c9e653e981824f9e6a787d4a7cb1b9434e53e3807e047a1ebc3d727c31b5c3bd53df903e0bda9eec39d05aa1dc4344836ea7870eec9e153db8f2a2fca9ecc78f18014eb616d83dd275a4eba9ebc78f16f54f563dc87d0a7a70b341ba8354a7a30de41c68a4aa79f25bc9aa8932a79b0f6411a8370a797120425353c1a5164f029e4c87d0fbd4f1e5828c0503aa29da9e2c9c10f1e26ba9e1c0d10e864eda9e0c8790b014efe36093bd873e1dc29ddc1ff068519c60848670a5af4b5c02d48c7918e080c008811ea7634ec461253b98f124e329dbc34705960c929dac121202d4ece1a6939ca7631e243c78c108ce30dec1da8670969b2d4c27b8b4ca75f0f743c253ad8d220dc29d5c79516d54ea63608770a74f0b6c39853a5839610c432153a383aa1cdc31853a18cfa0d6a9cfc38111554e76169830e91671bac459539b85ba080a9ccc34d0e954e5e169834d06194e561158272a72708ac156539184561a729c7c1d505e94e363ca8c128a570b542959214a717120c36c84daa7131e545ef538786c61cc29c2d2610d394e0e33c858ca6e71cd43569372a7031974417537f8d562e6a091c107024548c639a9230a6fb1ab41cc824ea6f71aac917537985aa0dba9bbc1e10c7d4dd60f78284a5434a841915373872a1daa9b8c2d506d54dbe1e38b7aa3b71b648ed47b18f62) (ReplayFast.packedGroup 6 0x17ce16285f299f71a2c67192bd0e561cb43128745243a15bc5ad930b19f651ee6ef8df50aae332a67dcb5b0d161a4c39594710bd22d845a885a5032e13c2471c39f0d820e8433089e511c60f0454e8c9b19c71e345b54c9b80f24aca471c39f12da0e84360881a9117106420b8d0f012e35a240dc0bf1a1e106c6b48265188204ac09e8ce32406326a3ccc2c10e1d19864b687770d1605640d483c3036e343c3c683f316d60b042f9c713012a232a05ec39f0d1602f49868b6e817b1a2c05e930d136502f605e8101020e1a4c39594790b4a2fda05ec68b261a02f227fc4d1150502f636080bd0edd11e667d8dff028205146558c57089302a417bc03f249902fe04b8091119502f61d08b09059a51ec0ac83730d82169c05f82f719a202f49e983af0116112217bcb09059a0bda05fc3a116120b341b986c1017e0bde17b840727a50bde2d3862318122c2439b8833103e11e420c82f688f320dc3d0883510ae188c604872b017604f491992af17ee2e7c3538481094e164c21885190a92161c5f140bf8b4e0e8458482cd28f605641b986c1017e062c0c48449017a4f4a224c68b07662b2404b9392817f169c1d08b09059a51ec0ac83730d8202f49e983b3080a2b2415f8d02817b188c6048625181e240c4808763106e47a48e887a10fc205440a980bd017e48cc9578bf7173e1a9c2408053103616442c981d3039a147428c879b11c621d444587a70f3215fc2f98661089210d427f8478a8f70e7c36081b728f2285c0d48cd124660482a3cc68b261951de44392a306a951d62418590a8e71ba43c254718bbe17345ad4b5996b2174c5b047ad8f5a15f2a37c6810d120ab2a36c6bd23bd51ae24784eca8d315ac39854678fda353c0605465837a078aa31c2e104720da2a30c2010cb52a9628084fd1549517e74990df048a446aa2ec0930136130a411c0991045516e35a851328b3024426247038e121c0c34e5457822e494ca2b5449a8920dbaa2bc11728920dc2929c72f24a5512634d82390476230a38bd449128e1c5c9428948a8ab352c04d94538db619a438654518a9212f42a3544f8d6651361ce8770a6f7147c398529ba53616bc9bd472383aa1c8a38bc78f12851c5638b86810e29230631088c0a4d31ba4934544b81a23f3aa24c7971285494e2d2849524a5511e293856ca88b11f426b5443807e0db2a20c2db06d150fe33286db0e1950f645288028e4750141658722a877148c22254398a9a0c1c3a5543790be135aa1ac75d274b0b4c398424f90ae202425193a5049d50ce1128352a863110c2b05343837a08028ebc72f28324d0c1b747e78d86475a0c1c7e7030550be13b827303b608c400d5213869a484aa16c117237950ae2479316a6ef1af49bb452b8ec214aaa14c84301ca038c2b39427866a1cc2a12c0e507d2039aa11c5152843023c278541f81ce210e05980b10e61002e005800309a201bc22788430f91506e37382a8818b028406244c98d021a3c26144c189921a1c260541985c208e41b75411803a1e72a06c01d004e02843d3940b9a9e3ffa98cc6890d36131237fc7050dfe1a727ffc13d018513be0518129018513a627484ee903300ac0138ffe8f531ea440c82bca5ff0f041d983b91639481e2988730a2cb034c00481f0a15f062c3c050a589124c62851c6e922c913d637583eb0f091376340868f098912e623587aa895b0b4c19d43378dce07fc32b41f38d821dd20ecc4ad09721a720e3c5330e61017607680a102fa030c02e806e806300bc0e390a9006241f404d808d0126429c7778e5508ce11b401b90a5214613d42a0853d1eb237748558337093e01643db87b30f9e4b64061806f013e02840ac80e51f85027605a803f06c60492018c1c7215200c472a940b215e11d404a90a680bb1f3c3e14031a83e076483282b30062005404f81f3013a3bbc04790a708da428c31c805d047e079204ec09f002e01440e390a900d2027426e90a508ca428c29e86392822111226ec5251eb2343c68884dd066e04c497f463b816a1cc226ec015002e117c33384a98e620b640f341f38062027c0078015002e507c7ac81d920ca01440e390a9005e343c68890af240e11d423890a7214614f46ee80c30f964b640478eef006e0cdca0884a9236a4cb4222823f048e1b9426584dd0c76425c038806f215a1a7413c8177047a0d9480b4031a83e076483280510566071c8548031215e11c4851853d0a6637740f947fb8dca195a2b2c0a1018507ce90390af08e2428c2128475214e3d646878d11011e3bbc0f984450c760cdc8da932d0dca137434e81bf00361cc432b80770462080416981e2866f071c854802f0a9e15a48568fc3014205f406193e7115107ce0478eef1eb2071c854850f28224cb405085691f8500c60ec9065038e42a46878d110062429423290a30a6618e439881c1281a079a018c1d920ca507c0e390a91a1e34440f982e70ff6428c018833728421cc219bc72f0aca199c985403183b2419423690a7011e3bbc018941f1eb201440e390a91a1e3444a0c81e50c8a194411f907128421cc429890ab1bba128419b941aa8430764832940d85fe0bec84b840921191fee7ac8051038e42a40178d0f1a2214f42998639084a377439880c703821f440f2801b0f7208fc01a805683e7076483281c72152343c688940d2146)))) (q (q (ReplayFast.packedGroup 6 0x9daa05c0af205204a4a9840df802a005c01580292816444c87280df0ca2117aa05c02b0052444ca9790e4a60b04a407a809f0c2e486c0b0911a887310e4254d5231fad10ee6b28d670e6110e67b6809f1aca359c2549111087211b488a911b013210ec83d4845a05218ee05b863a8877059c236911501da023c04a8f011cea04f401b940b0fda1f043ea81b500de1744a8044399ace359421c9113095244447b680ed004e007ca96801508761e743d587cd0f6e1d14315907b012202640458e75222a3c0402d823f2a6e078a315c09f223603340b3950101a6153c18b91fd260910ee6b38d65095244447b691172a6618ac0768027003e54b404f8033259e2144422843b2a6a41ec09e8e75012a445430b8584aa6b024404c8e75093a4452a99cf6d01da009c00f952d002a079c173953301894ff6007801527f912a60078015095154ce94587d0887354e47b680152a6a444421c953303cd10e6315841f01da009c00f952d0066211421c553988ca4444a9ac00f002a35946b384a98c7249ac254552d9aca359c90b952d2a6a54de16c830eaa6b0054007926b2a5a441c10a90cd041e43946b28d6703ce54d410282df0e6154d6a969107043a199c88e552daa6654b41a75533802a003c9358d651ace0b643985531aa4e41eaa97c6510409519ea3381b4aa5b0b7c6b28d672a571494398552983c651b40f355278262024473a55258aaa446a282c4d10a09548e6b28d67108554860b1815d1fae02bc814551f893a0162a8ec03900b135ee077815b1af60352a8dc49f093a446429e9110a9ab03b4a7994d4aa33061c95455178cd61ac4387551590860392a89c1632a230224780550f86521cc2a86c15902c2059c7eb92a92051542e290859e897300ac25c550983820b92a83c2fb0e61541623384cf0a051eee96a87ba90cb0ca417c834e8183219c43287cf25aa03040018058a35700ac20f91aaaa070bec0f3550182ce52ca277c0f509dd53fe05b8521024953f61839202a9f70104021869ca9f3134c0b5806e8b7b1da42de54dd89a201ba96bc16f04fa01b2967c01f29b9212600f80f908e6537202dc037093a016a420c6b7259d1416236849d006e4b5c282443788ca107c227843710822122272c375076622aa271c3a103e5095627184e50d390936126867304a953de32892fca9eb147c2c38548a9e74f9c061400190964a2c000844ea43706d490d80c2a9e300ec03648ad915a38440968e18817b1b0405e8770a9b7536c0a1812d185d53be137809304e953b6a768d65082a360aa76c40b081e3582a75c0452499206e40d89aaa9d30d34a5154e7967a0ec45b754e59b7618046db4c99993234bc6c182f1192d538e17680f70181538607694d58142034aa69d4d31ba211b46f74c29a9aa30a46a154df81fa03d465254dda5161f4406154db99be04ac61f54d98072015aa6bc5c508893266a6b8c9905d63242a6bc2ed05de34c2a6ac217042234aaa69c47508e237123ddcd4f0f75532ea658c3f027a3262a65c13f2995534618494a2a99f37bc30b8df8a99b00a40128c68a997050c61554c9a99236041068d5ea993086c1088d44a98f1f6406a54c58e1619b2a61c889106a0d62a60cde90df235e2a5fcdfb025e33daa5ec0ef01ea331ca5d8ca490ef035443b857c8f6b1ed40da54bb814e032aa5cc4670f4d52de20d8d809b1b36346c4849d187952d63168d12a96703bc06a54b18056009c66054af8e5615baa56c07b09d952ae0d681b112351846a5586170c2237caa55cde90c1a3792a4fd497293d529633e8592a947188c31481e6a943041ca4cc5c90be714642c740bfa55e482205ed493017a0e8431186290d8217cc05f949d03ce1d1ca5094990a7a5294a5394a92946186c6e254a98c3637baa51c6232945529e30d8d3aa94b188c6948cfd1a26528e3cb862d13695266a5081b12931528604a809b1195526605f9498a93f346430a8d1ca93b188c312866ca9371e5c9f754999a32180c69254978c32186c6f24c858e820ee441781ef190917ce34585f2a92b12c422254938d821dba330c72d0c4a18a419e833f07ca080a05ec6610179329ea498c4f027a329aa49c141028a30aaa48cd211b2610546bc4e019c023484627813d0256329c9018cf29c033804618812f028230bc9018c2a9c03051409c814b19a2480c647481b935a197c4d744799bfe04bc23c466187421b043308e01103609941db8d69083602fc687548f9bde1bec6c0481b9c0219841d086c111960b1440d948d8f1a26baa45c1ef1a99206e1db881aa91317a44fc5487822a044492654858bde2ebaa40c27128fb02241554e018742188c31481e71c021b0434a8271012a51f264ac41b192951f631286230d821a2c389866d0e8e1dbca3e8d711b0234b437a8c050c5a14f46b6547d8c4a188c360868b0e2619b43a383a1017e1dbc20d8cfd1a52430c3118c050c5a14f46894e01a8fa1b043b783a10d161a4c39586250c52189c1328c67243a52043a3853f012e026c04684ed08ba15d491992191a4a38046ef8ccb18a611ac6ae8ca901ea0844a0654838e6e18b417a52198eee4b7c90c54818c461894162866ca8fb1b041d0947ca8ff341c67e82ef191d33ee4718d07082e340a471c41908363582330c6c1073e0e843ad866113ca238c67d947d8e921a2c31186250cda) (ReplayFast.packedGroup 6 0x55ee24185949d9305ac764557986e21a443c250339eee40cc0988e7e9d0f40f4849812b1d0d389609f81431c4955de2408592aae304fc0a18e16aad30e341c48a34a57355a4ab881412571195e33386568acb0f642b25573aae641ea927c013249d4d2e9a5836aaa830f7caa05575a02204dc72755739cea04ac81452b9aae204d48084ddda57237740a081451c3555c67a0812f1ea555a68428f77025240caab0d5692ac22a127c1cf83207a04c4743556f968e0ee4569556d88ae006aab5c68f0b49506e0ff941aaad30aec15a8ad0aacf013401f84c4aacb18ec08f556384e602249c95561857228aaaafc0e30ae955763518250aab74944262555983c6190aaabc89f0c99555616d83db06e1554e1609244a4f71bb493d5551846a0f7c1b8554f890a1ad48e5954d8112131233fc4810cfe222495188831189552e3d08590aa9320d441b88090fc2094420d8152aa8f1adc389554586460a14aa1c81310514d061169340aa8308d490a553f80f613a2a24c117289154f605380e4aa7708cc0fc81c8aa7319741598714aa6f12242d055358e5e0b6492a85a4a4eb0b5493a81190a4e49343e555338b3e16842979531892a006aa96c52d09261672a93c1db0391549636f84ecaa471adc117826eaa4353cca0c54c3844e1b4c3ac94c2aa370e1c15a822325ed544e353861f03aa088c1c988a51006094a9d7d3af0d224d32a88c6e104560b0435b82a9243e09baa86c22f2881540611586b70d3953ce0088015023d537615b8223287a0942a21c22d29dd010603380412885535640688d2a8e30b341bf9362a8670b341be9432918f231c10354018c4a1cc29f2c62527c9486e07a921aa35711948d540018056000296bc0fd2801345e2408d169e0311cc7804d6788ee359a6bdc0a51af506ee10881ba807700ec96b4b59a8e22d62a06c0ef2819232e34188caa6db0b449b654bd81fa52f27ffc0f51ffd500e2d59402a7731e4c9dc451b8916146a9fec0c927f9075e10581d6895b0d3425648c18da22302a1fc6b1287d22a607688a8911f1d64447541187d251ca093c685024d48960de9224a8171bb404282b0a6db08941e48352a69b0f74a2047fb85b21fea7bdc13d1ef54c161609394a53f146469c51df90720d622bfc79f0ef515ee5a18b79078a2b3a017c57b005e15fa8eac02701e61eaa88ed1df03c9444e328845ca2231b7c38890e58d0e13b27ebc6ed09d53c062fe84d30a05359e10e80ff0f55239635b8710853f0a7c34e48558d021a441374845809a012c34e406180c2006a3fdc2d700351fc636f84850d6a1a723eec2d1064e4b241a947cb8ec24d323dcc2d705b249823dac08d23951ec691882cb0f610abe31386250e5611742b642a7855e1a44153462b8c421b1c45245818cce0cda2b2c2db2649147674f814b1f31146e03184a98462013a251d2c1182911fe36d865488770284a6a443981da159213bc33101c5092e22d87fb08bd090601b805883ef1aec8ea41bb850607da06fc1bb03e102b63da805880bb00eca6e400d801a02b4055843a801b09047b6940b0496003488e805d222e11dc06f8f6d2a5a027c967802504ed092e12080af2052017488b8f6d20f6092c982911484973db412080af205241ec094800d223a017488b847701be54b404f92cf004a023c78042419fae092c120911b02ce05f483d827781163c02125c00d223a017488b847701be1f6c428911b0aaa1602120cfd700ba445c06f809f2a4a035202ec0df001a44747b6801f2a5a027c00a8017048241ec125911300ba445423a8277281604f47eb8e75004e544c3ce92d90f9a0354069854f062e116c22f84cb0dca195c100827900e6544213bc00d223a017488a8475048241ec125911301be3db400f952d002e11fc22d84cb08723f5c057902904ee3c04012952126da4fea21cc01f2a5a10e223fc5691fae10e688d8605087109de83d8f6d003e54b403d911b0c0a10e47eb85692a1a239413b4439804e059c13bd28b0fe206d202ec08f1eda090483d824b2226037c7808d671aca210c7eb80951cea00dc00b911b04ee027c02e84cb08b6153ca79950088471bbc28a4277827a025473a41f78c8e07da127d50f069d092e015952d001a447423580df1eda007c120907b25161f4427795268483548c7eb8027001a447404c911508ea037ca9680911cea022ca088f0125b200dc88d817d021b134c03740df9eda03b4254400d801a037c88b80910e8a4c0a06fc00d01be09dc7b6952d013e212404a91148217144c222400d9eda35946b3800d01da210c7eb400d9cea09dc04f8f6d01861f443dc87cb0fba1f3406f8439219a007ca96800f002a005c6b18d651ace4b3c4228499021615dc424846f08d24444889844524d6151c31a85a710861cc47eb80b505be40a4a97803921ca015c0dd824b0482003423f84a3049e215441a84230a36147406a80d7253e0432085cf6d04ee39d442280df013e54b496780c31a9e1fb43e587dd0f9a445c31591112a36445404c907b0a7a446404f8d651ace210c0e38fd7016a40a401c815b021616a40da462b9aca359c232846d2226445404c884320f63f5c3a2862a908b027c06187d10f7235946b380590072211206fc02701be3f5a13bcf6d04ee41ec0949527a05202dc05a843a84ef3db46b28d672a4e2112136c26d0d12)) (q (ReplayFast.packedGroup 6 0xdd44aa53a1a3a2495c9d047998d6e1b843cc56e18dc21c3ab6fc521280d5b7627e8ba6a88b13dca2256338db658ca9c2c6df270921de0798876a7434e842ca56db888a152ab6cc68f098d5a9eb538832adaf040c50456d5adaa053c0a38e54adab42ac0a18e9c970313f42808b8095cb140457256d38b821dcab54c75b2d515b461f781a0acab5ae42f19654aac708acab156c38dda5b0ab67c6ed27255b3611586e105820aa2b65d2a311c220dc3d085190bbe1dec33a8594ad931b8415556c7a4421522b62c10726d15b0e04282aaad831704a8556bf94de041c49956bd820e55de2d89576ad7711642ba52898dbe4a22b5cc6d50bc61deab5bc6d50bd21deab5ac1950ae95ace11582aaad631a1c347870ea67b4cf441b56af83be190ab56c39304460adcacc5675acea4c32aaec2270706015415b83530f4a5572b55c22725395aa63769390ab5f041c50354a585a21d5c08495a72b5e529294ec353253a1daa332c6db0cc95a9e40f82f48d931b2436a8bc2a7bf4f7c46656a587064db2b51c1ef1066209c1915591802a04729c1c079265122ee46688c9117621f49c152898a1a4a22aabc84301d521beaab886e8ccb1ac433254a5a94a0d6a62cc759044a31622e1c4890b85316623e9590917b19f433c8c591179569e1e382d10212569ab50c39d242a1a24a26452b873a14aab4fc6a90f5d5a764228124ad37483419f5699874647cab4bc527274d5a56422811cad271a8c3508a54ad230214376968fa4f61a6c156568d80d20ac244ad1e911295a2e11b82b0ad132304606568782d63c4a332c6650e1d579624195e4ad0b1a4413944d989e61362b41c6b704e15a0639795c309261692a98d52d2a621672b3fc6b704e559f62ef8a00acf712248fd54c38c42530ab39cb9d178a13e46084ae7ace62b9aae1c2dd2b8559deb21967712d959e636083a10ee159de1bd89b0aceb1a3c8e35673960a13e457655a182065682b38c09501261c4ab37c781240a4c32b36c6b30edd59ae1de83b7163159a617f8730a6eb088c15a9374accf235440156658a4e1d7c2b781952c1358248e35663877a2582b30c3bd07822a52b2ed65d071e0e344d8565f80aa397c2038e9c914f188436981ef114d597653c8391125d596e2f68bd0acb30f94a88564dac5229dc15a8ac495bb593456e838b16d9590e1c8837916d94ffeb2193feacaf045caa8548983de1932a42d4850bda5222a42d4851401593e36b964e8b87170c8fd56558f3e2ccab29c3c11539594603f804eac97592cb2885ef0bce2edab28cbf70bca2f1a93ec7610d6a1b849e6823503f2043cb09927cac9f1b54558564d86f60dd45834a3194622c1c1c38a7894630e2c1c78a30ac97285c50385e313f15926370927eaa031b84a80564781120672b22c3b707662b223dac7b51b85590e1bd964186ee29e2b1fc11b02324932900c75d0dd64802b1ec3e90f0158ee1ee8780ac731afca26563786ea0de44a8471b82061c6ab1ac39107162542b01d60306e155e61f181172af1553e286954eac671994388559d8d6a1434ace56318a1a58be24284c2ac5b1aac5cb562b87d21e12b14c2bb0572289ab13c10320294fa605080ed27d156de42295b6ac4b052471d5461aada51829a3c3e3268d20364068886ac470de41bb892eac4308bc9a653918d8202f49c8561f8d72190aa33c12928cd58761d989d6ac37122426256198c421b442418888ac2f1b841fa56158e4e1cac3f85613aaaa5846089810f2499583e11182b52b315836a7d8066ac17297415a8aacac1354d4b03c6930e6158161ed9456ac0708bc1d6553585ae54d2b00cac103fe2ff2affc7fb0e611c7e33d871f06a557f60848103135157ee2b1864d019a07b41a155f9869a1d32afbc37106da0b541d655f587fe442aaf9c9cf035224da056c15b015957c644e8240abdb57b485555ef8262397aaf6c361213957ae08b9554abd308d41ef836cabcf0b54aa849e18d561b644f055e58db22222af1c69b04e11ffe0f887ff0fb127564e682b513a95786111959887ff0ffc8914151835204140a840ad807204ac05655df87fa105485553e9a7d2034aa33c0a301ea519aad5c6212b5554ee16e953aabbb123c2d055db90724f4a650c01700323282aecc48f24f5575e08395d2abab0f949dd43ff87fe4212ae9c3b3044e0d5aae8c89f1181573e354862eab9b0de4112959906f201549aa840302a5572e1d89368ab93015474855c78c421b4444455c58a4e1cc2ae1c2df0035570692b91d10b2656fe33e8356ab7b1bb4247869cab7700fc09255b983fe0cfaadbc63b024956d688c80931d2156ce12881532b631f8440555af9066164c33c88baab5b041c50655ab8e7e22ea408c2851022192aad4c1ed2815549e16b9526ab4f1d64440888711764a8c33d835aaa4f08b4a9355a5820604244d355a386f20ddc49a55a18bd61c6aacfc013002e0472781c16b1e05567624284c4a3ff1ad48ff559b904e31eaaccc0550d5e09420c2c1a900d617940c255979ede40ac0988e76ab2b3e34748813d2139564e843901102e63ef2ac8c6af1111563e7768fc102fa427aac6c0af04ed562e0a4814b2139562677b8fcd02fa4322ac3d5851fde05ac765558582ce058c78c55839e5a3d840be8eb2ab033984702817d1c5155fe11782d507360dbaabec39b268d) (q (ReplayFast.packedGroup 6 0x170c1f193aa8b87170c4f38b6b0bb23bc45a945c39de2170a501c7951439170e3c085c3238e2e0cb3a8a031425471e3c085c30bd61764986868f0d1649d48e38bdea4eb0d9c45a45c38b86263a5c1c3671705457692688b48b870ebc2e18bcb0f2a2f0a5c1c75f0232046c926915c8b8727ec5e181b70baa2ec42e18b830b6e55e41ce92752c1155e62ea8bb10a4e06a457783890b8257b42cf4a038bb21744501556b822e55e4397956aaeab03b40778f3ea487029c071523f8db20b441d8874303de48f444d88a323a21e8c4158d8f248648fa8c4c6152311550e94a954305114d4e1c19352ad1b07b4b46533f89024cfa6aec62904123572637c6d318dd5d4e35683990ed55d4619d8195067d5d3e44f923cad9704f474553a182ba3c8a1adc5df0a325b2c9d0835b11b25d3633b877aae9721f4abb557b8a3255eaba4c6b324655d1e1668735253948f639f923cae8b1d7c34984952bfd581e3af96070b4958263af85272c115d0e39c877aad471d04b515741a866474cb5b55bf876e177c39d851906f2041c2ca96cb2b7d5a9e2f28590850b1b3441781ef0dee0a12a38c3b528e15a7e30f8759044a5a7a214c65b0852116a637c3c51b1e07bc6378284a73f0b349cf83810e6a5a9ab9fc2e104720dc2b9bc4812e6d5cf6789909702c63f92b9dc223056a229ab9cc4410a955cde2d88591279246ea91ec6d124791c6638c876aae6b124c21757338b761aac918573187c61e0ab97c6d707821deaae2c75f2b895cb60cf972b808a068ab94d6e912e60e445be57278a1e52b25d6d2df1759271615d89c4ac5758ac3459434ae4b17242e88bbaaad755ac3c257238a3204242ca57218da619228edc61f23b54c1635b9304ae3f1a6c25f52898cba4a22b8ec5d91779476e35491daabf71b44226873f2bf55c6e11395e4ae33104c3b557178b9e408242ac6b710aa1c4a699cd3321b121be437856293c316ec4f055d1aba2220a8ffc6e123fd5c4e35a96488aff177c2bf8896830b0efc0c257118dba4b32b87c04526395a3e22f84e6a87f011408e52cd8d624b328c9c5b1232547b624796eca3271abc02a8d1696ef123c8d64b73810a117c8f64b6996d22dcc3c78b7696e74a145b95181810a1bb404c80972d1d459629e84c8910b147c4424b7396d21e5c5b948c780220054092428b83860a2c10047eb90be136a2c2c7d70ffa4592284c03700d90966398863b0b320492060c41b080e104c20c81a7224a45348b1970f0182056412c80930136023474f918b1e46068401b94fd1f3203d40da87eb0fda4b6496a806d00de090402b951f04f2132c6ec8499047e46042129221088a50fc1634427a5b61612196c26128c90966203841b04b24492060c4070836449406082598c36026c8c540c18f02109c203841b224a10648a680c1069e104c8b1970f04b20eb41d1832d0d6626ba196cdbb1b7a023416d93a70ede0cb416394550a121f469a283708a1318ec2cc88c7023e0d0c95588452e261c043a3432d9b7a36ec9e6863b0b32493c08f804d108a592437686e7131e117404d8dd884b31064203914d08364494060834f0826458cb8797111f3203d411f826504ce3a7c12c839f0ede0cb40468f22865b36f46dd803700ae4b543f681b502c605747fb904f065a04842cc873084b3101c20d91250826458c1328e9f04b208fc20c914d01820d3cb8797111f3203d46de8dbb074e0b6c1b8808d1e4600dc02b87b725aa4b6c3f681b502c63fdc05780e50a9e5c4c017918e81830304b3c85090f02109a284c781080e104c8b1841b224a10648a6970f0a120b144e045098f120b144df40c1880e104c8b18419229a106c892970f01820b1c98a89af084f101c20d91250832453420991632e1e031e3c689b281830c1487082f905ce5c3cb888f9901ea1bbc049809b011a3a7c8c580c1231636f46dd80c708e6071c8c740c78dde1f448c9918b003e36f46dd9717041643f439884272e32142443387cf018d5c6626591131bb15c5e791802523161bbc3d587d30f6e132c6ec82412442109424c943f08891f4679180252316007c10b847525161f4406340c1a302127423680c10a155c5642180e2ae27159c39857119b7a36ecb88570f9b7a36ecb878f992e230c1c990570f827a024c74f570d873e07cab85c4810d5e0154252846d2795594611a9650ae13121428684beae0f0e743b9570580ce470411d836e90031d5c98d8519100122661c98898ae071ad4aa8872d254e59229a8c23526a15bde28c85dd16651f8641a883710ae1e843f085b7020e1204b7b85910c0a054ab80c10728eb16b42e59474a79716c49e554818dc208ac1609480adff1b8411582c128fa09cab7ec37906ee24dab7dc481111159263b09648adf31d6c9d2560f871a583aac5c13d2b15568e1bd95a2ab7b1d7cade51ff8ebe47fa005c467001558ce3589632ad6f1cecb5b56318d6a58c29c8c75b2721584e34a9612a7471aa49d155038382540a3d8c7350f615bde24085a90949226635493a303aa2262b7ac0f5259d5bce04681a29bc337848648f6102963982b51c2d12d46363ab78c77d0edd5bbe02a8a62addb02148f6536385a20f1c9b154a5878e5292b75c22706a55b9eb738a6eadd30de41bd89c2adcf59e457f56e58d0e1dd2b61c69b2d85239616088e4ad8b0de4b6256e386f2) (ReplayFast.packedGroup 6 0x336e3a283a4995b30fc6cf849d1b4531c61bd838f149d0e963958548867732b419d976d186653a41a683450d161a543418c7119b609c41d28a8723ee3594389841b0132342a66dc623012e0b0c16283a5145629fc5438a35149e0ecc11386a523ee5d1c9cf8c3f1a160514bb34c718dde1cb43928625047e0e94bb2838f1b6234c461f8745004209146d38d650f2a025c046809b0586342c6388da324ba03f401284731a92082c3d692d70a9e13449858da0995b0cecbb68cdb195a0d34a65833b1866336cb0994e92ed20b14af957698d2a1a0c13895f2a99708fc34a872d0c460eb41b79203299626dc38b880712ad32b666d8c330d2a1a0c2b28cad2c2657cc160839b294609c2656c23f195a1592b01c08f0e25336e19d8c330c4618a466d823f03ca0d341d696031862342c1248cfcac071a2c3419441812e5dfa6d2cc311a06091467e4cdb9b4a0dcc66d4da59b4a0cec34a8683126e53a413a4da586761a543418cdb06e60e441c48a87162609d41398309012e323c0a48c3099b70cec34a86230d0618a466d80971b4a4bc6a5181e5060a09ca6d2c33b0d2a1a0c1388cad2c2651044e78331011632ec638817d1b5d336e34a86230d0618a46858cad07364bc41628c32995b0cec1a683ac86775e0419d8cfa98bb32b462e816319a1335666a8cdb048a30ba19dd7812eee502419d872d061a52ec64c895716260e44bbc8d0a86775024bc0977718661cb4bc282652ed20cecb01839b06c20f6ca5d978912ae36944ed4d9d9b3a323abc4d47f2f0f5e1c87289b2af0f06a48728a16ac0730ccbc297772c055e161d494092eee1cb4bc283ad06225e1c1b0925d06755e1e0538093011a4c1abc2c2c318655e0604b9780aecb188c5438b1316fa0ddcbb28d30af035e0461957839a6235941228c3eaf031a2c341977f81321c4a980c73326015df66b08d2f048a30f2bbdc68b0d061c4ab53c4832d4d5de620c8d82aeef5ddc619868b0c4618a442081e4aeef026461987490e1633eabbacd2d0c5a35b2bb9c4b508895dc63118629058a0792bb7c6250c4e15a422f56038e5a0b04132925d2c060cea085c62702155db632e8c332ed71a2c34192bca8131cb43128629067a319ca0454b5a96a33f2b01c6950e5a1a0c138976905820cfc1f9960301b6066498357698d2a1a0c13882c124b95d9e49b81d5136d5d9660e81d5150d5d8e39f864aaec3303c2d58bfc81030204276575f883635c2baecdd31b821274623575b985a330c24e8cbe98675274a988c330c461894bad8c09181e197c3c98435017a0d34a7488f7161207546a1575b8f2e30cabacc72b0e5a1c940c7818b26115d5e312862708b95b862e48bfaad2f0e8c90193ccac071cb4312862904060cecba883f2a9db53b46858d070812340aabcc6230c5209840f254c18d161a541f9808b0555510ea608dfe986754c4a218c3316f6584c17394a32af202f4af6d3b9184955e63118c1b150a075450f89c1035206dc67e555f83aa2a12619cc332a6352743a44c339866510e1a68b10986754c461982b3068a510c3118c1b05ea2a1417394a30d2a1a0ca77553198660acc1a2944306a2188c60d834d162254c417ac2cd0e6e08940ea92f710420bd2a99cd3f0c5a3732a75c0031ffd30ce6198351069a0e8c1a894eaaa632a14a75c0bd074d30ce1a68c32a8870ddc1bd94429867188c60d86950d06528c588826f06ea30cc5425443950a02f46125407815e53aa9efcd871ad210546874c6b98d605ac68152fb8c461894288866c89b31b8426c50e5835a06c448f48f78f2e29ea47ac8f50c3618648cf48f5a18a185485f489185865b82407c6890d221c3a3cdc6e125f518c611d81132aa91876402880e8af3306c3cb8c08886b30543cb8c2486d7580c1b54433803207f422e42cf8d0243920e6c51f274d05469ef876a80a728d40e694070cba29fc353873702a229ac98d88830696014a0a8c6b30ee20dcc49b81510745014e0298630839b073453581d38b0e1d1a0e6d31b1106217c35981cd15021b6c95e41cd8d6622dc53186df0a221c32029c6b3280e29fc51a81cd03a61cdc30f893703621dc41d183730b5223dc47a865d0cd22a040a88a6b0b924c6c39f8883110e21f4400834b0fc6224416782e90c5e055c21a8433093a014c3cd861d0af21e9a0a8c5a90902126428f92e7069e4e9c0a896130fbe273c43e81050b9e16420a8c51f274e584c90489cf29ea02ec0a85407a80e1e5c5425407964e158429e92f8a7230c1c1a7463d916e18f4460525f8242047429080112a61432e8658647217510a637381ff08524e428f2d52d23d654ca450c6690ca9136635b82c125661c4c03484d890e3146444d88a124ae21c4b7b860b0abd471e047808b203546b68d685d30bbe2fca8d6cbdf0b9a2f525a9c73d077a31ea2e1c5c316a6471c8d691e526722fa42e98c10a3cb46b46128beb24ea497c50f51ada35a30948f29275822e5b028f2c52723ca0b6c93a51e5943e149c3af8c130bb22f348e48119023649348f28730a35b149c8d68117280e5b0460885d7179546b6a21848f235a28742ed8c10a887510c50985d713f5510e2ed85ef17854f5e35e81dd288549d6b4b963f2c0d479617091e52abd497e2ea8c12a38f170c9dc4b5396d64f5c2e1c7810b860f8c5a98b791707497c8d64b538f02))))) (q (q (q (ReplayFast.packedGroup 6 0x14c05f83ef1b0e105c6b44435886a1a0c3b780bd017e1cb4311862903ca57cc1884763abda0aaa21ac0bd063202fc029868b0d2a188c31481e9086a361c69787a3111632ec3b18c1b055633ec0c881b68ec702f43118a7f0c4a2a0405f862903d234bc1618763179132ee31180bd017e18a40f484351a5e0c643d1888b1b0e0da4b4b86230c5202f40f480bf00a61a2c34a8c1b197651f4bbe4cbb8c4602f405f862903d234bc65d83df074532ee05e80bf0c462864bb381a918eb025c6834c71817e1d22445cacb03aa28aa3d1c43506322a2c029888b18361e8a445c623017e2c2c3128b0f16221d8e32f949d1b3110d64458319086a0d1c05f8a8b07be1d240db857999f60b0ca4e443586d202f41d1436986320da46cd80bf1b0615e41a38053017e10d454583df13b6255c0d481b71a1510d6396869506de360c312830d061e584441884348af315e465d80bf1b06014c1f8818f0832342a2bcc0bf1b06014c3128629063e08146a4436986d215e405e956912ae0e1c49b45798af22c4c1c489c28af30e441c5895686d302fc396830f06321a541b4836f0af21d8c1bd8c711b462a8c982879316f515e6396869506320da41b780bf061a15e45be80bd25ad0da61b48579adfa02f4b7443698e5a014c34a857915460da4b0883f48af302fc396830f0152493402280530c4a0c34418868b0d2a0aac15f92d6886b490ca65431980a618943148279041231d41f78d4d03de10d418c8d9b06f60ddc61180bd15010c66312862900a609e41048c7507de35340f780bf1b0e10d418c83732dd620d44048579184602f454089bd2c1e4abc5d245798c4a014c3148279041231d41f78d4d03de15e421a4c75817e1a5439686230c4a31d49ef836f06e6557c0f78c19137a363405e82652afe308c58787330d4a0b2c1a38cdd187a04e409881509b1b4f7c63a872d0d2a0dbcabc955f03de18943118c19017e2a04b4b8b0f0622363418f8625017e1a4c341874b01361504049808d28ba4c1c5d280a72eb5363631281ef017e1a4c341874b01361504049945d1b1a2e92b4bc34703aa34baaf9c53f0e95557e63a82790c4a18a40298209017e351c04b84191a014f7e312862900a609e410480bf27be351c6a683f506c2062c6a4840b1a014f7e63a827900a618940f7961107ea286c4de81a9012e343a63ac279017e014caaf95f32c220fd49ef8d69011609f463a55f380a609e405f86950e5a0dc41fa95f31ac20c7c65b818f19f557ce396869506e218940f780bf04fa0ad4540957f161e0d1c63695ed832233eaaafc6250c52014c13c82091a8a1894314805304f2082405f84171a8d532e65d831f1a9115e631286231832089c16886930e561ccc352929d0b4e16743129760886b2da40f78aa2817f15e405f84348c8f191c6e9548ba9163452a5ac4cb24414fe69fc847708ea37929fcd3f91bf1525623584691bf137be31186272929191e6f786471aa9522e68086471a5115e62bc8c84a72311c423b8dc898371894314820491ef11746e0470bac22554221ac70b2ed610d22bcc70b2ed510d63118629086a522c0f24435886a304c3118c1b27221c2c04b949b0362502221ad3910e161a4c31186830c4a1e4c3cb8579086a303c05e865f11ee024ca2e8c57136601545cf5391a9161c2ca5a95610836014c31194cb18365024af6868b0e561cb439286830c4a1dc40db809101164e0c0c5818f27224c22a65c797057629eaa5ac6231b025dd42bc548b817a3212a04d4b51a514aee20884131a052f2660d955f1621225620d8d128e1718940298629040a1c2ca4e87a38d161a5434182c32c060aaa3a8c6230c4a5312385c7510c4a014c314820525761d1431280530c52081431188950f46275c66d949f179209ec336870b273d275e54c83bb13ad4e7e68186191ae91e8e44a80530ea2492c66d87a325fd492e02986950e5a18a43138a9907622a8c9258370912b1d143a88db70c32336c68747518c4a014c31482050cba0ebc1f783f50ea2336c3d1c69500a61d141a7872b0e5a1e8c2a493fd27220dbc089924c8f47188c3128745293e042e085866c8ea3014c3418625181e2b2459e88950da620bc0f7944d114630544d987a307221d446a4839b14f54aee6078ac9167a0ee4a454cdb8d16188c3418625288219b2642d3b9086930ce31186250cda025cbbd4bc99ab2186468048959612303c5648c8516790cee9d188952865014e3148623067602f461981e50d061dbc34586930e5a014c66d94090e921d2cbb780bf0e165174049808d058613ac5e4853f06212f2619d80bf0e965dbc3148623017a079431292bb18322f245d1975d089a4b9c5f252bb8e921974312939f25762c3c5758af32eba11349738afaa73f4b9c9cf52bb900e075469d8aac99b7014c61986830d164aec3a28c3300a61c2c32e834d06761a0c3b880bd0c46336ca658097293d336e19d80bf19b5532eb4b94ca80a730cc19d86830d161c3c32e87130c52188c05e81e50ee202542898099011e33ec1a683a32c261e6ca6590e51b4a48cc538805314b9532e53d8c091612201c5644d9d9b3a323609e812b19194e7e3128a8114ba29ac531844d2eb94b5e311862903c934ee69d8c35093a34da8fbcc45093e37126d1c6950e5a11241b7972886770cec619809501265dea6d0d4510889) (ReplayFast.packedGroup 6 0xbdc636800881ff0fe46e28dcf0d161a4c39586250c4e06dc0ac808b01fe31e42768ce709a611740868dc10aea32fc2ae8bae87f337146e78073193a17f418c400980123112086cdc51b9e1a2c3499407030e31e427684d313f103fe0398c9d1b8a373c080853f1b9203fc154887325b21f342258cbf014e0fe4926803d006a043463c444b814a325c06a43f9814e022c98340ff80e6327434a868301e603fc65f8d89297653441838d371b3e02446228275026e092449743198a7e3722154cdc51b9e01cc64e84730afa325c04080a7197d02066e78073193a1a2c34986250c4e153c64b8553197e3704a9e846301024932148c16702d632fca038c78817f0a4c92e407380e636243b18d6d00e6105c6c4407380e635b405f8894851f086c25c41d7812a023c6228c79051e00dc02b4073813601ca05fc09900e7075c6b688950632075c03980bb0d1602fc048808b2eb23114098814919ce367c1b0930d298102fe0eb8d6d017e4b54148809118890a461478057006e022c63c428f8c4618a411f824503ca34da0ebc44b011a31e40498c45006e02fc0398d5100520aa46e292d5003e03d40eb813d1a6e090410587ab0fde1f0c1488169051e36ca148c06f09ee06d2147c15918ea057465f958d19cd01ce1548dc500e6306c1998cbf01da0cbc6d98c5b003e4a2c3ec8291196d01ce92e827918360cbc6d98333197e0a3c3ec87c507f235b41498c7902f601cc26584d12eae37021fccc1b065e36cc31182131a6e487c18283f91b3d02fe3ea80bf051f306c199832f062e32fc1478db2817f1f5400f8d51005202fc65f80ed151a1e9c65f86250c4e0aa43d187451ba211ac6e0845d08be13842a78dcf18f205f445447a38e5a1c943128dc908d252bc3d142a999723712147d4e102fe373a05fc7c1017e0a3c6b686250c4e023404d809318f23714622940f0996134447b428f9aa200a400f868b0d2a189431382b3041a0a3c155807d0116023c22e8d131b8a370407a94b8851f35441548db3051e007c3458cbb1ba21fd463880f51a26063c66ed30d07e932ee159949d2ef6026444a4cb988e6534c3a28dc8817f0aa46d9828f0f824874173947904f200ec1fa8159017e06640ca8d1318f2373c67393fb0bae519a65bc4051ad90aa61d782a8851f1a2c65b8331051e36ca546c20b041a34dc6b69579151932de18b87d5197e03b405080d71b9e325e2a786250c4e157422f8dc098eb31d40468c7898eb058c22542918c4a18a4102829124ba0ccc14983171b6632fc63c817b29c131c601482110f4d316e01480271aa20ccc65f4a8d9b3e104c22540bf831e06346d980bf18f1275e3c7803a8feb4e4423587d7aede37023e3c72d2af20c3ca5147638832112e04b8d1283af55e496b8d9f047e050c02b400998f20144012815900120c643b18195031632fc6e78d13014203bc64e81f50f861ff40eb8c1b1aa107d601b86250c4e01bc26584d511ed075e00e87f503ea075c6c441f58fae1cb43928625041e0c7c0fa87ab01b2153c22587a3a61637023b1c09f260d075ea7e8d9f108e480c69b82e70492075a21acc1b05610c666d982a98d160a3e6e787850ef200ea0a8c3bd151902fe312862904f20a0c1048d5080a732ec0ad815d18b500ee0298c1b00760ebc345869500a60a3c15489d70562054418c80bf0e5a0eec2bc89db06e20d1ca038cb90642351a154c03b063210d4147803b075e1c2c925428f86320ee401d4151863200ec1dc815100760ebc029924b13ad054601d83af00a61a2c34a862502a220c4154828f25ad054601d83af00a61a2c34a81510f460a3e1608c9682a3014c60d80bf0e5a0c44186815100760ebc345869505520ac4636828e8af30eec1d889ea82a30c6401d8151086b0ec42bc4151817a0c6401d83af0c4618a4b5081e90776054421a870b13b515e601d8401063200ec1d780bf00a61a2c34a83bb0772101c4f58aa31a0e306c1588d47031a0c8465c4151863200ec1dc8150886b1a54396803b075e0dc418c80bf077610d4b4b9611139d10d6311870b14310a3e14783a8863300ec18c80bf086a101c63a4435880200ea18cc03b075e014c345869506321e8c54c431980a600ec1d786950e5a4bfc1df83712c22278a01dc0bf0d161a0c01d843519f631c4bbf949c8077014c01d868306e61dc418c8b46886b02fc21a8d830832025c68544358076014c21a8b4700a600ec59e86830ede55e405f872d0e96025c29f896903620c44a3f8ad8886b014c01d879516790c661c88968807700ec21a83190af22b4c3ca8ac88af302fc3a480970af100ee05f80530d161a5401d87c719ba0fc465b876299bb00ec05f870b036e33ea385c72d0e1532ee657816f18c132de0298c1a992f02fca984c6d8c52189c02280a900352f261b083a6911757f4ad6891e8f8f1a2c34a87a398360aa21b4c225253900ee31186290076079418c803b0c4a18a4029820906d21e8c20b8d691a8a0fd40c7831f196d1e8e05f8cfa86d328ac05f977d012233ea0a8ca2b0c462b2c05f862903d25a5c545403b8f460c6421a8ad30c462b2c35287330c4a18a4029820906d20dcc05f823f0736252454582cb068e361c6b08d4707ea0d841068cdd111632e40a887931a0e0644636803b0f8e0af20a8c12f02520542445c18f2976341c0948c968f47)) (q (ReplayFast.packedGroup 6 0x262a038c071006e15c2038c4510c46189c222849900e21f0496a80590ae302640488c4a88a309e492e80991aaa09f404b8d708377188c31286271a3237bc2f884451862126400e803700b250543db87b302b24b64038827903764974680827d298a340a0ddc7cf107e0094694846b037634742a08c8f087232bc2288d0701ee08743d544518fae34a423584472916340422882830a9e4fd468741bb88d61ff4012872b0aee359c2a38d0729a233f410b91d5195e029c9218277062e0ccc68781bb1a01112e02e84f30d26111c345806909d6112c2b880091a4214f4a4f89888faf0ccc60d45718122002402e8693088e1a2c03484f309d615c43eb853d0e5615b4a8c888c8ae31a4c27980090d0615c426292088ae3002422386930d1601a427984eb260e15c4395872d0fea027c012853d109233bcb03856d1bea261c4c281770bbe244401d97590f092126004853d1256188c4c584470e5618a42b689850aa632a442481d103ca35022b8c4470e56150405385708feb1a4c34584eb017a264434587890fe9112e02e844a8cbf197c386898e8ae315c4446c54513091f5e34986230d06189c3d1c4c50889112e3078693088e1a2c03484f309d6262202ec00908961e8c66887d70be234643b18d21026a323c2a09209093221b468a805d1a4921b6034884e8faf33446188d9d0272150c69047a38896002404887d70a86002403487d7111a1e8c45486931bde1a2c2758895001237bc29e88f702623134625886d18a523de0048def0a7a328c6548ca510db134443648a9911a14f4395856c912b311c0988c9e911b37bc427c68b0d26189442747a380121f5c6f78ceb00d233a426887a290db154c2fe8bae8f4733a434980091bde1a2c2758ceb0a7a33bc395886d0ada1e8c67b486d8bfa33da3ebc6930c461a0c31387d6909f13b491047c98f922edc2d98bc48f9316e42d68bba80bb05dc02e87c9109e3c04a8285f71be517c631186272ee5112e22580910be11fd6986803a8be3002434986230d06189c2f887d7888a026426247d58b0e46d23e6c86d243117c603480090d161a4c3128def09da48842f88319863237ac2688dde8be3002429e862524421cac2b695190a8a37bc5d7868b0d064c3401d878b176230cc3864545a8f615142a98555198115166eb855d198d112e225806900121a2c349872b0c4a3494647854509da346491084d31a2a17c429e8d1d293e15b43d1c553175d1d8e31186270c6712f422245f18c4a488464785451a323494349872b0b3a34840a585f718621cac2f885750bf702bc17b45458c46189c6f784451a4212d40a58c308a1f1cac31186271b41112e004844b0a1e0264692444b8012150c2258d210132143e2a180a90c461a0c313924d2ace1112225c4490012112c2a086250a1e48842a284d501323452287c6230c4e143c22245458d261cac2d3859d055e15142f8c68b0c4a18a45d7921917822edc2f0803b13f21e1427a83e903162ac41048b2503de34022a2c5f501323472225c6930e56169c2ce80090a8201a434586830c4a13b4262922106320fe42fa85f71bc90fe65bf85b1176d0c6626984d51ba5015ea0980568553155c6bd42918c26051c3b489b083eb029c92641d7a806075c2d685b11739075ea0189b10b522602086c9a70b6a25da07fc5b70b722e4a039c6830edd0026349872b1b9e00246e6859d00e6339c2c580ff188a04e42fc89a081ff0224345869301fe025427640ff98f200246e7872b01fe151408684d50fad04366e780091b9a01cc673858b0d261cac2ce8bb70bf617dc68980991b8903fe0398ce71b9e31e40bb80091b9a162c349872b0b3a18943138cbf192e03fc4ff845d0ae903fe0398091033901ce0398c9d01fe112462240ff80e63274636805101fe1a4c3418009098e31e46e68dcf0d16371427691f70bee134c5bf40ff80e632746368c79001237346e780990136344c6b6816b028a07d43e092d503ad00f63958544801300f40048dcf0132181c689403d9b9e002401e8dc9052201cc64e872b0e5a03fc2c49607012a3114636810d18f10a462a7855301b23702086cdcf0c4a189c08682af175e118c26a8dc0821b373c26580991a2605ac0fa888d0be103fe01e8dc90012373c39586230c5203fc2a7856f055e15b42708c79004a043405e8095188a007404c81e51a2634dc04d92fb01fa35b46e882130fea1eb2086c03d1b9e002407f82af0a1e171a07fcdc90b4e01cc64e80d91b82154c4cb80ff17c2171c25b810d14ce0a44a68874a8523188c5ed86a50e661a54341827506e61dac467834b0c5e19743a3410d8c462f6c352873300e632741cc97531b3e233c1a586330c5e075432e8af7060e1d3207fc997017a171404a808118890366312862708bd02065338055171100f6039853f193900266e78073193a0fe407f8d130012339c0b0803d197e03bc22587db10a20aa418c403d81fe344c6e7800919ce05841fc8073193a029c9268081007a3114095831901fa4b44154408180e63274053924d006a03fc68983f91b8a373c345869318f213b426994f913121f0c29f81af25b60aa46e4400981fe344c1fc8dc51b9e01cc64e80a90a7e372407e8081055221cc96c87cd0012501c9268c79006a53e2004cdc901fa373c1488073193a02a43958cbf0ade52cc06c8a01062e) (q (ReplayFast.packedGroup 6 0x1d3400480391bde01740528d550c2e00b2052c0330002018410b874d0436042c3eb80a482171a5431186830c524bc469640a58c4a18a4101827918360c5c197805d017e53a46488c351a6a32c463281650a124774a70402d814a00b431186291926532461b8c29196604f4a5181e505ce08fc3dd87ed036a058c0468c68814b00b431186290fae324c61b8c2929460794173823f299204f43dd87ed036a1f5c61495791a920fec6a681590d2a1cb4312862918ce4874ac6833118520c141b78cd707da057414b8c6880c300cc000802d0e9a002401c8def27f2017434a86230d0618a4a678cab00c2528c0f282e7060a08fc6d8813f014a315c13987bb0fda21d40da815907f636fc08593f50a9e160a085cccf02c6023464540a5806632ac02e80390e9a000403094a3060a36c4311862904c6103c6c0406180ba002461480a51a86306c197827904260c5c1998dbf1b02333c0b280bf29c2322c3ec87c50a121d8c62b40338012150c01c40219bf2085c69e4001801200e42a18001001200e4010876318990086000805d001200e46f793f929be32943a6802103ea042c677801f0f4e353c6fc8dd709721fbc030813d281a3ffc0da8cc7013e0564a03827718fe05a46db402180c2017400480391bde00046f2874d068a4fe431186250c4e488426584450a86126425e94df194a140c6268021027a219c47387aa8003002401c8def00ba069ca4f80090c4e188c00084990889000601c80091bde4fe401980010482109c2a18c9e884f37bc2a18ca3099e32a2120c039001237bc9fc874d006607d402e80fd003e4b1a02cd4eb00b10876095951c8043007c010801d0b4630aa0fac7cf0fae52c2000c05d01fa00246f7800103ea140c213886683eb00246f7850f1ba5042e094810a800303f42be8879055200046e94033801200e46f7805d0c4618943139221236a132c222854f0a86126425e806101fa15f415488511896328c00e813d11ce00ca085c0a3259d018602e8009007237bca4b4039807201740d880390e56151c02e8061003a051409581431be633cc6d580fd18da53f46418d93004a042c6ff8477043a4b1a085c05d00720514395858b0a8e04ac67981431b5653f40d387512921018601c872b0b16151c030805d189e04bc0a38c2f187e53f461e874d0ea2105461d40398012162c3118627088a042c01c41f1882a30f2085c513293900e608587a30c46189c004858b088a018402e86250c52026c0478241040a20fca64805d00c2042c3d180fd0c46189c004844509321cac2a386250c5200740f894af236a1fd43e787a710c64b5411f8059006a00e492680c9015207a466a41f180ba007407e80a703ea038c01a815900b24b543f681b50c1a37fc6ad847718e1042e3d180090b16188c313844500ba042c0f882418c46189404d85131b0235e4306881a83e3162c047858b021607c4308874c83e30174159810b0f4603f431186270012111424c80612992533441f801d03e2357c63484772be107c602e80610c46189c00484450f46042c41f801d299a0acca64831701fa12641208c8b08ee31c4431879d25aa0ad43fc8059000a07c2120c01d0c4a090413e87b70f661eac96c87f5296a503a41fc6950d160acc1558c4f184e30dc306827d1285042e004810b0b151f0613e87168f471e8c2c587511aea106c02e47a38e5600242c585470c46189c222849900c2313402e884925aa1e8c00e8df9107e1fd49fb8d590f8231c2424c059048200e463f8c6d19dd1f0662686950d061894a5e87c1060e534413a8da71a7a0924498483f8b160184626805d0c46189c0048445093220fc0478c7e907f189431482410f664b64101820504f214240b481631b6e0ce466347a38c46189c00484450932017431292210cbe132c63f8df502d65052308c68b0d2a18943148203040a0cbc04d93308b4730d4a688c3c8b17002431186270d06018434987a28a1f154c6f540618e8e188c3138009088a1264287805d0be2184431285a301fa018491091b50892132c2a791c9055237a4675812f1342162c6f542a988e6140c961857c80c3168c31186270012111424c850f00ba17c4030883b089233aa030c5a300ba188c3138009088a126428785f10c220184097883b1bd10186080805d0c46189c0048445093217c431286290cda1bbc15480a700c120eea4e86ef2589168e004850f00ba17c430886930e5611242d18cef00ba37cc09789a10b1637d2154d2c519d6374c1548cc28217188c312810a8feb52546eb84771bc51f3e01580291aa51f0607e80fb1b21029692e8c2880e3029443b405d80ba00240388c61011e1f0434986830e8e14f4aa692088f83188c34586830c4a19b404687128f7b1bd4a47407180e2002232fc4e1244116f666d874680e3026403886830a7a4824349945880e330cc3a3405d8012017403886250012132c9108099063115c626585d72c95112e26585d7243106ee0ea8d4080e3189426592211a2a1354692405d80ba002403881bb1a2a112c43644518d161a4c276444b8c46189c68a8445093237bc2f88d2118623494120941502ee05f40c087bd02b233446578d0f107602bc92f976f06c2347468585f50b7906ee04c8009186601a43458693109e13ac6f1868b0c461a0c312845080e30174004844b00e206ea228c98d0cbe) (ReplayFast.packedGroup 6 0xb841179384931748f492096b693031bac371820291d31b3447447998f324d0a382c2cd0e090e061c0974686b71cec1ad457f8e7615fa483c7572e35226639b8898920b1adca4048fb8d6e5bfa3fac4f90fe923e63b0935085eb0df417a47bd89e61ef207fc5ad01fd15c63bb85708af30ef42bc48f78c4a3572479c4852e4d23c60899650909316c4b8540a381462122019c4650065020e248808281bf082c06f48ef87c655aa03ec02700f923b61c6954891d31a8ca6e47b18ea61ec245dc7571175239e3ab95e4830b04140c243ffabbe0ffa471c023235522a61d896c4865b0c2c19648a182fa03b4050855d000e531a1cac399072a255a037c39100dd22561c29362911b4e641ce93b30a7e1dca43bc1ed0ff121d6b1f929690db4844061486b82ba3b4a433c51f0b0e151a431c16902ca3b52427c6130c1e4302425d31b25e622da3ccc6e1106219a43cc92cd2419212609994e2907f023c262483b85a64dea145c6b509de36a431281271a96514c145920b0e05206e123813729b1206626585712c96172c50647c583ae16844d0406f87160e3c49140078f8a212c0378007089d1ffe28f850686830d049cd833c8ff3021437683df164117be2f485ef13fd196636997628b03160432c47f588fa1b2c26b47ef84fe09f487d47ed9e123bf413d8f208fab1f5460a85b713851f562da85bb1365156e2ad864c8f9f1ca4953927e8f7707fca058428802f004c00b81248f671b0c118806304e11e9650b89df079227923d1c1952b19035607980d4810708dc041804e8f3b140427c8b508c7f1ac4335863e8ec75b1441c95768e13088c1c195990f4a363a383c6810f091c1639a83812d551be626a912a8b2714642c946bba9aa094a33fc67f0c2a18647ad467f9f3a186c7ae465f87625a8a328c13d025238f231bc76f0d820e8a319c22718dd18be39b938e8c1b543c39885f185f247c22d1c7570cfd07c635481f08b173dbc73b813d20f9143e17882ef1d05140e2cd812489df1b6c45044b9859610e2131c6b30cd2098c3a444b38cd21d1a23cd483239910e630f92dc884f091c869441f9eba3974098901c87f705dc0b78fce874b3be40b98ec686d34184178908a866f1cbc2a5433386f65b8a152c5d528950a76a3b858e851f3d7caf7901e84c70be43b842418d8609c210ece191eae04ac7a240578d5a0da201bc03700ae142210dc0850dda0f9415682a70d3607fc5b941f18c3e229440192f683870b4cae2407d8052009440c8fd51daa01f410e8e3904c6070c35a86bb241a09047e8900b011a3f6c12288f311e207c4316900309663fea0e1c07d1032086c35881c3051e400c0148fd504c601f410d86b1241a3f4410e8e39093a23bc47c82450c5a3f6c383900a851f00a47ea826300fa086c358920d1fa2087471c88190e121c146218fdb20163fec122862d11e1086e0128ed5051e086c80581f10539086e10d8263043a38e403e80251daa18d431b8ffb1fa212744778245011a3f6a14ec263043a38e447988fb00aa23a210dc26300523f5440c920d0435098e03e86bd0d86009476a881918863fec131828f811e400a131c81900523f5403e86b70d7a090480586c3043a38e40f8849d11f5086e7e88241201607c410d890484831944336421d804a022476a421b8c5a070e6218ffa80fb009476a80291faa20646668ccb011a023c80181c3053a0a84152807900fa3fdc34e94f725fa402c38883370efe07c4362890707aa23b20e1c0251daa023c80180891c7202347ed80291faa206410d8201040e4d0c0e186530ca23f44138900b0e2209140f888f28437009476a808b1f9e02347ed80291faa086c19784151fc5086e0128ed501163f3c0468fdb08063fda0f8c1f10df23f6a10bc10f05c655420f8c025011a3b520dad22727260802085c3c3076a2a8a069d205261a0fc2061c5350e61029616f80b8807b0004218803c80bb0004218805c80c3000421883a480bb1cac2a540598e7a0b441ad4033883e113a004c7ff01a5000602e80610012000429e80330073106c6bc40338066017405280f5003e018400480010a7a15049048499021617c4653821b0072030c3f687ef00b230ec1478c468187017400480010a8214f408585f1194e018405280f5241212640da8159042e353c02c80c3087230ec0f8809f185a100c13b8c40842f017405280f5001200042a0853d021617c465381b5042e184420d821b00ba0184004810b014a03d400f81a70c4a3514638846b1ade197c6358d7c83e3018402e81f11875086e02e8061034e33ec02e800100c21d14a5b4059a5aa353c02c421780c2238c02e410b80c20174baf8625001200042c391b50d061a2c030810b0e221ef45ef8c0b135e017405280f5003e018400480010a7a050423c8d791bb6086c2268a8282175274030977a814b017403080090002150464a40618012000429e92090d261a0c049809b098900e600480010c4a1f52019c61300b9008627793d50439000602e80090c46189c01c8def000211142a18499097a00cc010883b194a04f46264033801200e46f780010c4601740d3949f0c4e535c32e85a7135626c435287330c5e21ac4669718805b188c312977b0cd90086625813d194500063a68001005a37e401082111ab253a460d402d801200e431186270c66000403082110066)))) (q (q (ReplayFast.packedGroup 6 0x26e21e2c2d305aa05640db83c50f1e59bc4e043c5835a056448683c505ae0b6416982d505921acc94782632cda0dcc17c85a70e92038c10292af25ce48cc09089410212173c14e8fa72026403c28c831f12b9250632e815912ee26544af89a301a218f47e1898707da0b0c6dc492b9de224aa49fc5cd132924f617f967923e629f249dc77d0ee1243616a87eb92da1e5c4b7878f250a25ca1e7c1ef0bd611343f543c5879e0b541e282d312b20ee41de871709ea25ca1e7c3c505a624341e74939a4a2130a486c3b1076613d449c490b92b625844b2895d12be258c27e885c921325044a1893b127a24fc4258944879f0ec41e7419b81ce066a1e7c2d3076e25a21e2c2d3121a0f1448483cf078e25a2484c91f0792242a1e2c2d3121a0f141d79314878b0f141e583c712710f1648483c5121524361d782d305aa24344ac83d107aa1c5c98a89729b9b0494b9a801a9b930bf49014dc58a324c9cb7b48f98e1623e26e0d251249120a628c85e10b1d1af631186bd0d391f3e39687ce8fd701ac36c92952a8620a433e87ea80e311cc0384dbf808a012c1564585aa7a16149214db7876a4a6408495da9b6712e453946578dce195a1fdc15d07f5368e76d901102c63ea26d0cf47202e04f47214d9fa1563e5c094904c85cb00441724d9b838a08126ccd2032db5364651e80d114cd03360668dcb02b6058c7734d8d820e0a726c4d0210c3641526c3c6030c0e406a6c1c10713cd35ee44589ea9af304bc0948fa49a9f1ddc5328d4e95b30b341688ad89aeb1f348c54d4f9a9e29b26b7c9970bbe26826b6cab90bbe2af2532cd6d0b9a174c5324d6d94e217245354d69a0a2186c80e4d358a0234d26b3cb5f0b922d9a6b0c13102563d62559c63b1565357eb9681249abb357448b95af13c935766ae896d020a2d826aec10302122682663c9ff198e285c5f185e117ed356e7118e8905de39aa6accd591d5a388c09a8e4a9ab3356482d814b1e9d356609881391f4906960d2808b033d0b9600782e48e3b041c1bf954b0e3935560e081e89aa718ec3988ab3a65e0492365c6cd0d961b1c5594d518292050c7b04d4f8bbe299a57bd4f518861ffa57acaf70b9a174c57a4af795fa177c57b4d4d96122c042e48afa9a8f1d1c22c866c998f331cb2d8a06998f179cb3e4427a8be109c12182491d01109e2138e6a996f1e7cb5c49858bbe178c4c2437d86fa395484b81491eb10df6663813f196d0cee1be833a9a8b186c30c91a09a872b1427c8ab09a83140427b898e9a7b1b3c5064d37935e25e427c89889a6b13e452f4a059d263e3c09e909e8f4b1e941e78a04969b09245a4c62d14e5291e3ce8b4d16d51e763ce8b4b09fa2d224e3c9c7148e04144934d2f9a5e1bec37b90569a5f40c437a90369a3309147474cdb8dee44ca506c38319b5281668c8b3c93ff27fc2ed85d50b9e2f624ffc9ff141a172450249ff8ba617344ff4d19878e2dba689cd1316de2cf41e28ac89a27344c54e83d31631344e1e683c91529341e68391750c0e4262683c6030c36427a681c62319dd0c8e0f6873d0645340628c829c99df2c9c35c875b0e9614c429e87312ab2207e0e0864288f3181c2ff90a886770b3419d94330cba20d4419874f0696207c1a2847894af120494f4a5394a2295c4608a5299d717642ea8bb499d327d44fe8a170ba228124fad4850bb6175c2e989f48f9b4b7c3e649f793ee186430d918693ef42a430a90a68ae315c42e685db13ed339e7dc81631dd11f363e68bad17ed336e11286af0b45335e3578c6899ab2c741658ae286db1a241b64ccf83ca0c32666c6df28d5331eb658f8694ff12b49068c4894fb0b5c0f24a7394fa29fc3c78a729987149c8fc48718e8607bc2268871247933061a6874894fb29f45394353859a0dd41a94cbf89265d1253ed2850f2e29f245cc3bb05961d5c28c80d1117220949db4cbb8da6522265cc0a9023d32de7ac81431c3532c60a48e508c9b1f742ae864c99571e546014ca7a4c207e4a054bd78ba617345eb4aab888e13ba3e2c5d30bbe2fd2158c1ff0561196e18394ba8b0b20eca5d450b8b4e075c5c784990f8a16ec61642e38df6142a004c36f28321cb41719384800b0aec15a8aaa800708342c287c300da000c002800888ab0de46c742b18dca196c22a808507ca0ac411b82332b86006c06d95d4994b0f349f04ca3890216c42c64c9f8cce1d2238ec1070e3932763339246992f041c9a9471d91be20dc1aa87210e39324e2778669088e1d1c2bb855e99231b3cba1471d853a0d5c38e974c991f041c4c94c8b8a2252b2641c6b328a931fe3cb8bea88af172c2e785cd25be27f455b83e501c246c40ff86e72776115cae1807f2d1531861cd8c6098f34c6c08391de98eb47a442947e18d5e015408387e106b113ae242945d011a46d42754c718f2a2fb2635c6af1012215c02a91ee98d31d5cb7d4c67a4d610ba632c66b0e1931860f0822f0d7a53ba62dc66b26ed315e01f811c988f0ef4b2a4c45877a5ada4c5c3d3131530f6404824c986f1cd4a024c35863e4fa244ec20d113a536242ec73f089a1b442ee84830a32217426b4c2d83ae03fc5fa4c278ec21d7c0904bbb8dae15fa5d9c18b036d2e4e5da87871765262e0f7898a9643083410c90ec951b091c1218e6695071b74b0b49a78e6647d24c6c72905c6) (q (ReplayFast.packedGroup 6 0x9ec13f8eb492ef0a841f6495f832a49c24a0c6b52e110f4e1e9895e8c8b174c2e489a888672bd46a643d387a6180c1e986450c2a10cc6fb46458c1e2502219c75f0d2e1a143ad85c70a7a208a1e9cded07a61d7c34b868d0eb6022c2768a9687a737b43af875d0d2e1a343b083d316ce172c2ba8b5687a737b43ae83d31b6a19144bb8433031633b457685cb191d25de3af875d08ad191634b868d0ae90f4e34b868d07a615d604584ec87a737b43af875d07a610cc22bc5cf2e3910ce3af875d12ed0f4e6f68d6b07a61ca41d7875f0eba1c9c34c868d01c249942ba80970866022c6b982ad040631f413f864508ae58021e9cded134625f4590818919da06340c88db51bda1d7c3ae869724f60f4c54d83b1166a041c4b44a9b9bda0f4c662875f0eba1c9c3b08b1d1ace0c84b5d82071aad0f4e3af87610b9a31a458b83d3153531a61e483cd15252cae5b383b116692c866f686970d1a13b44d1c9a30b96175c576c75d0eb61d7c65549a39bda1d7c3ad89a3152f1e1c95f49a392fa1d7c3ae8761177a2d5c4d18c8f19d9268e3ae8b2b0ec22d5c0c583b11b6925f66f6875f0eba1a5c346897d198a022c2768c7d0ae205f44bb497d81c602bc676808b1bda1d7c3ae86970d1a13b463e857102ee25de40c89fc92bf25dc30d895e92ef37b43038d1a92c71a0c34984c292bf180c693495d8602030a4adc24520cd252672e81372039251e7309021026e427a4a0c6031bf924ee1818730926324c4885821321ad24c610a821921a124ae19880e681cb063c072429385260802492c5c3235922b610e81431159248e776901502de3f02485d3f112960ddc49147f7826604dc709421d9a3e0872001c27d00050fee1d283fb02b6058476a47a99b0e362233ac9170f2e246a1d2c67507f60e9233aced71f4e05f481044378832106c7b54343964a00ac1a38aec803f4abc00f402b97822d44558865f164900964a1923f12c1007e1a1801f00561d6c2bb87f70cea242cb7881b709ea3bc498686810d221a3c34586dd0dc61dc429f8373012e0244045804f0b82161c29880250e6210bc3a4963d0ff619b4681839f105e10dc20b8edd1d7204c470544379c123adc0988eda803f5bc421b8675003e08fc3ad87a90e9224ec3b6930d0d161b74371866d0a62190cb348cee8f5310dc485806901224c3401286910d1e013a33ac53d2de110de21b96f08a0b0d3454b44378e961d1c00f823f0eb64a149868781266e1a043458771129224c417c91cf0383190c336401f836e242c034930d0d021a4434786dd0dc61dc404b801f0122013c01286750e8d009698686810ede1dc4345868f0eb61fdc29e87451255007e98686dd09ea1a043b78771012e0dcc371868b0d1e1a44778890b038201a4015875b0e961d242bb87f70a7e17042c3853d0a6202443368731085e58f40278d9b0ff6340c1cf882f086e1bec20b801f1efe385c2828f7c803f007c0768025026240e4282903a804b00947368e85041a09f423387a89143007c098902d204640bc24e820f235510de4508f731ef23dc470a84cf0aba127421b48a1924a39e47408467099e2282492c131205a40d4817846d12791ae67398f6b0262409a0e0c93b012e024403481c10e961d1c35c876d261a1b7437186758cda19d431c89248d7300ac279874b0e8e30cc3ad876f164e1a04360878510ca1cc4a1d943912610706b7887f70aee0dcc04b809100561d6c3b6890b036e13d4778930d0d221a3c34586dd0dc6013c29f85c10b0e14f42988731085e1fecae191f1069e19b46778643073e542441780b10382105c7158f2f02623ea20e0cfab1e6204c4716402b8eb60d0c3fb89410c461ae48f98b270a7e02640db890b012e4c34048808b0d221a3c371804f0a7a14c432186750e6210bc0e0963d1b36006c04f80b1011600ac893912b22663dd4783895b1fb100ae0458091164200ac20b8f0f22ae45448a7895b1f0100ae7fe8fdf1e6e3fe47198fb50056119407b8131259d25061a1875b2de24a1498693370d021a2c3b881b72c7a19b48f8874905f2481a495c53112551fde778930d0dc61fda1a1c091128224ec3a58305069e251ca81921f068648743c0434386860fa40db49478e961d1c4a3876d0c7219d24adc465127925263a5830512621e024a3c76f164e1dcc360830503d5250604b89258e961d1c3ad890b261a1a0434886dd0dc61dbc3b88271124a19b41a7867505f21a2c8e7493d89aa2282498c34f07ba0e8a495c731085e0be4ae191f0924b4e649d683a2924313d4496892b12622494493923f1241242e85781b6905f24244858d37148e3504113897f12fa0ae46374675836e190c18283c5ac7a0d3a131d679127a24343ac82d3078a25844d7892f0d664a3c131863f044a320417c89ad135620d43a486a9113e1974417894324662684b0c82c31b7226221e2d339078a24f448682d312824a3c17c87490cba098c49e890d05ae0b641699285128a19d43c789688ceb19d43c789bc8ceb18fc33a878f126d19d63a0966d0b4e1d641128c81106a20dc44f87a1105e1e3c4a489b7123e1aa4b0c899324c202144a3867511264b9c4cf4947913e18843248c69088e260c2868fd6928b1e3c4d449418eb22594499891b134a32041128377106a1e3c4e08ef109ea263c4a38483056a476c63789b5193a) (ReplayFast.packedGroup 6 0x3b422d7c6fb15cd16ae2d785b513e616ac4f7486b8f262e723f7d2b910d61bec3f7486b8df635523f7c9210fde3d6a417c82f10d50a1e3658aa50f3a5bac41a88130df60a1a529cd3514a52b9e7e48ef302de406a456c15b200920be07f882f15ce0254147c8ad051d2b9e8298f9f025242fa490c141025e3d22450c797122d21ae6b98f01019b3b6c066886b1b9520be37d92b88d7303dc377851509ea1ae46aa89088d73118437782c70aee20bc55282b90ca21ae472788a11ea5242637784f5058e14540ac8909186a0adc49047ef915e2b9a3f6c7ef0fda30b489147bda91e1ef437b8d709e8b57dc1d4434389f214041a14e2da0623dd409490809a87430c6a1410d81fe04324b1d05b02b64022285c50b0a6214f44b187308a17017471641d78282051c0978f44821b075c086850a9ecb1f2c9904f63a17e3e7c09e8ea49e833a6409e8f929e5f3d047b181471e5d3d8e727814f21093d0688c907b028a39d270acf631e8238540a18f6c9ec741ec72781491ea53c96800915521fe3c947a8c0f100053d0609e813f1ce93c1e0ca92a89d2b25d42044e7f8916013a720c2d52e0938967128e411d2204ac8224e498276053c71d4e25825a051c7244a4d87220e345264a5b94b639fc0a281411c2903ee71280fa8ca33a54328812b1c29243e48884f9121d1be637c8f069aab35547608e1d02563d22760c129027a39126aad01b1cb604c46aa4ae995d23b0273fce7f027a3dda25fc6830d2612fa79ed5851f593cee3418693098d29f653e830e9e7301bc49a838712a93cde29e84dc9e634944948836894fb29f418a4f2f828639fa784c36107513c060eb810d134111ae07f905322e604dc75244358d2a10d220ac6ef058e10bc20a846b14521fec0374c2d850643a207fc0ff185a16ec2d98b8e9dfb08b48f24df78e5a1cac6fb4ee38266407a573c1352035029e05380e693db27b457384f913f1000e18f80029dbb0b5c1884edb819a3eda710ce7b027a3dd2326c1ef0c99100e201914a930306f44c04da39b46059c0ad9034915b22bc7a6812b1c411fde7ad81491cb50876456821d0fee589479f4e958ca23d0272cce3f027a3d0a72bce571cb23944727821911c538967128e95027a3e426cec13f02863872646c38b12e130be34086910d1659a41384c2b9b3a30c46468c2b025230ba720c145025e390276ac793136139260a18e489cbf397c09b901e9d8b38dc09e8f3a9d7f396c0a590be8fdf1fbc3f644759c3a05147cf440b866611d41c8838b12951026205840894b7421452d8f529d730c2c1384eb784da39e4a0e4b5d8eba0fa41f18b5c882b10548998f751e0e44ac49e8fd89d6b1a0c34a82749d0b1484a9690a52db525764ae9320977f18ec1b0969c972f188c2a0941d0c852e065c08bbf170213e45cb4e798d061a541394e738eba5452736cf8902524102733c68726d5398e3409684946349ac5184e339cce38cc7318e13029e3d7a733ce67028604fc0a38e209ccf56540a081451c31398e0a6958b1cbd38ce729958b1ead03ee8508f630292398a07bc0fb01ed25d63778d371a8213f44ba4e2d838e1302707c1311cb5382e01f94fe98331b0c2624ae9827a05047074a5b8296393a4f1c61f0c4230624eec57913ba0edc4f14a31ae72006a517ca2f0a0228c2517ca5b145e0e3c5744a5b87160e1c52d4ca1a19a441c1778f6c96532cec27e8b2898cf1a1caf1446b9f1245a48bb8fe922ea3c54235893c96bb14cc650844486d3319c00d42f1ac5244ca0e2c1c504110bae1b48f511eaa0bac7ab42ed85da0bc47c482ef21b50bb617882ed05d63d9223acb6916ba2d5442e8b6485e343547c082f1228506e6a9481b908e9369619587310d2a382a07bc0f71e5a03c47aa4ae793da27c2572c6ef15ce13f45724d81a0fa421c0bf8fbc9a5b50246d28a72987700041368c3b1aca36045a68d2c9c5756147f44e0b855a4972190c31d064243ba704c31d064241b22d7c9f1140e16bc50a4d679ace3bca2dac5a90b6a282a6fcc6892e3d37de05c924c9943189c6504dd79bae056c0b090029beb5194a36921e9be73b8c0b18fb09bdf05ac762440b8816450c2079108938b0ae44e24409a102423c20490989bdb1ba46efc4ed1bb713a4246845e9baf41540b38fb49ba713548a84dd186363eea6d1cfa902c23f6a0b2c15b02ca059c82740fb81ea03ea6aacf5b0a7e42fa20ac4151b4507a66aa81e908eb18a4398441588da11d4894440b8816105488a436986d20bb417790629b9f1464a524db5a10240c40ad8fd89a8b181c6a240f781ee03d40768fbe986b30d47ba4da3a26a11c4893429fa40a0a7c1f64c35a2123f6461a90e69b131bd47ee4d87a86a59ba4f6c50109fa27b26b9c7971ad71e4c50a4d679f9205f48604d5782c6059c78540fb81f603bc7984d4d87f6368a6a1d0810dea422268fceeb1f7a05f48434d1b8f2e2db2512c2bb05722892681c4251886199c22e4c7d8dde31f2511c2b9144533be7ad8f3702c63afa528cd3514aa13f45284cc588224c0a647c6ef0f1a321263eca290f2258a207cc0f501f12a963778aa51a862aa2637cee518d3058c7da4b219b3620c41894af5848a29ca06bc2451691028605080d695db1fec00d81bd06252a6e0b581631e7903e607c80ed1f952a5e07780fd1e71268e05780e692fb))) (q (ReplayFast.packedGroup 6 0x1a3c3488681266e3bc4230878126261d742bb80f7214a4abc0e08285049e0b54143812103160b9429e84c328ba13cc13982f50e8a362407d86f71c290bd616a92af18fa1d22172cef1261a4cdc23080f70eba070412782870f020b5485282850242062c9578dd4850f1cbc34786910d020b9429e84c3085e023c14342e58d1e1a4434084c7107e10f4143ce7f0ff5093e98680f70eba0704852868b0f02093c1b3875d15660fa4090424fa61a03dc3ae81c10e5e1a2c3c0824f01ee4abc1428287050a03dc852930d0d1e1a0477893370aee1bbc3a482e50a7a130c279809b0132087420542e58d1e1a0476784c6850f1e041f181b70fcd0a163ae930d01ee070499b86ef050a0be417f874903ee19b2142c7810eba4c3407b81c106ba4abc1d341c18d16071c74a40f7a61a1a2c3c0931301ee070414282e50a6250d43e583ec850b0704986868b0eba03dc31d8ef10d1e1a0499b84610f020f8c0c582850ee20a1c2908115116a4c5c16b82ed8a7a3732143c5c71ba90a163c081c1261a1a2c07b868f266e1bbc1429339116a4c5c78482f90a7a4d6c91b428586e603dc3c0818b07c658f40e082e7261a1a2c3ae863b1e0e040477886ef0a2a1a041d79313266e04940088201050a14c429e85c70e6259a4321967905920be416387490cba0a1c48487972c5238842da42878f020f8c778933726261b2c1d7879d12ea2a9476a86f3050e2e043ac83550c3e20d4444889f099a294caae879716fd0a1637785150ede24446c48de11ec61e745528ed50c060d5c41a87931026227c5948285181907063c080f71e0e07049898ef126464c34345875d0f020ebc17285a70a621cc41b3812126722f246c481b70dde14546b982ed1ace367471542ed9ae606dc3ce8ae5154a1bcc1bf87051b8e563a172d30d0d1e1a043c093170ede04840db83611ba9070607b87810316065c1f1963d261a1a2c3ae863b1e0e3bc437785150d1e1a44340933708c24c4c0e085310a7a1cc4a8482e51566190c99c8bc929de0b1c17683450e8a0bd420a42ed87c61bbc28a8409194225d20e0d63d261a1a3c348868126263bc43c09337262e11aa07bcef1261a1a2c347868126264cdc3ae82ed0b4e14c429e85a50e6203dc17394350f960b5c2e3941f0402007c3b896792cde0dcc17c86b881ef03dc3ae930d0d160bb429887310d1e169429e86810f024cdc37785c70ee20d741d1966f06521d2421b8261038110de986868b05da14c434785a50b8e007c73985a71de21bbc28a93370aee10dc6aa85b51bae217221bc9ed0df60d0e6d1959281ef1e041f1875d261a1a2c17685310e6258f4a0f81590d1e16942d38ef10dde1454340933708c24c4c2e3801f0ee206741b983a310ca023407b8c2f013e0d0c4ba85b50f2e486c21b43439aaa0d0c3f742eda61a1a3c34886811de21e0499b950b0ede0bb42a585250a66247448886ef0a2a21ac31c96af0dde025c33686f48a6714cc98686810ede542c48ec1b710d7243c6c445338f020bb42a58525284a4c34340950b0d224c4c77893372c7a11ae1f1876f074e37543b783e3074e24440ac86ef0a2a064404b82730dea21ac3a2820718690bb6986868b0eba14cc0e382ed286a1f2ca0f8d87261a1a043b7950b12220b5c16c8ef10dde1454345868f0d221e0499b875d08d6375431cc6ef0322025c02786f5146219b2235c7cb2cd20ea4138808d012e0672176d30d0d160bb43ae81c70d021dbca858ef10dde14543c0891108d618e40db8e3312ea24748294639874e11ae1ae81b71ba90bb6986868b0eba071c340876f2a161a449898ef10f024cdcb1e8b5d283e47c431c87451b360f8c3778515074e53bc435846b05da2422435c3e310d628bc1a14ee58f96048276dc36702410c0e3218303266521ae3cb886a9dab1e741138aa49da31fec1894ecf888619b263ec40b18fa385274ac7310a6228b272fc36718ad30be348868104e230bca844e5785c2006a1e7c3d1079d384605e863a8c1b18343a44df39e82429a6eace331b11249e0a681d7026a40521c7d5a3124e0e3c4b84d978f262b1a328c6511b2d3176396872b2611014e0298c5c915f22bc147812f028a38423f7c7ef0b4e14f46aa86fb0ca23d4c72b8131202130663618c191b9714f4261491d9aba1e4448e95a512e136d63618272945b1a04b6c490da7e20e3451647e7843a3622205d2af0dde19b4981840b0fce0c3cad1890c9b131e5c76a4c698d1e1a0404c80911e6e208a573cae71b1205746344d899dca056c7684d71883616d26a6c60f09362e72456c6f5115a16aa206c413081a41e26a1cd431a9932863ce8ae50df60dfc6504d4d9a5e389472d814f2131350e37d8f2e9a5f389472f909c98df1bbc28a8e94986b3c948984919a6420bf406148ad9a8634bc0ad88ad0df63622456cd431b6a1bdc45649138b5e35ca488c0ff1e01243e07f828e90bb244448789151226217448c40ef81de3322616c7352535248618387488deb1bd449049f38eba4c34345895c93df37546f9815d02b63b3a2d7cd4d13e616ba2dacd4321021d144f745af8b5e16d463746f58df61bd2456c8ad1a5d17c639885f10e9129464f686ef0a2a35340d485ae93e71bec6a649ef882e423a17acaa50f3a2b945c082b905ea294237ac6f52279248689886f7234916d60ae815b0df6) (q (ReplayFast.packedGroup 6 0x25f64be8f6904fa3af2201c4031e9e04ac7114403827a04a472543ff87fe100c84944a18a2637e224dc0010942126c6254def96d60edc6094de3988658cc910447198ce09c4118836888070ffc20195f488cb000423884651bc500860008c531a4a32a467b8deb093a0082645c6b51915375e34586830e1e37563a28cfa9b7b0234b014da39bd2186c69040c1818242b26c3c78916d935e616283ac9ae33cac0ae905a9adf49842764d578b9e3002504c2c5075127ee4fd85cf0bb22ee24fdca090b9627ea6aad2e9221a10648434d4d868e197a6a1c47d2a2527461db83c113a1347e343868f0e253446218856099d706a48104ce78f122852623c73d188d339633591f099b7068c1b0819c99ab1b8403c9392895712ac3894cc587665baa650c84f0d0e36e2645c4c90e2532269dc93b098fb474c6524c6f8d4a29ca631c0112b21317e37395b6986b1a5cadb4bef8d1e1a048b284c497a7180c85f428d851a0a6434e4a53ab12294c80481631e552f260bb8eee970324645584b7f8f1a2d963cb84f896bb40c473d81311ee92ca68248e9902623e4a063c797018d0fee24a9680874b0fec1d28ce702ce37ba573cae51a4e334c0bb8c6295cb2b6467c816b18bd2b660ae81611911245648a8d2719a605e468845db857218ca2e6c5db0b9927f605793e2903320644c485e5134120662e785d9130d176e2ed89b30bce26822edc5cf0bb626a22b8c8192c9615c44fe498d8e5a2632559d5872b1d0fee08083fa955f1d5cb0c4aa78bb633aa54bcad919a9140e0268502909f1b7c64545ef8bc617ba076c5f9109d031607680c4886b1a2c21a40a181da028207ac0f5152d2a961dc973a89f32f1c27c8b9e922b24540b0816d19c924566de815f19f1173648a891f0b9a245a529c16702d63b4a528c963024128c63cb878d142d28be0b0816b1dcd115eb25857108ad28b69d3971482170efc08549efa24a3c0c83e49ed93da2aa42d88abc93db16dc2d68aa68f171bbcab0878b2c5126563c68b9e930b1d6c1cf8e110249258e3b09386927f38a40a58f2c924f1d841b196110e612476702814b1d65246648c85d70b9a2aba48ccac10b962ada489c9131232264c2e689869233172c2eb89a8922726cc4c485e313410c7615c8aa486370c7418d8fd2921309f473848af97ae300a456c69b0392498215bca7b056e2b22435d13f19b6469a42ecc6911e520fe6a78a6514f520be84f90c9029a3d8237bc6f723463ab424e9198903f207c4c289870bd2265240fc99f135217744c947ef97a62fbcb708c088fcf189c31286930d165a3a3cecb9f171e177c5c44705811218e237bc6f71d42126c75346f7893e12848ca46398c721bdc09781451c951bde81081391cc11bd63c68bf68c8b1bd44d98645133d1bd66b78645127d1bce0488d588d971b2c3799021028e416a379c12d02764322365d09f208e04bc8be41d78d961bcc0eb8f5f025a3d320ebc1d702763cfa379c6cb124e04fc77146cb8d963d5c0eb8f8c8d97249c84e812920891ae635c86cb204204d47b046cb9af205047a746b9a0b63e9409490c88ceb52fc69246439a4e37f40978cf88c733ab482d812b219118de12182471c9916d62da812d028e33d22dacdad025e3382284d4f10a123912147c28f115e16d471d814b1e7d16d609c81351c2516be9d393452aa911d623a8ebf1eb511d623a813d02823a92299ca7d03d51336266896302c2059c7db44cda03e3f340b990c8886f38ec71481731cc11026081810516c90c0e0548124819b3bc406640f781524f8a066c409012603dc29f80f70606102404b953d261a1a043b7808d0d161a3c3c0875d0a8214d498b8a2d0e62026c6b98edb15ce03344f787931a99102607b853f01ee1024181953d261a1a043ae868b12ba1dc404880890d1e4c5c90b80951ae64f8c2d7440981ee14fc07b830308124c34345868f09991026986868f0b421024340876f01ee0c0ca9e868b0eba1bbc2a08a2d0a2a22b421b8745261a1a2c07b875d12ba31ba266d2030a6a4c5c7724409836e0c0e07b86ef0606024c98982c7261a1a2c34886810eba2574a0e8274860703dc29f80f72c7a029c3c083e3261a1a3c18180890122067401f80a9081110de4ae8d4286074c3407b89f31cc61a2c34093370eba10dc37785410a6a1cc4181866c886f4c3407b868b0eba24643a440f781ee1d743c0930d284a1a2c421440b8b8e0ca629085a481ef03dc049875d01ee102c3c0930d0d1610dc3778ef1098e0ca4298863b1cbe1cc2263c4b70a290ca677880f701120ca42d7840b0dde19d46b992af14a235c4716446b8e8a0a1221bc0f7012a10dc98686810ede1a2c07b80890652102c3ae8913007e4294ab24437a61a1a043b7868b0d1e03dc044832908161d7498b882f007e559220ac3a9074e09a4188440d84d20c445e44285998a0a12205d63d01ee4cdc3ae86ef0f023bc4986808907c61184340868f0d160ca40ce803f0c76102c29e853104b20da421787fb23e2207c336440ba61a1a2c3ae80f701120ca40ce863b007e1e0434783e308134c5c0924329812203da17fc637074d0bd60cb9322850f0a1c68f42e585721c5a143cd571d923f6a142c40d2605093e72c812b0252385a0e0c0fb0df6194207dc0fb1e923b0480d40fb81f63b040958e1c81f7383c7ad40f7a61a) (ReplayFast.packedGroup 6 0x206a781c6df09da44443348dda82e33b6c0b8416f9e46413c0b78ff69e03042c4ee433d85ba0cf2305c60b23113bf614683f29dd33ba40af93a09dd3413c0b48ee89db73b6c0b28fb902da3eba34fc69f26fd3bd630a85ff21813b9e0b981791f853b9630a901a9dc702c419a80ea9db7057c0ad8ff69d9705740ad8eca9db32a6c7614ed59e463fdc0b190ac9da72f1459d8ac713163032760cec113653b268d68c129adb35b45644303807e0c0a762d17d213e05147494ec1932e17a44c44ebd8152497a74cc9f517c6285c2f58bc69d2b14646514d3594aa34d453b4e7f8d4a58b202ccbf517c22db459d810700b139f674a8c148f4b394c09c901487ab1e945b789e507aa2c623eac7d5173d39a618f91029a33420c77a90911f963d4483942438486437468c911682e340840b88fce9a835b942d0497592ea3502417c82f027e3e925aac6bf2c35091e1238e6886ff0dfc5aa4dfd8a42151a5b2cb651bf939a6362936f143d091e36283c907aa279a121c2431cfa09248674243848e090c7344c6f8d5a31ba01ec1fb0555002601e80088e7b1cec39e8b2c9c1f29245368a671c1e0edcb1181229cf745840a2909698b352344d94b1d9886508a47ac3b51639239e7608e7a8e3f0914831422d85a60d34b4d939680131dcc00487c882372d94609411991ce23d2006c78913650026004800d236e046408d952d045a006a2f6d63513620e24583422d85c24572006c35b1b0e08b41ad85ed27fe0034004871f17c63164622c48f109d29367038e908e3f1e241db916122f22f8438f95dd22fa06542aa8fec8e3f2f8438f8bc48bdb0d6c6c38009001a17b4116835b149a31143c48be318b32f1c62c932d266931668b684ef25c107760ee863e988b3054960917c8bdb1d7c2478efd1cb10036116835b001a4ffc84e85ed0f125e1a2f6d3ff17c2305450a85ed22f929361bd8e7e845b0d6c6c3822d149a0d6c0048c4518b1322611991fe98b32f8460a871f28562f1238fca79076e1b54b5b88dd11b2474438f935518b204048de8b9c845b0d6c6c3800906b608b4622c7890faa29968528b9e845b002453291e5045a010c526835b17c230545e283b7258226c48b196b7213e236409791d12ba64da456383e5167529961ad8a6519ce285a532ca4d06b60024532878928563222532ca4d06b62f845328c14801b29341ad80090d6e3114006878919132f8cbc38bc7142e17ac84f4c4597c2305450a8a658bda371c84f4a4dacee0d6e1ad8a64871f0e3cad18a4c94cb29942ff860721892f5e116801a91cf183c309860b217922be327874c86b717e476240438ebe4a0a006c75f091e577436f859d016e5a52004c7c9001a0d6c47388af17ae45e4004917d0f9a1e7436f917d107e1f3402195c90c8900268be86b7045e1d8466387cd2aa648e44c68009269e257ca778fed2686155487a8da9165a2f740f78ab897af22bcb2e800d25d61f3420990c8915f003473d800d06b622bc532d1a90c324322457c8af0f9a27fc3b08645072e0e642198a652afe08bc35b810f29de076c9c248e7801a553c3e690c9082645f23e4cc8f1911003675e800d27723b22006cebd17ae0d6c74c800c8943553c3e6400d92222f845fa8c150e76177c3e48221045e08d411c823b094229e45638443087a0ad4b978c070036237430f86a9001a239c049959d17891f2660a8bf517c2177c28c89b112221d843f887c9213e120c6e3812f0b2a48e43d08b3b11be31125ebc35b1d7a2f5a649c73b11021e8495288df192632446064bd797ae1da4764cc8f18212f5e3b489110ec22f845fa8c15136214643e2873b071a0e2409d8a79160e2f5cabe87c9075e120c43f96b89d7b3b043b48ebc9d8b182c30990c69d7b22bc3058413218d2f5e35b89410fe2567421e825d04621fec762831286b70d6c75e8ec91cf522be5eb88af17d93b3e3c78c029d931e3cb944ebd9d7a0d6c764878f16f93b261ad8ec106b63af41bc878f138522be2e488ae9d8b032400d82c526813b06305861321353af63ca835a9cf745e430c909c8ab319a4afc435b9cf615641ad8ebd17c22fd460a85df22f93afe3c48b6e9d7b39ec2ac835b213a101c9dc841b27324584969911886b73a645f08b6d17ea30541db939916760b441ad45599d7a361c73d9179213a1064203914522c248747f6855917c22fd460a8123136115663c48e7317c62c2428c8559059a1cd43374ebd9d7a361e6c38b6e9d7b3a645f08b0717ea305416683b706b70d6c08389b09d331e2474ace730b6626ca73dce95082639ec8644e958ed22db473fc379136139ee5ac837b154139ce3c48bf696b32d645b74e5f9f32453417790e082f73be40bd8fce9cb31adc9314e4da09e3e640988e9e808702240338095008613b2722c5c71c5602248e54e2dacc626ca628cd2302563142715c5c70a7a58c2710cec51f99000e793913322ae440400190029c3b018c7984ae995d23bda0ecc1d90e25384e7cb904d02623a72708c5b90b5a2ffa645c0650a26322a6a0cd4112fd383e53685b114a938365cf85b117ed381e5cf805514f5100e2018f611cc204c48104bd38c0e2f4a5c8c5ad0b6e2e426fecba909ee2f326fccea71f4204c482a497d92fa2426484827b04fe381a484c9091c1925f64be81311897312c13d827f1db1312e770827d2049)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16be0938da925c65002285c53d1916171a27fce7f134e48c458144f991aa47a41aa8b5b16de5adc5a843fb9aa2398409f8e22867b1a7c98042e18f9a18e2125cb5b0bd22dba052c23905c20722051c0a3068a1d1404c80970e2a0294066801f261a13d44d78ac518221b8c1c88c0b04960f8c1f48b6b0cbe2ce2125c781014b028c3a2809701321c5405283af03163dd419e87cd049621ac1ed89af17be304c5e18bf323e21cec28c93dd2caa16cc608433d814a022c04b809901461d143f382cf1e6e1dc43b7875b0a621832125c7150f9a21ac4d78bdf18262dac5e18bf30e7632dcadf41a78e5e1f42052c08b012e02640518745014a1d84a2b833d020258440d3824b059e3cdc3b8850b0edd092e38a87cd10d62f7c6098bc317e62b1439d8519090621fcb9741a7814a028c3b0833d02260404a2b8745012e026438a808b034e491440a82a70f9a31a437391c510d634d43e48985264902960518745012e026438a808b07f6029427c85af04961f3227cc71510d626bc5ef8c1316d62fcc562837923c510ee39694872c0d0fee38a9691014a1f34176c86b135e2f7c6098def16d62fcc364873b0ef61e7cadf40a58e2a3d8a051c15905da06440c5818f012e02941ed83df07c6026404880a30dde3c0c68f832908aa1f3421d84f90d660fea27cc5c71222468c795915b20123ab489d82191ea203c400e84ff220a4674100801908b5028e17680a5012202641f1818f0316064405187e7059e1f241fdc76127ba1dc43b7932106ba14c498440a385da06440c58097014a0f8c04c80911eea0f7c1ed8761031e05643e683fb08761d24051835d12ba316439885310de510ee6ca8c871afa332c7a888f687f70bb405283e309f1029604b82ed031e062c0c88159013202441fd92851e06347c19487cd08aa17b434686910d161b8436d804f07de118418b886d087659b4298853d0e62029416e8368887704342e38fa51ab210ec80445ed9a3e551c38986b3021a171c1d4965d22f91156a2d86b51b950fee04c82ed031606441fd83e907d6033400f89af17be2dac59c8ac51822115441b92a30f42234c2f68bf3020e16cc28c95772dee2e6c8518bc28bdb14848528329173632fcb998b0487f7024404c82ed031e062c0c883af16ee0f94330874907f617b4167885d186a1f243ad87710ede21b41b985a718b237e44ca86fb1ea530d65ac86451d921e746b683790d421b3415c82270f1a2fdc7a68cd90b4517b61fd809101321f243ad92af10da028c1b985ec87f70ca41fd88b496ef0264176818b075e0fbc3a48f7509f22ddca9f927b23fa5b0a5bbd49d012202643e4875b01460dcc4ae85ed98b21f343798df90b4e291c5bf8bdf1826048c5f940a38f9a1f243ad85ed193e1dcc9d485310a7e34cc05145ed8cda47cc3e444f9a55e1f22176c09905d90d063ce8055107d0a0e791914d224a3fdc7a890fc84ff09fc14190ea85e31a2c06c84f085db025c048808b05e24a1478182ed0ec2515c3e687151eba19a4230833d2a32043c0899611068213e4947966d0a1714c44b144f98ec213e41b1896312ba071c298850b0dee24443f68aa889f3518c9358f310f96171c48885ed22f90cf627c86950ec213e4396837085db025c04582f11e064a1404881590e2a3d7468f81270cd211845bb87cd0a420ca499c859d022a0bb4a8c948700320cf412c8f410ff617b47af4b779ede453420b912485e3022c1788b770efe37b25bbc08b05e20b3c3f38b770ec230d43e487710ede0d8c9034c358ec213e25bbc08b05e20b3ca9f91810fce024404b8e8116ee005c22f86e5186a13b25bbcb770f913a0616796df0b5e1f2462c876f0a7e39346fc8def0df6265681a8e8102623de22d7cb590c8a3b246b682b9076640ac3c68f4c89f3069470c941e85e31e040458091012e069c27c81010b5e1d84a2b96110f9a0bc41b187c9255e4efc69a8731038e14c437b89949a6b26bc5f98b9b2e6e29da2d7c5af1ec6005c22d8d351edf1014200910c9a6b37647b78bc28a67489c03b42f18f921dcc8f98771255e4ea429f853328de109c53b8d3505e13d8e99c87c88b5f1f347b19339191d13e60d284f90ec21d24a4e85af283d13e604880971eee3df43e4875b255e1d24a4e941f09f2257417f8b2709c629fa27cc53f18b239346fc8def148e0edc27c4f7d8f9a3d8cb608c8e9eef3dd43e687c90ee647cc95793a90a7e14cc051c0a3084e34d27bad6c10f913dce343868f0e193dc63e6917c9edf462c37d91249ed71bec5e1424b89d21f9c00b824b08be194c276868718693da6346869709d917a62f48b509ec7304c5ef85e917850bb608a811105da479240dc81b221d3d8681f8f8702623a2a7afcd1325c643c488791411fca3d447894f5da8de4a1a7abcac907662dba6a0c5c11a813d4e6098bf317be048c5b54f4d97ee041c5b74f4187520e9c42082d9185d3cde38a87c89e4b2fcc2d88b9a9db740540b98fc082e305c476d90ac9e0f15542a98fc69deb3b9c80b817f1f4d3b967768177202939e607a80f91eb939969d295569c334e9c16d87d09a6714cca8381ea927739e449d826c8a1f38642878e6486830d041034af59a662bd2051d13320aa45d47538fa10146455a6a2c6191dc934ce6a28ef495eb351486386032179206e69990d915ea3a2a051c0a327aa) (ReplayFast.packedGroup 6 0x92c03980a3058a0ac40f9809b0fcd07ce16281f28563024c3e681f305473494654813d18a5086e1b083ee83e71acc947875b12c60e8cadb870104d5021603d8073014616bc0f9821b255e1034a4982c70126021429a828e843707cc2d7807b049601cc05185c50a6214f429f840d012608740428403058e0a8c76440858eb6021410d42a38cc21e720f9c5af00f6092c03980a3012607cc1518de1240602a427182c7010a1bb4957875b0136103416793572d390a8e0f9807300f6024c2d7875b0496028c2e2853f0a62026c20682690eda0bdc125839f2a7e005c3ad845f0dca56da0f9c07b255e1b242d7807b00e6026c15181f30d961dd2151c5af00e6026c20686c9049601ec3ad80a30de60b1c93d80850dda1a1c6ed82b1054656da379d70d07420bfa364c5af00f601cc04d86c927521dc4365c2c70d0e49ea364c5af00e601ec2e2824b0f3a103429e85311d921d6c051876d0cc20bde16380850dda0bdcadb466186e61a841cf82bf04c22d646b69359044e1b343f7861f0b461bd2321c3c1177516be03d824b00e6028c3e686430f9a026c04985af1bc2150426086f7173e1e345cd45af82021f343ad85770b4e171429f853104d20fec5bf8bdf18262fcc5e186c90e763714226857f181637bc1b1940080f701ec3e4824b25ea01cc05186611c8a024cace8639121e24443ce8aa10a6a34bc3558789141200ec5fb82c3058a4e9c2408d6d107e2cf42d78aa5181d198603d824b00e6028c3e68643812617c631c853f080501ee3e4824b00e6028c32180931c565674488866121923ab40a185f1058a01ea330c91115420e443ce8661058a0bb2330c2c5107e3c24b2f46438f92092c03980a30f9a0b14b2e809300f617c2306c9a32de517c6762853f04d117b66d08d611caa04a470d45e9834248740ce450b874e0ea416b81db0621092e03980a32672142c125800c8a170ca434985210ebe13fe046821a849714848528f63049654b498b86870d1e4af43358cbf1b31092e08b8073012642947b180a30a7e13fc1258a0904d113fe2cd884e849714f42b084a304961e249658b9f178e0b0c30f873313c22b2221dc72b08750ffe7aa8e510262404a1fdcea71f4204f4860426987f62812039c0a300e609a43ad96c107fe59b429884f91aaa375c3a2821b011e1c521ffcc5904d21d6c03980a307fe11ac13492af00e61d6c05185310a7e100c04481a1033a3554495821b001e02f403343ff84d24abc03996c10eb61f3420683ff0a7e25743b943ff80e609a4b608ec9255e1d6c05184ff07fe14c43e6840d043513fe3e68089010a17a4328446b8d9611ac35c440d8d261a2c3f380d928450ffe02e92b9051e0ae40448d6d034206741f2941e84d300343e48127014601cc13484ff07fe370c35a840d0e2a1c3c345850b0d722574365450b8a7e12dc201440d8e8a10321ffc5c707fe1b2a27fc7c9014601cc13484f999421f32238c41725dd11ae33a895c87ff171c48886b91bf6190c4ae42698ebe0ca429086931a3e023c10dc1a1033a509ca0f4073814601cc10d8c592cda4ce4298853d0c8a15846aa82690e8a0ffa10dc073001b00344d84073814601cc10d966d267214c429e856104d20ffc3a28ca1081b1f346aa43ff8d664a3c3ad87150e1e1a2c370808f05ee0e8c9d289a306830fbc0d142f7a74e0a8e4d18cda84d31acc947875b277e02f4b3c82f7118e56dc0f3882c843701cc051821b2cba09a415183ff05da370c1a043ffacba39141a0c7cd2236106c84f42a384d2086cb2e8073024e028c08a90a50a42521c8e082a32a5a38ccaff9202854711ac29e85610a7e28142d394870a42429408b812702021c5445a82c91942023c25182a3274a268c0d183af09f223244d392ca84d3086c03980a300f5086e03980a30d6e086c2358715101e0254139421b80e61adc6a582690436150490180a906160e6c4638017024a117c01f8470843701cc1a082690146017410d8dc30f9a01946f0421b8d6e049c488821b0e8a10346f087cd07fe1b7c5df440d9222027420683fe84371c54b58880f012a396410d434184d2142a17bc127012a0274aa3868b0e6109a609380a3022e1484a4383a70fe614840938117074e4e944d18c5b02223a14134859b2a020fbc0d18521024e4e9435b88b5185e36f2176c911238245f41a08e908547092c25184ff119247a427c8359044a0edc53d407b9e120ea41d68761022e0d8cb088927038e2574298856114fe268c66d807b0112086e3e68de080e7028c3e49339255e01cc3b993a90a7e470470a85ed08222812039c7c9255e4ce4051821b238201cc1ce9203124e14c43064073a55e4ce43ad83a3054614fc29a830100e61cc2151d1c10c1a47041d181010b4e14c41518d550e8a09ac17686930fce023c17842ed8a2a0bb2151c5ed1d9220fc3ce8b592d2601541128e4f11da101c9a9421b82021f2499c92af06e64efcb3c801701461b043b782a3043614f44638985009609c4a9487451aa9086e76487cd0f3a2d64219878d059a2f8c5fb85192aee221c9518cc52b962b2410d8b3c85474ce401f898484d733042f84269874e097c134826b18920a8c03285c68547268c01f853d0a621d7c088859b05ee022434e81a307de56f415186e72a4e11846e6460d94b637842f6c83f05763b222f4c2b91ad9)) (q (ReplayFast.packedGroup 6 0x2b1c64881ef2b36236a26cc78917c22fd45ce8b3b0a320ef46498ca2887f128c080822f0ec21b243c48be117ea1cecb0887f1178a1c2436a848311061e8442f88df2e5e5adc56383af09b107760ee843f0ac11b26488878917c22fd43218ac705820f7c66a44a38f122a82191c057022e5b0402b8117237a015c08b861d00e65b7c19182d52cae4e6425986c88647015c08b96df094618743aa8323075a57a4a0c964f0eb21e2442e4323845e1934af5873d0f122f845838bc5158e2cec1e0972f068e0b2c4c588db181a209c1918da88eb3078c31f44a38f12128a384cbe117ea55ec5e2470197a248b45c445598e7a15642dd46498e16085c1ef86492c9119be385821707be5c4ca3192508c9b045c3b0870b042e0f7ca808649ae7e4952221c4432ab112865fa84a1020216542418bc50a1a1ad48e580892c5e10c422191cd180d187602b83510f9218741ce95410f1a2494b3c8a77058e5934940461d8f92015c1a8878d17be249493a8bf30a322fcc58292af277e3c945cd8a7719460e4c44188811012209cb078ac50c3a2ce46238b5310ee2f0a30ec70b277e29dc9578b9b00aa2fcc31885a3274e040469a841b0a2e49acabb953b1106072c61e45df890a23e22d1c3db2c26386227cc8831102227c21c8c0726224cec32e968880b3583c30e937480af015c957805709f21acc02c807316de168c5ac8b5b0e7613fc3d088df2e5e2a742ef877127320e041d145df96de59ac64884b316d113e602c84f883ef072c0fb45a380b2015cba484f999c62dba206c1072af5048e28c96bc80b30de402b80590d6659b491992af0b4e048c5f18b9f1e9a2fdc28c95771106221c40487e3254622a4ae695d3167a29ec1c08ac88247015cb3685a700e612cc35985bb09f259ac2d196791c1e1034370812317ba2f445c486211a79048e112812316622e3c5f882d12d4a1b3c41a88332546202444f882711c256643bd82b3082e1c3c192865d0aba1922206c40d056a21ac0918b2d0e122e222d1c0572cd659b42d3928f0d660e8c33785bb081a1b5c45588352546227c470877b0866168c5968d4d17b9168e36b877b044e048c2ef864d166113e60398057096616ecb3685a7251e4e6497c83a307021a7c20686d7044e13e40918bdd17122f6c31086a70b4513e657e83cd058a13e2337c6e10eb10e061f28c9a80b3015c02c92af07022f8c59e8b9f07624ce47a6890f17ed0e0602b92af26720e022a8c2ff0ee5016602b8073255e4e643a3865d00b20e047a68bf71c1a2f8c6098b9f1612146435082cd2d7a220c4438809113e21ec3f192a30e02574c9e9835914f62b241d78405044219dc3dd86fd181e2dfc39f95a90c950cee1f2822b194e5aa202cd6c10b82480c6fe4057ac86361c3e480730966015c6068c150aa20cec9cc8b3b079201643a3865d0cde1444aec466f982a2f842518bc519224904460433b982a2f8403987c909662c1c3378b3b079201643ee8a7906765d046038bc50ac246d48f6466f960e4be41d38c072cb20edc19d8a788aa312cc6068ac70aa24e6459d865f1b1e0d1441a874f113e4e022a8cc15158e12cc606873917c22c1c1e684a3188a1f1202bc7c900e615449cc88990f122f8c59e83b111ae2cf416884b3181e1cfc399866f0e662cf4168805691af4b2c448c6b10cd6224244cc4b30f12303c5648b3d0c67197c20b86328bbf2b0c5f885df1949154603987c90966049c1d385510f122f8c5848c0f059a1cd439f8899167a0ec446b866f97ee39f428c866e91af2c2439a82cd00af00ec25985210fba24ac53d87d500ad226658492f90e8e1d2c60496590cba0d1444c8a7a8fbb1b8435b87598582156e46b95468aa31d6434f878917c600ec5848c0f15920b3439a873f198a156c41a8833113e56ac3a3874b0a2e1974a8797210aa2457a2adcb3d0e862a5c3ac8ac91a26089c45586d303de20d441987dd113e156cad548ab9b1e22ac56a492b8b7e46f4644936523d5249ea188c0887ff0f8c3bf424f849e0ffa487c5190ec523de5fa85dd178923565b085dd16a121fe59d8c0d0c662b1a435cabd166218cc5f8485d94f22e745e28b07158e350c603482d8152377234fc69f1ead20563e682688fe7089c1d98d388fdf574cae58a948fa32cc455e8bf1247e2eda3cfc2c919891c065b78f4d2b990ade1599245056d1bde85f905302563a9237ac79318251bce46889a718111b2e3b08f648d931e247698be08d3f5914b2946618dc20b04aa345bb8e761ce45ee43cd879a31f445545af9712583c55c424b97a21cec12543818f1a0e0227fcb5b16963a545b0440d953a2af44f6812315710e065ef8bf316d63c946f7812286af1f5470391c11d210cf6161924485ef1cec12588970f42237cb978a2715522b0c158d737080e3242125cb8f14da2af40f9d72f2cce583a051c5dd178501ce03980cd250a02165ef928509ea2b147788781266e58f45e183e318162ce491f8b6a80f74a141c8810109ea2b14477843b022a42945b588b517361a7c1d9822706ae16ec1c0833d106a2c1460288090ff6583c220935b14ed01ce039824b00f6265c32289a113661cec0068c59058a0b0c497894319064abcb9782230dae26b44bc88dd0c42335a03dc07b00e6028c042966d012614c429f81f318561d6c27f41f380f60214b36853f0a62) (q (ReplayFast.packedGroup 6 0x2fd45638bc5020e146424187f280f70034039807a821f1b343638ac280f70f143a5402f80f63042006c00d021e1acc0aa802f1366265c39d875500e648cc95793bf0ede19144d08979125e169c28c84810d5e163425988830f4226b446f86210d9e1decb9788891c5a250c1109613006655520aac00d005e26cc4cb873b00e625b40878155076e59e44979623273212cc4b089ad26da1b3c95188e10ef63b04622864482ab043c017896d001a26cc4cb873b0eaa01cc4a882cd076e58dc94784b3074626b4ba4864513420f3464885191286236c37082c10872545c4d5410f805e3162006c02f0019015e2d3931e805f05549578155005e2f8c02b81af14f607dc16a942d021e554456482230f920ad473e8c150732087c4d38926843f39f45fb8c1507321ab446788c90696202443e825126fa5bdc02881cb178e58c431f843118121ccc94495ce821f00bc5f1805702aa06bca168bf70a3239f460a8a7b073200ec080810f02261f2410f87610f9a1fc48e582390112006c21e9630843f163c3d094310de507de0178c15035e29ec356815500762f8c02b8761161250b45fb8e7d0a3248c4464887d2dee2f1c12582b703ee304c3f8823905da087c59e42ed8d6a23345f18bf70a32305458487530e860b2c21c844318110ade110867b2aaa2cf4158c7430f61092e73e8bf7182a29ec3569231119221f4b7b8bc7090a00ec3b08101021e044c2c9867d03ee304c35a87f12396143411c80892522130a0fbcc1514f61ab473e9231119e20241cc82b725ee4df40fb8c08843f0b6c1ed836a835f00bc60a815500762f8c02b81af161255fc6308101022e30245fb8e7d0d4a1ccc1c8876b119221f42c996f708f62f1c92486df0de906be0aa8057045e00bc60a803b17c61d841cb8735285a2fdc73e8519035e555459e874305961f243f887cd1176269ca1892ca835f2f8c5fb8519182a0e5c117803b0ec2040408781130f921fc43e6858f0f4223444d381dd2595055602b824b0562513c0178b9f035e2fdc240875700e6015c5f1824b05620bb453d8e071612055435786b300761d842598c0f0b462cf45528ac9046a085c1ef86e12c925cfcb3893850f9a2f1c8d781cf889a3a8a0d7c07300ae00bc5f1824b05620bb453d8e0716125b040aac38d173e1abc35986ef0076240c48081010226045c5fb8e0d0a321204abb8883110e1e8442b88090fc6212425284a72c1e46ec0aa84f308622b240d780bb0dc259242a48523092e132c3fc92450e1a1f4c0f682b30cba0d240e7821e85db015c158843f04950ac60178b9f17c6015c0398c150faa1aac1588a7b1c0e0e6417b8bf70b8e146417682d50646554456482b52c1e56d44058859279610c4a1c4323982a29ec1cc8e070faa2e7c08091c106ae55dc1b088871d3a1f8c20391ba85db0bdc2e38c1514f60e645cf83ad06ae0bb217bcc1514f60e645cf86ab0ea61f5408b96df178e11f417682d52cae2b24111960f0db2200c40488a5119e1c62176ca7b182a2c241d697332bd2233c56488092c1d0ac6125802f173e2f8c02b80730562171c176957f2afa0e6c0c5800885db00bc5f18057173e092c03982b117ee14642e38c1507221adc11786ab0faa2c2439a97332536233446487cd104e21f44c69577020255541b58b3d075e1d0c1a382cb0f620c942aa8df08563305411781170c9a57acabf8ac9167a2c243a183b92e6623344138c7b03da07bc6d48c0e849700bc5cf8be300ae1d840398c1305da2fdc3ab851909021f249df8a7b1c0e0e3415d82b116120c8c17b8421279a092a210cc1314f60aec1c68e07173e2fdc2408be30a321d5c70686a100762b2416396ad044623a4401862b1aee30e443e8c0f0eda58342c686e50f990c8e6098a7b05760e347038b9f05da2fdc7068903120204048e095771106221c42b88090fc62124b07824d23762b240e781af080e0f7c9638e9a85630b541ce95412e0a0ac217bcc1314f60aecaf48ac9058e358c47442ed822e3dd2158c2c71ce900be17692af005e187402b82ed289e01cc2d1824b869e1d2a017c4a10c3a015c176832300e6470401781010d6659b494794550b4e0dcc2dd824b08420bdc3859649006611ec2c888830f42202446f82b1077a1dec64886771732566420d973685632c7c1588b3685ef0bdc2d7880d0e011086b3685a70202299c53a961105ee1b3c019857f077a28f2125d28f06c22e3c536824b2c2201540198b31077a3a7a019c6b32c92513c9d3842d25f207aca9d402fa382040435987610ef21f34225879d1a9e1b7c3578055251e320c1b0836518823a6c34e848d08be3a5c2a9846917a200bc43987e50066113c9e584212e96214a250c61d00ae0bb421fc6b327790bb6191861d00ae01cc251843f05da136416a8559273212ccaa884a089b30eb4af4926d0e7a136414584a18f1229e46068b3b158e07bc45f42ed8646128c30e807302020bb49cc84b309421e245f08bf5181a2cec28c86cf077a15fc64985a72a9e1c22250d399020224443c48be117ea2cec28c8897077a324a176c101087e0c8c251861d00ae0eb417686b50cde51542dd878917c22c1c5fa8a79158e1464b97864311ba23642d3834b24ae1282176c3ad2cba171c176443f8646128c30e8057045e10fcabf95550e7a13641458789160e2cec6069703077a) (ReplayFast.packedGroup 6 0x15643c7855d085206c43ad83890f2e2fac60085c90b5a4abc5d4931b1106221c42b88090fc64efc5428399094a1abc02a973727d6085c1ef8235179a4f2c08080bb0ff210c4aa895e92e7e471419b876d27c9157693a842988521e3c63f44298f1e15643c7848d255e09341c4879716f62ea460082cd0b92146408382f318f20a74542822707622b445a2833b08522f344258c208ab31e5c588448d8b82154219dd6a90922123405e875b0676570ca95451d90725c02286c8b717f913fe08b8d40887f1cfc21f44fb8cce160432b932d1bea190221fc44d087d13ae27584f72db913ae28a85c71222468a253c8b723ce2a02252ca8523ce2ea221fc4832dee37144418615286d0f3611a83df0c9a57da1c9c4ef0cd2049c22d91f108560b6ca0042f38706089402a86af1b090ba61c98b8d16be2f6416682250fc109362db85ad1729055e28c85ad07264c6c02a91931106221c279861b10121f8c389815705665664126867b05d20bcc4004397829245ea1a5c50d0d6a514c36f84eb1b850bde3588c6483374704048819a85630bdc00684d905622fb457d8bd914d62e341e686ad09020154467834b10ae202425284a709e610c42b0843f17c90ac617b800d09b213fc15883970b9213ec1ac93730e6a232494d887d29422d3a1cbcb67180629c45ca8225079a0e5c35d44ff85ee10cc5898b01146a2bac357805526364a6c441873310ae2c2c68893ca856313641588a8718062eac35780550a32172498d8d17110613cc1a5885710124f2c2188561183a10fe0ea93a32a720932158c4d90e6a0f3446788c9101221f412985190b9213ec94d889329321ab433c81010562168c591425394e22e541ca839704a6093411182b3248a2b021cbc1cb03aa18fc5fd435996fa2a1c1668225020e0d6441c9498872b10fc53842f785ee0e541cb8a3489f72a1c6168a5c89f3154c2ae8fea89b73c5c7f6914522323d4487a44d98b7216b4601425184a22ada26bc51d2321128e74384a3028a04bc71f44a3a02604e472844a1aaea04b40a18e3c892f001452c4421880e421a02bca7115822ff459a842100ae2e5223bce831ef6422a227ca25157d112e8c8904f02723a7a221c28f06c23772140c6af0c42088c3698280887f01545ca443987722912210cac107722cd2206c73f0e862d021ffc1ef07720b2c1a39544819f1d0c25c404196260e242ee8519046a1d845d585b11946220c443889f0fc6033c54383ad2bee015402081011d16101c0a940cfad9a0b049599501019e02240178c670cca487a1fcc6c317da2f3c2ee84830a320f7c10b859502025544b9f92a70f9e1b9c2308e1d11e23cc21e6d3732e6629721e2c3b90da64dd21ccd56115a22ea4af08a8486af291454c960f16450d26226885f113e136cb46923c856f0adc6514327a4fa5b32191c11724a6512217bcb1307262a1a0cdc0670112003c318819a85db0894acc880310fa47a446242b7901a583a140d43d2c1d0946531960f170d07de08381f6849704e481f403d846600f211ccb1b16e908a6569878d159d087e0d189a3034108468f588c283ff20c4b5941f787621d8a0d7c2d126d24b24193415187820542087c3bd162d033e11582c12d9a506c0f6923d184501ce1bc95d680db1134368873f0c4214642ee848300e6220c440885f113e4a9426d84d71182157c2b186f109f6198c8ea8907155e1f0c114806c810b45bc8b585551fcd01ee9cc886d276501ce2ee840c804b0e5c1c28ada801b0034778800d24ce00ac4b68989132e003406789ad0f020fa41f5802480b30ee402c40578da60162015c00d24ce00aa017c2c125665b34a8080891062319a015c00d1de2033c0068073043e00ac5968b5b0e9613d41bc8345010900ae10f80cf005e0034039810f03ee00ac5b48b51035e015a015c00d005e033c10f810f03ee01cc28c874b09ea0d141bc807b0bba00aa0fbcb6109ea1f42087d339005d015e24185190e8e015c32e95d0819f4cdc006405789fe015c2c6407b86f2041c03d88370f4216542c784830b4e4c7c1fc408596b62f7432f8ab880f708e408387ee805f00bc942800c805f00bc006926911de0f8c03d88ff11fa2f7c6088bf3178614642d985dd2dee220c440889f254a021459c87430efe302c226923d118237142b1821108ee033c963408591de2fcc9348bc30bba14641f182db0efe57ec605407b805e003493488ef07c601ec3c98bf516762f143ab8483010a30340878b072afa29e43518aa524ee2b1a087c00d24d22f145f0844d0e8623bc5fa87570a3207dc1f182cb068e055456386eb0e1608d410b810f110613e442f87f5173905563a181ef07724a8491e410f84962ccc08089112e7e3704afb408587fe003203dc02f001a49a447783e30b460404459877f021e1e4c6068be117ea2b1c0fb8bc5049611343ab84831106217c44f938b09ae230491e82810de2571a017c07b005e02145b68bf5020e0034b218155167622a441b87a104a105565b68bf5020e2f841f49411095a2f14125815503da07fc441974f181902e606480b8810b00343c98084805f01ec00685212c5600bc6088b6d09ea590c56382b9266e21fa017c00d261a1a3c1948793005d0946778824b83ee1c2211ccabd1b1e2cc20aac1f702a9087eb1e800c83ef23dc5f041af91aa2d6a0aacbe116da)))) (q (q (ReplayFast.packedGroup 6 0x421c84a90751ea23be207cc0f91cf203cc79645598ab2387c0958f4a8ab304f40948e4688730d5c21c45478a8e42f423790b08a8f11cc23690b289f74e4c91282a689d7488497e84c2879b426c1e6904287f30fe47e0405f884a310c9eb805f0035136626984cf1e09129e15a8a6e894b189462f447da12e40fc0948f8687270224b6842178726085c2fe90431d1e04c47c5443f80de28ca21cce6d213110ce6e88fbe885336743fb440da9b6342a1acd1431fd244541ac8f1487ff32c47aa43f99e6604f471743cd82563a3a1ccce530e3e41ea1c9d0411f1204c47464253817a094a0a8c3b702a10e0600b845c86b33d44879411b96ca046a1abc357025a04fc7a44357a03604cc7ad41e9871207a21a5c82f22f90cf628f96c70ad90cde84a813d1d110c9e75d81291dbd0ba62398582856f0de448642b1804a2bc20eed4f524421ffa02bd14507fa4462020c041250a01040ee88ef001a1e5c27a93372c7a015c56f8a8915f22b5c586923f05610776015805700824a143cb84f5266e58f454481dd15f22b5c5868aff10e20ac67788aee818b03149f394e085030b442ac4253845e1b047318e670d39093e8bd85571fdd085e8238f8f02623a4a0eecaff0b922be2067c547095e152202bc04100ae58f498681dd069e033a0eec0410f020f8c006963d071207741d38d0701360d3c14241dda55e015a0cdc19b0bd9033e634874a80af00ac02080cf00ae23bc24641558c0618548ac40cf80ae0e24020801f02aa033a0cdc4050ca1055e20b824e82ab0104778875d2c7a4a143c0930d0a2a0f8c3458d0715ea2574298941f1aa6591c091c5f10c0603ea067c5510ede0f8c38340578712010400687970f2a015c477963d266e13d49428b791686307c3198ace80af00343ca879700823bc49428be917965c94275404180ae003412880410f2a2c4a020c25100ae00346388057001a0944091819b02aa015c00682510246136464287951806033c0208ad302ae4bac158404184a2015c601803b07be01045e795530561033e091825100ae00343ca8c03190a055426c92f5019e2b4c1a58157990a2f3c36c8393087e308a067c6b50a3200ec10b866f2e26177c1d6848b02ae07741fc8b47183a033c440415580ae0034128812302aa066e2e48caa82ab015c1d3800d04a2048c26c8389190a1e546018b7d0a320d641668107053a0ebc6bf88912a21048e1288057001a31c4006879504a2015c00681230ba22f3c247884f1909048e1288057001a42945d58c850246045cb6f8bcf04a62b4c0aa8a870336583a0aacbcf045e1adcaf58b4705960d1c0aa94551845094e08b83cc8247015c12890a5190a3114128805716fa2eac0068bcf02462b4c27286d9106a217c45b94451556308a091c25100ae2f3c5be83a717560034129823902462a1c8f38c752865094e370847d07ca1efc61192cd116e1b4460e951110c25a7c54342518f1e00320f4c37907222b820abc3db064d048e35b86e104560b0447d956304de06f490f83e509f6081202bc00d0f1e015c0ab8b0115f61464219812300760cdc0d88c83277e2c3c51a84a515d6212c15b973715e62a2c08087f90066366caa8419ba4b2479a02bc78f00ae048c01d833703621d6cb368c83277e2f9c535825117b21d5c2e28b8d09020a0455d83df0066066c0f4833d175907a6535805517b25cdc08095510e5e33945f281e903aa39aa128d3bf14d6320c5f386b30732581455d8b2f056a088c0e7c74104a5055e93a812280af0e24091878f066e1acc0d8875b2cda4a3c64193bf0b4e5d2417481cf04a21b7c1c080572636220c44088871012227c41387e307fe10341ab84290b92055a214ca2b150210e46c543ff8dbe169c01d82db0b464e9c31d92cd02020d9429881eb23761a743a388ad14562a0432e81ed0cb1015e5608a71072a015c35782b50446168c08095b2870300ec5ca8ba514ba2ab4b0587570e7e1b4c11182531646168c966836517461a7423d81f084a71b4c1ff42518b4e2eb412983812636220c42b880910be129c128438195822ef45fe8a71116e583c402885a84a72e545c38ba5155a1b6421f41cf866e1e3c09197492cda0ba42d393bf19060e2401d86b303621d6c10b83df046a592423d8033081a073c3fc938528ca5cfc31f810113c60e042148a7104a656c48dd4429836214642e487570b1a5cdc4408db314890e065ca8a5d16462e8c3ab85190e6e1c8a0e7c03b2c9211ec1ef819b046a1b842d38bad235e0e0421481cf02ae212c54041cf97fa0e540e74429977a055c5314381972a2e1c5d285190b1a1b441a4888285d3129419b41238f1e0cdc957848d05d22bec5718b0115d60de40918107110e4a8cae9838115150ba63c78429255e12341748a6b16be2f640838b8d09020b341c48337251e320c1c08be715761394a6188370d4e1e845f294750a1a1b7c5da4429866e1e3c957848d251e320c1c083a308522d3c5b38b6910964bac5ab450d8c7e0984a8b44298712093416684290a1a4bac5d6855a8a1b0b341c4855d09ca089c41a8c7910be14322aecac110962b32214c24d172a2ab42e484288ab72ef455b84298a32041c21445598a323632252c5c52cd910a61d9829c80674efcb3693cd274e14c40194399822e19221c0c6e10d664a3c64183a305820e042ad43378f1e) (q (ReplayFast.packedGroup 6 0x1a0c261897927fe32b2323d49f000210c434986830bf6130c03094d101ee188c183895112f226ac69d81d5125e02f437a45fb87061d1a0dcc00108621cac3928623060a06e206bc0010c4630fc69880d71b6117be30c8da68a8b000421886830c5244720ddc0f70d161a4c3958623261a16942a2881f129e26640dd892c89e33ad434a872d240610ec236c36f071d083610680f70002008c3d392c725aa3794a8f8c4c88773ad400084310d261a0c2618623195a34c44bd894d03aa24a2206cd0b01fa369a1c1c68b0d06024c1c142a3865e3692106c00108da11bc6f240bf8e4a02fc3eb8c5c807700ec3c68789137d058e02081b681ef1a2c10680f7261a00ec2c3843a81ef06dc07b809b0c4a189c10682a309e2058c2c3845f081a03dc395872d0e4a188c314893b199e14fc79786830eea1d14a6886110836000421886230c4a3484685948b28121da460b44f1854608340b1840d060e03dc490875119f511ae3a8874888771e3c01542a382c60a8c61586250c4e08342c3845f01ee1a2c349872d0c524c3401d843b0f9a331c27896ed0326065c6f3961102a232f221dc43b0d164c3401d86250c4e08342c3845f0d2650844fa4163812a03de106858702c6083400084310d261a0c23584c301ee14fc98b8775122236ac6908143189d03de106816308d6103407b892088d7058c224872d0e56581c10687e702c61a2c986853f0f9a19d222ec2af086b1f240668795183d058e106858702c600ac3458319a61a275a157c6470c36522a07bc20d000210c434586930d061d14986803b055e4b9c29f93170ede03dc01584bf1222368a07bc53f0d264c5c3f3800108621a0c07b89f5098603fc6fd40f78d261c943f389f50a7e4c5c07b846a855f08343a2868b0e5a188c3418625055e058e106868b261a00ec0b182a30b0e1f9c4fa4163841a1a2c986803b0b0e1894313845f0fce02244fa8c871a4a32a46f583190252186c67b89f90bf6058a206c53f1c010abe0208311042719b43e38712841b16f43a58061081a31b422e800108621a2c31186250c52534490194fd069a084c75a8205299a1c241068c29055e1e8c92196110f0a10d401d81510136206c687814318810abe000846f0e5615bc37880d90a89083638486250c5201842069203069a081422e94fd0426534431187510cda17bc10680a70a220aba106c72b0ade1b94015820d273d17be34586250c5201842069203069a081463686950e121d44155930d29a21174a7e8eb504261a4c395924307ea15bc372921505e2052c78094e50bdd1c26030840d18da1174a7e94d11d6a527c22885ee8e0333f46858c31169a34a22f7c68b0e561a0cbab930d0ee215b401d965d005627d46d7440d88ba1cac39696070e0217bc20646e5800211bc39586250c4e15bc372845f0a8a1bc22f7c0610d164c343a58307008211dc663445d80c211243a587090e5a1cacb0386930c4618943138095293e17bc015856d08ba213c6a345ef80c253442f794bb272e490a384c72d0e56581c030865b060e010404a949f0bdf1cac2b7868b0d261894313845f261a139c2a2803b011217bc5d7421384263472378c00100464f0407e86f08deb1d1c18386f5075a1d44345874710825272380cd2519ee04ac62946f591960eb2379c30504e1058e0b18cca8bdf0c642f78c868de303cc65746e58052009c6594213989a050c6d3420d84260834695440da9b61034618813719a10e0e389949c85db0e0c17646d5815e315a2dac5b51a46334c09d8d0c82933acc0a48e048d931b8499446c7a6863b7410046bb96aa231caad46ad942e0edc4f240d58fb20352355c9c513a90f461e883cb163112ae35a84ab0d391a9e169941e8d4b1ca405a969c8cfb1b740ec44a1894255ca0a0cae90282247233bc677211919ee6a28d688cef0c7c83845af887245c42d7867f0c2a19da193c3271dd904be09790590b6316c48624131a0963a6c0988f948b5f16bc33f46798022079c3d943cd8b0e033209cc3cd1292050c0968e46825f04bc7238145203904be09781391cb919de099901c8c9b180c8434041808219342c088848cdf53d468187fe8ccf3e6409e90ac8cc71d6c331436d86da1dc2332c3a30439198e09387c88cbf310c2b6465986c20e8a32bc3df046a4ac2326d2e7008119267c48e8d027a4262320ce11182216cc5f945598a3e5b1c90744fba8de13ea20fc559083d18ae3fe88168c3b3fcc78f914921f23d4489045f1850617fc301918686430c848ad45e3827a3aaa07dc0fb0c2a186c20f45bb9c9a16ecacb45df8d1231da167c6df059e1c4a2ddc97d0b2516e679a81291f6516c60958ea88b5f186c30c812920a116562ca8143025a389a2cace29026e3e9a126c24d1c190c86795913b20123d44882431b86420c6c7f045939702246455e85e3159105060a281411c0511dea5d888486ff11dcab8837e87ff3ccc7b38ebb1ea23db219bc3371f090dfe1ff908a856345fc86f9167084e2d22105ce6f1ece04f483740f99d4204f47cd40f581ea03e20a5d05d20d6082c82f4025804a0dfc15841359f06052c09c81351c2d052e71f814b1e8513ee11584fb04e116468918f2122963fd47a890fa8b07291c1db811a8b0303841a7457f9a5e389472487a48ac71094889455fa02e04d47ac455d8d821afc8e0455b9f9e) (ReplayFast.packedGroup 6 0x40e6462780025712312c0012e29096600082588c4700049c2461380022112308c001240117ee00095008bdf00043f845e980021f2a2f3c00129f5177600093208b7b000431d4255800209522d5c0012a0d1516000950e8a67000438144f1800251a226fc00126f512fe0009434893b0004421449b800250a20e3c001038d124e00088b488db00048e7446b8002485a232c0012445117e000907688bb000434e445180021cc2224c0010a3e1d84516888488832b94669443b820a061221ac001274d103e3bf9473067910363748d6e87071b8447243278882079218cc0130032124c46142f182fe0fe207bc0f706f900b6390802c856f087404483268523470414842af8d621c42151c5e7020a4d7a0c2d6a726ce0612148c08900ce48a41d2428d8d6e08ac1608eb9260909be169833e84cf0c5c06892711f9d095e80c901b093a38ea109c1051af50836000925b0e61080e00086ca83eb38a47e4849d1f890746576952683773b64ac141b9a4ee1c5a0d9c3bb23b103de07b826881df024c0774175876e25620b2c001115d052676d816102ce3eb2037c17100de3bd40b28fae821b0004133828c81ef05b40c080d881df022403382a7002214ca06cc1491dd9035e677813f1acd02fe0b68ef4817b02f405f817902da060476b40bf817a3ba481081751df102f605e80bf1792405a05fc16102d63b8205ecee9215902b604480e90749027e9299535074d01fe3338e9e80530f94014406f82c23b9a030c5f917a501761628c8a80a70adc485403d8d6e263201dc6e7007900e612b84de806b1d0c45c402d8e7e21ba014c22b0f75008e2ee8dc4804324bc1bb896c8003000404c802100461a2c341870d063201fa011c5bd0001008661980018002008ca98802100521cb4bb8830c80530004a5180230e921d44a9880210d061dc407b82c5012613c464c895500de10ea011c001013600a43a2868b0d061c34010877101ee4c3401d400180460004218802d097e025479d402d804253b401086950d06008c01684b704e600a431187450a8a191c20d8c3a805b0084014853f000210c4312862729ea117ca76802901ee189431487452ef61ef401689b9135e53a410282ae805b188c4da80bf135d008e01086950c461a0c3b88023017a1d24a68826f005a00d404a86471876035c14880010c4637fc69f8b4d189d00d60168021004602f43a494d10d061dc401c803508924a5c48840358f7a1a0c345870f0936191c3098b9a805b008c29f8028804702f401186830d161c3c00084310d26145404794f505e1008e01687bd0d161a0c3898021000210c434a872d0c46008c13985451a5a0c4c61d809f0c36035c54680bf14e5008e0148587005200b43a487bd0d161a0c38980210ee203dc312862708be008ca74883108ba26ba011c6250c4e117c01687490d06008434a826f238200d2010c00108621a4c341802328ba008c04d80210d061dbc011805d012601843a4892129fa4a5c04694bb00a602b42f485aa815b34846d180ac80c3189401480210d061dbc01186230e8a19b4030891110ea2822030c0611a4102b607780ac80bb008402e40618832364a011c0d90052018401086250c4e161c22f800100461a2c341876f017a1c3c3a4861129920174a7e9297021a126403f81b923561894313845f0366522c21a410d8d2604320dcc6131a290366010803880c3036434180bd0042000421884bf0d261dbc3a4805d29fa018206cc6830d1602f43888021288600846ff80010862188c3a48da3037254cc60240bd9baa00a2030d297021900e601c8d20804300a429f8061004211ac06c402180c21d24345930d0052018439681bb0622008406c85872a6203dc6bc80bd0cb217043228dbb080236520ddc68b0c461a0c312821280431a2c98680d900c21cb418880f70376023422883832d82244c01041bb9af254c206cc06119f5027e00084310c462e6c9e38d3a80c300a404f806101361894313858708be02543a281b90d161a54341870f04e21a2c34980d9255e508a06cc68b0f923c243c2406180521d140dc80f70d16188c341870d00fe02fc03089b4817f00042189409294e18b4a54409f817e026c0148745017e161c04a86250c4e117c23281f50372184461480f7000210c434a86230d0609c4696808f260e027cb7a8c9480ff03dc03f40bf8c4a189c014858708be1d1434586830e1a06e407b8035012602fc03f82af0f2e26e203fc9af00c30f34063403580521d1434586830e1a03dc00084310e561c9431186250c521ef44d789b9136a0abca048c1b0fae080c15194ab00fe37da014c74b00c200a4a7e803529a203dc04a87470d061d443b880d9273e06ec95d8d0a8377103c2f740d99d6a5974bc1892e8053018401a861129a21d1c3a880f7012a036401486830ee23ad434a872d08d9036632d94af01b20c1c04a94d10d2a1a0c3a3875104e24bec0dd40298002008c6d38cdf081a30fc6988d651a9211bc1228029113900d603085fb18da18943149203069a0814a6680a929fa5344224949f1d6a000421886930d06130c07b86230c52189c4bc89ab125e34ec656801b03a2092401a8c31189a03f410640ad800234846f48cf3189e332424e80ac8c8f3ad400086230e0117ee07b85fb293e191c34a872d06de1a0c3b8806129a23ad400084310d26))) (q (ReplayFast.packedGroup 6 0x48405081b70042040c0d48553202e02042c3874b2732141498983f0810300840d4815906a204840509679036e040c957808081430d4424680a106a200840ac81b7020604840d480d3202d02861a8802102b206dc0b881030352099c090901702b204843ad85dd036e40841eb92e70b0e40741988f3f062e0e947d3975501421f6c42882e9238d0f5e0ac8121036e00845e886ad0bca3bc45d7426786a212320dcc045156505c6010810306a24ce40ac81210a9e06e40b88159024200840db86ac82e3153c0ac80210eb61e044599337250a3bc400f8667074a0224046846106865934b3c85dd0f8a093c1e6817083730564b3781590242331c3874021804206e44b6826712a20b34b1b856f0fb20ed4006899726720bfc4d08d5d0b4e17846804021a7520082133d679004306e44b6892f044a00842b787d9076a00344cb9339255e26846ae89790bc2295a0dcd339037107c616d8492837307c44d9963b12c215bc4cb87d901a24abc4bc800d277e24bc35789a1090207c44d985190bc21d5c0db875b24ee199c0dc8223056a2a944d68c83135e0b1c06686cd196a3ef43a387af114a104c32e87a1116223a437e849f252507c60f892af12f107c62b789970fb226842f0800d036e0f0c060873b0a321d5c24093bf125e099c44683d912a2250c1c386d704460ad41eb81f111b226ac92b8759164d099e2b7800d036e265c3ec85e112c2034432f895127ba0e74074826708263fba32fc56f132e14643ec85e127861e3441289af24ae1d64b36456f8ade3164973875b0a3e0834a7a8587255e4be432f47118b0e1c4232dc7810cb659d41b387a68adf2e0c77892af0ade016440c8ef1131201649429313135e34dc28a8717057244cc035808d1e4d15be28f875b25ce0834a7a92e70eb6137c2c392af0a3e15bc3ff85810e46310a367cfef02b6427a356c059198e33aa30fc3a50b0a187a2e0d021208e04fc0a18f4f1c96161404483a48103408402c82911c7602042f084b9971e0154536443183520162036c721202a411c2c2806c881f05c45ef433da66e3bc419e406d82d60ada02cc059139601b49df84b880db10c451884312cde103c0668a011ad62794218891711d63bc42e089f9266e281c0368a10881f1d7419ac6470b0e137c4428477066a103a2e0c5c10ea25b0225cc4b91429016621880590d5a1e34b378a168d5b1ab451884308d5b0164218823f1ae61dec98683a30b1b1a043b84059886228c402c927713a5016625c8a150f020f744ef8059266e284202cc4310d9a088c15d891700b2073c4f8963913b112e63c98431942607cc9428a1683e7284c0f98ce7251e0e844ec93bf13ca59b42d387770d5a245c2e285c113e2281c240871d25d6592a0f9ca130d9e27944e587770eaa245c673928f2cda320c1b9839d0b4e28444ec87390b8a170422489f1140e1f7450084810a3216340f988831102274c2188033141e12e44ef4431922e158431f94310862072c63589f08d9f339c4e589172cda320c50886210d9e17142e089f1141a281a3eec449198d1f6600689168faf0c24a3247d586021142038c5550bfa01c23e9c5bd2b751f462b88f1122ae13448a945718ae23c342678f0e8ae3134c6e9445788ae15c22f9c1070b5a17ca3e7c3f515060aaa3e5c7410f791f1e4b389c3133a26444c589ba8f8b100c9ae82688f7f0f041d989728cab20c40de92270ca918d631a90a508891ef636981ef10211eee3a18dce8f6306542c24165893a0594337862d248505960b280e28c5b18b497340eb893a03aa3d3c72f0eba1e04b3787a58a8a4b9a3cec51f0c5114ae1f180410a5600aa317c3872a362084317477b869a4e6497380cc8eeb0e8c947476397121dd43b18b8c8eeb1e3c5c4476b831655fa3b1c797250a2e2a024d3490092021a3acc5a725251d4675e8dfc8e7b484c0a8473582a23d82398c2fd08a1054697f81508e5b26cc2d489a88e57053c0a39580845308a43c4879315a105460a8872a846308c45eb461f9a12187c761815d1e9d187e0b581611d61001e26880068427222c4b9821316cd05c62f085eb177102fe4b983b112d101be0b880bf00dd008e4d48993137a267c226802288bf1adc22f40358c3e1cdc01a472b95320ec4551410f876e043a294c661011e4aca253c5290bd1113e51284a7089d1c968f983052c3d0126024845c892f1a843578932800b0014511849680e7221c95180728e470be48f9455383520de4b1344f9820a360a127c41f0aa6100a042c08509f2093a390c149208d1c7e1d3828d075116e628f856c8aa715542a985b91e0d1c66acf83188883110456c8d268e231d2c17c862685e30df4178826881f303e485a470f87e2413a37fc105020e27a2000c0010dfd1a9600086a489570004255467d800219f2353c0010d4d00ce00080328e1b000467f470b800221b2135c00104d500be000802e80f7000403d47098002509a381c0011df91c060008e648deb000464446f1800247fa373c0012df1010e00080428dcb000472c46cb80024e920ecc00103b11a760008a508d2b0004a0f4693800256da345c00128391a0e000895c8ceb0004b34429f80020a7a333c0012a29196e0008cc28b0b00042c2464f80025a72323c001107518ee00097128c5b00043274629800247e2061c0010185070e00081c2839b) (q (ReplayFast.packedGroup 6 0x13ae9cc870b14fd128e87e912504fa3c8a23ec47d231617fc8c3447d8c2a180c8c740fd8c2e03f20c2c18508f90c9e04783268887110c719423986a208e218dc5130635020e309808288cf0f0c4e842538ec2094a22ac53504050ae615c800c8327064cb8744318e521a9a158c26d0561102635f86ba865b1a0c75b4327811213aa18dc09108a90aa653e866b0e91009e0138ddc85274b9c053426786360aa2055ccf50eb602aa038c08900e102ae3b0875d0ebe084c3c4840904cd01c610a807101560104045901f0afe0c1c20c903c8157022c10a8071203e33d42c2905b099a181c02c407181160c9c2d88215015631441498071011e1bda149c1990b0901c61498639099a01c2193c08b18a215fc341821485ff13e4b6b8b62855343ec18d8ff5063e452a055c0ab1d3a04ac04590aa8197271c0838103139102ae04582150afe0aa406580ab05fe0dc4344876f06d50aa6045857f042a0c1c20084a2852738dc0958fcc84cf1bfc505421581160a3a003c467000d03f607e82a8841f156c30c91031e52401c89c8f5122b105ce00c8326828b061c91a402780b2490c0db8027006300c40a2816702d638c40448ecc828b3b540448e9e806342b47e18e5502fa02247774027836e490c0b780a9184e0164010801d02e6009c0a2853f035242b401890a902fa03cc2aa8eef008a047c08e85990f5a083c8468dc908a1083e10a8219041e518c6c0829320e1051692181b702e601640108267028a059c8c8426782de00840db832d29fa490c0b98027003a309c8568031211a1a0c0788215215215543d64215842a099c832432d80a25b5473d41739f8610c4010416f80b200840b981b702de17b2133c219041e41f4196907082e706dc02c8089017905be921806f011605bc133817702e63b32133cee102fa3eba0c2c7d9025a04fc7a341659de2061415c8164830b4a140c282b904cd061615c8059004206140828bf50f262fca0c2c63317ea14ac15c805900423bc432d8185178918ce3c986328cb71d742d387668c6714ac15c805900422fcc32081851de22f0a295d3130a564a14562452b8572196c3c9852b0dde0ae402c8021036e4c4c5638abd0fca4efc77881a92c9a0b1c55885e5210d14ae3c982b900b24c4c56383b50cb6020215cc021008213d415c9285158a14ac37e87e48a57008402084f51b2e1e7c27a8a952cf23bc43c09337144e2ac456182250d46320441a83cd155e599455e42b9a50a0ae42958811102e0084020879f16724cdc3198c0a902f4a145b5452b80420dcc1c88379102e4a3c2958b6a902f0dcc010804116da4d1cb2e479f8eba191a15cc02100821e7c15c48118042203602086fd8a3e17a215cc2b90f264cdc933963d0f022db45b48b19075e59e43a08a49079a088c37e87468f3f008499b963d1de20de4408880d0f3d20465e086331649203641a87930f0258f41138041101a18cc59d9679147a0f343519665155e2cc2406d30d0d024cdc020875d181a1dc4405d2e705f2137a3cfc75d0f3e137a010c80b135e00846c4480ba50a1ff2404d2e725f2083457b47fd93661e243fe480580b206c433b454d93fe18e21e7c54d0a9214842e3402d879e03442f5844d0059200e3c987970ff9116622c953e8ffb00844d847f9932e1e5c3fc899f250a266a3fcc78f132d1fd621e82308fe313944b94757858208acb4146a193b607544e7462f8bc25c8a24bd2af17510db664189bc85974a3c3f882cb27ba0102165c49724da57a4976836d07c627044d489830eae1a8424093a90e2e25a4a0c8937154a26f49ee893712d2255c16583470c5e26dc0f18c9c86db0db424bc39f073a01043fa89a513821d5c1f18ef1034e263c21a848312ca49dc957877f092e25fa3fac39d00821fce3cb80208fe34f74020878f00411df63be944c872f3aac1cb8fa28f4f1e9c66347ef820a4cfa157c66b055d1f9e3cb879516f10d263598dbc84431b44ae3822106911f963f28aa30f1e2a723d2c51f0f491f9654e92850f2e2a7a0a0c443028206046f047e384be4c62099c133213d1c16031942e8d735e1c81040bb8e0a1ae405d861e829b053455947e186a2042cb0e47db87e64ed22afcd9f251a157a3ecd01702663d623ded67900811eee2de8c568f5f46b460085c917d51e9e02086448aa704842a9477b8132177a38ed3b30b0a484a33bc6770e3a247a3b3c51f25ce0834433467791424a1448d44338866382433b443388663f0a3acc543019224e23aac79700b11d461d983b1151d1cee24985c68e73030c18745e3a18e178c7d1472382ce3bba390c02b00b11b7636e845c8e3b1e3c02c470f8f2a016237ec65d0f791346268912c84df0d341374331866218920b2d0a50a4e1d7c2c3816511091b5e2e58b328d9b1d0465d46af879a1d2a05ac0b51cae0472268cf0b09a244ca356c7950019197e15a89328c5b357c0cf449793721c5c4998497154917ce89885f3226518262fe8609227517ce2fa912e8bcf01044b24505952217245494485890a14122b7c7fb08a11416361845c893f17242f9438b82d63aea1bdc33306f607a44b8437b86f60e2c0f4894a87af042428c82d1078e1eec3b3829c85d30ad489242678eb6221431288850eb6147c316417185aa0e749a540d38f3a1e5c13140838bce020a050c3bb0762279a040c15906a2) (ReplayFast.packedGroup 6 0x188e2b386ca8aeb067433b456385f21142197c32f12ed11be930857488d311a4237919b0ac646522e0c4590b8d15760ca83e30082550427f944d2cf21dcca27855d058e2214015854d0b8238542ff86070a7e420a2e0d44d0aba1dcc27f8269040714e4101454d8f1e558227fc1b700824f740c596a08873059c713436f83565c5a1a5c21d096e10e2191c97500410bbe7888ec305de3bea189d04f24de458a165d10f205604dc73b427d8596312c13e8909026e3c4a165d02521e204dc738424b8ba217244c340838dda020a09dc13b209a3a7409b91608277092c745813b1c85092e0a7824a837f06a44024039837e00e416a87150ec20b2c37e81bf00720c4c16a944f0e261ad4942873b00110c4e0df80390e2a19a416a85df06de485436f831327322a0c0ca857307790c4e0df82d50e2a1d84165c7450e7100e63b0803900f61bf40df82d505860b2c90a928507ea030c1de42cb85aa1d849a2845084ff0b543b091d708a100e6942803883cb088c3e5403985aa0c4c0df81e500720dba0f2c2d5062606fc0f2921500731a4417b803883cb079416a830f0f4622120f2c2cb05aa0c3c3d1808d037e079408b827f0696024c2a685c10ced0796165832303c90d2e16a830f289e06fc9d9874507ea3dcc31d873a83cb0b541878313037e54849d9874515063dcc17b845f03c90c8e165808d05aa0c4c187944f037e55041ed8633012600346d4854d0e8a1c5c7b995250f2a1f1a165c2d5061e513c0df8af5001a2bd43d1808d00b22acc9cc83f50cc2597213fcccd022e3a643fe809304d109ee27f82ca82e705cc00d423b84fe3bfc13d8f0a82e705cc88e422d8ec2188c11d801a837f0b543b084df0136144c0df822d01320d2c942800905aa0d349a5928f0ec2171c2cc8450845b0c8c9428513251e0d2c04c85c7001106fe9428513251e0d2c16a9361061a026404a808f0012094c0df83230b8d06fea9e81bf0a8615820dfc22d241a07940df87cf28c50d2e16a834b0e0e0c3c189809b011e4ecc3a2880f0f32485454182ab19b90d2e16a876101860d2c90a869128c655f416a86f68697550416a83e301321bfc08b81970e0e0c4c04d8633012a1444289928f0b8e2444719891306951c1e3b082d501851bfe16a87612afe0dbca0c869101861bde189809b2a2e07921decaf5001905d640389b6817f02fc1de81748dbb1c5c36e83b912d11b761e0871687130e241c88b068d7f01040db875b0ee215743ee85dd04d1173e2e787ef279246e235dc53904191a9e2f487190add1a2602082468197032c15d82fe899f134c2678f1a8cbf5bbc5c3465b887e094c0f4410b82161f844f5434b869644ec88287c11e55055630a81551cd2401a319d54107b64d0a30fce632619185e529872b1565183e184834e8377560c54d8eaf02ce06ea207c9fb081d094e731930d045e59fc12987c88c17068405e80588bf31ad426145c181da294a2dbc75d0db9160e22b84028a9b09a4099c6070c061fdc683412982b211042e0861f025204ca295c52b177217245d8452b8ba2172c5ea44e383b649aa24dc6b704e91086202842088eb4abc156893488b3171415683d513864a146c489be848f0084172824687ab1e3c01042e5a50a200c4a942ad8f2a0082123c78f12ad03be3ad85dc81cb0f641a740278ede1a043598027261a019ea4d8020804f009c3b786b30ee60e74593875b00ce5bc40728767001903963ad83f107e60b4c1a68cc12732126cadc866c80cf009c3b786b30ee60e7498f84e3164e1d6c03396f107e2091c169834d27321c2c62486672d35019e3b78681261a009c3b786b30d0e1dcc1ce931f09c62c9c3ad824701de0b4c1a686cb273214d462481e5241a004400a833f2ea2019c072828e81df1e5c98b93d901de1e3c28c8bea848f161c973871127320be422885170f2e03be9ec878f0a55009e2718b270eb613ac01340798e2e0b9432f40278ede1a043c2876f0d6601e42c3802729361dbc35980790b0e009c98f8247055a03bc0d8878f215616dc5d442ad8ede1acc3b980790b0e009c1ce80ef0f1e2d141d88b7a81df01e42c38797004f1dcc1ce931f09c61ff4015802680f31dcc1ce931f09c60ab43fe8079004f06dc07783d52382009a03cc2ad0ffa1dbc35986870ee60e7498f8b270eb600348fd92e70e8e0be418384510a2e153403c809b012e024c23a8ddd0cda11642c1454d96722e6c5f981f716d50ab61ad84e3164e1d6c27582478ede1acc04b931f0132091c34486870d021dcc1ce854d0bf201e498b80970f5e2e4430582ad02a24642305c5b100e117e62c385f88a9b091c2a645f981160ab40a8860b230e183c8c6454d8ede1acc9f7809700f1091e383876e81df1dbc340878501de1dcc1ce8247042a06dc3ad809b0126046431296c10b0e15340378676848f138c593875b09d503be2718b270eb613ac0db876f0d661dcc1ce821500f2091ca5590ab0bf242b203cc773073a031c03c879701de0c1c973802b042b0f540b740798f2e1dbc360931f2382031c3b9839d0d121a0410a82ad1b7e16c403c811d07aa20b22d8c189036d08568e080c71a261e2c73b878d1c0d03be0638773073a1dbc360879701de344c3c5855f0122565a077c76f0d821a24340931f01de0854156452b97522dec4e081f7168913e63ad875d0f91))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa401b87170fe6220c4098029126e4f1402983db12d20f141b6405380424ce40db90e520424d74947403787be0f841ec867712d206b40d94029805202fc080824f05be4ce4b3c93bf00a615443d381210b4e003434480410ff21c5c4a286430f7e146438c8972805300a411f83e5006e4ea41d0834e847f02fc99c85448053093c16f933927520e841cf87a700520afc063c421018100de360877104f202fc12782df0d8208fc99c875b07420e7c3d3812102b21a24020827b04ca098406381970532193c0548036818f0e7c13d826104ca0e8499c80bf024201043448159049e0b7c3d380c704f208fc17f829b034652ec01bcd5b006e0bba17fc0bf0d824ce4166c75b0d2509ee16f83a12672093c3d38d55018f4ea41d0839f005306dc0208689255e00a205fc0c7036e1ef405f4155812e02449ca40bf818e06dc37b92af05be093c99c80c7036e003413d87f900521c5c24089452636221c951878f0fe100a616f824f267206dc006894502aa0b7c0db800d017e1e3c16f80290ff200341278983137a212c19d8992817f0b7c173824f267219140db800d017e0d3c3c78969068e45320aac27905be1fe4173824f267219140db800d02b208fc1d78191031e0f941a789450a321e3c4c1897312d24c6c39683470e8622044438f11104e4a8c01b8c7b06a607b4339841f02aa345a063c40f00420bfc12782df26724efc9d487f9018e1e3c4b989a913820b3464189bd0bee1cfc310880110961cdc4c989b70dbe143217fc24f05be4ce417f834889031e3c4c1441facf24efc2a885a705be1fe40108577049e4ce4063878f1382320c4de873f25d6008a207c24f05be4ce417fd679277e1e9c02084e90ee5093e94282df267259e424080410f024efc09084e90aa2007c77885c50a2a0bfc0668797049e02b439042ffa6720bfc81087a9081e1c82127c2df267259e42408041266e11849df8781075e165c090875b0bba007c201824f083e17fc390808116b5120694292af2cf2091c16f93bf0ff200842a885a726721fcc4d2897f12de120498d8db7110e19dc95184f509c909ee1cf827a86eb1ba42424349acf2091a16fc2df2cf2160444242dfa77e0b7c33b85832cf2091c010834909d24ce42e683750ca71e3c4b94375a67204840db923a8693008499c896b06920dd22c1d3bf0ca50b7e99c82df0a8b4efc09042dfa75259e43d280ef09d206dc1cf82df02ca160c2a2858725ce19ec04d88650335160e3d2967909d203bc16f86c10ede0e7c2a28ef102ca06dc94284c70f5115160b293390f2e4a1417f42df8d821dbc1cf81b726720b7c13285450b06115c2639021210e430437d82fe8b070b7c04481b726721e2cb67877485bf06dc2c1878b0bda123416f810a8f170fcc1f882dfad520b7416f92608b074ce42c14545873e06dc39786c126721d6c1328db908ae1e2c6aa854507e10d2e1a581d68ca7161c778875b2cde1e0499b86530ae51eb63ad84508f4b1d6c26f479f8fe627023b9c77320411e2e0db933908ae1084304477582161f6c3b9c2130f1e3572304d339036e115c27490ac82371e3c08d45f7a55e260a2f9c5f30c1244dc2fb91388ea32ca42028b5c8e730be43a546f9812e1c52303c5d114d5165e3ad8666815b06dc3ad80890df202b22bccaa71d31133e2cb8cbe81430284362448d8af227741e188f488f30eec59e446782a20fbc233420f841e181c2ff8d1888cf11e48568619231d0f2e3c7964c8217119c08543878ea21f941dc8b14864737642678f1d09aa460a087c10f1655060e41b80d10baa040c0d5818285e70e141e582270b66470a002c23f05ce0bcc00283230f2e5a645b84323847e1dd2002d28524ee4abc00f8387047e1ce419184e91de208fc163801f0a2a12343b2844f000a173c3554765803e1932191c2c705ce010477883e3064601e42468515080e447a326c64d2101123628a82c7064601e484042f3847e0b9c1a882f307464bb2179c351047e0b9c3ba879706a208fc173848d0eca0e8c17991f313691d961a8823f05ce5a645d0448d86a208fc17383a323e612345fc45818b024b9a3a9c51f0eb6161c404405386e64ea4029473989265b041b196d289cb139438b46a18d422862395c1f714751c66166829c89d306fc40281ad00410d260ac81b7035a0d4409083b509d24a141f883f30dc20d243ad81590df30e94329c7a50ccd13a60db8121202e1e0c3c7821286eb0dd43cb93d886eb0dd4274456b8f2e2692274c1ad02b23bc494293130f2e2ee455f89a513f61c6a268c34309a1136600a800f0b7a230a1a1c4d90df10bd61a182f5050d12462d98105245e20a21ebd3231dde0d8477643c78bc21d0c3a983d70eca0f1a237c3ef02a20df2218c08d03390cfe7b484ed0f7210c422841fd89d23da41a682d30d960cfc98581fd0ca613b4218c49124d5036e045818f013213a47b4845308621a5406d84ad261607f4329846e88a713a4229856b09e2061c2b780910f721c62383d44708a61c1a38cc4ed0d224ada383c52723921bfe08a856e8dfb009c2a846f7acf21a22317d3130fc90f1e16883c70a3222f431785192b4d128e3488981011a09c211dc23b0945072618282070391179e2f386c48de727bc379818102da3baa379cf0b02d2421a2bac3a50ae911ce23991d48c671a4434086f304e5) (ReplayFast.packedGroup 6 0x16403380c681cb00a401982c7000a01040db86f30796558203cc09300f206cc0028041021601640448051036e4ce40b881cf03aa0e94202812101ca00c20eac089036e4ce43ad89fd0662182a0e7c1b7267235549738cc682e300140448041036e13a499c8170836700140208059005202240db84e900664ce4b2682c702e3421c775828702ee27f4808410b80b206dc01980290eb61e049898ef102ca5934163866705e901e60028041036e13a40198029267201e43c09313261a0b1c340877107460d8404a87650f52113c08286aa80f30014020803300524ce43c78797143e2a14600838d0b9e125a033c03326721e3c3cb8d57143d00d627f8004806700cc947839d2cda1d6c03c928500a6034c01a82c3011a025c1f7821e806b320c019928f073a01e4942875b2cda014c05f80050d66034c00685c500ce00d499c8db90f9a042c1f786e10e2659c404c81b11aaa3984843830512b5042e23093390f9a001401480c7012202640458e9f0646197a05fc3af017d034e3ad880a817f054437080ad85864e0a03cd285267200cc947839d024206dc0338213015a115c35c406780661d6c3bb966d251e0e7403380ad00f2014c1f840ada6720014947839d024206dcb3686b300521d6c36f8db90a220b0c04982f707e6042c27585ed042a14fc4fb4079a51e0e7405f848d0c11019e03380790ea60942033d66d1906019c12840798dbe23ca033c75b25ce1aec0ee4033800a010401980590f1e00cc002804109d206dc014806700f202b42c392f903d502b60028041036e13a4033802900f2519483a8c83250a286c056866b0ac246d486540ad805207aa03cd2850c7e1a848334033806a01e4002804109d206dc01493392cda4a3c1d1928500ce00cc08285c508920e541488e6080cf4a140028029251e0e8c0208066806702b40028029251e0e8c942804109d206dc99c90210cb253cc85683bb077e078c31f906703aa2cfc0198aca815b4a14b368005071a4ce45808b090b9e17145754079800a00d41c683c30eee001402084e9036e00a499c875b2cda4a3c1d182a30f1e019c060865906ba171426f84b9015a3982033d3390fb900d60149339006a4a140338005008200a4942807900b21e3c4e74079a51e0dcc002804109d206dc99c807907860a8a03cc005020a4ce40208029251e0e8c9428c832cda06dc359875b14f62a042e28a5d0ea629ac425836f14c653cc92785bd045900d6a278079000a00a499c875b006a29b452a8a492cda4a3c0298a3d076207dc04085170e421eb42c38738806b00a499c80d3250a00d2069c0790f1e00a40699285149d034e3ad966d00a600a406983af07621e0c52240d3800a041c3ad966d00a606c49478373190616b4359802901a61d1c3a587390cba0d142b184df0a2e570441e841d056636e40b885c9050228dc51c863d147d05c600280290e561d8a069c005020e4a3c1b9966d00521d6c2c3853108a20b241aa88370f42127c9428a6a80f31714013406794da00d63c78a70800b001403380350ff2161c23b833c806b019c1ea8005133e01e422c803480f30f54002899f0ea61e7a033c06707aa1d6c002899f0fe6098c26f4067800a1fe40698020806b03bc43340238b0e4e62002c07900ce01e401a8171000a00842a793390d661e3c2028c832cda26f42d3873f084202646dc91330c2a008a03cc54f000a05c401a81b300523bc41d7877f00421e0c00f84f508c201e4203879720fe26e4226898e83670ebc0bac1b7018d05c6010854f26721914778824a82130a540fc842d08b900d600283af02121d6cb36878302e21c5c36e87bf017e0b6c21a803508da158201ac247005200d432e85310e8d05c600283af058604260148067262a0b1a01ac3c102ea24da002c021267200d40028944806b00d40338005800a1e0201ac03506a2001401080292cda4a3c3c183a30f1e24dc05f8969190220dc3d0931b08b2260a05fc0290eb600de660866b09d500d601a8021000a1e0c3294035806a00842e48005005200dc3c78783018224dc2d880bf0e2e025c17440bf836e025c32b4037848e00842e480052e7e00dc1b880c1012e1dea01bc0290eb60b6c1a785dd03c6397a01ad6a1000b0f540109339000a26a4942856a800b00dc0028035020200842e48029126e1c5c15a82230a9e1d6c3cf8c83137a02fc9ee8247039e25a41ed81b709d2199c843808d0ae902fe3cf966d251e00a43ad83ef0746014e9cc85310d9500d60148037000a24dc08080210b924ce401a897304260f944b48c81106e1e8498d85f6806b00842a783df07b206dc33b84e912d205c4152824727ea0d1c84a4005800a0084942803507d2014a01ac0050a32008401486fd0b4e02fc77883eb0e2e1e5c499896512de263c1bb80351b1d02fe01080538cee04243cb896e806b20e436b400582020f8c1ee867727ba0b94942802100521e5c4998965006a001201bc03700a6169c05f85a70df902fe010854f00521d6c1f183e107ba59b40db867709d203ac16380791f7a1e5c068877d0bcd014e01b80210b5217da01bc51900421724014858f110e4a8c01b8053126e4d544b940538a3200842e4858f110e4a8c01080290f2e4a149e740378a3200842e4858f110e1fa43f9803707c60f7433b84e903664a144b240378042172428c858f110e)) (q (ReplayFast.packedGroup 6 0x9c033875b0076000ca8c80910106029c06486ca8007000c03c8027003e025c033921302a202dc2d8807d054d02de0018027010306940db407d800601e4013801f02a2025c99c875b0b62231ca3792270d2500ee0018079004e007c0288097036e019c06d96910e79000e013801f00a2025c0db8067031e064400181fd07de1bb46ef803b067d000e0028027016e024400f93390f9a06dc0c5800d00a2019c01992af0236000c82a8ea7060e04dc8ba4003804e007c03380b701921b9c1f78279012206dc0c793390f9a01f40c8818b001a01440ac8033012e020408d913320063c9c75391570a12468c00e80f104321f0c29f854300061eac8d08469232d03260138091003e4ce43e681b7001a014401985390a761304040811b234502de01381b703160244041c027003e4ce43e68005036e003402880331bf235642e2811a80f3009c00f8005036e00340288033267201e43e68d750236020c04885c509ad020e0288005004e019c06480910b8a10242254079804e007c0db800d00a200cc01480972d2201e42a6912480f3009c0db800d00664ce43cb87ae80a30264013c0270dfa3bc40778051000a4ce4033875b004e16f40928045005200cc09084f5058e1f4c77882b90dfa05644638781261a2bd499b963d032a1a0429f85870a62033410487710ac614ac2ad861b07f5009e0338079004d020600293390f1e093203cc0790a7e14e43ad820d0e9501e6028802900f217148e040798196020c03c80052672205203cc05101961d6c99c80830242020405b80790b7a140c93d4079800a026c70a807904d1020e99c805100ce1d6c3b680d30a621b9c072808301de1bb434940ef8066171428a40838196034c3b680670a621b9c072875b04d601444d193390eb61d142de869301060492072c0810066001401482c701c9020e028804501024ce4002812102b2231c3ad8109010608143e681a307f60a6430d855a81a7032c99c805102420ef403393990eda032c040933900a2005c463812101a6065410d80f5021203e43a78305040a026c07796c316e503be019800526721f3428a846301dd042602893390eb6129207cc09b00ce4e6402880d304364ce40908195032e1db40408159118e00cc102866d01f21bb428a84b10e4a083a07cd339059a0142069c0cb01a503be2f184990962186407c906911c642ea069c0670e724e6499c805102421d6c12c86952e55032e03380d3019503960a883ef0a9a162a065d2ed23e62bda05bc067000a4ecc2374081800a4ce402881210056005c033875b004e161c3a592af09be1aec39c8c7323e6111203cc03300524ce441f82bb0f5d014602880790102019c3ad86fd0a7214fc398874a81030014049821c80f3019c013805100f200cc01482c72626019c3ad80b70b0e00340298080816f019c00293990102034c015408187e2085203cc07900a2001404980810136048a040c093000a026c07d407980a201e429f809b15e901e6013806680a3020403c800526721e343cb80512022357415c8f4c80a302043cb878d00ce009c2d38079000a00a499c81bf080e106420982b91e9a29ec5b7902926a6409c3518225060e23b40288650810301e4019800500524ce404080b720f64bb40d88b9b14ee2dac1768bf2816f019c0138079006600140149339016e29dc5b58bf305da17145cd40b780f200140d880b70ca2025432640b780ce009c18395f2810300cc002802927a101e603c8033000a00a499c809501021bec20d81090196406a040c05100ce009c2d38033000a00a499c84110836101404080cb02a602dc3ef91e926a6279c5b1836f16d502062028417083600cc01480810216292a040c2b501de101420d841100ce009c2d380050102041c99e8c9681030ad420280332672020203cc0670066001499c807901ca0de420d8417080a042408582b502e2041c040c08102ae4f620b8d0151c76404c12283052019055e019800500524ce477884f5089e2ad428e8c96821700141bc8067004e169c173803300524ce43ad96e72d7e29dc3c7901520262a1417c834d1de22904530845105a2172c28b829c821300a415d878d0f2e0ae453d40e580f2039415d82b501df1f940198b6b0f1e13d45bd40e5806600a45258797149102060198029267229b415d8bf280f300140df80330052001499c80cb00ce38ec03c8081048a403418580c7860a055a040c029267202dc3cb80591492101404040b7806600a40029339019629dc537836f139901e60198029000a4ce406584112029019e0338079000a01040db8029018e03bc10e83a324ee02dc0338079000a01040db803300524ce432886ab2c9a113c082836e818f019c03c8005008206dc2749339018e0874a5d88850f4e251a063c75b0bba001401483a3016e019c03c8041036e4ce40cd87dd0f8902de063802900660b1c98980b6818f00a401982c700ce01e40028041036e1d6c9e685dd0cc902de0338079000a01040db93390eb60d3c97387a70bba100a033c067000a010499c8781261a4d742c64067a4064ce40028041024201e40db875b0d7e0d841b2836300ce02dc03f8de1018e10043b68337069e10d4084851f255502de99c800500821f740904067a672001402081210d7e0d8403380e5008a047c05b869c818f0014020817480cf00a401982c7036e) (q (ReplayFast.packedGroup 6 0x1e541bd416f86e20ddc0b743838baa49ca0b7c79526260e240b7835d87da1e020b7c38926260dac0b28059036e13a46c8816f28e65b7c1b0838282df016451383bf02ca364427481b714be01ac1eb80e902de3f041ae8492871358ec1b5822302ca01640db84e914ce427c2f58ef114bd0e0e4af8fc086f71e4c53b43778f2a0ae21b8c793250a29ba1b6c7950f122c221b5c39103d50d56156815082ef0d5480f8ef702ee43221aaca2f1ae10d4e36193410e0a006a156c2d3092507ae01088030f2a07ac10740538046014a0f5c2ad00421e3c94281ea86930b7c2d0415da12e0564789973d02ba48d481f434585b20b5c3fd84251e610ba61748058866f0cdc0bc434386c200e4901433f874a0d8430b43378d8a06cc0af8171005a042a123c33726460dc20e5c661012a1d5a017c6610582072c01789688397023c3cd402f8d6e0b046a586b7058200bc6dc833e805f228c415889b103a0b044de8741062e1d840f5802f075e072c0f6883118f6548c1cd8246839723ec48283730736072c61b8246867f26f43a089930da20c5c19f82c1045e07b4418864b2d06197404a8382867f0b0437096b3011e210205cc2d9017100b60f786d300590cf63c98264865b1dacabe4205840a3bc4002420593f601645f985e51785028e3e680cd250a028a073c535067e11ac2ee86cb01ce0cf429a853f012202642a084c1067e11443a28683012e0cb422a82d7036e0a041028005261a1a043718b970cd908160ac808b012e026468f86690b3a081413e84da867f1d74331433d812e026438a8749069e0bf427c80c2815702ac0ef415782ae2e7c3c481ce82af1e543c78156814714ac5f980a317bd0cee136809510a905f60be8722866f08d49a4433393fa056403f85851da90cc609182d102e90c8ea28806686270fc431d83f4846f0524367904683a31d7c8d9856e802b004400a81d0809f08dc02742ff8f0a062c461400380063ce217bc0030e750bd6001865a85df000c1e742ed80060e22174c00314050b9600187e685bf000c20542cd80060dea165c0030e3d08a60018228857f000c95a409f8006027a012c00300490ace001843e854f000c32041e9800607a2152c0031afd0a8e001956e8473000c11c429d8006142a14dc0031c550a66001965c852b000cb39429180061052143c0031e890a06001838e84fb000c488427b80062b72135c0031e1103fe00180fe84cb000c68d42638006323a12cc00306d5093e00195f6849b000cad2424b800615ea11fc003145108f600192f4845b000c6e3422580063072111c003075108660018c10842b000c49a420f800626fa104c0031675080e0018b0683fb000c60641f9800630520fbc003144107ae00189c283cb000c5a341df80062db20eac00317c1073e0018b9c838f000c5e241b980062b1a0d9c003143906960018ad28337000c5f6419580062df20c8c003184505e60018be882eb000c5a1417180062f2a0afc003159d056e0018bce82af000c5d5415380063092098c003150d048e0018b788237000c5ff410b8006307a084c003075903e600183aa81eb000c5c240f180062e9a077c00314d103960018a7881c310dc07081610871038671c815b1c95036e00183a681ab075c3dd8e3281a71d7c2de80cb83720472064c2c5058608f2003c557000d02de48a815900de18940ac8915016e1c7406440b7816e032c0b681792029032e84b8161207d032648a80bd02b202240378585043a000c12383331e724fb464640b7a2c6411c0af909e80cf000c2e3405da7ea54f49ce4053a732000c064834d016e4e7413082d30926049c9758053038e017448892850f9a019a05bc0b7273103269cc834d05a60c4405bc1270e1502ae0019640810754b476881df1d0901f6915932300dd002e04985de800f001c00580d480f3309c0554077800601dc5228789148501de0018a430f264a145204067a2b6105c89d405180062e4a01dc47f255a17a2014c02905aa124a01ac5d70c0d00a6001876105aa137cabf85c70052579c00685a3006a000c3e4828b00061e543c78ad3150e2d1cab78c23179e0ad494481e4806b000c97a800528621e543c7802705162b4c5438c1d168e55bc2418c2304460ad435488a68053000c2e0876105aa137c0db8003198e06fc810801f020a009c7398bf4804f000c3ca8ece803f000c02c87950f1e2882002c7c90007019c00193dd00ce000cb83800300ce0e7400280350052157401392af1c82007c99c803b198e080c3e2403b8006019c16a87a4806b019cb508002804f019c3be8002803f00d4001c003004e06dc00f8033831e221200fc01f110a000a00fc03b004e001404881b7030e025c019801f080a265200fc03300ce000c03b8005004e06dc01d80970eb613c400f809100a2022c22981870ea21de4301840506862f1a019c00300ee1eb42b3875b00ce13c401d8005004e0244028808b036e114c0c38033012e3934098959716520c8c2fe8f6a80ef01e40138003036e038406e809700ce0b5c1008d9b244e01dcab68587241d01e601d8027003e00140488003036e0384028875b0116019c2298187012e4ce415381510b7500ee0018027003e001404881b701c201443ad808b00ce114c0c380972672161c28f87a50ffe1f5416b82fd0e9a54bc153815106260b2c13e85928007) (ReplayFast.packedGroup 6 0x56c17480730e8603441a3806b00e60c5c168815b01420c9441291d1112a07aa0afc1eb030622520adc1070245046e852866f0e8d041e0358377000901ce08d8153020e1b143af833500e64e34035410780d6041c987411b8236054e9ed806a8237046c0a7d38900d5046e08d81238d5a01aa08dc06b0d8a4ee4035836b03e207ac27487951de222cc02c8bc3158a56845b54107838603c602081ea80e71e24035c00500e649dc039814f041e01ac153811b02be20340d9843b01e101ce107821900d6046c09181071de213d40b8815f00e65c02083c20f024601ac08d8107043206cc0db812106dd042e39c879c80d7056c0a9806b021606cc10c85d901e101ae035815b02a501ae10c806b01e33bc40b8406b80d603c40a785bf2cf501ae265810b036606b424c84f70a2a43040458f2700d64c4c0af410b841e086402081690ebe053c29386cb02f223bc27a96090c52048c19885bd02be092c080811505ae478441a889f02161b8ca30410b82be05d40a7810b038a07bc36690fd088e5ad20bcc20f0b86053c0bc84f502be089c77881710db20d44293875f00825824365810102ea092c44788351026227c99b810b03de1b3426a828882f3053c3af81530432175c0b8820f0082161c38341698f1e054a0a7c14f02ea05e40b481532c761e0409183e707d23bc40af81b302e217ac10781a906f21c6a0b4c7770009053e0b4814f0366056c933815282d300140a781b31de205c4091817909ea057c91f93370215053e18b815902b6053c0a9415b8f1e08620a7cef1261a4cdc3758336827b053c09e8f1902d2458a0a7d0971dda060484f4143861a090c2138601042a18dc1cc413d82da5a1a098c2eb0a1e04f41c5410f86564b8a052c7470e96026c0498097058e0d3c08c866d26b6078429b856304e900de0ea81c7005a07f2013c027006e1e3c3c683c303e500de01b8005003e0ed41df83bb014a1b842948131032a043c0f24131806e001400f83bf014a14a437083bb076a1e545b78b3d021f15940cd8108814b2b243ca81a4806f1e0c98a80370f2a1e4c02c83bf158900de0fb83bf01d900be90993990c46199a013c027006e001405286e1005e04c40a1878916de0ec40878b3c8287077c1db81f882630014370878f0f2a065411c810fa59a049c0f5804100a613aa017c0052bce08d40208021049e1e3c01740a5804e00dc05285a303e900de3c19315006e4eb408787950f262b141dc8b38821f03b41dc81750f2e082201bc03701da0ecc132812281db0bec056c797037100de3ca8793158a0ecc5b54027828607ac3c18041021e1d84abe8027006e0296052878f2cc10296151879515920ee459e4027821e044c0a781010dc201040ac819b014a1c8411e840701da009a052c6e12a824b9c2538305014a07ec05640ed808255f43c7879502621b8496682250d5217a42d6819b046a03b42e494992e6e220c0ab863b2c2a0a2c23d815b044206420cdd57d0ec24b34275410f8082053c2028401080e07d40cd8223024e043c3c78795032a01ec11c410f824e088c0fa86e1008201ec3e98693021e0e7435a87890b66019c52641f5854a1e5434f419b80824acc160818920f241ec18281ca829f045c0f58041029e050c3c18c9b06a9053e0a78117080a101c111907b03360b1c27a80048337045c0f5819b00821e0c1aa419b829e4c5420381170446100484581eb00820d34203840520f6427c3bc94e70136341a0a7c11703d601040c481430f060d540a3c0970ef64ac20a1c781000904e62ff919e825b08c46da40e1811208dc070821c81e703842c2808b0a7e08dc02c808f22e103860458373011203842bf8045015204740468253011e018414c40e181160384022853f197216640478af50d4e0bb2070c08f0116051c1b9808901c21ea40968143128e406c2a1853f0a8e095c09c80f30aaa15f443c884d011a0b8c250412d882638ea070c08b0b0a022409b812d01c2398472d860300b1051e04583730b0a02242ca819b008a02a408e814f1c52051c71b853f1c6a18040468250839f0234129414f8b0a022404785950286053c7e6853f1f960114054811f03363f242fe90a50a8607d40e7425184a60a620cdce3902863f3a095cd2719f204ac62a40ed84a2066a030c06101d90e760ef81f9079208221cac57919d1055604c8154839f0dac0e742a5854a1f941e0819482ab1d1437c815500090bee17d815e82ab05543c04309819a098a0aac7450132025c38a815500090bee3ca8ac482ab024404b809902aa06dc15c818b07c60fa4986834f0d1e18cc111832917de09f4033917d0c0645ca13fc099072905561848373036e062c13f81b7073a024404b809906120dcc04582811cc6399c2768745069a0c241b9809701220a0413682fb1cc6022c1f781552d661a1432a85ab08561c3422d439d8122025c1b992670c3e0a02184c3730e8a026404b834f0e2a0b349d78004842b085417e8d050a721142124c78f0261085683d830904da393c82f82491e5e42143b4821483ef0e3c0fb4395812e022c167439188e2424c20d910a871f4a143aa81b2871b248c7658f3c81db03b4864861b23450e263ca816f82de0dee3c48a7a86e3088c2f4810882df1c3c1b5816f06ee1e541b88a670bc25c446378a730e664a6c248847514a90dde3ca816486e3)))) (q (q (ReplayFast.packedGroup 6 0x294a078c3610112073a072c22f0ec208fc0fa824681bf218c0bd40db8c461892065c699020d02b606580ad0155032e1a78263261a026c04a8632815b056413180ed2cdd01be03385990ebe1142035c37b01c901a6037819f003d00960f5816300d2036c078802503d607a400f813d287e064c04480a905e101a606d80f1004a07ac00f81e900d21b540448ab280d3036c0f580f1019601a405680df030601ac70a40df815a03669898262815b01a406d81eb01e20094065826903d2318c00f80ad07f22acc0b380d9011a07a483d81e3065e0e64831820b029607641f983f104f20c5c15e862b01bd03660f581e901b603c400f80ad1566023414240ad80d2009407881eb019607a40c9931d0f46012c05681d907e60fc419c8004815b07ac06d8025009603c40908e330b3609a46318c27003e078c0f781311a0e0412034c02501e204840f580db019638cc2cd959f184e048c057823101f201a40cd82e90e0501a60658025024602bc07c809b004a064c06d81eb01e201a406c826903d2192426980af18c6341c13180ad081a071a07cc0f1004a567c118812103d6036c719859b18c6309c07c412381b600940f581e901e2007c559943f184e16f2065c1eb03d2036c0788025003e52ec05480ca820b02b410140f99cc609b435e81e681770484613859901a902de49f8e2080db03a40b681811d8d0096094802502920b34078801f00da036c0af8161046e02dc03394bb097a53d466393f50d5d01b60948025029207ac078801f020a01b40d5815f01f2097c05d827d011205da05dc1ab003e048c25a82270112115c22080ba835712dc0334105829204a416682bf00d204140b0406d8252053c03680db050901b6094802501e21d1457a8d5d01b604a416681eb01e2007c670806c829304a40f5814901b608720a4c0f1025252ec166801f0356036c0a441ab81b6058609482cd00d2427a0afc129059a07ac078801f0afe075ca5d8089071904a60b181ea81e70254125406983d603c400f81ab015a08b2012c75f03d603c4b6f950b01b600940348089011a03cc0af82b6804b07ac078801f0252058413d85d90049058600f81291dca0584036410583d603c400f81491dca52ec044821c815b02b43c981d8815b02b47398ebf01e207ac1b68789020a4a8c469973314c90416a38801e815b03c40f581bf020a09ec056410583d603c400f81ab03d202b607885890242007c0f5810501b606dc80a40ab84c6007c3c98797261a0fac1f480370dc60cf405581fd015a176c104430d80ce108c88c831d22e5007e387838f003d0016b648004806f1bbc01b406b8dde01aa17dd7310009051e0a3800484ff09fc00240a58dde0292029c05300090bd619d80048397072c00242f386260012176c343000900ee01d80048193032400240bf817e0012005c00b00090bae3bd800485d316dc00242e58bf2001201cc03900090b8e24d800485a31b2400242cf8dde13e2165c80900090aa6154800485935a0c00242c7a8b60012162c75700090b0e22f800485830b2c00242bbaa4a0012146c28d00090ace33080048003000400242af89560012091c12300090a9e1578004854b1bbc26342a3859e001214dc65700090a66a208004852b59fc002428b86360012144c4b3000909d67ae800484b33c0c00242578dde2c72128c6f50009093e37880048497347c002424385360012021c043000908fe3728004847b1bbc14a42399942001211acde30009040e08180048453551c002422792820012112c84f000908863cc8004807b00f400242198c7e001210ac63b0009083e2778004840b4c1400241fbad9a00120fcc7b5000907deace800483eb17ec00241f38bde00120f8d431000907be299800483cb158400241d9a50a00120e2cda90009049e093800483871e0c00241b98cd600120d9c669000906b6161800483531b8400241a78dbe00120d2c6db0009066e35b8004832b1ad400241918d6200120c1c6ef058d05f6162800482f30b0400241758a2600120b8c511000905be3898004829f1c5400240eda50a00da050c0a12e6203b43ca8789159103b60509731034a1e3c0dc40a1845200de3c083e1006d01ce0b780e4806f00dc002879301d901ae002823f05760e2202cc259034e17a201bd3371de21e041ee83e3000a1e5c03580590412059401b406b8f260012016d4f303cd00160508159000a1e0403983dd0d8a49dc17d806b1de2112499b879517be2f0c0168c0a80e701cc1728b6a80e700143ae80a102b201cc2c4806b029e137c10282c90ece169c338414f81420564035807302e21b141e3814e82e30014050807300d622cc17d879517be0bcc0f541698ebe1c1a0afc37305e9048e3ae812281d305fc0be405d80ba03a20adc75f09b1054e3ae83748173149405c40038566000a091c6b50cf9041e3ea893a82071ad40ec40a181420ba427c80051de258f499b92e709be077417e834e8143048c174407382a601cc002849324a60d9c3c0407380e600140ad8317014209e41ae40a180d64eac083806b2712056c035870f00d602841c281ea814301cc068800502a605a42908cbf0e86041c3af815b062e03ac050815f158a1bac0f584e9036e040c7e08fc31f4e06bc135810d0d4e07b402296b282bf01cc0ad83170142057c035416980d605a43ca8b0482d3) (q (ReplayFast.packedGroup 6 0x6404b809900a6024410b40538b7a005c3e9812c8033098c01b805d0572019c012917109e612c404d834b27fa005c1a94013805e008c1318037004a1d7400484cf010e0064009805300f2011405e801f0c4a2aca03cc34b0691014e01b8025099e056c0db80bd0692025c1a9401984c6021c0178037004a133c011801500120744461959f02b20ae427a8019062a4d0c02980970b62061c04c835880a7098c01b80250046005401784cf11860744acf82b91a0e098c01180950136187a00cc2630f02062c0568d06802b006400a402f8046098c01b80250eba00bc02991e50022020a029c2630eba00dc01784f51de2010c04b80990252024498c8db48087075c3e98e32805f06dc06a402384c6002401b966f019e1e02004c009005e4ecc01280df00f6008c17b817500f6008c17b8043001200bc9d980250ec2014c03c94f301c901e603d84928047002401793b3004a010c011800300a606dc00f80791c664704044967b25522aca017c0530046088c3b08109005e0082004c02300120424111876101d5002602981b700121c2c61380da8013002403dc2db05a60092004c04300a606dc24980a90242505c9a681cd086a14e4004402f84d600ba03cc053003e01e403d89fd00b206ec1b080f880f70504719407980a6007c0228089023e110c0578080804701e40298043184e008c00f81b700f60094a8682db09261f74228886901e2041429c87c480f7014c0218c27004601ea03cc0530086309c011801f2c420094acf8c63024212fc0e88599007e01140db861700f21ec405d404380a60082011c02306e6014c01080e1073658ec1b080430f4e0304131802c8183014c0108c27036e007c09180270665010e029802301c200841b0963b045e06dc1b9826300860e5401380c081c30094156805c8047008c0e6802481bf00dc131405381be014c1ed8631008203841cd876101da06441a684ad043206e423281bd02e503b602080e100a60f6c1cd876114fe03ae341939880a7038402080530445038e12187cc81c301049d9804101c24e64167870a81c3049c02093970d164e6206fd63d04c5036e29f85b481b32bd429f806081a71d8c2e985d1170d033e0ac80aa819b021c13140b381660a0205ec75f0b321bfa03ec01f00b2098c10a81f900f902ce0fa83ee810f021c0ec879702c9021e05981d9010e12242d280cd09e602f43c0818b077902f60ec8037004a12240ad84bf0b4a1d7c00f943f036e1c0402c83ed0c220dc414080d2816707640668087006e13cc296852f0e8e02f40108c570b3202ca05ec1d9016f1e5c15c40b38912131431a84c0810f3bc40ec80870f2608f2043c1d90a0213f43c880f4810337840b6817f016d01e60ac81eb00b2161407b403b836600ea036c01f0ec22acc26f927080d308ac0e581790566023c110800480bb0484010405980da037a024c3f904160ffc18f80c4808f020403440218092021c0108585036e01640128079093a07ac0598067008e0364044821d0446013c07587011166148c915823102a5013e0b292e5096203ea023c0b303d601640128021010e127403c81b70b0a012400f8047017a09dc0278ee300ba331c1488402809f019c012851f25ca137c3238323019e0d1402783f6808f0124059806703d601e402c8025036e021c01085850112100c66384570a3e4b9426f856d09760d140238254816707ac02c8021010e127403c81b70b0a007c06a828f011202f413b9279052101e602c8025010e008406d866680b3021c01080b300f20b6c384805881b3021c0db801f017a01e401087090167021c010851f0ccd01e60108625010d00860db801f15ce007c3ae8761009201e40448457025633e401087eb04261e1c126407980f2138405984e91a4d02ce3ae87270092141c66340798eba1a5c3468761010e01241e980211aba33e46768cc708ae153c2658f6909ce15a4678808b19a603f424c806704fa01e2058c0b124a2076c63340b189861fd422e4087810e00940db80b30eba007c02480b1074a01a405c888503b207ac06680e104461b0c06c87d50d96033c14f40d9811e02242918231011a090418581c08167007c1d2806907e60fc4150826e810f03b41318049003e06dc05880ed074a02240ca808f010e00a4262808d0495021e00f81b7009202c40f883a5016610d49e681f923ae02340438679021102ce00f83a500d2023c07683f505e60a5c12540b180ce09f42664049865206dc247875f01621a3c343801f074a023407480d9009102c607180b30b3e02c424482f681c70c6424a801b01c60b7424940e9811e092a036c06d01d23b340b58fc2826304d44d181310132024404580970b3616640db8159001a044408a8223053a006c27d81b502921dfc2068461085e14f409e8283070e13441fe87d0827b04f41c3857107fa134209ec13d0bfa18720a4c1510506180c09ecff121ee3c7488f8f51228d04d609881b7053a4792098c0910116025c033827d026204840c388c702b2003411184fb036a099c3f68505064104c60f58091012e40cc70983fd026904a613e830c8247007c66380df81be3b52072c5bd08a211b4928886905c900b61b08363073608bc047808901ca1a3c091808d26460a9c16480430059048e0bc82c503f60a9c90f41079cce12a2082c3af088652ec19f40f9829a) (ReplayFast.packedGroup 6 0xde01980050042003c0cd800b012209ca019c0970041008e01080970042003c01980670132008a019c02f001e00cc07f81d9000a00840db8041065a00a4008800907de054470940338042003c04c809704961682017c091004100a6007800502f2008400e81f50132092a010c01d00520084020800f000a066c0058011005e0a5413880c70ca100be0028033001e066c005802f08ba00a4079402f8026001401080412afe003c34781a905be00ba019c013000a0084020957f001e002401981a9072600fa019c029001e002c008803302060a3a019c00f00160abc014c00f000a0084020957f02f20764014402f802200240a883ef0abd00a6049803e800b00440078005005e0084020822305f600cc014828e80670084002800b050e003c0c780970066161c14482390ae500ce0108041000a088c007809705f600bc008809904fe092c01483290f9a3562017c0210122024c002800f005e0bec111402f806e4b9c0178095008600cc017801125720ad40354043801e04643a2814e806f00ac017809500c100ce02080050446579c050402f800a003c020822305f600a2002c0110066087404a8089001600bc9bc8021001e002401b8093029e1d140d985af16420ae400280bf07de061201bc011005e003c15440338122003c0ec800b005e4de4019800f035200bc005801100120aa40aa80970512022c59082aa805f0104010400b8022003c01780370016087201bc00f001600bc0088373006e088c1af80270bd900de017869b0d221a6400782c303ea00dc12f81d9007f004400483ef02a217b201bc00f005e004410e825b04ba0bd2019c01100120fbc1408734805f003c04b82ea8017025400540118042010401782fd002214e400e8450805f57cc008402384960ca200ec00f024d00563af820c802300540488010802b002400a80a7003a0674010401d8112004200ac00f024e1d9a009c00f03b100460108041002a15fc18380130042010400a857f060e003c00881f725ce54dc17040158022003c0ca809909ba0a62008c0110041004e4f9874a8023004c00880410afe0c1c0048293033900460088041001e025c00a851f003a0c2c1b887d50d320b2200ec0410a3e17a40078023050236b4398801c8047032c14a401d80ae00cc09d40158026003404b950b002201040ac800f03b2005400e809904b100763e68f711d5a04dc82d4015801e07640738009014e025c1858307126202642f982590f9a3ab480491a323523cac871801d048a11cc00387b7233a016c11a9198802701c4008d50b04f9003e131802f0122010c011802f013200dc0098223079a010400a803f0022003c027872f05ee1b0c9288052809f00dc111875d08a219d404f8067012e1eca01fc75d0082013c291803f0632019a027c2230eba01043fd856f05ee1b0c02780538a6e130a027c2230d861a3c29280970161010e011802f013200dc00982230eba010402186c30fc6013c22e8487091615bc04884e3012e319a027c06509b9010e011802f1de2026415c83cd002a4c3434786eb0692025c2f980ff063a04e48d1403f8faa11441a28548805f008c15c8ef1079a00fc01782a515e900be01f802300821d7400a802f033a12740d08013079a5094021966500cd010e3ce8301009d00fe01182b9079a0d6a017c02305720f3400a8089005e01c409785f50c7100be0118089006e004c111875d008200540178319013e133c17b815b0d8608c422e84a32a4e01d4108402f80463bc401b801304460ae41e6875d0082005400480670d8600bc0cc877f064e16e434a402f8d86022427a83cd0eba00bc34886e3014a18cc3a5402f81721b0c218808f0161008e0108015802a1ddc13140198012062c0aa8130802b00541318013006e00942c3810a802b098c3c9810100260dcc004875d006e088c2de80b7003e06dc938943f023a08b4026879703aa08240ef80150e8603440d78fc303da0fb4902810d2d6500560048479006e0f441da862e8027037c0098019002a009417e802304c61d7422880c30926147c29c88e7067a0ae42a9872080471e4c1bc8264802b005400cc6af04c500561318013036e056404b80910012183c13680ab0f01004e01181b700260564020802f00ba010400a8023005e006404b80910116398c0838e67007d00be02080130032045c0118281002a0454017859b012e0244731803f85fe098a017d52d23ca3b440ed82808047008c00c875f0a4200bc2df8e330a9600fc21e856f008202d4228402f804600640098009005e014c21491c10112010c17780630222017c3ff89a3001a19fc09f90c11de63f2485b90b91279018e004801f246a035a029c043004600640298095002600bc031859b05de01e41318037050101e6129826d1cc600940f0825680c7024c04d842880a700646fe8043879a098a017c0cd0031008e00c8013043a02540668356803300bc02181d7043a019c25e94f500460104009805305020054184801880a700dc014404381be00bc167804300ce008c0098281059e098c27a83cd057216f400b823100121b0c02986930dc60292029c01305020b3c029405d81564dc4140402f80460244017878104c500be0ac80ab005e025c731402fa61a098a011c0df00b90066033832300c649aa009c02f0046098c01b875d0026019c02e83cd0572))) (q (ReplayFast.packedGroup 6 0x1b1c11d92e70f99004604c8009000a0514000800f02aa06dc045811724ce0a2404b82d10546028410385730f9a08ea003c0050002480c16a876109be003c0e18009036e045c0c4809701320a6c12c80a10f9a08ec01d8206800300040488007000a0004181875f1c16004c00f800f0012429404a80892382024c125859d03ea14fc1f782cb043d00060028007002214840078009002e00040a28bb30b62026404b80150512004c00f888500560564007800905a202fc10385f0802f004400385210026007c3af80250a7e479416b84508003004485285210ebe004c00f800f00020b2c0064001800a001c05480010a060d6a000c00701b2009400780070012004c233828d05020b040d48005002202a485285210ebe0b2c4d182890b3a150c0f28017003e0454047809b08c20da404282d70466014400082ab0e9e1f5c15881430069005e0088013003e003c24782248023003c0088171003203fc0088005000e02a4092804d001e012c00e8001002e00240e989a30132004c00f862d07de02cc1608f70803300440078174802f003c0ba80668023001400380a9024a0114026800f057600640078005000e02a4092804d0022005c00d87270042161c995874d1a0615b2010c013003e0f4c015401b801e001400380a9024a0134025801925ce004400b80ff00261d2c345868305c60a047b84019801e001400380a9024a0134008801701fe0114025801329fa211c6e482e305020aec6d684df1ee1005e0ca84c4802300144638007004a003c03381950eb1001e0078127000a003c00381a90036005c00880930452470200bc00f035200140ca80170c26093c12880c902dd004600d80070026007c008801900ce57642c3811a8033219c008c013003e00ac00780070026004400c82050502006c0028d07176616c40a3401b800e004c008801f001e05c40ba8095013200641348e330036081401580d303621e548df82488037001400780670b32161c1654019804a003c11183050589001e0098011004a0014007800902a20fbc0038175012a02646ee837d05f201ba003c0130022007c012800f000e00643138711021e071400d81690ab1006e009800907de0544008800f02aa1d141be8093029d0066009801100120fbc0a8801f001e00ac23e81550e8a087c046814e800f001400785bd0fa604940268045057600640ca80068033003c0098011001200144638201038a0fbc0a880ff00ce46446ee87cd028a05542b940078026004400b8005004a16f40928045001e013415d87d30012231c10081c507de054400f81592ab60b941c08bef08da077417c89a30f9a35d47fb8f23230a001c1cb40178d260012008c74b003e0014007801b0446161c0088099012e024400c824b1831004600f801b0b0e001400489a3001e088c012801105220274394872f197e008a008c01f0036161c01580050012268c14e822302b20094173800f0022005c3af859b03ea05441f7821f00fe023c6f982010c0a10cc7e180c51eb1005e00f801b0b0e004400280090446003c00b824301c6116c107817d0042086c0cb81a903fe0b12010c00f001202fc03f4011803e006c2c3800f0446066c14e8025000a37848f280a3034e07dc35280ff00220e4200fc1b70005006e012830f05ae0014007800902b2006c00f8e33028a2ecc2d88099012e47941258275058e054436380ff0b21007e012830f05ae0b6400291e52b75006e0ac8025061e0b643948005001e00242818587134600ac00f802100364704011c08903ea0d0200dc0050012161c4d181590056003c012830f00420b64281801b0e520c54173837f04d204cc04781a307de02cc0d68205241a0122010c0050012161c4d18025001e2ecc2d88099012e09d43638148803f161c29e8729000a003c0ca85bf0d4a1f4c07184c9013209a200dc00f0a7a0792008c31104c20c3a005c3d3000a003c125806100ce14f429882e5013a1142001c00300120fc40108003004a0014acf8c630242007c02c804503a1000e00780090022002c007800500220d8401c80030012006c1b3806c8037001400883670112006c007808d01d2002417982f68037003c00283af05da110a008c0050022480c00f8011000a003c004801b021200b491a80588037007c0088005001e002400d8069269e00f499180590043001400492348037007c0048003004e0df4044815c8023003c01c83732afa0b540028c27004e137c00f8005001e002493880590062004404680e900f90046002800924e2007c0ab805500ee01cc1c1838901dd002e03483f4800b003c002819b0042008c0058487087a208a005c005004206dc020832d0052003c004800b03b20fba005c005004206dc020832d0052003c004800b03b20542005c043004600840db80050016146c0c68046801700840db8041000a0024014800f0336002c00e802f004612bc22e81a5040e549c17480370a6e12f40f980110066006c06e803e8087008c0028021036e0104005804f0086076c04880970481013e0118021001e00140cd848b1045010e0118021036e0104007801b27fa026404b824b051500de8de802280671fec9f9402f804654dc0198023004206dc0208005001600dc0178241060a002c00e800f004607cc01081b7008200141968029002200240ec92e707de054401fc7cd1c99) (q (ReplayFast.packedGroup 2 0x6a40d693828017002c0088001001e0014003803906c20024306400b8022001c000800f00720034005800506c20024047821e801700040028117000e002c1de4011800e000c0008007000a003c01c83610385001e0028bb3012e0264007824b0022001c0008005001216c40db81c3057609d402081170142) (ReplayFast.packedGroup 1 0x7ac00380010082004c001400180020014008811305aa001c007800900720d941b0800b094e4b9c2c382890392)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37217 : (runProg 6 (evenMask 217) (s37217,get4 s37217 0) p37217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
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
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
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
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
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
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h32 h64 h72 h78 h96 h106 h111 h112 h123 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u72 (R u68 Z160 68) 72)
  have u66 := (R u72 (R u68 Z164 68) 72)
  have u76 := (R u72 (R u68 Z168 68) 72)
  have u84 := (R u72 (R u68 Z169 68) 72)
  have u100 := (R u72 (R u68 Z170 68) 72)
  have u8 := (R u72 Z334 72)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37217 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3514,Z7279,(R u1 Z7 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5022 u112 112),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5834,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2461,(R Z6702 u111 111),Z2461,Z2461⟩⟩,⟨⟨Z322,Z3737,Z7428,Z322⟩,⟨Z1141,Z5186,Z1141,Z1141⟩,⟨(R u53 Z1879 53),Z6084,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2737 117),(R Z6826 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z599,(R Z4669 u112 112),(R Z7620 u111 111),Z599⟩,⟨Z1320,Z5396,Z1320,Z1320⟩,⟨Z2044,Z6298,Z2044,Z2044⟩,⟨Z2892,Z6972,Z2892,Z2892⟩⟩,⟨⟨Z725,(R Z4847 u78 78),(R Z7773 u111 111),Z725⟩,⟨Z1507,Z5657,Z1507,Z1507⟩,⟨(R (R Z2266 u42 42) u60 60),Z6486,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),Z7122,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3568,(R Z7304 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,Z5056,Z1023,Z1023⟩,⟨(R u1 Z1674 1),Z5865,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6744,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),Z3791,Z7451,(R u1 Z389 1)⟩,⟨Z1172,Z5233,Z1172,Z1172⟩,⟨Z1942,Z6144,Z1942,Z1942⟩,⟨(R u53 Z2756 53),(R Z6860 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z648 u78 78),(R Z4751 u78 78),Z7655,(R Z648 u78 78)⟩,⟨Z1358,Z5450,Z1358,Z1358⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6334,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2928 57),Z7005,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4876 u78 78) u112 112),(R Z7834 u111 111),(R Z755 u111 111)⟩,⟨Z1544,Z5694,Z1544,Z1544⟩,⟨(R Z2345 u111 111),Z6542,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3337,(R Z7160 u111 111),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3625,Z7356,(R u65 Z207 65)⟩,⟨Z1082,Z5098,Z1082,Z1082⟩,⟨(R u106 Z1746 106),Z5994,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2610 u122 122),Z6769,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z461,Z3854,(R Z7476 u111 111),Z461⟩,⟨Z1212,Z5291,Z1212,Z1212⟩,⟨Z1972,Z6206,Z1972,Z1972⟩,⟨(R u117 Z2788 117),Z6897,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z665,(R Z4776 u78 78),Z7688,Z665⟩,⟨(R Z1392 u123 123),Z5502,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u106 Z2177 106),(R Z6390 u111 111),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3014 57),Z7056,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4900 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1562 32),(R Z5733 u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u106 Z2380 106),Z6602,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3384,Z7192,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u72 Z258 72),Z3686,Z7400,(R u72 Z258 72)⟩,⟨Z1113,Z5144,Z1113,Z1113⟩,⟨(R (R Z1816 u67 67) u100 100),Z6042,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2672,(R Z6790 u111 111),Z2672,Z2672⟩⟩,⟨⟨Z538,Z3886,(R Z7536 u111 111),Z538⟩,⟨(R u121 Z1279 121),Z5338,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2010,Z6256,Z2010,Z2010⟩,⟨(R u117 Z2836 117),Z6923,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z709,(R (R Z4806 u78 78) u112 112),Z7737,Z709⟩,⟨Z1476,(R Z5559 u112 112),Z1476,Z1476⟩,⟨Z2212,Z6450,Z2212,Z2212⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7079 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z908,Z4962,Z908,Z908⟩,⟨Z1594,(R Z5800 u112 112),Z1594,Z1594⟩,⟨Z2414,(R Z6644 u111 111),Z2414,Z2414⟩,⟨Z3456,Z7244,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3531,(R Z7287 u111 111),(R u1 Z15 1)⟩,⟨(R Z969 u67 67),Z5032,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u32 Z1617 32),(R Z5842 u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2465,Z6719,Z2465,Z2465⟩⟩,⟨⟨(R u72 (R u68 Z361 68) 72),Z3749,Z7432,(R u72 (R u68 Z361 68) 72)⟩,⟨Z1155,Z5204,Z1155,Z1155⟩,⟨(R u117 Z1905 117),(R Z6092 u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2741 117),(R Z6836 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z615,(R Z4734 u78 78),Z7637,Z615⟩,⟨Z1328,(R Z5402 u112 112),Z1328,Z1328⟩,⟨(R Z2055 u8 8),Z6308,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2901,Z6978,Z2901,Z2901⟩⟩,⟨⟨Z733,(R (R Z4852 u78 78) u112 112),Z7783,Z733⟩,⟨(R u32 Z1512 32),(R Z5673 u112 112),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2295,Z6502,Z2295,Z2295⟩,⟨(R u64 (R u32 Z3268 32) 64),Z7131,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3577,Z7333,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),Z5071,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u65 Z1698 65),Z5956,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6749,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3806,Z7456,(R u65 Z418 65)⟩,⟨Z1177,(R Z5251 u112 112),Z1177,Z1177⟩,⟨Z1951,(R Z6158 u111 111),Z1951,Z1951⟩,⟨(R u53 Z2760 53),Z6874,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z653,(R Z4756 u78 78),Z7665,Z653⟩,⟨Z1368,Z5462,Z1368,Z1368⟩,⟨(R u121 Z2123 121),Z6342,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2941 121),(R Z7028 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u32 Z761 32),(R Z4882 u78 78),(R Z7843 u111 111),(R u32 Z761 32)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5704,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2350,Z6552,Z2350,Z2350⟩,⟨Z3352,Z7176,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3644,Z7364,(R u65 Z214 65)⟩,⟨Z1093,(R Z5108 u112 112),Z1093,Z1093⟩,⟨Z1771,Z6004,Z1771,Z1771⟩,⟨Z2634,Z6775,Z2634,Z2634⟩⟩,⟨⟨(R u106 Z476 106),Z3873,(R Z7483 u111 111),(R u106 Z476 106)⟩,⟨Z1235,(R Z5297 u112 112),Z1235,Z1235⟩,⟨Z1976,Z6218,Z1976,Z1976⟩,⟨(R u53 Z2808 53),Z6905,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z669,(R Z4783 u78 78),Z7700,Z669⟩,⟨(R u32 Z1405 32),Z5521,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6410,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z7062,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨Z859,Z4913,Z859,Z859⟩,⟨Z1566,Z5742,Z1566,Z1566⟩,⟨Z2402,Z6610,Z2402,Z2402⟩,⟨Z3390,Z7196,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z281,Z3692,Z7409,Z281⟩,⟨Z1119,Z5163,Z1119,Z1119⟩,⟨(R u4 Z1827 4),Z6050,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2697 124),Z6801,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z4035 u78 78),Z7574,(R (R Z544 u67 67) u76 76)⟩,⟨Z1296,Z5361,Z1296,Z1296⟩,⟨(R Z2025 u111 111),Z6266,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2846 117),(R Z6929 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z713,(R Z4812 u78 78),Z7748,Z713⟩,⟨Z1495,(R Z5567 u112 112),Z1495,Z1495⟩,⟨Z2224,Z6458,Z2224,Z2224⟩,⟨(R u64 Z3174 64),Z7098,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R Z915 u66 66),Z4977,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1598,Z5812,Z1598,Z1598⟩,⟨Z2418,Z6658,Z2418,Z2418⟩,⟨Z3467,Z7251,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3539,Z7295,(R u65 Z29 65)⟩,⟨(R u4 Z980 4),(R Z5037 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z5848 u112 112),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2469,Z6732,Z2469,Z2469⟩⟩,⟨⟨(R u72 (R u68 Z371 68) 72),Z3758,Z7439,(R u72 (R u68 Z371 68) 72)⟩,⟨Z1160,Z5213,Z1160,Z1160⟩,⟨(R u117 Z1913 117),Z6114,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),Z6844,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z638,(R Z4740 u78 78),Z7644,Z638⟩,⟨(R Z1338 u122 122),Z5414,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u72 Z2066 72),Z6316,(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨Z2908,(R Z6989 u111 111),Z2908,Z2908⟩⟩,⟨⟨Z739,(R Z4857 u78 78),(R Z7791 u111 111),Z739⟩,⟨(R u32 Z1516 32),Z5683,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2319,Z6514,Z2319,Z2319⟩,⟨(R u64 Z3278 64),Z7135,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3591,Z7337,(R u4 Z157 4)⟩,⟨(R u117 Z1059 117),(R Z5081 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1712,Z5970,Z1712,Z1712⟩,⟨Z2582,Z6755,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z427 65),Z3826,Z7462,(R u65 Z427 65)⟩,⟨Z1181,(R Z5261 u112 112),Z1181,Z1181⟩,⟨Z1961,Z6178,Z1961,Z1961⟩,⟨(R u117 Z2780 117),Z6885,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z657,(R Z4763 u78 78),Z7674,Z657⟩,⟨Z1373,(R Z5481 u112 112),Z1373,Z1373⟩,⟨(R u106 Z2163 106),Z6362,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7042,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u32 Z774 32),(R (R Z4887 u78 78) u112 112),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 Z1554 32),Z5721,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2357,Z6562,Z2357,Z2357⟩,⟨Z3359,Z7180,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z228,Z3653,Z7383,Z228⟩,⟨Z1100,Z5127,Z1100,Z1100⟩,⟨Z1790,Z6016,Z1790,Z1790⟩,⟨Z2649,Z6782,Z2649,Z2649⟩⟩,⟨⟨Z512,Z3878,Z7508,Z512⟩,⟨(R u57 Z1248 57),Z5309,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1984,Z6234,Z1984,Z1984⟩,⟨(R u53 Z2818 53),Z6911,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z675,(R (R Z4792 u78 78) u112 112),Z7712,Z675⟩,⟨Z1447,(R Z5535 u112 112),Z1447,Z1447⟩,⟨Z2191,Z6418,Z2191,Z2191⟩,⟨Z3105,Z7068,Z3105,Z3105⟩⟩,⟨⟨Z877,Z4923,Z877,Z877⟩,⟨Z1570,(R Z5789 u112 112),Z1570,Z1570⟩,⟨Z2406,Z6622,Z2406,Z2406⟩,⟨Z3417,(R Z7212 u111 111),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z304 u8 8),Z3722,Z7414,(R Z304 u8 8)⟩,⟨Z1125,Z5171,Z1125,Z1125⟩,⟨(R u4 Z1834 4),Z6062,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2724 53),Z6809,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4167,Z7588,(R u4 Z554 4)⟩,⟨Z1305,Z5371,Z1305,Z1305⟩,⟨(R Z2029 u111 111),Z6276,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2871,Z6938,Z2871,Z2871⟩⟩,⟨⟨Z717,(R Z4824 u78 78),Z7754,Z717⟩,⟨Z1499,Z5573,Z1499,Z1499⟩,⟨(R Z2239 u123 123),Z6470,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R Z3206 u122 122) u128 128),Z7110,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z938,(R Z4995 u112 112),Z938,Z938⟩,⟨(R Z1602 u96 96),(R Z5818 u112 112),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2423,Z6673,Z2423,Z2423⟩,⟨Z3472,Z7259,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3550,Z7299,(R u65 Z33 65)⟩,⟨(R u4 Z987 4),Z5046,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5856,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u64 Z2473 64),Z6738,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u72 (R u68 Z378 68) 72),Z3780,Z7447,(R u72 (R u68 Z378 68) 72)⟩,⟨Z1164,Z5221,Z1164,Z1164⟩,⟨Z1924,Z6130,Z1924,Z1924⟩,⟨(R u117 Z2750 117),Z6850,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z644,(R Z4746 u78 78),Z7648,Z644⟩,⟨Z1343,(R Z5424 u112 112),Z1343,Z1343⟩,⟨(R u57 Z2095 57),Z6326,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2916 57),(R Z6998 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z748,(R Z4870 u78 78),(R Z7812 u111 111),Z748⟩,⟨Z1520,(R Z5688 u112 112),Z1520,Z1520⟩,⟨Z2328,Z6526,Z2328,Z2328⟩,⟨(R u64 (R Z3285 u60 60) 64),(R Z7142 u111 111),(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3596,Z7345,(R u1 Z180 1)⟩,⟨(R u117 Z1067 117),Z5091,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1736 u42 42),Z5981,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2602,(R Z6761 u111 111),Z2602,Z2602⟩⟩,⟨⟨Z436,Z3835,Z7469,Z436⟩,⟨(R u32 Z1191 32),(R Z5278 u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1966,Z6190,Z1966,Z1966⟩,⟨(R u117 Z2784 117),Z6890,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z661,(R Z4769 u78 78),(R Z7679 u111 111),Z661⟩,⟨Z1384,(R Z5490 u112 112),Z1384,Z1384⟩,⟨(R u106 Z2169 106),Z6376,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z3010 57),Z7048,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z811,(R Z4894 u78 78),Z811,Z811⟩,⟨(R u32 Z1558 32),Z5728,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2364,Z6584,Z2364,Z2364⟩,⟨Z3376,(R Z7185 u111 111),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z250 u8 8),Z3677,Z7388,(R Z250 u8 8)⟩,⟨Z1104,Z5134,Z1104,Z1104⟩,⟨Z1808,Z6032,Z1808,Z1808⟩,⟨(R Z2663 u123 123),Z6786,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z518,Z3882,Z7522,Z518⟩,⟨(R u121 Z1271 121),Z5326,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2001,Z6245,Z2001,Z2001⟩,⟨(R u53 Z2822 53),Z6919,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z705,(R Z4799 u78 78),(R Z7724 u111 111),Z705⟩,⟨Z1472,Z5551,Z1472,Z1472⟩,⟨Z2199,Z6430,Z2199,Z2199⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7073,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z887,(R Z4945 u112 112),Z887,Z887⟩,⟨Z1590,Z5795,Z1590,Z1590⟩,⟨Z2410,Z6636,Z2410,Z2410⟩,⟨Z3427,Z7232,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u72 Z315 72),Z3729,Z7423,(R u72 Z315 72)⟩,⟨Z1129,(R Z5176 u112 112),Z1129,Z1129⟩,⟨Z1839,Z6070,Z1839,Z1839⟩,⟨(R u53 Z2731 53),Z6822,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4491,Z7600,(R u4 Z561 4)⟩,⟨Z1315,Z5386,Z1315,Z1315⟩,⟨Z2033,(R Z6284 u111 111),Z2033,Z2033⟩,⟨Z2878,(R Z6943 u111 111),Z2878,Z2878⟩⟩,⟨⟨Z721,(R (R Z4842 u78 78) u112 112),Z7759,Z721⟩,⟨(R u32 Z1503 32),Z5582,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2249,Z6478,Z2249,Z2249⟩,⟨(R u64 Z3221 64),(R Z7115 u111 111),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z954,(R Z5005 u112 112),Z954,Z954⟩,⟨(R u32 Z1608 32),Z5824,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u64 Z2457 64),Z6682,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3498,Z7266,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3527,(R Z7280 u111 111),(R u1 Z12 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z5025,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u32 Z1614 32),Z5837,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u64 Z2462 64),Z6713,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z323,Z3738,Z7429,Z323⟩,⟨Z1146,Z5188,Z1146,Z1146⟩,⟨(R u53 Z1885 53),Z6086,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2738 117),Z6829,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z602,(R Z4671 u112 112),(R Z7624 u111 111),Z602⟩,⟨Z1322,(R Z5397 u112 112),Z1322,Z1322⟩,⟨(R Z2052 u8 8),Z6302,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2895,Z6973,Z2895,Z2895⟩⟩,⟨⟨Z728,(R Z4848 u78 78),Z7776,Z728⟩,⟨Z1508,Z5659,Z1508,Z1508⟩,⟨(R Z2267 u60 60),Z6494,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R Z3261 u111 111) u128 128),Z7124,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3570,Z7320,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),Z5061,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1680,Z5868,Z1680,Z1680⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6745 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3792,Z7453,(R u1 Z392 1)⟩,⟨Z1173,Z5234,Z1173,Z1173⟩,⟨Z1945,Z6146,Z1945,Z1945⟩,⟨(R u53 Z2757 53),(R Z6866 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4752 u78 78),Z7656,(R Z649 u78 78)⟩,⟨Z1363,Z5453,Z1363,Z1363⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6336,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2929 57),(R Z7006 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4878 u78 78),(R Z7837 u111 111),(R Z756 u111 111)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5697,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2346,Z6546,Z2346,Z2346⟩,⟨Z3339,(R Z7164 u111 111),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3633,Z7357,(R u65 Z208 65)⟩,⟨Z1087,Z5100,Z1087,Z1087⟩,⟨(R u106 Z1755 106),Z5996,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2611 u122 122),Z6770,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R Z462 u42 42),Z3861,Z7477,(R Z462 u42 42)⟩,⟨(R u72 Z1218 72),(R Z5293 u112 112),(R u72 Z1218 72),(R u72 Z1218 72)⟩,⟨Z1973,Z6210,Z1973,Z1973⟩,⟨(R u117 Z2789 117),(R Z6898 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z666,(R (R Z4777 u78 78) u112 112),Z7691,Z666⟩,⟨(R Z1393 u123 123),Z5504,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u106 Z2180 106),Z6394,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3015 57),Z7057,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4903 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1563 32),(R Z5734 u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2382,Z6604,Z2382,Z2382⟩,⟨Z3385,Z7193,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z264,Z3689,Z7401,Z264⟩,⟨Z1114,Z5147,Z1114,Z1114⟩,⟨(R Z1817 u67 67),Z6044,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2673,Z6791,Z2673,Z2673⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z3888,(R Z7561 u111 111),(R (R Z540 u67 67) u76 76)⟩,⟨(R u121 Z1280 121),Z5339,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2016,Z6258,Z2016,Z2016⟩,⟨(R u117 Z2843 117),Z6924,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z710,(R Z4808 u78 78),(R Z7738 u111 111),Z710⟩,⟨Z1479,Z5562,Z1479,Z1479⟩,⟨Z2215,Z6453,Z2215,Z2215⟩,⟨Z3158,Z7080,Z3158,Z3158⟩⟩,⟨⟨(R (R Z911 u66 66) u84 84),Z4965,(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨Z1595,(R Z5801 u112 112),Z1595,Z1595⟩,⟨Z2415,Z6646,Z2415,Z2415⟩,⟨Z3458,(R Z7245 u111 111),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3533,(R Z7290 u111 111),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),Z5034,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u32 Z1618 32),(R Z5843 u112 112),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u64 Z2466 64),Z6720,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u72 (R u68 Z365 68) 72),Z3752,Z7434,(R u72 (R u68 Z365 68) 72)⟩,⟨Z1156,Z5207,Z1156,Z1156⟩,⟨(R u117 Z1907 117),Z6094,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2742 117),Z6839,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z621,(R Z4736 u78 78),Z7639,Z621⟩,⟨Z1331,Z5407,Z1331,Z1331⟩,⟨(R Z2056 u8 8),Z6310,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2904,(R Z6979 u111 111),Z2904,Z2904⟩⟩,⟨⟨Z734,(R Z4853 u78 78),(R Z7784 u111 111),Z734⟩,⟨(R u32 Z1513 32),Z5676,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2299,Z6508,Z2299,Z2299⟩,⟨(R u64 Z3272 64),Z7132,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3579,Z7334,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1053 117),Z5072,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u65 Z1700 65),Z5958,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z6752,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z421 65),Z3808,Z7457,(R u65 Z421 65)⟩,⟨Z1178,Z5254,Z1178,Z1178⟩,⟨Z1952,Z6162,Z1952,Z1952⟩,⟨(R u53 Z2761 53),(R Z6875 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z654,(R Z4757 u78 78),Z7667,Z654⟩,⟨Z1369,Z5463,Z1369,Z1369⟩,⟨(R u121 Z2125 121),Z6350,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),(R Z7031 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z762,(R (R Z4883 u78 78) u112 112),Z762,Z762⟩,⟨(R Z1551 u78 78),Z5707,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2351,Z6554,Z2351,Z2351⟩,⟨Z3353,Z7177,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3645,Z7365,(R u65 Z218 65)⟩,⟨Z1095,Z5111,Z1095,Z1095⟩,⟨Z1773,Z6006,Z1773,Z1773⟩,⟨Z2635,(R Z6776 u111 111),Z2635,Z2635⟩⟩,⟨⟨(R (R (R Z487 u66 66) u76 76) u78 78),Z3875,(R Z7486 u111 111),(R (R (R Z487 u66 66) u76 76) u78 78)⟩,⟨(R u57 Z1239 57),Z5302,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1977,(R Z6222 u111 111),Z1977,Z1977⟩,⟨(R u53 Z2809 53),Z6907,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z670,(R Z4785 u78 78),Z7701,Z670⟩,⟨(R Z1418 u60 60),(R Z5525 u112 112),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6412,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z7063,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨Z864,(R Z4914 u112 112),Z864,Z864⟩,⟨Z1567,Z5748,Z1567,Z1567⟩,⟨Z2403,Z6612,Z2403,Z2403⟩,⟨Z3412,Z7197,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z301,Z3696,Z7411,Z301⟩,⟨Z1122,Z5164,Z1122,Z1122⟩,⟨(R u4 Z1828 4),Z6054,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2703 124),(R Z6803 u111 111),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R Z545 u67 67),(R Z4093 u112 112),(R Z7575 u111 111),(R Z545 u67 67)⟩,⟨Z1299,Z5362,Z1299,Z1299⟩,⟨Z2026,Z6270,Z2026,Z2026⟩,⟨(R u117 Z2847 117),Z6934,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z714,(R Z4818 u78 78),Z7749,Z714⟩,⟨Z1496,(R Z5568 u112 112),Z1496,Z1496⟩,⟨Z2230,Z6460,Z2230,Z2230⟩,⟨Z3183,Z7107,Z3183,Z3183⟩⟩,⟨⟨(R (R Z916 u66 66) u84 84),Z4978,(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨Z1599,Z5813,Z1599,Z1599⟩,⟨Z2419,(R Z6662 u111 111),Z2419,Z2419⟩,⟨Z3469,Z7252,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3540,Z7296,(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R Z5038 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u64 (R u32 Z1622 32) 64),(R Z5849 u112 112),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u64 Z2470 64),Z6733,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u72 (R u68 Z372 68) 72),Z3763,Z7440,(R u72 (R u68 Z372 68) 72)⟩,⟨Z1161,Z5214,Z1161,Z1161⟩,⟨(R u117 Z1914 117),Z6118,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2747 117),(R Z6845 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z639,(R Z4742 u78 78),Z7645,Z639⟩,⟨(R Z1339 u122 122),Z5417,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u72 Z2072 72),Z6318,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R Z2909 u128 128),Z6992,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z742,(R Z4858 u78 78),(R Z7794 u111 111),Z742⟩,⟨Z1517,Z5685,Z1517,Z1517⟩,⟨Z2320,Z6518,Z2320,Z2320⟩,⟨(R u64 (R u32 Z3279 32) 64),Z7139,(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u8 8),Z3593,Z7339,(R (R u4 Z158 4) u8 8)⟩,⟨(R u117 Z1062 117),Z5086,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1718,Z5972,Z1718,Z1718⟩,⟨Z2585,Z6758,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z428 65),Z3829,Z7463,(R u65 Z428 65)⟩,⟨Z1182,Z5263,Z1182,Z1182⟩,⟨Z1962,Z6182,Z1962,Z1962⟩,⟨(R u117 Z2781 117),Z6886,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z658,(R Z4764 u78 78),(R Z7675 u111 111),Z658⟩,⟨Z1375,Z5484,Z1375,Z1375⟩,⟨(R u106 Z2164 106),Z6364,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2951 57),Z7043,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4888 u78 78) u112 112),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1555 32),Z5723,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2358,Z6570,Z2358,Z2358⟩,⟨Z3372,Z7181,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z237,Z3671,Z7384,Z237⟩,⟨Z1101,Z5129,Z1101,Z1101⟩,⟨Z1802,(R Z6018 u111 111),Z1802,Z1802⟩,⟨Z2658,Z6783,Z2658,Z2658⟩⟩,⟨⟨Z514,Z3879,(R Z7509 u111 111),Z514⟩,⟨(R u121 Z1265 121),Z5312,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1986,Z6236,Z1986,Z1986⟩,⟨(R u53 Z2819 53),Z6913,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z676,(R Z4795 u78 78),(R Z7715 u111 111),Z676⟩,⟨Z1469,Z5538,Z1469,Z1469⟩,⟨Z2194,Z6422,Z2194,Z2194⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7070,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z879,(R Z4930 u112 112),Z879,Z879⟩,⟨Z1571,Z5790,Z1571,Z1571⟩,⟨Z2407,Z6630,Z2407,Z2407⟩,⟨Z3422,Z7223,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z306 u8 8),Z3725,Z7418,(R Z306 u8 8)⟩,⟨Z1126,(R Z5172 u112 112),Z1126,Z1126⟩,⟨(R u4 Z1836 4),Z6064,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),Z6818,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4175,Z7591,(R u4 Z555 4)⟩,⟨Z1308,Z5372,Z1308,Z1308⟩,⟨Z2030,Z6278,Z2030,Z2030⟩,⟨(R u64 Z2873 64),Z6940,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨Z718,(R Z4825 u78 78),Z7755,Z718⟩,⟨Z1500,Z5577,Z1500,Z1500⟩,⟨(R (R Z2240 u111 111) u123 123),Z6472,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R (R Z3207 u122 122) u128 128),Z7111,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨Z940,Z5000,Z940,Z940⟩,⟨(R Z1603 u96 96),(R Z5819 u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2426,Z6674,Z2426,Z2426⟩,⟨Z3488,Z7260,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3563,Z7301,(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u4 Z989 4),Z5050,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5859,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u64 Z2474 64),Z6739,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u72 (R u68 Z379 68) 72),Z3786,Z7448,(R u72 (R u68 Z379 68) 72)⟩,⟨Z1165,Z5227,Z1165,Z1165⟩,⟨Z1935,Z6134,Z1935,Z1935⟩,⟨(R u117 Z2751 117),Z6851,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z645,(R Z4747 u78 78),(R Z7649 u111 111),Z645⟩,⟨Z1346,Z5429,Z1346,Z1346⟩,⟨(R u57 Z2097 57),Z6328,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2917 57),Z7002,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z752,(R Z4872 u78 78),(R Z7820 u111 111),Z752⟩,⟨Z1531,(R Z5689 u112 112),Z1531,Z1531⟩,⟨Z2330,Z6534,Z2330,Z2330⟩,⟨Z3319,(R Z7149 u111 111),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3613,Z7346,(R u1 Z186 1)⟩,⟨(R u117 Z1069 117),Z5093,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1738 u42 42),Z5982,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2605,Z6764,Z2605,Z2605⟩⟩,⟨⟨Z440,Z3837,(R Z7471 u111 111),Z440⟩,⟨(R u32 Z1197 32),Z5284,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1967,Z6194,Z1967,Z1967⟩,⟨(R u117 Z2785 117),Z6891,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z662,(R Z4772 u78 78),(R Z7682 u111 111),Z662⟩,⟨(R Z1389 u123 123),(R Z5492 u112 112),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u106 Z2171 106),Z6378,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3011 57),Z7049,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4896 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1559 32),Z5730,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2368,(R Z6590 u111 111),Z2368,Z2368⟩,⟨Z3378,Z7189,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z251 u8 8),Z3682,(R Z7392 u111 111),(R Z251 u8 8)⟩,⟨Z1105,Z5136,Z1105,Z1105⟩,⟨(R (R Z1813 u67 67) u100 100),Z6034,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R Z2665 u123 123),Z6787,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z531,Z3883,Z7525,Z531⟩,⟨(R u121 Z1274 121),Z5329,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2003,Z6246,Z2003,Z2003⟩,⟨(R u117 Z2833 117),Z6920,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z706,(R Z4802 u78 78),(R Z7727 u111 111),Z706⟩,⟨Z1473,(R Z5552 u112 112),Z1473,Z1473⟩,⟨Z2204,Z6434,Z2204,Z2204⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7076,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z895,Z4951,Z895,Z895⟩,⟨Z1591,(R Z5796 u112 112),Z1591,Z1591⟩,⟨Z2411,Z6638,Z2411,Z2411⟩,⟨Z3430,(R Z7235 u111 111),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u72 Z316 72),Z3732,Z7424,(R u72 Z316 72)⟩,⟨Z1134,(R Z5177 u112 112),Z1134,Z1134⟩,⟨Z1871,Z6072,Z1871,Z1871⟩,⟨(R u53 Z2732 53),Z6823,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4499,Z7601,(R u4 Z563 4)⟩,⟨Z1316,Z5389,Z1316,Z1316⟩,⟨Z2036,Z6286,Z2036,Z2036⟩,⟨(R u64 Z2879 64),(R Z6956 u111 111),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z722,(R Z4843 u78 78),(R Z7760 u111 111),Z722⟩,⟨(R u32 Z1504 32),Z5583,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2263 u42 42) u60 60),Z6480,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z3237,Z7118,Z3237,Z3237⟩⟩,⟨⟨Z956,Z5008,Z956,Z956⟩,⟨(R u32 Z1609 32),Z5827,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2458,(R Z6690 u111 111),Z2458,Z2458⟩,⟨Z3500,(R Z7269 u111 111),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3528,Z7281,(R u1 Z13 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z5028,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5839 u112 112),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2463,Z6716,Z2463,Z2463⟩⟩,⟨⟨Z327,Z3739,Z7430,Z327⟩,⟨Z1151,Z5189,Z1151,Z1151⟩,⟨(R u117 Z1900 117),Z6088,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2739 117),Z6832,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z603,Z4679,(R Z7627 u111 111),Z603⟩,⟨Z1325,(R Z5399 u112 112),Z1325,Z1325⟩,⟨(R Z2053 u8 8),Z6304,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2897,Z6975,Z2897,Z2897⟩⟩,⟨⟨Z729,(R Z4850 u78 78),(R Z7779 u111 111),Z729⟩,⟨Z1510,Z5661,Z1510,Z1510⟩,⟨(R (R Z2268 u42 42) u60 60),Z6496,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z7125 u111 111),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3574,Z7323,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),Z5065,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u65 Z1689 65),Z5871,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6746,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3801,Z7454,(R u1 Z398 1)⟩,⟨Z1174,Z5247,Z1174,Z1174⟩,⟨Z1948,Z6150,Z1948,Z1948⟩,⟨(R u53 Z2758 53),Z6870,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4753 u78 78),(R Z7657 u111 111),(R Z650 u78 78)⟩,⟨Z1364,(R Z5457 u112 112),Z1364,Z1364⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6338 u111 111),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2939 121),Z7023,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z757 u111 111),(R Z4879 u78 78),Z7838,(R Z757 u111 111)⟩,⟨(R Z1548 u96 96),Z5701,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2347 u111 111),Z6548,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3341,(R Z7167 u111 111),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3641,Z7358,(R u65 Z212 65)⟩,⟨Z1088,Z5101,Z1088,Z1088⟩,⟨(R (R Z1761 u66 66) u100 100),Z5998,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2613,Z6773,Z2613,Z2613⟩⟩,⟨⟨(R Z464 u42 42),Z3866,Z7479,(R Z464 u42 42)⟩,⟨(R u72 Z1224 72),(R Z5294 u112 112),(R u72 Z1224 72),(R u72 Z1224 72)⟩,⟨Z1974,Z6212,Z1974,Z1974⟩,⟨Z2806,Z6901,Z2806,Z2806⟩⟩,⟨⟨Z667,(R Z4779 u78 78),Z7693,Z667⟩,⟨Z1394,Z5505,Z1394,Z1394⟩,⟨(R (R u106 Z2183 106) u122 122),Z6402,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u124 Z3098 124),Z7058,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z851 65),Z4904,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1564,(R Z5736 u112 112),Z1564,Z1564⟩,⟨(R u106 Z2391 106),Z6606,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3386,Z7194,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u72 Z270 72),Z3690,Z7402,(R u72 Z270 72)⟩,⟨Z1116,Z5157,Z1116,Z1116⟩,⟨(R u4 Z1822 4),Z6046,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2693,Z6796,Z2693,Z2693⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z3975 u78 78),Z7568,(R (R Z541 u67 67) u76 76)⟩,⟨Z1282,Z5352,Z1282,Z1282⟩,⟨Z2022,Z6260,Z2022,Z2022⟩,⟨(R u117 Z2844 117),Z6926,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z711,(R Z4809 u78 78),Z7739,Z711⟩,⟨Z1481,Z5564,Z1481,Z1481⟩,⟨Z2217,Z6454,Z2217,Z2217⟩,⟨(R u64 Z3170 64),Z7089,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R Z4972 u112 112),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1596,Z5806,Z1596,Z1596⟩,⟨Z2416,Z6654,Z2416,Z2416⟩,⟨Z3462,Z7248,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3534,Z7293,(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z5035,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z5845 u112 112),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2467,Z6722,Z2467,Z2467⟩⟩,⟨⟨(R u72 (R u68 Z366 68) 72),Z3754,Z7435,(R u72 (R u68 Z366 68) 72)⟩,⟨Z1157,Z5208,Z1157,Z1157⟩,⟨(R u117 Z1909 117),Z6106,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2743 117),Z6842,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z624,(R Z4737 u78 78),(R Z7640 u111 111),Z624⟩,⟨(R Z1336 u122 122),Z5408,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2059,Z6312,Z2059,Z2059⟩,⟨(R Z2906 u128 128),Z6985,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z736,(R Z4854 u78 78),Z7787,Z736⟩,⟨(R u32 Z1514 32),Z5679,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2316,Z6510,Z2316,Z2316⟩,⟨(R u64 (R u32 Z3273 32) 64),Z7133,(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3583,Z7335,(R u4 Z155 4)⟩,⟨(R u117 Z1056 117),Z5074,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u65 Z1703 65),Z5962,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z6753,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z422 65),Z3809,(R Z7458 u111 111),(R u65 Z422 65)⟩,⟨Z1179,Z5257,Z1179,Z1179⟩,⟨Z1954,Z6170,Z1954,Z1954⟩,⟨(R u53 Z2762 53),(R Z6878 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z655,(R Z4759 u78 78),(R Z7670 u111 111),Z655⟩,⟨Z1370,(R Z5474 u112 112),Z1370,Z1370⟩,⟨(R u121 Z2126 121),Z6354,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2943 121),Z7038,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u32 Z768 32),(R (R Z4884 u78 78) u112 112),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5717,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2352,Z6556,Z2352,Z2352⟩,⟨Z3355,Z7178,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3647,Z7366,(R u65 Z219 65)⟩,⟨Z1097,Z5113,Z1097,Z1097⟩,⟨Z1782,Z6010,Z1782,Z1782⟩,⟨Z2639,Z6779,Z2639,Z2639⟩⟩,⟨⟨Z493,Z3876,Z7502,Z493⟩,⟨(R u57 Z1242 57),Z5306,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1981,(R Z6224 u111 111),Z1981,Z1981⟩,⟨(R u53 Z2810 53),Z6908,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z671,(R Z4787 u78 78),(R Z7702 u111 111),Z671⟩,⟨(R u124 Z1424 124),Z5528,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R u106 Z2188 106) u122 122),Z6414,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z7064,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨Z873,Z4917,Z873,Z873⟩,⟨Z1568,Z5749,Z1568,Z1568⟩,⟨Z2404,Z6614,Z2404,Z2404⟩,⟨Z3413,Z7198,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z302 u8 8),Z3719,Z7412,(R Z302 u8 8)⟩,⟨Z1123,(R Z5165 u112 112),Z1123,Z1123⟩,⟨(R u4 Z1831 4),Z6058,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2715 u84 84) u100 100),Z6807,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u4 Z548 4),Z4107,Z7582,(R u4 Z548 4)⟩,⟨Z1300,(R Z5366 u112 112),Z1300,Z1300⟩,⟨(R Z2027 u111 111),Z6272,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2848 117),Z6936,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z715,(R (R Z4819 u78 78) u112 112),Z7750,Z715⟩,⟨Z1497,(R Z5570 u112 112),Z1497,Z1497⟩,⟨(R (R Z2236 u111 111) u123 123),Z6462,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3204,Z7108,Z3204,Z3204⟩⟩,⟨⟨Z917,Z4991,Z917,Z917⟩,⟨(R Z1600 u96 96),Z5816,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2420,(R Z6664 u111 111),Z2420,Z2420⟩,⟨Z3470,Z7253,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3543,Z7297,(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R Z5040 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u32 Z1623 32),(R Z5852 u112 112),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u64 Z2471 64),Z6736,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u72 (R u68 Z373 68) 72),Z3775,(R Z7441 u111 111),(R u72 (R u68 Z373 68) 72)⟩,⟨Z1162,(R Z5215 u112 112),Z1162,Z1162⟩,⟨(R u117 Z1917 117),Z6122,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2748 117),Z6846,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z640,(R Z4743 u78 78),Z7646,Z640⟩,⟨(R Z1340 u122 122),Z5420,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2077 u100 100) u112 112),Z6322,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R Z2910 u128 128),Z6995,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z743,(R Z4868 u78 78),(R Z7805 u111 111),Z743⟩,⟨Z1518,Z5686,Z1518,Z1518⟩,⟨Z2321,(R Z6522 u111 111),Z2321,Z2321⟩,⟨(R u64 (R u32 Z3280 32) 64),Z7140,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩⟩,⟨⟨⟨Z175,Z3594,(R Z7340 u111 111),Z175⟩,⟨(R u117 Z1064 117),Z5087,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1724,Z5974,Z1724,Z1724⟩,⟨Z2598,Z6759,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z430 65),Z3830,(R Z7465 u111 111),(R u65 Z430 65)⟩,⟨(R u32 Z1184 32),Z5264,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1963,Z6185,Z1963,Z1963⟩,⟨(R u117 Z2782 117),Z6888,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z659,(R Z4766 u78 78),Z7676,Z659⟩,⟨Z1379,Z5487,Z1379,Z1379⟩,⟨(R u106 Z2166 106),Z6366,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2953 57),Z7046,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z780 u8 8),(R Z4890 u78 78),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨(R u32 Z1556 32),Z5724,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2362,Z6580,Z2362,Z2362⟩,⟨Z3373,Z7182,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z248,Z3674,(R Z7385 u111 111),Z248⟩,⟨Z1102,(R Z5131 u112 112),Z1102,Z1102⟩,⟨Z1803,(R Z6020 u111 111),Z1803,Z1803⟩,⟨(R Z2660 u123 123),Z6784,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z515,Z3880,Z7516,Z515⟩,⟨(R u121 Z1268 121),(R Z5320 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1995,Z6238,Z1995,Z1995⟩,⟨(R u53 Z2820 53),(R Z6914 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z677,(R Z4797 u78 78),Z7719,Z677⟩,⟨Z1470,Z5540,Z1470,Z1470⟩,⟨Z2196,Z6426,Z2196,Z2196⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7071,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z882,Z4933,Z882,Z882⟩,⟨Z1572,Z5792,Z1572,Z1572⟩,⟨Z2408,Z6632,Z2408,Z2408⟩,⟨Z3424,(R Z7224 u111 111),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u72 Z309 72),Z3726,(R Z7420 u111 111),(R u72 Z309 72)⟩,⟨Z1127,(R Z5173 u112 112),Z1127,Z1127⟩,⟨(R u4 Z1837 4),Z6066,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),Z6819,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4185,Z7593,(R u4 Z557 4)⟩,⟨Z1310,Z5382,Z1310,Z1310⟩,⟨Z2031,Z6280,Z2031,Z2031⟩,⟨(R u64 Z2876 64),Z6941,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z719,(R Z4838 u78 78),(R Z7756 u111 111),Z719⟩,⟨(R u32 Z1501 32),Z5579,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6474,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R Z3208 u128 128),Z7112,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z941,Z5003,Z941,Z941⟩,⟨(R Z1604 u96 96),(R Z5821 u112 112),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2455,(R Z6678 u111 111),Z2455,Z2455⟩,⟨Z3491,Z7261,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3564,Z7302,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),Z5052,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u32 Z1627 32),Z5862,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2476,Z6742,Z2476,Z2476⟩⟩,⟨⟨(R u72 Z384 72),Z3787,Z7449,(R u72 Z384 72)⟩,⟨Z1167,(R Z5228 u112 112),Z1167,Z1167⟩,⟨Z1937,Z6138,Z1937,Z1937⟩,⟨(R u117 Z2752 117),Z6852,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4749 u78 78),Z7650,(R Z646 u78 78)⟩,⟨Z1347,Z5430,Z1347,Z1347⟩,⟨(R u57 Z2100 57),Z6330,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2922 57),Z7003,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z753 u111 111),(R Z4874 u78 78),(R Z7827 u111 111),(R Z753 u111 111)⟩,⟨Z1533,(R Z5691 u112 112),Z1533,Z1533⟩,⟨(R Z2342 u111 111),Z6536,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3323,Z7158,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3615,Z7349,(R u65 Z202 65)⟩,⟨Z1070,(R Z5095 u112 112),Z1070,Z1070⟩,⟨(R u106 Z1743 106),Z5986,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2607 u122 122),Z6767,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z446,Z3840,Z7474,Z446⟩,⟨(R Z1205 u8 8),(R Z5285 u112 112),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z1968,Z6200,Z1968,Z1968⟩,⟨(R u117 Z2786 117),Z6892,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z663,(R Z4773 u78 78),Z7683,Z663⟩,⟨(R Z1390 u123 123),(R Z5493 u112 112),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u106 Z2173 106),Z6382,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3012 57),(R Z7050 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4897 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1560 32),Z5731,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2374 u42 42),(R Z6592 u111 111),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3380,Z7190,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z254 u8 8),Z3683,Z7398,(R Z254 u8 8)⟩,⟨Z1108,Z5137,Z1108,Z1108⟩,⟨(R (R Z1814 u67 67) u100 100),Z6038,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2666,Z6788,Z2666,Z2666⟩⟩,⟨⟨Z532,Z3884,Z7526,Z532⟩,⟨(R u121 Z1276 121),(R Z5333 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2004,Z6250,Z2004,Z2004⟩,⟨(R u117 Z2834 117),Z6921,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z707,(R Z4804 u78 78),Z7733,Z707⟩,⟨Z1474,Z5557,Z1474,Z1474⟩,⟨Z2207,(R Z6438 u111 111),Z2207,Z2207⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7077,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z897,Z4952,Z897,Z897⟩,⟨Z1592,(R Z5797 u112 112),Z1592,Z1592⟩,⟨Z2412,Z6640,Z2412,Z2412⟩,⟨Z3441,Z7236,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u72 Z317 72),Z3733,Z7425,(R u72 Z317 72)⟩,⟨Z1135,Z5179,Z1135,Z1135⟩,⟨(R u53 Z1874 53),Z6080,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2735 53),Z6824,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4657 u112 112),(R Z7602 u111 111),(R u4 Z564 4)⟩,⟨Z1317,(R Z5390 u112 112),Z1317,Z1317⟩,⟨Z2038,Z6294,Z2038,Z2038⟩,⟨Z2882,Z6967,Z2882,Z2882⟩⟩,⟨⟨Z723,(R Z4844 u78 78),(R Z7763 u111 111),Z723⟩,⟨Z1505,Z5586,Z1505,Z1505⟩,⟨(R Z2264 u42 42),(R Z6482 u111 111),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),Z7120,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩,⟨⟨Z958,Z5011,Z958,Z958⟩,⟨(R u32 Z1611 32),Z5831,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2459,(R Z6692 u111 111),Z2459,Z2459⟩,⟨Z3501,Z7272,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3530,(R Z7284 u111 111),(R u1 Z14 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5029 u112 112),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5841 u112 112),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u64 Z2464 64),Z6718,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R Z333 u67 67),Z3741,(R Z7431 u111 111),(R Z333 u67 67)⟩,⟨Z1153,Z5192,Z1153,Z1153⟩,⟨(R u117 Z1903 117),(R Z6090 u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2740 117),Z6835,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z609,Z4719,Z7633,Z609⟩,⟨Z1326,(R Z5401 u112 112),Z1326,Z1326⟩,⟨(R Z2054 u8 8),Z6306,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2898,Z6976,Z2898,Z2898⟩⟩,⟨⟨Z732,(R Z4851 u78 78),Z7782,Z732⟩,⟨(R u32 Z1511 32),Z5662,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6498,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u64 Z3267 64),Z7128,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3575,Z7332,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5066 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u65 Z1694 65),Z5954,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6748,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3803,Z7455,(R u65 Z415 65)⟩,⟨Z1176,Z5250,Z1176,Z1176⟩,⟨Z1949,Z6154,Z1949,Z1949⟩,⟨(R u53 Z2759 53),(R Z6871 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z651,(R Z4754 u78 78),Z7661,Z651⟩,⟨Z1367,Z5460,Z1367,Z1367⟩,⟨(R u121 Z2121 121),(R Z6340 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2940 121),(R Z7024 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z758,(R Z4881 u78 78),(R Z7840 u111 111),Z758⟩,⟨(R (R Z1549 u78 78) u96 96),Z5703,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2348,Z6550,Z2348,Z2348⟩,⟨Z3351,Z7173,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3642,(R Z7359 u111 111),(R u65 Z213 65)⟩,⟨Z1090,Z5107,Z1090,Z1090⟩,⟨Z1765,Z6002,Z1765,Z1765⟩,⟨Z2623,Z6774,Z2623,Z2623⟩⟩,⟨⟨(R Z466 u42 42),Z3868,(R Z7480 u111 111),(R Z466 u42 42)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5296 u112 112),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z1975,Z6214,Z1975,Z1975⟩,⟨(R u53 Z2807 53),Z6902,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z668,(R Z4780 u78 78),Z7699,Z668⟩,⟨(R u32 Z1395 32),Z5508,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R u106 Z2185 106) u122 122),Z6406,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z7059,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4907,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1565,(R Z5737 u112 112),Z1565,Z1565⟩,⟨(R (R Z2398 u78 78) u112 112),Z6608,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3388,Z7195,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z3691,(R Z7408 u111 111),(R (R Z279 u66 66) u78 78)⟩,⟨Z1117,(R Z5158 u112 112),Z1117,Z1117⟩,⟨(R u4 Z1825 4),Z6048,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2694 124),Z6800,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4023 u78 78) u112 112),Z7572,(R (R Z543 u67 67) u76 76)⟩,⟨Z1288,(R Z5356 u112 112),Z1288,Z1288⟩,⟨(R Z2024 u111 111),Z6262,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2845 117),Z6928,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z712,(R Z4811 u78 78),(R Z7745 u111 111),Z712⟩,⟨Z1485,Z5565,Z1485,Z1485⟩,⟨Z2219,Z6456,Z2219,Z2219⟩,⟨(R u64 Z3171 64),Z7097,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R (R Z914 u66 66) u84 84),Z4975,(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨Z1597,Z5810,Z1597,Z1597⟩,⟨Z2417,Z6656,Z2417,Z2417⟩,⟨Z3465,Z7250,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3538,Z7294,(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R Z5036 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u32 Z1620 32),(R Z5846 u112 112),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u64 Z2468 64),Z6727,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R u72 (R u68 Z367 68) 72),Z3756,Z7438,(R u72 (R u68 Z367 68) 72)⟩,⟨Z1158,Z5211,Z1158,Z1158⟩,⟨(R u117 Z1911 117),Z6110,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2744 117),Z6843,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z637,(R Z4739 u78 78),Z7643,Z637⟩,⟨(R Z1337 u122 122),Z5411,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u72 Z2060 72),Z6314,(R u72 Z2060 72),(R u72 Z2060 72)⟩,⟨(R Z2907 u128 128),Z6986,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z737,(R Z4855 u78 78),(R Z7788 u111 111),Z737⟩,⟨(R u32 Z1515 32),(R Z5680 u112 112),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2318,Z6512,Z2318,Z2318⟩,⟨(R u64 (R u32 Z3274 32) 64),(R Z7134 u111 111),(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3589,Z7336,(R u4 Z156 4)⟩,⟨(R u117 Z1058 117),Z5076,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1706,Z5966,Z1706,Z1706⟩,⟨Z2581,Z6754,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z424 65),Z3823,Z7459,(R u65 Z424 65)⟩,⟨Z1180,Z5260,Z1180,Z1180⟩,⟨Z1955,Z6174,Z1955,Z1955⟩,⟨(R u53 Z2763 53),Z6884,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z656,(R (R Z4761 u78 78) u112 112),Z7673,Z656⟩,⟨Z1372,Z5480,Z1372,Z1372⟩,⟨(R u121 Z2128 121),Z6358,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2944 121),Z7041,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u32 Z770 32),(R (R Z4885 u78 78) u112 112),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1553,(R Z5718 u112 112),Z1553,Z1553⟩,⟨Z2356,(R Z6558 u111 111),Z2356,Z2356⟩,⟨Z3357,Z7179,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z225,Z3651,(R Z7367 u111 111),Z225⟩,⟨Z1098,Z5114,Z1098,Z1098⟩,⟨Z1787,Z6014,Z1787,Z1787⟩,⟨Z2645,Z6781,Z2645,Z2645⟩⟩,⟨⟨Z503,Z3877,Z7507,Z503⟩,⟨(R u57 Z1245 57),Z5308,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1982,Z6226,Z1982,Z1982⟩,⟨(R u53 Z2817 53),Z6909,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z672,(R Z4790 u78 78),Z7706,Z672⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5531,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2189,Z6416,Z2189,Z2189⟩,⟨(R (R u124 (R Z3104 u122 122) 124) u128 128),(R Z7065 u111 111),(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨Z875,Z4920,Z875,Z875⟩,⟨Z1569,Z5752,Z1569,Z1569⟩,⟨Z2405,(R Z6618 u111 111),Z2405,Z2405⟩,⟨Z3415,(R Z7199 u111 111),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z303 u8 8),Z3721,Z7413,(R Z303 u8 8)⟩,⟨Z1124,Z5168,Z1124,Z1124⟩,⟨(R u4 Z1833 4),Z6060,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2722 53),Z6808,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4143,Z7584,(R u4 Z551 4)⟩,⟨Z1302,Z5369,Z1302,Z1302⟩,⟨(R Z2028 u111 111),Z6274,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2859,Z6937,Z2859,Z2859⟩⟩,⟨⟨Z716,(R Z4822 u78 78),(R Z7751 u111 111),Z716⟩,⟨Z1498,(R Z5571 u112 112),Z1498,Z1498⟩,⟨(R (R Z2238 u111 111) u123 123),Z6466,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R (R Z3205 u122 122) u128 128),Z7109,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z935,Z4994,Z935,Z935⟩,⟨(R Z1601 u96 96),(R Z5817 u112 112),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2421,Z6666,Z2421,Z2421⟩,⟨Z3471,(R Z7254 u111 111),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3547,Z7298,(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R Z5041 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5855,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2472,Z6737,Z2472,Z2472⟩⟩,⟨⟨(R u72 (R u68 Z377 68) 72),Z3778,Z7444,(R u72 (R u68 Z377 68) 72)⟩,⟨Z1163,Z5218,Z1163,Z1163⟩,⟨Z1919,Z6126,Z1919,Z1919⟩,⟨(R u117 Z2749 117),Z6849,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z641,(R (R Z4744 u78 78) u112 112),Z7647,Z641⟩,⟨Z1341,Z5423,Z1341,Z1341⟩,⟨Z2083,Z6324,Z2083,Z2083⟩,⟨(R Z2911 u128 128),Z6997,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z745,(R (R Z4869 u78 78) u112 112),Z7806,Z745⟩,⟨Z1519,(R Z5687 u112 112),Z1519,Z1519⟩,⟨Z2326,(R Z6524 u111 111),Z2326,Z2326⟩,⟨(R u64 (R u32 Z3284 32) 64),Z7141,(R u64 (R u32 Z3284 32) 64),(R u64 (R u32 Z3284 32) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3595,Z7341,(R u1 Z176 1)⟩,⟨(R u117 Z1065 117),Z5090,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1734 u42 42),Z5978,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2599,Z6760,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z431 65),Z3833,Z7468,(R u65 Z431 65)⟩,⟨Z1186,Z5267,Z1186,Z1186⟩,⟨Z1965,Z6186,Z1965,Z1965⟩,⟨(R u117 Z2783 117),Z6889,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z660,(R Z4767 u78 78),Z7678,Z660⟩,⟨Z1381,(R Z5489 u112 112),Z1381,Z1381⟩,⟨(R u106 Z2167 106),Z6370,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2955 57),Z7047,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R (R Z807 u76 76) u78 78) u96 96) u112 112),(R Z4893 u78 78),(R (R (R (R Z807 u76 76) u78 78) u96 96) u112 112),(R (R (R (R Z807 u76 76) u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1557 32),(R Z5725 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2363,Z6582,Z2363,Z2363⟩,⟨Z3375,Z7184,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z249 u8 8),Z3675,Z7386,(R Z249 u8 8)⟩,⟨Z1103,Z5133,Z1103,Z1103⟩,⟨Z1805,Z6022,Z1805,Z1805⟩,⟨(R Z2661 u123 123),Z6785,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z517,Z3881,Z7518,Z517⟩,⟨(R u121 Z1270 121),Z5323,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1998,Z6242,Z1998,Z1998⟩,⟨(R u53 Z2821 53),Z6917,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z678,(R Z4798 u78 78),(R Z7720 u111 111),Z678⟩,⟨Z1471,Z5541,Z1471,Z1471⟩,⟨Z2198,Z6428,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7072,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z885,Z4936,Z885,Z885⟩,⟨Z1573,Z5794,Z1573,Z1573⟩,⟨Z2409,Z6634,Z2409,Z2409⟩,⟨Z3425,Z7228,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u72 Z310 72),Z3727,Z7421,(R u72 Z310 72)⟩,⟨Z1128,(R Z5174 u112 112),Z1128,Z1128⟩,⟨(R u4 Z1838 4),Z6068,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),Z6820,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4187,Z7599,(R u4 Z560 4)⟩,⟨Z1311,(R Z5383 u112 112),Z1311,Z1311⟩,⟨Z2032,(R Z6282 u111 111),Z2032,Z2032⟩,⟨(R u64 Z2877 64),Z6942,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z720,(R Z4841 u78 78),Z7757,Z720⟩,⟨(R u32 Z1502 32),Z5580,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2242,Z6477,Z2242,Z2242⟩,⟨Z3211,Z7114,Z3211,Z3211⟩⟩,⟨⟨Z942,Z5004,Z942,Z942⟩,⟨Z1605,(R Z5822 u112 112),Z1605,Z1605⟩,⟨Z2456,(R Z6680 u111 111),Z2456,Z2456⟩,⟨Z3495,(R Z7262 u111 111),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3566,Z7303,(R u4 (R u1 Z37 1) 4)⟩,⟨Z992,Z5053,Z992,Z992⟩,⟨(R u1 Z1663 1),Z5864,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6743,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z387,Z3789,(R Z7450 u111 111),Z387⟩,⟨Z1169,Z5231,Z1169,Z1169⟩,⟨Z1939,Z6142,Z1939,Z1939⟩,⟨(R u53 Z2755 53),(R Z6853 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4750 u78 78),Z7654,(R Z647 u78 78)⟩,⟨Z1349,(R Z5447 u112 112),Z1349,Z1349⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6332,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2927 57),Z7004,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z754 u111 111),(R Z4875 u78 78),Z7833,(R Z754 u111 111)⟩,⟨Z1535,(R Z5692 u112 112),Z1535,Z1535⟩,⟨(R Z2344 u111 111),Z6538,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3331,Z7159,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3620,Z7353,(R u65 Z206 65)⟩,⟨Z1076,Z5097,Z1076,Z1076⟩,⟨Z1744,Z5990,Z1744,Z1744⟩,⟨(R Z2608 u122 122),Z6768,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z452,Z3841,Z7475,Z452⟩,⟨(R u72 Z1211 72),Z5288,(R u72 Z1211 72),(R u72 Z1211 72)⟩,⟨Z1971,Z6202,Z1971,Z1971⟩,⟨(R u117 Z2787 117),Z6895,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z664,(R Z4775 u78 78),(R Z7685 u111 111),Z664⟩,⟨(R Z1391 u123 123),Z5498,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u106 Z2175 106),Z6386,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3013 57),Z7053,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4899 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1561 32),(R Z5732 u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u106 Z2379 106),Z6594,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3382,Z7191,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u72 Z257 72),Z3684,Z7399,(R u72 Z257 72)⟩,⟨Z1110,(R Z5141 u112 112),Z1110,Z1110⟩,⟨(R (R Z1815 u67 67) u100 100),Z6040,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2667,Z6789,Z2667,Z2667⟩⟩,⟨⟨Z535,Z3885,(R Z7528 u111 111),Z535⟩,⟨(R u121 Z1277 121),Z5336,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2009,Z6254,Z2009,Z2009⟩,⟨(R u117 Z2835 117),Z6922,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z708,(R Z4805 u78 78),Z7736,Z708⟩,⟨Z1475,Z5558,Z1475,Z1475⟩,⟨Z2210,Z6442,Z2210,Z2210⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7078,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z899,(R Z4959 u112 112),Z899,Z899⟩,⟨Z1593,(R Z5798 u112 112),Z1593,Z1593⟩,⟨Z2413,(R Z6642 u111 111),Z2413,Z2413⟩,⟨Z3451,Z7242,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z321,Z3735,Z7427,Z321⟩,⟨Z1137,Z5182,Z1137,Z1137⟩,⟨(R u53 Z1877 53),Z6082,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2736 53),Z6825,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4659 u112 112),Z7619,(R u4 Z566 4)⟩,⟨Z1319,Z5393,Z1319,Z1319⟩,⟨Z2042,Z6296,Z2042,Z2042⟩,⟨Z2891,(R Z6968 u111 111),Z2891,Z2891⟩⟩,⟨⟨Z724,(R Z4845 u78 78),(R Z7766 u111 111),Z724⟩,⟨Z1506,(R Z5656 u112 112),Z1506,Z1506⟩,⟨(R (R Z2265 u42 42) u60 60),(R Z6484 u111 111),(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨(R (R Z3259 u123 123) u128 128),Z7121,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z961,Z5021,Z961,Z961⟩,⟨(R u32 Z1612 32),Z5833,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u64 Z2460 64),Z6694,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3503,(R Z7275 u111 111),Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37217 ok37217)
