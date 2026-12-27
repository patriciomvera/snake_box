import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s27233 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 8117540254620284813338) (lf 90117)) (node (lf 56628540203047) (lf 1135043454465704056) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489772093574) (lf 9372080996614564446262) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638257833) (lf 1130511269347491872) (lf 15638257833) (lf 15638257833))) (node (node (lf 1812045835) (lf 3187075) (lf 7969876246530466807864) (lf 1812045835)) (node (lf 97318390243469) (lf 1117015860944044060) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920480632667160590) (lf 981897974504915022) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040730801) (lf 1130524465097834552) (lf 16040730801) (lf 16040730801))) (node (node (lf 10403111059) (lf 918829990421299246) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 9298077843139431333934) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930391) (lf 8486529217773582450784) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528306077785) (lf 6936669403027247153164) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 33537051025421) (lf 1008918475777507404) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341871) (lf 15435874388) (lf 8523341871) (lf 8523341871)) (node (lf 17114554583) (lf 1130524462279262222) (lf 17114554583) (lf 17114554583)) (node (lf 3293449) (lf 6936669407425293664276) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3424597) (lf 8117396142730743578656) (lf 1204363)) (node (lf 3288670247) (lf 14630469660) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 1135009369000935482) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133264657432618) (lf 1022424878559035428) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81000834017446539126980612) (lf 3244417) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637904994319) (lf 119858310889516) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448521) (lf 9150611994532729618510) (lf 14027448521) (lf 14027448521)) (node (lf 811059) (lf 1022431477373730878) (lf 811059) (lf 811059))) (node (node (lf 84023517546404981246148614) (lf 13691297868) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136901614297241) (lf 8412724199592309817390) (lf 136901614297241) (lf 136901614297241)) (node (lf 12765696388194831515674) (lf 9372081032898448162936) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1121531562716496056) (lf 6789149493632830849036) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10805797007) (lf 119855693643860) (lf 10805797007) (lf 10805797007)) (node (lf 4228358177) (lf 139652607492186) (lf 4228358177) (lf 4228358177)) (node (lf 53332287299617) (lf 1022425976996937748) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162391) (lf 6789194534027151147028) (lf 3162391) (lf 3162391)))) (node (node (node (lf 122887) (lf 3318163) (lf 8117504229121800667168) (lf 122887)) (node (lf 12416589993) (lf 112155823800348) (lf 12416589993) (lf 12416589993)) (node (lf 14698537163) (lf 9371972912422530613306) (lf 14698537163) (lf 14698537163)) (node (lf 8389501029) (lf 1130517866820010022) (lf 8389501029) (lf 8389501029))) (node (node (lf 13892968591) (lf 5637373959) (lf 13892968591) (lf 13892968591)) (node (lf 8781505959783715618958) (lf 963864884029325356) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569875) (lf 1035951066443415636) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 1130522267014070342) (lf 1859763) (lf 1859763))) (node (node (lf 3825475609) (lf 963870384741597238) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559963) (lf 138550679928886) (lf 105016045559963) (lf 105016045559963)) (node (lf 51133398229021) (lf 1130507969470382092) (lf 51133398229021) (lf 51133398229021)) (node (lf 1139548161054703836) (lf 7305766414088694906892) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1237135) (lf 1117010364258517078) (lf 1237135) (lf 1237135)) (node (lf 401441) (lf 7896044233139708969014) (lf 401441) (lf 401441)) (node (lf 843875) (lf 1022425977131155478) (lf 843875) (lf 843875)) (node (lf 3162407) (lf 7969930269934786052116) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253511) (lf 3391851) (lf 7969822198936891752496) (lf 1253511)) (node (lf 12550758539) (lf 123151745450012) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301381) (lf 1135019264605585484) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735143) (lf 1022438073504071728) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940559) (lf 819749699107340332) (lf 14026940559) (lf 14026940559)) (node (lf 3959873587) (lf 119858445107246) (lf 3959873587) (lf 3959873587)) (node (lf 16577667287) (lf 9150611998930776129622) (lf 16577667287) (lf 16577667287)) (node (lf 8121147447) (lf 5682263784414951669772) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738707979) (lf 981886982408585274) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094009373) (lf 126457528238156) (lf 4094009373) (lf 4094009373)) (node (lf 1135030266232520908) (lf 1022408384407977998) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1024121) (lf 7674566188674247294990) (lf 1024121) (lf 1024121))) (node (node (lf 11476983971) (lf 1135030260326170720) (lf 11476983971) (lf 11476983971)) (node (lf 112713432342723) (lf 9150548930943806783542) (lf 112713432342723) (lf 112713432342723)) (node (lf 108203214782563847118798886) (lf 1022431474957811738) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522871) (lf 6936696432321592819738) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286731) (lf 3375437) (lf 7305649331493499338784) (lf 286731)) (node (lf 88859811120685952419553286) (lf 1144052852743716988) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436416071) (lf 8043699252721969889338) (lf 5436416071) (lf 5436416071)) (node (lf 16712016073) (lf 1130517866417356832) (lf 16712016073) (lf 16712016073))) (node (node (lf 11476770955) (lf 3416479) (lf 8117540271112959230008) (lf 11476770955)) (node (lf 103915460010125) (lf 1135032458745249820) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448463) (lf 1135020364117213262) (lf 14027448463) (lf 14027448463)) (node (lf 130857723297968) (lf 1022424880169648188) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1220629) (lf 1008901982968873006) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 9298086850338686091310) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930329) (lf 9371981940512506298464) (lf 136904298930329) (lf 136904298930329)) (node (lf 66527500640313) (lf 8117261023746805940236) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 33537319477269) (lf 1144026464464650316) (lf 33537319477269) (lf 33537319477269)) (node (lf 69823216672815) (lf 119861129461846) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114521807) (lf 1022405086275698708) (lf 17114521807) (lf 17114521807)) (node (lf 3244301) (lf 8117261028144852451348) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3490135) (lf 7969840204539308245024) (lf 1597587)) (node (lf 3825541157) (lf 16643981340) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 9150548933142830039098) (lf 14564335817) (lf 14564335817)) (node (lf 1941707) (lf 1022438072698765348) (lf 1941707) (lf 1941707))) (node (node (lf 774698310208405636) (lf 94566925828124) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524510375) (lf 138550008840236) (lf 97318524510375) (lf 97318524510375)) (node (lf 15101206733) (lf 1008923970718318676) (lf 15101206733) (lf 15101206733)) (node (lf 2056437) (lf 1044959920871243838) (lf 2056437) (lf 2056437))) (node (node (lf 14429642899) (lf 15033475168) (lf 14429642899) (lf 14429642899)) (node (lf 1116994424628641944) (lf 9371972905825460846638) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 14698569883) (lf 1022398488668962828) (lf 14698569883) (lf 14698569883)) (node (lf 1040507) (lf 7231916387398939181068) (lf 1040507) (lf 1040507))) (node (node (lf 12819112087) (lf 123154362794068) (lf 12819112087) (lf 12819112087)) (node (lf 516153) (lf 138553498501216) (lf 516153) (lf 516153)) (node (lf 15101305049) (lf 1022438071625023508) (lf 15101305049) (lf 15101305049)) (node (lf 3293463) (lf 7231952420594004721684) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1171591) (lf 3424613) (lf 8560036937906308562980) (lf 1171591)) (node (lf 3154485291) (lf 1035940071326973980) (lf 3154485291) (lf 3154485291)) (node (lf 8043708269824413548682) (lf 9372080998813587701818) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389500973) (lf 1044959919260631078) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214731791) (lf 119855693643804) (lf 2214731791) (lf 2214731791)) (node (lf 3288719401) (lf 9150548925446248644652) (lf 3288719401) (lf 3288719401)) (node (lf 48933972254741) (lf 1135033558256894036) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131109) (lf 1022435876628267088) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805780631) (lf 1008906381149601846) (lf 10805780631) (lf 10805780631)) (node (lf 9224227824150620029098) (lf 117660227125306) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555767837) (lf 1130512367516958732) (lf 53332555767837) (lf 53332555767837)) (node (lf 9335178535360133824700) (lf 8117450174931155845132) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1318945) (lf 1008926172358901850) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 918834385179476022) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 1022435872735952918) (lf 1859747) (lf 1859747)) (node (lf 3309863) (lf 5903651740395191353366) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253509) (lf 3539307) (lf 7969849220534656024624) (lf 1253509)) (node (lf 26941055082509) (lf 138546787287068) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 8265123241897275113548) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 846777893270290488) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879587985) (lf 981879285692973100) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 139649654702126) (lf 12282388627) (lf 12282388627)) (node (lf 16577650887) (lf 9298276023513268551766) (lf 16577650887) (lf 16577650887)) (node (lf 7986798679) (lf 6789068428839538032652) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698111115) (lf 1026922978682372154) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021037) (lf 13825114190) (lf 139100906021037) (lf 139100906021037)) (node (lf 138553297944780) (lf 1022418280012775438) (lf 138553297944780) (lf 138553297944780)) (node (lf 3162371) (lf 7674638246268285353998) (lf 3162371) (lf 3162371))) (node (node (lf 55528357437477) (lf 1035953267547095140) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026930679425286276) (lf 9150566945342316298294) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394310) (lf 1022407286104293408) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391803) (lf 7969714100451206758426) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 8117315077937450762272) (lf 1138821)) (node (lf 127005875364007) (lf 11677319196) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973286981) (lf 7896134307331279798330) (lf 5973286981) (lf 5973286981)) (node (lf 893027) (lf 1130524463487221792) (lf 893027) (lf 893027))) (node (node (lf 11476885643) (lf 3539325) (lf 8117450201319434911804) (lf 11476885643)) (node (lf 8707709976289488486564) (lf 1144050653250650140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 9298122896727891165262) (lf 1712209) (lf 1712209)) (node (lf 129757943038128) (lf 1130517868296405052) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 10182981046451145187332) (lf 1116988374025961518) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 9076626847213796245654) (lf 1008901980485746734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117012018962432152) (lf 9150621013826612281444) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905641238745) (lf 6789122472035066576908) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 51131384602653) (lf 963883579015348302) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819325103) (lf 136353804124246) (lf 12819325103) (lf 12819325103)) (node (lf 1144037465285902542) (lf 1022413882368851988) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3244303) (lf 7010483405318030360596) (lf 3244303) (lf 3244303)))) (node (node (node (lf 106501) (lf 3277145) (lf 7305793446681575456800) (lf 106501)) (node (lf 7046897705) (lf 1008906378532012060) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 9150566947541339553850) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 1022420480646676518) (lf 1958091) (lf 1958091))) (node (node (lf 1171471) (lf 1105948) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 8264979109117012951084) (lf 97318524477583) (lf 97318524477583)) (node (lf 8265082710607389065360) (lf 1135024762163740756) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056439) (lf 1130517868833275972) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 16912523388) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 102266795671606) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555817045) (lf 1130491476795719692) (lf 53332555817045) (lf 53332555817045)) (node (lf 2089211) (lf 6936804511016068513804) (lf 2089211) (lf 2089211))) (node (node (lf 1564833) (lf 139646903238740) (lf 1564833) (lf 1564833)) (node (lf 4094107697) (lf 139653278580836) (lf 4094107697) (lf 4094107697)) (node (lf 15101272225) (lf 1130491477466808342) (lf 15101272225) (lf 15101272225)) (node (lf 3522845) (lf 7231970434992514236436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 139271) (lf 3408231) (lf 8117396144929766834212) (lf 139271)) (node (lf 11745468587) (lf 981897974504865820) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 9298086866831360507980) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941709) (lf 1130506872374657072) (lf 1941709) (lf 1941709))) (node (node (lf 3288473613) (lf 125353386082332) (lf 3288473613) (lf 3288473613)) (node (lf 97318524526761) (lf 9298167914032467279916) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761367) (lf 1144052852273938516) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 1022438076188426328) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393365) (lf 1135007170716205110) (lf 12416393365) (lf 12416393365)) (node (lf 9224227823600260169882) (lf 126456320278586) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556749) (lf 1022438071088152588) (lf 68725718556749) (lf 68725718556749)) (node (lf 1148555360443678910) (lf 5903624714399380570126) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10625756950164750401552) (lf 1135026961791287386) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8338874188302428700867) (lf 9298086854736732602422) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 1130491477735243802) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 8117288050842128351254) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384593) (lf 3391859) (lf 8117450194722365145136) (lf 1384593)) (node (lf 90673421238059478307651596) (lf 1117010363385823260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132620) (lf 9371954907919625748556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958095) (lf 1130511270958104632) (lf 1958095) (lf 1958095))) (node (node (lf 1204243) (lf 1116987274514333740) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 9371765740242601426990) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 9298167939321234718810) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130791) (lf 7969660049559096819724) (lf 16712130791) (lf 16712130791))) (node (node (lf 981886983751221386) (lf 1135009369739460666) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 138551150198956) (lf 125358150811726) (lf 138551150198956) (lf 138551150198956)) (node (lf 1843419) (lf 1022424877082640398) (lf 1843419) (lf 1843419)) (node (lf 3449251) (lf 8117540248023215046670) (lf 3449251) (lf 3449251))) (node (node (lf 774711505958748292) (lf 1135032459483644004) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 56630687948871) (lf 9298167919530025418806) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 1130500274231050272) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522875) (lf 8117396139432208695322) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 8117360113933724549152) (lf 1138823)) (node (lf 8486322024707362447494) (lf 13690830876) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047159881) (lf 9371873833230728282170) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 1022420480512458788) (lf 909355) (lf 909355))) (node (node (lf 42333143965709) (lf 3441023) (lf 8117540278809540624454) (lf 42333143965709)) (node (lf 8707709976289488437388) (lf 9371729710346070769708) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396644407632502259728) (lf 9371927887421373104206) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974947) (lf 1044959920737026108) (lf 974947) (lf 974947))) (node (node (lf 10201768068) (lf 1144009971924451374) (lf 10201768068) (lf 10201768068)) (node (lf 8120639543) (lf 9298122879135705120814) (lf 8120639543) (lf 8120639543)) (node (lf 12765696388745191374922) (lf 9372081021903331885156) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1121531563521933528) (lf 7969714092754625363980) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 51131384569869) (lf 1135020364721520718) (lf 51131384569869) (lf 51131384569869)) (node (lf 140200551833775) (lf 125358956118106) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332555800609) (lf 1130506870495608852) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195157) (lf 8560009907512451268628) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1155205) (lf 3440987) (lf 7674737335355692335136) (lf 1155205)) (node (lf 15637749927) (lf 1008908577555300380) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 8486511182484352008250) (lf 13758980291) (lf 13758980291)) (node (lf 2056395) (lf 1022424878693253158) (lf 2056395) (lf 2056395))) (node (node (lf 81605370723237347941498886) (lf 102263641554972) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7010555477762724118670) (lf 9371783753541599313964) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107619411) (lf 1117012562409111636) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 1044959921273897028) (lf 2056419) (lf 2056419))) (node (node (lf 5972893719) (lf 17046683655) (lf 5972893719) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 123157516910646) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 51133398294605) (lf 1022418279878557708) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389369917) (lf 7010609501709550452748) (lf 8389369917) (lf 8389369917))) (node (node (lf 12819062927) (lf 1026938371710943318) (lf 12819062927) (lf 12819062927)) (node (lf 499745) (lf 138555109113976) (lf 499745) (lf 499745)) (node (lf 123709890896033) (lf 1022418280549646358) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178789) (lf 7674701299961603538964) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335897) (lf 3539303) (lf 8117423167627042734118) (lf 335897)) (node (lf 11745452195) (lf 1117005965339246620) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939107644646129676) (lf 1008918473160163404) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676909) (lf 1130511270421233712) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436219409) (lf 139647037456412) (lf 5436219409) (lf 5436219409)) (node (lf 11879686313) (lf 9372080991117006307372) (lf 11879686313) (lf 11879686313)) (node (lf 12618104419557713788950) (lf 8486511197877514797142) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023543) (lf 6493893502061884063756) (lf 2023543) (lf 2023543))) (node (node (lf 14564139161) (lf 927843786880041018) (lf 14564139161) (lf 14564139161)) (node (lf 8389107771) (lf 113263388508236) (lf 8389107771) (lf 8389107771)) (node (lf 123709890977997) (lf 1130485979371716622) (lf 123709890977997) (lf 123709890977997)) (node (lf 8523817057) (lf 6124994650483552600078) (lf 8523817057) (lf 8523817057))) (node (node (lf 2617548835) (lf 1026943869403299936) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 1135007169977679926) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229092) (lf 1022418280818081818) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522863) (lf 8117459187627968741398) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646761) (lf 3252619) (lf 7969840217733447778360) (lf 1646761)) (node (lf 97318390292621) (lf 1135026961187029020) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523106831) (lf 9298276018015710412876) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718383) (lf 1130517868027969592) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 11678031918) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 9150422825756193669166) (lf 30239992635415) (lf 30239992635415)) (node (lf 103971162662587912732344344) (lf 9150621008329054142554) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783927) (lf 8117243009348296425484) (lf 17114783927) (lf 17114783927))) (node (node (lf 51129505521691) (lf 112159112200268) (lf 51129505521691) (lf 51129505521691)) (node (lf 4228341807) (lf 14362001492) (lf 4228341807) (lf 4228341807)) (node (lf 17114603727) (lf 1130517865209397262) (lf 17114603727) (lf 17114603727)) (node (lf 3178761) (lf 8117243013746342936596) (lf 3178761) (lf 3178761))) (node (node (lf 1026915284316102788) (lf 1135033558861054054) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127008023044291) (lf 9371972910223507357750) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282196222757233557544) (lf 1130506871300915232) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3227973) (lf 8117414153830718210074) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 6125057710773940551712) (lf 155653)) (node (lf 88858040197222780681601030) (lf 1135043454599921784) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489704943750) (lf 7600977394952135344186) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016101) (lf 1022425977802244128) (lf 16712016101) (lf 16712016101))) (node (node (lf 1812062219) (lf 3219847) (lf 8117450199120411656248) (lf 1812062219)) (node (lf 103915728511117) (lf 1135030259721961500) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448523) (lf 1008919572671791182) (lf 14027448523) (lf 14027448523)) (node (lf 15906513073) (lf 1044959920468590648) (lf 15906513073) (lf 15906513073))) (node (node (lf 12013756563) (lf 95666437783598) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 9371864819434403758126) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762043081) (lf 9298185957018279116896) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121032793) (lf 7010456379322219577356) (lf 8121032793) (lf 8121032793))) (node (node (lf 51129237069837) (lf 1035940073407561804) (lf 51129237069837) (lf 51129237069837)) (node (lf 34638576148527) (lf 16643981396) (lf 34638576148527) (lf 34638576148527)) (node (lf 1794263) (lf 1044959917650018318) (lf 1794263) (lf 1794263)) (node (lf 3326217) (lf 7010456383720266088468) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3490133) (lf 8560118000500578123808) (lf 1335435)) (node (lf 3825541159) (lf 15033171996) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 1144016568389894202) (lf 14027399365) (lf 14027399365)) (node (lf 1958125) (lf 1130511269615927332) (lf 1958125) (lf 1958125))) (node (node (lf 81000834017453136398098436) (lf 94566925828103) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 25841409253391) (lf 123156845821996) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206735) (lf 9372062995410194464846) (lf 15101206735) (lf 15101206735)) (node (lf 679987) (lf 1130517868430622782) (lf 679987) (lf 679987))) (node (node (lf 10256777044238889312262) (lf 1089620) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101717040758936) (lf 9298167915131978907694) (lf 101717040758936) (lf 101717040758936)) (node (lf 14832853203) (lf 124807858315334) (lf 14832853203) (lf 14832853203)) (node (lf 1121530463204868280) (lf 8117315066942334484492) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12819112091) (lf 123151745449989) (lf 12819112091) (lf 12819112091)) (node (lf 516157) (lf 125359358771296) (lf 516157) (lf 516157)) (node (lf 6510288929) (lf 1022431474555158548) (lf 6510288929) (lf 6510288929)) (node (lf 3211543) (lf 7231916391796985692180) (lf 3211543) (lf 3211543)))) (node (node (node (lf 188423) (lf 3408225) (lf 8117540257918819696672) (lf 188423)) (node (lf 15637815465) (lf 981896874993221660) (lf 15637815465) (lf 15637815465)) (node (lf 13893197963) (lf 9371981919621785370682) (lf 13893197963) (lf 13893197963)) (node (lf 7315693645) (lf 1022435873809694758) (lf 7315693645) (lf 7315693645))) (node (node (lf 7600842263877932630150) (lf 9060384796) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 1116987273641623596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 981902380672499858) (lf 1135030259721961556) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1728691) (lf 1022438074980466758) (lf 1728691) (lf 1728691))) (node (node (lf 5972959257) (lf 963870384875814966) (lf 5972959257) (lf 5972959257)) (node (lf 103916399648939) (lf 139650191573046) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605853) (lf 1022424876948422668) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054703804) (lf 7674701295563557027852) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1564823) (lf 1135024762902249558) (lf 1564823) (lf 1564823)) (node (lf 4765294659) (lf 8264979114614571089974) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 1130512368188047382) (lf 1876195) (lf 1876195)) (node (lf 3211559) (lf 8117504222524730900500) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384583) (lf 3441003) (lf 8117396151526836600880) (lf 1384583)) (node (lf 6862972516324592599178) (lf 125351037141020) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 1144026463994544204) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927759) (lf 1130524464560963632) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715085) (lf 918828890909671468) (lf 10805715085) (lf 10805715085)) (node (lf 3691405331) (lf 123156980039726) (lf 3691405331) (lf 3691405331)) (node (lf 14564384919) (lf 9371972927815693402198) (lf 14564384919) (lf 14564384919)) (node (lf 8523800679) (lf 5903624713299868942348) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627475) (lf 1008908580038639674) (lf 12550627475) (lf 12550627475)) (node (lf 8389107757) (lf 136353133035596) (lf 8389107757) (lf 8389107757)) (node (lf 123160135155916) (lf 1130494775464869902) (lf 123160135155916) (lf 123160135155916)) (node (lf 1024097) (lf 7969714093854136991758) (lf 1024097) (lf 1024097))) (node (node (lf 8338730055520019054755) (lf 1135030260460388448) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 9298122883533751631926) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563297027211302) (lf 1022435873004388378) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178809) (lf 7010483408616565243930) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548875) (lf 3440973) (lf 8117306070738196004896) (lf 548875)) (node (lf 127005875314855) (lf 1144052852877934716) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973286983) (lf 8265060181606887161914) (lf 5973286983) (lf 5973286983)) (node (lf 16712016041) (lf 1022435873407041568) (lf 16712016041) (lf 16712016041))) (node (node (lf 13624254603) (lf 3441021) (lf 8560280143281303289912) (lf 13624254603)) (node (lf 130304812884133) (lf 1117019159478976540) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893198023) (lf 1144027563506171982) (lf 13893198023) (lf 13893198023)) (node (lf 1071986469257216176) (lf 1022425979681292348) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10182728842672787832836) (lf 1008901983103090734) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7010591510958326464662) (lf 9371873826633658515502) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454570696) (lf 9298276029010826690656) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 113643491687329514818043960) (lf 6051252709085342334988) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51129505521685) (lf 1144026464598868044) (lf 51129505521685) (lf 51129505521685)) (node (lf 105015911309487) (lf 123159664394326) (lf 105015911309487) (lf 105015911309487)) (node (lf 1761487) (lf 1130491477332590612) (lf 1761487) (lf 1761487)) (node (lf 3260685) (lf 6493974571253223391252) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3178841) (lf 8117414157129253093408) (lf 1597603)) (node (lf 7046766629) (lf 16912449564) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 9298122885732774887482) (lf 15638077641) (lf 15638077641)) (node (lf 1941675) (lf 1044959919126413348) (lf 1941675) (lf 1941675))) (node (node (lf 918813498284261508) (lf 95666437472284) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015240155307) (lf 139649520484396) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432081) (lf 1026938369496236116) (lf 14027432081) (lf 14027432081)) (node (lf 2007267) (lf 1022425980218163268) (lf 2007267) (lf 2007267))) (node (node (lf 118209782145171) (lf 15033491552) (lf 118209782145171) (lf 118209782145171)) (node (lf 136351858360472) (lf 9371981913024715604014) (lf 136351858360472) (lf 136351858360472)) (node (lf 14698504347) (lf 1022399588180606988) (lf 14698504347) (lf 14698504347)) (node (lf 1007707) (lf 7674638245168773726220) (lf 1007707) (lf 1007707))) (node (node (lf 1319063) (lf 126452763508820) (lf 1319063) (lf 1319063)) (node (lf 4228259873) (lf 139653010145376) (lf 4228259873) (lf 4228259873)) (node (lf 15101305041) (lf 1044959918052671508) (lf 15101305041) (lf 15101305041)) (node (lf 3326231) (lf 7969822183543728963604) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1237127) (lf 3457381) (lf 6789194542823244169252) (lf 1237127)) (node (lf 3959791659) (lf 1117004865827602460) (lf 3959791659) (lf 3959791659)) (node (lf 1679437) (lf 927853679062138956) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 1022418282294476848) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473615) (lf 123154228576284) (lf 3288473615) (lf 3288473615)) (node (lf 3288719377) (lf 9298122878036193493036) (lf 3288719377) (lf 3288719377)) (node (lf 51132995510293) (lf 1144040757645852756) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131093) (lf 1130522267685158992) (lf 8121131093) (lf 8121131093))) (node (node (lf 12416393367) (lf 1026920779524898870) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029082) (lf 119859250413626) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057741) (lf 1022431474018287628) (lf 68725987057741) (lf 68725987057741)) (node (lf 2089087) (lf 7969930265536739541004) (lf 2089087) (lf 2089087))) (node (node (lf 2214830097) (lf 1035947769988956250) (lf 2214830097) (lf 2214830097)) (node (lf 13624729795) (lf 9298077847537477845046) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 1022438071759241238) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 6789122477532624715798) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384581) (lf 3285391) (lf 8117423173124600873008) (lf 1384581)) (node (lf 33538124849165) (lf 139646433132572) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132676) (lf 9298140910026889052236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449731119) (lf 1130506872911527992) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027071633) (lf 1008900883457245228) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 6863008546213539004462) (lf 12550824099) (lf 12550824099)) (node (lf 16577650839) (lf 9372062999808240975958) (lf 16577650839) (lf 16577650839)) (node (lf 7986798647) (lf 6936642381429482881036) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698373275) (lf 1035930177802911802) (lf 14698373275) (lf 14698373275)) (node (lf 12685099180) (lf 117661569302606) (lf 12685099180) (lf 12685099180)) (node (lf 138553499295948) (lf 1130504671069667342) (lf 138553499295948) (lf 138553499295948)) (node (lf 3195139) (lf 8117360104038119899150) (lf 3195139) (lf 3195139))) (node (node (lf 10773096719422698307588) (lf 1035953267681312868) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1026932878448541828) (lf 9371927874227233570870) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266394278) (lf 1022408385615937568) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 8117288053041151606810) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 6789194540624220913696) (lf 1204357)) (node (lf 6715398561535624495238) (lf 1008901980485435420) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047028805) (lf 8265069188806141919290) (lf 7047028805) (lf 7047028805)) (node (lf 893003) (lf 1044959918857977888) (lf 893003) (lf 893003))) (node (node (lf 13624369291) (lf 3359103) (lf 8117540273311982485564) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 1144052852273938460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412365) (lf 9371909873022863589454) (lf 53331750412365) (lf 53331750412365)) (node (lf 958563) (lf 1022435875286089788) (lf 958563) (lf 958563))) (node (node (lf 83572884127876) (lf 1135002772535476270) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076653869361651826838) (lf 1135002771931168814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9150593986187843141784) (lf 9298194966416557129828) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905641238713) (lf 6936696424625011425292) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537050976269) (lf 1008919575154917454) (lf 33537050976269) (lf 33537050976269)) (node (lf 140200551866543) (lf 138552827412566) (lf 140200551866543) (lf 140200551866543)) (node (lf 1843297) (lf 1130500273425743892) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 7674566191972782178324) (lf 3260687) (lf 3260687)))) (node (node (node (lf 172037) (lf 3342681) (lf 7674728328156437577760) (lf 172037)) (node (lf 11342766245) (lf 927843783054671900) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 9298140900131284402234) (lf 6107537483) (lf 6107537483)) (node (lf 1958059) (lf 1130506871703568422) (lf 1958059) (lf 1958059))) (node (node (lf 43433863553039) (lf 100064484048924) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015240155279) (lf 8412553061706957799468) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 1144031961552699476) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 1022435875822960708) (lf 2023651) (lf 2023651))) (node (node (lf 1677910037) (lf 16912539772) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665770) (lf 12214501430) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555817037) (lf 1022407284762116108) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056411) (lf 7231952416195958210572) (lf 2056411) (lf 2056411))) (node (node (lf 10403111055) (lf 139647037456468) (lf 10403111055) (lf 10403111055)) (node (lf 4094107681) (lf 136354877866086) (lf 4094107681) (lf 4094107681)) (node (lf 15101206689) (lf 1022407285433204758) (lf 15101206689) (lf 15101206689)) (node (lf 3178785) (lf 7674692292762348781588) (lf 3178785) (lf 3178785)))) (node (node (node (lf 204817) (lf 3424615) (lf 8117423166527531106340) (lf 204817)) (node (lf 11611234467) (lf 1008919572671741980) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140365) (lf 9371873843126332932172) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941677) (lf 1022421580829409328) (lf 1941677) (lf 1941677))) (node (node (lf 5435957261) (lf 126452897726492) (lf 5435957261) (lf 5435957261)) (node (lf 97318524526737) (lf 9298185928430976794668) (lf 97318524526737) (lf 97318524526737)) (node (lf 48934106587159) (lf 8265123247394833252438) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980582645) (lf 1044959922616074328) (lf 16980582645) (lf 16980582645))) (node (node (lf 14563877013) (lf 1144014369836744758) (lf 14563877013) (lf 14563877013)) (node (lf 1548349) (lf 136351925076026) (lf 1548349) (lf 1548349)) (node (lf 51132995575837) (lf 1044959917515800588) (lf 51132995575837) (lf 51132995575837)) (node (lf 8523849849) (lf 7969660050658608447502) (lf 8523849849) (lf 8523849849))) (node (node (lf 15100813465) (lf 1144034161046044762) (lf 15100813465) (lf 15100813465)) (node (lf 1613893) (lf 9371873831031705026614) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 1022407285701640218) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522861) (lf 7969786155846221561878) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646737) (lf 3424627) (lf 7969930285327948841008) (lf 1646737)) (node (lf 90673421238057828838834188) (lf 1135024762163740700) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 9150621000632472748108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958063) (lf 1022425979412856888) (lf 1958063) (lf 1958063))) (node (node (lf 1543675923) (lf 1135001673023848492) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930791) (lf 837765193840148526) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426882133) (lf 9371954915616207143002) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130775) (lf 8117234002149041668108) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888236565) (lf 1144016568860000314) (lf 18143888236565) (lf 18143888236565)) (node (lf 16912982188) (lf 136353267253326) (lf 16912982188) (lf 16912982188)) (node (lf 15101255887) (lf 1130511268139532302) (lf 15101255887) (lf 15101255887)) (node (lf 3514795) (lf 5903633724897170210836) (lf 3514795) (lf 3514795))) (node (node (lf 8412490009117514285188) (lf 1144039658604183652) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98530627489893313900199942) (lf 9371954895824997842998) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 1022418281220735008) (lf 57731273498697) (lf 57731273498697)) (node (lf 3350935) (lf 7010609509406131847194) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 6936804522011184791584) (lf 1204359)) (node (lf 8486322024707295297670) (lf 13825064988) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 963872580610719802) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 1130506871569350692) (lf 811083) (lf 811083))) (node (node (lf 42334217805837) (lf 3473791) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 102266124582956) (lf 1433647) (lf 1433647)) (node (lf 12396644407632368042000) (lf 8486511193479468286030) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974931) (lf 1130531062436134972) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 12214902838) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 9371909855430677545006) (lf 66524279136281) (lf 66524279136281)) (node (lf 12765696388745191374874) (lf 9298276032309361573990) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1121531563521933496) (lf 8117288045344570212364) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85837127663781805736280076) (lf 1135020364855738446) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325175) (lf 126458467762266) (lf 17114325175) (lf 17114325175)) (node (lf 53332555735073) (lf 1022421578950361108) (lf 53332555735073) (lf 53332555735073)) (node (lf 3277077) (lf 7231862348601457147924) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1220741) (lf 3473755) (lf 7969885240535582031904) (lf 1220741)) (node (lf 11879653541) (lf 1135009369000722460) (lf 11879653541) (lf 11879653541)) (node (lf 14698520779) (lf 9298167921729048674362) (lf 14698520779) (lf 14698520779)) (node (lf 2056363) (lf 1022425978204897318) (lf 2056363) (lf 2056363))) (node (node (lf 9961593105863934074886) (lf 112159246352412) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8781505959783715651750) (lf 9298077842039919706156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 1135026961187029076) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 1022431477910601798) (lf 2056403) (lf 2056403))) (node (node (lf 2214797333) (lf 17046757502) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124557991190806554) (lf 125356540198966) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605909) (lf 1130504670935449612) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852565098911132447113276) (lf 7674692288364302270476) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269903) (lf 1026938371845161046) (lf 1269903) (lf 1269903)) (node (lf 3825606689) (lf 139654620758136) (lf 3825606689) (lf 3825606689)) (node (lf 123709622460577) (lf 1022420479572934678) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195173) (lf 7969849205141493235732) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605869320014184452) (lf 3211625) (lf 8117504232420335550502) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 1135020364117164060) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301387) (lf 1026932871938080844) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484301) (lf 1022431476434206768) (lf 16980484301) (lf 16980484301))) (node (node (lf 9731956877) (lf 783720902088310828) (lf 9731956877) (lf 9731956877)) (node (lf 11879686289) (lf 102266258800686) (lf 11879686289) (lf 11879686289)) (node (lf 12618104419007622332438) (lf 9298167937122211463254) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523817079) (lf 7674485122781442850828) (lf 8523817079) (lf 8523817079))) (node (node (lf 7969822190145161576596) (lf 102263507550266) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064438813) (lf 117661435084876) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218715) (lf 1022405085873045518) (lf 139103322218715) (lf 139103322218715)) (node (lf 1040505) (lf 8117243010447808053262) (lf 1040505) (lf 1040505))) (node (node (lf 11208532131) (lf 1035951068523839584) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 1144014369366638646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 1022420479841370138) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211569) (lf 8117504223624242528278) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7379454317793767374980) (lf 3424633) (lf 8117414170323392626744) (lf 7379454317793767374980)) (node (lf 103915460059301) (lf 1144034160575987740) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028331806735) (lf 9372062994310682837068) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040714415) (lf 972878681226281016) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403094675) (lf 819750798618968110) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 9297996778346138517550) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048106303450790821912) (lf 9298194960918998990938) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16577781943) (lf 5903651734897633214476) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 112159246417996) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341883) (lf 14630469716) (lf 8523341883) (lf 8523341883)) (node (lf 1843407) (lf 1022435872199081998) (lf 1843407) (lf 1843407)) (node (lf 3211529) (lf 5903651739295679725588) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 1135033558995271782) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 9150620988537844842550) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257893) (lf 1022421579755667488) (lf 15638257893) (lf 15638257893)) (node (lf 3260741) (lf 8117450182627737239578) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 6493992592248802672672) (lf 286725)) (node (lf 88859811084653856798556166) (lf 1144050653720461432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 918836584202731578) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 1130512368859136032) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9597722763) (lf 3375485) (lf 8117459206319666413624) (lf 9597722763)) (node (lf 130304812916909) (lf 1144037459110920220) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027448519) (lf 1026933971449708622) (lf 14027448519) (lf 14027448519)) (node (lf 15638077617) (lf 1022421581634715708) (lf 15638077617) (lf 15638077617))) (node (node (lf 14161240211) (lf 963865986695086126) (lf 14161240211) (lf 14161240211)) (node (lf 135802505339063) (lf 927837186387722286) (lf 135802505339063) (lf 135802505339063)) (node (lf 136903762043033) (lf 9371972933313251541088) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121032761) (lf 7674539165976971395084) (lf 8121032761) (lf 8121032761))) (node (node (lf 51131384569883) (lf 1117004866700378188) (lf 51131384569883) (lf 51131384569883)) (node (lf 69823216705591) (lf 16912449620) (lf 69823216705591) (lf 69823216705591)) (node (lf 1794255) (lf 1022399588717477908) (lf 1794255) (lf 1794255)) (node (lf 3178765) (lf 7674539170375017906196) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3424599) (lf 7010609512704666730528) (lf 1597579)) (node (lf 7046766631) (lf 15301640220) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 8265105217603160948794) (lf 14564270277) (lf 14564270277)) (node (lf 1941731) (lf 1022431475628900388) (lf 1941731) (lf 1941731))) (node (node (lf 112711552835723) (lf 95666437472263) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637770711055) (lf 125355869110316) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448465) (lf 9372081009808703979598) (lf 14027448465) (lf 14027448465)) (node (lf 111830139851395718072385586) (lf 1022435875420307518) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12282175639) (lf 14630821978) (lf 12282175639) (lf 12282175639)) (node (lf 136351858475176) (lf 9371954891426951331886) (lf 136351858475176) (lf 136351858475176)) (node (lf 14832853195) (lf 1022395190134030348) (lf 14832853195) (lf 14832853195)) (node (lf 2056315) (lf 6789194529629104635916) (lf 2056315) (lf 2056315))) (node (node (lf 1319067) (lf 123154228576340) (lf 1319067) (lf 1319067)) (node (lf 4228325425) (lf 126458870415456) (lf 4228325425) (lf 4228325425)) (node (lf 6510223393) (lf 1130517865612050452) (lf 6510223393) (lf 6510223393)) (node (lf 3227927) (lf 7674638249566820237332) (lf 3227927) (lf 3227927)))) (node (node (node (lf 319495) (lf 3514795) (lf 8560280130087163756576) (lf 319495)) (node (lf 15637881001) (lf 1008918473160097820) (lf 15637881001) (lf 15637881001)) (node (lf 14698504387) (lf 9298276008120105762874) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 1022438072832983078) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187857) (lf 117656670355484) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1135001672419541036) (lf 1450033) (lf 1450033)) (node (lf 51133264076869) (lf 1144037459110920276) (lf 51133264076869) (lf 51133264076869)) (node (lf 9224480056518695862450) (lf 1130524466037358662) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5973155865) (lf 981884783385329718) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648923) (lf 112162668904506) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555767885) (lf 1130511268005314572) (lf 53332555767885) (lf 53332555767885)) (node (lf 1139548161054572732) (lf 7969849200743446724620) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1564815) (lf 1144031962157006934) (lf 1564815) (lf 1564815)) (node (lf 13356277955) (lf 9150422830154240180278) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 1022431474689376278) (lf 1892579) (lf 1892579)) (node (lf 3227943) (lf 8117540251321749930004) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646727) (lf 3457387) (lf 8560118009296671146032) (lf 1646727)) (node (lf 1417261) (lf 126450682986524) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 8486466156383682871372) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927727) (lf 1044959919931719728) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456909) (lf 94566926155820) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 136351119769646) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 9298194958719975735382) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 6051198665889813790732) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698111123) (lf 1008908580172857402) (lf 14698111123) (lf 14698111123)) (node (lf 8389107741) (lf 138552156323916) (lf 8389107741) (lf 8389107741)) (node (lf 138553499295962) (lf 1022413881966198798) (lf 138553499295962) (lf 138553499295962)) (node (lf 991329) (lf 8117288046444081840142) (lf 991329) (lf 991329))) (node (node (lf 1351717) (lf 1144037459580928096) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 9371909859828724056118) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805324288167) (lf 1022438072027676698) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277113) (lf 7305631313796454940698) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 6494001599448057430048) (lf 286739)) (node (lf 100617059360931) (lf 11543085084) (lf 100617059360931) (lf 100617059360931)) (node (lf 7047028807) (lf 9150503897146556252218) (lf 7047028807) (lf 7047028807)) (node (lf 9150634525732254580904) (lf 1130522264463933472) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403045515) (lf 3473789) (lf 8117423179721670639676) (lf 10403045515)) (node (lf 130304812884109) (lf 1135033558256893980) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893165199) (lf 8043744299713359953998) (lf 13893165199) (lf 13893165199)) (node (lf 130857723101360) (lf 1130512370738184252) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 83418980732527781374738436) (lf 1026916381478387758) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 963865983540953134) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905540248) (lf 9372063005305799114848) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905775456473) (lf 6125039685380314759180) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 33537319477261) (lf 113258623828046) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819325111) (lf 125358687682646) (lf 12819325111) (lf 12819325111)) (node (lf 2089175) (lf 1022407285298987028) (lf 2089175) (lf 2089175)) (node (lf 3162383) (lf 6789122476433113088020) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 7674701306558673305632) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 17046683676) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 9371909862027747311674) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 1022413883576811558) (lf 1958115) (lf 1958115))) (node (node (lf 918828891447050372) (lf 95666571690012) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524510351) (lf 9150404810258172526636) (lf 97318524510351) (lf 97318524510351)) (node (lf 15101206729) (lf 1035945568885194836) (lf 15101206729) (lf 15101206729)) (node (lf 2007251) (lf 1130512371275055172) (lf 2007251) (lf 2007251))) (node (node (lf 14429905047) (lf 15301910628) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 9372062977818008420398) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 1022401787203895308) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1007675) (lf 8117360102938608271372) (lf 1007675) (lf 1007675))) (node (node (lf 12819112079) (lf 136348368306260) (lf 12819112079) (lf 12819112079)) (node (lf 516145) (lf 136354743648356) (lf 516145) (lf 516145)) (node (lf 15101304993) (lf 1022401787874983958) (lf 15101304993) (lf 15101304993)) (node (lf 3375389) (lf 8117396136133673811988) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1368199) (lf 3506533) (lf 7231916400593078714404) (lf 1368199)) (node (lf 3020251147) (lf 1135019264605519900) (lf 3020251147) (lf 3020251147)) (node (lf 44535388921925) (lf 7896134317226884448332) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941733) (lf 1130504673351368752) (lf 1941733) (lf 1941733))) (node (node (lf 5435957263) (lf 123154362794012) (lf 5435957263) (lf 5435957263)) (node (lf 3288702993) (lf 9371909854331165917228) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400632900) (lf 1135043453861691476) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566565) (lf 1022438075651555408) (lf 8389566565) (lf 8389566565))) (node (node (lf 14563877015) (lf 1035927978913873974) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150619963546) (lf 123157785346106) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555702301) (lf 1130517865075179532) (lf 53332555702301) (lf 53332555702301)) (node (lf 14093884496544902529086) (lf 8117540246923703418892) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 53328528777233) (lf 1117012563281772634) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161600707) (lf 9371864823832450269238) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 1044959918186889238) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391789) (lf 7674566193072293806102) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1646725) (lf 3482023) (lf 7674728336952530599984) (lf 1646725)) (node (lf 90671650296583557193433100) (lf 1008923970718318620) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8117504253868195217548) (lf 9371927886321861476428) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958119) (lf 1022421581366280248) (lf 1958119) (lf 1958119))) (node (node (lf 14027202705) (lf 1026915281966759980) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 819750795330633774) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 9372081014206750490710) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 7010429357724455305228) (lf 7986667575) (lf 7986667575))) (node (node (lf 120409073868947) (lf 1116994971095728186) (lf 120409073868947) (lf 120409073868947)) (node (lf 138551150198956) (lf 119860592590926) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101288663) (lf 1022420479036063758) (lf 15101288663) (lf 15101288663)) (node (lf 3326211) (lf 8117396132835138928654) (lf 3326211) (lf 3326211))) (node (node (lf 10773348921001831055364) (lf 1117018060839911524) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1026932878649892996) (lf 8412724203990356328502) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870067985174806694) (lf 1130494776672829472) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473723) (lf 7674638252865355120666) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 6936768493214165762080) (lf 1335429)) (node (lf 8486285992611741450374) (lf 12214255644) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 9150512904345811009594) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 1022408385884373028) (lf 892971) (lf 892971))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 8117540274411494113342) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 95669054717996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553310987325458780586000) (lf 8265123242996786741326) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958547) (lf 1130522266342981692) (lf 958547) (lf 958547))) (node (node (lf 83572884127876) (lf 1135002772669693998) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076653868811560468630) (lf 1144009971320127534) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454455960) (lf 9371981942711529554020) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905641107641) (lf 7010483400919983849484) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 51129237020685) (lf 1008919575289135182) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114325179) (lf 139652339056726) (lf 17114325179) (lf 17114325179)) (node (lf 53332555800657) (lf 1022418280415428628) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326223) (lf 7969714097152671875092) (lf 3326223) (lf 3326223)))) (node (node (node (lf 303109) (lf 3359067) (lf 7969876233336327274528) (lf 303109)) (node (lf 11879653543) (lf 102260219002908) (lf 11879653543) (lf 11879653543)) (node (lf 6107553867) (lf 9371927876426256826426) (lf 6107553867) (lf 6107553867)) (node (lf 1859787) (lf 1022421580158320678) (lf 1859787) (lf 1859787))) (node (node (lf 9961448974183116652550) (lf 100064618266652) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131404458762415) (lf 9150422824656682041388) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 1008926169741606996) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 1130522266879852612) (lf 2023635) (lf 2023635))) (node (node (lf 2214797335) (lf 17046683653) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665754) (lf 117659958689846) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057755) (lf 1022408384273760268) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056379) (lf 7969822179145682452492) (lf 2056379) (lf 2056379))) (node (node (lf 12819062935) (lf 981902375437156438) (lf 12819062935) (lf 12819062935)) (node (lf 499769) (lf 138553901154406) (lf 499769) (lf 499769)) (node (lf 123709890961617) (lf 1022408384944848918) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211553) (lf 7969840197942238478356) (lf 3211553) (lf 3211553)))) (node (node (node (lf 335889) (lf 3457383) (lf 8117360117232259432486) (lf 335889)) (node (lf 12550774955) (lf 1026933971449659420) (lf 12550774955) (lf 12550774955)) (node (lf 51132458639373) (lf 963882476215369804) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484325) (lf 1130507971886301232) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288604689) (lf 136348502523932) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 9150620983040286703660) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 9371927891819419615318) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114405) (lf 1044959922884509788) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416458905) (lf 1144014369970962486) (lf 12416458905) (lf 12416458905)) (node (lf 4094124077) (lf 138550948364346) (lf 4094124077) (lf 4094124077)) (node (lf 68725718556701) (lf 1022398488803180558) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523849825) (lf 8117234003248553295886) (lf 8523849825) (lf 8523849825))) (node (node (lf 15100813457) (lf 1144034161180262490) (lf 15100813457) (lf 15100813457)) (node (lf 55531042021443) (lf 1008906378532257846) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307497435301) (lf 1022408385213284378) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408175) (lf 7010609507207108591638) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384601) (lf 3473779) (lf 8117540266714912718896) (lf 1384601)) (node (lf 90673421238059478307602444) (lf 1008926169741606940) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898083468) (lf 9298194953222417596492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 1130512370469748792) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812111379) (lf 1144008872278605868) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930775) (lf 7896044228741662457902) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769431) (lf 8486529214475047567450) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130743) (lf 8559955859918876213260) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236557) (lf 1144016568994218042) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 138552290541646) (lf 1564735) (lf 1564735)) (node (lf 17114603735) (lf 1022425976594284558) (lf 17114603735) (lf 17114603735)) (node (lf 3547567) (lf 6789077440436839301140) (lf 3547567) (lf 3547567))) (node (node (lf 1026913085091496068) (lf 1144039658738401380) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98531217785703672605851654) (lf 8486529194683838267446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 1130504672277626912) (lf 66527500738633) (lf 66527500738633)) (node (lf 3547567) (lf 7674692296060883664922) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3293521) (lf 7231952427191074488352) (lf 1335431)) (node (lf 1384489) (lf 688156) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 1008908577555513402) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 1022421580024102948) (lf 811051) (lf 811051))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637904994343) (lf 113261241024556) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027448525) (lf 9298167932724164952142) (lf 14027448525) (lf 14027448525)) (node (lf 974899) (lf 1022424880303865918) (lf 974899) (lf 974899))) (node (node (lf 10256632912558071889926) (lf 12483338298) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11511308765289750265880) (lf 8265123225404600696878) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12765696388745191309338) (lf 9372063008604333998182) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1121531563521802424) (lf 8560009903114404757516) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85837127663781805736230924) (lf 1144027563976278094) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325167) (lf 136354072559706) (lf 17114325167) (lf 17114325167)) (node (lf 6510321697) (lf 1130507970007253012) (lf 6510321697) (lf 6510321697)) (node (lf 3293461) (lf 8117306064141126238228) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1351813) (lf 3490139) (lf 8117459193125526880288) (lf 1351813)) (node (lf 12416524453) (lf 1144016568389681180) (lf 12416524453) (lf 12416524453)) (node (lf 13758980235) (lf 9371954898024021098554) (lf 13758980235) (lf 13758980235)) (node (lf 1663147) (lf 1130512369261789222) (lf 1663147) (lf 1663147))) (node (node (lf 11745239183) (lf 113258757996572) (lf 11745239183) (lf 11745239183)) (node (lf 8781442908838841073806) (lf 9371864818334892130348) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 1144034160575987796) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 1130517868967493702) (lf 2056371) (lf 2056371))) (node (node (lf 3825410069) (lf 837769595309211702) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559987) (lf 126456051843126) (lf 105016045559987) (lf 105016045559987)) (node (lf 51133398294557) (lf 1022420478901846028) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664395965) (lf 7969840193544191967244) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564827) (lf 1035945570965700694) (lf 1564827) (lf 1564827)) (node (lf 466993) (lf 139654889193596) (lf 466993) (lf 466993)) (node (lf 1013430876934635680) (lf 1130506870629826582) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3260709) (lf 8117423157731438084116) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1106053) (lf 3309929) (lf 6936804530807277813808) (lf 1106053)) (node (lf 11745452171) (lf 117653516222492) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 1035940071327039564) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484269) (lf 1022435874480783408) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805715087) (lf 11543814188) (lf 10805715087) (lf 10805715087)) (node (lf 797232803100295312) (lf 112161863598126) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564384979) (lf 9371954913417183887446) (lf 14564384979) (lf 14564384979)) (node (lf 8121147495) (lf 7969633027961332547596) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 102263641767994) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 119860458373196) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053766861) (lf 1130491476929937422) (lf 139103053766861) (lf 139103053766861)) (node (lf 1040481) (lf 5903651735997144842254) (lf 1040481) (lf 1040481))) (node (node (lf 11476967587) (lf 1035951068658057312) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115941660810297348) (lf 8265105215404137693238) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 1022421579353014298) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309873) (lf 6493974574551758274586) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1138699) (lf 3449251) (lf 7969849224932702535736) (lf 1138699)) (node (lf 103915460059277) (lf 1026943867054456860) (lf 103915460059277) (lf 103915460059277)) (node (lf 12322920481182758551622) (lf 9372081008709192351820) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040927441) (lf 1022435875017654328) (lf 16040927441) (lf 16040927441))) (node (node (lf 12013707411) (lf 837765197128482862) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 9371783754641110941742) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103972048137830297584074776) (lf 9372063002007264231514) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16577650871) (lf 6493947545257412608012) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537051025429) (lf 981896877879017548) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228309039) (lf 15033172052) (lf 4228309039) (lf 4228309039)) (node (lf 2089185) (lf 1130522263255973902) (lf 2089185) (lf 2089185)) (node (lf 3227913) (lf 6493947549655459119124) (lf 3227913) (lf 3227913))) (node (node (lf 30239724216359) (lf 1144040758115811430) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 9371981917422762115126) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016103) (lf 1130507970812559392) (lf 16712016103) (lf 16712016103)) (node (lf 3342661) (lf 7969930273233320935450) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155659) (lf 3342663) (lf 6789140497428692369440) (lf 155659)) (node (lf 88859811120682653817520134) (lf 1144050653854679160) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528773) (lf 7896125300132025040954) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899561) (lf 1022431475360464928) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403029131) (lf 3391869) (lf 8117504242315940200504) (lf 10403029131)) (node (lf 130304007577741) (lf 1117018059967332380) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858267791) (lf 1117005965339295822) (lf 114912858267791) (lf 114912858267791)) (node (lf 130857723298000) (lf 1130507972691607612) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 7748434236364146507923) (lf 981880385204600878) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 8265069182209072152622) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930377) (lf 9298194964217533874272) (lf 136904298930377) (lf 136904298930377)) (node (lf 8120901689) (lf 7969687071156861091852) (lf 8120901689) (lf 8120901689))) (node (node (lf 18143888187405) (lf 1135019265209892940) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705583) (lf 17046683732) (lf 69823216705583) (lf 69823216705583)) (node (lf 2089179) (lf 1022401787740766228) (lf 2089179) (lf 2089179)) (node (lf 3195149) (lf 7969687075554907602964) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3473751) (lf 7674692299359418548256) (lf 1335443)) (node (lf 3288670245) (lf 15435874332) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 8412679170193105797178) (lf 15638012101) (lf 15638012101)) (node (lf 2056429) (lf 1022435873675477028) (lf 2056429) (lf 2056429))) (node (node (lf 112711552868493) (lf 139647037456389) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 126455380754476) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432137) (lf 981902372551442516) (lf 14027432137) (lf 14027432137)) (node (lf 2023669) (lf 1130522266477199422) (lf 2023669) (lf 2023669))) (node (node (lf 14429659287) (lf 14630838362) (lf 14429659287) (lf 14429659287)) (node (lf 136351858475160) (lf 9298185929530488422446) (lf 136351858475160) (lf 136351858475160)) (node (lf 14832853147) (lf 1130481581190922252) (lf 14832853147) (lf 14832853147)) (node (lf 1024123) (lf 7010555458514021908492) (lf 1024123) (lf 1024123))) (node (node (lf 10805764239) (lf 123151745449991) (lf 10805764239) (lf 10805764239)) (node (lf 4228325409) (lf 136354475212896) (lf 4228325409) (lf 4228325409)) (node (lf 12986944727638820388896) (lf 1022435872601735188) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277079) (lf 8117360107336654782484) (lf 3277079) (lf 3277079)))) (node (node (node (lf 581639) (lf 3375461) (lf 7010510435711887654948) (lf 581639)) (node (lf 1400875) (lf 1026932871938015260) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 9372062984415078187066) (lf 14698504331) (lf 14698504331)) (node (lf 8389501005) (lf 1130524463889874982) (lf 8389501005) (lf 8389501005))) (node (node (lf 1140973581) (lf 117656804573212) (lf 1140973581) (lf 1140973581)) (node (lf 3288719405) (lf 1144008871808499756) (lf 3288719405) (lf 3288719405)) (node (lf 51133264076821) (lf 1117018059967332436) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389599349) (lf 1044959921408114758) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893333) (lf 1008906381015384118) (lf 10268893333) (lf 10268893333)) (node (lf 103916399583387) (lf 113262180548666) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057749) (lf 1022425976460066828) (lf 68725987057749) (lf 68725987057749)) (node (lf 1139548160517701820) (lf 8117423153333391573004) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 855771900466610318) (lf 1008926172224684122) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 13624713411) (lf 9297996782744185028662) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 1130517865746268182) (lf 1859779) (lf 1859779)) (node (lf 3260711) (lf 8560280123490093989908) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1187973) (lf 3506539) (lf 8117414165925346115632) (lf 1187973)) (node (lf 26941055131685) (lf 136347495596060) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 9371909871923351961676) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735119) (lf 1022420481854636088) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940557) (lf 963864887183458348) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 138550143057966) (lf 12282388643) (lf 12282388643)) (node (lf 14430134471) (lf 9371981935014948159574) (lf 14430134471) (lf 14430134471)) (node (lf 8523800631) (lf 6493920523659648335884) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550627467) (lf 1026922978548154426) (lf 12550627467) (lf 12550627467)) (node (lf 68723570745373) (lf 139651667968076) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135030266232520908) (lf 1130500273023090702) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1729451534465302624) (lf 8117315068041846112270) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 55528357404707) (lf 1144037459715145824) (lf 55528357404707) (lf 55528357404707)) (node (lf 8412634141899923931268) (lf 8265123229802647207990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608413863) (lf 1044959918455324698) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359035) (lf 7674566195271317061658) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 7674593220167616217120) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 94563637493788) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436416069) (lf 9371864826031473524794) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 1022438072430329888) (lf 909421) (lf 909421))) (node (node (lf 11476787339) (lf 3506557) (lf 7969876248729490063420) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 1135043453861691420) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781587041621250719886) (lf 8265105228598277226574) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 130857454665904) (lf 1022431477239513148) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 10182981044251920580612) (lf 1035923580733145134) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925142) (lf 981880382318870574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867454570648) (lf 9372081019704308629600) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905775456441) (lf 6493974566855176880140) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51129505521677) (lf 963883578881130574) (lf 51129505521677) (lf 51129505521677)) (node (lf 140200551866551) (lf 126458199326806) (lf 140200551866551) (lf 140200551866551)) (node (lf 2089167) (lf 1022408384810631188) (lf 2089167) (lf 2089167)) (node (lf 3211535) (lf 6936696429023057936404) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3227993) (lf 8117423164328507850784) (lf 1089541)) (node (lf 7046832169) (lf 837769590141796380) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 8265123232001670463546) (lf 1663051) (lf 1663051)) (node (lf 2056431) (lf 1022418281623388198) (lf 2056431) (lf 2056431))) (node (node (lf 918828891648401540) (lf 1089564) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015240155303) (lf 9371765739143089799212) (lf 105015240155303) (lf 105015240155303)) (node (lf 15101206673) (lf 1117010363385823316) (lf 15101206673) (lf 15101206673)) (node (lf 2007219) (lf 1022431477776384068) (lf 2007219) (lf 2007219))) (node (node (lf 7896026202252887867526) (lf 16644087928) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638710399003) (lf 9372080992216517935150) (lf 34638710399003) (lf 34638710399003)) (node (lf 1810525) (lf 1022405085738827788) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 8560081960708442816524) (lf 2072827) (lf 2072827))) (node (node (lf 1319055) (lf 138547391594580) (lf 1319055) (lf 1319055)) (node (lf 516129) (lf 138553766936676) (lf 516129) (lf 516129)) (node (lf 15101272273) (lf 1022405086409916438) (lf 15101272273) (lf 15101272273)) (node (lf 3391773) (lf 7010609506107596963860) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1630343) (lf 3359079) (lf 8117360116132747804708) (lf 1630343)) (node (lf 3959808043) (lf 113255335444508) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140421) (lf 8043708269816829296716) (lf 51132727140421) (lf 51132727140421)) (node (lf 2072813) (lf 1022420481317765168) (lf 2072813) (lf 2072813))) (node (node (lf 2214731789) (lf 125353251864604) (lf 2214731789) (lf 2214731789)) (node (lf 11215841098488869093392) (lf 9150566939844758159404) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726246480931749908) (lf 1144050653250650196) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566549) (lf 1044959922079203408) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805780629) (lf 1116992772072472630) (lf 10805780629) (lf 10805780629)) (node (lf 9224218816401005428890) (lf 125356808634426) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725987057693) (lf 1022435872064864268) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114783935) (lf 8560280119092047478796) (lf 17114783935) (lf 17114783935))) (node (node (lf 6509830173) (lf 1117012563415990362) (lf 6509830173) (lf 6509830173)) (node (lf 14161633475) (lf 8265069186607118663734) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 1022405086678351898) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440941) (lf 7969714098252183502870) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253521) (lf 3359091) (lf 7969876242132420296752) (lf 1253521)) (node (lf 90673421238059478307651620) (lf 1026938369496236060) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707800064226900869260) (lf 9298167931624653324364) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2089199) (lf 1022424879901212728) (lf 2089199) (lf 2089199))) (node (node (lf 7674638256168252850316) (lf 1035922481221517356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 837769598262853778) (lf 8264961095818015064110) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1777753) (lf 8486511200076538052698) (lf 1777753) (lf 1777753)) (node (lf 17114800375) (lf 7674512144379207122956) (lf 17114800375) (lf 17114800375))) (node (node (lf 120409073868939) (lf 1135009369605242938) (lf 120409073868939) (lf 120409073868939)) (node (lf 16912982202) (lf 123159127523406) (lf 16912982202) (lf 16912982202)) (node (lf 17114603739) (lf 1130506870092955662) (lf 17114603739) (lf 17114603739)) (node (lf 3416479) (lf 8117423154432903200782) (lf 3416479) (lf 3416479))) (node (node (lf 125905692598437) (lf 1135032459349426276) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 8486511180285328752694) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1022413883174158368) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 8117360110635189665818) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 7674638256163890004000) (lf 1597573)) (node (lf 8486322021408760414342) (lf 12482723868) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047094345) (lf 9298086856935755857978) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 1022418281489170468) (lf 909387) (lf 909387))) (node (node (lf 1155085) (lf 3408255) (lf 8560280146579838173246) (lf 1155085)) (node (lf 8707709974640019669132) (lf 9150368781461153497132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396644407632502292496) (lf 9298140911126400680014) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 958515) (lf 1022438074309378108) (lf 958515) (lf 958515))) (node (node (lf 10000416900) (lf 1144009971790233646) (lf 10000416900) (lf 10000416900)) (node (lf 1515577) (lf 8265105211006091182126) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 9372063007504822370404) (lf 1794139) (lf 1794139)) (node (lf 136904835801273) (lf 7674566187574735667212) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 51131384569877) (lf 1117005966212005966) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819292335) (lf 123159932829786) (lf 12819292335) (lf 12819292335)) (node (lf 6510321753) (lf 1022420479438716948) (lf 6510321753) (lf 6510321753)) (node (lf 3178773) (lf 8117288049742616723476) (lf 3178773) (lf 3178773)))) (node (node (node (lf 565253) (lf 3391835) (lf 8117450185926272122912) (lf 565253)) (node (lf 12416524455) (lf 963872580610506780) (lf 12416524455) (lf 12416524455)) (node (lf 13893214411) (lf 8412724206189379584058) (lf 13893214411) (lf 13893214411)) (node (lf 1859755) (lf 1130507971215212582) (lf 1859755) (lf 1859755))) (node (node (lf 9961593089371192508422) (lf 102263507337244) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105015105872015) (lf 9297996777246626889772) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107603027) (lf 1026940568519524436) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 1022438074846249028) (lf 2023603) (lf 2023603))) (node (node (lf 3825410071) (lf 17046741118) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550600218) (lf 119858981978166) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555816989) (lf 1022413881831981068) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 8560117989505461846028) (lf 2072701) (lf 2072701))) (node (node (lf 1269911) (lf 1008923973201428566) (lf 1269911) (lf 1269911)) (node (lf 499761) (lf 139653412798566) (lf 499761) (lf 499761)) (node (lf 123709890961569) (lf 1022413882503069718) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244321) (lf 8117414150532183326740) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598033) (lf 3506535) (lf 7231979452087373643814) (lf 598033)) (node (lf 11611234443) (lf 1035941170838618140) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 981896874993287244) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676941) (lf 1022424879364341808) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436088337) (lf 138547525812252) (lf 5436088337) (lf 5436088337)) (node (lf 11879702673) (lf 9372062976718496792620) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419557713788998) (lf 8412724221582542372950) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980549861) (lf 5903597691702104670220) (lf 16980549861) (lf 16980549861))) (node (node (lf 14563942553) (lf 918836587491065914) (lf 14563942553) (lf 14563942553)) (node (lf 4094124061) (lf 139650460008506) (lf 4094124061) (lf 4094124061)) (node (lf 68725718491165) (lf 1022399588314824718) (lf 68725718491165) (lf 68725718491165)) (node (lf 1040509) (lf 5903633721598635327502) (lf 1040509) (lf 1040509))) (node (node (lf 123156108083344) (lf 1026943869269082208) (lf 123156108083344) (lf 123156108083344)) (node (lf 55531042054213) (lf 1035927976699134006) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229124) (lf 1022413882771505178) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457327) (lf 8117423158830949711894) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646745) (lf 3506547) (lf 8560280138883256778800) (lf 1646745)) (node (lf 103915728511147) (lf 1026940568519524380) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 9371981929517390020684) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 1022431476971077688) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812127763) (lf 1144008872412823596) (lf 1812127763) (lf 1812127763)) (node (lf 31339772698647) (lf 8264979110216524578862) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769429) (lf 9298185953719744233562) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114783975) (lf 5903633720499123699724) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537319477275) (lf 927853682350473292) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228341815) (lf 139651802185806) (lf 4228341815) (lf 4228341815)) (node (lf 1843415) (lf 1022431474152505358) (lf 1843415) (lf 1843415)) (node (lf 3383707) (lf 7969669061156398088212) (lf 3383707) (lf 3383707))) (node (node (lf 1026915284114751620) (lf 1117019160351539302) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821732469624815622) (lf 9150611981338590085174) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196222757367775272) (lf 1022420480244023328) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3195205) (lf 7969840201240773361690) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 7969822190140798730272) (lf 1597575)) (node (lf 2751782949) (lf 14362001436) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 1116994970223018042) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 1130507971080994852) (lf 614443) (lf 614443))) (node (node (lf 81000833945388945089052676) (lf 3539327) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941189316623) (lf 117659287601196) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085573321) (lf 9371954909019137376334) (lf 123709085573321) (lf 123709085573321)) (node (lf 811091) (lf 1022425979815510078) (lf 811091) (lf 811091))) (node (node (lf 10256777027746147745798) (lf 12483354682) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 136901614297257) (lf 9371927869829187059758) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584816600607743361050) (lf 9372081023002843512934) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9187586568371679461560) (lf 6493992581253686394892) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805797015) (lf 1144027564110495822) (lf 10805797015) (lf 10805797015)) (node (lf 1144019321196298414) (lf 138553095848026) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6510288977) (lf 1022424877485293588) (lf 6510288977) (lf 6510288977)) (node (lf 3326229) (lf 8117315071340380995604) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1613957) (lf 3539291) (lf 7969930276531855818784) (lf 1613957)) (node (lf 15637749925) (lf 927853678659469340) (lf 15637749925) (lf 15637749925)) (node (lf 13893198019) (lf 9298185936127558189114) (lf 13893198019) (lf 13893198019)) (node (lf 9224444023323630321834) (lf 1022431475763118118) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11745222795) (lf 8926167068) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959783715651726) (lf 9298086849239174463532) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569923) (lf 1026943867054456916) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 1022435875957178438) (lf 1859795) (lf 1859795))) (node (node (lf 5972893717) (lf 927841587856785462) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559979) (lf 136351656640566) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725718605901) (lf 1022421578413490188) (lf 68725718605901) (lf 68725718605901)) (node (lf 139104127525053) (lf 8117414146134136815628) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12819030159) (lf 1035945571099918422) (lf 12819030159) (lf 12819030159)) (node (lf 466977) (lf 837769591886659638) (lf 466977) (lf 466977)) (node (lf 827491) (lf 1022424877619511318) (lf 827491) (lf 827491)) (node (lf 3309861) (lf 8117450179329202356244) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187975) (lf 3359083) (lf 7231952435987167510576) (lf 1187975)) (node (lf 12550758563) (lf 119852807913500) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849541) (lf 1117004865827668044) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906480301) (lf 1130522265537675312) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456911) (lf 11543830572) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 117659421818926) (lf 1466419) (lf 1466419)) (node (lf 14564384967) (lf 8486529212276024311894) (lf 14564384967) (lf 14564384967)) (node (lf 8121147479) (lf 8117206980551277395980) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738724379) (lf 963872583899070522) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570860061) (lf 123158993305676) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218701) (lf 1022407284896333838) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389599329) (lf 6493974567954688507918) (lf 8389599329) (lf 8389599329))) (node (node (lf 12013838499) (lf 1117015861816655968) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115943860034904068) (lf 8486466144289054965814) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563847118798918) (lf 1022424877887946778) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424567) (lf 6789122479731647971354) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006739467) (lf 3473785) (lf 8117423177522647384120) (lf 1006739467)) (node (lf 103915728511141) (lf 1035951066443415580) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322920481182758551566) (lf 963883575726997582) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040927409) (lf 1022438074040942648) (lf 16040927409) (lf 16040927409))) (node (node (lf 14161191059) (lf 837765197262700590) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091763) (lf 918829987132964910) (lf 105015777091763) (lf 105015777091763)) (node (lf 103972048137830297449857048) (lf 9372081016405773746266) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2039929) (lf 6789095450437302304780) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069845) (lf 1008918475643289676) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341879) (lf 15301640276) (lf 8523341879) (lf 8523341879)) (node (lf 14698602703) (lf 1022438071222370318) (lf 14698602703) (lf 14698602703)) (node (lf 3260681) (lf 6789095454835348815892) (lf 3260681) (lf 3260681))) (node (node (lf 56628540153895) (lf 1144040758250029158) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466154191170060422) (lf 9372062982216054931510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 1022424878290599968) (lf 15638257865) (lf 15638257865)) (node (lf 3162439) (lf 8117504225823265783834) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p27233 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d744f149e18d521ac438c873114121d742d789e092cf1aa435887190e62259c3ab87630b5e27924b3c0ed0d521ac438d8241234601ec35886a90e321cc43ab87630b5e279a48fc9f10d721ac431786a9232e2ebc4b386030d121a1c2eb871b048203b401f807b21b624cc31786b90d6217ac02787310e6a247c5698b278eae27fa48fc359123d2b4e74d8e330bba3a324b3c9f10c5e39344b382411567182c34449f18d6218bc35486090d0e27be214871892cf2ebc398862f12ce1a348cc8d1913de27c48b7496981d601ea4b3ce4d175e465c39a8ad3164e0d8c1ac8ab312d2259c8c24b278e6218bc3ab9191233a27d48bf868701d217f438b8df91d2a0ebc74381c30aee15ec6de8ce3080213547464ad3975e1ccc398862f0e6a346467b8c3f13de27c403d82db05ae03b45698b270d0e0d5433485fd1a261b8c8828a889c9b2ebc8cb87310d621aa438d860b0c12393473583bd077e39448d28df89c9b2ebc35486b10e36182c3048731076e0ee41da8e4d1bea4696074917f0eae27bc4f8807a975f468c3018baea3471ac4354871902b21c6a8d0cdfd07723a1a5d7cbaf0e621d5c5d8519f9ca20f046fc519d8eae1d8c68249d793ae276403d519b85b60db28ccc7312321465e39a836ea32b032c06a8d5c9c6f1cc439a839f1c6d464e3dd877a9c6f086471b51918eae45fc3b184af1a09463e02690c7042a0c8400a90da8eff016c3bf8830a31b016c24d9187a30e1df28c5c4150286168427f9189893620bc8c3c8791035461616d807aa30718ec31790db00f6460602482c2a2ff27cc4fa807aa2fb038403d517b838643ec0fd8310a2df01ec257916ea2f3226c8bbd15922a545d60ac807a907b1b9425c851b107a21143f7889d066e18643a651738cd21b948825171893a16428b7c75d1a0545b616a916b8ce60afa8b4c33722ca14828b3c2ed05d64492899c7310cf244ca8b2c7f10fea20fa8b1c7310dee19d43a8513da27a1d428b0c87d1049457e0ac824122bb03b403d50c38e5a057c2a090c2a2b71fd43f8515990da2152881c72d070a440a8abc72d06ee440a8a8c73522a1443e2e0910ea2ab18d435f852ca2a70fc42ef515186921abc3a1514f8c9e1d0a8a6c2410655452e04d83d908b145267de8189205d451e24e848ea25b109c03d4861906e21848965145897214628a1c77f00b512fe39a863d04be098425f44d9897213628a0c5e70c1944fe3288686a27b1adc1a4513b8ce61a32443c8650c41110e329844108851dbe3b78886a2170b94885513984b618fa89bc8951069441e39a82e5220d143e39a82e5071a0d2a285c50b00ee143a89ac6fd025a0c52221c6710c7d10fe221843f0059178e2e085e2a2670e4c3a8439987321d42898c5c50b920852897c83510be44b628c869f0c411dde3bb885f0c4144ae39d8621110a225442f50e38ca6438c14882d504291dce3b9883ca2531cd41c88350a24f222441b5125887a10e401650b5a16a20da891c093079e0414016512186d21974148511fa226226288ec5c70b9200b2406c86d101942ae2af90aaa237197c86f5119896e14e428c51178b861b5c32a85d8a2171bf4096830e8fb3170431088610ede225c3a647758eea1f6287dc72922151dc6394874d11321dc43ef88970ede1fa412782e121f60ccc88ac3b105f9444e43e8852a223093c153510f87e2178a886c85510da209a885c24907020b1c87dc74d21f60a9a884c621107621b44325107871a0d22882c72b049e0e1c0af90b3a1661d32881c2e10665440625a84d6a1ff056419550fd906a225444247d790da1f5a87dc7d710da226a3bfc86b0efd43e601e823303b607d287bc303064543d607481d6a1e7013411a82af042502a601c8283015143c644187b481fb03fc07e86c484bb19cc05780a90ca2022c12e863ea1df00ec08c509f8df6427a876c5b30d19138626e84e10d8943ae875903b081240fa875c40b082a40e2874c03b02a201ea873c04f079610dc1fd50e58b86171c1f350e3846a08cc1485031a06210242039032a06340e420790308917122c870840107fe12141e2846aa1c3106c20e846a8917122c84e50df8e6a095431f50dd886e18fa000c00b000213241ed50038442089c80150db809a08dc03d411381f6044a86cc0fb02a2044a86bc43b0c7d435627484e70d89434e027842100f5434686780ab0cbe0a42867c0390151433644488508f77220c3dd50c9809a4322865c233009a076c10b50c9842e005403d50c7809a08d410c47ff91021ffa862c7270d2a147419a88350d2e1f9e3bb88850e751a5639387e70fde1ddc3b98885107a146c28e86950c261cea861c3390d46147a860c72f0caa1b5c3a150bf885601ea308c6110e7622143bb87e710de0ccc30e86a48c23184430a86a5066642f6439887d0fd542ee07c81168f9f154c1ec86d1013616fc2e888490ee209ce3e7880b04e6187c22c50b980de143285bc4b509e2135a85ac76f112d09ce3258272a167429c19b50b18b86175a857c6fd0d8942b6399843b0a5942ae32d8746a153109438c50a7912e429644487e884e7026c13943278f1a220440b4325864e01d419250a38e5612dc29d8518a1430f1420d86d507d1224e44a889289830d8404d819a897f14b425f84c10059427e2e28677042217b284ec3cb0805426e21883f108f9) (q (ReplayFast.packedGroup 6 0x1340278b27057a13b43ab89e713aa27144d98919094614ec3f4899f0b720fc47024df18d621aa438e807b02aa37c439a83b706de467a6c9c68503921cd41b78d929ca337440868e4d905a1e66441879893cf1d5c3b189e69c8f1d8c700c757175533963ab8cc48ac3259c00e86850e6603ac25784ab0ac2339473183c11c21374620884fe9b270ee48cf489995961dea3ecc7330e2e1f6407584af0956158444c4ce599ca2f4629a8bd09b031ccc39885908fb31c5c34285fd0c1617bc2d787d8980325243aa89548fd3398c6c0829f1c8d1f6632085bf0e661f6425885610fd201ec0ab889998022264672c73319ca359e65a855118d1339639987310a961d546364c018ec622645e8c53f0a7631623f4c0610b1614323ecc7330e621c9435e86b10c7618bc39a849d0fd2012c024804d06220af43ec89c90eaa27523eccbb517a2279c4ee899512ca0e1c33486e3086a093c3ec4bd18a6a1d544ff895512ea267c33282010dd6093c21a85e1219a21825dac9190eaa242a55dc0f3023d1fa6399873100f614142c844d999de32541f88cd2870b327c66e83f11a1100764b385fd0c1617bc48f89f10e661cc439286bd0d6218ec31786a909b21a3400e871d070a1fa44998bb500f614140ab917115752ed607584ab15771ccc2b088991387270c554caa918de14e46614aa98a6214cc63049c399e231ac2a28cba92a343c43c349338a122096257807a8fd316fc0258049009a282c4fd82bd06221984371891512a2080455d85e0870b1cc435e86b10e6a0dd41c2882500f6053418787e8904b0dd431d862f1265007631784d90d1a259c30589f10c7600741ba8385104a0c8403d893381c20afc3988735126631241c08afa92670dec1bc8b2e904b1cc439a87e9938631241bb8c00870b0dd439886bd0d621cd4025804d141625c418a838512a11f7e43e87de803b259c38b862f09b21a342fe860b123e27c437f801d0fd224cc030813102aa0544190882517a2085c0158023004e2ed439a85cb0e66128c24e83e70ac205c439a836d15512ed64128bd1042e00ac39a85cb06da468415b8d67095216ac0de83e7155333948cf885586c22aa23f4c62f09b21a3425280e1095e03ac02f89670e2e17f430585ef123e16fc4f887330e621c9435d86b10fd2359c1818bb50b2221545de4d678fd218ec3178825057a085c01583fd0e661cc435d86b10386364a00ec9670e2e18bc26c868d0bfa182c48f85cb13e218ec6b3893301ce0074149487390fa21cc352401d8e661cc435d86b103ea00ac00e807b01d612bc25287e907fa43dc6c9c4ed0b21359e31d873500c20554190882517a2085c0ed836f0521339614d87e9056e33947068df11aba38447008dd11b16465402080830b2e131c20880b509fe1e4469dc879105d1ece3d98cfb91021e32672c3c11b26397c7318e591ace168c2638411019213fc63ec1d1105e31d643c87b697a318ec317899b857a071415d48258e621cd41cf87e99caa0f046fe44d992ce17f430585ef123e27c439886b10e6a1aa434284d90e3a20944cd806f02aa052c19089c30fd20b541cf873506de46823f4c73513860b743f48bb493870dec1bf8bc68fd31cd41b691a1056616fc39286bb0d6218e4317873510aa270c3f48b9290ab1b8c330885509d92aee88f874c93871b8c330848f10ab0fbc3a6911f0bbd1fa637186610e9a226c44b886d111221543f49153182e2afc5e8824b06aa440a4cdc60b0bfa1ac4354871d104a1a142f785bf0e4a1aec31c862f15760b5c8c1807b21a60dd4159804b13f613b424786610dc6266c4e14abb8c1617f44128685157624ce499807a97c745643f64abb8b961cd406282db01d2037c0fc8b550e6a0db4554873306aa37e47488e951c3635bc3ae8143082a00d40f4804100b62e7c5da8ae70efa198437188790f6e44140e848258e622ef226cc9670c1613644f8873114162b4c412871715752ebe37484d7221a177a55dc7310e6633fc6688d0f0a62159444c482593e2259c305873109b2282c56987170d0a142403d8cd101ca16a4398873319fe18e423888990a7231f226cc9670e2e1a142fe860b0bde247c2e585bf13e21ccc31c84d90a1214044128be315a601ec5d782db01ca0b5c67d85a908e222641f68aba97c71b9439286390c5e1cd4024804f12e227ec1bd848f0cc2266e3a6917913352ebe31c88250b9616fc569807b05b6039416b85a908e20fb444c8abb18ea14e46644b0190322b2e44187869577198437287310d7a1ac439a8acb1bea380469883a908aa37f455d8b0122f60e7a565c6610dca1c941df83af1ce234ec3a68455113615ec8bb8c5091333a041df8e10904b1af435889c319ca01ec33086e305b60b5c5658b1921f608040fd8be30622070c18644d98e6613643ae8cf089b3259c38b85fd0c1617bc48f85bf13e21cc439286bd0d621cd43ae8c3b1a0e198437184d90a0a053466d8cc309721b441bd874d11362264436887d10aa21cc2f086a503f60b841888bf089b330ec4f1837b00f60b5c59182db15a21b8c33084ef21f61d340fd820111322fc443e8311061a209408d8baf09b2336a671c07b05ae0e7a5d7c50500f6143416b839f025a0c42569c15713c303a403d496793e21cc4358862f0d521a2434387190e36468c12080ed12ce278403d8a0b0b5e) (ReplayFast.packedGroup 6 0x274c4b98989136214fc1ac83d90e7620bc2e74497923e007401c803d12ce18ec3428293070a12a43ab87310ec627921d1c5bf13a228244b789f911e6266412586e30cc2191421a886111122044428889708fe17843a680b1054a07ec15e8912870b17f42df87330e621c9439a84970c860e144e88a0912de27e4479843304961984310886510da20ec88c89ae870b190c2f785bf0e661cc439287350d9a0e141d1456190da212a24bc5bf1312260c4ab898711c625f4330824b0c821b341ae875512fe128c4bb83a3086a14ec3f3912e8747256c4728979136226ac4d0835d04961984219853f22550e163668641007200f401f85bf0e4a0f642a885cf1a8a388c424887d11161cec13588dc803b15844f889670c5e1a3448f801d0fb2207c1c285cb0d521ac430586bb1c1217f439887350eae1d8c24b83a9074637d46fc871713c201ec0a583211b620db416a918f1bda0bec5e9857b17e5125e3b186a90d62182c35d87310e6a37f449f871713c201ec0a583211b6225141cf80431aba0a6c06680bb064e125a4f0c0c501ca037c24b8d311aba205c03f878d808222043c680b6927f1aa435886bb0e6a1c746fa83b51bf224fc8cd807a927f1d8c3ab87330e6214246798ce50a761594708481f923e259c00e85610fb218bc34689f1103e0efc49f49918cc2177a40fc3850d521ac44f889670c1618bc2b0868d123e00743ec85fd0b96207c38e49458e621cd4159839e892f126424b84150812103c2258ec11d6a0f141f3481f8e6a1d8c1dc83af128a0a6c16b82d500f6052c1b68e911d2a36f474380d7082a010c15984991ade207c05d87f30f2925163988735128a037c03d90e905ba04c4190839f1c6e3a9c7438ea31b3a011420a827f01ae00cc24c8e1f1036087c3bec8790efa016a4a2c7310e6a251403d8321073e0dbc74349458e6a0b6c4c889e11289264616d87351321278607280c5008227847538d41082a01fc24c8327016d278616d80c500de1cc439a8ce3060207e41b68e331d2a386c10f8415028600d44a6c4991287461c02d493f8c161cd438b893f00f60b6c1dc83711cd524fe73c85a50a121cc4700487180b6464c0f5482f909221f444542af855e08521c2c9f108ee259c2fe891f003a15843ec838508021cc42bb8e468f0f0c8403d46bb95a624fc38e4385923e259c00e85610fb218bc34685fd0c1627c435886a90dfe1aec02383850e3a24fc3c3840908f221c47068d5d0b3e037c03d90e9038204c46c5882f1b611e8644087a090e31ac4354871d0f0e11e4204893f0e621cd437f85a501ae253416d80e501be250c1f8887113230dc46b7494d929a35f40e283af1d4d253635886a90e3a01ec0a5813121d21cc439a86ff129a13f41f884d510e20dbc6de494d808e1cd441588810f420ee41b78d991b7a135455d4787927e011c37f8ecb1c12102c0a185a30f0e01ec874814b1b4a371c417c4d509fa20ac44087a115751e1e0a1840b0b96031416d80e501be35346bc803100fe25340e887b50f6e220c43c8787105e027c27f844b07b20fb4758494d8e6a06344a2c3711d21250e2e5840908f235f46ae8d270b3e050c27e882f10f2206c24d844b08a20fb46b943858bfa182c38b8ad3070a141403d80df128a250c23c83bf1ab90e1656983851cf2250e1df8e08870b2b4c23b87330e6211e41c28d5d01be1644442c50900f50e1623b87310b4a22143ab8384910b142403d80df077e251235dc91f12ce00742b087d90c5e1a3430589f10d761c5c5698e75077e3812427d15910751aee2b08ebd123e259c00e87d90c5e1a3430585cb13e21aec35886a90dfe1c74760859f082a24fc70280d70286213c26884ed09fa052c417807b10f2039440d8d490936114422583ed1d59213e76089f112ce182c31785610d1a247c00e87d90d621aa438e893f1c0a050c75e80d7082a167c23b86410bfa17bc39987310e6a1bfc6c085bd0a5e213c27e882f10f21edc40d81d109361d5c1dc83af08623354616815f2189213e3988735109e21c4442493f82aa2782442d1971d1921c63ab83591885213e7608ebd0d9a19042df87250cc61ba48a9884f112a211c44285cf10e21cec76284770e661cc42c885ad07723812438c3d30e6218e4297844f098a11ac3ab8c628fb318bc36686410bfa17bc2df87310e4a1aec358863900960124027848f0fb20d4c49f871709da2644593866312860fc475e8ec10dd2454c4278895108e22142e7873b07a614bc22784c508d625ea17cc6630dd6454c42882f9111221c435249438eae271249fc639009218bc027848f009a012c39987310d7a1ac4354871d062224fc4a18dc71ab2370c23c894c928718e4024862f009e123c4a189918e6225363ab899e9287250c0268049128a0bdc72084791ac5251673c84791ad5250e027804d1cea0bdc71e493f89de25544a2894d127e19846008501128612e41f88bae8fb318e4024862f009e123c026804b0d7a1ac43ec831113223a447358d6f1c663a346de82f713ab11e449f499186b21cc439a89908fb31cc439a87170fb20d644c8c75712e91f6635d804b009e1ac42768639009218bc2478e911d2a35bc7468dbd08f213544c84561923e00744b389f10ac21f623f4c1d118ea1e923ecc7d90d0a17f43058d930d621ccc39886bb0c7618bc6f8804b0092))) (q (q (ReplayFast.packedGroup 6 0x1fd43d84829908a20a2411c8451045203e422880e90bb21b4443484990fa21ea410c87d10411ff643e88488fe71fcc3fe48338fe620ca403c7f3100d2106420885c8fbb21043ee47c990821f223dfc8410f7d1dae441876a8fef220c3fb476991021da23e0c8810f811a9643b86a490c721d4352462190d218823c1c8670c411e06431862080b71e0c02d477b8f02016a3bcc77b00b51db63bc805a801f1db4007476b8ed6003a6d2c3870cd21ca40af824f21651fc63f887f5113e1d3241bc897111220dc29043338e5a0cca19dc72d06750cd6396833486731cb419c473b8e4e1cea3a6c7290e991476395851c8a431cac29045198e56146228dc72b0a35147e395851e8ba316fc2e843cb809e0f2a252c653094923ee39888fa8c5f1cc431743a38b8a0e8a487c651121d22de32888b6803b1cbc00e4d9d84a245b26ccc72f229d02a607280a89b2709548904d8b8e5e42aa6c0c03b21b1044e01d8112842701341094215809a085210bc04d042d086e026821a87ff013c1ff4403809e100a1fec04f07f90fee02783fa8803013c2004d7d809e42723a8c7310ea10866026821883e700f40f943518e6a0d42296c7330a591d163978744815b00e405640ab807202aa0f1c5c903c50f462e383d0822f00ec08b40c38092030a2f6c5c50bd935e601d90ba825f012c09740af807202ba08ac03b022917662e185d88bd717142f545e98b8a17a20f8c03d03e107e601e81f883eb00f40fa41f7807a07da1f3c03f07cd0f9601f83e487d700fc1f543e9807e0fa21f6c03f07d90d2639a834886971cd41a5434d8e6a0d321a7c735069d176e2e185da8e931cbc3a447478e5e1d1a3a1c72f0e851d06397874098871c9c6214b278e4e2c9a198c64d0661204e32988129ae71ccc8aa4d6f809a44c26b5c03f21c9358e01f90a08ed31da400743cd87fe171c1e686c49abb3bdc7b9817b1f91356636281071a8135366fd85a51d41352631b826104be1b146a2c4bb097a00b26a0c6371a81217e09f803710bd350631a8095223934c6698901b077a4052698c3bf07824172693c3cf089200842614ce5890616ac2584ce384a2038407382bd21960a4a1e5c3cb07f931d635586b30e31318e024804d057925162e282111289310e395872d1865300636a85c30bb21c6c11e89d097c71b543018718975f0b941c69134964f1cac3948cfe937b172431b81f50525129616d84a48e470c844de45d78daa42a42eb47218e421a9c39149f9910a16f24f9cf471f7a061c81749f182ae075a442c5071109255e4ab8a4d18c214f463549e582e6061c78449e1829a052c38e49d78a0a13b24e8c7190e36056419149cb92d6009c0808215062926f618f807a935f1bd4305831f0e3526ae78a8f91032a40ba4b9c1a50b7925ae025804d0629258e7ae8ed702f63d4248fc55307b2247a4abc9570aa6150465d495794d214e453c491f9f7e3fec0bd8f48921f19c424e868c894b19c4252868c921b19c430484a10d0d24162e086650dd608042f048fd8b8a251247dc6ef0c5d0176498875700ba007449b86ef11f520d6864883491f70e7431747d190da1f4245bc039007e12a423a405d926200fc198801d121a255c35985c5123e0174317875712e50176035806900ce01b41ba839f0b1a06c40de81c30b0e15f402e876313ad017645b805d00d644c42e28727007600e4017803d007e1b344b1896b11f623f44878905120e2744484496b8e4e26ac100896b13b6272c4d789bc923f1d5c48f4987886a428a4abc90d0d6624c400e875712ae24da4b3c17b1b9d258e37f8d8f1a6a38e470a8deb1b6a37543b185cd026a061c1df80f710be392471787171c852436498801d0eae259c02e806b002a261c1098945007e0cc44b986ef0c5e0dd42c6857d0b1e161c39388b712c6243447d88fd121e241c48289090d9a274617086eb097214d430849af85c212e429a86ed0c21258e4b188b786ca0d6445b49638e4e1d8c4b18993136e271c465824f097210d40af916893571d8c4a3497380ba01ac00a8213007a00fc4a9891713e627f41cf897306fa16fc33286eb0402415c8238359049e17348ab8be30bc1259e4b3893693333f747c5817b1e1d261e37a891f923e24da4b7c24f22ad259e3778957872a18ba4a2c5fd0de20e8a49fc2770c7d247e1cd862e922719c4251868c913317f444ac66d0d11222e1c7862e90df12e428d481590da2052432c8611e2605ec7f0486182e6061c780485f89923942429c03b0072366c69f81871bf5212e17786c4908f16dc87a483583760b0a40fc24b06aa455a409c039007a0b541288292902318cc34647d78fae1fb23f3c36f052d1f6685e86a48e4b087c72446b19132016a156c2ad05660d42354c05b1132028a31dc67109461a1a31cc06700d60b72317c66f0ea1172e1c6836e892f00e401e86890c660a4a1d1c66d0bd50cc62e18330870b214c43e881286631b5430185d6803b1cd431786390c761c943988733123e259c2f785fd003a00fc01e8039092e28244fc86e30cc20cc4248868505260e1424e84730a5e0e8a198c73512de1ccc4e88039007e16fc392863908de261c3218433135e1b4425b83d90a72173c4238895106a217c437851f0c420cc43524497803a00e401f89670bde247c39987310e4a18e439a849708de1d5c36686410b7e) (ReplayFast.packedGroup 6 0x41c6ac911d05061a3405284b0a3d718b419191e904821a228f4c2450645479e6f38ed50316063c6d58d5323cb03ec8f1c0872239478603880e901c626f28efc6ab0e81477641f915b0669476e21a851ca28310848a0477f8efe13e215fc6230c560afa8a0c239228147661e283e8a3af1fec41851d5846e085a8e9c1db03e1474607290ce8bd707d487c823f0bd5473e175825f069139562f68e550bd147362ed823f2161472e07280ed08dd0f8632884a707c211ba341c6830d0218fa8e4c0e913e1471e11e81f8a37f06f41a7501591fa22646f88235237d3af636990149be319b42fe86868d2337c429f8ebc8d1f1a44311868e9b33194425486869103170444045298da6366225fc6c30a4614a425f8350a38b1bd4748c7351d21470e10a830ca38308ec16e51bf81da0b728dec2e5069146ee22b84910d0d46e62fd866d0d0d46de3bb87ca909b158441d480f901e2132854c3ed084e42a28dac64f0e8146ce11f81f8a363109c1f651af902a11f28d6c1db042546ae0a9850ca353182c02e807aa34f1c4438686c4a34b0a941014795900e1e5233bc6770575468e26480f3021d11d6311863108dd11b623a862908d9468620383c3021a1e7c1ed519f829e04528cdc5dd040946663d0811ca32b18ac31e8470a25b055406e912c8147061c05151938002027a088c0f502e6043202cc79900b204428c8c5b50d191eae40387aaa31f13241e183da96ff13245bf47dd8ef61f74167518b80f201dc1915187823a0034101518582aa075a8c1c6230c6211c23cfc7f30f3d1e36041878ca2f71bec33b82110bd50c4e22e84670c7d0c2e18986b7061545e609f80f309aa04828bbc103010e0d140b85171a2b2218a8b7c1030d891efe04380aa8f3b1efc3ce516d85ee0764103516980fe02dc04f8acb0f1d02e603f80b8a2ab137c1fd51538d821acc188514f847607d28a2c23d03e544b601f912ca27b10542d080d7129944ce060839ea2630b84308512f8196032480b512b82a20caa890c0d7019a3d7a837c415081e41ba88cc033006e00d47cd481d90822072886cebf1c8617747695105898e043287ec77b108217e287dc30302960ca287bc1070059275e20d89d6a1e307640f550e5850207ca871c2b301be0b7286cc36306b22a6a868c03f007211ba866c3ef09b542f612a90bd2029432639a82e5215d43160a990eea18709541a650bd8d5e0d3a84ec2e5213942ee07180aea167042c855c7990f45428e33386e50e9942861c9825b22661adc1a84f518c863d423c5c78b0f3542761c5909b84b60d4282ec43308b11eb689b87aca0af1b4c38c50479a920d2280ac65d06d21d0a7fdc21106293f9637c838f0ea13a4617286c49ce313bc738487d9d2221f43a143998df219e41cc4fc985ce08527dfc251057d3ef6128863e9ea30f642e84f47886a19ac2404ecb868a1b1221fc43f0c7d3a6e1af815f1d353b16042802c907b057c41e4ec189e6133275ec6471c193ad610082a693cb19ac4f24eb18efa1e42756c07900ea1452753d1650a393a8e17083349d371a5419a4e95846e086243ec6230c5621f2748c6a70d5e1d44319834885170a2c31f4e47896a391a746c06f0a293a1e1aa8e8184960cda73cc67b0c7d39d604490ce8b9f15842e74e718bde1c62735c0e1057d398e1e283fa9cbf1b2425c84f31b6139662af88669cab08e41094e5187b61fcc02d4e4789e6135a302c6550dae1d022ebc6050bad36c61ec8db09c831b4c6e3842d0e3938f612083229c6f1dec3e482029c67135c8b088389c47096c1a44e1f9fca13547f44e1b8b4a167c81d4ce58c8633926d8c5391b62200a708c897224e200a706d0fd0e7538260908e058f421db2433c65b0e8114ce299843310cd38062e784cd104621326fec65b0aba1d0243dc49310f537e640a883a9beb196c3a14df1897214fc6f6c4330a31371e369871a9b8712dc6dec4350a3136c62668821107133961ec85ce99c7190439d4abb849e0cea4f2c24910b9275e1e283fe8ed31da43b648038866200a17cc5c105f11aa601886a893971cb48b44771870e1dc2308c7270c210b4e1698ce2937b170c4de499185d2272a499c4ad1265222e21990c2907b1cb441e4889809a438a12ec03904b9221e01c90d08baf170c2eb488381ae462a440c6e922a521f6398913c8917013c24547cf8c961f3a43dc663213521e622d8ce490ef1cc444543998e620e6243ac18b13c90ab639a82ac90c30624430486f80862aea436c5c113210abe02682ae90d71ca443748698de6275a433c72b228921160a590f690071cac88c411980720462000c41100010cde39683368b9f16fc2e7410b8066042a2efc5c10bbd07b601a81ec83d700d40f543db806e0f6a1eec03707b9028601880a0813b00c404e409f8062027a051c031014504860218120823f010c08f41238086048a08ec0430239043e019810e816b010405a40b9808202e205bc041016d02ee02080ba840b01141024207808a081a101c04504050446019811087bf00dc1ef4209808a0822086c03302190fd602383f487ef011c1fb43f3808e0fca2f0c5c10bc11f3644487cc8f5f22243d747fb90d61fea3e3c86b0f8d1ef643587bc8f1721ac3c5479390d61e4a3fcc86b10051fd643c87f88f8b21e43e247a590f21e923f0c7f50fc11f4e3fa87d28f63)) (q (ReplayFast.packedGroup 6 0x47ec75c84c914c1252631b85c30b920a4c8f78948a43747d432e82830c5a1a228fad20705a21bfc31686350b86171432e91f50c1a01dc215842706561a34141846f16be0efc90cce771cde114469c5217804202aa90ac5cd1bfd484e09a811e8ff71fec3d35211877e3a0a907c04700863702656ca650be2298a655c5c30b8a32b42f88caaa41b1acc35f85c50b8e13b4905c48507f9482690487030e0a39f2904ce830e0e3b4a903c76505a147f631685c30b8a1a1c34682d9085a18322cad1fd1c1e165470551fda3fa16842cd8ed0a3fb3b342cc8ec89ad747f46b552058b86172411f81f4a3ff169473b4e018c860f6470051e59bfe13247054be99b12168c6d34ab385b61a32168cbe923ca0b441b4865d156547ee2e185c707d147e6033807101ce03b44de4d6b9c0e167c705484190821dea6a6c5c50b8e137c1ff4ab38d6618b42e186ab23f2073c559871b0e321a1c344885323e6056421490c5050609fc16d8e131bd23624697875d02f6373c8f3917f0b9a37fc2308d6a956718b43058ab300ce0b6c4de80e70d192ace2e185c90c1607d430481cf0c5a18dc2e285c704ca2acc6f480351a9a342434682931bde1c5c01c84650156089c70583e7003202146ff872300f6356c2088217026201040658deb053e1f726a6c1cf05061a146978e070b3e382c38b8df3075243146a68d8902f606f46e74ab38fe62aca8fcc3530b8a47e42f786090c1647ec16d82d5142e47fc5138a15142248061708377120a093c42890a5066547fe35986ab115e22c4456872313c247fc38e51fd8b46169476451fb8b86172430581f50c1218b431b868d0526119490185850ac547e6359862d0d561c6c38c86870d1247cc0ac842905b622b28fbcacb013922b645788b100f522ae45588ad00f52fa65f48a28a3eb01c403a82d9048a075c6844be986d20b440e78be923d547ce16c82450d1147ae3ae8bba97d31acc316875123ce2d4c2e285c907360e740d8858703860c9410d8dcf1b5e37cc6f5815f05ee2fa28f3c6b30c5a06f43a851e58d5619743a04d0585ee36ba2cac5951c0d33ce01d91e499bb1acc36085c50b920c3c188839704291fce033806903ad13660a890ee87bf016c3f983de85a32e9c16884d892933a0c1dd8e649217385c2e68e6e9197383c73f83bb1cc1214e66e815500ce075a3b8ced502f2479a168c65d19e60b44429877105060dec72983bd078239b466e8dfa8ee3197431691f305a233cc35986c10b8a197446591eb1a0a27744b5890b12921b8c33082010ee147ae429807105b626f2682c8cb19e60b4442986370cba2acc68291eb06f637ec1df8e6ca3d7056403d82412411341642986b30b8a17243558c750e3a0914391821506f6341471a8a7f142608045184d0586f63412559c6b30d5633744f8871c90a7019c03481d710a5232e168865d05aa18b431b85c3052643e415d485391960dec42942d18c6e170c2e4865d156647ac1689204a3d72acc8f591f519e61d2c1b483530c5a18d42e285c70cba0e7c8fe81c50b0a162c18f91f707fe26f424780ed23f21c8a559d1eb23ea1aac32e87410e960da431686350b8a171c01c8ab3073e47f40e2858b07fe123c0738465015600643914ab3850647ac32e862d0c6e17142e4839701820af45598216a3d747d4355865d0e821d2c359862d0d7e18dc36085c50b8e0ff48fd91eb0b22070c0de84ed218a158c083920100720a0c0528c63223948068f586ab0cba1d0435991f50b8e158c2e183e923f60e5c31a86370b9211bc16881f513a21a1414951eba3f61aac32e87410aba480490382d18c6e19748f582d1241308f414952078b8618dc2e4920583ea0b541495201a3ea18b432e9204a3f717148fa85c707fa1aac32e87410e960da4359862d0d7e1cbc1cf81c3038a06f48fe91fb064213b42c8855d21de4804902c2830d1a480e07384b0a4031acc35f86c10d5624ac4948d58a3f70da43a581bd038a070c1cf91f519e61aac32e874106a61afc36085c523fe43bc28691fb020e160c2b1846523ee47e46a051f793b6232c48491f7138d47f61b4874b03860e7c35986c10b8a17248f591fca3ff1acc36085c50b9201d40ac91fd842a0c428fdc1bd038647d467986ab0cba1d041a986350d7e1b042e185c50b8e43bc083850d0b06158c1f4846f21a2029488e91f993ba233448589c923ef1b8c6d251f58cba18b48f9c9ef23e3182434349ef8d661aac21589ee82d305a40b2911ca3df08f40fa51ed878236428f5c6ab0d661c746e38071048627c4684cd09215337cc1de8dee9a130efc1e08e4a9a0b33746fd83c11ca60a0c69f8175030e37746c08d9a99e70da45a64cdda3c2461264fc1af1bdd30e616a868889b30da4359862d09b230f43a885c5187217242e3839b073a163c2c68bc304362bdc6098403184a08041f88e3a89b313645114c7187b20fc475544d9974e19748f5815f0d6618b42e285c90b8e1aac3a084d918e21d441cd839d0b0e163c2c68be704362c746778403040238ea638c4d90d66170c2e285c70d56341467985830b0a15742018c71215233141ec8eaa89b3171426c8d0919e6160c2c28cdd07e2327a26cc5c50b0e163c2c684d8a3d71acc31686bf0d821aac32e872f17561d440e181c5073606f40d8858f1b9e0efc6ec91eb02a201dc034806100de) (ReplayFast.packedGroup 6 0x49762ab855518b1496e32f90cf08d949660d2852c9c5703cc7155257a4ae2a0c29d8a60a4af150c29e8cc2a4ab450c41884fca2df1c245c84105820a45ba04fc07f013d494e03a807103ad027e063809ea4a3195c2ec524f83b2080a726c01b0026054c214807a90a7214c04f44fb810643ca086c10d1c9a13ea540c0e7150149360b981d0853316dc0ab8514851f0a3c3158298a49704848bcc7ab07ed1fee26483c322f21fec1ee52498a4e15928ebc64d216112668eb84f8864f0c9c24c5247884e0fa2922c42107fd490e2938568a483056438b842d0a2148fe07180aaa47b038c867523b81a6114404f52398102027a3f4c1350fd2047a855c24500f538ae09990ab1c5548de301864d0d1148d620f83fa860b021406d80aa85ff0c1417f86c4a44f03ec91352338026006c03d52318022006403d5155885212148aa4e51808e0f0c7284111848a1832045c13b02210226044808b0c7d48be214814d09c614328e9c23323a543ce23c80b686130c24879514f8066453a1fac3c30bba0fd2559c6531565359e06d90ce94870e6c1ce82128a97290c2a549c38c9a18ea2a5c9c31ace151c2a58c5694872f444e1495792ae48bc91885550aa2290a918d22f14be155c62b522f8a8614ec29f8a40a45b03d40bf84cb234148ae26a811e84eb03d4085426d84da185413a52298f92081a913c153022942e603990b883db087c0ec81eca15742ac08650bf81da42fa912c083016921864308ee102ee3baa000c65d0d5600043a15119a23206340bb8d2ca4370a4414b80e50155478e26a8dcc8147033c05145e18bc2478a8fcc63723f14866025804d22a5481e0648d76a3f30a5c6e88294a3eb362409f8e0aa3db04cc715c0f30239291e35986c1035a069c18a494992923ae42078ece8e4b291c3928e2aa3cf050c09d8da6a29f450c3cd810ca233376c0ba8d3c9bc7033c040809c9ba3170c2e4914e9b0b054c28a4d4d81b2032c6bb4d3f829e075a655c1af05852e0603a90ee950311940554a478456089470a4951806e00d47104949882e104c757487183b221c24a1c943031205dc6c349439b2e05cc6ed48c1819e035c6a5482da3ea2a023f9ca490be2291a3daccab195d1ebe01980371b3d178600c805f01550fae04280c285a3107c6a6400180020b44355865d0b521d0202ccdff02e6377a000c9430fe60b442c986ab0cba09943a08e5909b2481c37f800100b2369c0a183eb1b0e17844a88d288bc30a0c8f643eb875e06f46cd40999b4213546c2405980b204ec04c83eb030e05cc6a787bf1bc50fae13283eb1bc60f0472e82831292353a1f5c7bf1a9e033c0e883af0f6a3a9456581b9013a01fc6bd419b82e6043e07a885e81330264132819a8133170c2e383eb050604ec02c87bf021e13246e8882d0f32044404c419b8276170c2e383eb033613246a180cf030e0ebc74e89511bbe06e46b881d100fe47dc3da419b943a061c0b98d2d075e06f469f410f8782395a04cc3c11bad016631691f91565000635986ab0e321bfc90e84d90b86171c1f591190b8a382c6ff8d89099201640008b8080b3104409f84c909fe20c4416885f118622fc460805901e203d488e91431b9e021c0468d2f018e356a000c5c30b8e0fac6ff84110dfe13646c4813f099213fc41687f70f322b2c418921d22320d4c0008dcf01ea043a000c5c30b8e0fac6ff84c90a5e479c5c3815d0b86171c1f58dff1bd217bc31b8265013221443d7819b012e0a4c2f0845101a6000405045e18d0a381a04cc6610dc604fc20885e10bbe011410f918f2286031404c87bf1a5d481e3f992210cba0b4435587410c5a16ac343520580e201bc19551fd80ee01e419551e180ce4782854cd9b09923a7265cca671972057c60f4e77829e43ba70bcc5f18ba17c462d47f38fe6250e16886ab0cba16b43a047f385a2164c35985c30b8a17242e386ab0cba1fcc6f98e5907d639bc01b90a9240a385c684828304860b5434289431a72085473b92190e3a033c717840f09364314022821f1036365409d877c928739bc01b85c30b8a1724141824305aa1a1469c860d042a47f473b9219019e10147178e7d0936011410f8143128542a62e186ab05a239642e3865d07d61fcc359862d0b8a1724741871b0c761a1c34490a9095a09fc16c82d507fa242c10a8e731a22177471750a98c5a1aac34387410b6a48225d6c83309fd25460ba89488fe725443f982d10d661aac72c871b0b86171c1f587051a120efc13f8de91bfe17345d649518fe60efc7094949819e020404e885392a207423f9c7f305a2170c2e286ab0cba1d04429860d04863422429c6ab0d6616a438e47f38d663904213842d00ee43bc1df8e0b1b121c1c8f28b8285a3170c2e2865d05a21bfc903894910a6486c3f98df31c2642a4306842d0e0e382a854c9490cba0b44903885324361fcc709824321511fce37f85c30b8a1fcc8f081d700ee01d40a4860d19ba3a0c911c3191671486e903921b05a148469088ba4a43f108c8fd48539292197442982d10dfe488490f8e12a443170c2e282450c1a01dc195521f8dfe18b438191f321fe382a90ec5c30b9247ba4a4c2d1240e252490dc5c5174a170c908c5f1174547d62e185c514fe17c453e4949a43647d490382d10cba354c4a492110dfe0904895832b1b5601dc0ac81871da6)))) (q (q (q (ReplayFast.packedGroup 6 0xcea279c5870ec2194433786ff065a4a2484c8325244616342858b8b09e62d341ca887d0ea241f41b486b7075a0ebc830901f034a03a487a909b00ea0b72196c6cb0dfe0cb439692e7172e12dc2c692890a160c949118b8b09e61b7c73d92f125da2ce417088730fd6455c1278a1302be4baa978c39d252641f41b583ad05aa418284cc6ff19e2159492b8c3b0b1a0e542858cdb22c613cc2c78d07091632741f89098a5df057c4e552ed86ae288a975d2c515c54ba61b28a22a5cf2a0c1ab86cb0dfe15946789257096e057c19d8bf10b1a0e6c973850b19b62c8c279837921294b5e96b83508d1717ec3455131896e14ec89852b58ca2127495a4c8f8b1e323a973c4b70b1e163464e8cdb1b8613cc36f8e3307de0fc484f8d06a5cb1274946c43708dd42ce1b4928ca11303cc09990b286771cb4370837705c20cec960409181224222971c1931df51f4e3e9883ea5c314c46e14fbd8cba00047de52df807e00f42ed4db1896e36c2604cc090a8a14e46174c09981614c460441db83b60a4a095c12b097a041a8bdc5fb22f544c61ac837722614b7635982e5071a44a40b3896b02c644726a4c6fd1a914b6e6b3848ea5b3092416382708c230b843678610a5af09541b94611896a18421a6c3730699418e8179062a53b14ec94e52d582f63c6a969d0a91d4917a637885e8a5a310c442e46118dda1842967c15f257517b6026804f0bd94b3631e82928f8f080c3e387a6a2631b8489852bb896e4aea963c15d213940be963906a96032c0424a48538102033c0ba8852874b0e941dd902ea16742cc08e40fd81fa045a12cc2e704b1212e014802b10954b2e39682e1103e1bb43ec52c982be4b12963c3a720314b161bc824f066d4b0e8ac8880a5830ddc751480f901e4172411c35706f2093c84046a5899a208c352508182be420495fd165066d417629c905c87c700ac1f191cc9d830ba40164769a24e429428f861f066d0f5e25a8ec087ab0f5c1ea8768a57b021c0b852a787d211b2840c15f2101422608281708ffb41ec26c8fb6857308dc15c461b82e63fc219dc33b0fd6147c30d88728f031ff43c0433b8e5a20e441f887322b6187419d50818a724a9a7d4d0811f52422295dc4350a3d4ae6314863d052d4ade21a89caa56b10dc23850d78ca2435a959c0e505b909c604d864b04e14ac603a806f05b94abe7db8f3f030e40aa956c24105b94aae0c981952055420684484c7099642027d4cfa9098a3eaa954c4350a41426e1c9909a8ba31b441ec85d1254f12dc952c4330a3d486e90d8087052d174642685d0a547039405752658c4618c42354fef84820ca2212c42507d13f761b08aaa93e73fbc951818b13e50e2e1c5926487cb0f1c1f249f3a54605fc7ee49ab93e626ac0c5818f1dd94a8e7be81791f153fbe80c8fa702e63fba94fd29f17750fe602783f9005919de07392628423084433b4ffb8df63fea844d0891f5a132484152a18aa614f4636529f86322d0a94ec4b70a3d0f3e1e784c2a39b176c8e681f08bc745642f15075a0ea3e9c2649070a2530b941c68350995f1b6c3728cae9117096c89446218866188442e915b1076222a94dc08701594a66329868ca52f1d843ab8cce977f2efc1bd837717b52efe611837f177d096612c820d03c54a565338c5f01362b0a949c64f0c5e1a9c3a152918be22412947c67304a20b5432982bb21f20a42946c2552379497e12886530c7d49363948669049e0e1c42e87ed10760cec351851ea2a3197412a9150904b12b441251a98c1246a2823c735208d0f6e20883da821b04fc0864e51880e394289ec1432279352639a8d48879b013c1e647e981ee1fa23fdc40b0ff548be09a924c9d37150c74d4db18da236c24dec6251379048609c81208933012c24c4275827a09d2233c46508cd13ee06684faa1e7033487943f588260fd2915c1392455178601c85e0a3e7194c8f95169818e45a2896c2452259463e205918ea34704e48d1519b844a466a0f5c22903d5179e21085e6a3f310f492f51e18b5e48ba878c21f21e1476631291e087c310e41f051b98c4a47e26f1c1751bc522063318880a35b19348dc50bd86d242f205cc0c70171439611d90e4a25f0334897512181b24482437c13310dd21b6371886c855f08d41574119829e046243bc6f910ed359e0428d66883708cc8d64113829e044a1f5c41b23b1036e06d83ea9cc710948fd46278836398a00ec62700394a2e0af851ca51319bc943c6f907361d42942d16506714a0e85a874ca2eb09048ba525187ca49441f45281882a03643b6527f81ce02ba090c4d501ee048293ec04302721df293dc07900e619cc16e52798daa17622f3c5e707f9441607a813f02fe441293bc0e524c549d607581d6a4e7039c23287bea17f16ec85f5271803e0fa252fd25714ea297c2a38a78a17f03ac4f84093848642fa048c093012218fa937c671086e194431f49698c8e10cc29f8456893305244b443db89320f6a936c679073a1d42935c6d31cb149a635686b50e390b0620e83fc85730b0431982b8991f15f42c68c8e88cf1ccc23380871ae6022292dd25b08d5499e88e8d63078a1b14175802ca4cb0b9471140ff829e045408980ff0a59498e04390cea4af495c29885370a6a29a2930ca75196a1554678525f814a095e12b8094a4bb497453085511489) (ReplayFast.packedGroup 6 0x21ce339885d85aa4c52385c5ad0a5915462a88a670aae317a2ecc09b1e91133e4c3853b1c19115e2198539096e190c1ec87290b7e17644018db1107620e42b0880d10ba2084672845908ae1984267822b082e034c09f870a90e31ef43f247d98e520b843ec910290d713c467445518aa21554525482f8aa23394417873a90c74b0c41d48498ce6435a420c68d08561832407c65120c1202e29d8a769013138c28547c5a50621aa3d8c6d50f611ece301868e8f6319bc37785ce8e1721042fb45d9900621347a845d1883e0ffa2e7c64d0c0648dc5f185d70d0e457c38d44cd885642aa23dc5432645009e011802702e1108e060848e855308d40f082a904250fae10f887087ab1e943e2918685c701fc05a42999cf6342c3ab8d0c84e7193c136c6d30e810936141927683cf032491787b3244906765c380ad84e617bc2e78299263a2d5c516836915560d4c36582f10dfe0c9418c86e10eca0cb4327819d16ce192c04d81e70e7a156c5d084b703d22ec42fd8bb7049a41741e985db239a07948e98023004e02b408b8f211dd208042648ae90e163cd4339887f23221f44162826c849b1704395880b1012444c4399137120a0b7c431932115d107a667283d9101d079e2e7819d26222d9c1398605176246c41ec9082833b173c3278765065a09cc2f78299263a2d5c5168369155624e449a83530d960bc437f832506321b842af84a90c0a2ec48d9918325ea16fc32280971ace2ddc2b88ba10e5612dc29e843520a2421c7b681e903ce033423d84791b86421441d8839107e0fac42e884910e61ec4841824d033a0b8c1ea42738b9e0a6498e8b57145a0da41a982f10dfe0c9418c8765065a193c139852f262214f497b87410952460c5d086ad0d1e49dc85642738eca0cb45168aab04e6422c2af8b6701363cdc93f92a30d1d09ce3278765065a28b455586cb0e06108c36b85d92162181472c81e507a6156c5b382731742208425b84cc884728b45558bb10be22edc33686871b3249fc5b3842301360f6479942738136192c13942998532173e3b08bbc85334c745ab932508960bc437f8325063228b414c82df0eca0cb42e78aab25360d847984299a64a28b498e8b5705e21bfc19283190dc20a641b08aab2626173e12a865d08964c4486090bd0e8e2ec40ae921b0ab6190c0f285d117410a662259311145a41ec7348299065a156c8608ba1176212dc2e742998dfe164c27b81cf20f2406c4f8807305314c9e21b849d08d54c965b38d8b26254a6e056929b04c20d3a73cc65111161b048b390608637096c73c419d8dc20c6c3858143027e0672991c4b91b794c860ae888aa63f01dc0eb4de382be14dc8ed46b18d62378a798c09b1e614c763ad833b170d4c563289314a29f03cc8a74e7b8eca39ea830c73520c14b661b092d8a557061c95543e38cae0f8a86bc73321ad1a2e326868a9ea31b447a852e58ca24b927dec72f1f794b7631b92dc99cb1b44672515186d24542896c0492259077e0ef91eea4cf013c933531b8ca21a2217ec2e105fa25ba841c6ff05e20c641929082a63315f419645cf8d96173a98bc4290961173e2df86a507b2190c2e75183895211c423691830872491c6cc433b867615f4989433b86761d6c5d0857126250cee989857d0eb60cec516531589521a3230ec839107e21cc8ad861d06714c4e3b2832ca62328b42a98b66a5bf12dc25a8cd48cab195496f530f80de12c2746c0731d190cce1278332a61b0d5c1ac8a929d470d5c751425384a6084a985c35714554c2627a8cb0995706c465553078bde30e6329867318714b46338848e8d1719b4345443f8ce210fa323c64725a14c162df86430e5a19a4127885ca5fb1cbc97e4e119c221d3292fd25f25d9227e128867305aa0aea30bd15b113e1fbc3b984b90e9a185c2904ea382be3a8a981c64f12254a960af88638a824a922e7c8630e06173a89fc671227d4b3e29e92cea603094415e52ff89521a3a352c5bf07b21a9297ac43725e94bf633d8fbc8fd7006c03081148fbf012c02481c685fb08043f587df05f94bee25b84b519a544fe24e913ea5f310ac25852f78a5e181291fc087247d4bd6338849d25b60fac23552f38c9e1d1a978c0b105854bb6333874c8c271cec309929ca5d718cc14a447f892211fa947c38b239e0852760c2e71d81488e93f92a30d1941f652283d914f93ea601f803b1f513ad612482c71d69224e2a98a8290ef224c3e5432d8eb60cb2279c1731f690cb65d585870eb62eac9478b970a724bac19684f30dfe158c302866f10ee193c2118325244641f484152eb8ec22ea2947c4f316bd0cb63ad832ca0fb0f645d1432d865a2eaa604c397251d0cb683e832d09e6302c6178c090d9646ec61b85630c090cb683e8737065946ee32183d9086619bc32788031076158440691bb19c9108e8d883ed08461a1a8ddc5ef237541f673d92890ec22fc46788c3b067641f2973d099169944c61b28357187541f65188a83147241f453a433b86ae1b2c25b815f067541f636591309f7741f426c8fba8df71bec1d152db893a4b6c95a509b8cd2426a279c4f30eb62eaa92fd0b51b7945968b28520a2730e0457b509b8cce2c1a84cc3591751418633991389cf71d6c3b08d0e814301fc06380a090fb19cc92f416f86f60de4592416d82de05b488e433b8a7a)) (q (ReplayFast.packedGroup 6 0x2582420ca91046612b468c8265255a347c42082c71a41210631685c30c4a171473282451081348659787611659347e1198265255a2ba411984ad0c4a0b1c49d85cb1cc9346611986370c4a4b7401e806911ea0a4c02e914c95232a4496e881311e92a4613283730715172e19091a881c30384346430d9a5e37bc1348de886131d845484233861208cc684423f9ba6375c1348d2c84670c241198a2d177a0d9411f8df6846708cc35986c106e60a0c85585cb0619259e4b38d8898f710b41ae43098b8a172463d90af1a3208d410a82d506120dc40cf909c861331ec68c85c50b9208d410a82d5215e0c2431b91bd177a436473383a91d09346663d90af0d661b040d4830c994701cc038835c98f7486435986c1194641e4312862d0d121a3421586b30b8617143558c7b0472055c38e860c9947486435986c1061e0c340a48c7b8c5a170c31285c50d1a1a2421580eb047246a43064a078c5a189434642339ba208ca11fc3bf1ccd08ce119862d0c4a1e1c11f9056846708cc35986ab0e3600f490c86b30c5a170c31285c90d5618243058e2315661a3403d89e1215d08ce6388233140d31c635986ab0e39281e35986ab0e361a1468444ad8d661aac2f784ad0e36281a119c03d0852486435986c101d6055c03d8233210513962e285c709ca0ffa504ce150b9a38e2503c5c50b863c823c3c62d0c4a1a22256c5ef0c5a18943448a0904821e1c2f786b30c5a1afc2e186250b8a171c3438d19140e3f6c14c901b1a3a128c41284ad1b320ff4651815902960f9c63d84ed252e31c46754d199412170c2e28fdb1a2d281e4ff85f1140d28263c385ef0c4a279c02e8a0893cf18b431289e70d0e16bc63a4a098bde27be31686250d0e27bc07687228f0f17bc359862d0b8618942e286ab1a32282c5048d1f0be234843438689135e1c6c4f780ed0f0d42be35986c10b8a172418782af22a542b690a8de8a15718dc312829305aa0b646b750919b22132472b4871863a21c48784e478b8a171c723508f8b86172413f908b847607ca841c30d20f306a41884e299c52173475b46b19bfe350c6ef80cf02761ac25d7cbaf174d41a63ad8ba688ff19cc23f505d8b86171c7098717248e479282bc68d20a310ac1ae4fdb9fb61d8468f4fdb8be21d8468c4f2197762ec42f88bb69cf7140482b4d498c5618cc344420f8b1a083c2bb8cbb99761d6c3ae8ba699772eec3b28baf865a331214cc2990eba39ec3b18d2094bf09840b3912892d703a495647d5885245f225dc41d00f50fe6790925714be152465d425f865a2e9a107c38d07f2083c85987570eba15dc5d4420f871a2ebc885823704be0834297864f20b908367ed82e50dfa0e344b5825f0da6352496e8735175e15dc2c183f9219244a425d8167097a00b4106820f04e6158c93784b30eba41423e6c7cd0fa941465b78ae3174a2e5c1c090478dc6497a12fc3731fb61bf4172838d12d6442c096850f220e411c12f86ad0e2a13b21fcc58d170e0e34828858d07f242cc5de505da0d241741c55069a02a4a3c82ec26d06e50fe65d7838d23a63f6c172857720a2163496e86fd12d6160c39a8bbd17422eac55586d31a92432489484bb097a193c1fc8167005a1d045d8820d0ac641749378b76a0bb1cac21a92e11076241457443f98c06445a1a5d2d70695097e0b181671fb62ebc1c6910b046e0d1c12f83f9251d416e38a84e0a0a315dc2c687631755406e3b08a049fb716342bb8fd891d71d744754fd9926e3d6e3ae892899d30cb44d24975940a1d845044965875e41a24b0c6cf105d257676090ae92b31824305807a927b22045a848b98ce2013c0248437228d15b645c89750ada018403288ff8b1a143245cc56d0eba25922b6c5a911fe24f44b0856d00c20194288895d04e625c42aa88b8927b23fc4ae853d1171219e369886691ff23fc2bd895891ff16a42d7804f009a13bc7ad857d0aee15c44ba895f12c21b9425c8dbd24be20e48b084d707e22d44674847920b60bec152893d213e23fa674c049075e33a27adc04f0092012c7ec8fdb08f23d6a241c6710c52120c34345e98bfa17a223fc65305aa367434680b108fd214625c885110ae449c41493230b2e135a7b8c1590a1917661ec85d890b31bf417386c48fc302ac057865301111dd633582e106ee1bb410086eb10a2216485287750fc225bc88a91108d4b1b442a286a49d030d6c7404f5183f64bc27a4d20523093cde8488fb70992424a153c665054d185e37286169bf310d49918df909013cd60c38f389e6712e495442d385a612c23ebc41d07fd1bae3748f328d2f10c4982889a85fb1bac17e435d8b8a170c306424b86ba192412587ef111e150c0af873b0d2e0ce229fc6430d9a14fc39d47838b7e190c2188782854f0e0c4b782010fae0a9a711c23f03e51eb6175825f06a1147604480a8898310cc26043c78c9a473c8308e23078e1abc8e644c18a8214743d684c09e67198c8874abb810e00b23f8c66907021d3234dc6a30d360e1c3f88aba947b4c3451e836518913cc67da84cb211d0fae02283ea9e43153c52f4e69872a18ba723c42107f924162df89049a1b1944254843b0ab211aa685c6870d1203b42584ce99eca16c47b84a778dbe391a4f2c5f110d9261e1659142927315142a48a4c926b13dc19649058c8a279243fc4312609) (ReplayFast.packedGroup 6 0x79e0f382330c5a189434482410ecd20be4aa89ff040224623b3c6b30d56274419244d3a3ca36221f3d0ad1c250be60b1816722390b5e368882e857b424472e41ff88de15a20f3c9650b26393c38b86ff0b8a08cc2e48245042e17bc15e868503ce08cc359862d0c6a1afc2e185c50096012402788a712aa27d44ff848f09da267c4e283f11a463aec71d8d751d7e370420a81ff019a134c93e82f911421b343b341e7857a1a14727860912ca1c5c2e282330b92091410b86b30d56079c7218e3f05ae1aec6f589870b261bfc2e185c71b1e491c71c84c90336220c6ea83b908a238c41268d3485af38fc31a8625007e00e486889891c72114469a41e7846609140f382c982aa0c8a0f3c2d7179a170c2e482bd05920b5471181e70b8a08cc12282170c5a18dc16189e71c9e17bc5c383af07cd279e02282bd0d0a393c4b285930e2e1bfc2e185c71b3638747528ea1006604fc10f841513ce37ec06b924700b642a45d649e79c9e1c5c75282bd0c12091435986ab225a1aec85489b083cf0b2411981e70b8a172412282170c5a18dc65541e7848a08cc0f380690645079e2e385c31c9e25945e68717057a1a142de924705920acc2e482d50b8a08cc122821701c21acc31286ab12b227844f3836b0e862ef454881e71bed279e35986350d7e1b0435c86250d56279c2378d590a4e0d043a1856893cf18dc36086ab24ee0d3c1b98e592545079e2c98391037a0dac6b68d971b76079c6ed42c9979a0af472786090e2e09142f786b30b86171c35589170d76491c58a83e7075e4b4c0e182c92566279a5e6c2450466261e0a8832285af091411982d712a701bc19142d78b8a08cc14d82bd1c9e182412286b30c4a1aac87482dd000246a402e89e102aa0b24665820117b50b2638b85ef0b86171c1f3924705920b5a1f3d05d1b110b261d783b907ce3a941648e9287cf42a426489e70506365a16bcdff1d660ebc1dc90a91d120b2614189e6857b393c30489650b261c5c37f85c50466172412282170c5a170c31285c70d1a4c5448984af07ce391c15e82d721d20b245f98c6304022fe44a98bdb130e2f32631c5c30b8e393c30489650c5a4c541f382450c4a1a3425785c50466172410b87171226391c15e82d71a2a27f4665898718ed2fce2e185c71c9e18244b2862d262a0f9c12286250d1a12bc2e282330b92085c38b89131c8e0af416b8b29122e2c0c58a898792b20f640aa8e5709ff0f046ff42c98f5e390c7168e391c76363c2088047027e132458a84ff0592261c41842d784661714025895513fe24649068201138a390c6da84d51c750af612282330646171c727860912ca18b435f82450c4a1a34257863718c643a42e282330b92085c15d82bd0d661b04355806913c206e405f90f681c318b431b862505ae038415e49659756259472787170b8a08cc2e48245042e339c316863705761a145f94ce792ca171411985c9048a085c316863719ce1a140e282bc99cf393c38b8d6b140e2ff6074918497e732ac6b54b2b9bde168c72e496597e6399448c8b15164a245c2e28b2b0b862ca44b285c7248e393c38b901b248a2c6c2788eb31d7e0f641f88b0319ce2c2a5f9c9650b8e170c9238e4f0e2e08cc2e28bf917e625544a98bfd17b6406c9228be509e23acc75f83d907e22f345e98ce78c1212746738d6a9ccb259472787170b8a08cc2e48245042e2eac732905784022eda80dc717036235ac21581c3241939960d88e6499cf091435986ab0d76281a4b2ce4f0e2e171411985c9048a085c2f786b30d560c8c03b89e102aa05445d58d6b17d21a149068e652036339c58a89651635406e727871717d217bc1198bdb17ca259682e84f107822592673c5c50402332c673837d09e23a92732ce430b4637aa727c5c50b860914119860d00ee0ca2119c2330c4a0004355874306d624dc96e4e1581ca375e91890ce847f0c3411f83c11cae39746c885a3033523de47a88f712b1374e2168cdc92cf259c6c3c18702ea361a68fc62d0c4a1a243468d091a3309148284cdd84860d7256cc62d0c4a487c8fd84270d0d1f9e312862d0d0d172e2e185c9211505268c281d7029201d466e44539a86114c757423384662ef2256c0e5140d08ce3f384ad0b9608cc3c380e505060934956909d06e112b62568e9910830d9451647e78b9600e496e836f0466172c91086090fce039468f47e7846648742e580390c5a18dc31282910d1a2a440738e4f0e462b641638c631231172e42085cb0fcd2ae669e8e8908a23a3a548c35906c62ae24f3c6b30d7e1b0435c86ab038a06f46ac482f8c8220ba3f3c233095a18dc312921d24421f9c1b68d191779172e4208233095a189490e831f1522279c132836d177a0d8c2e58e9893cf12b41198841243a0c7c54886370c4a2b641498d1f13ce282c4f74d1f846618942e5c93b0b95279e42082330c4a18dc90e84ad063e2a4456c829313ce27be312805d13dd2b6611984ad0c4a23dc1b68ad90b96346686c8e98952318b431b862515223464149836d15b24364727868d078203ac6fb4d1985b62aaa548c0c500e61bfc35986c10d721714355826506da2ef41b18e991c3234f438b803504d23a4c727876301d2037c07682d71bee35b47478d6f0286010420a8e31043e495489e84d108f20f3474548419082019c96e49618c8a))) (q (q (ReplayFast.packedGroup 6 0x11401985c30b8a12643bc8405059a044475c449982760ec60d48dfe8653019c0388073058a281c24c84fe825f0c0c74e8e39025e395c14f85f4863b10544a48eb30e2e0442181c12f05e70eb472b412f8482052c1038e39008a216c0198329025e3abc16b82f31d6604fc20a80970ef10bce37f82d10e2e3aac75c89490bba08942fb412f829609041948685231603b463a923309c604ba16bc0d7019a37fc0d38d70840f38e410383031d3a0bc43e18097243a38840ec91a5038235c204bc5c30b92087c11082251c42395c75c908f21ca025c6a1420785e21e8c103426b848217142e4821704130c1c1788207a3da36fa0f6c045008638e41838dbe812f3a2404b86250d561d0c1dc8dff02aa03a490e914d2372388413588df2351001600281ed05e20bdc1038dbe83db26cc0f642078352069c74e82d71ae107b618b81fb0d661b0435581ed0e36420c75c862d0c4a17142e38bfb0bba3aac343841d07fe0ff431d8589174e080e3ae805c83db090c35986ab03da01dc03480610d760d720f6c3170c5a18d40f682030d0a012402792191d5e35c424789d51d5507b618b81ed13ce38840ec8951044610ac210842d1d5e3aac759859f040e03340d78d70840f01143bd9255129a1f241f882068407090c07486b30c4a1aac1ae871d2352211c3a041ed84861acc2e285c70d5610141ae871d0d0a055c75784091d56491428090f4800b088c02285c30b9207b401d84e505e626cc3d783bf1bfe03a40a7820907620c746df87e30fca1e843e08203000a07648a18e21047643946a180c71ae2012404687d500f6377c759841d02423aaa104c1ed028e012c17987af136600ec11180e907620c7404987e31d721f04101820903b217747108eab047612ea3d7c131028205146ff8eb30b6243d22f9c0451c4225440ec8e3685e713940f6803b0446011431a86370b86172417b82f31b7e3a7402580f9223a2a440df81b5012a37fc6b88ddf21ca05043b6922512a23ac2272c1ed062e07ec35985c30b8a1aac4d984e51b7e454c17b87af1d721c6c5fb85f317f51ebe18b84050d661aac66e871d0d0a3abc20482d11d551396202803b0d661aac0258147059a3ae466e80930e3a139475784091d551db606485f5837e35c20f6c1ed077e37fa166c40512ca10342728eaa83db37445488d9f027a1ebc11181fb008a38840ec82030f861f043dd87e303da0c741668a0b0eda17d475c43b18446374471081d904061f043f18951008a2c0c6cf813d063a0b3437f83b10ed92c0e6e88e210446076410187c10fc635e46df8137063a26ce4d98a0b8dfe337421687071d650ec62028cdd12910b3611183b11c4207641df82cd1bfe1f044208a0b04050b363dc82cd0fc6014c11183bf1bfe0c74548c2f714170bcc6df81a91d3927fe13290f093fb0d441b542cd859a0ec64f38e57019603441d88d711a863a241448d6693cf423c1da8e88859b38848788265059a395c4f38eaf01a6350c4fa80cd1ae127d604291d093cf1a144d9c7051d71262e04280a892eb04ec0854961a11e172c7448265031a027247bc3cd1d55210611182f704050d061bf8aea85af17142e4829b054a086c71c4233819203546b241e78472414202ec2d700ba08cc1bb81e684670d0449b899a83cf01741d482d700ba0dd40f382330c5a18dc1be83af075a2bf46f98e4b138a0b0c71781a70f0f0bec6dc434185ae01741be8ae885af08cc5a1405d846601745a1419d8ec22ffa070c62d0c4a1a3407591a880bb1e1c420819d00ba279c16a837080bb06741a080e105320174597876316490176312805d133503860ce87870466271442083530682079c35985c30b8e1aac4ba871b0e3a1a1412186090a12491c47b82d7165203848bf48f78c6a18948e5846f246202a216bc6b30d56079c38d85ef11ee2cbc58182d7162923de0f386b30d561c74284871b048617bc312805d0466271407082d5110a23dc50589b312c2262a4bac19d068227d44ba89fd13362cb24fec1e70b8617147ed83191d0527d60ce83411a421e1c66e806d133527162e285c9046a085a4cdc99b009a27121d9c3b31be527163168637072246044cdc2f90d82222a3c3c6370c5a279c4cd8233138a1e1a046c03b0b92171c04680fb0059279e1a08ae8833b279c1a08ae9126e24ec0f382330d661aac0ce8bbb1c82371c38e89c50c160384442807b1756055c6848df30d0a47fa4f3c1e713ce0c645dd86b30c4a1aac3a0871d077a0efc7298dfb02ae211a4f3c34113ce2104000836a938b17142e48239042d210642089c51d09279e1c88ae8938b27146dd81e71cce06a41df8df6938b079c73382330d66170c2e285c90d560bdc718821704723a6438d8f20908321040008fdd145921064208bbc933f36d46e685dd1b8120be6ea8dad05ee37621d9cd051bd50d062e285c904660a6c10d8341073e415c71a4341933e1b0431b834105360d442e285c90466086c0f38e2f03620efc6f543418b8a1724119829b0436079c4178e2f1c6a0d040d18e31076637aa417c29b04661714417820113fa0be24cfc5c520ad261e7018deb0bba384a4b2c41308323aca0f6ce2103da38e24aac5c50b924752453c8a714d62a4c2a38a84914f229c66285551a1d229e2a7854919a122861fe8eaa9107389c2648d8c8ecf350c6a784c91a51) (ReplayFast.packedGroup 6 0x16f4051405b8006189431a846b1d6e00146cf86ab01fe1d044ab40038146000c2d68dfe8007028c0028d9f0b8a171c02d8ddf244e3acc0018405082a102c7578eab09460ff2001c0a3000616ac7574003800a367c02d8ddf244e068c24880051b3e06d46b880c91d6618b431281b71b7e025c0028d9f036a35c406e882b02461e84001811e81bb00146cf80dd1b0239ba091c0410b8a1724415883119f61e848a18123023e08741788007042e02d40fe8e3880b7068c05185ab0b523abc759841501ae016c06e8e6f000a13646cf40dd9d663abc20a80a30b2600146cf862d0c4a1c1c27e8d791b7e025e181868680b7025c4158cfb106604bc90e8e2112a2016c10e821f044e38e472b8d6f05620a6c06e41a3800a068c6cf43b18d661afc025804f09d90ca60248ec4840f00146cf8191031e3a246a1824d1b02395c1dd8e6e814700146cf82071bfe053c87a8e5709b2028a18ec6350d7e4962181c5c50b8e134426a92451d550bce232856a85c7054c214851285af10a46c240f981f24472167cbd115510b362e185c50fe509ae0a792748413119493f4207800a367c26c809683db15342a78c6a83a318948ef41b5809202320d9ceab035317142e387d6834704d46bc8dbe81eb13e449a84fc817317242e380391575027611a82b11add01660518e56800b001404e8dfe800b0164737813d0172001471c89c5035642ba05cce5700b2028e1de8e6e813b016404bc3bf1cdd016604b8e5709fe069402c409780b2025c05c80590146061c0c58d4324e63ada04bc0a300b2025c3cc809d1a8600e404380f51bfe04ec08580f101e644740258dbe81eb189412686ab24e61d24342824102aa453419188b113dd027602c809d017306946ff409d8172025c56580f51ae201fc04e8265014603b412085cb1c420b7414d86851d7208ac0978799006604ec08580f31b7e0b343be879105c503d602c80970f3206846ff813b021603cc0d98dbe8173016406780c71bfe06846b84059812e377c02c8d4302f603d40518799021604fc0998eb323c236fa02ccddf01720162097c04503da255471c40b98146039c04b8799230a16ec2dc8eb3220a3ada02ccddf01ea025c3cc8dff00b225d2051c0a31cae02e427f40dda44a35c205cc0dd0146395c05c8e3903623a7414e862d0c6e0aec0aa86350c4a075c2d68eb708d628440bf81951bbe1efc6a140dd8146395c05c8e39012e1eec0da8acb01c603746a18d71025e01fc04e817b034a377a097c5c30b92099413491451c41028e04b87bb017238e40da812f159600cc0518d71040e350c03f81d11bfe055410481a3013e027422982651d6e172c4b58e210536087c87a81a90b6e0b8c6df8eb324fa1e420d1c17b0346377a104c1d11bfe03a40aa80a31ae2081c6a1807f012e1eec05c8e39036a2b2c3168637058625ac132809d032a075c2d68eb683a3028c6b882071a8601fc04b87bb017238e40da8045025e3abc5658033027625840c38e21013e087c3be87b70f2202dc24981d0840f028c6b88241012e1eec05c8e39036a011409780330c5a18dc2e185c90d5643940728e21043e081c141824d05ba377c14d82c3010608246ff813b0efa1e4405a420982aa075c85d83911cb20dc2103c5c90b86439471080a3048202e471c80970f761e6431686371d1243c413291d1010e377c07a817d021604ec0998dff1b7e25ac42282c28147025c3cc8049040e37fc09d80a30072021488e80f113163a240c4810a814700cc05c8e39012e1eec0da921d1c42087c0978045040e37fc09d8acb0c6a18946a1846f0412099400086b10146114c9218eb68413388410f80df04820b74871829b1d3a17cc17882fb1b7e052c7f788fb06fe0172103c0b902aa09045238322836b3abc2e185c901b203340698e571ae2350c87289f513fe388205cc12f1d5e08dc6b780b901b2033472b82b11ae104be202812e817302e44aa83071b7e04cc1808e9d03da00cc8a187a704d60bca05cc2371ade0a6c2e185c901721e9c3c981b51cae0ac46b882e30176350c23b847921ca3aac7108e4704563ae20dac5c3044e43e471040978f46025c05cc20912a9025e0198e39008a081c05c8dbf0266025c0da8779059e0c0c75742cf817236fc07982cf0f4610a420e82d71d650c0e06c80d71cae37fc164c24105910b3e05c8dbf0f4603cc35986c10d72171435582cf1d6648341e682d7a4563aaa167ce39017236fc04b87a3036a216c35986c10d7217143558159047e3ae443784d1079a3aac2d785dd0a261bfc2fb41b58b8a171c202812f036a08fc75c840d24163aaa11fc2450e2e41420dac4050d661b0435c85c50d563acc205920d11ed04be2e185c5063a3aba05cc3031d3a02e46a182cf0be902e63c783031d3a04bc0da8e57047e101403680b90296081c7f7804b1c7201143e180330b8617248728e2103b2087c10289591d721774755841f083a3acc757813f05ae1de2167c78f025e031c171423f817209040a5804b00f606a40df80391bfe35c46a1876d05c502e62e285c700e6037c07680e51ae23abc6a180b908ee11e445041b586063a740da80d5076106d671c8221025e0c0c74e80450fb604240198329097606d424c8778836b1bfc162814b009610141668eb9048a1c5c03d81a9036a00f401c823f059d12ee1818e9d1c72)) (q (ReplayFast.packedGroup 6 0x75a080c0851a5e04040d78d24820334ac0428d2f018a03340658d4b1a6e16cc08081d70d0a354c35986ab00ee05540ab920d1a721c7c8b78d4e820303346a580cb1a6e021469785b309aa47246a7408580ae000c06780c9021202144608d250d0a02746a98d3502c2351c1e185dd020234ac0dd8d2d01ee042c08e83f70f56484a08ec1611a8e134426a8d4f0b5e10a48d5410b810a033c0808d2b00ae23040648d250212027469a86851aa605846a385dd0216000c1e18049018a1714694811d09aa353c21491751a7242bc17b8b3c823b45e4437410b8006170c2e2803d13d217346994101810a033c06481c11a49021608480d702020ac44c5809d1d1e38fc042811d021606fc1d08ea0823b17242e190e51c4a43c413292768217035c0808dc502120ac404e8e3f13163a3c35986370d8237841a78177038a3a8418a82fb065e28ba042c0d702020424158809d1c7e012401c8085223a03c44c58053018a18dc36087b90f7a1e6c0858dc5233204741788ea1056606e4061858f069e44ca085c039000a03e44a1810b1b45047602982fb233104062e481090b86439406480030d6617143558685023a360c6af85cd046635d40a381cd1af60c9c02689c5055e0bc40e481010e3e35a417a870919420fc40968ce0839335ec6ba81c90006355c3fd8d5519e6071a193c0c9023a07346bd82331aea000c08486851b0617242e190e51abe173435985c50d5635842ee83270e323442193c6850e06360a17acd7b1b061acc2e185c50d561c7c6b482ad8e1234420e6c0c9023a08cc6ba800302121a146c185c90b8643946af85cd007203142e2842923c2355c1568d610bba27ac8ba90af1ad20bdc5fa41478192047411981090b92170c8728d5f007207348f08039023a172408485c321ca03246af8233039a012c23b8d7500061a146c185cd00ae03146bd84a105ea358411a807b028e2dfc6aa42f580060f0c2e683f510021fdc1ee84c91af235520e6c477019235d400181090d0a360c2e686b30d7e170c6ab82f50852127c6bd84ed09aa335c0e68a6e85eb03246ab8003078604243428d830b9a015c06285c30b8a0bd46bd920d09aa0fcc66f89bb100217743fb8d6107ba271411a84c9215e01ec0a88d5485eb03246ab80030b9a042402a80c50b8617141568d6107ea177440289eb0f9245d48b68d68855b01344e29175215d08ce24282c082c3121c160411d8376012401c8085223a042404e86850b92170c8728051018a1b0408e848901860a6c15682330582070407880030c6a1afc2e28dad1b6636d46e0899f150207641e1919b16a214b40b087c2858317142e382c08467042408e8685038237320b0c003006e170c2e281d90b9a1dac0b08cf4823b0214062811d0912030a10ac3c307e504760848085009200e488e86bf0d82046c08382b3042a03c4084809d0092014c0629213023a13440d4823305f60bdc74f8e6d245609040a887d51d4908ce0788e351c760bd49158e2f1c860904726421582120acc14d80850152012404e85c90b86439402a87a90f9208541198e35074238c2119c5c90b86439401c8055018a0bec17b8e1d1cda0764120868502a2081403d8ea9083a177474f42158f9208541d08e1d249e38d210ace31249e38620e5c7c70239042606a80d704660c9c72d808502122a04730410981aa08cc06b8e5b0912035406b8e5b000604242628e5d0852132c6c88153064e08cc0628039010a18b431b80c3038a394c15d8215074e392a084c0d504660c9c25181cb009200e4042911d021207147294109874e392c08484d91b21042608d86bf0d820424715810706ee058c51a44a3838236da24cc2d11d8d1256067808b0f1605d491c4301860e040490742158c5a18dc2e285c9046e085410b90db060203b4735445394c6202c544440d94ba29941f88a4e881737940b98da8880b3b440c58da681f3012c07c432781aa033c69b4307808e011471d430381ba3b0a15bc1411cf9087610e8d6f0e490ac606b9206840f1acc36085c50b92085410b82b7061d07f676991e31d8d07de71787871cd9068631b85c30c4a17240fb81a1052906ce03081d6834f37ec6f4809d1bd603c46c486b30d7e18dc3608daf020e0c5417d824d233237dc1a487970f7243c4085835b1661068e12290e8834317242e38049010a00b435f86c1034e0684083412f83621d42091c133229d0406183895481bb3b4426a8dca81471ce46fb400395b2000a04bc4950f1a205a046c08d192a150c64e408d8a9e14dc64b405b80b631442a18c4e80b715042ab8c9680b318b43128cdd0d19001602581010171000e0028d9f00b6377c07d805900063adc05186350c4a16c42d78dff08d6081c2f0808c80b7016c6b880590146164c2d885af05a237fc7578eab0192102427d8479064d02366a1805b1ae201640018eb7014616bc1688eaf08a63aac23c916880b701640018eb70146164c0028d9f009202346ef805b038236fc2d88dff026a025c6a1845310a5025e02d8625000618d4235830480b701642d780a280b3000c75b80051b3e025c01080fb1bbe016c0c181851a863a2426c80a900b1016e75980051b3e35e46df805b0246025c07d8ddf0042028c06e85b31bfd048e26884d50365037605185930fd203140678d43095202aa04bc005022e367a02dc00300b6) (ReplayFast.packedGroup 6 0x34028809924fe119422580c5219e00849318055001e014c00185c30b92439434290af138a27c4085919f0352055c0e6882f1ce639fc9168d948133003c06289f10172000402a8051001e003435985c30b921aac08581a9023a3b4476180dd02024394342871f1daa39dc04c87b48203003c00080b9023a0404028800d0212028a08ec6350d7e496407d41098c4a18dc148803904d60682080c0b90002003c0068283063a03ec73080cb035e35fa07dc3f924ae498205cc001001a0bcc0284055801e031402a9184814739840658d7e80ab01442d9800e80a3003c00680a300aa031402840a3818a000c1e986350d7e189423590bb060a1efc000852d12ae3b340668d7e80ab003c00680c50c6a1afc02a90bb0f7e00042b5870b0ad1015600785ad00a9020e141837280ab003c06281d700aa42bc4e2800d0106003c02b862d0c6e32ac958405780c21b0401c86bf000202942b2911d02ca041a02ac083001e003435f86c100aa015c6b38107000216b492440839cee003a02acd4d1aca033472d40518b5a4612007c00d010a1afc31b86c1020202e40078e07019a03646ad8def013a015c4c58107069e13646fb90af07662cc41af8a14801f021405c8dcf01ee040439b800d018a1afc360800f0036008408390cf00a237bc04180550856068c1658085001a040405c8dcf01ee003c35f86c1020e031401090cf0e6e01446f780cb1ab6020c6f4801b00aa028c6f581d902c2380c6f983b310821f243d48121218a382a02ac08500060f4c1f38054814710ac11c90e9040d020e0108a811c1e0a240514055810a003435f863500422a042968e0f0b8601542aa8543196d015670787370b86114a028c6bf0c6a0084540852d1c1e373c00183d30b861724872868501520f9c6fb818508a5003e0428dcf001a170c2e480571ab6032c0418def21ca1a146f480510466003a028c5c900ae171415781c6801f000c0428e030786384c0288055006e37ac4c381d9001e1dac40387c307ea02cc10240b9801a021400183d30b8617142e481091c0e03ec05c8057009a013c6ad80cb1bde439434283e7130e27aa07dc0850212381c00685c30b9203ec0dd8d5b019637bc872800324e6383c6c484cb07a6170c12686851bee0f9c0cb8a628213003404280530b86172408e4101801a021402985c30b9204040848e07023b033406c8d5b1bde015c0da90e50372069a084c00d018a04049318001010a000c9398e0f021203ec6c484cb1709042604285c50172015c026804f13f6356c4c380cb0d0a37ba080c00d010a000c1e985c30c4a17243558109023a015c6ad80cb1bde439434283e70202000493f84650e81040634282330201047608480851b9e0034062800307a618d435f86c10042041c8678a810002383c2968147035a04741f38685047e34220d6c0031c16042c26281a9196213547014147810a00845408e0f018a433c000800305122e046fb8e4d030a382c2628a68823b170c5448cf70a6e16bc6814109810a373c00686b30c6e1b0470380cd01b2356c6f7809d1ace262c6f580011bee0d3c0e28dfb062a0bec1978bc68203170c2e285c91a26071c157898680af00e42e485c706510036080800d01a2031c6b28085193d00360a38109021606a408e8085018a000c1e985c30b8a1a140d6800d05e227148c28daf1c16384c4c38e0309aa337c90e90ac801b06b408e8101018e0214062800d013a46146ad400d835a051c3428109021606a408e808500a6015c02a80c5000607248c28e0b1bd6261c70183c309aa0fdc9258805001a48a20e4c101018e02146d781af1aad06b60a386850212042c0d48101018e021435985c50d5642bc38f89c5035a0ab40e48dc91b9a36e44cf81f6855b1acc355871f1be617147058e13130e07de3848bfa839342bc4e286b30d0a1aac38f810b035217149048bfb17c2443426a81af1ae906b685789c50d0a042c0d483b3035a072484781f705ee0ed471841f7876a36ea0e4c6b30d561c7c2e185c5039a37246e6899f03920ab20e6c6b30d561c7c15881cc835b42bc4e28d69035a07da158c00307a6170c17b8e3b1c92282426a870919c1042e35986bf021613b204cc0030b86220c26489351b5602642e68ce0839b39f417b8e4282af000c35586b30e3e170c2e28b331106073488681571da5073600184c9126a02645f041478202031c06980851c0e06bc6bb4109828e040406980850212381a0abc5cd17e9042608e8108828f031408e89f1028d04260ab81088393000c1e985cd1412242c17b8db2828f10a408080d1018e0214062800307a6170c2e28d5b1bde01240b08685013a37ac4c3814722ea00f41f389e8828f384c6d786b30b8a1aac6f990af0e360bdc3828bfa823b040408e85af01a602142d88e06823b1acc31686bf0c4a047427685730582391c343411d8202021408e8147039a0ac40e485b31b5d0ac62d98e0a839b000c1e986350c4a16ac23941c98b260344063808500a6015c00185c30b8a16cc6ad8def1c061a1404e83c309aa261c1fb8c6519be1ffc1ec882b09f1051e08e810101a6021400183d30c6a18942378e071b8a3aec76484d50b5a3b240018ecd08aa131462a411d8202031c06985c50b8e06a4201848d1aed04060808d47010a34bc16881af1a4a03346a581a9021710749064109818a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x470a01cc01100d2019c0eb810106d218e40358165065602e439b8039007a00fc03681b90c1a06840fb803b2026401c788901d04d217340d3403b80d601a40b2832b02020da431c801100ce075c03680b9037218340d081f7078200ec01c803d007e3e84792905f2096061c2e688ce83ef408c1e09064837301ac080801506d218e40348165065606b43978067002e01b42e286750dee458c72a833f0c9e1a3431f915510f206847d48922836b0e5447d4165835a4a240d686ef0da601ac03483230e3a004403688fe802300bc00889368027080437540118026193c136855b0a5249ac39781010022005c33785790b5611243468639000224fa009c0b9125a04040098911020200bc48b856f120e1b241068901036a240a009c02f002628142b789cd041a26144d686d10369004e1068921115e040400986390002193c0178039007a05940dc81f71362256c33783692572437a0fbc6c9036a06b20b2c6430b7e0de41ab8165037306b42b78924835b00bc49b4165849e00bc84081ad136219ac2bc898c802716fc0178039007a059416381b90c9e0834981874706a6004c4d888e5117e25e44c6856f1b260a4c321866b1342247412381ad8e561882009c165058e06e43278747041a02e400983691152238c2a981ac80271b240b282c70372083401789371242004c2b781b51191004e017803b0072004c008803f126e24842b78171123d06e60fb80030ab6157c2df80b90e5e00bc008801700d601b43279303089208fc2f7860d037219b44c489b1133a274c31f864319ca19ac218872b048e1e0211fc02f0d12125c33788f483ef157c05c806b00da07dc0dc860d040f193c3378688837319d42d5864f0d1905960dc855f02ca193c0fb866f0b561a320fbc02f13120f644d84165807e00bc034806b0656417c0b29289126d06e60348067007600e401f806b00da08340dc8f291f4641c40ca88ac837324841ec8922836b14e48dd402f8eb624bc156874b005e24841068fd8805f00bc0fb82ad0202193c13681b511b623ac80a86690ab623bc47288e90dc638420dac2ad0a520d4c327826d036a190c2df874b0e52040475e88f91fb222bc48e86690ab6093c3108924836b0ab405c892c805f07dc15680b904ca06d4017892c836b040431c82ad0da61d7401c803f0c9e09b480a852f040e25fc4ed81b925ca1b8c4d289c7036a264a103c52f055a396411f930312f2260c25b904712ed00be156810100d2019c035806d0a520d4c0178207058e22ac3e78902840f04041328639007200f401f904d040e3c7a017c2ad0c9e09b40fb802f04c507de080838111f100be08082ad0eb61d7401782c704ce2294484855b120607dc4834263820223e4156852900d2019c035806d115a092433482ad0c9e19142df810104ca18e439787290072004400a803f25b2026c3e58f291e4e34dc3bb844d0b9a10bc7958f2f0cfa18fc19f8262855b1d5c4984291870e093c97742758a7a370a11fc55f0ab625f2106c55f116d081e1ec809b117d0816369874283d319b42f441b5896e497a0d3c8f3017223b2080c1010eae24c4080875d034e06d49358928836b24840d386d30c9e1d0c136852f102602e44918013002e06d40f4855b06d6083426191c500060f6449641e99eb604020dac1a70c9e09b4080874b036a156c7ec41b5834e193c13681010eba06d40f48563034e1bcc36980690a0239ec8f4871c83d3069c327826d0a5e204c05c8923020225044dc88e7136e26d4373837f0c8612dc92f88c5131e026c31d85ef03d106d649281010dca069c327826d0a5e204c05c89230866200c41d880d036a22cc470894b039b192c8a541b59246200c41d880d0866069c40986ff020200bc1bf8e110c32183c0da81cd114607de3688456836b069c327826d0a5e02e44968923229606d20e6c1a7007e0cc40e641238086048a0f5c6f10bfa1c620e6c81311d9072637387d88373196c01c803f0876157423941b580d2019c035806d1159069e0d3892e835b01a40338039007e01ac03688dd125a176445641a9808638220d3c75b0201068e7ca8f1902f63fa20d0c92f02cb0c6448d415786b24c2a080c10102ae24da0b0d1dd0a35055e377926c828f3e5c96a8fea824315543084101820224da08eceeb1f1e05d47c0410b82823eaa080c101021615f44d287651359042e085811d0afa2e9a08ed31902171d941cc867912da253c08e85891382042c3b18a00823b265c1cc894f023a207c40988f0823b1fbc3b992e10b0e2732085c0b913da1b442df82e10e5a12d437684f10d4a4b2c4c288f1086e3ef2084c3f12201040649b90a1126e04041c9825b0cf201a4033806b00da458c41a41018cf23f9206ec6d11c0102e636b86548147013402586c30d6a0c5204fc04d009218f431882c28133027c23c8b0080af058c176888a80ab07ac3ce827480a71cbc8cb402185d2041a007c25f14c100360108085001e36bc00680c500060f4c31a862500a637140668d57060a359c23581d7029e015a029c021010a003c6d7800d00a6119485d80010ad5014e0078dcb004202146d780518c4a1aac3a0811c804302140078daf001a000c1e986350c4a16cc6e280cd1aae0c142d6846a801f003c02885b3001a014404c927f08ca359c01080a3018a433c31684670c4a1aac3a080fa8043) (ReplayFast.packedGroup 6 0x3c5a34dc18b031e3bd2345c18703163b7a341c1951e1d19e60ca8f1c826f18a4966413382663dcc09b8f8c806300cc01a80311dc9196632c83fc834f1be40d34393820e0e4a32cc5c71095011602180448b9b035433c40d981b219e209ac13b0269036606c865887bf00d42e6841307bd011602280411eb119d602186748cf706dc276467580823d5a085c4d5021504ce09e813b02663f2a2f4c0490bd1035e33a8f5f018e3c3a067c0cf01ae034c0668ed681af3c5c0638f60819f033c06b80c91db504d60a081351ee919e689791211ed119d606780c91db10ede1db8d308caf04ec32b465981963d82068c0cb01a23b5a32bc13f02663f3a32ac13502863dda03ec07d23ed191e328932689f7189431a846e842b11e427d8795042918f608e818d10c118ee50b835514190a7e0be81811dc50476432811c800f0a7c00346399e1a3b8c77b8f111e1604cc17b822310e101fe040807f1eb9188685c89f08c3f326c6098b07007a2f3a30cca130eea28c230ac6ef0cde04ba309c5830ac50f461e8802c846b08d480a4611897238cc99144538daa114a18dc485063513e637884f88ba70e8488d41f782aa03ac0fb44878092121a0eec1dd03e1135609f8143028a3e32247c6350c5a123a0efc5d303be0f24362410d89aa03cc08644238cf6108a307c58715c1180653f8e5914910ffe7c18fe3030e3c0a1e6c5ef25850bbe1e682ef07fd17fe7b0900f053e405a2fbc6e70dc61b945ef45f5838e03042c845f39e96169478c45ed82f605d47c845e981be01ea2f0c4ed0b16391a185c04b009a0c2a2efc04d047201ea2eccdf50ac515e625c84b7158108de11b8f15204a064c7c842378af2062411b45cfa18e078a0b0c15f097205822e5c15f23b516e62da931685df00a401582ee8b6f48c491981708b1301e403a850c87ab173420990fc86734294893815f07aa146c30f83388af33cd47d745478dda08041f888510dd514e63678612866f093c1c38336846f3e440c68eec8427084c11b82390e3514b63b08ba68a2717ec8eb43c9884e0f241f4425384a2094a1eac5372515072e37186e50dce2cf41078b8e816b0a3c7388db08013196493c400784420f543c880b5000e00240e542b9885e0ae227fc4330a82146227cc6d30bfa22646f885ed1b8e1c64214815900d913960af8e80899f243c2b144cd8de207a42fe83ef0e3213bc26b42358de217f444c8945046a27421a1c3690e6a19c421b849d227e243c12182dd00e6037c8e584bb091e47ec937834321a912fe95f92ba80cf14ec21a80672576185494243a38ec63292105c20b0c021bea11ac243046a0e8a25dc4372396037c4eb848e87c7195c39a863f223609841f1802c895f00c401a803700663e7477284691f35128e377871c894308f4191449f86fe497a24bc4af05b61a3a246c37f214507560e981d500f50e2630189c2870b0e241c243398d460ce2244c38109721b9492f42cf859e07b467840f9827204fc7bc4011802203e2243c0110fa91216008899a85f3004417c447780222562233c01112b9115e00887b088a700442e7444d802239e221fc01125b910ee0088824885f00448ba442b8022499a20ec0110ee105a600881688833004425f4403802235121fdc01113790fe60088d5887ef00446a043f58022448a1f9c01113f10fae008872287bb004444243d780221aea1d9c01115a50e9e0088932874b00448b343a1802244921c9c01122390e3e00890d2805b0044016407b802201ea197c669065d0e16100838485db1b3467142eb80221af417682eb04aa10fa1c2c6eb223e428a1bbc2191d2a08e43904363802210a48ae41d983b2106a1acc03507d50cbe37287c486531b3c26742cb8ce20b2a18dc735063507b629b81ec864f172442c431d8cd21a6a18ac6cb07ad0c3e2a38938842b101c10a42e981c64612095c2e902550bf60a881530e410bd63289182859710dc96d42c58ca24bd2159c7270c8d0ac61d2902e855b00dc72842a986ee3a8a153c011085a090c56941d786ca075a150c815104d05b6008816d1ae50a7626580f302664682147c803109a3392134d1d10d15076686585fd1872474a02ac1d900a9099e63e80f484c700447609134847f19440f488fd0b8a007444c8df1007e0aa48738682841b180444a41f7802213320fac221008604e420c87dc83af0d8c50640b7939e23542a18a0280171e4c3fc80b700160fca0dcc6fd025a13b20d6c5df070a11f20d3c30b1f920c3a0d0c03300623b8a0b2c2a1053e4162080cf6b1ece0a747b740ed804a00a40b840bb8272047a05cc65d051e0a540ee81f48127004403d917504861c6a036c01101da024c8ba871a80d71934301927880d3033423c80ba80cf1b3c29d8e0d253900fe328866d094e17fc343402f8c461d42008c011005e24dc49887630afa24a200ac0150b3e168c7c940159f8216947ca4011802a0044294803f0eca24ba01fcce913bd00f61bb82fc8073061c0b98efc802b06b49448014802f1d0432e836a802b06b40808015002e01b401c86750dee39542c7858d07f500e601c806b02ca0d4c0d68011017201b4306864f0cde1a24162803f123a00f44a38765129d00fe008810112121d94488403d807627dc3b289da8077093c153403980d601a40b2832b035a040400a80390df23f94172838f0cea)) (q (ReplayFast.packedGroup 6 0xdb48fd862d0c4a121c685871701c23422049c0fb09be080c28180a90c6e1b0435585050de613442e591c906da024c1cc8e0f05f20d4406281291bca372c36e87e88b9703ec31686250d1a1a2485f8717119515b631686250d12138638b8d0889bf15ac054850323f6141437984878c6a1894355848709bb472c04944878c5a1894344868d095646a206fc0df090e1a321fbcecd0b4a383a19cc7570b020172101c0a90b1a080a054c58306720fdc05491c90e6a1b4c2e585de87ef13743ab83f7175113762c683f717550cd63ab8c3a8153137c0f483f70b16163405484dd0ada27244ca89a904e6158c225852f0da60d4c19a8baa89bb0ce428285030df60daa054c3f706721414281856506da006400d88cd02e202a408a91c901a90cd61bd833487ef0ce428286f30a061d1c36980df0e4e472439a84dd09c60fdc27047498df60dca3a3c58d0eba133a2efc7350a0a1bcc28180df0bbe0d14270473982be12fa393c58d0eba0ce4282850306d624ec37d436d86da1bee16c82db00f5172e19e84e08673163419c43a38c5218c434643398b060e8c19c875d16f90ce61d18339041e172c1398563121e1bec3ae8b6e8df709cc297875d172e12dc59c849f8dce127a2e5c3a30b961a763ab8ba88b971d741d1cb870b960e8c3a3827287472eac2e5858b0745172e19c820f0a0a1bcc2e5864f04e60da42b185a717562e8439592e1086a20ec49d8bb115561804482867315d1172e2678baa8b4f180c60044cf8ec62ef219cc583067102f633980bd1f7d0ce61b7864f113209cc29783390b4e1d7460e8cb519820dec2e584cf1905172e37192ed112e449c2e58a608b4f0ce41b782730b4e1a742b1890f16dd1a76327889904e614bc36983530ac6112c393837b066a2e5a300c64f0df50cd625b8dc324be20fc34e86e322b60cd40af86008e4f193c44c82730a5e30bc5a884b70dc6497c1c08af70e720daa2d3c75d06730dbc139852f0c9e0d4c27787271846331465e856314d60ce44878c8a8673057c0e78de3067220fc421915b0b4e4b14248913b16291c9e5d5836f04e61c9c3a3c563121e2dda393c27306a6158c5ab836b0e722e849708ae9107e456c39347398c9e19cc7de873788b61a32393d2c502be28b2391c2a915e111d623a868c8df74c6c34684ab08ed037606e8bb08873180c938847680ab34e46968d291a66015469a43f78a760cf40e342ab855611c206fc04901bd0ad621e80c2855710e495341bf85560ad431f4129809604a40df83f68d372e9c1968c588cab1d6c52c411f90de047c07b8f7c8c0f21bc08f80f71ef5002e437800b0f4d0bae2c18564839b1b0417540998812026209dc5530399042e09d810a89f3193c27c423d81c61a6a0fac13b0ca907c611e81f08013181c0044035806a07d2036c42900d90f1e2e183c6835b198c0d6409981a60262215c73508551b760bc81751aa107be04481ee8bbf138c0e342bb8bbe0aea35ecba70eb62eba29dc7351d950ede39a834505f21b120f7c723219d065e683854319dd06561db853b0aaa150c6404191832a065c0c88f9702ee3e220c8c191030a3dea0cbc195032e062436e4195832a3e3c0c88fb6832b065c81581731ff1051e20e8e1281ab051c06a81ef1df606547bd41ef830605fc771400983de002234dd217233d19e60f183a08a770edc644853d192d0ede5278a5b0a7629421dac3b70769035e34d90450cf23e6200bc01706dd034606880d6876b0ed469846a38d7a05d40b98ee88bab17547c286fb1fcd17562ea86fb02ea3bba2eac6a31f2507760ee85d50c7d1c9603883228e0b1c148164197832e06440bf8fe08e47197c13e863e807300e44cc471f885a1c6a367c7751645173635586c10d7e0fe206ac875028e05e40c78ee081a3035406840d98b9a0362352c63b0837055c1b0c3611535094e129841b05250ed61dc83b520250b3e369874482cb0594167418d831a1a94815439981ca024a0d3c399034d05960b286cf1f251c2614192a282cb059416740df81be024a14fcb1707e22c1a0a3c29f028d0b3e7ff8fc302e641020b2c18b02f23e12080c16502020b3c8354191831606440bc8f808e0b3d0c0c38fb88df30dc409a46cb9cc61bc2358c43d012906360c686b11e7e05d47fc418d82ee06440c6469b8d363f1c0c38f4e8c47188c37c818f03163b9a01cc6cb007205d477346fb82e6061c782468b8d163d5237ccf2d030e3e9a378c6250c6a11aa370c6250c6a11ca2abc26100590b3e152905483db07b416785570a8631a21c9c6c10d7e0e4a36ec17d1fd51b3e0bf8fe68c7b1b7c37086dd17bd01e603280610a1901d603c80748a2301cc037851080eb01d428843ab875641fa142c285127d0a7e43a8f8902ea3bca08ec63d023a0a7c9718f7a8d9700e47be46bd9dfe061c7bf46bb92ce34bc6c38d2902e634b2358c18f02f23c020c6c18d1e111a9678d81811fd51a0e77c81871ef105960b28100891f0b442474623a0321a0c7c5441f814a029c92d429786960dba143c6250c6e0a5a13cc279050e18fa14ac6250c6e0a52055d25b015510067d981731fe9066631192ea826b107c09a84011dc606647cb441f883e06340c481911de5107e957818b031e3baa200c19725563c6a09acf1325563e3a099c13502650a2e20f840084f709ec14546a382f6) (ReplayFast.packedGroup 6 0x2df425a84e50a4619c42208443050a091c6a492370bde0dc42df86d103922ce2291cae3174a2dbc3ba8b3889cb1bd438c8be30bde1394851858516dd139644d856116be33945d144df8a3205e429040bd8ce60e5c16a8d9d017a030494c92f918711196396861c88bb2c7458b8b070847057c799441789724a920ecc1d9026d04561cb82d5017a0452205c017059d0f4630482d2807700f41de803a86e32c845f692011a010db60fd86ea86b7155460e4333896a45c2010c0210a150b46351877683df1f84329828303de0db41d14269a5822fba0cbc67301b505be0b7870e804313bc01086ef0b1e065c93688fb0a5209cc9448269072a0d4c29782d10b0e163c1998c8f19a630945ee843502be3a9c1544333853e304c6178bc316a21bb43a342e786f2272a0cbc0210b0e163c27788fb25120dd41ca839d04d2065c168ca6d14a628c451c8a130eea29fa0cbd131032d09a647d88fd03d248d401585891485065e0468c2518262f0c6178c3b16a21bb43a5408d811a334c66d863117b9023614f8269011a065c2a186cf17e10a7e13484b902be146c41f915b05174b149608aee84d32f9c58e8cef0eea325212ec43f0a0500860108a2284af0dac294402180422eaa0b4c773111e0bb2010c1690c42008439a869d0da614a4139864f1d7a08d486280792172162412b8563015e161429285230d7616e483082dd00721a3c8d3833d04b9095e327855d089a0d0c2c841bf882e17e440e849a831b0dcc1da402182d218840108591031a1cbc139864f121a095c2b1850d121e10dc24e814d2562108c2fa82d1037d095e13985290e5e00042b1890f04ee49ba0c6c0210b22159412b801d031a4ad424e86cb04d10636310816901f642e405783710319095e01085910aca19c40b486210ca642e407d801d121a14340a980d503220a0c48787e101c3102c707402186b614a41b5835b0b0a42e43698dfd04e616e43278df1066a0a2c29185250a5201e439981690c420004862887d174a03840b783ff038607141cf82ff00421bd46e386c505ce095c30191b107a105be0b7913881c31614292873310fa426c85c85b90a460d4c14185cb01c21a3c3d9850d0bde469c0a682df038e0dd43a6889b112e15848ac90a510da0a7c1998c1d1816339461b435b8c4205a41ad90c506cf0dbc0c8435b88ba0dc41ad856b0ca214bc85c858502d21884862811d08ca11a473a8df106620cd41b388490907250c6fb445d8b0a05a4310856b0ca214bc862836f023a11942348df106620cd41b383cf8ce60b5494c4367a1360d9c3ab816f18750d9e973874d112e1dbc3b68ba8866b1b943718cd884bb0eb41ff40c3818611720e6cc2518160d9c617416994462eac3108079217205a42c88671244e097439a82f9039a498c19a852904e6193c2b1834721b90cd692483730269073617c81630e6a19c432981cd21be0f3c8d3848284bb05a42c88671037603b412e827309f2158c2e88437093a4b4212ec16902ba0974272833484bb06f40b481bb02ba367426f87810bd905a691390b900f206f40ae86210e66149c2c2816b0a5605a4139825d0ee230f44538a3d02de0dbc846425d90fa097437c4771866a44c43ab837b19b632743b88b228f0f1fc443b92d889cb1d5c1bd8cdb19e22b4430b84e48bdb30bc61d8c2515ee150c2f647818eae336c678917316451dc63b890a28ef70dec92f45ed87020cba1ffc3ff0bda3c540b98eec8eef3e34788817b1fbd1dc685383368edb0bb48ce476b81ca0a046eb4759906e1fc2318c2e11d3518a631486310d0d1d2e2a1874787e21842393cff31f5e05ec79c42bf857e44ea387cb2506f230f227dc1f50cae3e521f6c76307d913de00183d309f50fb61f684f710d50fb69848ccc83bb0fb40ee806a8d171bd438e86af06211a0e389870f0d8918062cf8fcc8bbf167c7b045cb8e6614942c2887d01b5122e2458f3686cf12e427f435b86b60d9c1af8ab086b72b441ad8c3a898f497463788931985122e79884c5098e3ec2165c0e70f7d0b165c384f1172909a63288671058a0b2c0448269091508be1178a8e8adb168c768455789724bec65445058dca1b9c5ee45038da647121aacac506aa308226fd2e91751137634e8baa895711dc38c44878956129c03d447580ee4c3a22ec39f038d0f5611583d488871ccc2214455a4de164221cc609087103be25580ee87571a0c7e8436d84fa480c22e863e86731a2c7b2431386261a32158cf231f3e061c808422f8eb62a4a054c0a7095602a2113c22f044e0884824416d856205b48104329820e1eb42ab835085770aec3ac875f19a10aee6678755199908560018455089e352a101c62d0c4a0164343416d85620eac83141299fd640f47b29037042a410208ac251187219cc15d40e1885a10a434740c58006104c2038ec68153194423a40938b06038405480c50032017c0498001219e140c8fd86350c4a158c237805f13e2006c28281150032433c03186f30c5a18942c6805d02521c5c34482dd090a05c435d875d119904a6355871b0d0a15b2062c583012602a406281d081c3024c0e880a8818b024c28180a923f618b431a86250d561414379856309ba1802049c0a90006170c1a982030126278c4d489d90c820f644c088b9132a0ca419c89c88127140c05485050de6137c049857f02da))) (q (q (ReplayFast.packedGroup 6 0x16c5de40cda13e03347fd405b973e016c6158c170972074c5e38225093d074e615866703a60e5c4b88673128a1bd45a8845306de30fc6048ab70c8a08940e6c3f10b8212e46de8df9083220ec058824722b20db4161419d84a20b5444f821103f61bac5a8409fa14e4bb202dcb9f172606fc0af867306ae0dec41e86171d0e016c42e8abe80cf19cc2b880670eae30d46168c190a8611ec41d8773101a223c51e82ed039a3104623864d0c060cc46cc868707a6303c248896880cf15c41af87570242057c0ee809f19262f9417080671965027e0af854306be027c34a82a90339027e0af854306be19cc100847b0ee61a5412582a9013e095c557420197a6080415441dd82421d5c5ca83970a8601741af8b77086a11ec41d8773102a223c12582ed03ba1d8456b8d1708fe45ec3318d1c83bb19cc00e86f506de09a432686d50c060cc42eb89af187236641f281dc84d3302455241218eae15c45d040b3811a15c405981211892305c57d8c33185612e4372838124be089629e8c20824302cc046857102422cbc6768ca519fe108c41f915b147a4b22090cb9f02be04846488b19086a0c741ab829082431b9409081bf88461dcc44e837b2145048658483571b4902ce0468571016604840df8c35185a30646238a3d039b150c36393230ee6223c17686911882303c25491ad07062d420dfc1bf039a150c37284b90ea6305457c838124bd06fe3a98c3082431d5c0df812084171a7c34c86a108ca147a0dfc15f0a860d7c34a876125922cb2090c7570ae21d8467e40b3811a15c437f81210eae2bf461a8c2d183219ac2a1843508f620ec3b9881522b2223c51e82ed18820cc431381e916a217041f888810dd63d1c23e8225054602cc15981be824315c41af875702422c6c6498cd5049e150c0af8379097e32ca090c35f041609a4090854302be1a54964872284d30d7c37a8ba10a86057c21186950ee6223c12582ed2592246454c8b29001209663018be3092e0f72090c35f02422faa105c35f19322c2c964820182be150c1af87ef22b61dcc44885391915074e3ad8c44824b082c2fe8df108760e9c190812503a60bf40ad41cd8ea630a20e4c75b190d05a63b08cea824332f40908b1e813f2fac5e98bf90a8605a423d408d813e163c010809f011a0e540e6408d8042294c536809f1472072453f808d039b23ec00741c9813e19bc01081c909f2003a0e4c021013e2a0c84c825907360e745188a1312de456c448852d0042233404f8457047e161c53e8a450a7e29d2046c39b073a1862010c09f00420e5447d8ba7065a2df201ec37d0669008604f858f013e0234010803d1826161c0e48ba7065a30720e4cc2f184a19bc0e484f916a100f604f808d004200f45d3832d1952008404f808d007a2e9c19682690b0e4a240e6926d0d4e46d42978cb50972057c28d883f22b60aa45ea41cd8c7a0cb41ab828b04021fb43f7815f22b21dcc0e6829f0a5e181465f8bd525222c4214fc3f526460c6430f403d84d2161c1ab928911f61b4c139839d094614bc18b829f007a2f72134d2890cde458c27c8375073a2e9c2c3832d06ae0a2c3f7877308ba093c65a85571906057c95b41c98dde07220e6c4b9193609a421a9164839310d425c86d30e3207242f78862839307340e4851884b3458c04f408d84b2023404f839506850236898825918760d9c683809f0b0e33c40af835b17e20b840468ba70b1e336c67884b90dd232741e883f1107620e4232915922c2220438084d6811b23ec2c78375073a02321adc39b068723ec5d3832d1985096604f82590dde14b2100ccef17ce32541a18b1d07e2198c10085e30fd9096604f8e69013e0d9c12c91310ec22e9c47d858f06ea0e6c1ce808d184a30bc1ad8c1317860e8c4279322807b309466c803d162d0e8e5a8801315ed0d9e010809f06ce2e9c19683a319850fd65ee9323179d0a2e1a1815f05150e8e010809f0a5a0d9e47d85fd0b0e06f40d88395073608fc390856709b20d9a1c1c54309721b7c1f88dbd0c2220ec8ac8703110104861c1812086872c744b78be684b3161c04fc09f1445095e16a9236839314bc433409f9756072412c83f504ae12141c8880f013e113212bc2570d3a09640e483a306850fd60e482570d3a09643ad8ba70a520e8c39a83470686121422a43438eb62e9c1a1859084b341a434e82570ac609ca0fcc64f20c21b4c28186f5135e0fd45f181f904b10e8e0e4869d04ae0da41d1856325e5106621a91092645095e0e4816b0d3a193c85e82570eb62e9c05182730832121429290608833141457187f111361f4455192d916bd0f4666d8cf11e6632721a1c64f0da614a480a83428747095c39a800104aa115208dc48500ae0e4408d906086e3121402b8391101e473c04f83a082371eb41b840cd8236433204bc0cd012d0dc6223844506e1028e1c6843f0a06028c20c4371813e00b20e4c1c916990cd696c87cd1d6907265d581c909ba008483486d304e614a429781eb06a60cd41bd83711952334c66c92fb02be19843b488970e990dc61bd90690a520d4c139852f107a2e5a0e4cbab09ba072412bc55d04e641a20e4cb8b20d2137412b84dd0e5e008400081c910fa110435e82d500021cbc43e86730c9e1b4c0f580bd18720f441d141c982de0004397875b174e1b4c29481eb06a6) (ReplayFast.packedGroup 6 0x497c3088bc9070213bc21f82e515fe07e4445418380b6002404685710a5e157c0bc817f16f210d433386e509724c8c92f8787093e20ec1ba83ad075e1f4413884c1048e05748948bd703062bb20cac4350af2146441d8773113a2a9c54f86670dca428c3f88375152a061612d81838ce6074a0bfca9d16d22d64325809b0866200c41d880d027611641e9833116e105e65ae8b8916da2a8404d86e50f0e2b845cd84850722418433983f11a4e35f491185031e820dfc59b40bf97422ddc5558b67086a1cac3258b95176e198c05f8ae9072219cc0e64169875e084201fd2630a2225ca015c03f00ae0d44015837524bd04de313846b087a439c03990ce824b049409b818b02f23dfa09bc61b1f5904967ef902102fe3e32090d151037a42f205fc64b0b820924332820a816f141c217402b8dca0492004c08d0af602342be8009177a0024090805b005602345c9839104b6145c25c80b70a822dd421a80bf06e60d341c5837102ba2f2c29090b5091902fe4398956816f12e41c88b75086a199c991883b102a11fc1b9838b093e2d02059c2e5019900fe254863304c200fa02bc4a914be44a4319803fa32a474498a402b80122ef40048b930012048402d808d005614f4589805707020dcc2a08517097206545b284350a7a428c44b91270a42137c0ae8183030a143c5ec8385016602fc05b866d007e4c546cc92b10486075470a8f1280af145c0ca825500ae0e0412a85410a2e12e40ca8b650952194421a853d0a5e428c44b91270a4205745ec8385016602fc2e2866d235a437c98a80b7074a0d3c14182f4816f1d6c05b40bf8eb6346a059c4a90ca237c46644057886a1b9425c912902ba1d62016c773113a1fc2015c12100122dd42448ae68013016c004839100ae096c090875700560d341b981d702ce2e548e7854316ee11ec3b9888f05da24ec5d883c7005900ae046805b024200243ab802b02d20e44242873510e6227c61c82d51b3a21f4301830521f204da015c391090a145c39a8b77086a11ec41d88150ce621cc23f889f18720b546ce887d0cc602fc1828449176e04dc01585fb0bca17aa004c1210eae2e542a1808d15d22ddc23d836510761dcc3e89159111e0bb45d88761177601ac00481e515561924163824904dd00265bb893b0daa180c0048331092e189c05981e90dea06745a14121811a04842b88b9e847312a4328847083a70fc440a915909023d443754121824202320cec013176d019e03384fe824b1b9c0e940758af6023202dc08d0af6016a033c7d325b1016e046857d00ea2d5c03a805b011a0494033875b1851019e046805b00ea049411c819d00ce092c13a883b22b209442af84a91b16181417a836b05064c54347866d0bde24f2128c2750ee6227441c9161104220ec40a853d096e094436b8257086a199c92f83750e52303424f87f1178a2be4339847f22f62ad45a8864b0399095e18a8a7707a60fc42898b5084a32d4c5a28e5f169d092e3ad8c14847315c43ad8c30833b1d6c60f41258da649ac125819d1822257c60d8c070c9e12dc13a853d093e1dcc5e0889d0dea049405a8b51184e1b8c22987f10ce62bd20ced26b04721b4c37284b9168e199c0ce82750a7a20ec41c925f102a45648b0864f099a2d441f888810dd637e4308847d09b617bc17d82a509de124438c86870dea19cc575419d89721b9460285290a8213fc92f883b06ea0e045df915915e606741b5424b8ae22d2a11cc4350866300a03ac08d0afa01d2105d1b725b101d602d8075011906fe3ad8ace80eb01d42b8820b037e2e545c38b7717424b3c41c883f22c2456c5dd82a914ee2d0c1f783f1213e2eda0dfc0750ae2082c0df82258eb62e420dfc0750ae2082c3728201096a072429e877b037d082e04f852f04162e541058b8716ee2e84339852909f24b3c1b58bb710760f3461c420b841608945b58b890ce613e41bd84b7208e2e3a112c1bf06ae0dec41e90a3113619cc29484f922b20dac5cd9307110106fe0df8b6c84172de40df8b7a84031d6c5c1409f8da6102a03ac57100ea2ba404f8ae10a7a2b7c0dfc35706f620f204fcb05161e06fc58640758ae2093c03a8b87013e362c1a98b7706f2082c5d0409f970e0d5c1128823174101d61278571070e080493580751b160d4c04f81c9041714f439c41c98eb62e7204fccaf013e1d6c65c4075a4d6157c25492f30c0a0dac17a80db05064c54347866d24ca109c3068075047216f40d88101039214f45b642018ae2080429786050416092c29e855316b9092e1c3824f0496057c21a831d06ae272a125c38718ae329c65b86972145082e1258c851896320432183570415092e29e8553189d08062b88357070e093c100824b0e722e243ad8387049e428c41e8897214a440c5ce83872146226c3698b5d10fe14a41b58b37124e2e6437a89af04b1092e1008387049e092c41e8b6c84030e1c127820104a23154653843102be0c744e54251870e20f45bd424b991a4204626409f870e027c19b4201870e32041008c7e8417057c219854104164932112c24f18a631b4633815f097210d4173420b8d26082a108c6e51c2108060af832e80b702342bd805a83f725bc3f78773007631cc20b8cf883bb0e041a041d38db62f82059c3dd0e31019e36d86e51851016e046857d011a15c459380b300ce)) (q (ReplayFast.packedGroup 6 0x4e20bad003201a087c802411b9e7e046c7fc412da0f63eb40be8ff081f311b41d0841e815b000c6d48e0f1bca066c7684007815a03e41d58339000e0ac2037c6c3097a01ba02bc12d024e0c8a021cba7065a268c4d38056806700cc0218fd080673e5c8218fd100664a043d086068217008426883bb021505c62d08fc502e64002085c10b01b240847cb90412032410c7b2822d006610540b841398cae13ec09c8f7282e3010492a4107820e3bc40ba8f86820f061c0b98f0680eb01d4083416ba07e40cc7c984c907b504f609e903f082240ca09ec415081e40d2085c10b09aa04f207ec0fd205105a65dd8935170d058694682b508dd04f609e901e8283173c149413d827a05047ca415f9dba057c7b1407f80fe40a20afc1871ea505767fb8f3d02f63ed209dc1d710a904ce71e84a1110d041e200902681fb13cc7fb407382c601ca051d1191bed02867fa8fb302f63cea04dcf931f9a40cc437903f0f461e648d1409786f6077203fcfb5030e3cf203ac07502ee06247c240759fce05f47c9407382ce10aa037c087069205c202bc4150efd00ee20a84fc8073108432c402f86ae0d82015c073263d008601585870056008404d802b0b1e4a2403a8375072a00bc3b28b9d17222cfc5a9853705c20d5c0b0402f839e00ac04d80570b1e4a2403a81c5038619d43a781bd072a0e7433785930e621bfc13986d30a5202fc1b58265000200bc22580fd00761c6c720871d0266182c17790b9043207bc168896303420ef401c827f050a1a1431c845f019e175403f80a120621e243c2877d19f608a4879900880770d4c01d873101fa0dac33781cf0b26462c8f982ef1ee20c8c04b806f03de357201dcb3516922b7c01d8b8e812f073c04b8e1f02be2d1c5988b510a8e2b6a04bcb370c1e2d2c5cd877516d901d68b1862f11f61a9c36c91b50a5e1d945ce8b9116e6025c5d940578056008409d802b013618542c98f4924a6163c0d281af035606c48b181a70cde18bc32780bd0d4e1adc35a86b300ea0da4850835101820984346923d0146015a03ac66f0b26193c05e862f0d6a1adc08386a70d6618547a4925322c6069c1a980dd06d6367410c80750eca2e4459f8b5303f62b9209dc02b013606c4949409b80121d8c5cf8b93001200ac2c78b752512026c5a0883f22b60aa43b28b55036a2ee208dc17b1f6d03362b287fd1e7e05ec7fc40bd84d6053c87a868c816736741b540a3820e458c92980dd043201d41b580c10f5a0ca410383a107c60f8430640758e6201d413f82770cf20a1203ac65b0e821cc4346820708b6129c230860d04f6176a038c07112a5019e03383fe804315f40104067875a00e2017c5930056158c377809f04da0e54017405788ea49d201fd18502aa1c92015c02b0012133c015875d001100f61ab836516a900ae01e80210056362c02d857100ea0484860803f174214a4033403f807a00840158d8b2182016c2b88075024214a4979852f007e072411280cd16e62d645b48e5f16e100fe05981be807b1d7408d875d007a2e8429b8593007e09cc2b18b95017e2edc3748ebd1742015c5bb82c50e8d00f63ae803f0236193c05e8ae90b0a2ddc3358273017e3af4051855d176e2aac5a1803d16cd037602f81b281834ac487a403f8eba164c09d80c1172a2d5c5d08b6706ae105c0af883f22b61d949628bbb007e2ba2060c75d02762d9c2a6811b172a1cbc29480bf06d62edc5c382c5096a03745bb887b0542030206ec05d088219c4221827b050a352403585ef01b904ee3ae813b172a2d5c5d08357097214dc0af851b107e1d948ad8bbb258a14a4574836b026f19cc7de82d5026d04ee3ae855d04e6046e3b28bba817b05ac08d403f8ce6193c29480bf06d630e416a803f017a1824169868c826f193c39b82728213018c030832b061503063748108817f19b427c40ad9f8a410c0c38f4c812f0fc43318096813714dc9914097886a4c8c308883b0b3e46ba02bd13f0c1612743288df10ce2243c25d843706360b7201fc0010ce21cbc25287e101824bf416a80bd03b24c02015c0090136181402d808d00ea04841398057012e02b4100853d096e46d435780bf02ba12a417a803f005502b6056853d016702cc54e40ad8eb62b0a04bc5710391015e046805b001201d404d82730c0a15c40908ba100ce112c32d84a905ea359c09b803f00ae0c9494f8b870a7a42147f890871eda102423c809680cf2ddc0568b872542019a056cacd158e2b5c55e8e5f1549026e004805b011a15c403a81210a5e157c04d813b015a0724059815d844a033637284b924be127c3ad83af07022d8c59f8ae5258e1302059c57901661d6c56440b39b7a1dcc44e883922c220ec24f84350cce1b9485187f10eb60dd454b8aad04b619cc05981d315a902b609d8ba115562e1c033d2df172a4c8c41c916117761b7c0568a7707e22d9c5a18bb700ce0e3417280cd15d104ee5bb80bf8eb62dca04dc0090e7a1cfc046855f0a5e016c1a9857100ea048411a80bf02f205fc3338435032a060c13a84b71076127c40687d101362d6c13a8773113a20ec21a86670dca428c3f8837515ba06145b0409b8136192c09d845907a60cc45c6821102d20eb4260827102ba091c8948b3a8307016c004808d0ae214bc2af817902fe060c62a897b18ba1b9425c83f1093e) (ReplayFast.packedGroup 6 0xd201cc023000e00842bb858d005202941b5802f023a05740d781b1230a2ff439380eb0142167c15f816e806300842bb80291e9200c201ac0fb019900c601080290062008c052811d000e0daa011c0210aee00a417480a5004215dc01480350046024c38a81890339008e01080350de61bfc05280071ace15dc0148039041e012436980710e32433c057824523d2008c225886700ae04c40f8852f041211a40e384af0722084c956802109a2011406c806f00ea01cc5714075878201d47f68fa520da066c8394075a0de126c40d87a51a76047c01d8fd280e7036409e8175231a17fa037c01502e604f40ba91430f4e21bc3008fce80a71bcc4348e470d89012601080a5000e0dcc2bb819c8073008401a80070aee00e4369836b031100e605280ba806b00842bb8029007200c401a403982b23ab41954035800e0dac0108007014a15dc2c68191041201d401786bd0b3e03f2018c20f0649001e01085770b0600e405586f3000e1cbc090865d00021b4c102809101261c6433f80210b06001c09080ab0aee00e401480010cba081404986f30da61c6439780910c66009c01a82930c0647ba003c035004202ac01c81bb036e06f40d280291b0215dc2c1803d00a60dbc0498345041e059c12a856501f626ac3298d9d000e09fc71e806105f200c4356840303d60502018c0310aee06940dd858301f6159419c8041037a26ac0db81390de61bfc33d868300e6035c1d7903720163c6c06383d4800f034431180f7000d00f62b28134806b008405586f30072160c01a872f024200043698105257900d601c8087015606ec0db81bd034a00a46c08265004215dc2c1858d007a083c12a80710f7e112c32f8049012609348bb82890aca03ec44c8d9d1d2a078c0808035011e100a01ac1390e6a1bcc33d804f00e60be43418035075a032483b4035820241ac82c9053212e3f5c7b79095019600d2024c20f00e21efc12a8163010e1bcc0db81bd0aee160c01591cf00de04cc35786c100c2056443487190ba601cc2b2867d01f100f60558039037606f40d280291b0200842bb85830b1a4af41b7803d020600746ce856501f6059474b902b02de416c2d19092800f0eac00382fb056100e601085770b0600a401c820f009206bc0d880b9063e46145fe80dd01d6038c8ec80c30e5e197405486d3013e39dc0498563025647e406d83270372119c1d083c508dd036e361840302e244d2061c0e301d60dbc0cc8ab28173012401480210aee3d22054d0c10171012601085830072083c05280bb0156027c2bb865d040a024c2b186fd0da61c640148321063e000439786090186036c02485e900f6121c0bc80a903be0a4a06dc021015615dc01c820f014a02ec32e82050126030c08386fd0da61c643048583013e16342b1802906420c7c06d892b00f61bec07740db8b3e1754243875d1275030e055802100721bf410780a501761b4c2bb865d040a024c38c86090b06027c2c685630052029c1f5893b0eba24aa019c03302dd02ee010857706de0672052c4d9005100e60108577005200fc01c408f976a245201cc0210aee160c01480bb02420c9404f8563064a1bcc36985770cba08140498719048a015c8f4807100020484397858b0b1a169c05f813700720e7c0618869038e008c047843d014a0f248f7863f05261a040b040bb804215dc01480bb024e35e427181c309d60c948f487190d5e0a5c0ce40bb8042162c2bb802909b202ec0ce819501b60dba05dc021005213642bb80bb033a0a0c0ca40bb80520c9401086f30ca6169c00e81c509b201c48c5858b0aee160c2688899033a0bac0ca80fb06de024c4f980e105120e4419e81ef06ee02ec38986830cfa43541e483c1025102ee09c89f30d1e06141138463095e0f0405d4029805200842bb858301561bcc369871d0126176416740e784b645aa055c0210aee163465d40338eca47aa014c029004216342bb81b709c6070c275803306de045c14c4033804200a40d581b70aee35e40ce402ba37e0d22014c0210aee00cc01085830b16068437980290aca03ec07380e9239200ac0d281b10e421c740bf86850bfa1abc6b183fd07960d2c012836f007a02ac08d40e78042162c0d080290066039c1b9809305b60b64390815b071e05fa073c58301f61594085819d037a0ea40b24033804215dc01081a10de6160c2c5856501f600a401981a50362039c049836f022f1c74357834a81cf04b409d83bd20cd00ce010858301f6159401981bd02d900ce01081a10b1600a400e858301f6159437986ff032204940ca80e113e6024c1b7837304fa0a3411687210e3a065c30586af0696070c0ad817f0066039c1c740299af2045c86290ef00521c840bf80770bfa0ff20cbc305121e065c18941a18042163414c413b807a430c09d419d85d606420cac2eb01a906266fa86130e89041e08381a2830b1a3c34486710961060e2d181870be505fe379926909d905e6315881081ef194c0b88253041a086a05dd0190cea3f4482190371eca3fac07b80bb0822032c702403989d2139c01c41738b4a168c0b98ffc82e307840ed40c99ed641c483a904f20320104064822b07bd05968a4908c82173eb4810818920f500ce092813913e600842688165006605c408540db8fbe071c182844d01b505de929802b01c60d743f0413983ea)))) (q (q (q (ReplayFast.packedGroup 6 0x34b202bc0ad00ae02be000803f00d2019c00386b30b921aac0f887190d0a2cac1e08071810e0c345074057807e15ac225806900ce18dc3608057069e02bc3528071052902be0018df71d26365c6ed8d3d0992125202bc03f00d2019c35986ab0e321a141228056815b00fc0038a61010e01a4047c00307a61acc35587190d0a023a055c4c50996369a054c1d10a950296293800307a618d431292490ac6000427b91cb24c5023e1e082bc80d335ac35986ab0e32281c01f800700d2012c4f0808f0147000c2e1907d14c1023e00183d30c6a18948e5847680d31acc3558719007e01a4046403f8d661aac01f871c80e31a1463a403f807e0294038403f80e2000c1e985ab011e001c37f86b30c6a18943558719014600fc1368685048a052c239805712260fec160809700423a2c7498d971b76122c086408f8d661aac38e8071011e02960a880a38922001c35986250b8a1aac38c85ef0d0a091448984a90876234c1d888c7117a22ec37483f1086206b2050c8d111860f6445d408f80e2164c37f8625095216ac136808e8043008400140718d661aac038871c8133000c1e98ab91d1e34f46b680991d1501c603885bc80ff0ee46f4821f1bd501c63128071040a01fc00183d30c6a1894237809f8ae215a203fc07f02a212b43128071040a1acc35587190c4a1fac8d4409b9c320d6471840978006170c0eb8a1d15120f64526407f8b2601fc3128071040a16f400183d30c6a11bc2b48527243a1bfc04d86370d820d3c3128205050e027a03fcc750b7a01fc50392770b26000c2938245000e1bfc35985c505aa028495e857d037a03c44c8805d012e366c42f8ea4814301c436086370055027e86c83550772021a03fc6ff0b2601c404d86c1140e039431b834f0c4a001c316863b05aa47c42be807e8137000c6fb8e931b2e066c6ed407f848a164c003807f064222b202dc57d00b9011e02d82b71c15010602380411ae90256001840f08223b2203fc05d073e025c03f4091a3ce47d2047c0ad1ae6255a038c6ab0d661c745038719048a16f42b8808f00020dac21f848500e20b72047c00307a618d4312808303fd021e00183d309a501fe00386ff00063a946cd810f1bb901d6342871a80e7380c6d0818b1d8501be182848e80d31acc35f85e080cf0bcc000820880b705140a18df280af0fec1b94053880a382a024c62d0c4a020c34640278006371475d8ec9004e368a022c4831286373c0be8d88807f1acc31686ab0e3216f43429315059500f688c80a31a5e06046e7403b8b2615dc02d40398c6a1afc38589571bca35440bd8da8806b0a048e04033a4222e9a014c5dd137d004600881c10129002e01480051af2002a014c1b7005100c61418208805f0194031835c8053000c1e986250c6a11cc6b9802903da383a014c6dd1bca063c6964027a3461e7c8c7400b9ae6002a011c2990b020fb45d3832d174e1d846614021880e104475f4015a1c20ff2005c0fb01c1001e01480210b0615dc00380231b020694013820f064a01c4931802f0da600c40498021004e083c0148325005e09cc0108027041e00a4192802f0da61cd401186f30e3247a403082f90b0615dc6c081a5000e01c49318031068a435429d81b7027206ec0de84d10e7e158c2258033255a1a1414d85a70792002c00a8035075e1c1201ac02109a215dc01480231b0206940dd8007004e083c0389263036e04e4192802f0da61cd4379871923d2018417c858300620d1486a8563089600cc34292ad053614ec39f85a70792002c00a80cf0dfe06f418b8035075e3eec0c38f44806b10548c4803a802b033c8758015206605ac1e19038802b126c40d88171a7633ec07a815f00d240ea005c021004e083c01483250de600bc3698719004647a403082f90b0615dc6c081a5000e01c493180310a761cfc01985a7079206ec3428735068a43540db84d1002a060c00a80cf21d600d404d8e1b0b3e11e40058fce8067008401180291b02009c10783250b0615dc0d2800700e2498c01786d300621cfc379871923d201840b382f90a76100c1a28347037606f401940358bbe057a019c32501ce0122018c5d9026900be01180070042009c107802900e2498c0d28d810aee160c1b9803c804f008c0d280291b02001c01085770b0600bc1b580270e2a00c409a85d9007900c6014802f004e1c5c003802324ee19dc3474027800e0dac0178023037a06940148d810042162c2bb8583004e04d401e86d30bb1009e01380ed24c649dc043867700be01c420182630372179c347402f804606ec0de81a50052360400380210aee16340178325021247f490290ff06d6498c15c8033046d00be00380290042008c0d28d810aee1634018836b005e01fc35e875d02d100c69029262804700842bb8029004600c401a820f09b200fc0498038807f00840148031006a136410786f30046001c2bb8583008a00fc1b980d50da61c648f480610ac6014c22692b080a7008c0108029006a13641078577007e019c0118021005200c401a873509b2083c2bb8583000e011401f80d50b160dcc37986d30e32091402b91e90ac6018439f81c5067a0e4419f80530d62100c024c0bf0b4e0ddc8e381e2808b0084014803509b2083c0118577007300fc08e40358062008c00380210aee160c01483170072024c38a81890836) (ReplayFast.packedGroup 6 0x22c0194005800a0044024803f028e384c02b800e800b0044024803f00060f4c2e285c7000a112c37884a70c8e1a1468c81e707fa022c0238045174e0cb46608c8300160f0c15683f1010a0f6c705400b9d7e1c1c73940058022012401f80051a3207440458ba7098e004476887071cfd001600880490b2a001403384c6800b012401f80110b2a1a6c04a85c50b86171c7078ed11d9a02140a18067000a4914210914109a233740888e4500d2010a002c011009200fc5d3832d1c1e3b440a180850d661afc0028ca909da002c1334005809200fc5d3832d0022330c00185c3197e383c2288d510d920c0c0028d73196a0ee43484029876200fc017804f009a012c00885c51daa391476183030051012600881d10091019e00881d0809301242d780490fce00fc02cc62d0c4a374c3464055807e170c2e28e16809300442de82330b2615c42bd85770012012426c84a912ae01e2024c0110006171425489571d863b446d484c9081900c62a88c79151e154c666401180220184032803f00621454008800700830ec401f802f009e012c2e185c5118e235446888d30be207f201ec5270b6d00c601f801100ca16ac1014027a4a64142011c03f1059008601f8ca28023008431286ab0e860044003803f144628ac3af8a28804300f4008862d0c6e0084074814921ea06944e2814f1956024c14180c0804300f48478011007e001c0248003006e0f4c2e180210132016416b8233008e01049048ba7150e0f9c04285a31da60f5471340218042008c35980010d7e1aac1db836a80470084000803d00b200c41198011000e012431b86c10b8a1724011836b06a20abc013803f0d661ae44048ead21c61732013c03f00061714904800f1516299c5f484c92219008e008803d00b200c40108001000e1acc013862f00ba00fc3ae800e80430dcc0089249009200f48478011000e0b5410e8059006242ac16c8265046603140208003006e00841b18131029a0564006839300aa01f43bc4021812215ac2b2844b0046021401086a900a9008e01f80231c1501663f38049807a00fc66e80770d0a374c008800721ea35ac007404580d238b41168e2e807b011401e80110c5a189405e4045802218b4312868d00ce00f40d28092807b00fc68f40118b5616a40084027848200fc35986bf0d821ae435590fb21c60fe2008c011007e1f9c02c807721dd0046008855f004e00f4036803b0c4a1aac3a186b30d7e0eda01ec03d0c4a1aac3a180010c6e1b040e189fc807b1aac35986bf0d821ae41fc86250d561d0c00086370d820dac0e28350804f157c00092a3140d00462d6802709ee490c0138011007a15f4047805c804f00440138cf3007e028431b86c1069e00ea013c011004e0014022803f14561d8451440278022012431685c30c4a172429385690896281c87292770d0e09940068091012a164c01f8003006e18dc2e285c900b21084444920f004e026c24d881b00fe1df2024c0110c6e1b04022834f0c5a1894503809700921a1a04bc03f215e285c50e8a15067628a2024c03f244100462c98011037a06dc359862d0ea2017401f86bf0c4a1a1c101842109da00240434011807e012404b85930d6618b435f862500221a1c101842109da15f4004809c814315f404ec08700b9004631a863700210266120912a812f13dc2b4856f0a4e017435d808f807e021e3ad8757151d00fe043803f000e000c1e980970b5a16cc378808e812f021c06e803e810f00fc04b90bf010d024e35986b90125025e3f38087007e18b431282a70d19021e63a803f010e1acc35581f70e39024e0d781ab0b99021e35986ab0e3a00fc50380e90d661aac0aa84aa80eb02ac00140718aea0172036c0030b86289450e83d9143100fe01f8007116100fe01f8071000e1894355874314561d8c511403f80ea1acc355806d0e36090c342803f085a01c43128743000e000c1e9862d0c6a17142e385930a0214241ee85d101be1bec1cc91cb012e0262036c07500e200fc00386b30c4a1aac0ac8743010e01b4049803f0b5e021a049c8cd0ec6235a03cc0a11c1d01c603a8071007e024c35986ab00f21b2c342871b085212a47b8407980e201d401f8093000e1acc31286ab04da027403c80a50e36056403680a2814b01c404e862504da01d400386850147028c38483f7061e0854520409d80e200fc04e807481430efc73f409d8a0e1424312826d000e1d24047c0030b86028203ac62d0c4a1a24270803e80e300fc04986b30d5601d40a984d900e2023a049c5010125023e38f850c80eb1acc355808f014a01d404e40a5811e1acc355871b015a027403880a4815b00fc0388093013a090c360842d0c6e02b4000836b06a2438c05786b30d72143403c814d0b9902be0008243095a121416e40ad80060f4c31a862506e60a0c237856a813b3424047c03f010e16d404984291ee1021e01f87170fcd01c62d4803f807e31c2020c041013a0c1a034c2230442392a01fc4d9007d015e76a85991da500fe02b8069007e001c0458071010e2982038c007011d015e057805700d249cc00386b30b921aac38c8685015a00040f88070815f01a401f8007015a02bc047c08f14c102b602b803f2491015e05680570117022c70585971c1d022e2ce856c80430214001803707a60c0401087790d521e643b38d290116)) (q (ReplayFast.packedGroup 6 0x1c01988d6806b0094304860b0e221c4c0ea802b8096013434540258952194497f8629006e08e4235802500ca007c1f4803f0daa4942012d2ff095218a401b823901ca009437a80430d5e00e408c926b01060bc432886870ce618cc0d8802b007606ac5088a1706f2055c7d790891fa9009601c92ff095218a401b823901ca194423586870ce6010401a9279004a0b641ee82c90e41009693d83e9004a48f201ac0e50069010e38c80b70e35010697f84a90c5200dc11c865108d6019400f803f24f20fa201fc06100c601943b54039a5fe12a431480370472194423585bd0a12141c01c8063003e10943b5806a80734bfc25480370b7a142428386fb0c5208e4328846b01ca0f7411d927907d200948e84037895249ac00440338eae2362018c58d011900be0038a60805b193c3978e591b16157c98a86d700420bd2014c5c10dd20ccc44040278b52000a011c7571459000e00180230ab6001c51040038afa001c011855f0a5e00a42bb8a2d005a009c50b8003096e15ec3bd8654805b28b42bd86d30a5202fc2bb802d096e00bc01886f506d61c6438e8be30c120c841bd8115142219a40198a3f208e2922019c0b5042229ba018c4b70bee0dec92f8a3f14ae1984708402f817e14a451b8a3316a21b94333925f07e237e41ba8381016202cc508402d946a293c5328a5d06f61b8c25c925e8053001c011855f0ab614bc0178a2d0052083c32780bf04ba072c259857b1a4e00545088a19005a37b2017c007145a008c003855f005202fc50e8577143228541bf8a1f144e198410840298eb628a2013c75b14cd008e2d580088003000413c40218002147200ac00120c100460008088801f000417f400b80023a42004c09f0ab200240058a790afa15643ab8a7a801715f4004809f00222a4c00a8a3b06f629a425b852f001619446f8857b001e2a3200ac00b14d212dc549852f0ca237c42bd8a8d14b61b8c33084351b86497c41d8375070228442bb825b0ce6074c53940118eae0024516400f8dc6497c52d400d8ca237c2005c22f010e0c22004c5930aee0022002c5930011000e36d86e514e10006000800b01ba0012000c0110002002c02880048003000c000800b000a18b431286870d1210a492983b28007002c0008005004227c2000c0110016001400183d300021bc4006826b00223b440018da909923b541e986e1007e18b42e185c9263643943818e29198d003600183d300221bc4002803f004d0006005800d002a00440078d511da2000c6d484c91daa00fc00087032529003e0088ed1000636a4264800521760006000803f0b8a170c0088ed500660014359862d025e0aea006c01100160014010800d1a7e36a2006c011001a354401f8003001e114476686851a3239841de8e7e801f004476880030992001c520400d807e1ae4002862d02ed002e00580050022000c1e98022801700142d8801103a200440058005007e18d401889571ae615bc07f923f00ba16cc03a82150ea63182005c0050022000c1e9800d1daa003c00580238b661bc2007c5b10009002e008800b1aa2003c00ace770009003e0088ed1000a000c6d484c900aa11442d98ecc801b004400183d3002a003c378800c802b00fc00285bb00b100362c980050022000c7688411001635440078ecd08a2034c24d881b10321fd4565800d232648ec6d4808102263792006c00b000a39dc0088d511da21aac8da8005000636a401c84c9027e064c006400f8b660012006c0110d5600fc2e285c3236a164c2e38c5d18b6317c63086c90c821cec4469159001a0fbc92289e500e100360088ed1000a000c76183c307b6067c181400b8006004476886ab236a001401f823d247e36a46f284c9001605f45338a690ea6016a005c011000a18b43128e970e1243b2002c011007e000c1e985c30b8a1724024800500c60134027802f0016383c4c38e1313ba27ac85681f3000227ec2a788d2801700143f5800500c201940248011007e1454014804100ea014c2cc89a8800b004400183d300161bc40028429009200fc6c28003001e010c7098413000a00441e9800b0de210a42258037009200fc31a86250b8a171c6c48515099604c40ac814d1be600346d7864704620ab400a80730245003e0078049006e16740038022801f003c2ce8036801f004400183d300161b840248005006e112c3788429001e33cc01f82e3008600442688085083a379c3f484e31b99010e01f80051ba6347a007c011007e000c7568515008a053420e8dab1b9a0a7424c400b809200dc023803f0b861714019800b0a9a1514021800e808f00dc0028049002200fc2858e8d1d5a011470980471d9e4c5c2bf80a8808f00fc001844f0b361a6a01bc0111c1e02140028049007e000c1e9850b1d1a3ab42688047006e01ec21486f1009200fc2e285c300223ab40228ed500663b340018057000e0b341ec849308a229540378d50806f000c00880451daa104c01b85c50b9204c40a98159029a36a473f8dcb01e608c40d482f105ee085c7224057800e00fc00185c314960f645434047800a011c024803f00223ab40228ed5000e010a023c011000a012401f8ead008a3b542e285c3006600fc0088e0f039e299a022c03f18f5010e2e185c51959003e01f8a66801701542a482cd007e292a002c011009200fc2e285c3000a) (ReplayFast.packedGroup 4 0x1bb427885310e8e289c05f800c802f1d6c51640158eae28aa008c7550011000e2da8002801f15f4018400980622a143ab8009150500363b2800b800e28a2004c08d0b1a00bc542825f04e602fc2978a7f0dc6160c53a84b70012162c5294009893e497c518837b041e28e2002c64f002900062bb857d001e002c01286090c1612a4006926b003a001400485090e1a1c4438b800100220f740ea8399014e0632004c4a9000200440ea80088023006402f88b511a622f446c88c7219e0e141e78a108003194421b8671121e004400091d0801f0094301803705e9002e00580250c0612a49358017001e002200bc5ad00160094304860309521944155400f8b520bd2005c01700660094254801d004216f401585590aee1c4c030805f0036007c37a86090c16130c007800b007a1f7a010c0171172013400d801f009600cc37a80250c0617bc254800d24d600742809241218a10941888d0d05be0b9462192bd004e16a4254865124ca06440109314804f235c46388d311a2230c45e86cd0051005e012926b095200cc305803500121c4428080e5262a1bd43019241004e49941e4800b002e0ed2004c0090b7900d6935800907e500ce01286090c1607542d6802500c200cc98a80e3095210e493240338dea0094304860b006a0f5c33f926b250e))) (q (q (ReplayFast.packedGroup 3 0x19c40068a21003200240098a2b04e615cc01686050016287c50c8a1d1cbe289200cc00f003100360098a2b002e002c139855b0019005e00780168027008c007c58d143e4a2450a86ed001e163c50d8013142249b435386ef0dee161c0058a27144213d43a3852f0a6a46d45154013801e163450f858f14364a2450a86ed0036289c1f8801310ae20a485b8a1c8037163c50d866b001e4a2450a858d22c60e542c38a171442093c00d8a19047e002c19d8a1c80371cb42c68a1f0a6620fc3b9915b0f06455c51283532182055a006c009001a00663ae8a2c801b2874004858f0b1a4a2450d8a1f142a00342c38a20801b) (ReplayFast.packedGroup 2 0x3c5168013145600141398d270a5e127c12e8a14802b003c5168015001e28b41c08009801e28b40018a1b0cce0034510875d0eb60024005926b0aee286450e8211143d000e00c800f0036000c0068a21145a19c40098a2b0c9e157c3438a1d143217bc1478a250712007200cc019001100763ad800a8037)) (q (ReplayFast.packedGroup 1 0x2c0018001145649ac00c4001802e002c001800f145a000400840038006005c00540038006287c2bb80188007003451084b909a2000c00a8a111436) (ReplayFast.packedGroup 0 0x38001142e003c516837b0eae00245154001802e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27233 : (runProg 6 (evenMask 217) (s27233,get4 s27233 0) p27233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  intro h26 h32 h64 h78 h79 h90 h96 h106 h111 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27233 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z7388,(R u1 Z4 1)⟩,⟨Z935,Z4722,Z935,Z935⟩,⟨Z1816,Z5508,Z1816,Z1816⟩,⟨(R u120 Z2699 120),Z6320,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u1 Z180 1),Z3866,Z7707,(R u1 Z180 1)⟩,⟨Z1114,(R Z4886 u78 78),Z1114,Z1114⟩,⟨(R Z2003 u47 47),(R Z5709 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u120 Z2895 120),Z6520,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4206,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,Z5256,Z1372,Z1372⟩,⟨Z2274,Z5838,Z2274,Z2274⟩,⟨Z3066,Z6769,Z3066,Z3066⟩⟩,⟨⟨Z660,Z4488,Z660,Z660⟩,⟨(R u32 Z1562 32),(R (R (R Z5377 u26 26) u90 90) u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 Z2439 111),Z6088,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3357,Z7058,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,Z7440,(R u65 Z28 65)⟩,⟨(R u4 Z976 4),(R (R (R Z4791 u26 26) u78 78) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R Z5549 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2736 53),Z6370,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z251,Z3889,Z251,Z251⟩,⟨Z1137,(R (R Z5080 u26 26) u90 90),Z1137,Z1137⟩,⟨(R u120 Z2062 120),Z5740,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2927 57),Z6578,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z517,(R (R Z4266 u26 26) u90 90),Z517,Z517⟩,⟨Z1430,Z5292,Z1430,Z1430⟩,⟨(R Z2321 u47 47),Z5872,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3103 u128 128),Z6807,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4558 u106 106),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1609 32),(R (R Z5396 u26 26) u90 90),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2472,Z6142,Z2472,Z2472⟩,⟨Z3422,Z7107,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3756,Z7475,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4839 u78 78) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1911 117),Z5576,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2758 53),Z6428,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z4011 u78 78) u106 106),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1180,(R Z5148 u106 106),Z1180,Z1180⟩,⟨(R u121 Z2128 121),(R Z5769 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2943 121),Z6636,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4334,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1476,(R (R Z5325 u26 26) u90 90),Z1476,Z1476⟩,⟨Z2357,Z5996,Z2357,Z2357⟩,⟨(R Z3205 u128 128),Z6849,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4610,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5422,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6206,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3498,Z7158,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3803,Z7638,(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),(R (R Z4861 u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1961,(R Z5670 u106 106),Z1961,Z1961⟩,⟨(R u53 Z2817 53),Z6478,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4130,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1248 57),(R (R Z5200 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2221 111),Z5804,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z3003 57),Z6732,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z619,Z4392,Z619,Z619⟩,⟨(R u32 Z1514 32),(R (R Z5358 u26 26) u90 90),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2395 u106 106),Z6050,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u64 (R u32 Z3277 32) 64),Z6940,(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4666,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1739,Z5478,Z1739,Z1739⟩,⟨Z2635,Z6270,Z2635,Z2635⟩,⟨Z3579,Z7297,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3671,Z7404,(R u1 Z13 1)⟩,⟨Z942,Z4730,Z942,Z942⟩,⟨(R u4 Z1825 4),Z5524,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2709 120),Z6328,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u65 Z207 65),Z3875,Z7723,(R u65 Z207 65)⟩,⟨Z1119,(R Z4892 u78 78),Z1119,Z1119⟩,⟨(R u111 Z2012 111),(R Z5715 u106 106),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R (R u120 Z2907 120) u128 128),Z6538,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z440,Z4226,Z440,Z440⟩,⟨Z1384,Z5266,Z1384,Z1384⟩,⟨Z2287,Z5846,Z2287,Z2287⟩,⟨Z3072,Z6775,Z3072,Z3072⟩⟩,⟨⟨Z664,Z4510,Z664,Z664⟩,⟨Z1571,(R (R Z5382 u26 26) u90 90),Z1571,Z1571⟩,⟨(R u111 Z2444 111),Z6110,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3375,Z7064,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,Z7448,(R u65 Z32 65)⟩,⟨(R u4 Z984 4),(R (R (R Z4796 u26 26) u78 78) u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),Z5556,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2740 117),Z6386,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z3978 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1156,(R (R Z5086 u26 26) u90 90),Z1156,Z1156⟩,⟨(R u120 Z2070 120),(R Z5754 u106 106),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2931 121),Z6594,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4286 u26 26) u90 90),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1445 u96 96),Z5302,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u111 Z2334 111),Z5958,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6821,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4564 u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u64 (R u32 Z1613 32) 64),(R (R Z5401 u26 26) u90 90),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u111 Z2481 111),Z6154,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3428,Z7120,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3778,Z7499,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4844 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1919,Z5586,Z1919,Z1919⟩,⟨(R u53 Z2762 53),Z6442,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4018 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1187 32),Z5162,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2151,(R Z5781 u106 106),Z2151,Z2151⟩,⟨(R u57 Z2948 57),Z6654,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4344,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1495,(R (R Z5331 u26 26) u90 90),Z1495,Z1495⟩,⟨Z2361,Z6004,Z2361,Z2361⟩,⟨Z3209,Z6859,Z3209,Z3209⟩⟩,⟨⟨Z758,Z4624,Z758,Z758⟩,⟨(R u65 Z1694 65),(R Z5444 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6214,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3505,Z7173,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3809,Z7655,(R u68 Z165 68)⟩,⟨Z1088,(R (R Z4866 u78 78) u106 106),Z1088,Z1088⟩,⟨Z1968,Z5680,Z1968,Z1968⟩,⟨(R u53 Z2821 53),Z6495,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4158,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1277 121),(R (R Z5207 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2232 111),Z5814,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z3013 57),Z6737,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4400,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1535,(R (R (R Z5363 u26 26) u90 90) u106 106),Z1535,Z1535⟩,⟨(R (R Z2399 u78 78) u106 106),Z6058,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3317,Z6976,Z3317,Z3317⟩⟩,⟨⟨Z877,Z4674,Z877,Z877⟩,⟨(R Z1762 u106 106),Z5485,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2660,Z6294,Z2660,Z2660⟩,⟨Z3591,Z7302,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,Z7419,(R u65 Z20 65)⟩,⟨Z961,(R (R (R Z4768 u26 26) u78 78) u90 90),Z961,Z961⟩,⟨(R u4 Z1833 4),Z5533,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2722 53),Z6336,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3879,Z7744,(R u65 Z218 65)⟩,⟨Z1124,(R Z4902 u78 78),Z1124,Z1124⟩,⟨Z2030,Z5723,Z2030,Z2030⟩,⟨(R (R u120 Z2911 120) u128 128),Z6548,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨(R Z466 u26 26),Z4242,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1391,(R Z5270 u106 106),Z1391,Z1391⟩,⟨(R Z2292 u106 106),Z5854,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3092,Z6782,Z3092,Z3092⟩⟩,⟨⟨Z668,Z4520,Z668,Z668⟩,⟨(R u79 Z1593 79),(R (R Z5387 u26 26) u90 90),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u111 Z2448 111),Z6122,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3385,Z7073,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3729,Z7461,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R Z4806 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),Z5563,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),Z6410,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z281,(R (R (R Z3988 u26 26) u78 78) u90 90),Z281,Z281⟩,⟨Z1161,Z5108,Z1161,Z1161⟩,⟨Z2078,(R Z5759 u106 106),Z2078,Z2078⟩,⟨(R u121 Z2935 121),Z6608,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z546,(R (R Z4306 u26 26) u90 90),Z546,Z546⟩,⟨Z1464,(R (R Z5313 u26 26) u90 90),Z1464,Z1464⟩,⟨Z2349,Z5972,Z2349,Z2349⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6829,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z4586 u106 106),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u32 Z1617 32),(R (R Z5407 u26 26) u90 90),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u111 Z2487 111),Z6176,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3458,Z7129,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3786,Z7518,(R u4 Z144 4)⟩,⟨(R u117 Z1053 117),(R Z4851 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1937,Z5661,Z1937,Z1937⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6456,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4028 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1209,Z5176,Z1209,Z1209⟩,⟨Z2189,(R Z5788 u106 106),Z2189,Z2189⟩,⟨(R u57 Z2954 57),Z6674,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4364,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1499,(R (R Z5335 u26 26) u90 90),Z1499,Z1499⟩,⟨Z2365,Z6014,Z2365,Z2365⟩,⟨(R Z3259 u128 128),Z6886,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z780 u15 15),Z4642,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1706,Z5462,Z1706,Z1706⟩,⟨Z2585,Z6236,Z2585,Z2585⟩,⟨Z3531,Z7198,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3835,Z7663,(R u68 Z169 68)⟩,⟨Z1100,(R Z4873 u78 78),Z1100,Z1100⟩,⟨Z1974,Z5692,Z1974,Z1974⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6504,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z387,Z4178,Z387,Z387⟩,⟨Z1341,Z5221,Z1341,Z1341⟩,⟨Z2243,Z5821,Z2243,Z2243⟩,⟨(R u121 Z3027 121),Z6743,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4416,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5367 u26 26) u90 90),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6070,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3333,Z7027,Z3333,Z3333⟩⟩,⟨⟨(R Z911 u90 90),Z4688,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1782,Z5492,Z1782,Z1782⟩,⟨Z2668,Z6304,Z2668,Z2668⟩,⟨Z3596,Z7349,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,Z7430,(R u65 Z24 65)⟩,⟨Z968,(R (R (R Z4787 u26 26) u78 78) u90 90),Z968,Z968⟩,⟨(R u4 Z1838 4),Z5541,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),Z6362,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z243,Z3883,Z7823,Z243⟩,⟨Z1128,Z5072,Z1128,Z1128⟩,⟨(R Z2055 u56 56),Z5731,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2920 57),Z6562,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4252,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u32 Z1401 32),Z5283,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2316 u47 47),Z5862,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3099 u128 128),Z6788,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z672,Z4546,Z672,Z672⟩,⟨Z1597,(R (R Z5391 u26 26) u90 90),Z1597,Z1597⟩,⟨Z2467,Z6132,Z2467,Z2467⟩,⟨Z3413,Z7080,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3737,Z7468,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4819 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),Z5567,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2749 117),Z6418,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z304,(R Z3996 u78 78),Z304,Z304⟩,⟨Z1176,Z5114,Z1176,Z1176⟩,⟨(R u57 Z2095 57),(R Z5765 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2939 121),Z6622,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4311 u26 26) u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1472,(R (R Z5320 u26 26) u90 90),Z1472,Z1472⟩,⟨Z2353,Z5986,Z2353,Z2353⟩,⟨(R u64 Z3174 64),Z6839,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u79 Z745 79),Z4598,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u64 (R u32 Z1622 32) 64),(R (R Z5415 u26 26) u90 90),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2495,Z6190,Z2495,Z2495⟩,⟨Z3488,Z7139,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3792,Z7601,(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),(R Z4856 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1949,(R Z5665 u106 106),Z1949,Z1949⟩,⟨(R u117 Z2786 117),Z6464,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4048 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u120 Z1221 120),Z5192,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2212 u47 47),Z5797,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2999,Z6719,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z592 68),Z4380,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1504 32),(R (R Z5352 u26 26) u90 90),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2376,Z6036,Z2376,Z2376⟩,⟨(R u64 Z3270 64),Z6904,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4652,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,(R Z5471 u106 106),Z1729,Z1729⟩,⟨Z2608,Z6250,Z2608,Z2608⟩,⟨Z3543,Z7274,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3854,Z7692,(R u68 Z173 68)⟩,⟨Z1105,(R Z4881 u78 78),Z1105,Z1105⟩,⟨Z1984,Z5705,Z1984,Z1984⟩,⟨(R u117 Z2847 117),Z6512,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4190 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1355,Z5232,Z1355,Z1355⟩,⟨Z2264,Z5829,Z2264,Z2264⟩,⟨(R u121 Z3038 121),Z6760,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z656,(R Z4474 u106 106),Z656,Z656⟩,⟨(R u32 Z1555 32),(R (R (R Z5373 u26 26) u90 90) u106 106),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 Z2435 111),Z6080,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3351,Z7049,Z3351,Z3351⟩⟩,⟨⟨(R Z916 u90 90),Z4702,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1805,Z5498,Z1805,Z1805⟩,⟨(R Z2692 u56 56),Z6312,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3635,Z7358,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z7398,(R u1 Z5 1)⟩,⟨Z938,Z4724,Z938,Z938⟩,⟨Z1817,Z5521,Z1817,Z1817⟩,⟨(R u120 Z2703 120),Z6322,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u1 Z186 1),Z3868,Z7708,(R u1 Z186 1)⟩,⟨Z1116,(R Z4887 u78 78),Z1116,Z1116⟩,⟨(R u111 Z2005 111),(R Z5710 u106 106),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u120 Z2901 120),Z6526,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4214 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,Z5257,Z1373,Z1373⟩,⟨Z2276,Z5841,Z2276,Z2276⟩,⟨(R u64 Z3069 64),Z6770,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z661,Z4494,Z661,Z661⟩,⟨Z1564,(R (R (R Z5379 u26 26) u90 90) u106 106),Z1564,Z1564⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6094,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3359,Z7059,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,Z7442,(R u65 Z29 65)⟩,⟨(R u4 Z978 4),(R (R (R Z4792 u26 26) u78 78) u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),(R Z5550 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2737 117),Z6372,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z254,Z3903,Z254,Z254⟩,⟨Z1141,(R (R Z5081 u26 26) u90 90),Z1141,Z1141⟩,⟨(R u120 Z2064 120),Z5751,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2928 57),Z6580,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R (R Z4274 u26 26) u90 90) u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R Z1441 u90 90) u96 96),Z5296,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u111 Z2322 111),Z5927,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R Z3104 u128 128),Z6814,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4561 u106 106),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u64 (R u32 Z1610 32) 64),(R (R Z5397 u26 26) u90 90),(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u64 Z2473 64),Z6146,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3424,Z7110,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3759,Z7479,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4841 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1913 117),Z5580,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2759 53),Z6430,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z330,(R (R Z4012 u78 78) u106 106),Z330,Z330⟩,⟨Z1181,(R Z5154 u106 106),Z1181,Z1181⟩,⟨(R Z2131 u106 106),(R Z5772 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2944 121),Z6638,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4336,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1478,(R (R Z5326 u26 26) u90 90),Z1478,Z1478⟩,⟨Z2358,Z5998,Z2358,Z2358⟩,⟨(R Z3206 u128 128),Z6850,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4616,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u1 Z1663 1),Z5424,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6208,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3500,Z7159,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3805,Z7639,(R u68 Z162 68)⟩,⟨Z1070,(R (R Z4862 u78 78) u106 106),Z1070,Z1070⟩,⟨Z1963,(R Z5671 u106 106),Z1963,Z1963⟩,⟨(R u53 Z2818 53),Z6480,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4142,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1251 57),(R (R Z5201 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u111 Z2222 111),Z5806,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z3010 57),Z6733,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4394,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1515 32),(R (R Z5360 u26 26) u90 90),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6052,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u64 (R u32 Z3280 32) 64),Z6941,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩,⟨⟨Z859,Z4668,Z859,Z859⟩,⟨Z1744,Z5479,Z1744,Z1744⟩,⟨Z2639,Z6274,Z2639,Z2639⟩,⟨Z3581,Z7298,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3674,Z7407,(R u1 Z14 1)⟩,⟨Z952,Z4732,Z952,Z952⟩,⟨(R u4 Z1827 4),Z5525,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2710 120),Z6330,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u65 Z208 65),Z3876,Z7728,(R u65 Z208 65)⟩,⟨Z1120,(R Z4895 u78 78),Z1120,Z1120⟩,⟨(R u111 Z2014 111),(R Z5716 u106 106),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u120 Z2908 120),Z6542,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z461 u26 26),Z4228,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1388,Z5267,Z1388,Z1388⟩,⟨(R Z2289 u106 106),Z5850,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3076,Z6779,Z3076,Z3076⟩⟩,⟨⟨Z665,Z4512,Z665,Z665⟩,⟨Z1590,(R (R Z5383 u26 26) u90 90),Z1590,Z1590⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6112,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨Z3376,Z7070,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,Z7449,(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R (R (R Z4797 u26 26) u78 78) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),Z5557,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2741 117),Z6394,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z3982 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1157,(R (R Z5087 u26 26) u90 90),Z1157,Z1157⟩,⟨(R u120 Z2072 120),(R Z5755 u106 106),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2932 121),Z6602,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z535,(R (R Z4288 u26 26) u90 90),Z535,Z535⟩,⟨(R (R Z1446 u90 90) u96 96),Z5306,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u111 Z2336 111),Z5962,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6823,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4570 u106 106),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u32 Z1614 32),(R (R Z5402 u26 26) u90 90),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u111 Z2482 111),Z6162,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3430,Z7123,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3780,Z7501,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4846 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1924,(R Z5653 u106 106),Z1924,Z1924⟩,⟨(R u53 Z2763 53),Z6450,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4022 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1190 32),Z5163,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2154,(R Z5782 u106 106),Z2154,Z2154⟩,⟨(R u57 Z2949 57),Z6656,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4346,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1496,(R (R Z5332 u26 26) u90 90),Z1496,Z1496⟩,⟨Z2362,Z6006,Z2362,Z2362⟩,⟨Z3211,Z6869,Z3211,Z3211⟩⟩,⟨⟨(R u32 Z772 32),Z4630,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u65 Z1698 65),Z5452,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z6218,Z2560,Z2560⟩,⟨Z3527,Z7191,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3823,Z7656,(R u68 Z166 68)⟩,⟨Z1093,(R (R Z4867 u78 78) u106 106),Z1093,Z1093⟩,⟨Z1971,Z5685,Z1971,Z1971⟩,⟨(R u53 Z2822 53),Z6496,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4162,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),Z5208,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2234 111),Z5815,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z3014 57),Z6738,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4402,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5364 u26 26) u90 90),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6060,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3319,Z6978,Z3319,Z3319⟩⟩,⟨⟨(R Z885 u26 26),Z4676,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1763 u106 106),Z5487,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2661,Z6298,Z2661,Z2661⟩,⟨Z3593,Z7303,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,Z7423,(R u65 Z21 65)⟩,⟨Z964,(R Z4777 u78 78),Z964,Z964⟩,⟨(R u4 Z1834 4),Z5535,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2724 53),Z6342,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3880,Z7759,(R u65 Z219 65)⟩,⟨Z1125,(R Z4903 u78 78),Z1125,Z1125⟩,⟨Z2032,Z5724,Z2032,Z2032⟩,⟨(R u57 Z2916 57),Z6550,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4246,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1392,(R Z5275 u106 106),Z1392,Z1392⟩,⟨Z2293,Z5855,Z2293,Z2293⟩,⟨Z3093,Z6783,Z3093,Z3093⟩⟩,⟨⟨Z669,Z4526,Z669,Z669⟩,⟨Z1594,(R (R Z5388 u26 26) u90 90),Z1594,Z1594⟩,⟨Z2454,Z6124,Z2454,Z2454⟩,⟨Z3386,Z7076,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3732,Z7462,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R Z4815 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),Z5564,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2745 117),Z6412,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z291,(R Z3990 u78 78),Z291,Z291⟩,⟨Z1163,Z5109,Z1163,Z1163⟩,⟨Z2083,(R Z5760 u106 106),Z2083,Z2083⟩,⟨(R u121 Z2936 121),Z6610,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4308 u26 26) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1469,(R (R (R Z5317 u26 26) u90 90) u106 106),Z1469,Z1469⟩,⟨Z2350,Z5974,Z2350,Z2350⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6831,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4588 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1618 32),(R (R Z5409 u26 26) u90 90),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u111 Z2489 111),Z6178,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3469,Z7131,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3787,Z7535,(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),(R Z4852 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1939,Z5662,Z1939,Z1939⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6458,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4032 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1211,Z5181,Z1211,Z1211⟩,⟨Z2193,Z5789,Z2193,Z2193⟩,⟨(R u121 Z2973 121),Z6682,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4366,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1500,(R (R Z5337 u26 26) u90 90),Z1500,Z1500⟩,⟨Z2366,Z6022,Z2366,Z2366⟩,⟨(R u64 Z3265 64),Z6896,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u79 Z791 79),Z4646,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1712,Z5463,Z1712,Z1712⟩,⟨Z2602,Z6238,Z2602,Z2602⟩,⟨Z3534,Z7233,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3837,Z7673,(R u68 Z170 68)⟩,⟨Z1101,(R Z4874 u78 78),Z1101,Z1101⟩,⟨Z1975,Z5699,Z1975,Z1975⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6506,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4182,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1346,(R Z5225 u106 106),Z1346,Z1346⟩,⟨Z2245,Z5822,Z2245,Z2245⟩,⟨(R u121 Z3028 121),Z6744,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z653,Z4418,Z653,Z653⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R Z5370 u26 26) u90 90),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u111 Z2432 111),Z6072,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3337,Z7038,Z3337,Z3337⟩⟩,⟨⟨Z913,Z4690,Z913,Z913⟩,⟨Z1787,Z5493,Z1787,Z1787⟩,⟨Z2669,Z6306,Z2669,Z2669⟩,⟨Z3613,Z7353,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,Z7434,(R u65 Z25 65)⟩,⟨Z969,(R (R (R Z4788 u26 26) u78 78) u90 90),Z969,Z969⟩,⟨(R u68 Z1848 68),(R Z5542 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),Z6364,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z248,Z3884,Z248,Z248⟩,⟨Z1129,(R (R Z5074 u26 26) u90 90),Z1129,Z1129⟩,⟨(R Z2056 u56 56),Z5733,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2921 57),Z6564,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z493,(R (R Z4254 u26 26) u90 90),Z493,Z493⟩,⟨Z1404,Z5284,Z1404,Z1404⟩,⟨(R Z2318 u47 47),Z5866,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3100 u128 128),Z6789,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z676,Z4548,Z676,Z676⟩,⟨(R u79 Z1598 79),(R (R Z5392 u26 26) u90 90),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2469,Z6134,Z2469,Z2469⟩,⟨Z3417,Z7087,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3738,Z7469,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4824 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1905 117),Z5570,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2750 117),Z6422,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4004 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1177,Z5136,Z1177,Z1177⟩,⟨(R u121 Z2123 121),(R Z5766 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),Z6630,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4312 u26 26) u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1473,(R (R Z5321 u26 26) u90 90),Z1473,Z1473⟩,⟨Z2354,Z5988,Z2354,Z2354⟩,⟨Z3183,Z6842,Z3183,Z3183⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4600,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u32 Z1623 32),(R (R Z5416 u26 26) u90 90),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2498,Z6194,Z2498,Z2498⟩,⟨Z3489,Z7140,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3794,Z7619,(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),(R Z4857 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1952,(R Z5666 u106 106),Z1952,Z1952⟩,⟨(R u117 Z2787 117),Z6470,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4122,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u120 Z1224 120),(R (R Z5194 u26 26) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2215 u47 47),Z5800,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3000 57),Z6725,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z595,(R Z4382 u106 106),Z595,Z595⟩,⟨Z1508,(R (R Z5354 u26 26) u90 90),Z1508,Z1508⟩,⟨Z2377,Z6042,Z2377,Z2377⟩,⟨(R u64 (R u32 Z3271 32) 64),Z6913,(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4654,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,(R Z5472 u106 106),Z1734,Z1734⟩,⟨Z2611,Z6254,Z2611,Z2611⟩,⟨Z3546,Z7279,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3860,Z7693,(R u68 Z174 68)⟩,⟨Z1107,(R Z4882 u78 78),Z1107,Z1107⟩,⟨Z1987,Z5706,Z1987,Z1987⟩,⟨(R u117 Z2848 117),Z6513,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4194,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z5233,Z1358,Z1358⟩,⟨Z2266,Z5830,Z2266,Z2266⟩,⟨(R u121 Z3040 121),Z6764,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z657,(R Z4476 u106 106),Z657,Z657⟩,⟨(R u32 Z1557 32),(R (R (R Z5374 u26 26) u90 90) u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6082,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3352,Z7053,Z3352,Z3352⟩⟩,⟨⟨Z917,Z4704,Z917,Z917⟩,⟨Z1813,Z5500,Z1813,Z1813⟩,⟨(R u120 Z2693 120),Z6314,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3637,Z7373,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,Z7399,(R u1 Z6 1)⟩,⟨Z940,Z4726,Z940,Z940⟩,⟨Z1818,(R Z5522 u106 106),Z1818,Z1818⟩,⟨Z2706,Z6324,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z202 65),Z3873,Z7714,(R u65 Z202 65)⟩,⟨Z1117,(R Z4888 u78 78),Z1117,Z1117⟩,⟨(R u111 Z2008 111),(R Z5711 u106 106),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u120 Z2904 120),Z6534,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4218,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1374,(R Z5258 u106 106),Z1374,Z1374⟩,⟨Z2278,Z5842,Z2278,Z2278⟩,⟨(R u64 Z3070 64),Z6773,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z662,Z4502,Z662,Z662⟩,⟨Z1566,(R (R (R Z5380 u26 26) u90 90) u106 106),Z1566,Z1566⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6102,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3372,Z7062,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,Z7444,(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R (R (R Z4793 u26 26) u78 78) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),Z5552,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2738 117),Z6378,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z264,Z3907,Z264,Z264⟩,⟨Z1146,(R (R Z5082 u26 26) u90 90),Z1146,Z1146⟩,⟨(R u120 Z2066 120),Z5752,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2929 57),Z6582,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4282 u26 26) u90 90),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5297,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u111 Z2323 111),Z5954,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3105,Z6818,Z3105,Z3105⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z4562 u106 106),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u32 Z1611 32),(R (R Z5398 u26 26) u90 90),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u64 Z2474 64),Z6148,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3425,Z7112,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3763,Z7484,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4842 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1914 117),Z5584,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2760 53),Z6434,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z334,(R Z4014 u78 78),Z334,Z334⟩,⟨Z1182,(R Z5155 u106 106),Z1182,Z1182⟩,⟨Z2147,(R Z5773 u106 106),Z2147,Z2147⟩,⟨(R u121 Z2945 121),Z6640,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4340,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1479,(R (R Z5328 u26 26) u90 90),Z1479,Z1479⟩,⟨Z2359,Z6000,Z2359,Z2359⟩,⟨(R Z3207 u128 128),Z6851,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4620,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u65 Z1689 65),Z5428,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6210,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3501,Z7163,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3806,Z7641,(R u68 Z163 68)⟩,⟨Z1076,(R (R Z4863 u78 78) u106 106),Z1076,Z1076⟩,⟨Z1965,Z5675,Z1965,Z1965⟩,⟨(R u53 Z2819 53),Z6486,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4150 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1274 121),(R (R Z5205 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2224,Z5809,Z2224,Z2224⟩,⟨(R u57 Z3011 57),Z6734,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4396,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1516 32),(R (R Z5361 u26 26) u90 90),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6054,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u64 (R u32 Z3283 32) 64),Z6942,(R u64 (R u32 Z3283 32) 64),(R u64 (R u32 Z3283 32) 64)⟩⟩,⟨⟨Z864,Z4670,Z864,Z864⟩,⟨(R Z1760 u106 106),Z5480,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2648,Z6278,Z2648,Z2648⟩,⟨Z3585,Z7300,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,Z7411,(R u1 Z15 1)⟩,⟨Z954,(R (R (R Z4752 u26 26) u78 78) u90 90),Z954,Z954⟩,⟨(R u4 Z1828 4),Z5529,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2716,Z6332,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z212 65),Z3877,Z7737,(R u65 Z212 65)⟩,⟨Z1122,(R Z4896 u78 78),Z1122,Z1122⟩,⟨(R u111 Z2021 111),Z5717,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R (R u120 Z2909 120) u128 128),Z6544,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨Z462,Z4230,Z462,Z462⟩,⟨Z1389,(R Z5268 u106 106),Z1389,Z1389⟩,⟨(R Z2290 u106 106),Z5851,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3086,Z6780,Z3086,Z3086⟩⟩,⟨⟨Z666,(R Z4514 u106 106),Z666,Z666⟩,⟨(R u79 Z1591 79),(R (R Z5384 u26 26) u90 90),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6114,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3382,Z7071,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,Z7455,(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R (R (R Z4798 u26 26) u78 78) u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),Z5558,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),Z6402,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z3984 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1158,Z5099,Z1158,Z1158⟩,⟨(R u120 Z2073 120),(R Z5756 u106 106),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2933 121),Z6604,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4290 u26 26) u90 90),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1447,Z5311,Z1447,Z1447⟩,⟨Z2346,Z5966,Z2346,Z2346⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6825,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4578 u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u64 (R u32 Z1615 32) 64),(R (R Z5405 u26 26) u90 90),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u111 Z2484 111),Z6170,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3451,Z7124,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3782,Z7504,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1033 53),(R Z4847 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1925,Z5654,Z1925,Z1925⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6452,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4024 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1196 32),Z5164,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2157,(R Z5786 u106 106),Z2157,Z2157⟩,⟨(R u57 Z2951 57),Z6658,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4352,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1497,(R (R Z5333 u26 26) u90 90),Z1497,Z1497⟩,⟨Z2363,Z6008,Z2363,Z2363⟩,⟨(R Z3237 u47 47),Z6874,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z773,Z4638,Z773,Z773⟩,⟨(R u65 Z1700 65),Z5453,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z6226,Z2576,Z2576⟩,⟨Z3528,Z7196,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3830,Z7661,(R u68 Z167 68)⟩,⟨Z1097,(R Z4869 u78 78),Z1097,Z1097⟩,⟨Z1972,Z5686,Z1972,Z1972⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6498,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z379 68),Z4166,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),(R Z5212 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,Z5816,Z2239,Z2239⟩,⟨(R u57 Z3015 57),Z6739,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z644,Z4410,Z644,Z644⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5365 u26 26) u90 90),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u111 Z2428 111),Z6062,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3327,Z6988,Z3327,Z3327⟩⟩,⟨⟨(R Z888 u26 26),Z4682,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1764 u106 106),Z5488,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2665,Z6300,Z2665,Z2665⟩,⟨Z3594,Z7337,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,Z7424,(R u65 Z22 65)⟩,⟨Z966,(R (R (R Z4784 u26 26) u78 78) u90 90),Z966,Z966⟩,⟨(R u4 Z1836 4),Z5539,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),Z6350,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z225,Z3881,Z7787,Z225⟩,⟨Z1126,(R (R Z5057 u26 26) u90 90),Z1126,Z1126⟩,⟨Z2052,Z5725,Z2052,Z2052⟩,⟨(R u57 Z2917 57),Z6552,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4248,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1393,(R Z5276 u106 106),Z1393,Z1393⟩,⟨(R Z2294 u106 106),Z5856,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3094,Z6784,Z3094,Z3094⟩⟩,⟨⟨Z670,Z4528,Z670,Z670⟩,⟨(R u79 Z1595 79),(R (R Z5389 u26 26) u90 90),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2465,Z6126,Z2465,Z2465⟩,⟨Z3390,Z7077,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3733,Z7463,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4816 u78 78) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1885 53),Z5565,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2747 117),Z6414,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z3992 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1164,Z5112,Z1164,Z1164⟩,⟨(R u57 Z2086 57),(R Z5761 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2937 121),Z6612,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4309 u26 26) u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1470,(R (R Z5318 u26 26) u90 90),Z1470,Z1470⟩,⟨Z2351,Z5978,Z2351,Z2351⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6834,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z743 79),Z4590,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u64 (R u32 Z1619 32) 64),(R (R Z5410 u26 26) u90 90),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2491,Z6182,Z2491,Z2491⟩,⟨Z3470,Z7132,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3789,Z7574,(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),(R Z4853 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1942,(R Z5663 u106 106),Z1942,Z1942⟩,⟨(R u117 Z2784 117),Z6460,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4040 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u120 Z1212 120),Z5184,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2198,Z5795,Z2198,Z2198⟩,⟨(R u121 Z2974 121),Z6694,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4368,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1502 32),(R (R Z5338 u26 26) u90 90),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2367,Z6030,Z2367,Z2367⟩,⟨(R u64 Z3267 64),Z6897,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u79 Z793 79),Z4648,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1720,(R Z5466 u106 106),Z1720,Z1720⟩,⟨Z2605,Z6242,Z2605,Z2605⟩,⟨Z3538,Z7248,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3839,Z7678,(R u68 Z171 68)⟩,⟨Z1102,(R Z4876 u78 78),Z1102,Z1102⟩,⟨Z1976,Z5700,Z1976,Z1976⟩,⟨(R u117 Z2843 117),Z6508,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4186,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1347,Z5226,Z1347,Z1347⟩,⟨Z2248,Z5823,Z2248,Z2248⟩,⟨(R u121 Z3029 121),Z6746,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z654,Z4420,Z654,Z654⟩,⟨Z1553,(R (R Z5371 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u111 Z2433 111),Z6074,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3339,Z7042,Z3339,Z3339⟩⟩,⟨⟨(R Z914 u90 90),Z4692,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1788,Z5494,Z1788,Z1788⟩,⟨Z2680,Z6308,Z2680,Z2680⟩,⟨Z3620,Z7356,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3694,Z7436,(R u65 Z26 65)⟩,⟨Z970,(R (R (R (R Z4789 u26 26) u78 78) u90 90) u106 106),Z970,Z970⟩,⟨(R u68 Z1851 68),(R Z5544 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),Z6366,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z249,Z3885,Z249,Z249⟩,⟨Z1134,(R (R Z5077 u26 26) u90 90),Z1134,Z1134⟩,⟨(R u120 Z2059 120),Z5736,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2922 57),Z6570,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4258 u26 26) u90 90),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1418 u26 26),Z5285,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2319 u47 47),Z5867,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3101 u128 128),Z6791,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z678,Z4550,Z678,Z678⟩,⟨(R u79 Z1599 79),(R (R Z5394 u26 26) u90 90),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u64 Z2470 64),Z6136,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3418,Z7091,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3739,Z7470,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4825 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1907 117),Z5571,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2751 117),Z6424,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4008 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1178,Z5137,Z1178,Z1178⟩,⟨(R u121 Z2125 121),(R Z5767 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2941 121),Z6632,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4316,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1474,(R (R Z5322 u26 26) u90 90),Z1474,Z1474⟩,⟨Z2355,Z5990,Z2355,Z2355⟩,⟨Z3203,Z6843,Z3203,Z3203⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4602,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u64 (R u32 Z1624 32) 64),(R (R Z5417 u26 26) u90 90),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R Z2506 u128 128),Z6196,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3493,Z7141,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3799,Z7633,(R u68 Z159 68)⟩,⟨(R u117 Z1065 117),(R (R Z4859 u78 78) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1954,(R Z5667 u106 106),Z1954,Z1954⟩,⟨(R u117 Z2788 117),Z6474,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4126 u26 26) u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1229 u96 96),(R (R Z5196 u26 26) u90 90),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 Z2216 111),Z5801,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3001 57),Z6726,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z599,(R Z4384 u106 106),Z599,Z599⟩,⟨Z1509,(R (R Z5355 u26 26) u90 90),Z1509,Z1509⟩,⟨Z2382,Z6044,Z2382,Z2382⟩,⟨(R u64 (R u32 Z3274 32) 64),Z6917,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4656,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1736,Z5474,Z1736,Z1736⟩,⟨Z2623,Z6258,Z2623,Z2623⟩,⟨Z3550,Z7295,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z175,Z3861,Z7700,Z175⟩,⟨Z1110,(R Z4883 u78 78),Z1110,Z1110⟩,⟨(R Z1998 u47 47),Z5707,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u120 Z2891 120),Z6514,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4198,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1363,Z5234,Z1363,Z1363⟩,⟨Z2267,Z5836,Z2267,Z2267⟩,⟨(R u121 Z3041 121),Z6767,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z658,Z4482,Z658,Z658⟩,⟨(R u32 Z1558 32),(R (R (R Z5375 u26 26) u90 90) u106 106),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6084,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3353,Z7056,Z3353,Z3353⟩⟩,⟨⟨Z922,Z4706,Z922,Z922⟩,⟨Z1814,Z5502,Z1814,Z1814⟩,⟨(R u120 Z2697 120),Z6316,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3641,Z7383,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3651,Z7400,(R u1 Z12 1)⟩,⟨Z941,Z4728,Z941,Z941⟩,⟨(R u4 Z1822 4),Z5523,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2707,Z6326,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z206 65),Z3874,Z7719,(R u65 Z206 65)⟩,⟨Z1118,(R Z4891 u78 78),Z1118,Z1118⟩,⟨Z2010,(R Z5714 u106 106),Z2010,Z2010⟩,⟨(R (R u120 Z2906 120) u128 128),Z6536,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨Z436,Z4222,Z436,Z436⟩,⟨Z1375,Z5261,Z1375,Z1375⟩,⟨Z2285,Z5845,Z2285,Z2285⟩,⟨(R u64 Z3071 64),Z6774,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z663,Z4506,Z663,Z663⟩,⟨Z1568,(R (R (R Z5381 u26 26) u90 90) u106 106),Z1568,Z1568⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6106,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3373,Z7063,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,Z7447,(R u65 Z31 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4794 u26 26) u78 78) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),Z5553,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2739 117),Z6382,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z270,Z3970,Z270,Z270⟩,⟨Z1151,(R (R Z5083 u26 26) u90 90),Z1151,Z1151⟩,⟨(R u120 Z2068 120),(R Z5753 u106 106),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2930 121),Z6584,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4284 u26 26) u90 90),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5301,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u111 Z2325 111),Z5956,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6820,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4563 u106 106),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1612 32),(R (R Z5400 u26 26) u90 90),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2476 u47 47),Z6150,(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3427,Z7114,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3775,Z7492,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,(R Z4843 u78 78),Z1023,Z1023⟩,⟨(R u117 Z1917 117),Z5585,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2761 53),Z6436,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4016 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1184 32),(R Z5156 u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2149,(R Z5776 u106 106),Z2149,Z2149⟩,⟨(R u57 Z2947 57),Z6646,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4342,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1481,(R (R Z5329 u26 26) u90 90),Z1481,Z1481⟩,⟨Z2360,Z6002,Z2360,Z2360⟩,⟨(R Z3208 u128 128),Z6852,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u79 Z752 79),Z4622,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u65 Z1692 65),Z5429,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6212,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3503,Z7168,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3808,Z7648,(R u68 Z164 68)⟩,⟨Z1077,(R (R Z4865 u78 78) u106 106),Z1077,Z1077⟩,⟨Z1966,Z5679,Z1966,Z1966⟩,⟨(R u53 Z2820 53),Z6494,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4154,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1276 121),(R (R Z5206 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2226 111),Z5810,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z3012 57),Z6736,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4398,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1520,(R (R Z5362 u26 26) u90 90),Z1520,Z1520⟩,⟨(R Z2398 u78 78),Z6056,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u64 (R Z3285 u56 56) 64),Z6967,(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩,⟨⟨Z871,Z4672,Z871,Z871⟩,⟨Z1761,Z5481,Z1761,Z1761⟩,⟨Z2649,Z6286,Z2649,Z2649⟩,⟨Z3589,Z7301,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,Z7417,(R u1 Z18 1)⟩,⟨Z958,(R (R Z4758 u78 78) u106 106),Z958,Z958⟩,⟨(R u4 Z1831 4),Z5531,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),Z6334,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3878,Z7743,(R u65 Z213 65)⟩,⟨Z1123,(R Z4901 u78 78),Z1123,Z1123⟩,⟨Z2026,Z5718,Z2026,Z2026⟩,⟨(R (R u120 Z2910 120) u128 128),Z6546,(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R Z464 u26 26),Z4234,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1390,(R Z5269 u106 106),Z1390,Z1390⟩,⟨(R Z2291 u106 106),Z5852,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3087,Z6781,Z3087,Z3087⟩⟩,⟨⟨Z667,Z4518,Z667,Z667⟩,⟨Z1592,(R (R Z5385 u26 26) u90 90),Z1592,Z1592⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6118,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3384,Z7072,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3727,Z7457,Z35⟩,⟨(R u4 Z989 4),(R Z4799 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,Z5559,Z1871,Z1871⟩,⟨(R u117 Z2743 117),Z6406,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R (R Z3986 u26 26) u78 78) u90 90),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1160,Z5101,Z1160,Z1160⟩,⟨(R u120 Z2076 120),(R Z5758 u106 106),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2934 121),Z6606,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z543,(R (R Z4302 u26 26) u90 90),Z543,Z543⟩,⟨Z1450,Z5312,Z1450,Z1450⟩,⟨Z2348,Z5970,Z2348,Z2348⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6827,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4582 u106 106),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R (R Z5406 u26 26) u90 90),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u111 Z2485 111),Z6174,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3452,Z7128,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3784,Z7508,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4849 u78 78) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1935,Z5655,Z1935,Z1935⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6454,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4026 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1205 u56 56),Z5169,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2161,(R Z5787 u106 106),Z2161,Z2161⟩,⟨(R u57 Z2952 57),Z6666,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4358,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1498,(R (R Z5334 u26 26) u90 90),Z1498,Z1498⟩,⟨Z2364,Z6010,Z2364,Z2364⟩,⟨(R u111 Z3256 111),Z6879,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u32 Z774 32),Z4640,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u65 Z1703 65),Z5457,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,Z6234,Z2581,Z2581⟩,⟨Z3530,Z7197,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3833,Z7662,(R u68 Z168 68)⟩,⟨Z1098,(R Z4870 u78 78),Z1098,Z1098⟩,⟨Z1973,Z5691,Z1973,Z1973⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6502,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z384,Z4170,Z384,Z384⟩,⟨(R Z1282 u90 90),Z5215,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2242,Z5818,Z2242,Z2242⟩,⟨(R u121 Z3026 121),Z6742,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z645,Z4414,Z645,Z645⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5366 u26 26) u90 90),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u111 Z2430 111),Z6064,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3331,Z7005,Z3331,Z3331⟩⟩,⟨⟨Z903,Z4686,Z903,Z903⟩,⟨Z1765,Z5489,Z1765,Z1765⟩,⟨Z2666,Z6302,Z2666,Z2666⟩,⟨Z3595,Z7339,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,Z7428,(R u65 Z23 65)⟩,⟨Z967,(R (R (R Z4785 u26 26) u78 78) u90 90),Z967,Z967⟩,⟨(R u4 Z1837 4),Z5540,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),Z6358,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z228,Z3882,Z7792,Z228⟩,⟨Z1127,Z5070,Z1127,Z1127⟩,⟨(R Z2054 u56 56),Z5730,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2918 57),Z6554,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4250,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1394,Z5278,Z1394,Z1394⟩,⟨Z2295,Z5861,Z2295,Z2295⟩,⟨Z3098,Z6787,Z3098,Z3098⟩⟩,⟨⟨Z671,Z4542,Z671,Z671⟩,⟨(R u79 Z1596 79),(R (R Z5390 u26 26) u90 90),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u64 Z2466 64),Z6130,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3412,Z7078,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3735,Z7464,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4817 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1900 117),Z5566,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2748 117),Z6416,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z3994 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1172,Z5113,Z1172,Z1172⟩,⟨(R u57 Z2089 57),(R Z5762 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2938 121),Z6614,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4310 u26 26) u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1471,(R (R Z5319 u26 26) u90 90),Z1471,Z1471⟩,⟨Z2352,Z5982,Z2352,Z2352⟩,⟨Z3158,Z6837,Z3158,Z3158⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4594,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u64 (R u32 Z1621 32) 64),(R (R Z5411 u26 26) u90 90),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2493,Z6186,Z2493,Z2493⟩,⟨Z3471,Z7133,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3791,Z7597,(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),(R Z4854 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1945,(R Z5664 u106 106),Z1945,Z1945⟩,⟨(R u117 Z2785 117),Z6462,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4044 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u120 Z1218 120),Z5191,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2210 u47 47),Z5796,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2977 121),Z6716,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4374,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1503 32),(R (R Z5339 u26 26) u90 90),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2368,Z6034,Z2368,Z2368⟩,⟨(R u64 (R u32 Z3268 32) 64),Z6902,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4650,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1726,(R Z5468 u106 106),Z1726,Z1726⟩,⟨Z2607,Z6246,Z2607,Z2607⟩,⟨Z3540,Z7261,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3840,Z7683,(R u68 Z172 68)⟩,⟨Z1104,(R Z4877 u78 78),Z1104,Z1104⟩,⟨Z1977,Z5701,Z1977,Z1977⟩,⟨(R u117 Z2845 117),Z6510,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4188,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1349,Z5228,Z1349,Z1349⟩,⟨Z2254,Z5826,Z2254,Z2254⟩,⟨(R u121 Z3036 121),Z6749,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z655,Z4470,Z655,Z655⟩,⟨(R u32 Z1554 32),(R (R Z5372 u26 26) u90 90),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6078,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3341,Z7048,Z3341,Z3341⟩⟩,⟨⟨(R Z915 u90 90),Z4698,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1789,Z5496,Z1789,Z1789⟩,⟨(R Z2691 u56 56),Z6310,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3633,Z7357,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,Z7439,(R u65 Z27 65)⟩,⟨(R u4 Z973 4),(R (R (R Z4790 u26 26) u78 78) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),(R Z5548 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),Z6368,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z250,Z3886,Z250,Z250⟩,⟨Z1135,(R (R Z5079 u26 26) u90 90),Z1135,Z1135⟩,⟨Z2061,Z5737,Z2061,Z2061⟩,⟨(R u57 Z2926 57),Z6574,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4260 u26 26) u90 90),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1429,Z5291,Z1429,Z1429⟩,⟨Z2320,Z5868,Z2320,Z2320⟩,⟨Z3102,Z6794,Z3102,Z3102⟩⟩,⟨⟨(R u79 Z732 79),Z4552,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1601 u96 96),(R (R Z5395 u26 26) u90 90),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u64 Z2471 64),Z6138,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3420,Z7103,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3741,Z7474,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4838 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1909 117),Z5575,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2752 117),Z6426,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z4010 u78 78) u106 106),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1179,Z5146,Z1179,Z1179⟩,⟨(R u121 Z2126 121),(R Z5768 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2942 121),Z6634,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4328,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1475,(R (R Z5324 u26 26) u90 90),Z1475,Z1475⟩,⟨Z2356,Z5994,Z2356,Z2356⟩,⟨Z3204,Z6844,Z3204,Z3204⟩⟩,⟨⟨(R u79 Z748 79),Z4604,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5421 u106 106),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6202,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3495,Z7148,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3801,Z7635,(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),(R (R Z4860 u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1955,(R Z5669 u106 106),Z1955,Z1955⟩,⟨(R u117 Z2789 117),Z6476,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4128 u26 26) u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1235,(R (R Z5199 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u111 Z2220 111),Z5802,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3002 57),Z6727,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z609,Z4388,Z609,Z609⟩,⟨Z1510,(R (R Z5356 u26 26) u90 90),Z1510,Z1510⟩,⟨Z2388,Z6046,Z2388,Z2388⟩,⟨(R u64 Z3276 64),Z6934,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4662,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1738,Z5476,Z1738,Z1738⟩,⟨Z2634,Z6262,Z2634,Z2634⟩,⟨Z3575,Z7296,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3862,Z7701,(R u1 Z176 1)⟩,⟨Z1113,(R Z4884 u78 78),Z1113,Z1113⟩,⟨(R Z2001 u47 47),(R Z5708 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u120 Z2892 120),Z6518,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4200,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1368,(R Z5248 u106 106),Z1368,Z1368⟩,⟨Z2268,Z5837,Z2268,Z2268⟩,⟨Z3052,Z6768,Z3052,Z3052⟩⟩,⟨⟨Z659,Z4486,Z659,Z659⟩,⟨(R u32 Z1560 32),(R (R (R Z5376 u26 26) u90 90) u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 Z2438 111),Z6086,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3355,Z7057,Z3355,Z3355⟩⟩,⟨⟨Z926,Z4708,Z926,Z926⟩,⟨Z1815,Z5507,Z1815,Z1815⟩,⟨(R u120 Z2698 120),Z6318,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3642,Z7384,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27233 ok27233)
