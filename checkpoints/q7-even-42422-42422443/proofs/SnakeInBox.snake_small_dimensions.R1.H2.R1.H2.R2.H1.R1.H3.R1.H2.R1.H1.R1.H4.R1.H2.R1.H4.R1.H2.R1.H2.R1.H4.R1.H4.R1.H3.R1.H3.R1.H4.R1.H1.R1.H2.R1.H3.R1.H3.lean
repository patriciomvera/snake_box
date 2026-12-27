import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s38464 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8523604031) (lf 8117243013746342936596) (lf 90117)) (node (lf 1297071879269629976) (lf 125353386082350) (lf 999903577860980798) (lf 1297071879269629976)) (node (lf 69823216672799) (lf 1135012667535654958) (lf 69823216672799) (lf 69823216672799)) (node (lf 14564384969) (lf 828744801452490774) (lf 14564384969) (lf 14564384969))) (node (node (lf 1384593) (lf 3162407) (lf 7231916392896497319958) (lf 1384593)) (node (lf 11879653541) (lf 12886007872) (lf 11879653541) (lf 11879653541)) (node (lf 15369609413) (lf 1144016568389681206) (lf 15369609413) (lf 15369609413)) (node (lf 1892579) (lf 1022421581366280248) (lf 1892579) (lf 1892579))) (node (node (lf 14027202705) (lf 3490135) (lf 7969849211738563002400) (lf 14027202705)) (node (lf 12953460909) (lf 1144052852877934716) (lf 12953460909) (lf 12953460909)) (node (lf 100344827939109294114947140) (lf 8486484164185122619456) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941677) (lf 6789068428839538032652) (lf 1941677) (lf 1941677))) (node (node (lf 12550660243) (lf 3441023) (lf 972868785957175334) (lf 12550660243)) (node (lf 1116994424494424216) (lf 6862999537914772619308) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6107586579) (lf 139654620758136) (lf 6107586579) (lf 6107586579)) (node (lf 16980582645) (lf 7010438366023221690382) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1138823) (lf 3227907) (lf 6789149498030877360148) (lf 1138823)) (node (lf 12013854883) (lf 12080685108) (lf 12013854883) (lf 12013854883)) (node (lf 4362592313) (lf 15435874350) (lf 4362592313) (lf 4362592313)) (node (lf 14967070931) (lf 1022413883174158368) (lf 14967070931) (lf 14967070931))) (node (node (lf 1663115) (lf 3375413) (lf 8117414151631694954518) (lf 1663115)) (node (lf 26941055082509) (lf 1035940073541779532) (lf 26941055082509) (lf 26941055082509)) (node (lf 127007486173379) (lf 14630469686) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798886) (lf 1130512370738184252) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1220755) (lf 3342685) (lf 6936723459416915230756) (lf 1220755)) (node (lf 1482805) (lf 810734797969588254) (lf 1482805) (lf 1482805)) (node (lf 8707854107422429315212) (lf 117661435084876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958095) (lf 7231844329804901122060) (lf 1958095) (lf 1958095))) (node (node (lf 12684894357) (lf 86870478733342) (lf 7231970454783723536440) (lf 12684894357)) (node (lf 35738222026797) (lf 9297996777246626889772) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443482329) (lf 1022418279878557708) (lf 16443482329) (lf 16443482329)) (node (lf 8523800663) (lf 6125057700878335901710) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1155205) (lf 3244301) (lf 7010609506107596963860) (lf 1155205)) (node (lf 6641602578041397330052) (lf 113258757996598) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691421857) (lf 7600896326860307644468) (lf 106115691421857) (lf 106115691421857)) (node (lf 16980353229) (lf 1022420480512458788) (lf 16980353229) (lf 16980353229))) (node (node (lf 43432789811215) (lf 3473723) (lf 6125057710773940551712) (lf 43432789811215)) (node (lf 103915460010125) (lf 1035947769988956250) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047094345) (lf 105565599039546) (lf 7047094345) (lf 7047094345)) (node (lf 892971) (lf 1130524465500487742) (lf 892971) (lf 892971))) (node (node (lf 963857191810515078) (lf 3228009) (lf 8117414159328276348964) (lf 963857191810515078)) (node (lf 9002839869819446395028) (lf 105563719991326) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131405666967751) (lf 119860592590926) (lf 131405666967751) (lf 131405666967751)) (node (lf 1007735) (lf 6936804511016068513804) (lf 1007735) (lf 1007735))) (node (node (lf 34636696838159) (lf 864785695515344940) (lf 8117504242315940200504) (lf 34636696838159)) (node (lf 12685107381) (lf 9298122878036193493036) (lf 12685107381) (lf 12685107381)) (node (lf 65427317923927) (lf 1022418280012775438) (lf 65427317923927) (lf 65427317923927)) (node (lf 8120901689) (lf 6936804512115580141582) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 335889) (lf 3227927) (lf 7969714098252183502870) (lf 335889)) (node (lf 126455112851590) (lf 864793392096739386) (lf 126455112851590) (lf 126455112851590)) (node (lf 13356277955) (lf 125356405981236) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612367) (lf 1022424878693253158) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 5435957263) (lf 3293511) (lf 8191147090228696973344) (lf 5435957263)) (node (lf 91277957943850287122137102) (lf 1035953267547095140) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980235) (lf 125356808634426) (lf 13758980235) (lf 13758980235)) (node (lf 1958059) (lf 1022439175163199568) (lf 1958059) (lf 1958059))) (node (node (lf 10805780629) (lf 3506547) (lf 7231952430489609371686) (lf 10805780629)) (node (lf 66524816023607) (lf 125354929586206) (lf 66524816023607) (lf 66524816023607)) (node (lf 1712209) (lf 139652339056726) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 936825695286984716) (lf 2023635) (lf 2023635))) (node (node (lf 10671546511) (lf 98964972404782) (lf 7969930291925018607676) (lf 10671546511)) (node (lf 35738356244527) (lf 1144013269854748718) (lf 35738356244527) (lf 35738356244527)) (node (lf 135804250415255) (lf 1022413882368851988) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056411) (lf 8117459183229922230286) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 155655) (lf 1148555360443678942) (lf 6789122476433113088020) (lf 155655)) (node (lf 10805829785) (lf 136348502523950) (lf 8117504250012521594950) (lf 10805829785)) (node (lf 140200686117023) (lf 13690830894) (lf 140200686117023) (lf 140200686117023)) (node (lf 16711885001) (lf 1130506870629826582) (lf 16711885001) (lf 16711885001))) (node (node (lf 1646761) (lf 3309863) (lf 6936804516513626652694) (lf 1646761)) (node (lf 3154485291) (lf 1035933476472012864) (lf 3154485291) (lf 3154485291)) (node (lf 56630687899719) (lf 1135012667535654966) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139018789) (lf 1022431476971077688) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1220755) (lf 3277145) (lf 7674728328156437577760) (lf 1220755)) (node (lf 864788446778294416) (lf 7527046288075924013086) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 121510062301387) (lf 126456722931776) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484301) (lf 6051207673089068548108) (lf 16980484301) (lf 16980484301))) (node (node (lf 981886983952547978) (lf 3211649) (lf 8191183127821809025072) (lf 981886983952547978)) (node (lf 94905178124558541550665770) (lf 7896017206044386557996) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728659) (lf 9372081021903331885156) (lf 1728659) (lf 1728659)) (node (lf 16980549861) (lf 8191029986742780477454) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1204363) (lf 3482023) (lf 6936768486617095995412) (lf 1204363)) (node (lf 29140078338083) (lf 1035926879268028468) (lf 29140078338083) (lf 29140078338083)) (node (lf 35738222010417) (lf 1144039658134208558) (lf 35738222010417) (lf 35738222010417)) (node (lf 68725718605901) (lf 1022421579755667488) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 9887797105876965343236) (lf 3408183) (lf 8117423158830949711894) (lf 9887797105876965343236)) (node (lf 90673421238059478307651596) (lf 1026933973664432206) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8486466154191170060422) (lf 15435874358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365720846502) (lf 990895278759051324) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1482901) (lf 3375461) (lf 6789194542823244169252) (lf 1482901)) (node (lf 33538661720085) (lf 9297969747952281223198) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232238784583) (lf 9298140910026889052236) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040730801) (lf 720652913172807692) (lf 16040730801) (lf 16040730801))) (node (node (lf 12684796045) (lf 1035914784640122910) (lf 8117414170323392626744) (lf 12684796045)) (node (lf 68723570860077) (lf 105564659515436) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443449493) (lf 1022425976460066828) (lf 16443449493) (lf 16443449493)) (node (lf 7986667575) (lf 7010501416418004992014) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1105927) (lf 3211535) (lf 7231979442191768993812) (lf 1105927)) (node (lf 8412526040113757855876) (lf 1089590) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557171377) (lf 8412553066105004310580) (lf 106115557171377) (lf 106115557171377)) (node (lf 52232909938719) (lf 1022424878559035428) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 81605370723237347941498886) (lf 3309885) (lf 7010501426313609642016) (lf 81605370723237347941498886)) (node (lf 8707655931444491223180) (lf 15301927012) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564270279) (lf 112162668904506) (lf 14564270279) (lf 14564270279)) (node (lf 811083) (lf 1022425980218163268) (lf 811083) (lf 811083))) (node (node (lf 3825410071) (lf 3359083) (lf 8117423166527531106340) (lf 3825410071)) (node (lf 34638441930775) (lf 9298077834343338311710) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609439695047) (lf 136353267253326) (lf 122609439695047) (lf 122609439695047)) (node (lf 1007667) (lf 7969822179145682452492) (lf 1007667) (lf 1007667))) (node (node (lf 10551960982613844549654) (lf 963864887317676076) (lf 8191345261806441168952) (lf 10551960982613844549654)) (node (lf 16980091067) (lf 136350985551916) (lf 16980091067) (lf 16980091067)) (node (lf 47834326425623) (lf 1130507969604599822) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905708437720) (lf 8191183109130111352846) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 598057) (lf 3490079) (lf 6125057705276382412822) (lf 598057)) (node (lf 3288670247) (lf 1026922978548154426) (lf 3288670247) (lf 3288670247)) (node (lf 14161633475) (lf 139650057355316) (lf 14161633475) (lf 14161633475)) (node (lf 140202699579551) (lf 124805710676006) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 3288604689) (lf 3490125) (lf 7674674284960909033504) (lf 3288604689)) (node (lf 35737416622125) (lf 1135032459483644004) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698504387) (lf 139650460008506) (lf 14698504387) (lf 14698504387)) (node (lf 1663147) (lf 999920070199853148) (lf 1663147) (lf 1663147))) (node (node (lf 14563942553) (lf 3187075) (lf 7231970444888118886438) (lf 14563942553)) (node (lf 94300641436780481776779288) (lf 139648580960286) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1513254010252525584) (lf 138553095848026) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2056371) (lf 5903624714399380570126) (lf 2056371) (lf 2056371))) (node (node (lf 14966579343) (lf 102263507337262) (lf 8191327249606954909756) (lf 14966579343)) (node (lf 35738356211743) (lf 442414) (lf 35738356211743) (lf 35738356211743)) (node (lf 8191327264458147414166) (lf 1022421578950361108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566525) (lf 8191345238716696985614) (lf 8389566525) (lf 8389566525))))) (node (node (node (node (lf 286739) (lf 9408965512754617893054) (lf 8191075026037589147668) (lf 286739)) (node (lf 12953329809) (lf 139647037456430) (lf 999917871512141912) (lf 12953329809)) (node (lf 1144019871287689374) (lf 1035941170838618158) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 52232909905995) (lf 1022431474689376278) (lf 52232909905995) (lf 52232909905995))) (node (node (lf 9597722763) (lf 3522861) (lf 8117396137233185439766) (lf 9597722763)) (node (lf 12550774955) (lf 1144019867529101376) (lf 12550774955) (lf 12550774955)) (node (lf 98531217821732469624815622) (lf 13690830902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307497435301) (lf 855787289937690684) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 12013723795) (lf 3391835) (lf 891800694129475616) (lf 12013723795)) (node (lf 3959873587) (lf 810734797835321374) (lf 3959873587) (lf 3959873587)) (node (lf 114912724033677) (lf 9150611986836148224064) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 6936651388628737638412) (lf 8523735143) (lf 8523735143))) (node (node (lf 1810593) (lf 125353251864583) (lf 7969840213335401267248) (lf 1810593)) (node (lf 11585104751532957909034) (lf 864785690750533676) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14698569923) (lf 138001326563388) (lf 14698569923) (lf 14698569923)) (node (lf 16443547829) (lf 6493974567954688507918) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597587) (lf 3178761) (lf 7010591491709087449108) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 1144013270325116980) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575921) (lf 837768490630168628) (lf 4362575921) (lf 4362575921)) (node (lf 14832853197) (lf 1022431475360464928) (lf 14832853197) (lf 14832853197))) (node (node (lf 13758472331) (lf 3522871) (lf 8117459187627968741398) (lf 13758472331)) (node (lf 97318390292621) (lf 1144027564110495822) (lf 97318390292621) (lf 97318390292621)) (node (lf 4899528773) (lf 1035953265466703926) (lf 4899528773) (lf 4899528773)) (node (lf 57731273498697) (lf 103361073143868) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 84022336846697872777953286) (lf 3539301) (lf 6936804524210208047140) (lf 84022336846697872777953286)) (node (lf 101716973740197) (lf 10603642910) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232104501263) (lf 138552156323916) (lf 52232104501263) (lf 52232104501263)) (node (lf 130857723101360) (lf 7231862344203410636812) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 990895282853150860) (lf 1144001175697211422) (lf 7969849224932702535736) (lf 990895282853150860)) (node (lf 68723570810925) (lf 9298023798844391161900) (lf 68723570810925) (lf 68723570810925)) (node (lf 990910679371776148) (lf 1022439170599796748) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 17114783975) (lf 6789149494732342476814) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 581639) (lf 3178773) (lf 8191345242015231868948) (lf 581639)) (node (lf 56628540203047) (lf 126452763508790) (lf 56628540203047) (lf 56628540203047)) (node (lf 7121298999747529801888) (lf 8412580087702768582708) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 69825364418639) (lf 124805576458276) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 7600770206283894702214) (lf 3195205) (lf 6789149504627947126816) (lf 7600770206283894702214)) (node (lf 34637904994343) (lf 16644104312) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663051) (lf 113262180548666) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 1022439174357893188) (lf 1958125) (lf 1958125))) (node (node (lf 5972893717) (lf 3506539) (lf 8191345250811324891172) (lf 5972893717)) (node (lf 93696104730989123407855638) (lf 8486430102297896402974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 131405532684431) (lf 119861129461846) (lf 131405532684431) (lf 131405532684431)) (node (lf 111830139851395718072385586) (lf 7010609501709550452748) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805829775) (lf 1026915279751708679) (lf 7674701321951836094524) (lf 10805829775)) (node (lf 12953559213) (lf 9150620983040286703660) (lf 12953559213) (lf 12953559213)) (node (lf 103367511432038939215052822) (lf 1022435872199081998) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905708208312) (lf 8117414147233648443406) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 1253511) (lf 3244321) (lf 8191093041535610290198) (lf 1253511)) (node (lf 3825541157) (lf 1116994971229945914) (lf 3825541157) (lf 3825541157)) (node (lf 97926681079912863791333380) (lf 9298276004821570879540) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1144036915530088606) (lf 1022424879364341808) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 10805715087) (lf 3490127) (lf 828750299346173984) (lf 10805715087)) (node (lf 91880723694654925561987088) (lf 1135033558861054054) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51132458688581) (lf 9372080998813587701818) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315693645) (lf 5903597691702104670220) (lf 7315693645) (lf 7315693645))) (node (node (lf 1302667) (lf 3416479) (lf 8191201136722760400934) (lf 1302667)) (node (lf 136902151184565) (lf 837764092583591980) (lf 136902151184565) (lf 136902151184565)) (node (lf 114912858316945) (lf 126459138850916) (lf 114912858316945) (lf 114912858316945)) (node (lf 9224480056518695862450) (lf 7674512145478718750734) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122608365592727) (lf 112159246352430) (lf 8191237178713918963774) (lf 122608365592727)) (node (lf 34638576148527) (lf 12482723886) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076798001593970114710) (lf 1022435872601735188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852565098911132447113276) (lf 6124994653782087483412) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1138821) (lf 8389599297) (lf 7010501419716539875348) (lf 1138821)) (node (lf 11208532131) (lf 864790093427638324) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 14630469678) (lf 1581121) (lf 1581121)) (node (lf 12765696388745191374922) (lf 1130525562327777302) (lf 12765696388745191374922) (lf 12765696388745191374922))) (node (node (lf 1171595) (lf 3522863) (lf 7231970436092025864214) (lf 1171595)) (node (lf 837764100167843978) (lf 13691314252) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 118210990497987) (lf 1135020364117164086) (lf 118210990497987) (lf 118210990497987)) (node (lf 9003074083391570215076) (lf 1022424880169648188) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1220629) (lf 3539291) (lf 8191327234213792120864) (lf 1220629)) (node (lf 12148170899) (lf 1026907583170330654) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132676) (lf 9371981922920320254016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 6051252709085342334988) (lf 8523735087) (lf 8523735087))) (node (node (lf 1548429) (lf 86870344450078) (lf 8191210149419573297200) (lf 1548429)) (node (lf 12819325099) (lf 7084387488397454164012) (lf 12819325099) (lf 12819325099)) (node (lf 14832787653) (lf 1022405085738827788) (lf 14832787653) (lf 14832787653)) (node (lf 8121147495) (lf 7969714093854136991758) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 106501) (lf 3293449) (lf 7969822183543728963604) (lf 106501)) (node (lf 125906229436579) (lf 105562042269750) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362543137) (lf 1135006070465806388) (lf 4362543137) (lf 4362543137)) (node (lf 16980353243) (lf 124805308022816) (lf 16980353243) (lf 16980353243))) (node (node (lf 13758734477) (lf 3309881) (lf 8191327228716233981974) (lf 13758734477)) (node (lf 130304007577765) (lf 1144031962157006934) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436416069) (lf 1144050653250650166) (lf 5436416069) (lf 5436416069)) (node (lf 13282196222757233557544) (lf 1022425979815510078) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 711652314142883974) (lf 3457383) (lf 8117396144929766834212) (lf 711652314142883974)) (node (lf 101716973625493) (lf 8412553054010376405022) (lf 101716973625493) (lf 101716973625493)) (node (lf 100949364644899552838074382) (lf 8043744299713359953998) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974965) (lf 6936768482219049484300) (lf 974965) (lf 974965))) (node (node (lf 52229017165847) (lf 94566925910060) (lf 7674728341350577111096) (lf 52229017165847)) (node (lf 106115557187757) (lf 113261241024556) (lf 106115557187757) (lf 106115557187757)) (node (lf 1098999269854576788) (lf 1022405085873045518) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2039929) (lf 6936768483318561112078) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1630343) (lf 3293461) (lf 6936696430122569564182) (lf 1630343)) (node (lf 88859811120685952419553286) (lf 138547391594550) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 869299194036617376) (lf 8486430114392524308532) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12913288357382309134366) (lf 1022420480646676518) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 1187857) (lf 3162439) (lf 7010555469509138186272) (lf 1187857)) (node (lf 34637770711055) (lf 17046683653) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107553867) (lf 9150548933142830039098) (lf 6107553867) (lf 6107553867)) (node (lf 1941675) (lf 1022438074980466758) (lf 1941675) (lf 1941675))) (node (node (lf 10268893333) (lf 3359091) (lf 8117360117232259432486) (lf 10268893333)) (node (lf 35737953558581) (lf 8486466131094915432478) (lf 35737953558581) (lf 35737953558581)) (node (lf 8781587041621250719886) (lf 125358687682646) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007251) (lf 8117423153333391573004) (lf 2007251) (lf 2007251))) (node (node (lf 105014166282391) (lf 1135001673023848492) (lf 855787290273235004) (lf 105014166282391)) (node (lf 16980091053) (lf 9372062976718496792620) (lf 16980091053) (lf 16980091053)) (node (lf 135804653084887) (lf 1022399588717477908) (lf 135804653084887) (lf 135804653084887)) (node (lf 1007707) (lf 7969849201842958352398) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1253509) (lf 3195173) (lf 8117315072439892623382) (lf 1253509)) (node (lf 7046897705) (lf 1144016568994218042) (lf 7046897705) (lf 7046897705)) (node (lf 125907840311491) (lf 918836583665713206) (lf 125907840311491) (lf 125907840311491)) (node (lf 843875) (lf 1022439173015715888) (lf 843875) (lf 843875))) (node (node (lf 11879456909) (lf 3342673) (lf 846764697855688736) (lf 11879456909)) (node (lf 11215908654132547092496) (lf 1135043454465704056) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 44535388872717) (lf 9298077853035035983936) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 6936615359831718608908) (lf 7315497005) (lf 7315497005))) (node (node (lf 1794195) (lf 3539325) (lf 7969849215037097885734) (lf 1794195)) (node (lf 136902151184537) (lf 1116987273641312300) (lf 136902151184537) (lf 136902151184537)) (node (lf 14027432081) (lf 136354877866086) (lf 14027432081) (lf 14027432081)) (node (lf 8121131061) (lf 6051207674188580175886) (lf 8121131061) (lf 8121131061))) (node (node (lf 35736342749209) (lf 119855693643822) (lf 8117540274411494113342) (lf 35736342749209)) (node (lf 69823216705583) (lf 918839882200645678) (lf 69823216705583) (lf 69823216705583)) (node (lf 1549287205854838808) (lf 1022405086409916438) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1139548160517701820) (lf 7231799298206673846292) (lf 1139548160517701820) (lf 1139548160517701820)))))) (node (node (node (node (node (lf 155653) (lf 115457101795695841518534718) (lf 8191029990041315360788) (lf 155653)) (node (lf 1297071879269629968) (lf 126452763508782) (lf 891820485338775620) (lf 1297071879269629968)) (node (lf 69823216607263) (lf 1144019866924613678) (lf 69823216607263) (lf 69823216607263)) (node (lf 16711885015) (lf 1022418280549646358) (lf 16711885015) (lf 16711885015))) (node (node (lf 1646737) (lf 3211559) (lf 7674638250666331865110) (lf 1646737)) (node (lf 12416524453) (lf 1026926277083037760) (lf 12416524453) (lf 12416524453)) (node (lf 8412634141899923931268) (lf 981890277923356726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 1130507972423172152) (lf 1859779) (lf 1859779))) (node (node (lf 1204243) (lf 3178841) (lf 8117423164328507850784) (lf 1204243)) (node (lf 11879686289) (lf 774706000413687838) (lf 11879686289) (lf 11879686289)) (node (lf 100344827939109294114947084) (lf 9150566950839874437184) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484325) (lf 6936642381429482881036) (lf 16980484325) (lf 16980484325))) (node (node (lf 12550660235) (lf 3473791) (lf 8191345251910836518950) (lf 12550660235)) (node (lf 1116998273120665752) (lf 7084360466799689891884) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1761491) (lf 139654889193596) (lf 1761491) (lf 1761491)) (node (lf 16712114405) (lf 7305586271203111387150) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1204359) (lf 3260675) (lf 7010510426915794632724) (lf 1204359)) (node (lf 12013887651) (lf 12080701492) (lf 12013887651) (lf 12013887651)) (node (lf 35738356162593) (lf 16643981358) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070923) (lf 1022418281220735008) (lf 14967070923) (lf 14967070923))) (node (node (lf 1155085) (lf 3424565) (lf 8191201127926667378710) (lf 1155085)) (node (lf 33538393350157) (lf 1144026464464650316) (lf 33538393350157) (lf 33538393350157)) (node (lf 127008023109831) (lf 1026940568519524406) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563297027211302) (lf 936852083230507068) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12147957909) (lf 3244383) (lf 7010510435711887654948) (lf 12147957909)) (node (lf 33538930286629) (lf 6862999530218191224862) (lf 33538930286629) (lf 33538930286629)) (node (lf 8707854109071898083468) (lf 119860458373196) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 7674566187574735667212) (lf 17114718439) (lf 17114718439))) (node (node (lf 14832378005) (lf 864777998933950494) (lf 7305757431078695960632) (lf 14832378005)) (node (lf 68723839311931) (lf 9371783753541599313964) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832836757) (lf 846753702403866636) (lf 14832836757) (lf 14832836757)) (node (lf 8523800631) (lf 6493992582353198022670) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1220741) (lf 3260685) (lf 7969840197942238478356) (lf 1220741)) (node (lf 8412490009117514285188) (lf 117656670355510) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691389105) (lf 7896044232040197341236) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826911) (lf 1130506871569350692) (lf 1826911) (lf 1826911))) (node (node (lf 43433863667727) (lf 3506491) (lf 6493992592248802672672) (lf 43433863667727)) (node (lf 130303739076749) (lf 1135026961925505114) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047159881) (lf 8412580091001303466042) (lf 7047159881) (lf 7047159881)) (node (lf 909411) (lf 1022439173955239998) (lf 909411) (lf 909411))) (node (node (lf 1253401) (lf 3260777) (lf 8191201135623248773156) (lf 1253401)) (node (lf 9002857884217955877012) (lf 9371810767442782191646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912858267791) (lf 9371927887421373104206) (lf 114912858267791) (lf 114912858267791)) (node (lf 974947) (lf 7010591487311040937996) (lf 974947) (lf 974947))) (node (node (lf 52228882882575) (lf 918828891043889196) (lf 8191291218610912624696) (lf 52228882882575)) (node (lf 139100906021045) (lf 119858310889516) (lf 139100906021045) (lf 139100906021045)) (node (lf 52232775720983) (lf 846754801915494414) (lf 52232775720983) (lf 52232775720983)) (node (lf 66527500640313) (lf 7010591488410552565774) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 598033) (lf 3277079) (lf 8117288050842128351254) (lf 598033)) (node (lf 126455045701766) (lf 927843786880041018) (lf 126455045701766) (lf 126455045701766)) (node (lf 13624713411) (lf 126455917625396) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612319) (lf 1022425978204897318) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 2214731789) (lf 3342663) (lf 792721502327144480) (lf 2214731789)) (node (lf 91277957943849737030778894) (lf 1035953267681312868) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893198019) (lf 126456320278586) (lf 13893198019) (lf 13893198019)) (node (lf 1859787) (lf 124808529248336) (lf 1859787) (lf 1859787))) (node (node (lf 12416393365) (lf 3539315) (lf 8117396146029278461990) (lf 12416393365)) (node (lf 66524816023605) (lf 126454441230366) (lf 66524816023605) (lf 66524816023605)) (node (lf 44535523156041) (lf 125358956118106) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023603) (lf 972854492306014220) (lf 2023603) (lf 2023603))) (node (node (lf 12819095703) (lf 98965106622510) (lf 8191291220809935880252) (lf 12819095703)) (node (lf 35738356244511) (lf 102258474139694) (lf 35738356244511) (lf 35738356244511)) (node (lf 122609976533143) (lf 1022418280415428628) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056379) (lf 8191246159524894654478) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 155659) (lf 1148555360443678910) (lf 7010483405318030360596) (lf 155659)) (node (lf 12953329823) (lf 138547391594542) (lf 8191345269503022563398) (lf 12953329823)) (node (lf 140200551866527) (lf 1026932871938015278) (lf 140200551866527) (lf 140200551866527)) (node (lf 16711884953) (lf 1130507970141470742) (lf 16711884953) (lf 16711884953))) (node (node (lf 7379454317793767374980) (lf 3375405) (lf 7010591492808599076886) (lf 7379454317793767374980)) (node (lf 3959791659) (lf 1116998269630611520) (lf 3959791659) (lf 3959791659)) (node (lf 56630687948871) (lf 1144019866924613686) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280644) (lf 1022435875017654328) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 12013707411) (lf 3293529) (lf 8117450185926272122912) (lf 12013707411)) (node (lf 1466419) (lf 94568603549726) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 136352327729216) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484269) (lf 6124994649384040972300) (lf 16980484269) (lf 16980484269))) (node (node (lf 1319061) (lf 8925921287) (lf 7010609521500759752752) (lf 1319061)) (node (lf 11585104751533025091634) (lf 98967589650476) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14698602707) (lf 9298276032309361573990) (lf 14698602707) (lf 14698602707)) (node (lf 2072821) (lf 675618016410648590) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1335435) (lf 3514795) (lf 8117360107336654782484) (lf 1335435)) (node (lf 55528894341157) (lf 1035926879402246196) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738222010401) (lf 1135043453861691438) (lf 35738222010401) (lf 35738222010401)) (node (lf 191321265094732) (lf 1130507970812559392) (lf 191321265094732) (lf 191321265094732))) (node (node (lf 81000834017446539126980612) (lf 3424567) (lf 8191210135125922136086) (lf 81000834017446539126980612)) (node (lf 90673421238057828838834188) (lf 1035941173053407310) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8486466157489772093574) (lf 16643981366) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1071983720075411622) (lf 1022438074309378108) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1237015) (lf 3424613) (lf 6936768495413189017636) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 9371756724247253647390) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535523106831) (lf 125358016593996) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906513073) (lf 6125057699778824273932) (lf 15906513073) (lf 15906513073))) (node (node (lf 14832279693) (lf 1035914784774340638) (lf 8191201146618365050936) (lf 14832279693)) (node (lf 35738221977645) (lf 8412580083304722071596) (lf 35738221977645) (lf 35738221977645)) (node (lf 14832672917) (lf 1022431474018287628) (lf 14832672917) (lf 14832672917)) (node (lf 17114800375) (lf 7231862345302922264590) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 122887) (lf 3244303) (lf 8117423157731438084116) (lf 122887)) (node (lf 1368103) (lf 442375) (lf 1368103) (lf 1368103)) (node (lf 106115557171361) (lf 9150422829054728552500) (lf 106115557171361) (lf 106115557171361)) (node (lf 69825364451407) (lf 1022425978070679588) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 81605370723245044590043142) (lf 3350935) (lf 8117306070738196004896) (lf 81605370723245044590043142)) (node (lf 8707709976289488486540) (lf 15436128358) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027399365) (lf 8412634134196832010298) (lf 14027399365) (lf 14027399365)) (node (lf 811051) (lf 1022431477776384068) (lf 811051) (lf 811051))) (node (node (lf 5972893719) (lf 3391851) (lf 8191210142822503530532) (lf 5972893719)) (node (lf 31339772698647) (lf 7896134291938117009438) (lf 31339772698647) (lf 31339772698647)) (node (lf 113813078204559) (lf 138552290541646) (lf 113813078204559) (lf 113813078204559)) (node (lf 811091) (lf 8117396131735627300876) (lf 811091) (lf 811091))) (node (node (lf 86441664369572614550765582) (lf 11543814188) (lf 999900279326097464) (lf 86441664369572614550765582)) (node (lf 106115557138605) (lf 138550008840236) (lf 106115557138605) (lf 106115557138605)) (node (lf 52232641372183) (lf 1022424877082640398) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708437688) (lf 828740403741523982) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 79791760605869320014184452) (lf 3522847) (lf 6789140491931134230550) (lf 79791760605869320014184452)) (node (lf 3825541159) (lf 1026922978682372154) (lf 3825541159) (lf 3825541159)) (node (lf 8338874188302428700867) (lf 9298185932829023305780) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699514015) (lf 1022418282294476848) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 5436088337) (lf 3408207) (lf 7969822190140798730272) (lf 5436088337)) (node (lf 26941189365777) (lf 1144039658604183652) (lf 26941189365777) (lf 26941189365777)) (node (lf 14698504331) (lf 9150611983537613340730) (lf 14698504331) (lf 14698504331)) (node (lf 9224444023323630321834) (lf 1022439175968505948) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14564139161) (lf 3219847) (lf 7305757421183091310630) (lf 14564139161)) (node (lf 94300641436780481642561560) (lf 9150620975343705309214) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1513254010252492816) (lf 139652607492186) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1859795) (lf 6051198666989325418510) (lf 1859795) (lf 1859795))) (node (node (lf 14966841503) (lf 102263641554990) (lf 972880880585080892) (lf 14966841503)) (node (lf 35738356146207) (lf 138546787041326) (lf 35738356146207) (lf 35738356146207)) (node (lf 9076798002144061571222) (lf 1022424877485293588) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389501021) (lf 999877189581914126) (lf 8389501021) (lf 8389501021))))) (node (node (node (node (lf 548883) (lf 8523849849) (lf 6493992585651732906004) (lf 548883)) (node (lf 864779649745617040) (lf 98964972421172) (lf 999920070535397468) (lf 864779649745617040)) (node (lf 1144019871287689374) (lf 981902372551442478) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 104576584825608357357961290) (lf 1022435872735952918) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 1155211) (lf 3408175) (lf 8191183113528157863958) (lf 1155211)) (node (lf 11611234443) (lf 927853682350473292) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821735768226848774) (lf 1035940071326974006) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1099008066820260036) (lf 1022421581634715708) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 14161207443) (lf 3440987) (lf 8117504229121800667168) (lf 14161207443)) (node (lf 3691405331) (lf 837756396002197534) (lf 3691405331) (lf 3691405331)) (node (lf 121510062301325) (lf 9298185939426093072448) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927759) (lf 7010438364923710062604) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220749) (lf 136348368306183) (lf 8117414165925346115632) (lf 1220749)) (node (lf 12819341499) (lf 11543167020) (lf 12819341499) (lf 12819341499)) (node (lf 14832836819) (lf 1022395190134030348) (lf 14832836819) (lf 14832836819)) (node (lf 2007221) (lf 6789122473134578204686) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1597603) (lf 3211529) (lf 7231952420594004721684) (lf 1597603)) (node (lf 88255274414894044227608580) (lf 1144013270459334708) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362575905) (lf 918833285130797108) (lf 4362575905) (lf 4362575905)) (node (lf 16980353243) (lf 1022435873407041568) (lf 16980353243) (lf 16980353243))) (node (node (lf 112711552835723) (lf 3211577) (lf 8191246163922941165590) (lf 112711552835723)) (node (lf 95119232770189) (lf 14362402902) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416071) (lf 1117018059967332406) (lf 5436416071) (lf 5436416071)) (node (lf 13282196222757368004648) (lf 124807187071036) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 84023517438318590189256710) (lf 3359079) (lf 7010591500505180471332) (lf 84023517438318590189256710)) (node (lf 103916265447589) (lf 1026907583170396190) (lf 103916265447589) (lf 103916265447589)) (node (lf 100949364644900102929465414) (lf 139651667968076) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130857723101360) (lf 8191093036038052151308) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1302559) (lf 94566925844524) (lf 8117423177522647384120) (lf 1302559)) (node (lf 11658630518499585720364) (lf 9371810775139363586092) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1098999269854691476) (lf 124803965845516) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17114783959) (lf 6936723447322287325198) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1171591) (lf 3195157) (lf 6125039690877872898070) (lf 1171591)) (node (lf 88858040197222780681601030) (lf 126452897726518) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 869299194305118384) (lf 9298023803242437673012) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 52232641437727) (lf 1022413883576811558) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 927820697673220230) (lf 3227973) (lf 7010510433512864399392) (lf 927820697673220230)) (node (lf 26941189316623) (lf 16912523388) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 9150512904345811009594) (lf 5302231115) (lf 5302231115)) (node (lf 1941731) (lf 124807723941956) (lf 1941731) (lf 1941731))) (node (node (lf 3825475609) (lf 3539307) (lf 6936768496512700645414) (lf 3825475609)) (node (lf 93696104730989123407757334) (lf 9371873817837565493278) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 131406606491791) (lf 8412697199984778100822) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023669) (lf 7969840193544191967244) (lf 2023669) (lf 2023669))) (node (node (lf 12819112095) (lf 1035922481221517356) (lf 7969849227131725791292) (lf 12819112095)) (node (lf 16980123837) (lf 9298194935630231552044) (lf 16980123837) (lf 16980123837)) (node (lf 103367511432038389123694614) (lf 1022438071222370318) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905573990584) (lf 8191201123528620867598) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 1384583) (lf 3277089) (lf 6789149499130388987926) (lf 1384583)) (node (lf 7046766629) (lf 1135009369605242938) (lf 7046766629) (lf 7046766629)) (node (lf 11953940559313576148996) (lf 9372062981116543303732) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1144036915530023070) (lf 1022425978875985968) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 11879456911) (lf 3211601) (lf 7010609512704666730528) (lf 11879456911)) (node (lf 11215841098488869093392) (lf 1135033558995271782) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 42336231399437) (lf 112163071557696) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 6051171644292049518604) (lf 7315693613) (lf 7315693613))) (node (node (lf 1532063) (lf 3441021) (lf 846767996390572070) (lf 1532063)) (node (lf 136901614280873) (lf 864785690750468140) (lf 136901614280873) (lf 136901614280873)) (node (lf 14027448521) (lf 136354743648356) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 8117234003248553295886) (lf 2007157) (lf 2007157))) (node (node (lf 122608365592719) (lf 113258757996590) (lf 8191246185913173721150) (lf 122608365592719)) (node (lf 34638576148511) (lf 1116994970222805038) (lf 34638576148511) (lf 34638576148511)) (node (lf 1777753) (lf 1022438071625023508) (lf 1777753) (lf 1777753)) (node (lf 1139548161054703836) (lf 6789077440436839301140) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1204357) (lf 211114689232960) (lf 8117306064141126238228) (lf 1204357)) (node (lf 11476967587) (lf 864790093561856052) (lf 11476967587) (lf 11476967587)) (node (lf 35738356260897) (lf 1026940568519524398) (lf 35738356260897) (lf 35738356260897)) (node (lf 12765696389844703002698) (lf 124804636934166) (lf 12765696389844703002698) (lf 12765696389844703002698))) (node (node (lf 11476787339) (lf 3211569) (lf 7305757412386998288406) (lf 11476787339)) (node (lf 1417261) (lf 1026932871938015239) (lf 1417261) (lf 1417261)) (node (lf 118211393167559) (lf 981902372551442486) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 1130511271226540092) (lf 1892455) (lf 1892455))) (node (node (lf 1243006692703223812) (lf 3195229) (lf 8191345248612301635616) (lf 1243006692703223812)) (node (lf 12550824099) (lf 1035914782559289374) (lf 12550824099) (lf 12550824099)) (node (lf 8117504253868195217548) (lf 9298276011418640646208) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449731119) (lf 6493974566855176880140) (lf 7449731119) (lf 7449731119))) (node (node (lf 1810573) (lf 86870478667806) (lf 972874283515314224) (lf 1810573)) (node (lf 9224227824150620029098) (lf 7896044227642150830124) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832787605) (lf 1022407284762116108) (lf 14832787605) (lf 14832787605)) (node (lf 8121147479) (lf 8117288046444081840142) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 172037) (lf 3326217) (lf 8117396136133673811988) (lf 172037)) (node (lf 99517413531813) (lf 105562176487478) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362477601) (lf 1144013269854765108) (lf 4362477601) (lf 4362477601)) (node (lf 16980353229) (lf 1022408385884373028) (lf 16980353229) (lf 16980353229))) (node (node (lf 7527046280383705464964) (lf 3359035) (lf 972859989864153110) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 14630469639) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973286981) (lf 1144052852273938486) (lf 5973286981) (lf 5973286981)) (node (lf 893027) (lf 1130512370872401982) (lf 893027) (lf 893027))) (node (node (lf 7895918115861830975622) (lf 3539303) (lf 7010609514903689986084) (lf 7895918115861830975622)) (node (lf 6936804533563976614036) (lf 9150422816960100646942) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 114912858300615) (lf 117661569302606) (lf 114912858300615) (lf 114912858300615)) (node (lf 958563) (lf 7010555458514021908492) (lf 958563) (lf 958563))) (node (node (lf 34636831121423) (lf 837764097616855084) (lf 8117450199120411656248) (lf 34636831121423)) (node (lf 12953559227) (lf 9150512896649229615148) (lf 12953559227) (lf 12953559227)) (node (lf 1761367) (lf 1022407284896333838) (lf 1761367) (lf 1761367)) (node (lf 66528305946681) (lf 8117360104038119899150) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 204807) (lf 3326229) (lf 7010483406417541988374) (lf 204807)) (node (lf 92370185240710) (lf 139646903238710) (lf 92370185240710) (lf 92370185240710)) (node (lf 869298094524989600) (lf 9298086853637220974644) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 122610245099727) (lf 1130506871703568422) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1140973581) (lf 3211591) (lf 7305703374689027883040) (lf 1140973581)) (node (lf 61026049777679) (lf 17046741118) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893214411) (lf 119859250413626) (lf 13893214411) (lf 13893214411)) (node (lf 1958115) (lf 1022439174492110918) (lf 1958115) (lf 1958115))) (node (node (lf 10805780631) (lf 3391859) (lf 8191147093527231856678) (lf 10805780631)) (node (lf 31339772813353) (lf 9371909846634584522782) (lf 31339772813353) (lf 31339772813353)) (node (lf 8781650092566125297806) (lf 126458199326806) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007219) (lf 8191210129628363997196) (lf 2007219) (lf 2007219))) (node (node (lf 122606352326807) (lf 1135001673158066220) (lf 8191237177614407335996) (lf 122606352326807)) (node (lf 9298023808194401697964) (lf 9372080991117006307372) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 122610110881943) (lf 1022405086275698708) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007675) (lf 8117423154432903200782) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1384581) (lf 3227941) (lf 8191102048734865047574) (lf 1384581)) (node (lf 11342766245) (lf 918839886160166976) (lf 11342766245) (lf 11342766245)) (node (lf 15369543875) (lf 981886979388424246) (lf 15369543875) (lf 15369543875)) (node (lf 811075) (lf 124806381764656) (lf 811075) (lf 811075))) (node (node (lf 14026940557) (lf 3408215) (lf 7231979448788838760480) (lf 14026940557)) (node (lf 106114751766697) (lf 1144050653720461432) (lf 106114751766697) (lf 106114751766697)) (node (lf 51132727140365) (lf 113262583201856) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941733) (lf 7010402336126691033100) (lf 1941733) (lf 1941733))) (node (node (lf 1532043) (lf 3359103) (lf 8117423167627042734118) (lf 1532043)) (node (lf 864792845361676440) (lf 1135001672419229740) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 941365585509941392) (lf 138553901154406) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389566565) (lf 6493929531958414721038) (lf 8389566565) (lf 8389566565))) (node (node (lf 35736342749201) (lf 1089582) (lf 8191327250706466537534) (lf 35736342749201)) (node (lf 69823216705567) (lf 981890277923356718) (lf 69823216705567) (lf 69823216705567)) (node (lf 12691900403601495359512) (lf 1022407285433204758) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9335178535360133824700) (lf 7305586274501646270484) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 548869) (lf 140204310257855) (lf 675621314945531924) (lf 548869)) (node (lf 10625612834976808763408) (lf 126452897726510) (lf 8191291225207982391364) (lf 10625612834976808763408)) (node (lf 106115691405471) (lf 927853678659469358) (lf 106115691405471) (lf 106115691405471)) (node (lf 14564384921) (lf 846759199962005526) (lf 14564384921) (lf 14564384921))) (node (node (lf 1384601) (lf 3227943) (lf 8191147084731138834454) (lf 1384601)) (node (lf 12416589993) (lf 1026926277217255488) (lf 12416589993) (lf 12416589993)) (node (lf 1630279) (lf 12885426230) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 1022424879901212728) (lf 1859747) (lf 1859747))) (node (node (lf 1543675923) (lf 3211609) (lf 8191210140623480274976) (lf 1543675923)) (node (lf 12953460905) (lf 6641602572536254922782) (lf 12953460905) (lf 12953460905)) (node (lf 100344827939107644646129676) (lf 9298140903429819285568) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676941) (lf 8191020978444014092300) (lf 15906676941) (lf 15906676941))) (node (node (lf 14698373279) (lf 3506559) (lf 6936804530807277813808) (lf 14698373279)) (node (lf 9150449853405299277976) (lf 7527082324569524437036) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1794259) (lf 9150621013826612281444) (lf 1794259) (lf 1794259)) (node (lf 2040053) (lf 7969669057857863204878) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1335431) (lf 3416479) (lf 8117315071340380995604) (lf 1335431)) (node (lf 8338730055520019054755) (lf 1026919680013271092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362592305) (lf 16912449582) (lf 4362592305) (lf 4362592305)) (node (lf 9224371956933029675210) (lf 846764697520144416) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 42334217707533) (lf 3473717) (lf 846759200297549846) (lf 42334217707533)) (node (lf 33538124849165) (lf 1144026464598868044) (lf 33538124849165) (lf 33538124849165)) (node (lf 7896134315035445444742) (lf 1135026961187029046) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143297191) (lf 1022431477239513148) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1253525) (lf 3318163) (lf 7305658340891777351716) (lf 1253525)) (node (lf 33538930286613) (lf 98966650126366) (lf 33538930286613) (lf 33538930286613)) (node (lf 1695823) (lf 8412697194487219961932) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 8117288045344570212364) (lf 16040911055) (lf 16040911055))) (node (node (lf 12684894349) (lf 927828393717252126) (lf 7674692312553558081592) (lf 12684894349)) (node (lf 33539064504365) (lf 7527136367765052981292) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443449541) (lf 1022420478901846028) (lf 16443449541) (lf 16443449541)) (node (lf 7986798679) (lf 6789140487533087719438) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1351813) (lf 3326221) (lf 8117414150532183326740) (lf 1351813)) (node (lf 8412526037914533249156) (lf 117656804573238) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691389089) (lf 8043618184630142189620) (lf 106115691389089) (lf 106115691389089)) (node (lf 52232909938767) (lf 1022421580024102948) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 81604190059559036492267526) (lf 3522875) (lf 6789140497428692369440) (lf 81604190059559036492267526)) (node (lf 6936768500368374268044) (lf 1144034161180262490) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13490512069) (lf 9298023806540972556346) (lf 13490512069) (lf 13490512069)) (node (lf 909387) (lf 1130525565012131902) (lf 909387) (lf 909387))) (node (node (lf 1677910037) (lf 3309929) (lf 7231979450987862016036) (lf 1677910037)) (node (lf 9002857885867424645268) (lf 112160789856286) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 131406606508239) (lf 125358150811726) (lf 131406606508239) (lf 131406606508239)) (node (lf 974931) (lf 7231952416195958210572) (lf 974931) (lf 974931))) (node (node (lf 52231030431767) (lf 927836090164428844) (lf 936849884542795832) (lf 52231030431767)) (node (lf 12685107373) (lf 125355869110316) (lf 12685107373) (lf 12685107373)) (node (lf 48934106488855) (lf 1022420479036063758) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775325369) (lf 7969822180245194080270) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 335897) (lf 3326231) (lf 8191075027137100775446) (lf 335897)) (node (lf 1384489) (lf 12483338298) (lf 1384489) (lf 1384489)) (node (lf 13624729795) (lf 136351522422836) (lf 13624729795) (lf 13624729795)) (node (lf 140202699579599) (lf 1022431475763118118) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 3288473613) (lf 3375437) (lf 6936804522011184791584) (lf 3288473613)) (node (lf 1450033) (lf 1117018060839911524) (lf 1450033) (lf 1450033)) (node (lf 14698537163) (lf 136351925076026) (lf 14698537163) (lf 14698537163)) (node (lf 1859755) (lf 1022439175700070488) (lf 1859755) (lf 1859755))) (node (node (lf 14563877013) (lf 3252619) (lf 828753597881057318) (lf 14563877013)) (node (lf 66524279119913) (lf 136350046027806) (lf 66524279119913) (lf 66524279119913)) (node (lf 1513254010252525640) (lf 126458467762266) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2056419) (lf 8191345237617185357836) (lf 2056419) (lf 2056419))) (node (node (lf 14966579351) (lf 8925921326) (lf 936852083566051388) (lf 14966579351)) (node (lf 69823350956091) (lf 105557411676206) (lf 69823350956091) (lf 69823350956091)) (node (lf 135804653068439) (lf 846758100450377748) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072701) (lf 8117504219226196017166) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 286731) (lf 1148555360443547838) (lf 7969714097152671875092) (lf 286731)) (node (lf 106113677910169) (lf 138547525812270) (lf 8191345275000580702288) (lf 106113677910169)) (node (lf 105565935583390) (lf 1135019264605519918) (lf 105565935583390) (lf 105565935583390)) (node (lf 1117012018962432152) (lf 1022424877619511318) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 1138699) (lf 3440941) (lf 7674674279463350894614) (lf 1138699)) (node (lf 3959808043) (lf 1135012668274344000) (lf 3959808043) (lf 3959808043)) (node (lf 98530627489893313900199942) (lf 927853678659469366) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280612) (lf 1022438074040942648) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14161191059) (lf 3342681) (lf 882793494874718240) (lf 14161191059)) (node (lf 3691421747) (lf 8486276979910565527582) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301381) (lf 138551351017536) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 6493929530858903093260) (lf 15906480301) (lf 15906480301))) (node (node (lf 1319053) (lf 112159112134663) (lf 7305757426680649449520) (lf 1319053)) (node (lf 11585104751533025091626) (lf 9371756731943835041836) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14430134467) (lf 9372063008604333998182) (lf 14430134467) (lf 14430134467)) (node (lf 16980549813) (lf 6051252710184853962766) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1597579) (lf 3547567) (lf 8191147083631627206676) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 1116991672560844852) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575929) (lf 1144050653250650158) (lf 4362575929) (lf 4362575929)) (node (lf 191323345494106) (lf 1022424878290599968) (lf 191323345494106) (lf 191323345494106))) (node (node (lf 9887797121270329483268) (lf 3473719) (lf 855766399552307222) (lf 9887797121270329483268)) (node (lf 97318390292645) (lf 1135020364721520718) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486466157489704943750) (lf 16912449590) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870067985174806694) (lf 999902478013808700) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 47830836387863) (lf 3457381) (lf 7010555471708161441828) (lf 47830836387863)) (node (lf 93091568025198314593337364) (lf 837756396002263070) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232238784527) (lf 126457528238156) (lf 52232238784527) (lf 52232238784527)) (node (lf 15973843152) (lf 6936714439023520940044) (lf 15973843152) (lf 15973843152))) (node (node (lf 14832607381) (lf 1134993976442454046) (lf 846777891995222072) (lf 14832607381)) (node (lf 68723839311925) (lf 8486367059599694495788) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443285653) (lf 1022435872064864268) (lf 16443285653) (lf 16443285653)) (node (lf 16712130791) (lf 7305649321597894688782) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 188423) (lf 3260687) (lf 8191210134026410508308) (lf 188423)) (node (lf 30239724216359) (lf 1105974) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115557105825) (lf 9371783757939645825076) (lf 106115557105825) (lf 106115557105825)) (node (lf 52232909873183) (lf 1022431475628900388) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 113810124972175) (lf 3547567) (lf 8191093047033168429088) (lf 113810124972175)) (node (lf 8707709974640019669132) (lf 15436144742) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564270277) (lf 9150503897146556252218) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 1022435875822960708) (lf 614443) (lf 614443))) (node (node (lf 2214797333) (lf 3441003) (lf 8191246171619522560036) (lf 2214797333)) (node (lf 34638307581975) (lf 8043708244528061857822) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609439694991) (lf 139651802185806) (lf 122609439694991) (lf 122609439694991)) (node (lf 811059) (lf 8191183108030599725068) (lf 811059) (lf 811059))) (node (node (lf 10551960982613777367054) (lf 11543830572) (lf 7231979464182001549372) (lf 10551960982613777367054)) (node (lf 12953559221) (lf 139649520484396) (lf 12953559221) (lf 12953559221)) (node (lf 103367511432038939215151174) (lf 1022425976594284558) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1121531563521802424) (lf 7010609502809062080526) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1106053) (lf 3178785) (lf 6936714444521079078934) (lf 1106053)) (node (lf 7046766631) (lf 1035930177937129530) (lf 7046766631) (lf 7046766631)) (node (lf 1613893) (lf 9371972909123995729972) (lf 1613893) (lf 1613893)) (node (lf 1144036915530088654) (lf 846773493613166640) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 5436219409) (lf 3440975) (lf 8117396142730743578656) (lf 5436219409)) (node (lf 35737416622121) (lf 1144039658738401380) (lf 35737416622121) (lf 35737416622121)) (node (lf 8043708269824413548682) (lf 9371972912422530613306) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 124809334554716) (lf 1941613) (lf 1941613))) (node (node (lf 7969822190145161576596) (lf 3375485) (lf 7969840207837843128358) (lf 7969822190145161576596)) (node (lf 106115288703145) (lf 810742494416715820) (lf 106115288703145) (lf 106115288703145)) (node (lf 1513254010118275088) (lf 9298194960918998990938) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1859763) (lf 6789068429939049660430) (lf 1859763) (lf 1859763))) (node (node (lf 105014031999119) (lf 105562042269742) (lf 8191345264005464424508) (lf 105014031999119)) (node (lf 69823350956079) (lf 139646432886830) (lf 69823350956079) (lf 69823350956079)) (node (lf 9076770979996205891734) (lf 1022425976996937748) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389500989) (lf 5903633724897170210836) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 548899) (lf 8523849793) (lf 6789140490831622602772) (lf 548899)) (node (lf 1335331) (lf 837768495663366196) (lf 1335331) (lf 1335331)) (node (lf 139650863194270) (lf 14362001454) (lf 139650863194270) (lf 139650863194270)) (node (lf 12765696389844770185298) (lf 1022438071759241238) (lf 12765696389844770185298) (lf 12765696389844770185298))) (node (node (lf 11476770955) (lf 3440943) (lf 828744801788035094) (lf 11476770955)) (node (lf 12550758563) (lf 927853682484691020) (lf 12550758563) (lf 12550758563)) (node (lf 98531217821735768159698950) (lf 1135019264605519926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099008066820260004) (lf 1130507972691607612) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1466515) (lf 3473755) (lf 8191291205416773091360) (lf 1466515)) (node (lf 12550840499) (lf 918821190502826014) (lf 12550840499) (lf 12550840499)) (node (lf 121509793800333) (lf 9150620994035402981440) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 8191029985643268849676) (lf 7449927727) (lf 7449927727))) (node (node (lf 1548437) (lf 774706006252159006) (lf 8191201142220318539824) (lf 1548437)) (node (lf 12685107371) (lf 1135001672419295276) (lf 12685107371) (lf 12685107371)) (node (lf 14564352197) (lf 1022398488668962828) (lf 14564352197) (lf 14564352197)) (node (lf 2023543) (lf 6936696425724523053070) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 7305739396888977145876) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 102263507337270) (lf 99517413499043) (lf 99517413499043)) (node (lf 35737953509409) (lf 981883680853508148) (lf 35737953509409) (lf 35737953509409)) (node (lf 1810651) (lf 1022438072430329888) (lf 1810651) (lf 1810651))) (node (node (lf 11611021453) (lf 3227961) (lf 8117504223624242528278) (lf 11611021453)) (node (lf 103915728511141) (lf 1035945571099918422) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973286983) (lf 1117019159478976566) (lf 5973286983) (lf 5973286983)) (node (lf 108807751456828358694338600) (lf 138001326604348) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 84023517546404981246148614) (lf 3408231) (lf 7305739405685070168100) (lf 84023517546404981246148614)) (node (lf 103916265447573) (lf 7527109338470707314718) (lf 103916265447573) (lf 103916265447573)) (node (lf 100949364644900102929465358) (lf 9298185946023162839116) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15973613744) (lf 6936723446222775697420) (lf 15973613744) (lf 15973613744))) (node (node (lf 18144022421519) (lf 94567060062252) (lf 8191210153817619808312) (lf 18144022421519)) (node (lf 11658900736126696767540) (lf 112161729380396) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1098997070428668052) (lf 1022398488803180558) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16577781975) (lf 8117315068041846112270) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1237127) (lf 3227925) (lf 6493974572352735019030) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 136348368306230) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 869299194305118368) (lf 112162266251316) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 69825364418591) (lf 1022418281623388198) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 927828394321764486) (lf 3293509) (lf 747685506053357600) (lf 927828394321764486)) (node (lf 34637904994319) (lf 16912449543) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107537483) (lf 117660227125306) (lf 6107537483) (lf 6107537483)) (node (lf 2056429) (lf 1022431477910601798) (lf 2056429) (lf 2056429))) (node (node (lf 5972959257) (lf 3285391) (lf 7010555472807673069606) (lf 5972959257)) (node (lf 93696104730988573316399126) (lf 8043744273325080887326) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8781650092566125297862) (lf 9298140915524447191126) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056437) (lf 8191201122429109239820) (lf 2056437) (lf 2056437))) (node (node (lf 14966595743) (lf 1035922481355735084) (lf 8117423179721670639676) (lf 14966595743)) (node (lf 12685058221) (lf 9371981911925203976236) (lf 12685058221) (lf 12685058221)) (node (lf 122610110882003) (lf 1022439170734014478) (lf 122610110882003) (lf 122610110882003)) (node (lf 1024123) (lf 7305766415188206534670) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1646727) (lf 3326241) (lf 6936723451720333836310) (lf 1646727)) (node (lf 3825606697) (lf 1135009369739460666) (lf 3825606697) (lf 3825606697)) (node (lf 13490495683) (lf 9372080995515052818484) (lf 13490495683) (lf 13490495683)) (node (lf 1144036915261587614) (lf 1022431476434206768) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 14026940559) (lf 3244369) (lf 8117414157129253093408) (lf 14026940559)) (node (lf 11215908654132681342992) (lf 1144040758115811430) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 51132458688525) (lf 8486421113790339317824) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389501005) (lf 6124958620587021942796) (lf 8389501005) (lf 8389501005))) (node (node (lf 1794207) (lf 3473789) (lf 7231979452087373643814) (lf 1794207)) (node (lf 136901614280857) (lf 981879282806931500) (lf 136901614280857) (lf 136901614280857)) (node (lf 14027448465) (lf 138553766936676) (lf 14027448465) (lf 14027448465)) (node (lf 8389599349) (lf 8191020979543525720078) (lf 8389599349) (lf 8389599349))) (node (node (lf 8191210140627843072142) (lf 117656670355502) (lf 8191291221909447508030) (lf 8191210140627843072142)) (node (lf 69823216705591) (lf 1135009369000722478) (lf 69823216705591) (lf 69823216705591)) (node (lf 66526426882121) (lf 1022439171136667668) (lf 66526426882121) (lf 66526426882121)) (node (lf 1139548161054703804) (lf 6936651393026784149524) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 8191093040436098662420) (lf 1335429)) (node (lf 12013838499) (lf 927840488210939956) (lf 12013838499) (lf 12013838499)) (node (lf 4362592317) (lf 1135026961187029038) (lf 4362592317) (lf 4362592317)) (node (lf 14967087323) (lf 1022407286104293408) (lf 14967087323) (lf 14967087323))) (node (node (lf 13624270987) (lf 3260721) (lf 7674692293861860409366) (lf 13624270987)) (node (lf 33538124898317) (lf 1035940071326973957) (lf 33538124898317) (lf 33538124898317)) (node (lf 127008023060679) (lf 14362001462) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273252903) (lf 891816086956720188) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10182836929063844724740) (lf 3244381) (lf 999887085186564128) (lf 10182836929063844724740)) (node (lf 12550824083) (lf 1116979577059917854) (lf 12550824083) (lf 12550824083)) (node (lf 8707800064226900869260) (lf 113263388508236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958119) (lf 6789122472035066576908) (lf 1958119) (lf 1958119))) (node (node (lf 1810621) (lf 810734803271188510) (lf 8191345257408394657840) (lf 1810621)) (node (lf 1548349) (lf 102266124582956) (lf 1548349) (lf 1548349)) (node (lf 14161584277) (lf 1022408384273760268) (lf 14161584277) (lf 14161584277)) (node (lf 8121147447) (lf 8191075022739054264334) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 303109) (lf 3178765) (lf 8191183112428646236180) (lf 303109)) (node (lf 125905692598437) (lf 112159112134710) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691421881) (lf 7084387492795500675124) (lf 106115691421881) (lf 106115691421881)) (node (lf 1810637) (lf 1022418281489170468) (lf 1810637) (lf 1810637))) (node (node (lf 1171471) (lf 3391803) (lf 8191345243114743496726) (lf 1171471)) (node (lf 130304812916909) (lf 14630838362) (lf 130304812916909) (lf 130304812916909)) (node (lf 7047028805) (lf 7527136375461634375738) (lf 7047028805) (lf 7047028805)) (node (lf 1007725) (lf 1022431477373730878) (lf 1007725) (lf 1007725))) (node (node (lf 963853893275631750) (lf 3178857) (lf 7231970443788607258660) (lf 963853893275631750)) (node (lf 9002857885867424759972) (lf 9297996769550045495326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609573945547) (lf 9298122896727891165262) (lf 122609573945547) (lf 122609573945547)) (node (lf 958547) (lf 8117360102938608271372) (lf 958547) (lf 958547))) (node (node (lf 52229017165839) (lf 837764097751072812) (lf 8191246182614638837816) (lf 52229017165839)) (node (lf 139101174472891) (lf 9298086849239174463532) (lf 139101174472891) (lf 139101174472891)) (node (lf 52232775721043) (lf 1022408384407977998) (lf 52232775721043) (lf 52232775721043)) (node (lf 8121032793) (lf 8191147080333092323342) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 598023) (lf 3162391) (lf 7231844335302459260950) (lf 598023)) (node (lf 1035920284480454790) (lf 139647037456438) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4765294659) (lf 117659824472116) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612375) (lf 1022421580158320678) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 2214731791) (lf 3227975) (lf 7969786161343779700768) (lf 2214731791)) (node (lf 91277957943850287122169894) (lf 17046683655) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980291) (lf 9150566947541339553850) (lf 13758980291) (lf 13758980291)) (node (lf 2056431) (lf 124807858159686) (lf 2056431) (lf 2056431))) (node (node (lf 12416393367) (lf 3424627) (lf 6936804525309719674918) (lf 12416393367)) (node (lf 66524279136309) (lf 119857371365406) (lf 66524279136309) (lf 66524279136309)) (node (lf 8781650092566125265038) (lf 136353804124246) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056439) (lf 8191237151226128269324) (lf 2056439) (lf 2056439))) (node (node (lf 122606352326799) (lf 1144008872278605868) (lf 882808888037507132) (lf 122606352326799)) (node (lf 1564735) (lf 98959670804526) (lf 1564735) (lf 1564735)) (node (lf 135804250415303) (lf 1022407285298987028) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072827) (lf 8191210130727875624974) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1646725) (lf 3260709) (lf 747680008495218710) (lf 1646725)) (node (lf 11879653543) (lf 963875882433953856) (lf 11879653543) (lf 11879653543)) (node (lf 13758963909) (lf 12482723894) (lf 13758963909) (lf 13758963909)) (node (lf 811043) (lf 846777891659677752) (lf 811043) (lf 811043))) (node (node (lf 11879587985) (lf 3424599) (lf 7305766425083811184672) (lf 11879587985)) (node (lf 11879686313) (lf 1144050653854679160) (lf 11879686313) (lf 11879686313)) (node (lf 51132458639373) (lf 117660629778496) (lf 51132458639373) (lf 51132458639373)) (node (lf 2072813) (lf 8190993956846249820172) (lf 2072813) (lf 2072813))) (node (node (lf 1794187) (lf 3383707) (lf 8191210143922015158310) (lf 1794187)) (node (lf 1116998273120764072) (lf 1144008871808188460) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1728595) (lf 139653412798566) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 6789077437138304417806) (lf 8389566517) (lf 8389566517))) (node (node (lf 10625612834976808763408) (lf 1105966) (lf 972881980096708670) (lf 10625612834976808763408)) (node (lf 34638307647519) (lf 12885426222) (lf 34638307647519) (lf 34638307647519)) (node (lf 12691900403601495359512) (lf 1022408384944848918) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2089087) (lf 7674521155976508391444) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 90119) (lf 140203773386943) (lf 6493974571253223391252) (lf 90119)) (node (lf 1297071879269580816) (lf 136348368306222) (lf 8191345268403510935620) (lf 1297071879269580816)) (node (lf 140200686117051) (lf 981896874993221678) (lf 140200686117051) (lf 140200686117051)) (node (lf 136903762043081) (lf 1022420479572934678) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 1646745) (lf 3260711) (lf 792716004769005590) (lf 1646745)) (node (lf 1400875) (lf 1035933476337795136) (lf 1400875) (lf 1400875)) (node (lf 47834058006599) (lf 1116998268757737526) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 1022425979412856888) (lf 1876069) (lf 1876069))) (node (node (lf 10134659219) (lf 3227993) (lf 855771897110446112) (lf 10134659219)) (node (lf 12953460881) (lf 6862963501421172195358) (lf 12953460881) (lf 12953460881)) (node (lf 114912724082885) (lf 125357211287616) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 5903633720499123699724) (lf 15906676909) (lf 15906676909))) (node (node (lf 14698373267) (lf 3539327) (lf 8117396151526836600880) (lf 14698373267)) (node (lf 1531963) (lf 7600869300864496861228) (lf 1531963) (lf 1531963)) (node (lf 1728707) (lf 9371981942711529554020) (lf 1728707) (lf 1728707)) (node (lf 16712114357) (lf 8117243010447808053262) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1597575) (lf 3449251) (lf 6789194534027151147028) (lf 1597575)) (node (lf 1351717) (lf 1026919680147488820) (lf 1351717) (lf 1351717)) (node (lf 4362592289) (lf 17046683694) (lf 4362592289) (lf 4362592289)) (node (lf 1810525) (lf 1022420480244023328) (lf 1810525) (lf 1810525))) (node (node (lf 9887652990688889487364) (lf 3522869) (lf 7969849206241004863510) (lf 9887652990688889487364)) (node (lf 90673421238059478307651620) (lf 13825531982) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8486430125394151096454) (lf 15301640246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720846534) (lf 972880880249536572) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 12147957909) (lf 3514795) (lf 747687705076613156) (lf 12147957909)) (node (lf 31339638464533) (lf 8486313008707584557086) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523139655) (lf 8486484170782192386124) (lf 44535523139655) (lf 44535523139655)) (node (lf 17114718415) (lf 8191075021639542636556) (lf 17114718415) (lf 17114718415))) (node (node (lf 14832377997) (lf 10604306462) (lf 7969840217733447778360) (lf 14832377997)) (node (lf 68723570860085) (lf 7896071249239915102252) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564237461) (lf 1022424876948422668) (lf 14564237461) (lf 14564237461)) (node (lf 7986798647) (lf 6936714440123032567822) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1613957) (lf 3162383) (lf 8191201126827155750932) (lf 1613957)) (node (lf 8412526040113556504708) (lf 119855693643830) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691323553) (lf 102266661453876) (lf 106115691323553) (lf 106115691323553)) (node (lf 69825364451415) (lf 1130507971080994852) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 81605370651179753903570950) (lf 3244349) (lf 6936714450018637217824) (lf 81605370651179753903570950)) (node (lf 8707709976289488486564) (lf 15301910628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027399367) (lf 9371810782835944980538) (lf 14027399367) (lf 14027399367)) (node (lf 909355) (lf 124807321288766) (lf 909355) (lf 909355))) (node (node (lf 2214797335) (lf 3342697) (lf 7674701308757696561188) (lf 2214797335)) (node (lf 34638441930791) (lf 8486421095098641645598) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609573945487) (lf 126457662455886) (lf 122609573945487) (lf 122609573945487)) (node (lf 974899) (lf 7674674273965792755724) (lf 974899) (lf 974899))) (node (node (lf 52231030431759) (lf 963864887183458348) (lf 8191327247407931654200) (lf 52231030431759)) (node (lf 139100906021037) (lf 126455380754476) (lf 139100906021037) (lf 139100906021037)) (node (lf 65426915254295) (lf 855762001170251790) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641107641) (lf 8117396132835138928654) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 598041) (lf 3408159) (lf 720658410730946582) (lf 598041)) (node (lf 2751782949) (lf 12483354682) (lf 2751782949) (lf 2751782949)) (node (lf 14161600707) (lf 138550545711156) (lf 14161600707) (lf 14161600707)) (node (lf 122609976598687) (lf 1022435873809694758) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 5435957261) (lf 3457357) (lf 7010591498306157215776) (lf 5435957261)) (node (lf 26941189365801) (lf 1135032459349426276) (lf 26941189365801) (lf 26941189365801)) (node (lf 13893197963) (lf 138550948364346) (lf 13893197963) (lf 13893197963)) (node (lf 2056363) (lf 124809066119256) (lf 2056363) (lf 2056363))) (node (node (lf 12416458905) (lf 3449251) (lf 7010609516003201613862) (lf 12416458905)) (node (lf 94298575369917379513745432) (lf 138549069316126) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 12396576851988690042896) (lf 136354072559706) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056403) (lf 5534689832924518449166) (lf 2056403) (lf 2056403))) (node (node (lf 12819095695) (lf 9060139054) (lf 8117540273311982485564) (lf 12819095695)) (node (lf 35738356211759) (lf 112155286749230) (lf 35738356211759) (lf 35738356211759)) (node (lf 9076798002144061571270) (lf 1022420479438716948) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566557) (lf 8191327224318187470862) (lf 8389566557) (lf 8389566557))))) (node (node (node (node (lf 548875) (lf 1148555359906676926) (lf 8117288049742616723476) (lf 548875)) (node (lf 12953329817) (lf 139646903238702) (lf 8191345279398627213400) (lf 12953329817)) (node (lf 139650863194298) (lf 13825065006) (lf 139650863194298) (lf 139650863194298)) (node (lf 1794139) (lf 1022425977131155478) (lf 1794139) (lf 1794139))) (node (node (lf 1006739467) (lf 3457325) (lf 7969822184643240591382) (lf 1006739467)) (node (lf 11611234467) (lf 1144019867394883648) (lf 11611234467) (lf 11611234467)) (node (lf 98531217785703672605851654) (lf 981896874993221686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076771388835266596) (lf 124806918635576) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1237139) (lf 3359067) (lf 8117459193125526880288) (lf 1237139)) (node (lf 3959857203) (lf 9297933719155262193694) (lf 3959857203) (lf 3959857203)) (node (lf 130306155323589) (lf 139650862661696) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 6789077436038792790028) (lf 1957999) (lf 1957999))) (node (node (lf 1548449) (lf 1105925) (lf 7674692308155511570480) (lf 1548449)) (node (lf 11585104750433446281258) (lf 837764092583657516) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14430134419) (lf 9372081032898448162936) (lf 14430134419) (lf 14430134419)) (node (lf 2007269) (lf 6125039686479826386958) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1335443) (lf 3383707) (lf 6936804515414115024916) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 1135006071204577332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738221944865) (lf 1144052852273938478) (lf 35738221944865) (lf 35738221944865)) (node (lf 191323345494092) (lf 1022425977802244128) (lf 191323345494092) (lf 191323345494092))) (node (node (lf 11610988683) (lf 3506487) (lf 8191237156723686408214) (lf 11610988683)) (node (lf 103915728511147) (lf 1135020364855738446) (lf 103915728511147) (lf 103915728511147)) (node (lf 1646665) (lf 17046683702) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 1022439173821022268) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 47832447049751) (lf 3506533) (lf 8191147092427720228900) (lf 47832447049751)) (node (lf 93091568025196665124454420) (lf 918821190502891550) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 43435743043599) (lf 136353133035596) (lf 43435743043599) (lf 43435743043599)) (node (lf 15973843120) (lf 7010501415318493364236) (lf 15973843120) (lf 15973843120))) (node (node (lf 14832607373) (lf 1134993976576671774) (lf 7231979461982978293816) (lf 14832607373)) (node (lf 68723839311917) (lf 9150449846254446313516) (lf 68723839311917) (lf 68723839311917)) (node (lf 1098999269854691524) (lf 1022438071088152588) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16712130775) (lf 8191093037137563779086) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 319495) (lf 3326223) (lf 855765300040679444) (lf 319495)) (node (lf 56628003282983) (lf 125353251864630) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115288670369) (lf 105565196386356) (lf 106115288670369) (lf 106115288670369)) (node (lf 69825364451359) (lf 1022438072698765348) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 711647915559436422) (lf 3178821) (lf 738678306798600224) (lf 711647915559436422)) (node (lf 8707709976289488437388) (lf 16644087928) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564335817) (lf 9298077849736501100602) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 1022438074846249028) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3825410069) (lf 3457387) (lf 8191327236412815376420) (lf 3825410069)) (node (lf 93696104730989123407855654) (lf 113260301500446) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609439662223) (lf 9298276019115222040654) (lf 122609439662223) (lf 122609439662223)) (node (lf 679987) (lf 828739304229896204) (lf 679987) (lf 679987))) (node (node (lf 10805829783) (lf 1026915281966759980) (lf 7305766440476973973564) (lf 10805829783)) (node (lf 139101174472885) (lf 9371972904725949218860) (lf 139101174472885) (lf 139101174472885)) (node (lf 103367511432038939215151126) (lf 1022431474152505358) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121531563521802424) (lf 7674692289463813898254) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1187975) (lf 3211553) (lf 7010501420816051503126) (lf 1187975)) (node (lf 3288670245) (lf 1116994971095728186) (lf 3288670245) (lf 3288670245)) (node (lf 11953832472922519257092) (lf 9371981916323250487348) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1004422578034032798) (lf 1022421580829409328) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 9731956877) (lf 3457359) (lf 8191183119025716002848) (lf 9731956877)) (node (lf 35737416605737) (lf 1117019160485757030) (lf 35737416605737) (lf 35737416605737)) (node (lf 1679437) (lf 9298276008120105762874) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 124809468772446) (lf 8389501029) (lf 8389501029))) (node (node (lf 1302675) (lf 3391869) (lf 8117414160427787976742) (lf 1302675)) (node (lf 106115288703129) (lf 94561624244268) (lf 106115288703129) (lf 106115288703129)) (node (lf 14027448525) (lf 9372081016405773746266) (lf 14027448525) (lf 14027448525)) (node (lf 1728691) (lf 7010429358823966933006) (lf 1728691) (lf 1728691))) (node (node (lf 122606218043535) (lf 105562176487470) (lf 7674728344649111994430) (lf 122606218043535)) (node (lf 69823350956063) (lf 864793387331960878) (lf 69823350956063) (lf 69823350956063)) (node (lf 9076798002144061472918) (lf 1022431474555158548) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389369917) (lf 6051207677487115059220) (lf 8389369917) (lf 8389369917))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523817025) (lf 6936714443421567451156) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 837768495797583924) (lf 2617548835) (lf 2617548835)) (node (lf 139650796044446) (lf 1135024762163740718) (lf 139650796044446) (lf 139650796044446)) (node (lf 12765696389844770185290) (lf 1022439171270885398) (lf 12765696389844770185290) (lf 12765696389844770185290))) (node (node (lf 13624254603) (lf 3457327) (lf 7010609507207108591638) (lf 13624254603)) (node (lf 12550758539) (lf 13691297868) (lf 12550758539) (lf 12550758539)) (node (lf 113812943986883) (lf 13825065014) (lf 113812943986883) (lf 113812943986883)) (node (lf 1062975421309026468) (lf 882808887701962812) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1728659) (lf 3490139) (lf 936836690403262496) (lf 1728659)) (node (lf 12148170915) (lf 10603577374) (lf 12148170915) (lf 12148170915)) (node (lf 130305886822541) (lf 9298194946625347829824) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735119) (lf 675616916899020812) (lf 8523735119) (lf 8523735119))) (node (node (lf 1810581) (lf 774706006386376734) (lf 8117423173124600873008) (lf 1810581)) (node (lf 12819325107) (lf 1144008871808253996) (lf 12819325107) (lf 12819325107)) (node (lf 14564352149) (lf 1022399588180606988) (lf 14564352149) (lf 14564352149)) (node (lf 8523817079) (lf 7010483402019495477262) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1089541) (lf 3260681) (lf 7674674278363839266836) (lf 1089541)) (node (lf 125905692565667) (lf 102263641554998) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362543153) (lf 12080037940) (lf 4362543153) (lf 4362543153)) (node (lf 14832853197) (lf 1022439171941974048) (lf 14832853197) (lf 14832853197))) (node (node (lf 13758505101) (lf 3277113) (lf 8191291199919214952470) (lf 13758505101)) (node (lf 97318390243469) (lf 1135024762902249558) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047028807) (lf 1135043453861691446) (lf 7047028807) (lf 7047028807)) (node (lf 13282196222757367775272) (lf 1022424880303865918) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 118208171548823) (lf 3424615) (lf 7674674287159932289060) (lf 118208171548823)) (node (lf 134702859493557) (lf 102265185058846) (lf 134702859493557) (lf 134702859493557)) (node (lf 100949364644900102929432590) (lf 9298194953222417596492) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15839396016) (lf 7010510422517748121612) (lf 15839396016) (lf 15839396016))) (node (node (lf 34636831121431) (lf 810742499852582956) (lf 855785091249979448) (lf 34636831121431)) (node (lf 106115557187765) (lf 9150503889449974857772) (lf 106115557187765) (lf 106115557187765)) (node (lf 1098999269451923604) (lf 1022399588314824718) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1144050661371723990) (lf 8191102044336818536462) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 1368199) (lf 3277077) (lf 6789122477532624715798) (lf 1368199)) (node (lf 88859811120682653817520134) (lf 136348502523958) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 869299194305052832) (lf 113261777895476) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 69825364353055) (lf 846767996055027750) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 927828394254614662) (lf 3342661) (lf 6936768493214165762080) (lf 927828394254614662)) (node (lf 25841409253391) (lf 16912539772) (lf 25841409253391) (lf 25841409253391)) (node (lf 5167996939) (lf 8412679170193105797178) (lf 5167996939) (lf 5167996939)) (node (lf 1941707) (lf 1022435875957178438) (lf 1941707) (lf 1941707))) (node (node (lf 5973155865) (lf 3482023) (lf 7969786164642314584102) (lf 5973155865)) (node (lf 1515577) (lf 117658348077086) (lf 1515577) (lf 1515577)) (node (lf 8191291231262545068174) (lf 9371927891819419615318) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007267) (lf 846753702739410956) (lf 2007267) (lf 2007267))) (node (node (lf 88521357582479) (lf 1116987274514333740) (lf 8191210156016643063868) (lf 88521357582479)) (node (lf 16980091061) (lf 9298276000423524368428) (lf 16980091061) (lf 16980091061)) (node (lf 122610110881991) (lf 124804100063246) (lf 122610110881991) (lf 122610110881991)) (node (lf 1040507) (lf 7674701296663068655630) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1187973) (lf 3178789) (lf 7010510428015306260502) (lf 1187973)) (node (lf 7046832169) (lf 1144016568860000314) (lf 7046832169) (lf 7046832169)) (node (lf 13758931139) (lf 864793387331960886) (lf 13758931139) (lf 13758931139)) (node (lf 827491) (lf 1022438073504071728) (lf 827491) (lf 827491))) (node (node (lf 10805715085) (lf 3260753) (lf 8191201133424225517600) (lf 10805715085)) (node (lf 11215908654132681310224) (lf 1144040758250029158) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51132727140421) (lf 9150503900445091135552) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389500973) (lf 6493893502061884063756) (lf 8389500973) (lf 8389500973))) (node (node (lf 1532051) (lf 3506557) (lf 7305766428382346068006) (lf 1532051)) (node (lf 136902151184553) (lf 11543101484) (lf 136902151184553) (lf 136902151184553)) (node (lf 14027432137) (lf 139653278580836) (lf 14027432137) (lf 14027432137)) (node (lf 8121131109) (lf 5903633721598635327502) (lf 8121131109) (lf 8121131109))) (node (node (lf 1318945) (lf 117656804573230) (lf 936853183077679166) (lf 1318945)) (node (lf 34638576082975) (lf 1144016568389681198) (lf 34638576082975) (lf 34638576082975)) (node (lf 66526426882073) (lf 124804502716436) (lf 66526426882073) (lf 66526426882073)) (node (lf 1139548161054572732) (lf 7010438369321756573716) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 738671709728833556) (lf 1597573)) (node (lf 11476983971) (lf 927840488345157684) (lf 11476983971) (lf 11476983971)) (node (lf 35738356228129) (lf 15301640238) (lf 35738356228129) (lf 35738356228129)) (node (lf 14832853203) (lf 1022408385615937568) (lf 14832853203) (lf 14832853203))) (node (node (lf 1400971) (lf 3309873) (lf 7969840199041750106134) (lf 1400971)) (node (lf 33538393350181) (lf 1035940073407561804) (lf 33538393350181) (lf 33538393350181)) (node (lf 118211393151171) (lf 1035945568885194806) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798918) (lf 1022425979681292348) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1243022086067363844) (lf 3277149) (lf 6789149506826970382372) (lf 1243022086067363844)) (node (lf 837768498751226002) (lf 1144001175226794014) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8707854109071898132620) (lf 8486430127586663841868) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2089199) (lf 7010483400919983849484) (lf 2089199) (lf 2089199))) (node (node (lf 10805747853) (lf 86870344515614) (lf 7010609525898806263864) (lf 10805747853)) (node (lf 35738222026805) (lf 9150422824656682041388) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832836805) (lf 1022413881831981068) (lf 14832836805) (lf 14832836805)) (node (lf 8523800679) (lf 720654012684435470) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 565253) (lf 3195149) (lf 828743702276407316) (lf 565253)) (node (lf 125906229502117) (lf 113258623778870) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691421873) (lf 7527109350565335220276) (lf 106115691421873) (lf 106115691421873)) (node (lf 2072797) (lf 846766896543399972) (lf 2072797) (lf 2072797))) (node (node (lf 25840603766799) (lf 3440955) (lf 999881587628425238) (lf 25840603766799)) (node (lf 130304007577741) (lf 1026940570734198874) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973352521) (lf 8043645209526441345082) (lf 5973352521) (lf 5973352521)) (node (lf 893003) (lf 1130517868430622782) (lf 893003) (lf 893003))) (node (node (lf 963857191877664902) (lf 3211625) (lf 7969840206738331500580) (lf 963857191877664902)) (node (lf 9002857885867424759956) (lf 9371783745845017919518) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609573945543) (lf 9371909873022863589454) (lf 122609573945543) (lf 122609573945543)) (node (lf 958515) (lf 8191147079233580695564) (lf 958515) (lf 958515))) (node (node (lf 52231030448159) (lf 864785695381127212) (lf 7969930289725995352120) (lf 52231030448159)) (node (lf 103916399665325) (lf 117659287601196) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232775721031) (lf 1022413881966198798) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121032761) (lf 792711606722494478) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 204817) (lf 3211543) (lf 7674566193072293806102) (lf 204817)) (node (lf 1035920284480454790) (lf 864793391962521658) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5570601027) (lf 119858847760436) (lf 5570601027) (lf 5570601027)) (node (lf 122610245099679) (lf 1130507971215212582) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 3288473615) (lf 3260743) (lf 8117360113933724549152) (lf 3288473615)) (node (lf 91277957943850287122169870) (lf 17046757502) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698520779) (lf 9298140900131284402234) (lf 14698520779) (lf 14698520779)) (node (lf 1958091) (lf 1022435876628267088) (lf 1958091) (lf 1958091))) (node (node (lf 14563877015) (lf 3473779) (lf 7010591501604692099110) (lf 14563877015)) (node (lf 35737953558553) (lf 9371927861033094037534) (lf 35737953558553) (lf 35737953558553)) (node (lf 8781650092016033906830) (lf 138552827412566) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023651) (lf 8191291194421656813580) (lf 2023651) (lf 2023651))) (node (node (lf 122608365609119) (lf 1144008872412823596) (lf 8191246184813662093372) (lf 122608365609119)) (node (lf 35738356244535) (lf 12080021550) (lf 35738356244535) (lf 35738356244535)) (node (lf 119311441649815) (lf 1022408384810631188) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 855762001505796110) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1253521) (lf 3309861) (lf 6936768487716607623190) (lf 1253521)) (node (lf 12416524455) (lf 12885991488) (lf 12416524455) (lf 12416524455)) (node (lf 15369576645) (lf 1135009369000722486) (lf 15369576645) (lf 15369576645)) (node (lf 1876195) (lf 1022420481854636088) (lf 1876195) (lf 1876195))) (node (node (lf 14027071633) (lf 3473751) (lf 7674701306558673305632) (lf 14027071633)) (node (lf 106114751766673) (lf 1144052852743716988) (lf 106114751766673) (lf 106114751766673)) (node (lf 59929625468941) (lf 119859653066816) (lf 59929625468941) (lf 59929625468941)) (node (lf 1941709) (lf 5534689831825006821388) (lf 1941709) (lf 1941709))) (node (node (lf 1794235) (lf 3408255) (lf 855775195645329446) (lf 1794235)) (node (lf 1116998273120764056) (lf 810742494550982700) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 6107619411) (lf 138555109113976) (lf 6107619411) (lf 6107619411)) (node (lf 7852564533) (lf 6936651389728249266190) (lf 7852564533) (lf 7852564533))) (node (node (lf 1297054836638023696) (lf 125353251864622) (lf 8191345265104976052286) (lf 1297054836638023696)) (node (lf 69823216672815) (lf 1116998268757737518) (lf 69823216672815) (lf 69823216672815)) (node (lf 1549304248486395928) (lf 1022413882503069718) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 8523735135) (lf 7969669061156398088212) (lf 8523735135) (lf 8523735135)))))))
set_option maxRecDepth 524288 in
private def p38464 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x205456f49c18dba1d943ae92670d520a140458a890fbe2a443f18a6113de0fe42078a3b04a2397a4deca270eca1d7436e87e30eaa4c949a18a010e5e1cb434987cb0d2a0a1408080470116499c01280590d5228bc4ed89bd14c22a2453583a9074e270411f8a1a937b1b743b2875d0d5201643ef87e3137a29ac40a8af6937b0ebc1d683a3137a08fc50b49db8dba1d943ae86a900b21f8c5798a75151a276c5354a2f850a0dc4180824093b70e841cf89db047e28ba535ceb51cb61a747504a01944e1b746898a01050a1cba513c75d0dba1d5439684cf0f9128066899343264a4d1c6618ae90fbe1f8c513933b267a0c1c5008443265a0fe474a4a27944e0c1c1818a6a99871b743974a6b99860ea45d54a27944e2a0c542808a944f0dc4513924314d20e9c5124a2794d60e9c513534981fe022a9a3cd7508324cea689c75d0eaa1f2a574cae715d24c8c6895345816a0b2a9a1c75d0eaa1f240b587caa64b1d543ae93250f954d06026885f02654cfe5638ac90115280650089ff26454cf65358a6926454cee3ef932ba65635da99cd22311514cde2ff883780d620dc4845331a66220d299ac4bf02aa17fc2b69333920e4cc64b288f4a65f0c0c0455325a64a35d43ef875d0dba1d54397872d0f9211241428101099e05ac995932c90f7259443d532d95d62bb4045532b902a341a992c7650eba1b743f18755264a1cbc3e5869508920ad41ed532981ea022a993c16b0115245e3d086470afe185448b8927118626141c686c710054c963b2875d0f0e1f2c1998694a6470c1c182808aa63b0a2c1d4838ca42f1f7431f92168b730e3498e861a8b6316c43ac85b8a643119c23085aea63f1f6418883910c2a4c7646288cd12314c6e3ef87b10e46202a981c7a926054c663ee878b0c7e1fca98bc0fd04254bb6976880a91fb259c47e48f1924e23c298ac16b050a4c4e080808aa6232334462530f915a4c364ab8938a5331b3c94c88c0a52f1f6c1fa9296a6171f6c18883f307114c2625186a6a60f48f44b653058fb60f7c94b524b8fb60f8c982838b0d9a492a982c3e324394a8633c92a0a60704bc1aa530189161a7a97fc75b063616bc97ec47700694bee1428384a5f315bc2ac52f790e64bd641b806aa5e721c445ac965116922e649288b8a5e315fc2e7482f905e222a977c6ff0e594bb63b1839a929f253c36752eb8e3e2022974c70125cf139496552e581863bf24b7c0c31fa52096412896ea5c71d6c3b785b2a5bf1c3496f52e185220f1496fc0b90595243e4be890ea5bb1c6492052db8f164b6631f87f6a5af0f243f187090c821fe296ac71f101d4b4e390926aa5a3043c0a045ef8fc617ba95bc587256d4b3e3f1840b10214b3606683088bdf102c40745e98bde1d842f452cb8e421baa964c4e709c600d2351c6790d454b1e340872509461ed435652c589b64ab2961c7b310114b0613d869484bb1a04342825ca57f20bc4a486ce92971b3c16e894b12e2224a415c82b122d4af605c82cca57725c448844dd89c2137401a523ba476244295cc0a108d24ade08b8034a56b4a944c052b38d061a1401a48e792ae239a958c181030600d2957c27904e644ca956c70d24d54aae33f870724d5226633c86cf12962094449893512fe0b8c3518531100520a633c88bd118220944148893126a253c17186a30a5e1b3a416c82d1131209e3eb88031302209c455897f104a22f41468311253a0e24214c429069d4aa635092a7912a4a964b38936a5470a3416e437f86fe1b3a950c48b0d454a7e49c895711fd4a76401928f05b94a6e36789152533255c4a7529786220e2294ac28d06220e42281c6130a062396487897d11c94a4e487897d12d94a464ab8896a51f225c4ab8982a51b015c12d436986d201ac45b883792aa20da945c461094d0d16022827b0432091219dc33b0eb60d12944c05704fa096a943c853021b25ac437410b821a042c3b85285862a0e6a2eac5d50bb21dc2941c04302c6022a940c6810d4a1baa93fc219048609043c8833ea4fb0864121527b8f260cfa93cc05908ca136c25252778a7a15ea93ac67f0d06120a939d0fd096e441a938d26b0dd61f840c4526d84fa09ec163510da4da443425c9116a4df087c14c526d898212f4884526b8fc60a443755269801a000414f822ca4cf015c13f808aa4cb188c375526389be1baa930c96b1135497e34087df0f621dc292ec38306f61e1c1a1525b8316063c1a15259833e06941a1487992d621e292bc27b00ae086412f525580ae09f413048d992d22362929c391039a494645e897110cd493e3ea924d0c2e0e2c487873f105e25b43f8524d8faa22ec461882f105625b448b86150c2e1cf435f87f0a4971d3c30c52498522491e0cd82cca48b1f7438187890fe9490e1bb8379011549063eb87a30802200a4acc6bb0fe225b441788bb12b20e2436587508d771aec3608751071248fe4ae8967117d48f64be88baa47720944bf521f8cee1dfc379921ea4730c541a152378cfe1a4a91ac22705ca0a9a919c2e5055148c61b8833ea45f13343e4522d825e0722915c7e10b16196c2728624a45308fc913c67f09021a62912c97f244725c445e5221861e0e2290fc22b0d1d0dfe4b8894a86fb0dfc042837ca43b1f641c6521b92fa25ea90cc37102520cfa90bc78b0ff54856146828b16f1) (ReplayFast.packedGroup 6 0x8ac1289130a6fb1a049d95131a24241a47d08441036a4302861c30105220b22543c7ab26fd29d644582a714bf0b943974a39a26241b41a5912094330cac1538939914a223e4ab888e917b2b4c3ea804726ee010c022875d117a1d5c340876d12724df453a8a8313da297c54390c314321bbc3bd8343068228e41ce835707e20c4412887a70fe20d3c455897294eb1d7c340939f26fe205453a539f8ebe103c20681eb25d54e661288acaa6fb24e445e868115a6011c9bb875d27324ec49be53998efa1d7c3ea8a8313da297c37783a721861fc44b6897d117648841ee83f926fe2a3a861c76b0eae010c02389bf8c4e16da49cc06d00f622f412e868100ee0104022893913da2a1c8618a1927760efc51c8309137e09447298d9d054238ea861c8bd0d0224e454389ed00da01ec12e8079008601141908a3906f6094472a8ddf064e38ea49cc8bd0ebe1b94569875d127220549da937f21864e649df89e0a1870104022839d075e4eec861539980da01ec12e939907261a0472c93bb04a228a2861c2cd136d24e645e8ad30eba20543af8079064201ec1bd804726ee1a049cf937f075a0e4c02180451bce39041938e7e917b2b4c0239377008601b400e804500f61d7486193b70ffa4ee440a8a8313da297c50c86770e320a341fc825b1472103c9d987a306222a1c128917522461a243508935127225c44ab88bd115a4a5c1a7839d06ae0cea9dcd3b914324efe1e093baa77b1c8439753bb808601143c39238a77320549dbca7f276e01b403d801d04b64ecc023937726fb4df453ac06d00f6007412d8045008e296c5078aeb15ea103c53b83e70cee1c543d3825122ea448c1d1828d0d124c1453a86a0a76f4ed438f807b00ee010c0228a210f0e0c541a183bf06121cba9ccc043008a4e6450953b58086011451893998f0e4e62861cad32752430a9d8c7fd00f20c8403d837b00da007412d8043008a103c40a89ed14be28e454383f904a2457c81183272245430e036807b003a096c9d9804726ee01e403b875d21864e7c3d593b0a73f01e4190807b06f601b400e825b14b62a3c5078aeb22c32bd41ac825122c1430e036807b003a096c9d9807906420dec3ae90c326fa296c2078a8f141e2bd41f3939ea6fb1eac975937f03d61032910c28d2441430e03d8ad3008e4ddc03b875d26fa0c2486187ab25d61c7c9bf87330726010c0208019003e06c430e83990dd614f428484eca187430c57553b38f5a4dea9d8d2eb26fe077c10953af855e1baa9d6d3a704964eae17282dca753205453f53a78e3a1cba861c07700f60c240228a8f141e27741d682e90456430c8958427072644b29d2c57f0c8e18528e6d1cd23b123be4ab88eea39b1a248e65375808601149ba539784564e5a9d1c31f0ee14e863ed828d07e20e229c3c301270d4e7e128835922bd4df6020804526f94e76021804527214e6e021804527330c541e08342a72f1bcc33b877f07560c341ac868d272b0cac496c92d12ae22929c9c28b07424c129c8c371271f0f3419d538d9256259c446538986024e229c5c6a114ea0e229c4c04500824e1e1e882cea70b1b8439952a9a52223028d7d049064e46ba91fd23f0ea10b8638a87a704a24aa4170538384ce39a29aac06b26aa02b29bec291078a0b327c6d37d0082011477980e31f194df6020804526f94e062a885430e594dfe38f880aa6fb037406d8f188a5f0a24379822b0a5d45961159120a2c30114023911f22ca1a248b0537b8e3a1aa29bcc66925d544962c286350b6d14be3cf87170fae0ffc1288fa1224a14bc44c53778cfe4dda49bc93712ce23b29bbc7830d254dd61b88340a6e7255c49653718ad608149b7c8f712aa21ca41ac965106a01aa9b6c8f903fe232c43a53318ad64cc4035536b82ba022a9b4c60b0f994d9e30185eaa6cb20545b4485d92d221724dec1671379256e4b8895b0ea129b655c881514f928ae53683a714552e0e61e8b99074e2e0a61ec3a9076230f2689c1ff1a2621829b1c0e9040d4d8601f935902364d7e482885392d6214a9aec5c5156549866b586291a65241e483896526a520fe41f926105f14d6e1d38b9c971b2e341d38ba2a6b312ec2ff535780d6029c9aaca0110654d4e4388206a6a30414099534fa69e35343228d60a69f191c3258d3aa69b35ac9a5cd410ca235429a3cd0f19fe191c67e534382be04e299ecd831ad2191c6af410d821a20fa99dc02b264b00bc0c4529f8952157a75ac30f062230e2750c9811157259c4554e9b8efe3a564b3895d0ea1397e4b289069cb721b4423c969108d390e4838d1392ca21c2661c06b106625ac429811a95d301ac419896b10a6047a53ad30d118129ae43881fe945f1e942e6929f0d3d289e4798a0192d620fa4e0c169137b03f4045475d937a289c3ae86dd0eaa1cbc39687cb26860a1408089c115a62b5c04549c18eaa1d743e587df0fc627040228a6b06e211241808443145e285c5008a15137608ac7234a6b94fe205456d4a2f808a011c75a8e430d123a6a500c7e31402285c4f483ff1469285e1d483a7136d28063ef87e313ba0ea453b49c182021d543ae87cb050a4d0c3ef87650dba1f8c0459267004a01643548a0113820dc42248301088628bc50b8a6b0fc6299c1d489cc942f29b457b8a2b14a6275411583a707ea44ea500c7df13b7)) (q (ReplayFast.packedGroup 6 0x1549a14a878fbe2a1a96cc7df26fd4b56340937a936315bc4d8495d8dfe2572968c70d25c11d763ee875ca5871f7c96a52c18fba4b62953c7df25d54a7e3ef92c2a51709ec94652858fba4b6a93ec67f258149d602c928aa45f015496852138fc64a128bac27b24f9097e02b825e84c7015c13144a980b212a2256c0590959129e02c84a6894b016425244ab80b212aa406c7df1019202e3ef880a901f1f7c40748098fbe2022408c7df1021098602b82608487011412146258fc218923fbc7dd0fed0896342822488d71a0c23540d380a6034a06bc05301ad1ab634086ac8277015409d413d80aa04f20a0c055028104fe02a813e81ab014c06a40cf80a6033a068c05301a102ee02080ba8273015409c46958cfe1a52355c6810d551aa634086a88d4f1a043534241808a0902124c045049109160228244848f01141234483808e120a1cdc7e307351a5e33f86968d3319fc34c47fb8fba1fea3fcc7dd0ff11fd63ee87f48fe71f743f94f0b8faa3c2a54fc7d5153d455637d937684bb015c12e5151808e49d28a2d24d2439207640e8016a26b4aa4171513189664cc288fc0cf0136430e04e86ea8b1f12a434184670ee116362c6858f00693eb60a893609f57454c8c2834b20fd3e367c690e5086e435a7c6c439087646127bcc1b1012602ea7b5c359272e08ac89a869d223d3cae3ab875f0f913c2e3ec87db19bd35be38c86570186490494782e295d71e0c3e44aa98de608ac1534aa39ad2193c5b34a9f8fb21f5c6b74a938d024c2253ac78526d122ee18188ba94bf352c3288d5e947f484c8a88689240d1a4e3c1922f0d2528c63d78785143b180c3e644e7805a139c94f4a1585220f140c682ca8fa7352c3258d688fa31f443a987d293c31324266846a936f1f243e5816b06f526c639084db0ab526363c285850ee1262e7ee91f50a5647ca4aec721129315bc39948bd8f0a18243e448bb8e4215d439948978e4215cc396452f86e20cea036c8bd008601149c8806c85d726e44d983f11375096e33c87150f4e26da127c9d3137226cc4dd86790e2a1e9c128828d271501b6510804726ee2b1c569875d117a093c2978949150e01b400e807b05d6096c4fd889726fa08ac022939922450bae3ae8ad3117a093c297894913f61d7454382eb14ca0fe452d42eb851208ac33b8ad30dee1df445e89b108321f540218041006e011402387b91e5e40648a28a65061e488445d897d1252222c450896d14ea1a34153832b0fe21b7c13b84bd05d6053c31384fd06d214844c6489787e20ffc53b452f95a622f43ae824f13621f54023937700da007403d83dd1316096c9be852f13c2289450a8a290dde0a34188838904a21e9c38a88c11052255c44b8a1c8a5f01b403d801d0eba2b4c45e824f1362262c12d937d07ba1f54023937712921bdc29789ff14d22b84144922104a21e9c38a88c11052255c5548897912e1c8452f82dc8a5f2b4c3ae88bd049e26c44c589490dee0c343be806d00f6007412d937d07ba1f5402180470cee14bc4f48a0305160e243d388bb117e25f44b3896d12ba1fc43a886270f0a15f42db452f8eba2b4c45e824f1362262c4a4822b0cee007400c86f70efa01b403d825b26fa0f743ea80770082007c022804700fa0a245329221117625f4494888b12da29d434782ab0fe21b7c38f87210c4e13f406984a70a422a7c549852f154514262849276936f094435049b1808201141ce89a9142e28541d889ba93530c04167498b849e252451086f707ba10643ea804726ee00dc3dc877d146a293c4c589e5051a0c3c9108677045622ec4be892911162284346868f054e0cac1978277097a0bac4bdc14f06d120be41788ba9293010402293871395093e1278787062a4dd2127c06d00f6007412d937d008a0104861804726ee093c5438a49129225ec1d889e1146228a41ff825122460a9479b497b808601144d989dd136e274c1ff825122460ca4811494980da01ec00e825b0082011402389a912921e8c4bd89e1144a28a438c828907fe19dc128917522463cdc34482a10d424a9c16e497b80da01ec00e825b00860104022897b13fe2b841ff82512246459c79b902305420c9c8aa844922bd25ee115897b07fe27ea4a4c045141e28c45758af5045625224d4c9b313ba274c1ff8251133b0eec8b3497b808a0eec89d424f80da01ec00e807904b64df4022804121861f54023937700ee006c00c87b907ba101c20280cf027226c412787a312f6272c1d889e1133a28a438c828904a226a48348fa11e56070c151929c93530a2438c829f054a4a7478581c31de925ee0239377158e01ec00e806d00f2011402090c304b64df4202801b0272272c510801900ee01b420280cf008a08ac4bd9131159609444fd499991420cac1ab87ca92f7101402289991352252612883bb2241093e02280412186101c20289b1003601e40368139003201dc067807b003a096c20c87d5008600dc00f804700fa293c4c58a1313ca26e44cf8a510dde1c641d8828904561e7c898824f12921c8451f84a701863e9c7d58f791f5a3dac220843d028a12c47c683691f4925261ee804514ea25244be8dfb1b7625ec0e18802929319dc53a897d12921b3c26883990dd526c600d807900da04e400c8077019e01ec00e825b008a283c5188aeb14b626c44ee8af50762) (q (ReplayFast.packedGroup 6 0x5216429885ea9071c943755481880651fe38c8802a8fb228c196547587d251d2a3dc0a728f3210c42b5477861e0e7c1c55475825e1ea4a39c35928e30c341a8546f87d60a24a0c546d85220f141cd546b825e0d42a34c28d2439519e3c98770a4431c6491054658e4a2a4e3da8a92a8c708ac3bf868ca8c31ebc3e4545f861a3a52a2ec6cd0721516e33b8e94a8b30e9c4b3545787724f8aa2ac78d0fe9501620383bd280650143fa54538f1a0f3c3fa545187ee4b82a27c6c10fe1513607180aca89708ac1955449847e0d0aa23c3c124255116094927aa887136438d8538a8831c8c356543f84960d4aa12c31107e65092a1ed2c90dd550ee06184d305c650e641686cea4331e141dd831524315006406880f0ec65002a1bc791246d50d63648612a83f1df437b941ea86706741cd54318f5a1ab2a17c7b50d5950b638b9240a8571bd43f8538b8dea4e2aa14c78706e21f32a13c1590271509648c882b262226141c886c72481508e11f8694a843094416e530fa61e0d3aa0fc3b10fe1507633c87a71d2949fe38d927ea8371e4c09485b4a4531e3c914530b85160ea4985541981861c6c16f48c7918e215408e54178e9624aa97bd2f703f950561889302a82711842da541186160e6a918c7872461503e37482caa5e304bc3d492f08a6b1364061871b0a695036188838aa817057c09f4c3d8afe0a3461e48a7914e1d42a04c4db0cdd501e13f8260a80b1b4436c897ca8071d4c3ad880b28031b841cd53ff8106120a9fec793025216ca9fdc5b30b621e3c24153f98d9a186a9fbc5830b654fd60b38382a7e711dc2d753f1862a0cfa9f7d0b9036a3f9a9f6c15b02714fae11f87070d314f7620393dca7d30a2c187838ea7cf0e84145838ca7cb16dc0b484cd0c194f8e148839aa7c30c543b84505814614129efc09b01ad4f7614893d4a7b70a4490953d9852a0a5c95b53d7846a0b1a9eac3b724254f4e3d8872310114f4638680b90a3d4f3e46688f4a79b16142d753cb843a09029e4c46109494bf6094831725fa16da9e3c90112a14f160d085b0a787160c2d753c19ade15629dfc82b12a14eee04c80cea7731e1430487cca76f043c9dac15d02714ece142837aa76317349d2c8fd12254e7e1368834a7334e2c30b474787f623143a353978132035a9c8c583090218f42d752119066227c17b51cb8f821ef48e551c7a422471a9c5d2930fe14e1e1dd839aa6ff207c424537b8f5620229bcc70326314dde31893758b0a18929b4c7050f1e120491b536181ea03529a8c727253d1c263849350a4231efc90846418c821c243fc53558bae18329a8c6410fe54d0e2bf8629266b1354309531f8502092298ec4d90c254c2617f82fb01154c060878138a5ff135430b52ed9066227c17c52eb8dde1fc2970c28d07214af63d5929d8e4e2022476c8ed11fa173294ac0f301a949fe144892a8aaf1b7c2ab527788c212a216bc2d7125526663bf8998849f0bac12748998e362262934c31d25fd20a638d8828a2630144898525380724d522dcc7db0b7148863eb929c8a071f64281482787f2209a88fc7db24a525663ea89589adf014c88f44e78042139a517c679145d30f61f9931e922f1f6c48b46bd808a49fa35dc6bd0d7526f61fe8d6e8d2719fc34942e18cf20b824d4c0eb266926363d2930092fb1f7c9764971897e15aa4b5c3af187925a63f0898c92cf1f6c9104965809a4d424b1c7df26f1258638089a892bf0a144de49578fae4e924aac7db2639254e0ae837a929f1c3495e494787e24a524a1c26f24d125062679276871b1f6c1c6468b8cee1a2a34fc6790d3d08be01e822e846300f4118422d807a08b2238c03f08e111be01f846e88e700fc23940ab807202aa053c039014d02a601c80a8815b00e40564135809a04d2099c04d026504c60268130823b00ec08e40c580960312064c04b0191031e02580c68197012c0654255809e095212bc04f04ad094e0278252823f00ec08f4233807a08ca12cc04f04b1046e01d811a891f0144247449180a21242246c0510919125602884948927014424946a18cf21a82499c97d1265005e4aa8016910f2554443487d92aa21f2421c9551085249e4aa8942913b255444e484d92aa213247bc95511ed237e4aa88de9043259441048dd92ca2502469c96511a522164b2888490c32594430485592ca2152466c96511b922c646688b0914f23344534891919a2242435c8cd10d52406493890091d3249c4744869924e21a2495c957129d228e4b388a29243259c49548cb9196248246bc8cb11ad25164658946921b232c48648f9919623e2471c8cb11c52496492894491932494464489f924a227a444c925111121fe492887e903f25ac40f491b92d6246a468c96b11a120764b4881c910325a4440475192c61d424a8c9610ea125364af87508d9f254c367483b92a21b3a41cc94d0d9d01ae41d806a906720e40354831906601aa411c83100d5005e41180169043208400b481f903e005a462c8c5119a261c40147478c9e0fec1c5874f0fae0e3436687470d8e200c488c97f12e2244430d43898fb60e221c8c7db07210e2e3ed838a871f1f6c1c747f18faa1fc2401c7d71005185e3ec86168c371f6430d46138fb2184a30ac7d90c2918663ec86188d1b19dc346468f8cee1a3a45dc7011175278634189e0a5b7) (ReplayFast.packedGroup 6 0x9f412f55658212024c95955638eae1fcaab0c91926220e2aaafc17d02f200d2a11c791284555763238cd4aab720dc2fc555984420c7aaabc707246d537e0af94deaaab13942ad555390e20812aa8c27f04bd553e10c82408e131e2c384515385b2454aaa6c31b052a0e6aaa5c70d0599549e3d59526aa9303fc0808456aa8f3d548a182a12329551607c81010a39550e07893baaa831cac39486eaaa7f15fc30d553d880e4b0aa9dd2430fa154e626f8624aa6f0a0c1245535a6fa4e9c497827d2a3d54ce0f58672aa6316d428a85b2aa5f1bf4a2ac3c328a9519e2c19466a7174d0c314938a8ee708ac3b94737a6461cd639b86d10e69263633c898caa5b1e04960552b83823e52a94c15b02754a4e9498618aa4f101c405552582ba04faa91c07f02714d4e41a9352a9670a3c14994b2a44f1e3c913552185020c22a8fc101061124be38e872c91d31c7c94f48a7925625323b9d4a3061a229a345c68b0a0223a449747398e7e1ce439e8773115623f41a885cf06ae17cc3e64a2f891628baa8ec28b0711546e2409154a4531c34914522d880248b2a8cc5830c19545e0b4951581fe084aa89c2cf059608d41498034aa23161431a93fcaa1f12042db54238e0e508aa86c06d0115520e25484a524f2520aa85c13d2a13044c0888770909f004c005852b018e1234471884eaa0f075c06745238da21b7c28e451b8a461b5c28d536d81d64db42b35505823a540e1b388b991722162a80c69d04a953fe42e813129fb06cc06754fb8072039c41154f981c600e40268105198553de36c86e90a3d53d62198206a9e71e4434c455d91c621922abc5570ab953c6028804d2165227e391881085e720cc44f82f2a9df0f841f38c80a983530443b54ed88de235c42254eb810a18323c3c4cf0112021c1c1837b0f0e1f22a72c07f0c19538e3c287ab0f954dde26f9376a9c31d4c3b085b2a9bb1b4436f851ea99f18f42d954bb82d21832a57c4b7106952b636b86e9058d49ce3c687faa20309c401e804d02924bd287fc151020a171409a4f1f8c1a1e143d687708d6716542d287708bbb177486c86b3020252b2359d4bb295a49cca5784ef0bba436425780470d660164045828121920a1487390ff1e3e533c880806700c6169c8058327023e215c42180a9011a023ca728f96a95f177486c84af008e1acc02c808b0502432413e90d3042e0a148738461299e440424185a70d0e52ba2eec5dd21fe3c7aa65c0ef0122034aa60c88104a9527e077949ea1ff12bc7148e2b220e49cc26084bd21fe43ec07d851108c2120c3c7857b0a8214eca6094bf812602ea2eec5dd020600a4017803129c6402ca7090c9095e38a4715910724e6130425e90ff21f653ac7cb808f299652fca6e92772792120c14d82a30e4a14ec34890f30dd60e5414c54eb805253a607a94e58a86034a2eed4e329c24324a679101095e441c93984c1097a43fc87d94e504f653a47cb8543279249d42ee92d4a9d3434c88384bd21f649cca71900b0d66019c03184af011e532c16993c90a4a0324425813d10aa416ca73c105023553969399107097a43ec23084c121fe01648058045299e440435984af1c5238ac04580f51f2e53942418691299649dc9e487250a761bac306821b0f5a4a3435454cba99e440403385bb0bae177c882905b020a532aa72c0f51f2e402ca679101095e15c4a5f93c9020a177c82d54e3a99e44042d394baa9b7047400580a6801b019c031800d0022536aa70c2a1299e4404033806300d212bc8839273097a43ec23085a72016538442080a7015a002c00684ef0236120c42b868710fa08baa70d4cf220212f487d85a720161acc03388550236040c082905b29bf177c09e54dda99e440403380630b4e402ca6dc0a729b351e408d54d7822a1dc2a6ac1b32601534e04f80348157018c03482d3011e09540558a011105534629f85e309491ace3599101299f130c88354cd8136034aa57d00b064e52baa65c1c312ca532642f94c790a6046aa62c00b015152be03380690462047c43f88588d671acca56d4af21fd43f604794ac8d6743f4292860502be416c0b2900b020a05ac873807f00c612bc7148e2b220e49cc25e853f0a86150429d90fb220a3e5c2d2846124ee070c34d94bf09061a1c359884b018e02340478f1f298702eca60c7070dd60acc34a46b3820a019c034885510c2237408e813106ba1acaa5fd00b00ce018c27785111e3e023c08d9479015152f64098d0ca1fb43f4a5dd0fb097a441aa5cc11d290a04ca87ec4af0c0a43f487f94b702ca181487e90ff0a223c7c277815f20b6402c082807f00ce018c08d8857108602a4046808f01a63e5aa5bc07f0af543f625784b3097243f49e490faa96b087c94654b3863200d2a58c08f019152b606394ad109152be2609106a95b280405454ab812203bc06854a985020912a53c79302520cfc1a194a58506090aa51c30d06b20caaa50c0fd2929527e04880ba9e0740a480b82a11e0552765ce83af19cd526e3238d62a9331ea41888958866b058c19a83848ad3218409845658aca018c2b45497897e3b8aa4ac1670425524e0b18342a92320cc49286b8a91f05741c1548d8b1a17aa16fc28d05bd49de26292769707085c1164b81856e090a4b5cb8312d60e8c1d68b80a91709444de548982b604faa43c0f101a9)))) (q (q (ReplayFast.packedGroup 6 0x596eb1680a91efe02342a181d101a1596623084832caf1e3cb194563acaa3c4485284c3213e565c230909d0bae428c03380632cae572c0ff800b10de280405484ef0ac659642a18f7eacaf06cc0de8f7f0a860352acbc461213a175c8518e0920da019c031810101fe03d483f90591efe0a840de808f2b2d595684e8e0908c212bc04980fb0a2202ec24196538e0e530e3c78694a8f70c5c01a4e099c124276b2a909c9c1351ec2b78e08a8f751ecb274e09a98612bc9e492750b061ed470496532cb217aa704c4af279249d43da965708c201640238e091c0e120485284c3213e1acc10e803506320d1496a5657895e118434894c32cae4f2493a965d0b061ed414982cb02020a04afd86052cb51a4628786910905597602384af279249d42c187b52ca617aca3d848122ea4b52b2dd6530bd5595e7048e070a8214eca69c09f0dd551ee23085d72146530c7888059008e12bc7048e070906169c3488ff52cb215042a1853b1efe1bac047947b013e595aa3dc06700c60a6c147947b29a559662d3859f095e15ec07f81b0acaf016403380631c12381c29285410a8614ec3758f7f0436023ca698851108e031c0e382990732425aa61c461095e38247039655213a03ec28884830f1e1a442bd85410a760254a61565589824292a69c11b0206534ab29c4610bae593e84f84c32149158e047806700c613bc0ff886d10de211c50080c7014e14942b1909d2ca60314b27907eaca712bcb28c1010af5593e1699075054241b4945c2192515593639084db0dfe1baa0c3c1870069140637a84d50c5214029a4c15b2691592e188835526720e22b24c7b325b14f863f193e09aaf49ac6a1c17b02ee4aca69fc0f31add2d7e3ac87610f992d6e26384a696a734fc5ad8b530c8a2d7a69fcd431a7e19346ab4d438ca619246a1564781ba21c4425820507da032ab22c3d3250904c6423885d018e002c09854e5810653923a0c7430e821b3ab21d22d10d6261c9205641846e0892b1fd2b30f0a11843b8831b006958f62c5865d0c4958ee38e86a6ac731d843ac87c8ac6f075431254c9820a5322b02c4b908ba14a4b025635828a539ab19c6fb0d29535e28880ba822f045ca6b563189f658b6047962cac5f036c79c52278e0a489ab16c0db01510ace15986eaac57132404556298f7a17fab13c4c70a861292b12c8e300d5588e97a887303fd0b3e0d981fe858b0b1436c82ceac4304d42aec55d092157a624895e908e5555e263853f0949531e1209557048917ee2fd94c71209587e288857aac3b039c27c80a8ac3705340dc9606ac331ecc33295e6ac2f2da45b3881316c956ce2678734a9930514a6495b2ac2b09fc1bd5613839e04fab08c1d1019d583e06d80c6ac1b1bec397560b82d6499ab04c4c90949581e08295caac0b172c24656038e4e203ab00c4cf0c1957fe02894aeabfb006c011808aabf70064010808aa9db0794afa54db9402536a45cc8b9023d004e009800b09fa53b405455f9899e03fc2bd48f388c6120a43dc95b126a1a8a2ebc4cf0a7e175c252422f91ea23cc42a8a01298a0472006c06905420034117887b10fa210442b80a70016046a198c331048957de6958d630c5235d2898c46124ee129439286a8812f09c401e815301d644c204ac095012e1baaafac5db281557ce01d820710de21c442988350012046aaf8c52d037a031aaf7c7ef0c5d553e13d954e998700ec66155ed83ce4eeaaf5c78b0fed11be258845d091a11bcaf4c8d111b5579e3938810abcb155c26d85552b565372ab4c39f07c2259a9a8c66526a115463939569101d152e2a585510dd5578e0f2813eabc3171409955df8066128412f4e4383fe390c2fc55dd82be176c09d55db9112095aaecc11b26be17e2aebc10f25b5575613382170461574e2a780d4aba3160c30187850b69001646f92f5000a1232ae7c57b2b9b1bfc29055cb83fe4a1c08d55c9898a153c9e4470b8e161d5c1ec87f4ab8f171470d55c581324acaaddc6e52b75570e66083f507ca3212ae0c055021e4acc0b88138ab7f569471e8e7f0652378aadec0dd1b9d56ee16695a7059556e627c80e7015956de192814f023956d60a295b3820a04c2ad1d5a11da612e47715383ab464e0c7284b8386522e0aad8c155029a37c2ad7c857023556b607795ab8122033aad4c04500820b32ad3c67f0d0a52a2ad2d5a51bce0c8c6ee55a5864a0c9c720549386fa524c1c155a384e609b471d55a1898212f47654dab81c603ac6d554db90a6536aacfc3392ad95676ace8e7b04d239a2acec27704da394aac2c4c92b09566e49588c1071d20de41b9358870b020403f8384ab330b4c6eb5597814e04340ff559586c230daab6c67f0d0a55b2ac9d23d114156463448e2cab1f01440268e0eab1b1d7c3b586810d0617b42f5853f094d562eac58e8b8f7a1efc745558b9d1e1f0477340cd819a156aac4c6cd0c31561e2bf8614a2a31c248a855858d021a0c2eb84a885e70b4c17955838a1a56062658482aaff0bf4397557d8afe5072ab2c0432ac955ee7288df7064e3a3aabcc97f24460e2aabbce3d0d123a12abace351d1a10d473b557381f615eaab8c651169d55be32b8d3aaadb0a0c122556b8efe1a24195534b8ffa4d3c9a54e6b9cd6388c21b8e209cd710e421d8e6a9dcb3b6c77285c51c2d55a60f3855eaacf) (ReplayFast.packedGroup 6 0x10c1a156b582b25ad2a37c2e928dd252e33c871504a2252aba4c6551aa15cceab48c26a93b5ccca4e572b8fb6488cb9555718e323092ab7d56f0caa55c2ab7d56f16ad5d0638c9740a47748ec98e574787da2fc2b9ed73d2e8e195c3278d40ae8f35ac3268d4cae8b07d4ba1c09901a55d0638b8c0eae7f5cfc63383ab17955cfe1d683af17155cf65b48b5d0c962d3ab9dc419297a20646c1573987ca5cde1f08c26ae6b09f4184573387460e845e557318cc24a72b97c66910195cb632e929eae575c2c4ad547787c651da967c7b30cd24b3ab94c3e307195b9637f856f2dc95c9e7ed90a9036a440ab92c56f09b61472b91c4d907c619342dc5721851a3092b8fc56f09b64f42b8ec3d50522355c4a782352d0d5c6e37a8d2aae335bb4290571782d2084a9a0c81f028a4d0244fc66b113d565602380450d3148d61b195948d2b48d434a571592461962b89c7670ed65932b88c85511e95c3e0b98414ae1b51ec3b8570b8d961d341c445c18b823a52a35c7a928d55c263d686a6ae0f1c6c495570586b20cb2443c88710e55c0e02b80590d595c06044825e944f289c2b356ff818e396c0ff56fda50e07fab7dc46d09a2028c29053a3806200cc9d156f9a54a096ab7bc7db06224e4c3d4923eadeb19e4389892a8d7b1af419d56f388f248da7a3c6cd07193d167a384f71e895bc645f86192ddf1b2474a56a5862e5a92354c7230f621aa2849c12f212544769549418a0cf1f6c48989191d2a4c4436583909f3f44747cf81c320cd5a9614796a4addb1b5c37482ccadd7011402082c4add302dc05880ceadcf092c35456e589b6147ab71c0310311512608b81888f231e44a2447738cee1dca7a5d1c109f23d2a931c6ff24c5517e3ce945eadc31ed496a56df810a01fc18456dd81f202eab6dc6f912555b6614283089f3341840e18f98adaf3e5482c81c321ed118e23184ecadab3e6c83181c322355a26b4490a3037a3dfab44c1b9036a3f4a877d68921de415c0e18f92ad135a2484981bd1ef95b4e05c81b09ed33fb480881c31ed14f6e1df93daada3136430d4f7b837a3deab60c08100fe0e0a65bd6c118e20d6465b56c186c25b02285c50b0a2e1baab67c30d277d5b3636886df0a315b2e1428382ad9306c407c8f78ad8f3f4487a81b521414a6e94d8618a7831b8437286e927815b1602a805303e95b0e28d851f008e1372b60c36318715afe1c18340ad7b4c3435150a586024292b5dc28d06220944b5cc34f05ba5ade94888aca7af0a3c9eb56b5820e04eab59d525027e056419f56b18e360ba41449438ad5f0c442bf923f28195ab6aaf96ab8b2213a431256a989be02e43868520ad4f524c19e56a5846a0892b51c173081d5a86146897f24460e42a1cc4d928725062163c70105220b1ab4fc6fd25b21d4c3fa559b8fb6566ab4ec3ab05d20a24554569b8f56202ab4cc251261e5a5e357825aa75b4eb49be52d38e02139496954a98e1a552ca5482caa73313543149398ad2b1f5c38c828d07f224ac460891507221d3c30c551d861e0e94a8e56938efe230445f937311461a343df832aa8771c6ca1d48998fae226243dc67910f557ce0a695f29e3f1a0478f52698ede49a2b23c1bb2c8d581e0a396068bf705442fd400580a20012ae5c14d2b9554160a795048b1f01642c7450389aa140a413c719104d596e261965a923f036c48f45518cd61542b21c6552c855576aae8cda909f0384427522d8caa48b2a7cc14729f1472e265857a8e8f193c3a351c7a396471a35ec27b0d795a36188968cad171c8cb4547f98dfa1fe2b39c15d2ce559ae25a966aacab053cb2a534980aa4d22af8c0e12be144c62629130abc3052caf04b8384ce2e0aabfc7012afd5a460a6811aa1fb036c87e550184da5402a5ec81729795096327942492e303b44b8567b8f6259eab34c5472cd11a462658690ad1f05a4b00433185060cc2addc6d32b75574e0f495d2931b1c4c4c654d18df624baa66c4c729a152c606d94b097030a045c0542d8cae50b24b2c14512c9258e3d98962928f1f6c4a353eb81e6533244fc7b1113d4f263c893ea8ebb13149e446d58daa1d7293ac4c524e945d60229174ad1b0a2c1fa8388ad171ec43535689836a06e47e4547b863251ea947d28f28315a1e0bb84dcabb30544aec45358c9a14d23fcc3d90ff15a163d592a6ad07192c30b5681880e25f2b3fd23b100559f61e992c0acf719a444f5327850a4c9ab3cc483005a02eab3bc281048159d6263853f095559ce1c087af027959c62ce85ad0ee159be0f093baacdb078406a566b8b7e14a4246566983de4d82b33c04d029620d2a1bc241286e090ab32c7830d29430e07980d3299a430ab31c6670bd1598607a85472cbf07a406a565d8e421cc436b855aacb709e4b2cc157106942963808730a13303cc9dd400d801a426425e90a4acab0c9c08f491f89fa43f2421c843123d593e2a39360ac2310ec10355978872081a84dc6d10dc20b1a006c00d213612dc85254d7804e120aa69c2f9213b22744394f1182d60e02704c0a9108a232c315456381f6535a006c00d1fea169cb2740ab8142534a006d6551e224294261909f2b2e4274704906d00b2011c0338063095e158c82c81692cb213bcb2d884110aa046c08f8011064e42244af926720fe41d4150800d0d6202ac7bf80992c21)) (q (ReplayFast.packedGroup 6 0x87419852fd8eb64bf2b1fc0592c7d605638383d502524f2411f82cd0f2211ec057947aa72b1bcca31822b2729604e37f872e8ff318fc3fc5811ae8a03cc0fa579d86225e749d0580f82d60e0a94cc28d25324e8241cd41d107160361f98b1eb017102433192c2893b1bec24e48f191e2230ac04c753254d12763da871d28ca1cbc39686a7060e12742bd5807899e15eac02c3f307e22c7a365c91312323a5498886cb071d4476146911d2741600e2b78554af7b1bdcbde580187a61902bffc3a517b55ff610f8262a4fb49f413057fb8502116aacac7032b295fe61e697c4a95b0f4411b94acafef0fc45f0567b881259eab97c7b308125cbaac4c3f32b114e8618893a0a9730414a5c57f5851a0e22bf9c1932dd95fc62308482a8bb488c95d945cafdb2154b1a57eb8e421562be9c71d0e61427684e81fca87b1c84a1e545da8ba186abc6c6770de25302b90c4830b6d53063ed8719051a24aaa12c77706220d74115951d074a505ebd988be8c6718ccaf547ff902e204cbf68d0d2fda204c1fa879d062253046b487ff2e42505a3ffd7ed10261ffc1058b67298235a4a128aa307ea1e7469884d50c361d2c2bf8d5f2f1a2f2cbfb87010602200c387872eaf1b0fd418887db05161be4bc683911a962304495871128ca35eaa60d7ed10261ffc1058b6707ea0c44bf886350b0a1e743dc93112fe6261c1ae942d18ce352ca88879302525d7c9f2542f899a16da3ffc8132fda1ff4a6083f50f3a0c441c387ff16ce5f4c1ab942f2e4218f4bf583f506225fcc1c8542f870e1ff4be9835716ce34c4bfd8d6915461354a12861b0e9615fc6af97f907ea0c443ed828b0df25fd4bc688c1117e352c49588ab0e421c441a78d7b049650babfdc3870ffa5f4c1ab8b6707ea0c4431a97f32fea5fe65e584172ec15fce45f93111156261c1a8942d025e352c9158d5e8fff204cbf683f50f3a0c443ff972102ea5fae6b49417afe60e423ffc8132fda34c4bfc86270c6a1ffc1808701184a4ef414687192fda204c6b484d507ea1e7418887db0fa6352c401923b130626044bf874b261a22ac1bf944f0de25faa3ffc31107ea5fe431397ed102618d46b48d3109aa2f2c14586f90fb60e4446088c31056185c30c87ff282d5fe640997ed0f3a05d46b497fb06021c049de97f8aff75fb44098d3102ea35a426a8ad329820fd41888bcb05161be4bfa88c1117e228c45597fb2d9204640948c6706ba1de41d2832caff74c34bf6881307ea0c443ed8c250e32513c4958d7b0cee5eec6ba57f987ea352cbf197f792fe488cbf857f585160e4291dd7e30c9648eabf9c6ff2622261cbf18d4b0e4215bc39657f1928e3092bf7c46d0b6d5fb694294c1a63253041e694bcafd735d4bdd8d7aafd34c444c388c3105615fc32388030d8a186abf3c5eb2fcb1ed493a54c19026205c98c8d0d10264c64a6083d1179553064099319073a0c44b4688bf1146319c1ae87792fca0cac6ba82272cad08c610b94c104614c6637e9318afcb08ac3799692af2b1c84bca542f894650babf1c7170c96200abf0c7170ca2200abefc6d70dbe1cbabeec08100fe0e0215cc2ad05721baabedc82f05515f66944845a8d571c7435557d78eba1aaabeac7b50e3a127435357d3882e11526e3c0c31b8d138605884e10a3d5e6603f9798afa3056409e57cf8186195c7ee547186ba51c2be6c29106115f2e2728624af930a3498356e78f6a5b9ab78c71f2f6d562618887d92f065bc4ac457c790da0802be2c30125be1b84bdb57c382220502be0c3a717bd5efe380872ea60f4c1c1c4578d8e2e50b4bc68982af7b0ea49859307a60e1fc2bddc71d2c195ee656f881315ad5ede38097b586021cbabd9c8a306555ec60618536af5f515c3b192d8a8770ff433c943aaf5b079491757ab92ba15bc84c8558af530a1494157a786024b42bd2c36f06da4c8c04585790e655e8e0618fcca8fb51f44b94ea19d420d3abd0c22b22655dee35786f32ef518e631c9776af3f0c0422b845302ce0e04abfc283213655fabcec251117e22ac1a7579b9302200abccc137041a5d12a1acc7d07fe2fc2101c97312da3a5448794348403080402f8202af2f0fc461357958ade4bbab5ed509028123feb5e88feaf235e44673544f8f3a094412d87bf069d20969118825289e0e22a45c28929155e4ea5596610a3d5d9e1469766a8770944a1d5791902633a2bc7c7210e655626ac48390af1b1f6c14596db89a65b6abc5c6cd0d9248fc1c8578984a22ff2bc3c7272f0b19ac407578387e60c4483354558786484c36c9454af034d4467d577f87ee259a9c6d38d15515df6172835708b15dee1159463125a0cbaac9c30f051608ac1c79593065d5de60bf8cc08f1b0f4c3c692c0aee31bccbb8577787a657aabbad693071d49ce1eb9272aee73a544898612aee30c3c1d2951d04565a4abb7d23d12515bbe3ed945120ce22fcb77861aaedb1e341eb87f4aed7475c8799769837a3f32bb3c71b09a64afab83c4d92e0d5d965e683b118d15d8e405880d0e4e19babb0c3d10602115abafc19124555d7637082caaeb71bec91b57598e020b22babc70105955d563238b56ad5318dcb5457538362024c0c4546987ee51a2ba8c0dd03fd5d3e3d98770ae17488cb85837eae9b1974474542185120ba4a10563dac7a1b7cb96574b808a) (q (ReplayFast.packedGroup 6 0x5eba3fbc6430c9a579c6a446418c824a146bf46419a1605cc5b283c318ca0b5c69786f10efe0eb40bf8d6727320b6e32188e930990b5e1e18c650efe1a1c33b829102fe253c96880b91ace089cad3834529521f64aa68173137e36042038cab06fa308c84c8d0b06b219046bf86ef075a1fdca518fc122ba134445282db05ad26fe4df92d71afd26febd388151a152316b9d8d0a8fef1c7c956463b812600d21e1c3bf0f261c041e1863b1a5e05fc6b387f70c4e18a43fd8d7e8fef0f0c31d817f1ace231469784d50c2e24549b983c3159e1c04568831505220efc9ed863b0fee36042038d571a5e1e4c3fc9827025260546bf83431ae61bd43bd8227046a08ec34792b9070611b40b585b4918b4f6c3fb8d8108162d941e1817f1ace190c94f984c8fef0f0c5688701077e2b3c31d817f1ace4f6c1ee83150f260a443f1817302f605dc6ab8b652566193c3fb8d49287a08d4bf992388fef34bc6b384d50f26149438b84ed08c611a43b88795100625fc95d8129137e185a1e1c701077e4f6c38f871d0e4236046bc8c231a9205fc0b98d672a662d949cb973d0786030c685830127ae32ac13182511f6d18ee3808ad1159e5c721e1c7110f3e2d94327879307de23144018ce512fe4aecc3983c30fee189c30b84d50c7634bac39c7fd2e752316388879f0e8e0e841d18bc90ff235fa3a2c74f0e8a0fe446292e0b0e30c443ea875126220e24c37cc2307e232aac36c3f9184561ae3c9804500860d022b8c57101995afe3c9807b008a010c03c96beb007136cc01526da4da0982c32c7db30c961a61f596b0b0cf1c7c977511f8622447ab8cc70d2e3121ae435861ab0cb1934c31c4d9309e230448a94510e9e186a435c91910d60732bb3c7db2ecd618610d8298aca31cb4b28872eb0bf4a341b697d8b0bb0744a43585b87f20ffc63b58598e421552153c2ab01ca0a9a9b8c15501d64dc29b7d36f0ad54bce24f855486cf054c10392f306cd615e12592a2b0ab47fc0dd8fe8b0a7066c28c516f87ee0e327e8d1931fa20b4c8b75695ad2a308ac28c17f1acd0dfe144837eb09f0a34b83584d8c923572833d0670c35612e20392d8b093156469f895cb08f1e8c40151cda39a44ea47fc8ff0ba561163eb8311247e4a5ac21cce51846251c6555841ae62359ac1fc12f1ab9447e097911eb07b19249a1583b8cd64a72250c4a10d4d60e620492d8acff5b7c98b49578c8e59fc4ab58378f0a1f32349c7830d2560d690d97e0b05f0c0439a46938e3e1eac34957518c6e48aab62c4c909515aa627286610c4959b623b96a8ac3b0f4418092dea9a30c04bab54b58b5e068c2da46938df6583457586930e5a4c5698a87caa68b1c049a254798c0619baa24c0ab28914d9ea3c9634a40302640c451f388fa16c27d6c409150d1e063c0967c9d8b1e3c3d78d138c061f224c8c6fb09b612042b7863d0a31088e111831e93171024b0c48378936155a34bc58326cd14e613e94b4866f23bc29c4335811e0312157c43b084e10cc21c8419233246d48eb833703660abc04180d901f204040798f5b23ea3f740478195209a05340ff886d10de211c50080c72c5a5874292898b09de47c4230927529a2120a157c1b3050a1a5c8fa80eb066a47ec0aa81ff10de214c0ca904d023e0c841bd815d055d0cd60fb96c5050a20dc82683350c124a0a41bc16b23ea03ac0fb96c503660a1401d814d03fe21b44388847106e264468984c9240247ccaff827304da452c8be8333056a553a689d5fb01a52646b6281b31fba07d44c8898b0992177c045801f09492646063808f306a0c2241bc87311ee21b4423816b23ea06cc1428525106e3f742ab80c70992023c04580411eb520de292854b23e212e42b5469783ee5b140d982850e56480468991fb0f7a1a5c0b1815d055e413234bc1f72d8a06cc34b8573099647c441b8195209920de0aa8fad020a4d648558e5f2cda21c4ba88fdc8d2f480426181550116011c0228037008247c434b914b1eb61a244c8827301c620da689d2010e560a1426793272506011c0228037008241348f8869722963d6c0a68689097a264413980e32c450cde20c84270876466419b96df084e10ec8cc843323ae10e48da8337305e20540ae90ab1d8a3b0c15e83d916ce06d46898fdcb06b0aec7ad4d1381e634fc39080d4866f109c20c8439236a10cc8eb843b23320a140ca904d029a3b1476193b306420f5419b8383306642ac082811d10a621bcc1a8d1303fd60d606c8308b06704fc09c87af2a115ceeb9d8d7f102a3602c18c7810fe5344e0da90991fb9152e266804700a603cc99342af83ee07d40d990ab020a050c03f8ec51d865d14184870105760abc2a58f5b23e6038c68995e0b05f109c21c91b502ba42ac21d9199258642647ee81b516d160b61e49284b057136c2b785189a33094468c57b3a83e0ec411597b312e560a6b87946cb04f0f0409493f18f264fc2c12c57f0c8a4c72919c6f30ade5b943908731014648cac11c46d304304642db581f8c8a4e2ac0dc7ff3036343a34ac6fb0d2a5eeac0ed287023d606e98c973aa9670f5409493c9302a1e4423d94b2b0330414661581789aa24aab79c3d7250955fe17e957e8463099c11847058e0a5bca931c7e124c5213e259884eafa71becbe957e18f425f82b92c6ff2e49518e37994628663) (ReplayFast.packedGroup 6 0x1bfc0528ce5051626449198d72878736040528ce5075223a441583c31a92186436284d51a5e25741728c2307f22554460924d2522190c16f80bd1361186637b83a90516186430b873d0e9e20049834a9395a22a4c69784d50dea18a44c58d8111d220ac0528ce50c321d2cb4a4ad1814a339461197f91a5e13544c58ad11b0235ccbc689751b8d2a4e0528ce507460ea41d38d0b17925fe4632498b814a33944c583a30752342c92f8bc8931718a426a88e91056262c91b8b64931718a437a80a519ca2a4c3f88f3912da4a746ae898b2cf6308c6a48d790cf25d9a94ec57f25392a4e31486f509aa029467287db11d220ac39e873b0efa1dec3098c651ae6190c5688bc905162a4c6ae98251a921c9c4628cab101e4f4c2048d79184625bc6854a93814a33943ed8c2319564e844609707125635243878715152635e279cc6f5014a339468583a30c521fc44b6923d1e714a76474882b014a3394c128d49118a52646554ad195a22b3ca59525fa4be2d9431488e9105649f46a498252e5e357293ec4092f0d497e26a88e910561fe46bf8629246f60f430b8d5d0c8619343d9929d1a91463e31e971ea2df0a348b74fb79956308c180877d014a33941d39459262225e44c3918f1f6e1fc43148d2ea31f1bb437a8d2f060258748a4c6e10e5d3ede3d197e312ba35227d5c6551a9248ac6ae4f8d87525a3279ccf3930de0e3279cc0a519ca0a346114dc78de21dec6abc6290fe123a646180a5308523161ee97868fef0fc49d0825125520b7216bc2d70b030294c378ce485af0b5cb4f8d7e85af0b5c0528ce518ca0e9c8b3979f1792553c89d822b1ae64c6c96c86fb0ea649f21cac30f28b20e9c3be941685af32ac61182511aad02960529850845f4e5cbd140a58b020f246bf83c118ca1df41ce82d717921bdc4628d81045e05cc5b287f7273234bc1ca8acf15a205dc0bd92b3014a342c3ec88e90fc659346a493971846371cb5847f78fee1eccc26458185ae2f2411788c51b020294b4f8d7f0dee23a468585811d2205cc5b281770fb2308c17496b123163524b6f90992c324c5c09d86bd9f9a43cc2b2c1b5212d0d7e19e827f29250a763c98343067e0a0c9fa422f85ae2f240528d0b118a360461182e919560e5c1c9817316ca05dc4748581263235fc14e8191031a062c11794950426056cb6f8fab230a1af41ac8c64845f1bdc17487d901b25b0407e80ff1cda46148c98f392052463cb58835906be18a41178564853b2f246858c2305d22d9414e8fb727764264b608f8c9f6f3edc9da81392dbe3e327dbc4390e0a5b04b6c907f036a3ee2382cfc1036a422214ecbc91a16308c1748cab16ca435cb6f909902720a722c0c2d717920eac1d78c652a5e35fa14ecf952dae4164061812f1a9219946ae40a5814a34bc4628d81280a35fc2038ad1159e05dc0bd83bb2a9a00d426e8581053a18f4051954d11d20b5c5e491d507620a941518c652292465ca23828104861b6423c85208b0355345688acf0c4e4adc23b85810b6e04a4382929e8b031e4c3c7929e853b05cc5b283bb02ee50146bf840711d20b5c5e485811f6e0ec463283150c7a3d640c681932dd2440c19f8fdb06de0a727dbd1d503363d422c0c4070ea64b62052c8c51b0250146bf840711d20b5c277862902e605dc0bd8b65014a3edc0c6819b0176527c881807f1fb60a760da8139215102964628d81080e50146bf8629077613543ec88e905ae2f2405291d5076231943c99447053a1b843b0880a814b0b5c5e480a5118a360420394051afe18a41dd954d159e2b440bd84d508321f644748191032e4adc2c083b1053a1e4c6324581a1e641040a6820710de214c08f811b283e1604949429d85ae2f2437b88e907620a741518c65062a497c6118cab129635e27dbc40707765534a028d7f11d20b5c5e48ad1159e3d441d892b718ca1e4c18a925f1846098c6558d7904a23cda462c8c50c9e3eda4b7c28905d2252a462c17316ca23143138c2319561c64920897f2576185c26a863d1a5d2316c1688c505ae2f246bf86f7159e2b440bb817b256605cc5b287d90fc648dc1cc839712de31943c98cab18461e8c14487192902260c0948343255a08e46b986772e0e24ac6a484d52c9a34ba956c1290f2600d495b94a7254311ec2db496f85ae2f246bf86f716ca1ff430787e307621df49cc8d2f2c9a308c6a48673272e25ba462c7fd0776231291bc2d7179260b46bf86f702f605dc5688acf2a9a00d491b875b062a319494f83b10efa1c149cc8d2ea46f2b44567817702f6553401a839b0db24a843c7847b246d4a86aa6982d05ae35fca53929f9ae6553447482d71792319412383b1045644ea936c71325413ede0b98b649aaf4c6c6bc49bf8afe3a52474c17316ca0f1e61183fd19550f0e26c968285af0b5c6b983c31afe0f1c92245058e3e5a021e1ccab078623a46c08c2330a21e8c1e2817316ca0b5c6b987070522193ca40898311ce1e3c91b9369060211b469782cb0dea1354314850491d323a41e1c3c519561f9416b8d730e0e0f0c63282911a160df41d68359118a26fc3d8870725aa4a2ca6149bf984632ac6bc825124da4572320c7b30f623574abe8d7885af0f140b98b6530a232ac3208d810f460b5c69784d50c9e308ca40897f25761fe46bf86290c2d190632088e9880e))))) (q (q (q (ReplayFast.packedGroup 6 0x19fc3408a5d04a230b46c38af51d1650942678c6d2646049c1a049df87e2276e671825117ed1e664ed986d0ebe1b943b6867f0da61d5c3cc816b19721fd44ef8e691d665a04142844307363b1c58095a707023204728834d1b12386cad48055117a4c22580ccb913b65a04180876d0cfe1a14a5349df8db61b4c3978d8d13bd28ce3d3871507e25aea4efc2850f3205ac1c0876d19721b944ed844307360b943ab86d30fea0d5c36d867f0e5a0c04183806d099e4c8c9968b0113be5ebc5194d8d850a32e43cc816b13b61b6c3b6867f0da61a043ab83712e961cb418384cf264659ec9964cb9afd2276a616cd8d1972094461647998eae1d7c3e489db06ae1b6c372876d0da61a04bf4872f05ca110c1808798b0e7021c0448382a4e7021c044837a87af1db4369875707ae61cc9395879b0ea3b52c38d8711c5d525ea4b84c309823b7aa4bd4971dcd61de25b84b51dcd560e33f86832b0561d6771869d1cc961ce0d18342b0e3387c34e8e38b0df12f42618eccb0db1a043429550b0c7129c7644e4b9d921a2472549db8db61b4c397828530c65db4c3789db30d961be3af87570f924be2c36c6d30db61cbc3af872d0f0e0404993806d25f1297652e8af704a22842c31c75f0eae26dc1be5591ab2238e2c28c18103064acabfbd7f71899320665d8c3b074e320268ccd191915613621d8e2c97db0574afe93b493b72a444ed8b00963f2fb460183e9163d610e66383f119154ac63428683141e2fb45088c0307be4ac45fb58418d0235f23ccc39b014a2f346be8ce9184e32bc3cc831105161c5412883f12d7159f63ab967caedf22441554bd9a8c65dbca8e4a339466555453c4bcf8cfe1a045ec8bceb07f1b4c36d872cb02b19fc342958aaff339346cd84f91c915fce6d384fb1d955fa636d86d308921cba6c4cb8d1b1231d25c6cb8d2f5f0ec41d48c4caf4749846c1579f81fe1ccabc6c9df13ba350ab74c4332dd15e1e13e825caecf01ec03b8308ae4702040428212ae1b39dc72782a11b5d5c0e23685b4adff1b6c36987328b0313642c056e9887239fab68c3cb08b55ac613a80e905f15a8672a869d1d0d5a7e2888482a65f19fc342804505024cbc12156958d021a0c2ef84a8aafb03f4abe56839c761a2473056818db61b4c3974bd997b21abc5ea567b95ee1abc57e562b93b62a42ac8d5911c3936266c4822b17b502c637186d301612cae1918b2aab8b1a14341955eab33069c28c42b58cfe1a1415a958b8502090aabec1d904255556187877f051608ac5548939065554e672786891d9d528e3b58757293313342d9549380165a42a3ec52501a9509e3af87570f9e505eac580a4a82b043cae254059b7e06f4710537fab3239a28a0c325064e4502994c30d069d4be6b9d8d0e98e752f40524c6d98e631b43578c6ea2931b648a452d7829a07f2956c0fd2db14aa62679328a53f205c40a8af8a42f51f43f843d387a6485a94ed20d1fd214ac905526d8b1654e27dbc7b30b163eda632c4e518c9497e390805900a6136c97c4a2f8afe28ba391c7230f625c0a928c7210dae492e29e872ca46f1324267855486ff1bdc1bf523384fe4a327dbc05500b217c27d5d37f018d3d1e25484c72aa93ce640c80a49b030fecb50948089ff13fc27a892a9aff023cb7f4d79820e509a49ac0592c5510a638d831107be1ea412882d7126a24ec911882d11624e8421492a285c74c0cb5b82e2839349440e44d7382ba578a417d569105e5a726b3cf47249d357631e81b09a931c543fb4d2f8f425fa2685c90f0e964c72672c3f3282932ae2c286352d513196393855e9847191c2bf97e928ba0e44363c97f0d8e200a5b2c57f2da12a4e26384a893170c3c3be930691d3075c22c44eb8f42195440143c7825e592a16bc7a524d907363c987e10dc613acb8640a585ae359c31a8c2313162d9465580a519ca0a341e382d71ace23a4434894711824c44948898718ca36045498d4901861c6c17182511af24f4c321865d307e0732632c2d71ace1c64a168fab24812f263cf880295a31d84310880895275aa43b0984093170b5c0ba8d668fcf1e9cbce4641aa3a186691297e085af0b5c98c8d7e8b03193430b43c3851a5064954921c85b715fcb7b40b18162148216bc2d71a160f0c16d8b651956258c6ae87a90afe262c69785810fce029467283a318460a34c38867715a1160616d8b6505ae342c1e1898b1a5e23a441589631aba6094bca8d4885b7029467282d71a160f8c1e1898b1a5e0e8c3ed88e910560b6c32086270fd616045e4828b27ce230430c8d492e461d2cb588c228c830e8c926924a8b03029467282d71a160f0c4c58d2f0fb623a441586270fd65c7c6a484d90c9a186c3a5986318450f0e3f2973a85af029467283c31526319416b8b6518460fdc7db96f11b010b5e1e18a9318ca0f4410582d71b023edc1ee976085af102416b43c397920294672828b07520f0c65583110b020e249888979131634bc37b86410fe21dec568d3691ae519061e1898b1a5e02946728cab0622160414583a9071222fc460871f0dee1f6c474882b0c4e1f9c3208619101235243218c2309b25c1c3a5861a878702946728d8130da0f0c3148d2f0c4e360437b80a519ca0ea45688f8d19552b460528ce50516230498889870c32352426c87170e831d04bf14619911e) (ReplayFast.packedGroup 6 0x94e1298259abda3ada129ce61010638340a28d87009e220c42f803b069a094cada8217038a39247688045190259846148830810721240ae82591d6e1e1c17b8e7101062e346d38bed1b9607b4067802902712e3642482591d6e1e1c17b8e71171a12bc142815d08860dec730804f110600ec33f86851702392410b826704aa3b4c34e8ec90992131c7668ecb02a238ec4184bed9092096475b878705ee39c45c684af02ba110cb658e61009e00ec06d8335036604fc3038ecd02a239625c6c083050a057402a8bed011606cc0ec81ed008238b46e58da7171a0cd2041c6810d06020c079810101f2372c7658da7296214942959862965b03a468c8e2c85ef096475b82f701b2039407480df1b4e38b46e5809103b2033a17bce6104d2096475b815d009e00ec17b8b2d1062053471681d91a312cb65a18ed285ef39841348787113601dc040808305ca5bfc17b934930991e1e12c8eb702ba3984027803b0f0e39c413482d31b9607b409c8029019e036407880f51c5a0534ad188308f0f096475b8443165a1e1c3af86db10112cb60f1841484b3057473086e50eda0f7412c88e905a2372c73880f31d16496409383ff08060fe495884490736200459681ef1da14ac614283dd2db20dec9ed985aa4b31d7c36d880a9d170f7420c83e707da5b2c5438cae84b3398444d82591ce209a47458ecb01da109417b4e8b9cc2096473882690db60f7444d875f1016109409388011da259a46e580df05ed09661ee875f0db6096471ec80b024d09661ee8e61110621bc372876d0d021a0c4008ed10f0e113c2248e2d1d320e6c0a68d871c7a533412c8ed29c7b3b2c07594f48f0f0a140ae8e61009e24fc01d837b07061e1c7658e3b1c7a3b340a884bf1cb3361c4184e3d8f7256147648ed32b461a7413686b68f0f057414283830ebe1e1c0808f2b2bfa176c09e42599d921a7412c83f519c538ee3b6867f0d0a1d5c07580e71c5a369c5c092589b1b03ac0ff4d8980aa50526c3c26d1da52f560d98bd51a32372c0da8e2c97ab06cc68c8e2d01d220c4b308ecb2ba62f5268cc445042533c62dd86810d06170c2e58ecd2d8a3b2265cc4431972372c676c0f32bd932e60d981b5294238b2659c04f04da20c20edc1db027d32061418ed318eb61bcad084b7020224d47644c4d879e32ca614c0e71d952f562598ec8971b03740718dcb1b4e07b404880d9019d2d0e257986f096e2cfeb4a8ec8856b1db43ab82b5067e569a595c6e30da65664a4f4afdb02a2a4614d80a694bb023c34086832be2583c76585250a622d6c76449df8b1e3b224edc171256523a6340868505b2098c730479997561ac4976442181ba03a46df43cf8d5e0292093c685084219fc59f8247195e049c34082630f3238ec1e7838707e22f54bfb47998d0a108433f8b3f048e32bc0938799068e38f4548868114ba2bf4657812713be094457a9850879f0f3c340868504c6108433f8b3f048e23a465781271c760eecbfb8b2b04562e8a1e7c6810d0a098c59f8421079e32bc09383dd0dca1db41cd8b8d13b6396259fc8e90db61b4cbda4b2b99da0fc46144afd824e32bc57e8b2b300a2cfa595c127195e2bf458fc3f307fa2fda57ec8e9024e0f74372876d270d2a465ea8be091d3049c4748caf024e0fc41fe83e71686331c5488a8f30a1108665781270f321db4c35842115fa0fc41fe83e71686331c548985095fb108409388e9a5622c7a210c6810d0a098c372812707ba4f546578afd068e0d246fe84211656309c7298caf024e0f743cc83f107fa0b5459f88e91b792cae180981495fb1b9409383dd27aa1a0434282630f3232bc72a89df184d10863cc876d0eae0f3419e43cfacfa049c6578421079e0f7c68744218e16049c1ee945516561d5c36987f5077a343a1e7c7570da61fd43858caf024e19fc340868519da2e8c57e83470842331c1e78247189a08ac1318e3a95fb1c2c65781270da62bf4a298cc707ce2fda57ecba30cfe33b43cc8685048e2bf46264b2b995e049c1f38b2a824f049c6574c6f80861a143418099021200d2636c311185b0a2c9834999a47a2662595cb7d0cfe30a43cc8685048e2cac5f04bd5985208ac5be4bcf908e21b40fe4b8d971a33c4bff8c74824f049c61347f79bfa386c34e8e0e824f1a043428263024e1fdc2078e5d04a26102595c35915fb08ac71e47f7824e1a0434282630fee2a445478d1930a2105472e47f7824e1a0434282630f322bf472a8e5d082a0e4c0e98e590856387a093c6810d0a098c3cc81270fee2cac1dd8e5908b6394c3698a15031a5e341518d9c9657049c57ec2510d022bd452e8d428fef049c34087f714ba094457a8d428fef1a0434282630f32395472e87f7080a10fc22390991b7a2cac57e8afb1a852cae70f8e590f3239543af876d0eae1f34aeb83011bfa60540da833d165638ea093c12719d11fde3df8e68824f049c18886810fee0e74bfa88c1261a096c6be47f78f320e1c5e787570da61fd43cc8127051a0e1c340868504c61db433f82e50602605419e8bd50e2a09443fb8d891c752f5633f86811b0e2f545ec8c6e979f116c2298b018416105a093c6810d0a098c3cc875f0db61b4c3ab87cb0e5e0c045e781271caa39743df843f0fea39641d48d8e824f1d7c3ab87990f961b4c36d872f06022f3cc0a872d0eda)) (q (ReplayFast.packedGroup 6 0x94c42b82bb0012372c0258831140221e41788e49064e04740818011045a0bcc6d3962d054a5fcc3858e9885e71a1434180410c750bc60418ecb057600ec0f980151d0a053c0048dcb009620c4500825310ae015408c876d0d0a1a0c3ab804505e20c8419f811d020600d40498da70f0e58b2178c01502320ad4738804b1d0a053c01d867f0d0a0d141238e6105360bca004c0550012392402294148013094c42b82f11ce2020c76582bb03e6015400a8e85029e00ec193811d00120044a0a8831008221e46d382a104590bc60f090988577036407080e701d6372c6d38e2d04cf0244a83425381063b2c43e8253026b03b409a8e712f0e3982129c0831d9607cc00a8e85029e00ec3af875725ea0144764825309923b3476987cf04b31f0c05242538076020c76581f3002a3a140a792f500a23b2447b86810d06099c25341f3895e12fc2598b3f1d99020e04189df1c59020e00a8e85029e046404180e901c603747388da71b960ad4020819900a65984a0a95bf1da2383467881b92971020e00a8e8508720054742814f040e0054742814f023221c443988b5113a020c72482b51ce209d40f9832106d61efc76941f3802a3a1408c82b51ce209d40a7803b0cfe1a043428683048e0d141228ed30536398404495ff05e23b2416984a70a86372a041c86f10a6595200ac2591ce2277c716814d002a020c43882531da5020e20c9362802b096473889df1c5a03a40a680830ac20054500811900761b9433f86d3087610bc313819b033a0aec6d382cb03e62eac05680a729b61dfc26b86f10d1510be3b587570b6d0aee738827701d20aec372867f0da61a040cd819d1b4e3a6416581f3085e1e645d6425384b239c413b89df1c5a03a40a682bb0076218441a8b4304a52a2e13b95fe93bf0464244c76b0eae06442db4259802a214c33f868504b2369c0208093170206647248e9906520634716814d023a040c08292b300aa383217bd29f1515096657e8015140209646e5808f014e0a6c0418101050a605472482a505ee3a6212ccafd04b2005442980530912026472489df1c5a0534a6d811d05360a940818e9925661124bb34afd81c6036c7168dcb13bf059c22781d1262d0966190956d1c920ca474c825901c6063c71642598106040400a8a010ebe1b6c4ef80a7011e372cb308ed11012049c400825893bf0c84ab68e491da609cc15d803b0456277c0a1816b1d9a61bc3de949093bf0c84ab68e4906523a64224828504563b4c13982bb007619fc97d87b9031e38b40a69491158e31d217bc44906110aee027986d1cc1099e292856a8107020cb7f41f38cfe1a1414d82a1294a3922041c01510f261b473081351402020c6e581f31b4e023c1338e2d014e0a6cc0a82f71c91099e0418dcb03e6369c047801510f261b47308135009e568c500803b029a2bf47248267106a21c40ff81bb1d6e06cc65c93b71c1907ce14280f903e6112415d830883e71a1433f8b811c9261b4730801510f23a645c1829b012607ca44dc44f255907ce37186d330a65b72041c01510f261b4730813510a6014c2448e49010638b40a681f30082024495981030d6e3a64441c32902391ade37186d3057606bc28c949e83e761b4730801510f204d42448e49010638b45008da703e63a6422486b7053651343c3d7f30e17067476746b781e65b62244c053050a005433f8685008a55b41218b8106420a6c6d394db028a50547064083802a21e4c368e611c92020c6d382f7831e3a640f9c2a51705020e0d28b2b01063a6209acecb0cfe1a1407680e101ce03ac7388dcb1b4e38b40d28b8116563a64724808385362e0a00ad86d10be046401d8e61009e020c70681451b0e094c41880151d96039c17b8da6802b005473080831c1a05146c3803b009e217c129883101b2041436981f3026a369c07280e301b639c47168dcb050a059c22792ad00a65b2c385950c83e7036442f88db099e131c7668ec91da657842e2869d036602fc249947d1b95005673080831c1a05146c3803b009e217c129883101b204640f98da705ee005476542f78eda19fc34280ed01d639c47168285170206940b3844f24b900560f98da710be020c1298e0d1cc2220c46d8135099e131c7668ec91da61714a80869d002a124209ace61010638340a28d870076013c42f8253106204143af876d0eca1a043ab81351d9a56342c78ec921fe57841a68eb7197239c4074818d1c5904d673080831c1a05146c3803b009e217c1298831127e1d7c3b687650d021d5c0b58ed3026a16ec2c78ec90d3a18343dc86b6826b05ac082814512ca04d40d9834d1d6e32e45968e7084a738343408683095e568c76984b71d92129c254853f0a8616ec7688dcb038625920f9ce61010638340a28d87009e00ec3af876d0eca1a043ab825303e6021c0b581671d9a38b407188312b4612d4ac689de84a7212406c88312b4603d407f8dcb1c5a06d419a41f39cc2020c70681451b0e0414027885f0076094c73882f71b9607cc75b834d2b6a06cc9dd41f385ee372c0728831095e217c3af876d0eca1a043ab8787026616ec678858f1da23b240f984b30912121c765854716a11e1e072889b17aa3b440dc8e2d031e3a64151843105e10bde0728849066a07040e18eb717aa3b42129c0831c1a21241298dcb01b60cd40e08cb91d6d) (q (ReplayFast.packedGroup 6 0x3b8c2958edc8c77002402386e30ed61d5cac180ff031616cc0b4863b2c6e063c10995c513b62a4a31dc76b2b061d5c2d987cf099614940b4868124ea1d7c40886430c7617c4b42860c90231dacac187570b661f3c26580ff02d219fc34184830ebe1b6c4cb8afd042606cc0e981d502e6385c6fa88111d86299ca6483f5024d2bf636d89db15261134c094a9380e61db433f86850eae0cfc12295bf1445276e36d86d3089e1cba4cbc76b0eae16cc0b4867f0d06120c02386db107a4c8cc094847820a0d2ca82483d84f6084a3e7c169008e57020d1c6810a4a49d4717852b0a6238c471b867f0d06132c24184ef0d163664b16884110aa560c3b587570346376c2d9963529da37e20d1c68b1b32036c01c80470cfe1a142d381291c6612d40648df92cce09941228e1d04e638e2064c1252b81020e00480470ed619fc34086830eae020c0648e2f00b249d4262848309de068c345853f1b3238dc87e81c304f637e4b4a8d79299d068e33f8683098a120c340927724ea016405e86db0dc61dac3ab855b2b0a178c6fc81a32aca54c20d1c4ef0dc61b4c6cc851f2c5a16ac42097ed1bb50326004867f0d06068c265868b090613bc3e78da901b6023cb16883d108e0324420885521fa06cc07f89971c1e056c0c58ded1526084c75c844508823a1c74f814f064a047a4cbd62d10822154b1a818b1bd91f3e33f86830996120c3ccc68107a715bc93a427b82de276a0d1c8e90011020e00480830f3209ec1e9819f03461f3a1e9c27b0dc6121436d80bd0ab21a041e98ebd2dfe5e1cc3c8e6505b230421e9cdef0dc61b6c05e85590eda1a04342875707a65bfcab39879132e3a2415a8e4d06820c9c62c499781fa074ca4a43d38db61b4c223873084f71b6c3b5867f0d061d5c265958301fe120c27783d32c5a43f4420883d0366215442394b104f6062c2d9816904262a4c4cb8afd088e604a57ece6f1bd23a0415a96551c892a4e3af86db07ba100c71e4997889e1114737427b87a619fc34184cb090613bcb16883d108e52c4420885521fa06cc50080db0072012c05e86810d0a0b4c549937f04be09fc13d82651d1e39444cb96551dce169c6fb4a93ab061dac34086850eae12dc13b88311526046452e814f0b66575c6fe95511c052a4e0a1930103161a043428ddf1bb2097c13f81491bc50f4e345804b1b6612dc1e98d9f01be09dc54981cf82b6043c0e7813895271a2c6cb818b1b2a29760a2981887a702f43459583090a1d7c36d86e30ed60f4cb1b81cf03aa074c2af8db1102218ea1e9c68b1b66560c6d7867f0d06132c24180ff0ebe1b943b686d30d0a1d5c52e818b031e0f4c22782b52a963694a5387cb1b4256fc3f787bf18e129763b587570426062c0b485b2932f12d4b2c47998cfe1a0c71884cb2b061a2c2418d9909de00e404780db015243f442081b310aa23340258e39096e1e6471985a71bb658d46fc89971c46053c13c8834932f61b471c84b7090a61c424985bb2a491e6625b804b0ed61d5c2f9965b0b66388cacf8e1d04e6599c6bc8df8810700243cc89971c6a167c04149df8c7a120a4cbc997001126ae1d487f0932f1584474c18d03221f3a3ccc4850ac212cc00486270f3206343e748b59882316c1d48b8690c31dac33f86830eae526424147cf8dc619fc36986830a3e120c0c594a28f331e640708d99011e13ec51380a88f33189c37186db017a15842ac86d30eae06643fd8d4b03321fbc713470b8f820292345c67f0d06132cb4f463b824e1d7c3b5868124ea17c49a544d79dca135c2df85c31c1d135e76b85cb1c250d160ad96128577015408782f2810738e4719875f0eae020a09ac86f29e9020e3e487bd01490026004870a802b015402c85ec8013005415d86812b0a176c7648e0d0106015c73080091c5a0d14769869d09ae26aa004c009031637aa041c0091bd6020c0c58e2c810700246f5804302424acc09480150576176c7068345001237ac0ca819302e23a646d395bb01062c2a00ac70b001237ac31d96b51c1a010c00a95c5032a064c0c58e991b4e38b40948135068a56ec4cb401585765614764868b1cc21a0400a8acd0d3a3b4a00ac2bb2b0a3b243458e61001237ac0908ed30d3a00246f5801500864acc0588ecf0da61a043ab87f30f0f359469686291af51a2e0048deb0ebe1a0434287570e16059412f986d01121a2a385c0150ed61d5c2d7468b8f96183231dc2bb001237ac31d81592bc518ee70684d7857600246f58043021208b40b881eb2566372c75b80571cc223a41a689e6885f0594b004345801237ac0da822d1b950bc608392b285831b4cab142bb801237ac15d81931b4d0aee0048deb045a372c00a8ed10da61d5c051819503163a643fd8e2d037a297409488472b765cfcbe34253828e07fa116c05318dd07ce3408683152504d614d8083854a0a8c72498151ce1005600481971bd5002600480151d0a046413a82711ce20ad4724400981063b2c00a8e85029e00247068105045a369c129811d10ae07cc43e813484a70054742867f0d0a0c8419383251c923a641608246845b00247068105009a020c76580151d0a053c08c803b0cfe1a1407381f3023a0c841938e49056a091c73895a3053610dc97641f3809a0054742814f0076215cad192f48013020c76580151d0a053c01d805503e6) (ReplayFast.packedGroup 6 0x218437180650a3e0404266804704f209b41998da12c163672199c009000a167c2d3886109de020ca26829b302a5e1c9c1425d801200142cf85a710c2019427780831be636bc776825d029a038c76c8051096e0ccc054944d00160a6cbc38cc3302a4e0a199c009000a167c2d380651dda097476c80831b5e038c6f9814d0076210450088552bfe21bcb1a827903fe38541998e8c84bb0024002859f00ca36bc36985a710c21b8c28f84ef099a1a0493a89972b0a5a542928dd31dd638540e190fc80cb066407c86850cfe2e04004868b000a13342d38083008e1b6c371876d0eae0d0c032825d0a964c9c595805500ae01642ac83670836383c6db8dfb1c0e14ac1948a1e8837020c0a68009000a167c2d3886109de0414b1a95cb10ae216c42981b510fa232c4378dd31b7636f46e28b830c5e0ebc103436781062cac6e78e11036a581a12fc4b325e90976004800500ca020c0a686850cfe2e042d395bf023e214c43780f90d16097c0758b2b04ba0244a7e820084bf0024002806501060534342867f1702169cadf811f10a621bcb74820684bb3a242158ea480cb002400285a70d0a19fc5c08a9301f21a2c2668083008e37bc6f380eb00ca01540af9695264e022c6f68de304ca0144259815308564d4a032c083001200142d3868b1bde03ac6f386850cfe2e046ee8dd900ca56fc6f1978704e210ac6ef834b06cd01960418147001200142d3868b1bde167c07c886109de1334023854b264e36d402c81b51bda12cc57e40058d021a14002826500ca3b9c136825f1ccd0196002942713b60192064c67f0d0a56745c0938280cb0014064826d0be2509c0418065000a099412e40658836019403082650cfe1a146ef959d1b3a4e0c6fe956d04860c8414d94db10de07fc0da81b71b7a33b472e441b80ca0184132867f0d0a61b46ef8d9d270655b412183210536536c43781ff066706cc9db40c98be20014032806104ca509c00480c92b06525c04186e50cfe1b4c3428df711ea55b4121832106660a6c75985151b660b2ca6d886f120a07fc10381b30832106c76389df2a4a523c2dd87b90bf9277e70d81b519da375a4edc8f50cfe1a145c0986d2b3923d6c3693828be3065c06440058192065c00280c90be2066c6d645f1800a020c00480c92b06525cad88df11dbe03aca1389df092600ec41888531dce3b5caff887129f25a440ff8e1302060b3e0d993b4800b509c00480c92b06525c4ef89db0106001427782cf0a2a124c0aa835711ea2eaa28ac19b01910b3e00485ab2b06020c2f88daa800b0024064958313be020c340800501d603a46d58e750a2a5e1cc3c8d2c800b03240049583292e509c4ed89df000a124c041815506ae2e1c16788f500d623e4ac1856d18210b3e041815500121a042d58515059e37b44388e5f106a17e42458a9c859f14940049583010616ac6f78ded0a5636d416794aa970f03240049583292e509c4ef84930106055401d806b11f2556c2b68b86971b524c05448f5807600f401c8bed1b29124ec368b42800b020c0aa80092b0600142498b870ace23d472f9628970f16ec00495831daa16fc2e28ee11ae63842249c0092b06020c3b6867f0d0a1d5c07580e9165636ac76a8e75171a14545c081af1bde39341a18ea506523152002c1550bf2240c46c800501d603a476a8e7509265e1cc3a40058bf224245c380051da9277e00489df0191276e041815500120324ac1867f0d021a0c77180eb13b649d426292770a4a120c2dd84ef170d276e041815500120324ac18c291b663b8c07594971dba014401c883510e207fc0d9883110a6509c2d5955b1bee16ec4ed969102ba040c09d4c299dba014404180090192560c77180eb02aa525c2d58df70076556c15d89da9823065c6f749df8cfe1a0c26289de97db366cacf8da097574bd44849628971b16ec2e285bf1c223b840f796b485e301541784b87897e159c99985f8967f10d4b584b2d886a4d4a064c0090ed61d5c2d9804701920024c1f84cb0ed61d5c2d993fd0cfe1a0c241868b0dca1a145c38b2d048e0654a544b2d8106037434080090996563493b8bab171a563c3458b3f165a36cc6d68d971b52366c2e282732ab52cb6004868b167e020c06e867f0d06132c24184ef2c5a21045968834970f1a04004983f0996563493b876b0eae16cc9fe868b010619fc342822d032a2e1cadd824697ab03a40718d9e975761dc76b84c31db92e360aa81471c252e1e59f958f1bae37446dd8d931b6e3734261815504e6038c5a8c5c52ab52d0e028804f1cc52cfe01e80391b352cb6132825d27052cae07595bc95fb36d46f68def0a564db2549c03b007a37724edcee72b8e3b72474ce1b096e383a408c4b701ca29722f8c19b10c1020e04180090be236e4c1f867f0d06132c24180f500a6011c2b7827b01a918ee3df80a48be30024023868111d2169c2669151307e17c43019277102117c6c1f80ff099a169c0b480472d1e17c410986db0da618ec39745f1a2a217c24cbc54324e923a6c1f80090ed61d5cac1818b0b6520460b480ff0ebe1b6c36987570e5e18ec1098811264e1f2c2f8968e90231a0402980571b9a375c6de869d159918ee0b489db2646113454945f192c6049c1058c7283471d7c3b580532646084c0ee81d70be1020e00480830346002431d88e88f9f)))) (q (q (ReplayFast.packedGroup 6 0x61ac1eb83672d42289452795a506b2113454143d78eda61ac02180451cd255ec747834b14250f4e267876d0cfe1a04bc383d307ae068c022804315c261ac5288a292af6001423686892d0655dc1a58dfa834705a4267875f0eae1f2c0d194ba87af001433f86811b6e375c6de8dc10696294c6588a510d1227041408dba87a7133c0b4868105e2375c56680050cfe1a04993932f15c20bce3448dba85e305a422782850da6014c993932f27ea0dec1eb806c8577133c11680e501b6019406c800508da19fc3408db91c42014c20d97871c3e61c415d9327008a564457042bb9c7237e43af86810eae388c3e5834b0f7e32d212bc4c72b1908b611680651b3200142368488845b01940c58d9880cb018c07180dd00ca095c6d58d932f0e36cc6ce841b1b521a7415d8d97000a106c6d4845d045a59846ca8db10372172c2ae89648577038c12b80651b5636cc06e8d932f0e367420d8da90d3a3624002867f0d02011457086891b35095e03280eb01b20014236825716561adc02980912f0e3a9473282bb0d0a19fc5c08e4d000a11b437186d32aca37bc5c1829b30a602ea15dc0eb04ae001434280650cfe2e047268b2b2f0e3994029804101224acc081846d0d6e017c06c887710fa215c1788e11057657b475e42f19d4a010417888831bdd0aee02f80d9069a53fa12bc68500ca1a04ab380dd07a6095c6e882bb1b9a00140328dd70d0a19fc5c08dbb0d121d7c34087571b7a1a7417987c91b090bce3de8dd684af03741e982bb1b9a00140328dd70d0a19fc5c08dbb0d12010406c8681099e095c6db97871b7a1a7457193271b820d2c6584257899e001406e83d30576373422e80651bae1a1433f8b811b761a24020806301b201540af93270116370413e8dbd0d3a085c46a8472842f085c0318061111221fc49282572baa0d7435a42bb81b2037403283d3000a375c342867f170236ec34481f3098e02a429f805905763754020875f0ed619fc6db85eb03724c9c6e097871b7a0d2c599816f05e5106e2a180a887a71d5c0cd800508da014cab2876b0b6d0d9e002846d1c961a74b4143338f460c4461140a98d021a0c5ad408383da033a032c0e917aa01940cd8e7680cb2f5421080530c4e010404892b300130014236876b0eae04842db40078cfe1a14132826f048a393a002c08300ca053401d8007001200142cf85a710c213bc054868b17aa0ccc20f836710de21c412e8d9f151636a21b3c083001200142d3859f01521a2c0038bd500ca053443084ef040e07fc0d983d310a6097408d963506ce040c9da8d9687a7020c032814d001202a4345800717aa07fc10383d330da10ec20d441f81520024002859f0b4e1e64430441b8666020c003800901521a2c5ea8065029a00ec00281f70d02394c65984b71ce656144cb94051cf10f4e0418065029a0024054868b000e2f54103808303ee001c7354367800e020c6cf84351b410cce0418009000a169c2cf80a90d16001c5ea8065029a21842778db31cf60974437961084bb28044298b8c8153001cb7f40658012001434080650b3e169c93a800710c21b6c369894880cb0024002859f0b4e21842778083000e37840748ded00ca37bc259856d11f221d436986e30a3e02a4103814705763762054c009000a169c041800708763782032c009000a169c6fb8009000a169c0038de10d0202a46f1986d00ca377c07a869d1b6a0b4c61040a9896e001c00480050b4e378413b868b1b2a00e4041805101d2054c5964065896e001c00480050b4e378413b868b1b2a020c2cf805101d22184277804702d601946da805325520a0c6ee82a124a6051ca0a8dd880cb002400285a7099a05ac02392671bbe1a746ca859f000e378443084ef0d0258b41698841140a221404595010506085c6ee4007801200142cf85a710c2133402386e30da6019428f8101000e37dc0548ded04ba09e41368de32c16377a12ec083000e002400285a704ba378c0a980651b2a038c01c86d30b3e2184371851f1bee04042778051096e57fc9a98841083e58b46f495ed1b6909760418065001200142d380071b2a038c01c84cd0da6167c43086e30a3e37dc08084ef008e152c9938db500aa012402c962d1bb237b44208147295d001e00480050da6167c2d388610dc6019428f80830eda1a043ab800701c603746d98d93132e5e1c2a58da91b3a0ad41a08da10d3a366c1938c62800f0024002800701060534500886f040e07fc0d9825d0b3e169c43084ef108a232c315860f0c5e1d7c36d8333102a206409380a528f22022199c009000a1b4c2cf85a710c21b8c032856f0a3d02a600480050da6167c2d388610dc601943cc851e800f1b4c00480050b3e169c43086e300ca147c340841b06ce001c1e98da8800f106c1b383330106053400480050da6167c2d388610dc6019428f84ef008e58b4054808d000e002c661842b2c36145402a810f2565145634088e9132e36da215c005001210ac6e695851ba910ae34089972cc23b6a20dc009000a1b4c2cf85a710c21b8c032851f09de020c0238db32c5a375c0299661282a3bbcb0d8e1a86cf0144041814d00761b4c00480050b3e169c43086e300ca147c08084ef099a011c25b833314ba20c466188530016047c05483211b2e569c02a8d9b264e59546d043338da60024002859f0b4e) (q (ReplayFast.packedGroup 6 0x549c128824f22421a248b4401980f6007494684f300da1b440239155013601e403b8041008a01f400c932d129227fca93825114d23cd489082a10f31006603d801d251a4df404d80450456448400c8a0f04a22bd200cc04500f60074946822b2242013c0208f2d008e44f402190170efa0c3420c807900ee00dc00d80190f562a1cc1c80cf02723e9c51c906d01b60d5c2228145272a431c25e826d26a507ce020804512c213cc04d80790036007403d81f315f628b44eb8af907624a341c08a550d162b941158a39027a5cbc09c41f394420104022896109e601e400d801d00f61de40f9928d07021a2c2a59839309608a409c8a6914e626ec51a83b1045628e2114c01d008201144b092d900f2006cc1c813900f64a34524801900ee033c279835d0f3a08a44ec89b3132a0e9c382915d1f8214541698447230908a618787db07ba010c0208037008a011c1d2951d14723d048d0902f1cfa45747e09089117e08a41508e95009e023c082918508be207422388512d224392279c63f09ea13ca448ca4915961e661468d488f171dfca2546cf881a2a1a27ac6fd0c7e60c2279c78b0d310f665728a6f17b2275a0f9cadb013707cc04d84f3102e2b1c4fd80a50dfa54b4bb683d9079228844e5882f14c90aee37982ba89e713cc0f9c1f315a513ceb228a7e89af0f44b7542f78f2648e20f9c79905ee1f940f9868b0dea1f9403c807700f601f403687012752272c524933f132e0dc43bd8a6509ae189c44442f78f321a2c17b84f313f50bde3f28041008a1c0403682f707a22582279ca2113961c643eb8289158e13c61d886f50cee08ac27a921f09e2507c4ba888f09e624aa278c4f109fa5dbc36744f587621bd4494893112424afc4488973055613d4a0f44f389e60aaa4edc71d2e111e663cc87e500da1bfc54b42f790260bda4e8c3f928b114be0218045073a14bc50b4997808601143c983b724712526023915526fa2b8217bc7e505ed24361e5896091eb0c342fe48e98f26222e1b887ca91130fd41d48c6c91071dec9c5487f8086011c89248778776115a430c24b26f921163d687c8907b4df44e947998fca07ca3c4c7a330891ade323938a8d4b0a2c1d083888d3b55ac90f469980f2010c023807d0b6254642db468b808a011c3c786fb0d3117f633b8e9a8be315fc9e392f08abb0a8c897454b80f2010c023807d0ea61d843d9860d0b69147e37a93988a3b13e4b1645158086011480490c50652439226bc043008e1e4cc3584898ede16da237c7530ec216da215d5610c2910860978738883f0d247ff441b82a640e21ebd089233e06dc87243d38dee30b2179cafb14b65afcc0d831514ed0bc63c287c8857719dc95f888b155108b6a3183a5271907ce052881315a5026e3c4959480bb58b42958a2680b7026c37f809b29e21bec0f9822d216e013c83d805d01361bec8ba907100b63c5427c8a9b0d1242fa116c04f20f6017404d86fb22ea41c402d8f1529e2131c39597f1210a42fc85782a10d12274202ec7010135016e04d870129e2012c7c494cb0a8642dc07795ab03661494a4f84ef00b60744832405b80b601749b641f3a15e077626297f08137012c7c4809b01ea03cc040804f20f653c413086a50e61026e027907b29e238640258f892702034c016802b013602749409701094d068e0548c0307c62fda054c3fb07de2fba031c53f01510046008819300220014236876b0eae066c2db4061820a5762008c065000a11b43b58757045a03940d18011296a3882008c1a3045a036c03280d905e20044bc382f31bf236e470f834d2bda38a2008d7870021017e48685f880230bc415d81a304ae07cc032805f00c6018400281dd05e638cc70f98711c5e11742e284912c42238400895da85e7059c2278f2b2d95077617882bb0346095c0f9822d01b6019406c86811bf236dc3fb844f292a077426b8c9e85e3068ca1342578ebe1dac12b85ec8577068c11680e501b6039c03280d91c62373c73a82bb1d123b7c3af87570f9a1c2a15dc167089e074410941a3845a039406d80e700ca03643b681a31c62373c73a816900a60aec17984c905e20a1422793272506084c022925d259a0f541bd42f18ebe1d5c11680e70346039473a97871cca384433f8e8906963b8c17887cb0f7e3132179c2bb045a036c07381a31b9e0194718816901ca39d436d86e30aaa077498b844f045a03940738e752f0e3b8cc3c82f08577068c11680e701ca39d406d8dcf2f0e014c0328e3102d2036415d807d09923b8cc3c82f1089e20f2178c22d01ce039473a97871cca3844002846d0dc61b4c28e867f0d023a241a58cb119261a24bfc95a702520ad215dd7871cca014c0b48e11000a19fc3408683094e0bc4993808b1d120a041a58e4d1dc661e43448cb083470364002846d0dc6133c15d81a32bf218f4ae742f18032034a0d1c005034608b407280db1b7e106c739845d1bfe018c29285471cf2172c246846f11b613f44298e772c6a168c6f041a3857605a4267822d01b60364002867f0346016420d8db71bae0bc46e097871b7a0d2c1798935050236ec3448ca685e7001433f804505e6293a178c16901b2001433f8285264e01146dd8689267d068e1e981a32f0e133c178841e83470f4cbc387f707ae068c20fcdd71b9a1a746de43d7af0e1db433f80450086) (ReplayFast.packedGroup 6 0x1d8c3e549ff84a227fa510c2a3053e3bca50fc71f0829285e05084ec94271dacbf78004941f004c6a189c494171dec9754a078fbe5d3a501c0130ed20c7418d8291287927fe16b92b52fc127ee09b81f493f319dc3bf830d12b527d63b587610ece1d64b5e49ed8026133c98949e987e6447a4f2c4bf26e126ce26d89b284bf014412f438582ce0e1212ec0e304b9222637b888889e31f54278401b861e006a129c0e304a5262e1d3898a86ff1f541bf49df8f42308a1e1c3f7078527760a9959692af1e844ab49d98fb2613a4cbc77d2f651b9e3738996830f027c0c340a9880602a2116c28b0459275e1d2955493571bdc4d549d3888e55f23a2c7190e8915c626d8570939f192497847e787e21f9a486c3a51219272e3c9925a909b051442644f382ce13ca1ecc0f507b1010e2648042810703cc04149c78cc2319219ac0db066927163c993e0867b1e4c19e43438f260d0a2a6c5830a99016e026805a83a30744aa149bf8cba3eda0b1c16302ca1f42163c30107720b1a4ddc7db2d5d26e63ec943893671c84bd549ad87ee5bba44cc79f1131267e3bc977a933307a4bc942038fb2080a4cbc6d9278126563ec986893271e9cb4c49498f265aca49bc77f272924c620197ce921b1dfcac948df8fb25c1a448c77928bd209e3d1882690ff57c472d845e909b041408e425f81d6097a41ec013077e1e4c094817b247208d495b48338f5e519a34fc7070f1e12049138227046e0cbcc1080b3802612042c492b709ba02cc29046998b06180c179468f8ea61d642f6468b9e4a444c27c910a8a9b016402a86030f5e17b22a5c1bb036e3e220c3c013052a061a297c10f2a464eea28ac5530a9a1baa1a0c79306810e161c2821289e7113c98b448d82ba04e409f85e52a11007e37f89db26fa1a0436a93a7125e007c29c92792a81003e42688df018e003c24644d78072039c419445f837a07fa214c03901b6208a1ecc54301a10d6e34f89370a650cfe328865716a90bce3c285b285d712e4260920285b70b54169917a849f3eec7da82d11fb508a63d787851a2507ce186835d0f15026e63992f880fb078c9db407ba50e081a03cc14b026501b6009806c80ef004c98a406da64e1f2a023c6fb2cc90116009805526d5010e2ef94df006212a2020c79308860cec19f8281043a090a01bc28b2fb64e8200fc6ff0e3a15dc396401d80265b2422b4013803a004c3c9801f06160f34ba5401f803a007c01b877b0dde19dc3ea809b03e6011c0208a5b13ca0a3402187f1260e25cc1ee83f7133e602c96c8963148e1e544df8a428087026c0208a5b03e6010c00f839d075201b44dc404181362b6c02381f3003e00dc3bd86ef00820ea4145930707e227ea020c04703e6007400f80370ef61bbc0098041008a01dc3f8896d247a4e8448689b280ef010c1ce89cb00db004c3c9974b0ec60074020804509ae110c40586d10dc20b32023c627008e004c3c986988087004c00e804500864e3a00ec01d14fd011e00e8a7f273a004a00ec013008a011c00e806d13fe1beca79406d803a093c503801f0ef619dc4f2807913d201f420c8a8700da5a1420687010cd2198c4d989f505b627e200ec1f3003a1c040368076803b08a403e841900f2007403d824f13ae2a1cb42928d13721034334866b107a271c21489c4849f206400f422983e6007c17483af003a01ec946807726fa22420f9c07914c901f604d8a0f03e62774174807c83e7004c03e82e507aa5baa03ec01f00f2026c53b83a3141e1064009801d00f64a341798a5b0f324df457a407980261e4c9cd406d89e601b200dc77d074e5f22009ca21002629fc00d8077803e2064567401f89e62b4a00dc047008657443c291550026026c03c8077003a007c03d807d251a0dec9be84a9003607cc52d932d22c22a3a0f9c07b00261eac4db401b80f60074946937d008e4554279804513fe27b44f28a031ed601b438089b28033547411589988027004c51080190f0a13cc036839d077621fc569807b003a4a349be86ff0dda011c8aa81f313f613cc78582890452293c528801b147908a654b828909e63c2c12784f10e2a338c1148ac0849f29a455f822987e218a44c541f38e02272a009c0190776004c01bc68b158d004e5248a210efe00641ce801d00f60c349468013140e0d740f99395006e26ca0f9c09b141e1abc3548a0280272884186877f0d0e00641ce84f303e6264c57c8a6f0dde00dc14693a107e2262c4eb88c1117e0f641159373111e228c347832f072a0aac15384bd029e0d6c0098cc283e7026c56d879d06ba13cc38f81f314e64e841f8979d1182509457888ef13b21ec435393d3214a60e424286430ac214fc4d68aad0e365ec20f9c35d00f60074946830d0efe1bbc01b81f304564e5435796930d524e8467141f38f3a0d7403d801d251a0c3417596990d52274a01bc701271100660f98a2109e601b43688041008a258404d8019006e2bfc4ec9527074a29ca01bc09b0a5e0ec44dd952713b90066279806d0dfe011c8aa8041008a258400e807b251a4df400c8a5913ca26e45278a3d14a21f54144801b8e2a13c200cc07b003a4a349be804722aa0104022896109e6006450589d915ce2bc4128916480330c3403d801d251a4df4279806d0da2011c8aa8041008a258404d87d5003227744d9883d139e))) (q (ReplayFast.packedGroup 6 0x2caa6e2c7df0fc219c26e0c325065244ca6dfc1e50bcd1ed63da85ec926f0d74128834e845b0c3c1d2822d2efa24da6dec4d50b7136ee6a38cd1181e1f9c64b4a2194423ee477b82a51f4536e69b380a69b6f11dc01a433784a2194c245833691171d8c3ad888a9b6b1d8c3ad87ca9b6303747e74dad8afe4ec4c124dab921e48f49fc921c9b53160c30085b4866f030c38d930305c622b4366833695b7014c56d4241843609026d3c75b0ede16ba0abc15102aa055c8044da58dc61b6c2ac4da1809a04c406380011045367e07d84cb2c3d36760aa8e429b375424a9445fb8b8a04142fd4d978b0a139431a86249b2b0d740524b71805e00a414c4b6f96de2dc26c9d10909fa3c8a638c58f18e212a26c4d1f7228e1a248f74d87a44a5a32689cd87173932d665a8bc2993f30543238c18987f1e8c3cf87a1193d30ce6198311187d2e8e1878d1296e32dc45d14d8797260fc45bb420d841a05b26c2c4bf0bfd3526079808a9a8719c433787272d3532c66588b691ac219246b54d199e0a3d341938f329a270c3463e4cf1843a091a00cc30f074a0062661c1eb0ce132e657c8c62996b191c5df4cb398be191c62e4cb199625d245ae4cb18c9e5d522aed5470aba0a7c1528f3e8abb1574799469d874a1a72496c78b125a487a5eec2a50d122f1234bc7af0d2d28865108fa705423be24ebcd7713ae2f325cbcb97163f32bc58f8b68972f2e5c1fa8401166d2e5e63e83fb16612c865cb8bdd08062c825cbc3ff08022c425b8cb7107fe2e3a5b7cb6f172d2fde01f803d00723cc25f1cbe319d25e5c6574be3a86a0fe41fa8be896272fdc589840117c5324e1fa980c869f1e8c1a7469d861e2f64a8e88c1117e1f449b988a306ae1a72640d34f269931ee883868921f531d68278689209131ce87390c9064e402a638c03100660c7a637cc6f0d1246ba637d04f064e46da636c689097a5242632cc79061a30fa622cc45061a31ea5cbcb9707e22df25b7c3f907ea2dba62cd13b233e0c9c8204c4d862e090a1c8c2510e2a0ff41468311226a0e42620c081251913a614683f90719073627481cc98531dc45f6c5af08da00124fac07f06f521ae1f4830d0fb215fc097895b115251ca351c6a3251920ee23a86090b691a8e13f87ca877b18fc1de459b8fb24a6a1dec3bd2bd50c4eb2585cb0d45085631f883b1b06189c31f857d0b3218d454f883b17da0854189859b19d235dc1d186770ef631344b98e95062232ba2cdcce9074631344b6923d2e6631a49e48bcd272632ba189c313042a20ec31e86271a6632bc6748d0f0dea166c6348c2d184d166e41d821519d232bc31e8d330c6a35ac26a8adf17da166c3b7857d0c4e30a41e680a506861dd4ac48b6910d62f3494989aa90d708d40b88a50862720ec31f8d82842b31045f6883b0b2616642c1859b0ede15f431e863f0c6a360c56e8ad915be34cc6b58caf14e6135462c8d0f02e60eec5b4867113ea0e6cc1e8649025e06440cd817b07ba309c4899003217221ac8328f15215e294445588fd02aa12ec04780bf2be608542e98207049a117443683550626207262cc83b0c6a35ac31e8d3309aa18fc6c185990afa189c62c92931899316656f83ad075e31a441e8bcc989b360c5058d7722aa5cea620c83b0b0635825f6c83b0b062fb46b04c2d87e2006a5f6c79b17d930a61e69230907720ec5f6c5930ec21d645f64c23861e17f25f6c7c9014920ee31a863f153e16642c1876f0afa1d6431e86270f2e204c6af8c11297a35a46988bed09aa20ac4c28c231a961c5c91d83dd10762f2ca2b8ce7165a3092611c4d5297a1d6439095712f6e2f2c41dc6f910765d6c6ba483b8cee20ec1448c249823191c6b44bed9ad24cd46984bd5a85e16ca5e4c60301492eae1479640971b0a1414182c4970f1bf45c1c71f0e592d6e19e831725192d560a584b50b8a17e25a8c0ed0ad91b0e36286c32ee5032e29680ca9667205c0524b2d87f251fa595c45315ff0a0419e4afd8e9e0e2a57dd369093917363d689db090a1f242f985cc95f31c445e44791936256b4b7247078fba1c7437e86ea819b15d406643bf812a02ea11fc3bf05220c543c88707047e064c1664af58df61cca578c7d9302d2b9e05c96ed27a11afe2038a868c271afc3094ae58f561f32570c77d0d6d27fe1ff89fe91db1c9c205978490fb190c93648578066086c2858482909b2e0c194887d0a67215c426427b8f4a122c389864509b215fc47685328027004c13d4adb80264aa2569c0131a852b3e00995c4839b004c0e64935802624d2349c0130d251cde00987369597004ca594ac7802650f2560c0132f492afe009971c955b004cb644a9d80265ab254dc0132d0d2a5e009947a9527004c9934a8f802658fa545c0132abd2a0e009953a94ff004cae04a778026544a539c01327b129be009948c8b1b004c2c64a6980264bf2532c0131ef12976009930894b7004c95c49c1802627024afc01312bd2966009932294ab004c9344a5380264b2226ec01309b9294600992b6949f004c9594a498026499a01ac0130069022e009808a948f004c9214a4382962d4251ec71912ad289e0c58a27146b03f407f8734944f289c3c981d3146a1eac51cd4950f9528d60e98a27031e1044a4a93f0945b1d8c3e64a2980e2084a513c793088211140c59231144b) (q (ReplayFast.packedGroup 6 0x5a727ddc3e12fe93ede1b9808a986b0c441878c349f6b48945964fa78dde2f127d1c9d118113e7e0ce922a8857014c2154f0d82d24c5a663d6d5198e42f40da8fe89927038c06e8efa9627324c1ff8b129bab1ffc5f446a3ab86610c6ea422184421a8a71dce3b1e193e6e46c8490826721b4437885d140253140994a038eda280a22fc0dd08bd21fe075887e808310fc020405d896601726bfc14d1afd3e46b4496d69e57501c795441b829a106a74cc3f50665324e1f88c92819b1c84066483b8b0e20ea065c0e1019510a60258428867f192c19f43cb8b0e3a6211dc3cb047537ce0a68df28e0f1a043834f8b8e42600a297c1e10a5d274e0ad89d280ef133c03b42e387fa0b8a560c6ff158126e638d89b894d31dbc534435b8e260d6a02ec0e700b93e0e3be92169aff038c6bf496f87ce25ba7bdc3d12f892a3e3f18a8e957f1c3455f4e4f8982393a4eec87113b9331e0dc81bd1f0d068ec2a911a8153068c05483f707d6331a3c1c7830f953de61a4834720f13cde1698f369ee31e143e54f6f8dd208945294cb5996a2f327b5c78f2a1d3d7e768920d1eca13e49034f5d9ab2526c6bb4d939a66348c3238d208d17364c3454f459e8a13ec27e91b89da33b447ae84f71ebd3b4627d84fd2409364e7688d92847b08f4b294f61a236445427d8f269eaf05cc79ac17f0ce13cae9458263062e0cf2208c39708212d261cb8416968f411481d8323203525ee01d897a966b336c3148ce6965f03d49dd4b159e564822584cb09165e2c545a38b3516923cce1d487989e630dc422d4f2d97f618a46004e8b881211626fdcdfb1f3d38b68ee84f91ead388e0f393968a1b14340d84e219c5a388a6ffcdff1c410bee17f82fb1d1538b67168f7b21093cae2988fe49e47133c28d4f21a1c6421c0da8fbe9da313ec27b8f209d0f3b4474348cb9196216a78dc4cd03ba23cc2ac4f179f9606d484a4e67900a399a782cc25183218a46044dbd851a36f219bc3fd066d2ca61e881b09647325c0618be889bf137ca044b0596522c141d48b229da33b448138323202537fe0748dfe9def1c341654ef384d645ca778cba90762313a777ca9915ae18a455e406d81f201b2775c07500e2183276bc0f12e2d10ae079806c85b715fc215424f85b6093c76b91969dcf06dc0dd8f7e9dcb418c0e08f9a9d971614b544dfb9bf63b2c7c54ee197aa0afa76fd19521ae06e483f4edb8da61b8c28c4ed98da61b8c2904c4d989a49ea742c4dd1b6e3a12626cc4d06753b5e16c91589dab2a5c93d4ed3820e5f42768ce8706520c948944ecfa41a06e485a4ecd846a00d2701c04d1c053b2e0dc8fea9d930c5c1a043138f4e09441894ec782be379a15ec2bd275d3b0e04494ea85b70b6c127436986920da275ec6d30dca0b3215fc5852d564ddcb9042b185620afc375425f84be038c7b04e8d8dae503a368c6d12eb938d65288e8c9c5338a471a4eb9a00a0d2481f4eb7899212aa752c4cd09053a7e04e80d69d370a2cacd4e998f1e4a82746c78f254200d2745d5fd2bf606224b5c96b2e7e3432744ca530ab13a1e8959185064e40a2161d089233e0d348ae42b385860aca2cac5950ab6120a587cb07074e2c3a742c03514a211aa740d4c71cf71e3c1224e7987a21142701c0511c0538d671a8fed0292402273ac6690cba0622739ce6b09d939c6429825d2c6a3c5a737c1b7209939ae01696e29ccf0e5c3b84e6589924d52509c7571425398e1a4834d22c539861a4834d21a1396e5a28e5b16b912263ad84889cbb4c9414c4e5b8c522d9a41ac5890b0a5d4a2adc68327450bae2ad855709c612a212fc0eb03fe21c4439883504be0baa6d8c0eb1b6139661a390529c5305347144e5390b6232c31742538372094a728ce191a19393e2599110815702ac01a4cf199e2091c342877091730c9445c4e4d9c9a43c413990c49c9b09c413c90ce98f731ec8644e4b80ae09f40454e459c8a41ac19490889c93392481f8273202939261388279203d3916192832720d9390e7e181b71ef938f62bf95889c77420427c90829c6f4a2c71b985e9b7f36fc2f64ae980762ba220dc157083538de18b83429c6b053c0a6814520ad38ce216807a9a93014c6a440bbabf602ea11dc23b06da0cea717c0e71c5d38c62db8bd529ae022a717c0db1ee138867108f9101b63c6a716c1b503723ef2714c153028e3fca6f8d4e514c907f60a6981d03f901ee0a6807a9bc337c46f08f669c0f04a470394449c473e4482a81c321c1388607180dd1ded387e277962c93771ea44dd4c3f987e200a70cccf30c5233fa70bc275117138566868e1387522ea2708c45b02d208440454df5829a37d245cc14f11720daa707c23914a1383602c84c50115381e14183428433015c10c4e0380963e0a6ffc0df01ca3bc208fc14d2dfa047a6fec75d094a119e23385b6948701345214db9811e36e26fdc1bd036a42fa10cca97006a08641a14df9837a06d48014df7836a3c526fac151028a4182063cbcf018d37ce0a381551ffd37c60da81bb1fed37be0da81bb215937b6218843b21f137ae0a6811f250e4d8a6f4c76f2889379e087813c9bc306dc7b74ddd83c648ba03dc07b023d376e3dc809a9bab570c6014dd3829e540c08f4dd18dfe60aa659ccb318d1373e4b294852c69373626485df1b97057c3064b2b86da) (ReplayFast.packedGroup 6 0x6c47468293051e04246db85209b03360441ac8350b653ba60ee8f3e9d9b1c0473585650b6236060c9810905960a4c0c44d2f899614822a2c5450ce931b62c282f29847469c8b6834b213d2fb620b8456970b03eca5f4a43836a3f1a4dbc9ff19c526a61878d8092a750a43b192309263132c263846a922f1bdc7d340958dd60254c3049118ae615d454147e9874e0ea45c2469d836216c4a4f81dd0ab11596ac0873088eb1e3c23d93cc815302a41f2c7570ed62fb2054d5eb01510bb63ed8c2282c74ff409485870b624ffc53240a982c605fc05441fb8f0a4f32054c9110fd21a743f480a91f7e2da2054c2ed01521fa40b181fb102a2f341f193e711824a446cb8fe51a9907ee3f480a9122e357c6c18bcb0caa07ea176c7e90d3a02a448b87e905da4d943f483e3122e02a41768815179a104c61390f305d2462cb6f90992bc615947e642ed8c862f2c0fdc28b12a502a648b87e902c602a454e802b051e080c20980d703f633a46688b3712622fc20fdc1fb16d20f94ab791d683f70f8cbb540a9922e1fa40b187e10c8619d420984e521060a1c147862112a620545b48a8b1e7202a487981fb23a61e14179812526424f34b5a8193239e11d484b8f51096a3ffc2e280391486462c1768c1492a7357c6738d8316ce30943d08fb52e51245e3f4949d066642723f4c1630fd2245c0ba8d0f19fa33045a083fb0caa104c8eb49178fd2343c66089111682104c33a891707f6149487991d323a2055407584bf26de081a4a8c8130149245e0b187e91a1e33045a084130cea0fec2a3809b21e63f340da862105e65ad484b491182ea058a3f4cd0d198242741d4833317511b0e1ba8fb686e70dcc3e846138af215dc04545fd810e52da2e6c27318d912ae147803484071f84974416382c6080c2558f5723da171e0b98cb0895712ac0b182030b8e17f404d85cd08663d5c88d45cd8bfa33f467f8d0f1a1a33cc5d493430afe1e841d889131056313c47e89850f2617346428d0915f20ffc5fe45fda68e32d41d7933c8b8f12ac0b18203153e171c640866d1dd2446c2198cfd19fe343c6868cf319f64d0c2bf87a10fd2244c91d8e9507ba0c2c9f145c78e02280cb8793e28b7303ec1df44ab82c6080c54f9795190219b488d8ee923da10cc67d8cfd19fe343c686982509b21c5c3d0857f0fda1fa448a8913247624ac74a83dd050e50420b1c5b902c65e8c40a8e5082c7080c30985fd2f2a19b48f490f701361ee437f84ef0b7226a48f185790aee171c67e8cfb02c654d468484ab0916477a0b1c57725a202e47ff81630361171e87b809b102a10e421d85c7235646543c28285250653844db4613af2a32022dcc5b9040617f46af8d6901361e1469884d51eae026c6c186470afe343487b84270c2516e66c18d5f1ad2191c3d0857f1a1a17f4bca866d1a9643dc26c84270b7117f63f78d5f1ad234346c1857f182217f469884d5013610743c286138c361e84489882b11fa26142e68af91af517f66af8d830f4230446b4857f1a1a1074bca8d4b09b216e648897e286674ff4094876f0b12161c0d8834301263b32101c6c304060ccc87a85b9084e103c8ea43338d8616e42fe8d5f19ce35a46c183e5066517f604d86c30b7220542e3d7a302524ff42d881b10ede11f405b94451c0e0dd404545b999fa343c6608cff190a1a8c697940c84071b0c2dc8ea904061a743618ea90406479c87a843b0872109c8c991a9050a254c85085c71abe35a448b8d828b8f205485a8d6118d215fc2e3830f0efa2562101ca9f19fa33fc6608d0f1a1a313c9a387a10afe0c3c3be8951040620ac30987f08b731b0c04d85fd0b721a7680f8ce88b7316e46af8c671ad2360c18783e513bd16e640a90b51ac231a4bd1857f2a364cacb9b869d179a5c7c6a68c2709b20a3464085b88bfb2a7c67e8cff1982343c6868c4f1ca215fc3d0830f2a364cac2fe88bf13a22ff2361d0bf0d8610cc20e840f22051b0e84e8a9f19fa33fc6608d0f1a1a4d1c64286a30afe1e843f483a906221b0c5d4880328462604a2d932aa17f42fc3f7841d1abe339c6b48d8306670ccc65650bfa13a39446608d0d075204a4b698ba8a17330446c150b5902a35aa857d55d19d14276857909d19820e9c62750af99ce319c1cf8d0ca13b0e8c1d68c46a12b204c5b350659e4a339a7cecf9d03824192843c0f5300d420e38092caa1031c842b79848a0f33214c0d8cc0a0db33a4c0d8cae967f2cfc074909ca0d735dc67087ff194d40eebc88f3790263c9681d8d829deb2da459b87ff166139de73b82d105aa3bd273bcf371df536be656835d18cd001e6d78e771e4a029c003883ea0c322fc45190611181418e4c088a3130641869b9822b20ab487cc11832ea0a72d04826c81916cd2cd659a8cc8a09715ec26e95ce81574cec735810f0155412682591032c0e42a281fd03f036e06d47ed503fa15206ec7c35003a16e06dc8fa4e6f9cde400a79fc7210abd3cf607480e31e7d3c9679e90df01ca3c9279ec0e901c63cf2791c4cd1e453b7600284bd09623b7281dc7ff1959409e3cc8acc855f0abc882501f902a339a80dc05300b2155a80bcadf202b205454050138e3e4b3a804d7f507120a2c5814fff85fa0c0c0454feb881a4b627f2d46f184d3f3e36b86df0e653f2e40a8cfe9f7f20545b34fbd911e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d4292919512e2478a199cd5f1a6235a43d0857f09aa186c415898529023c1217dcbcb178618a45da42f79fba42ac0da910483f723cc7744163816e064c05a80a902630a44a6840b7816a05cc054817f012610640d88131016e47a487b904702c607ec8f18b850a2216c20fdc15501d612fc03d82072be621bc43888531cbe58d46c290a306ca54948d54163836205cc05c922f1cb656b47c84131816a05ec05482f706664ff417d8e0f02c502de05a817303f606c40bd817701521f8c04985b10ac604c405b847d0a2e11dc01a82950a16520caf283fa8acb2d9c58583b116490fee38e87ef1abe360c6a58cad184a27fc6bd413182e656b40bd94e102ee05fc20c94bf1cb61a74b6e807f0276388417880a52fba38a48778daf06ca0c941d88131202107ee0d880a90b6207ec6cf982e83f716c405a80a9036205dc14887e3058e1c0456387210b7208dc2b98856816b07ec05480b505f74ff4094876f0b6206c4a228e0708fa02dc7db40b583f602d43c993fd0252058c3b78835068605c470741fb816a07ec2b482fb07f642bc6598cb5061e0a2c1c788c126e632d46408dd108da487c4c88f5c87f702a420c80b50ad2024c87b83fb036608044388e5f10de246c8f4815523da0bec27781fb153e18bc31585650e8a02949ac85ff003e476c25a927723bd1d162b48ead0eea204c6b08ce91a9a31a42bf879b09b20c3c74a890c8acb14942b789e523c50fee05a80930ad2159217dc0b50ad207ec04980a905f642bc6598cb5061e0a2c1c7931112f20feca0f933c87f702d40fd80a901260bec65a8d932f46327c6408721215e0a2c6598db10e3213c44098f5d014a1bec488872c85f715a48f691e921ee5e8c59a869d061e0bec1fd869d166a5e8c2b48ead1e0a15a46d8828d13a21d143be878911821fac65088df192d0fee20c81b3040221c472f81550d3a2cd4bd185691d5a14947828db1051a27443a2877d0f12230440989e51942324447393590a010bee8f68b351cb60fec4ef8813014a1e1441a922f021248047c840b5866602a47d382fb03f6024c05480b5120e32048578cb31352479c20c81b321ea0804439889d02aa0a6c180919301d22cfc09882f504de36c45f1839493535e8c7828db1102642d2483c1b323da47a487b97a3166a1a740aa8419040221cc44e829b060246540748b3f02620bd41378da11b6102d648380b5215e32cc1d390b8816b06cc4d4911b241e10641008873113a21c472f815505360c048ce80e902620bd40348db10bfe204c05a49a9966a1a741d38db11e090bee19981fb015226a499d80b90e1a06c4084812509ba2584b618d2f05f526a699d8e6b06021c046c087590f1e3b3484d86d1048a064c04493fa83f705d40fd49079abe33541d38c5c8acb2e5c20b91d683f7024c05484190b0a4dd427285651ae654442b491e921ee05540fd878f279a16cc3ae847f03265ad409291df14b23cf4851890716a907ee9ba84e51ae64ddcb5581fb135202926b9d56f1ac22da43298d4c83f71b7c36b81fb2b021cb24d4c569135233a46c18bcd18d235dc862828b061e330e11597749353204c4d44565a6ea1b7c36b93772d560c047468a9d032652b42b285b0988b30d46224093abd6024a486c9130c35080e84c8456818f40fc7729726812702a41018093083219b4292867103663d5c661908303d22f8c8fc91031fb6055406e80c7011e3d640c9904888eb309c4098c248407080c0bf95110ad205d40498b97082e4752101c09302ea19d4101828f151602a40ba8675121a0294180817f2a2211d422d8d73059656b45cb84172e4e3bd2862c6ef2e3542fe3ff8ca0a16b0294486c72112224292228ccc91a661ffc6484093921a19b4338809303623d5c6618451015204a409285690a4a06cc20c845714b22f8c2b98f25a1e6474c4f291d0921b114404990b51eae54440d8812502ea19d431181190c8602a43908a59135242642b98559098a07ec9e680a50f1e3c944099791179a24346bb50b582ea3d5c5f680a89b430fe41ca44518666024c0d881091eae02a46d08cc308a136c66738c671b060c3c1fc89de88a30c04162896108a2089cbd18b350d3a3c141ab830f07f20e544ef4da1812605d46d0867493532d9c6af8ce718ce360c61287a113513686054830104060a3c54584750a8b0b2c22d40b599d20e9c634409381263d5c0c98545016a19c43368cc3210607a46d08db127fa1d9c3b78a51068608e410d964d02c536c66d0856903662f8c8799097208236c4b034f2598ce204c6344da18b7202a24efcd6913be357a34ecc6718be18a462a45b98e4242922b4c5b90ad20ec49ad45b998ce311c1d48b8a8ad32f2c1d28ce6816b064c0ba8f57106a1e3ca7085b10cea188c3f085450e4202d434e80b70a1611dc545821f22621b9a05ac0b9016a080c0ee86e68a8b3d5c05485450cda24442b780a52f462cd43ff8f25194218a4648454582ea19d42a287e11eae02a42b785b917d904c69b180e929a5000e0988da11046212c0018568a143049423e8a588b731cac18085b8a1070794338501f9f5e41c40da90cc9fcb06ccb5a8cc69f7f0774be992769f6f0dbc045485590aa046a6dbc7610b5d2e361fc92e092c31c3474692df0a420a4c1478db685970c04380896105962e3414782449f4f0c0438080b92c3a) (ReplayFast.packedGroup 6 0x15e25eec1970af12a3675e80050cfe2f72530c66f081619b23b2cad30ad115963b281970ac9286e5308a1b074e2a325eece1d1c4e36645ee8e38812b0acc04a42b7856e5482878c1e921313c6601c8f18a1c7029456486af159943862c293e51e7937360af8dcd2c021562431c86300f1145638f86ff21a64f7c28a4fcf9f9e5faa869c7210a8e34fc39945cd8f7e1732867c3fd07ee31f2866c71f15e9420e6e29082a1971bec37f95810e69431e3c987632a1542e613c826b04e2449a85ac6e10db2296439684cb2eb542863098fb69d93618476482989f4f1b6410f8fa6a12b29442d94e9f8fc2499228ac6eb0a2a3a7a841c67125ce19d283ac7210dd614f43994f179e2e43c2831c4b3091e4f3c2b5504da1ce0d2c869504b805600840148293158d41265a0904d0149262e37a898aa08f40fc3e091aca07f1efc3de91a68e0b1c148724def9fbe37bc8835021810e02241c0500f8f7a1f048db500d89ca17f27f6c60502d93c9e33796490ce5383e7618f109beb1c7c39086728f6b1d4c70744a389461ed20c1c183006932de6fa8f2696a335ec4098d7c88eb11d405248f991f22d42644c1eb0735314e65b8d1b18a60d746444f7993b22302161cf790586425c1a591669fcb160c2f594130bd13f7604480810af53efe5e5895117993ede36c93849f6b5ee40524f298f7e3ca27d3d3a704c53bce13c8ef29ef30b0c1a4834720e930a62c18c290b5e5f942f44e639cc63de48484f6f8bd64fda106c60504193d6605292351eb2313a1a6cff320420d348184f5d8b0617b26fac2d11eb937ce8b3918b05a63f3258ac9310af529be0258a6e883737cc20d4a6f85aa48423acc5e900b229ba2f5c7530eb217aa2dccb150a5214b47f0441b9bea16e40a58fec82af106c0ab90eb029e054c80645238a46466c13491808a4709b413b915688f311e42914f65814a31a461b87ff188d396672c90569b83370480c832320613d7616a8fb29eaf3d5c8d34f5986ba3212587c30d161d3d5e8218327227d138e79f85571ede138c52982372b013d562058a869e7b16142d94f27a2a63ee24fac08113e917060a88ff48b7b16f42e042ab84561bcc1554efd861a0d645c64ef58efe418a774c35d235508b61168bd89dcb1bec3964ecf94b2114a766c42721c13a3633c871515e10d5612883ff0e2219e418687a11d1a256c43d88a90b960d5247ac7a911e90f9e1f3871528413a3638c83ff061a5074bcd4e6b8dee49fa5d2c6f51749397626a8289129508b61ee822c9c5b1e8448841f59bce07d2707c7610b6937de0ae950a9b630b64a214dafb06a25b26d6c2372c65368617297be89d30fe42744d9394b24e9a6c2c30b260d02ce38680b28b3713542cd446588ca285a6c0c40b2c0534be20492c2996b1e3cbad4cb388164b6264fc57f0f361914245931d1b5a245498687bd13192e363d4825107ce4c3c16b46cb8d96186a5aac77d0a3d2cfe0519724961f0d744cb435b89160d6a365c7db0d952c163de87bf236128a63f384370f3128962bf89588acb1d7c2b249e5862230da4efc77d0ef631824d4c8191981205e6bd8c2506c21f9a3a2d06d102e41e2351c6a30e89146636b851892e31ea41888e948d471a8cb9c974692230fe47da896689d313a4bf0490d965a48945c644e9a44a13a2483c29506360892438d1b521560d2c8be47378e42406c36b92370e6d1b5e36b86df0e59215e71691e4906b1e4c512927a8ed71d643b087ca8e8b309ca778d0e8e634944bf54467ad8a49dc233469dab6652ea2e3d2332fb116e66f98df520190e1622283848af31d5c3b59703000915de876900f064e432a2b2c7570eda1dac614423d83ba08f4706450b8eda60541a143fb80de28a21f2c09f1cb90bd610d958a83471cac3948d3e815b02b458241638eba49e4ae640dd8ade1c84b069580816f46547e982d322e102d60de8d7e815b2c3c1d283b1167902a66fc8f7480f70f94af580b500f605fc2e3409394a24fcc01a407b816a02a4049841902e602dc8f6911b241e055403d80dd09de058c0c996b51eca42f4071820710de2804b1680ad1fd20a6c1518565233a06dc67691fe82c747b40b981b101721594ad6816280f704a488d817300f606c206ed20f223605540bd8173083203740c996b51eca42f4071820710de21c45008e5f16aa482cb5a8f65223647b409885651fca4264a74919d1f7e3b3c15195b9240d0376907911b02aa03720b1ccc71bba068a06ec1b1223647b40b984192b5a3fa406e820710e622740b18565003a3774663416388320a6c1638301251646748c182d305e901ee828920f02aa47b420c95ad1fd2037403d8207064a21bc8e488532a4a58d485e40b7816e04a40b1433398ae31744ff8c6285f73c9c6fb8efc82c702a404980b502fe05cc05b81932d6a058c17d83330a36537437f90a10e610cce0548093016a05fc0b980b703265ad40b182fb0af215dc1998b69212a2a0c052433382c602d40b980b72d6a024c0bd80a902fe064c17d96e501ae3e4428585770af21bfc0bb812514aa2a0c52c80a50666148482584d107f65532285d7651b050fee1ee97410f2e200c4bf92bb0fde357ca9f8d6886671bfc3f19671274e1eda17dc4192f46396c34e82fb06660ec48f490f71eaa428c7c8815501c606dc10391d710e657b47118ced11ee)) (q (ReplayFast.packedGroup 6 0x27604e86ea951b361c57c4a8586025b4253fd7cd0fe929a61b387c121dd165619f8594949f110c224839a8007000c74f4a3b8006434a516c0032095286e00190828a2b000c28a4a138006431a503c00320e9280e0018df68347000c0d149ef80064202158c0030561025600180948157000c05542bd80060af2159c003056527a60018d9a877f000c1df448d8006123215cc003057127160018a069067000c41949bb800660ca4b4c003289125260018ac6926f000c962491f800634fa47fc00324c5220e00192d290d7000cb38483b8006430a3fdc0032c991fde00189c4822f000c08b47f5800655023e7c00328cd1dc600195088d67000c359476d800635ba3b2c00312d1042e001810a8bab000c2ea475f800649aa3abc00324e11bae00186ea8e63000c3b8469780061f8c3c28a310d2e0574c1946e587fa322a371c0c3051a27a236dc45d092117fe8fd90ab097e17fc9af96348ab3000c39086d90dd21562369c6d90dc21cb2342c47b04851a0e3b18aea8ab3434c2ac4681876e4fc2032c74f00c919fe0dd908a8c6f000c3ef8e668bf70a341448b068be31dd41d4851e830755340c145cd9b5e507a137c26904de448a2cacd390caa2d322bcd00f160a47f22b2d03f208e47aa289c30d066d142e61f8af90e322c6a27ccaf919c5124e3be877b18a10f4e783905f09f241721dcc2192d4902a60548f6886cf0d9c7cc81bd03723e121b3d3ef22310bd664c8c5b06ba353a160ce6f20210ad63ad8a2c855b10045f2420d826e083212bc4c10ad907f6398855682c75b940b140dd81ba1cd20fdc9b103f501de186807683575f0c4a440138c7a004a0c4c5391f4d04c63808a02824f0ee409840c98f0a20ea05dc2ad05e902c6266859481431ea42f8407787fe24da036c7a910d501963d288fe80930fcc4dd4013863229a2008c0eb040d001e0508e72800b12d42fd40038006004c0c58a1280071a04003805700b2000cc388acc8007001c036867f0d02438c00380591dba0154008806f00ae012402980750026001401f846d0dc63bb470d8dd700ca051c0da80030a4a573c0649622800701b402a8e1b00a6375c0da814700ae39a40098eed00b23b740088071009201cc002803f123e36cc06492f7000610641a583831d1d00267cd8822800f004c002846d000e02c40048a4e800f02ec0038013142604a45678e1d15a656ec03b40bb8d0a1a0c00980071426048401a8129159e06a40578ad300ef1a1433f82470eae004c36987fb0ad202ecafb4007802600142368a13000e559476c400780da15940098a13307e10bc26781651dda1a143418121025200d4046807703120204c03800714b20b041e94007802619fc3428127048e567c14d9575000d049e009800508da049a0c4c013000a11b433f8685048a27b4093d539031101de00986d30eae06a405787fb0eca3aaa032c05300b23694009800508da3b6c7718dd709ee1f3c54a40138c7e004c036807100ea2f74306863d00da01bc03a983f0af64d447da4013832e1b4c3ab819d0fea0674009968115a601b43af86db0eda20240938065056a49ecadf80a51026319a032c6db0ebe2024036809b08860c040fe850b0ad1018e98c809a8027064400980630b46509a031c0132d020ad40328419307e018c76e8b430d021a140ce956700ee066c5468de306cd0196009806d00ca168ca0b406580265a0415a876d068260fc0318b43000a00fc3698757033a2b4c3fa819b1d7a2a344b580651bc6390475985cd1cfd004e3af968103561b6c221880b307e10ac30e80130ce2095c0ae8a7e83575a04c1f8101033a124cacf81ab1d7a5b62249d681307e15e4215c101099e2a4a1e9d35101350d9e002803f00ca4d4a0fec6db0ebe20240938eaf10023a4a036c06d031607f450942c987520f4a0fec19100d90626372867f0da60b24b868bc48177001472086891d6501de03b827904da395203bce8f04d639a2036c75f0eae1f2c2b2816b307e01b4b4082850202567c26787570ebe387436987f50db601dc20c84432f6e202c3b686e507360014236867f267e36645f191cc80ef567c14281931d7a0c22036ce1d2d021db433f868500da0d0c5c081b10c7a5a043428e1d00da1a04aa8837106420a142b2816b000a11b43af86db0dc61d5cc1f84cf020201dc56d9807008a24d42af80112ba2190c05d8a3b151229f44f798710fee094409781fd1bbd02ee36987570fea18d433f868111062b34219987080db284cb4095a7050a15940b58e1d000a00fc23686e30dca1db43698e2700da551449a84931dba02ecc1f84cf0a2661b4afe80452bf62a349c180112db2110c1cd86371bb238540c440bbad0201b4ad38e1d01723af2036ce272d02569c142856502d63874002803f08da1d7c36d86e30d021a0c3ab806d2ba21824b62842b09263b7405d8a8d307e0194080986d300e01149c1855f2db2110c31a8d430366376497b40bb81f202ea036c6db2f6e1594b40828502d63874ad38ebd01f224d436992491c4e1d5c3fa875f0cfe1a04304806d1c962a145448a1b06ce3aca713d681050a1b6c36984191c4e547c3964e27ad023874ad3819b1d7937660a681471bb138760ca819d142538560d992f69bc705340a98de291072acc56b8ac9157a220c54c4b43af0e2d0a6ccc56906e2385466045658aca) (q (ReplayFast.packedGroup 6 0x4a44a0c8d4a85c70b8c17096451ad25914170800705be0f746af83110f5204bc324857f28ba22a447d8351139e02942bf86490f7626b4612433b86a21eec2e742e385c20b7c003843f05c6190c32e866106750f3e0978a94867718cc6128d4b0dc6357a171cced087e4a9c3a992c10ec6101c1808443088e0ceca2282e2867710241e742e38ad23e42170c2e308120b8419d863505c50f3e31a833bac7a48ba170c2e3087e102422382e119564a547c887ef0c6a331a170c33b05c60b7c0038443087e1024203844707ba197433092950c860b9418082e10e0a365462b911d17bd0b863f283a707520b8445a86e317110cee38f8409088e10fc22189b505c60f3c94a84070fbe5cb40d58301060e1c1c40280958c6a1614a228129039a122419d8a650362145c04a4771a42a1f6c1d487ed176e2eec5bc943b17a11c1e9538f910ec61fbc93d8197198d0f3eb9887630ec249ec0cb96a887871ea471e42e38fca102420387df0e3e0b8c00382df07ba503445f88ab0622110c21f8447014a1e7467683c31f820d440da90e48787101c20480a50e3e0b7c003843f088e1f7c17287bf0f820d741e18f91100a171c1e78c5a8787575c8f542e38602110c21f8569288a1d8c2e342e1874e0ea45b642df85c20b7c171800708120b941ee8301194202945988be917261dd414683a90dee25541e188c12622325c4478979055226ac05186270c525b9464845fb8ee24b6a170c9b505c10b7e16f968505be110c2048d972e9a4f4c94a8ca916622fa40528c9d192e2c8c3298fc90f8217ea34dd2a70c731d8ca2242df8602102433082e3000e0b941ee8b3117d22e4c64b8b230e360b7c449922312a917ee29280c309164a547f38eb71fc5171e18087930252010437d896885c710fc9428cac800f101c63e89b5000e0b8622180bd8f5629d2003c443087e10242038447000e02f467185c70d524f4c12597d90a720f94015802f1cea00bc9e986430f621c7c17083010fbe050417186610ff617ec5cf8cd918963374666877d168517ee3f285fa85c71f9417185fb988e15a41ae870485c72fcc5cf8cd919a6312c144871b01860c3417145c7880e102459b40bd8cf20c040038443087e1024203844705ca0f7459b80bd26a25d345f88b9d19a2336c14486f7137102f63d380a517e22e7405e8cd48a93331c3f78f9087cb09f45ad40bd8512094438a812f1916225445592a506a61efc3504007936a1024203800719ce1c7c3ef86fd0c7202aa003c407081202f46718301000e101c67343cfa676171c3544007a7a6600431c83e52d161c1c2a4800685c34a542a786a6817b101c5f8869b24aa10fc2048407088e09442fd8cef1676491467580bd06021e341708b9f263e312c11590c085c333ac180878d173e4c7c625822b20d206d47d040bd85ca0f7405e83cf05c117ee38a8251088610fc2048407088e278c59e924516725a5c49d882d19160c042fd49e38d364954221844707ba33b412882e514561efc4f14a2ba1a23ec40da907293c709444f149b5880e26d453349e385c243540da907c936b110c21f8407088e0f7469c8a4d0e46278c51583a7075226d405282e506020a344ea8a3304a21c5464588950f7e5be2515cd3f14564a145064d3fa50a2bca515c28d0622350a4f1c3110e461e044f18af3141a094438a828d1a7d278e1d383a9145626d64f18a85136928ae1d48311051a28ac6a1c2510e2a34fe645889324464b82515c72314562a144ea4d398e460b94526902713f929d653a93b914b1349651c80fd2f3d14b629680b499871f547354c9987621e2a645c45508b60f749d54c838ee2050262dcc63186e1e645ef493987565a7449c878a8d771e9435d4afda47a0f8c57e8daa98a35a1405249e586161cc43f18ba313ca311a3a2c7db25311b76165865f84520292165d3190e8a1b74333865f0cd235346c18d6b18d20c3c1d38ddb041631446be871d2faa2bec6bb86ef05962f341458cc285970f4418090a508b60b2c05c957298a31ee41058d8318a22f341e8830108b611d41ab87e7195d3146389867909b21bdc74d4703a5aa553cb1946dd8f7219a43a2809b195e0c446c186671a9a197c6b584d915be1c0c1c3820b079a2f8c23a828d0e361b7462882c9179a54ccbb04c518f26160c32f86690c4e49849fe81710026175236ec6dd179a0ea437b8d912b351b7636e97b68e8b19a479b47038cd20e1c3ba90650eee1de4334870326f23182381c777070e41ac3819453070e1d121e4c3c92a5923aeb608a64914f1004947942c813b4f7c04e80d690f71ebc3c285830e611aee24586790fb615fc26c895b10f6229c4758db10d750f1e14687a504a20f1a61fc74b15e12d6e9458b5a913f05840ad8f6e8ecf1d543b385b28953227cb0c84a897f705e4b3684ab852612aa287c50f0a0e1baa007c0e10a56003a5d2c6f717492d4e36b923696970a348a245958c924d0c9d289ce85d71c84175433f96a616545a9833f0c8e193c5a54bdd85220f140cd975697031e4cb534b4d8e021d7a5a1c3b127152c6e33b877f00d92c1e52992f300692c16125937d1ad92bae18a982895a71bd43778d248d07320c5fd825b1a010cc6c1486830e020a441e29829056a0cc49234acf851213c2093c19b024d20e633c8838958f0f049f846d187a21b4254ac79d28e1) (ReplayFast.packedGroup 6 0x5fc5ae857f04862c940f98b4107560d6418687d907922d9c3be85c72a361dcc5b045c796ce396c4cb85c68b431e143dc8243164a2c2c59881f316820d64186817b02fe05dc3f189a710f62f2418d8093079216845b38e5b132e2d82049c63d012507ce1218b2516162cc40f9878116ce0ec41218b250f022d9c3be817f16ba1f640bd89a70d7e173c5b086330a3e2d1431e865916ae15fc47a979512262d945a746598f721f8c43d8bc914a918ce32186971961173e3c08b6716ba546c7628b4519622d520f9c3bb16162cc41218b2502f605fc0bb89a7014a0ef40f98b610b420a542e745a18f1e00d423d975a83e72d9c37b83b106ba0c345ae81f3132e229472d85a1162d1726c16904884875bcc12185c924324f74b0b45c9934e090c41e8a0f2de62bac3d5904884870f0418a81290686609c703817b02ee269c2e482430472294401a847b22aa603ca0d424396165bcc5b385c916820ebc1e0831502520d0c703817f16ba1f8c5b082430ef6086c824881510662da4b4286430cde147c3fd8b448b935bcc1e0831502520d0c703817b02ee269c90c85c90486086c2e7c5052c2d172637d8239006a11eca1b45c796c216be5a087e5134e412440a869316d116b634c8b568b4319dc1449373111e237c90f82ab169e11b459f4597af2a5cf22c9c31924f515b63a98db68acf0a9442643fb83be0fea2abc7212ae5146e36b98588a2f013c9cf450fac8e1962276c5970e61138e0ae9614895b0554261962288c713ec2b3971102350cc6a6c963085fb14fc3ae42cd877e1becb3c421d8e0228b2064c17302f605fc180821d0ff205dc1e282cd28da55343b18131006a3c9c17e8a8701923ffc305833125c50bf6406809a859b05cc18083c502ee01743fc821d02fe05ec16682fd0e02287c925875e85ff16842c9863685fb1c040b98301078a05dc02e87f9043a05fc0bd82cd0fc60a444a48415072e426428b846305fa4b6c1808f0d2d0a42643fc82fe88c7118c271968b24a9118e0ee878f1b590bf60b98301082a0874c0485b50ec24a9a166c7010602287c3af841505fa285c231803308d20b3425685b10b6a39ec92444ad86021054b42851721323c3496d82ff9eb243bc82442cd85fa1c0431b866f0f1e091492485b10c0218147ff421d82e604943fc8301043a0b343808fff0c122e0c04d42cd85fa27b210ec12502ee04e418081930316065c0bd817f024a1fe402e8177078a08742e793b305fe1c7c380875f059a161c27684798ae61b5a166c18b27c60a4438082cd2516022438f875f19da1f8c23c89490ae62eac25685ad03ba18dc2ab44ad8b5e1e147ac80a520a612b47a2868b14864242256ccf3103234c223cc463142e00cc74042ff86020f140bf8197031605dc0bd9829043b1d8c3b7831b072e369c01a84610bda5d8c03d405d85220f143f180b902fe4b444a7828108f20874aa68173095a24dc31e805d05fe101c2238673036204946bc808b1e4601ec2f58c2880bb18f425683c50522253c968828101721f8c02e850f0b8e16c4092861280bb18f41e2817325a202e428d847d00ba13cc319405d817218f428d847900560a441e2817302ee1c342568757126e4b443f190992a9a253c10e817f09de0a6c02e867309be20142dd887b10d61acc7ac8d5d13a64c5c0a1856d211a47048d290372bde232cb1a456d8ada424478790891efa58c442195ee8adb15b47e290391e9203846dc456d897e17e4482890910a623dcb1a856d1c5e3c0202ec0b90c7a146c23e84ef0c66062c4e98f0d262e53847b785c9306e1d747ac805c8c6706c42e7c1251ffd01768e18f4d1f9201748de45c98c8618f40928d5d1e1a227ca708809067d171e31e8f2313da05944e08d5c8a2f5a141be44ad8dbe12b431e93d0895b1ca4968447981720f1414894a915364aac968817702f600d43948478891318f452e896085c3092c12892c71b150b7e12882e905125ae216ec713145d0ade33b877b009102f607c82b6815b3e2478a90b300ba42da04ac04b01c600e4b114037985a2c5a003c2e105be001c21f8409080e00dc04a830127a60b949428516812b00dc221843f0d3500de20484070fbe201c40280ad006e5d342e34037887e110c0568805136a0c1c1808807006e102420384470fbe025433740ad887e4a144da84430602201c01b82e105be001c2048407088e0b9405680bd09120b9418082dd0d5214e4001866e85bb4a1405687df2e9a1224bea8d93024a02ac7f640bd880e0c041708409087e4a140568805136a110c53a803705be001c22382e507ba1bec16e8799017a12b424497d514b204947f644ad8bc65a2c5b140bd800e0b8420482df07ba101c221843f245e0c0437d80bd05bb2c745818b11284a2c6205ec311015a4024460929105ca0a343cc80bd04960b7438d8b4e817b1aa405e83110fb62d645b58b0d164e1ea41ae87792a3a0e948448e7d234622fc2e48e94817b1aa41729277095a59d475b802d170e619c05696dd1612308c3cc88570f7a2daa01bc3dd0812110c4da800705be0b8405e843f06024a141728311014a2d9c58b8b0b0eea0ea437b82c9006e189c0518ecb2dca396a28bc0ad09132c5c3cc8b6285c326d422180bd05c10d46180856885c719bcb4242e1ac8a0b841ee800705be0b8c61282e526a20a3418894511182)))) (q (q (ReplayFast.packedGroup 6 0x1844b4287230d361964038805700a6015403986e307f62b3454089fd0dfa299c20580c9149a030c1288f8f087210cc5158fb307820dea37ec3a314522932371c71f1dca1c8c3ea89b5080e10248528733122e1bfc35946bb8cee1d12359cacd13fa299c526803715320a34a1d46118d361f5432c83dd00b218444ed8adf102a2a04566879f13fa60bc4e686f705121acc5338a4d04a220a47c646b382e60324a458a4c8d3f1f947da469ba6322b5a32cc659154d0dfe02980592fd6134492f8721154229ec33c871115f242944bf89f106fe270a345c6f50d1629b455a90a515f227dc4e489830d2f0a24746468ba6861e84415898510062be438c8a048cb3014c02c81fc84b7245498689fd04b6293231fc0a510322a02319c7fd0c234c647da45f799c628dc12889ea802b160c00a45ef8bee4d4a2e4c05900ae2ac457b8725286116e633992c70ce11546a7093f70b62179c3c781dc85bf16e494e41e78c2223b4bca866b2d0a009c93e85eb0e4e2024407876307ba05d40f380a505be20646608d0917fa15441ce8357288a427216fc39d05be331468b8c010aa20d5ca228c5285bf30941b082de8aa3368451942df95ae42746738d7b15960c444c98d7483cf02940f38d0d102e339a0f3c0a503ce4c444bc8775103233cc728942a83cf02940f3824390322ff20f3d3a11351009ebca802680633e2c93b863d1ba1009e98c85c9004e20642f58031004e079c33593d306c2090c6bd87991849090e1d183a116f628cc5e941e783ce172440c802683cf23b40138ccf17421be42f5866b2d0a23b467783610f3a1c9c9e9880f19c60f745fa871505be1d240ba896f09aa337a013d27d0486079c01388ed1989009e93e81e7006219ac39380270bde32f2013c02724fa17ac33587271b022e6465f8bef0df21f6426a828927a6203c67183dd1295009e0c29351004d079e0ba8632804f13943358727004e4f4c40781e71e8e1542319d319048600c467c8d05118a30043ed8bb105161be426a866b0bd6252c9e98d16848700c412185eb0cd649f49e98bfd17523ccc684424391da49f466040318cd6580c01882430cd65a1479c42438062184412182e91849090e12180310c2223b433596850bd62e845bd8bd706c21f9c9e98bd2848710c4018c6110cd634bc686866b1a5e23b40188cc10cd634bc709403187ba1844476866b2d0a34bc2f5803118022ffc5f78bf916e62e943ba831105164c1c3138ecb1e5900c63358d970c2223b43358d2f0bd6090c2e480311a19090e4ba896d247a4e846628cbd173232fc5d2828927a63a3467140318cd634bc5d287751c321fc2013c027005a00c401982990485184633592a70ea61bf431f87f28bf712842e345eba63232b493e85c90b9f206464245c98cd631422e3c793152e1cc22d7cec3301d16b638f88fe89d71c64275416782ce0dea2d0c07b031631b2285c28d0d750eae5bf83a918710c4e18887a312190b8e2f485eb0b065f9c9e140f781ee084a121c7dd0dfa25220f9c5fb0bc2502a01bd31916ce00dc1218b6105c62c940f985ae85c7090c5b086fb01922cdc01b8b69162e0fe438c828d16ce0e9c4e888c12622585c948930d130e3b149d68b3116ae142c1898b628487032459b803716d22c5c1fc8719051a2d9c3ed86770dde1dec40a8b4103e62c941d3801b13a2189c460892b1662134414687a30f1224442be86110c8618945ae41f396d2032459b89a702520f3459884170ffe02944a983710c12182c767403796ce2cc401b8b2503e62d8412189a70d2602943ba80c9166e2b2c5858311162e0fc416493691cb5090e4d38693014a2b2c09487930c6a1614a888bd51ed620645a083cd2c7a52ec6f841f3806e2c945b386770dde07cc1218635025216143c98bd5168a3b2c5a784d301922cdc598831105c61c0458583a91d361c6c58b42e38e3e5942121c1f3168a2d9c598871f01922cdc12183a307522d04bdb8b0a84872d740648b371b8e25b491e824283e700dc592879316621c7c3ef8b6701921bfc0f983ab05c62d5c3d989688757032459b83a307522d04b788b0a85c719dc0648b370fb61ea4188877b16ba15fc3a8931104874e8458b41f38c7a00dc59281290f26032438f87df134e161447f8bd502fa2fec00987310f563b245609048806f2cc45b380c9166e07cc4d3803716c21e3c34980a506ba2c5c1ca82272c6500de59880370c6a16145b381f30efa032459b83a706221c7c12197b716165474a1290610f0a0292121c0c90d9e412201bcb6701922cdc18881f30756090c72d80368487090c5a080c9166e0b8c450923d2ad22c5a171c0c9166e2d9c18882430b5e2d8431e8b4106b21df41d3832d0f160464585971f20921a6417143ab8efa032459b83a7134e1b0437a86f70dde0e245a28b0b16c222fc31e88a30d3d090e5b381f30efa032459b83a70622269c58b93a1117e228c12186f50dee1bbc5a28b0b16c218f434f424396ce0e9c58b93a1117e22ac460930d06221c7c6168e5b0486001cc094243950e4c6c052944f16c507ce0648b3707e22c5a064c243164a07cc3fc8b6702fe269c02e8e5b05220f145ae80c90e025d5c50a819303360eac5a0850516622da458b83ff2c2e28f42d643ab875a43d421d919283e707cc1d585c887931b24a9f43ab96162cc42d08b570f52) (q (ReplayFast.packedGroup 6 0x1c1e2fe95148dfb1c7c5a646e382be15622fdc3a51221005600a85fa8b8f00542e345a1802a1682361c01514e9017600a805c812700540494489802a1222359c01517f512ae00a84aa8d6300545834183802a060a215c01508551a7e00a90b48d3700548504693802a3a22345c015212918fe00a97a88c670054361407b802a01ea309c0150c25184600a89608157005405545f7802a3ffa2e8c0151da9165600a8e348b1f0054742458d802a3842059c015016504c600a8130830f00540c34559802a27b20e6c0150399153600a86928a6f00544a44527802a2afa28bc015153913d600a8a9689cb005454944dd802a2a2a237c015150510e600a8a7687ff005453943fb802a1632009c01500250d6e00a8a5c863f005452d4313802a2702178c01512bd0b5e00a8a5884f70054529425b802a1372064c01514a1030600a9282806b005401a408b802a022a03ac015148d01ce0398e61209901ce72c905a80e310bc237401f87820c543ef8059003e1ecc3e740598e3e604a00fc3150f261bfc038840b00e61eacb42801f0fee137c795862100b101ce03880150e3e001c18a8abf002a1bfcb6f96cb067a0a04309872c80e34b0c0b9817f2f2a19ba02cc7df0f565a149be866f112e163c4f7405789aa348202ac1b91f2d009638f86ea802b01c4012805900e600543fe805700aa2acc5668abd0c8e293403a8a6702e600dc338812f20f609444fe4075949a01cc559801500e23a6455e4071949a00540398ab302ea00dc32a817f00ea299a012c02500e101d618989fc80e700543fe80250df901c600a87fd1f690096b22802480b301644ed4053a57654fa012ca81002a009440a8ad6804b005427a8b32804318a4bde401580422b7c2f98015004a01bc02940158f660052029c723159a4c6456b80c91566014c92f81e7153200dc12d983c80df17cc3de82f10149014e3918acd0f4a158403780750af62a9c26c864507fe0d6a012c7230be60324037807526321c7c039857b157a26fc0bf88ff2a220a1c5668ad7154e2acc5338a23061e0e9c1c788c1261a0ffc4c6402180422b7c01293190e4603242b0806f00b2014c03a898f159a2af456b89c7137e05d43f7857b154e2acc01b84ef02fe4da4389848b0f4a194c3158a67159210e448e87ab150e1d941ee830b0716230445f88ef261a23f429b82d7131a174406086b1025a145a012c60f004a4c6477740258e462b3406485610e122b5c2a6827b24be2a9a010c07100422b7a011c1750cea4dda010d31900b2014c391802115e62b0c4e389bf02ea18d45578ab7135e122c7f080c31419008698c80c900de01d401080730af5008638f80c90c7a15bc9b48abd159226fc0ba817f26ee23fc3bd86ef0872299c14387ab150e00843b283dd07463612010c9bf0e46016402980550f562a1c3b2802107f62a9c56689a314fa122c7f090b1036a443a010ca87004600940108a27063d01ce6558abc80e3139456f80c900e24c6456b872309de01bc03a857b03ce4d4455980370b2a2932038ca9900e201bc039807526d24cfa272c0c909ca149c34d80c90ab215362fb854d156517de03780750c7e1c7c55993512c92001c2e4d8130af5156606485610bee1c8c553827b1599149e2b08059154a1c247da856f0a9a276c5668ab104f62ae2272cadf00b20324277806f00ea15ec98c84e513b615340f392bd0c862b5c55980372686244c47e89cf149913963438fb50e464d440f3843980e201d43068fb50e460154559803721c642ec0978a4c87ff1c8c9b490e305e31eac1784021950e008c0108025136a0a6418f83d11e610dfe105803681930324293869b06fe0ffc961843909ca19ac01b8a4d07fa27f2272ca4113e60fc45314439a5b21d8c38f873525861f7c02c946d0d6605cc1dd897d0ab229044f983fd13490ffe272817308720ffc201840113cd0ffe4cd83ff13411396533843907f20fd44f3437f8d36149c064837f0b92139455385f7a4be2a622e4c05900a6271c55344e5957a2a1cb24872309aa17dc272877515de282452b82510b9117de37a87230e6a0b943ea805900a60a1c37497eb155629044a589f289cb2a1cb2485c909ca27f22e4c05900ae015483b91771dd64d748bc44e58c521bd496186432c921c7c39184e527164d0c1ce8915105625f44bb85f713560a341d18e8d13aa429454444e5948a094455a437f8d36149c064837f08731a7c029805915625fac50884e5158a497c55286f50dd2134480d86430e421f544ed8ee50b9210e457687150ef6153455c87a5271615fc9a1839d122a244c4958e95051a0c2c1cd8a7886ff1a6c2938aa70e42406c3218633102a01644ed837f00a65fac272805913b615343458abc8a4f1a6c06485270c221b8c3f286fd8a9a3ed2371c6110dc658ac80a86e38c2214940378055006e05d4105866d2e89149e0648611202e1f947da861100b2276cc178acd13fa030c3ea805900a62b7c4e6865708062be437b82891faa3f5c4c185272de91846c338611150e59243918ab30fca3bbc0528acd193e2af2359c06f00e60c22308c723150e1cd417292c30e3e008401286630c7e4294526817f053200dc47f87d50a4a18443ba86b3139a299c3f597bc8c232bbc5388a090ee21e62064c69b0c22032439a80070c7d1966314924e887319dc33c8ae28193) (ReplayFast.packedGroup 6 0x4702804d00ce01ac02580c51cd9012e0008e05009a019c46b803f00d609940288ea7020637940b288cf11b219ec33c85591d46012c6e180f3126a3a74b02848f1d5a1494b2f404b80a23a9c0818de502ca234c42088cf11b200fc0838e9d009603e428e8da2820f19ec33c852b091d040e46b885b0002381403394e681970004702804d00ce06d40db8dc31d2233b473680e900d6031613b8eb080a3002471288d710b6000470280511bca0414b48409181c6020e0c98da280a3002471288d3123a2344482886f00ce065c0c98ea91b4613f407182070c5e20649ac404b91ae23540008e05009a019c33c8677099224d4132806b01da39b472584e505023ac472b8e7d042e38fa021c4bd1d61002646b885b000238140c596351bc900060e7800903ca3ab40f08dc300023a5c0218ea709763894033880f11a221bc22f404382be379c2dd85db0bbe3ab474e80011d2e12c433c86db119a248c00481b31c4a019c0f081e31b863a44298850e80130024aeb8ea68013000474b80670976203c46889050bf216ec91740018012000475193b72bae48bc73e8ea70b7612fc04880948013020c73680011d4603b403381b3039e07840f181e51c4a370c7488ead05aa108c5e780ca800312340008ea72bae000475380090b4e3792004c0091d3a020c73680e900023a9c03381b303fe21b446c815f0cf619e4ae58103027a53b40f085bb1d5a370c298849480130004753815f09963644a6f85df0086044c0888f1e8003020c73684cb039e000408380c52602057473e82751c4a03a4033804b1b86050474e8051001216fcb278eac8283012c6e184cb0002041c062809907b1012e0418e6d0996073c0008107018a4c040ae8e7d04ea389407480670096043c0a085bb00123a7423094cd1d5a06f401b40098cf619e425a8008820f00ec01c8de51b46056407d808a818b3ac426180831cda09dc0d98001039e389407484cb018a3a742308107026e022c07a8dc3009612b2083c0672c4e370c0259622818b01440d980e900ce19ec33c92f5104621cc46c84910b7616fc7698ead1bca07c4748842325ad00060418e6d039e38940838eb10366099407480670986000472b827f1cfa10d435a88dd2aa500060d980e900ce19f433c80011b8607b474882d10846095444382048003013c33e867905a6095444088851046212c00080c4820f02149804083820e020c7638ea68107020c0eb85f31cfa3ac43e88258820f020c0eb8e7d0996041c0c18ea6820f04040af86e31c9609941408eb11cae041c71f41d7850a1f0a0c1c5bb01220254070c4c31d61025603385f88123242c49286b51d61020e04a8e7d01c2075c04185bb1c4a3a8c75384bf01d63a9c71280670bf2397c4ee4083821e020c6e1804b1da6379401d80e11c4a3a8c0eb8ea701d6025473e8067028206cc535965b1d61020e0ec8da301c2389475181d71d4e12fc04880831d22043c09e8141010e0b3c74e84610eba12a40c18be283b3038475181d91b86078491741d99c4a3b4c6f2810f028206cc6bf85250a561d7474e41d781c2389404a8e7d1d461334758815f01d6019c33e867b04f213040eb8e3f0502022c6a480f91b86368c025803929f6023c3fc881d020604f20ebc279007a1fe476340e1812a39f433c867701c23a9c2668313100e3ac477982811cae38fc083940b1da607640eb8de51d22370c19382d90461041e01e86790cee041c3fc821711c1038607e815b012a39f47518067097e076c725808b1cae0994140804f1d6238fc35a803d128a249403584d701c2368c1338dc283b712fc0ad867b0cf213147588e9d0d6a24f446c84912cd616ec0ed8eac812b05741428095008a38342668e9d04da12360e78e2484db3a9c1428045095e3a8c075826d102e3792136cea301d60a1402284af0cf619e41368da3091a370c2959062891b56b4167cea71d4603ac0d981ef1d5a16fc6ce426d9d4605741368dc303c24eda136c52b29aa35fa04acea300ce19f433d80d901fa03cc07c8e251b86368c025808f0072123475384bf04da208c40e8103059e0252246c08f00ce21fca768eac84db01a407c8da301e6370c07e8e2501b20a140ae8ea304da395c40b8de50a5a3ab424693b308863a449469407263655345f1448d9b221e4c0f2848c902f35e476985bb03663672136c26d1d611f0e265810100891ad633c86770f8609e426186b4901f19ec33b8472901b0644754480784fa0c4a3fcc5df1d3a01440338107096e5892083c67b0cf216ec2ef8e9d096e1242033c7f91c4a051c702814d1bca041c0aa8ea700ce19ec33c86771da6537c2dd85a71d3a57a474b47f9839e1fe4702419f833e368a3fcc1450fe7062c6f247eda3ae425c0e18fcc8fbb378480547bb86962fa23d2c7a508020ff461347a597d2100c657474d87d6309a329c50111ca60f2032c337025e194c24580648e974f0c93a8f5c821b04346c647439fe60c8c7f7473b87ee136432698650e961cec3a1874d20cd1c9e3938936830306040c145458602151200bc0172b5d1e7e324953e8ee7320ca058d7929c11dc62c4831d0e611d5e11591428e93193c01b472382fa171a08bc1172ea51c262ba86328d8702c43e444a19352029221cc371079a04a422d92310ec61b0a057c2290cdd00b639284a0805300b401480af0871))) (q (ReplayFast.packedGroup 6 0x113408180fd01de1a0401b840107fa0ef4180830502222f8461783b116f90446a0192d90ec2083c0c88bd5011504361fe83f317e1040e0818107839e0b0a081d28924aa553498d8b13163d0386226844f088e025407082c281f30c04b3b40ef81de0fcc01b40ef97e20ff401b40d9839e113c22380d101de113406c928b020e044c3dc80f9083e40e207cc0d104fa0c4c0b48559099a132425780f91c923ae40818fef0e863fe47fd868908ba1ae449f887911a208cc23882a509ee3bfc0d3900082070d240819033206a0444086903c8227113c0898ff3014a1efc8024113889e111c06880ef02060dfa088c8012c0a14a42e588cd2e2904360ea8036820f17cc227844701a2038494580ef089a036429c820b006e0fcc0818ff31fde1c2c19182b50736311a081c349038207447b640f9a06e0d247fe40ef84fa11342278447083240c47fb81492516032c80c827101de0dac05288b7124e1f4418984cd095e413c63a86b881df1efc82740e1889a113c1f240d9a05e41041a48ff481a30d34068902306963fda068c349068e3fc2035ce6300d5032e6e08c58818b3d6c77d81c31e2502566bc859327d902460e281c71efd02363d4964a810702e41628ae72e32132c1ad407981721222035d17b1cc642a41a591b280cf1ebc50e400f8966003a02fd6572b0101461b697fb0679012e0b586330c19010e5a880a4807f17843e7401780661a12004c5830aa10006021804b007e389402f80091d4e032c6f28043009600fc71280ff00d6020c0008e05020a014402680670cfa19ec33c9635002e2144046808f11b2370c1ec809101a101ae0d9804b800238140658de5020a0024753808300f2217c0008e050196379442996348013032c021806b009603146e1809500123a5c286908680d7012c062806a8097010c0628dc300963a740008e050196379433d86790a4a151c75685cb092a238c432896503662cba062c04b1d3a02546d180011c0a032c6f2810500a2013433e867b011e207c46d80c50a4a0362062c67b0cfa000470280cb1bca0414028804d012a368c047881f10be212440e804b1d3a010c03380e101de2594ada8335090e10a41268e57251638fc06282711cda10ac73e40ef8086000470280510196379408280951b46013433d867d011e2084420803f1c4a387cafc40e18cf619f40008e05019637940828051009a02546d1808f103e236c0258e9d01b303bc758404b812a368c0008e050196379408280510086002474b804d0cfa19ec23085d71d5a012cb0485bb01b2370c04781c32681036606c80091d2e118404a8da30086175c756804b2c1216ec07a91cb09de03840d9936081b302546d1804300123a5c23085d71d5a012c6c880d901ca036c8e58e6d1b86141c9f587f481c3000470280670266094cc2e8e248097000470280cb1bca04140288043009a14942a18dc301b6023c0e1804a812b000470280cb1bca04140048e970086132c0338d910a2203ec07085bb1b3e155c29282cd0e02046c4288eb111b203bc74e81dd012a530a077c67b0cf212dc24740e1808603ec0048e970a22000470280cb1bca041426580671b2219ec33c8d9f0aae1494166811b1b9e214401f88d91c4a12540b4823d1d39032e0048e970b4e3a9c04180430326368c0c58e25007e038c0708d9c810716ec041409581f61444230875d0d22150429d82b3077d020e02180091d2e000470285c30b8a3ab417e8e9c80a300ec01c80831bc9010e75180511c4a03ac0008e05012a010cb038de48087002474b80430b4e3a9a04ac0431d4e002474b80950b3e3aa204ac09500a238940008e05036e3a446768e6d019601447128da31d4613ec07580670876004443988f704ae3ac2065c095013203bca7e8ea300a238940c98de50002381408280ca812b370c04a8de50002381408280511c4a370c0da8ea3019703acae5409580a238940008e05036a3a8c0338193032e368c754810d2c61024629284951d39014602f80431d4e002474b859f1d520004702818b1bca0414751806706620142035d85d1b8501460e88dc28087000470280431c4a014408287f280a3010c71280911d4612fc0008e05009a19f433d80510196370c04a890300d62072065cea3008638940c58de500ce0634c2e8da30a4a203407384bf08c5024601d8039033e3792028c0431c4a3a8c0288dc303223aa4033818b1bca0cc402f4051800238142e180511d5901ae047805f831a368a025c67d0cf63eaa021cea3097e000470280eb008637940258ead0b8606e402f404b807601ac6d1804b0002581c702405f800238144b2805f10c9012e0008e05036606d40658dc311c652ac025854f1d3901ae0008e05007601ac04881b51b86014402f409180023814082803b009a019c33e867b03fe21b442e881d12ca023c0288dc280d7019c43a80cb03fd017e033805e80873a8c25f80011c0a010c0da81b71b863a440cb8ced1d5239b40c98da3007213ec47c80ca80a3002474b80011c0a16ec2e295c91d39010e0218ea2809719ec33c85c50921010e07584bf008600dc0fb85f300123a5c0008e050b5636742dd85c500f63a74335875c808703ac25f80011c0a3ab42e18d9c807f000401f8e048013002433d8677008611ca01fc1b50372370cb308eac8013010c0048e2502063794048803f11ae) (q (ReplayFast.packedGroup 6 0x8943b2820526fa338c4458c4718fa33542898cd080af015c11886bf19b508c611e86bf0f02015c67387ab254e190c1298fad049a08c43d587930f95094e06c823108b61afc02b805904a60f34632425380b21afc02b82310f02339c2a68ccb0ef619dc63c82250f564a9c32187d10be6180c0508d20846308f435f878100ae339c02c8fad06ae0dc405782530ac2336c66487ab254e190c31482311b8e09544b6874f121e4cd2118c7ab254e190c2a68c4904621df49c58cd684ab1eac95386430c52153448b877b1b8e4e2c4ba88e70a0211b412a8231188509567c18997023257445cd425381b21cd2126c54d046233544ef938a80af015c11ec39d01b2116c05786bf0f0210646cc40af8e3e0364bdf4057815e015c1128059150e0f747d686bf0f0208c47828439188a5fd445f88ab1aa232840f18ce510c21e1a057c0af00ae089402c8fad0a9a1e0431482311a4257dc15b8c90815f02bc02b86bf0f023c2c11280591f5a15341188f0528d210e445f88c31056357c3cf857f09aa34d464a88f518a902be1128fad0f02307465293a1117e22ac1188d5503c62c1467240578f0208f46b4823d015e089402c87ab254e190c7d6824d28d2230c41586170462015a126cfad0f0208c460b423d844a01643d592a70c862a1c1ee823d046649348b7940d17cd08f60578059150e0f747d6854d15a608c464d8d5318260c443bd97c884671bd426a8658815f1e042a68a8707ba1eac953864300b2089411980af0e9e0c44126823d1b7a2faa126c0af0e7e1e042a68a8707ba1eac953864300b20894119938b087230d2057c22500b21eac9538643150e0f747d6854d01b21b5416d823d15a6093460d877b05924c1c5ba82870e02281c057424d85b60a34bfa9307117e1dec2108ca2847b1e0460e8ca5025e1eac9538643150e0f743c0828d2742078c04688bf04961ce49be83c31ad908ce1198c95181a30f4694423384662f9c5a58c8e846708cc6058c070ef60f0a119c12f051a078c8a2808d10c2349a118c7ab254e1994057405981b20162112cfad006d036606c8007150d08861dd814e842f4abc85c91b6840f089426e42058eb608820f6c7db12e1078e1fe83c6826702e409941db8ffa40ea0ecc553123d03863c780e080530f5401441d78a22155a0eac7e30ee1069e3b48a12833f010c786418380864c5a0acc52700b9053e229804308a902c62d280b08293037c53740a18fb202820a0c7d706a904ce31e861081b30c1c18280d902361f4208ec16f02ee105a08dc6090c16022a08ac1750cd90366183807501b21b4c36b84430892046caa6839b0eb61d8c3b781150f9227840bd803482370c1c03a84490452010c304807b032e0c1c03a86092c7208a422480430f0a03641bc8443060a0c043c084190b6a383408d807b1bce18d433697451b324eec088411b83fa43c428d40d9860e01d41bc844904520c14021855909960362088cf91006d03e60cb807a81b301ec45e81970f69025657c8d708087113c18280951b6a111c3c083010222010c226820f04160b5c06c87d10da613341cd915501de4c7c6538be9006e433c8e6409581f21134b22811b0a0a0a5c22380fd012a4eec38f92c32c925534107817f02ee0b5c33780350ae6125c349411b8086044a07cc44d250a010c1bf8be906020444226844f088e047407c81b306020444021844d088e4b0c33080ef290e2c8c8678fcc81f30c040888043089a111c08d8721041e0b5c2b98ee5014a31f46538c37219e5dc45c940ef81de03e208ec0a50ad25e441fb919f0f7e476208dc1b31e4e4b0cb9e80a50ad25e441fb91d68223010c226844f088e046c0c5811082371e34089863925b1044e6568951195d041e63e83a9172503be3f280ef07620e9c5c7410397260ec461b40f9972a31fc1d28c3881df0eac61840e188fe5d6a021c18b008503662ac87d08087082c021409583aa5002021c44d088e010caa6928900861134223844f01b203bc340809501f20384065828106024f2a070c447089a073c22782c301c2422c0828145070e10640c8811d00d621643f788c90769038607080a481f30254223844d0086073caa6844f0d0203bc06c839b28ae063429c9677058602940708f43211644cc2b3915e81c31efc089834b215902562278db5088e113c22680430f02073caa6868101de0e6ca2b85392cee0b0c065819100d61fbc6334043820603bc226844f088e02548cf804306024b643b1927b0ad1010e077844f088e0254226919f01f2038492a915f04a20c0402181110ad10386077844f088e025407e830501c2585c083948921160294097903b1ac1041e18280fd2faa083c04540e18fa2276c0b48934812b03e4077844d089e111c172809501c2046c18897f511824a44099810704964a2c95180cb0e3231a2099d31b24aa041a08dc0fd188e032c140928b0586459c0ad948904a2022cbea8ce2812b0d4407780d9089a113c223841907ca0254088811b0c7642b208dc325029e04141a5811322fe09e41b588b310a656da089c7bf22fd03e606c811b2c8a03e4089832517bd03e6077844d089e111c0708bdf01964a2c16193ed005e03e208dd64517e203bc2278447089a467c0898bdf074e3092089c44d089e111c93d876302224b6423a4111889a113c41a4103889a4a12077c447089e) (ReplayFast.packedGroup 6 0x4b04037803703aa086479082b91a0e1abc68442b99a3633dc6438baf17fe345468187d51cb90a5e29e8a1684331e4c3988587254e555c2be82e5254e190c38f879325821584397963b0dda1bec0948343044e086467b8baf1a222ffc68a8d03051219dc38a859a8433341c3bb82190d1a24a448789330c2a1a0a10cc7770d5e345c6808bad19ea140c151851e83ab1e4c9608e5080df05ac3f18793062a1cc40ea80fb0e3e048c0378587254e555c960817b1c0e04a40648219170208e43568ded052e0ba4052881918490a5e5e280a50d5e2f1a037c0fb0fc61e4c18a87310b0e4a9caab83150fc61e4c39883ff2426102c59780fb0356380c01f816b003e1c7c091806f170a0c840948343052e0b3415c8dff08362ba215cc2b90866436c25a90dc8573463425a9190852f0d0c16690290866401a037cb2f0f264b041328b8125160b34824852300de3c8211ac621254d03ee18a8793057203ea091c3150f262d3418f823506be5a9207dc297242605aca9782db02d60a5c90982df01fe15d4a97810101ea03ec091930102fe54cc16a42dfaa5e0b7c04dc16b01350b7e18a82fb05be014217dc123052e484c2029301007e022c26385730bd205fca994297824605cc9808295052e0fec374803f05f605fc0bb80351262022c2ba86730bd21184a0d42df83160b7c4e542fb862a381a16fc28324f50b6e202809a824754bc0b5812306de026a0b5c16b030b0dd4091c12327e105ae01f8373007e1e4ca30803f0f2605ac080808b0f92132c09487b482d705acb428613007e1e4c0c2837102e6545403d819b02ca0b6c19c82150b6a452400b84cb242603748658a1f2ca10b6e01f968500f60c540cb8342830b00fc3e8416b862a1e4c3f1816b011615cc16c86210e621eac0c2867482d715d408082d90c4205aa16cc66d14c22a1a0b5c3150f261f8c39887ab2292322433a403f862a1e4c3f184cf02e604a493d834302d610ac141808b0aea00fc91887c50e6245249098a1f082a4dec56885d514c100fe2678315025249ec0b583430506022c2ba80fb01fe2b6c21581730f261f8c30685d5007e0ae496082d582ca05fcb9e96171f22388417d82a31f7d0b3eb428414850b0a1457f42cd820254820ebc4cb03ad0b0e01b80a50586343c4b182250e3e05d498c8cfd19f6321467f8d0d0afe13643ec8775059a0b3c6608159003e102c5fe8ba9189e4c6c38d82890dee0c3441c8d08859f4c64686817519fe258c67e8c85044a33ec18882cf05a34da468342cf8eea1f643cd857f0cee1bbc4a689d917f90b360528d0d0eea05d467f86450afe39446798c9f263a607c37a8d09122a20ac98d897708162ff4250909d13b226ac33b8ba92846341a161d31929790ae62c189c4856f05f43d587650e3e1bfc009822285670acc3e087bd1e9d0ace7a487bf1ec50a060e381c51f0d09fe8ff81c31fb509f6b4d902084f3450489c8329235109de815902505a63dca138d0bd23060d2c8e4426b831a059212bc27504d6456a0dcc5a909d90416082825682cb0a44bab40a99ed237e47b381b9015103be37f84cd0a3102b62d180ad02ea09c418281650ab20c1c49a82d703fa02b4266830101b209b40708129263e03bc640866d05be28fc6a24271860e0594182855905ae1334138893503fa5ddc056830101b23c14136827701df102407742778252320433697a3297e05cc7af8b350ad234842748d1c84e35b3497740ad82ca0b5c1828559060e24d406c826d03fa02b433a800701df04a40ca9021029d02b618281650ab20c1c49a82d703fa1b5c13696b5032e5ddc26680d90086099c9ba833f2c2e331c0c98ed102263c8c07780ac804b1f7c012426d8c0a180416b4267800e4b0a12cc0d908b1095e46383b2844705e40bf8223000509562fb97be849b1094766423d87ea2a32118c7b70fed0896c1d87b103cd081e0238af504360ae4b3b42059242228ca3187bf0f1503be0978d20815f0354390876c80b3016406f962e80b33ee40728ef880af015c543844529c5015e02c8207181208c402c86bf00ae5d341038d21049a081411280d90f0208f41ce8f31015e03bc3f48311066e34da11ec225040a016402b974d040e34841268c9103c634b2118c05900ae5d341038d21049a08143d592a70cc208946028c8d0462078c68f4207849a081402b974d0f564a9c3308225040e08c469d8c0f1a8e078c64b4231840a1eac95380570cc21afc06c8781073a3cc405788b5074e0e945de42078d7e03643c084190462093411e82051f5a1afc02b974d0f564a9c330822500b21c7c2a68a870ffa036436a873522925efcbef964f0bfa04fc12a8fdd11d259d412b82610492134c103858504b1081e3ad820684b323a433b860f07ba10643dc87cb13ca0d5c21e881b1312246c31a85b72d8e0464316838b0ef6230445f88a3065a2f7c6618b8a84af164423542558f561e143b2888b0d85093602b974d0f564a9c33080590e3e0364b84937d0e6a131c252857b0066310211ec20500ae5d34112854d01b208f41268bc50e024e9c129cca71ab2307c0f18d70849b08f410287db00ae5d341128a8707ba153414586f9194e356460f943b025e02344308d70847b08142a680d90f020e7479880af178a0ea41d28c6a84630e7422d80af1b31081635f8bf100ae5d343d592a70cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x32140978ddd20f619246558cfe810b20143d887ab0f66501c1318261005600bc04080851d865c8c09e80cf14d101be3d5871f169a0a1c3d887b30f2a1f7c0528173006e130c40284e917fa10846428d0900ca1f543ba867919f61c9c10e8883117633cc67f80cf307a15fc3248479122622449c582eb189e0e7403744e990320f6c1fd812f06c20fa41d080650e2a09441d58353110622b4457841f261a24044e787bd0d410a1e3d587b30ec60a1c1df80a5177e137c273c81919f9137e203945689871d8ca3642878986101c14d87b10f661f7c1438d21077e32746ad8c1509ae0ff412881b30e3e54f41db86ff09be317437583b12ffa2672143c28709af05cc01b42878df2130c20387b10f661d8c1dd839b050e135c1df8c9d1ab6305469d87d52875135e3b184c3080e0eec0bf87b107365ff436c828703661be43d987df077e32746ad8c151aa21f5412883fd09aa18a48bd91671296066c1518e77147654f2261c7b319fa1eac79c87b3077d0ede20393d5076e026c7db82a51136053a12dc25b0a41130606c960c897b276c3d687850c0618246fe96090252156a25dc71d0df61e3cbad94c325165b84beb406584a21c5403244b7878212d6513812289670c34b8241d383a64f6a226c44d07b112c66798d33102a0eca0ffc17f091d04d61b8814e823f426cbdf406180c212c47e140619f2e324c77d815500c2047ca928f812c6a214c09a411f836605ccae581ff023e002c437832114022a441aa44b19f2e324c25a406189620e7408c85f30b7606c425980611f0112d61928e32896716ec7ec8f97276e06cc0cd8c931b3a12c62618fde80ab070c02a44ad8326158c2d844a98e3e001c39944a598d2204c1f2438b92c6018a1b9c5730e110db60cc86bc801f3f3484b91d3239e003c8e840a78746029a1afcb9307160dcc1af89ff06d9128698c878685c34c6417042f5a6320bd223ad31908e9125e98c961682274c640894495a6324192248d31912d5123e98c909c891b4c6459a4489a6325e420edd31903b5121e98c8e5088ff4c647824473a6325e8a238d319182111ae98c973e88c74c64afb445fa6322a8a22ed3191e15114e98c87d2889f4c6454f444da632297a223d3191d6910e698c8d74886b4c6469e4429a6322f5a211d3191a9d108698c8d0c883f4c646b4441ba6322b521fdd31919590f9698c8c6687b74c646bd43d9a632360a1e4d31917d50f1e98c8cba87874c6467343bfa632357a1ded31918550ed698c8d8e87674c6469843aba632352a1d0d31918490e3e98c8c2e87174c645ed4383a6320f6a1bad31916f50dce98c8bc086db4c645de436ba6322f2a1afd31917a50c76072935685f30c7401a41df8f4a00da0a5d1e123ce13ec7a941458296427c0a290428297052c2e0400f8b8a003a06dc1df292901a607688f7113a15ac03482f8814f4c645e583a11a19023e04780db107e029a13cc279168d003e007884f10c50d6e26c941f12ea25b46858cc2854b0edc09142a185420a9479d829f1e5d0a9615282a322590a8689d918b05423d421aad3190ad105760ae89ba86a33de47dd42cd8df2338c34b8bf0855f1be434b424d849a0aba156c2cd05590d1e339973d23fd0a9e1538bd8865f0d1c67842a784561bcc3bf828b074a0c3c46088bf26e6223c451921f15520a9c3c5832f097a09d44bd434d8cf21c44578434b84562484451905485b70b6c82b8f930382439a17ec7d905f90cfe38b833e86933d147a591ba868f54dc3b5433f851613643eb951d2e164c444bf8740866f0c343bc87d90f3a04bc2bf8a9511524aec1e4895a866b48fc1c7433187ee31da191c129283608542d843138172357217ec31107e615fcbc5879f0afe5e0a17dccb71be50b7e1e0818b05390b6e72181b50cfd0a7618a829c85ab0f541e6830881f3065407c42cd88061b92156c2ad18050ae69f693b508b50a1698f872e847f0fcc1e74235a63e54dc22d4231979a02945c987ff173908667e48f75064e3eba0fdcbf11baa309a0eac3a30465061e0cc839a8247026c39a80bb825202ea05ed3c300f502ee18a879324f60d0c05e8a4f06de1a7c05d40bd862a49ec142809b02461c7c05e83832dbe05ae380872c817b048c38f8315050a49ec0b592130f264dec3d58343017a06c417f87c882d75f341cc8a872d81048e18a834301365c3c90986e11dca02ea04dc03f2a5e01bc04d40518fc603d4057403f862a00fc2ba857300a203ec0c593f081f70dbc1b6808a80a30144045812906de49ea01fc315007e4f6c909954d029e2cacaa486d906de022c265943702520d0a01fc0fb00de05ac01f8123088a01ec0948e37042a506c118875d0d55048e07d806f007e4fc40c580f880df03ec18a806f080e612c282953d029e2cacaa487610dd20dbc0458573126206040c3866e80df05cc094831500de1c7c00f816b007e49ecc398123047e2d3447987b4824705ac037831524f65b04b6c8123100a4524909412382d601bc18a927b30e65b0459780fb0f621c7c00f803f0af6139c18a927b06860a0c0bb87b503f6005c11c803480df0c5400f803f0f261f8c398823507fe161c9538297004a1fd4865806f031606442d8406f81f61f8c3c983150e62161c0b5801f046a0ffc909840b03561c7c0918b2f254e555c14b963b004a1bec37687f507ba) (ReplayFast.packedGroup 6 0x82c1c540fd86ca03f403180fd074752ec02195b281fb1cd407e860909c90d9606d8a871d86082c9fa40db888a05a451a821302e6103c2228a3501b605a410989632d0a16ba152c1e5276d039621380e483d3039421381e901ca109486b41e9883a0392027c04f009a459c271909681cb03940f484332315029e0918419014e0f0a0f4c43b01cb436421890f280730394151803903d100fe01f82a500863edc9ea818b088a2b1a1a4d193086e46a218ec63505e606542d040f9831603e2181c7a912990b56354928b2cad0acea60898316590a5e14584c284ff1294052425584fe42a20e9cbcd1aee08b46744157902a20640d48123179a02940ab802702ea5a142a6896317722e4c16c8917178a2ddc5ce867706220d420d4c19f102a2f320cfc037024606a40cf81ad10322efc05286492d0a15343378bc50ef64e2cbca8bb4835b206432f41a99786055c0cfc17f0351055e0ba8bc282473ce412a81ad02ae0ebc1ce8419102a048c5e681d3033d09560d683ad04a909ce2b9883684ab205463441ef86064d120cfc26b09e6067c15a9828835b10cc0ab83ad035a06440f78a87081600dc2a6805f254e1c7c1ce8419024611ac02e8c3718aa2d34c1b822913ea49cca928c5d0a1223cc097819b07a507be38f839d0322048c23586090c1609520d6c157150e102c20c81ef035a097e0cf820daa2e1cd20d6c43108661fbc0ab839d0832048c0d690df13ea49cc27241ef82ae2a1c205854d00be1c7c1ce8419096a11ac02e8b4d03de06b44fa92732afe030447985b083df1c043c28d2483d320c418e8879128506be094879317aa61cc6f44157902a055c1d18ce8835b1fbc219842d21d9055e0ab81a988321b3c79c416d8252161c2c483b90191055e40c80a5150e07acb42408982ee1f7c080857b011229fc02f871f1016102c95385fd098e601c09c817f0cde0a5c23485ec82ab017cc254153808659fa071c489014900f601380d9014a106c183830503e20b542528449073a05b439084190a4a06cc39697950df64c7c01e820110e623dc0cc8157035a049404584af01c609b42d389350e6e2fdc321820d0692054c1b287bf04be4d4a071c2b30072038c2b581a926a6054c0aa91be83530d9489b82732389055e0f8819d01b20c14183816d03e210fc22481990e421cb437d9795004e0b5405284a5073a0b94274826d02ae190c0f4820d1e3613b41a44157804e0294390872d0df65e5428d81dd17c607ec24a823120d62e8c1448c6f09e900f6183830503e20b54390816d0e5a1bec98f9795004e036405284a502ea112421f8043007a06bc0d4857718e6123423983f908fd00f6021830502da07c4bca87210e5a1bec22480d9014a07bc264830705aa4c7c7268027083614940ab84df007a4cc220dc41b10262b7201ec03d1e31137e0738f291e39055e0f8830502da1b5c224819502ad07be88b87bf21d1055e183830501b21c84021814302ae38a4045826d16a607bc6e644c99c9e0774886420d981234846998c551c5a33220f8c30503e208340a740cb97c6032c7b2420d804e0364182816d03e20c1c39085250366083427b84df09922d4c0f481fc89ef021c1c0432d861e1de419688a1247a5fd41fc8d77179a267c6be44df804e0c8c26281fd03d2146a106c043083203ec272835517c63c920f8c3dd02da03643908027014a07ec11881f102523d94772906b2ee212220f8c0d9004e08c414484430e420b94772850082db0c1c06c8043004e0b942b7857309ee02940458175024a2ab426f844303f61254118820d0512140465a859f02da15940f883a9215e471a280c231014a1254626906b06aa3d941158ba309e9137e01383070ae6022c09284f70ade010c22a80fb09bd13de013830901b20294172839d05aa3d940fd849504622e8c14484f5044e08acb2b906a89eb1bdc3bc8a1909db0d7408944e997c615e226fc0d9014a010c5568627094a12243bc830f17c61254164823080fb01f466341ed8cee1dec0f644c387ea186494b447985a63e22236d0c920de06d47d443e78f1e1c0a085c5850b665444085817f2ab10c6618c831709ea11842c7401382fa004a1dbc42b1e7a4f3426580c086a7067c34e43378e2a0e9c3be830f0a150b161e282c485d711ac7788420850f1bdc4ca42618782048a049ced30b6601be5ea8dca80cb539470789e10095017e3b1805f09be101c14387ab0f661d4c052806507f61dd4a9e83b70c86040c1dd817f02ee05ecaa6814f1942383c9c580931921019614387630f66017c26b812f0f56029426f84070ec21d4c38f953d076e190c1dd817f02ee05ec1cd954d2f5a053c36c8e0f2fba408404991490e5a18fc2b085b508da019403783fd1812194c60c406fa15a1ef48534065883e0f941d083fd066d017e0b987ab014a0214032871f0f621ecc037925704c6098492a80332a9a604c761873500be06742b640858b9e0fea037c7ab00de02943d8808510320f6c12883a0810b1ec4bc48d0880df00dc3d580652586029414387b300de3214097808507fa2ff2042d0772bea54948bc87c122bd01be01b881907f60d8409783e922be549483b40658f56029403782870f621ecc3ca83dd100a102c01b808500ca20641b583db07f60e841b0812f04a20f9cb5b835280cb00dc5fe8c851a1209440328cfb006e)) (q (ReplayFast.packedGroup 6 0xe941ba4099800e0f62042c315067901fe1df8c5d07622efa035d4071ee1016e056814e8073016c01c83ef006d00e601c874d006d00e6543841900c64b6402f803880b705cc02d84190d45016e0358a8700731064052808510320f7c1e14011ab5a00449dd954d010201fc07a80f303d2059401b9397018e080c01c852f251a0ab405f88711eb646641518b908073031c04c816503d255341c3805b06f60c8490983150dc21ba40558555017e00e419c82c1055a3d6c8829199215605341518104807302fc19081e9068615740848b73176600d435884032bbe11845d38f5b233247d4855914b23e204b413784b90071031e02f95e680d310041fe8b7c8023080c29795ad272e2cbc84c852503d200dc05f8011021a0cc45f240119eb644148cc82a32156051c8cc91f5002201a443940bfa146475c0db90f68157026408781e12a9a1ac405540ad80ce1162055c13f00fe59ba02dc52f00b5025e105840501b2115a035c05f1965019e021843f0892096403383bb01d602b40358137089210fc02182e503a60c0418283cd022a11d41fb828d05ca0e74634896711824a44a0c8d4d012e06cc05f82411436196c05540bf88ea0fdc1ce80c721ce17748648f97017e033c82d819522021f746398532819f0a341fb8643025607241c640c7836602ac32d8a1b16e2031caee96b50276021c0cc819d0c4205f4b72829900664fea063c2db08da06546f0832718d102ae390839d01560db40ce80c72dca11ca055c1b30155025e0d987e11b8a37247158673036a382c2f1819d136611cc7604067815a06cc0358137089210fc02180f307a20f340ec815f0fc2019c33981d30a4a151c2a78475019e0fdc0158e2b1d7e3a0c75d9677012e391a0ecc3cd07a20eec075806b00860b9413b81d3022b1bec04940678eaa019c6e240eb822a03aa0e9c3bb01c5057e0ec9294815b03ac056811581b201ac09b8643073a02943cb83cd094a244423a40eb8776036403580e2815b0c0406c806b026e125c1dd8ce9007a1b7408a4093814a074c2524073877633a2035c06b006e01cc035843f0892592496c81550ea61d84056809301d6502c02190991bde1efc16d40eb824a06742d9409380e6055421f80ad0892024c2bc40ada19e03aa049c155087e59241e6806b060a0c0438f931b08920e742ac8ee5263e02b45f8809301d704345f440ad86021c7c18285591dca4c7cb24986702aa4c6c0568ce319921c54068cb9d0786311c5678ce0815b0fdc049d255042e0b5c26683050ab212bc09f80430832094c6c48c7b01d657cc84c8043015a1f72039c0d9014901ae0ce806a80df2f7c1f88c4680d70364c1c87610ea65cbc04981370c8610fc98d972f24fa198c021844902aa0f3403880d924aa60e43b0875303660b9420c839d032a16cc035806e80e332a465083fb186e327464b8be9066e31f2035c0a5263601ac03982a104021efc277986710de10bc038885301a2367cb1a825d1e1d01beb9780d930721d4c3b0806f0be610fc98d8043089249540aa871f026e198c93e81b30fbe190c1728419073a057c0358073040221bc15084ef0dfe20ec05680d1033239c2150c2a1094101be769806e854311fc3cc848c82bf32a46508c9d05ba325a09bc2670542057c1af8137027d074e0e987bf13ad057e17d815f06bf0a8421f804306020eec0f282f181b20294021803708ea122484c83f705e20bda17dc449087e09dc1dd8be30af20292178ccb11b2e35ca162cf65046202940708be302264c7c835835d2f410a861508307077606540ce858304da16c47b794e100121d9c09b966f0bce11dc23e86ff1362129c38e80aa854306549bb826d0c6a002213bc449087e010c12c4137887e099c22483d1077606740ba8195026e09dc01e8c8084ef3b1c5f191b523f6036438541e5807a604209bc1e5026e18042d8847d001104de09b82d684e3195c05288130755098e3cb87471026107a12bc1db0149093e0818219809e063c0a741699fa209dc1928fc722c60b4c8c3411b80021d12047c08f1601040e10583530416023c02b841681b709e48c990451c2e46a2047c441041608440c58043009e1a04203808b01b64a2c0c68169058a0e8c081802b019e10643dc811b04ca023c8c4902d11724652047c2652516157420c928b011e2e2a081d28d04c63b0c3d68f7081b7036c10895ec81b7082c220840701165224021804f02d2036c05b91ab22e21eec85140db809e062c220820b2912101c04581690832010c08f835304d61a040c6819126fa5f7c3c284671e7e036c07ec10307f5036e9be82710fde0e8407e80da811f08640478d1882d3082c2038f34823f46248169085232a456c12b8325108d03f613887ef006e0d7c09782a325ca10d206dc47920f5022e0bf8cb0809f05a406d80fd01fe133c215808b1492099408f824f0f8e1f141bb86330542062c36a8a8726fa0bc40c6818f02e6280c351849118e2476482090971ea2462c0278811239d0bc607e842b229203fc0b484cf01160a0cabf81a52eb10a86114824f823e03f426783652975047e07e80ff02d2133c0458283149210ac06d9515089601d4a5d96490226125c08f847507fa0bc4127818d05420daa178cb2f05f5093e23a87ef2776064412740fd82d203f40c1873481fb03f41d6860705e21cd21d6c0fd06cb) (q (ReplayFast.packedGroup 6 0x1e4c9fe80130ba901be003845a80cf1ebc3c14061800e3cc2029c3570be62b92022c3cd026900f6913823701663daa01ac7db0afe0cd2015c655245a590c43386c500a5007600e80931fa606ec8eb401da1e63e540e390f6801f1eac3d98ec28007019c0158003060a0c1c0038043007a199c0078035010e4c02007c003005600f4333801d04da003c00396490602036418380450ae6126c3738f5d0ec60e6c81082c4808b00dc06c80a5000e00acb24801d0602010c16b812503be129435e87dd06520d54236954d2ced00f6015826d0006003c29280072c920c041828307008609cc4d882d7297e27ec01a81df006e01c409280c50d7a0d9c02a87dd00c202d482d4035808a1152007c00706020c1c84c966f2cc6127c0c0803c80070c1cba180070056592400e830101b2010c00180a5006a178c05d800f06aa05d401b847509120fdc35e4035800e0c1c18280d906020074015826d2c92000c037803505c602a49db4035832e18d400780a9006e5cf4060954d02ee05ec01a8499008a3f92060c0a508ea12241fb80ce81535e641c04093837e5da2007c0a50ce602ec16580e280070c1400e802b0b0609b400380432c92115400780bb0005003e2f485e7021e59ca001c007008600acb24800f08aa0d5c394872b04da007418080d9060a0c1c05486730c3a05f400183b7095a49bc3c781b12dc2046404940a98b0636fc3a990212ca20304a67400f803a03641828307000e02a400740bb82fe05cc33940a9829e40840604093814a0d542528475065a1222007c093005609b42c1800f1b7e3d74339861d06020074015826d27ee1e3c98f85b101b20c141838007008605fc532847d008a032a007c093005609b400e8301000e1794a70861d0ce606cc0b9835517c6003a049c02b04da160c00e8305000e17a42f3810f2ce6053a037c007029d00ae003830501b20074037802a80e302a401b406f9e22053a015c01d060203641828307000e010c172802b0c4e18f431a809325b2099c0aa931b005e053c3a987610c860d5c06080450b6a49dc878806f014a0d5401b8041219e1af2037d31b0366079c2bd80a506aa01c4020800f1b7601bc06383f11a260d6c1e14093805618d404980bb02e60c141838007008632c43388011006e053c02280a88177024c0158635060a0c1c0038043017619c422a804501a5033e1aa91d6817700ac31a801d060202ec01e866c81770c0400381f106aa2f8c64091d681531e9417b409386020074070931f005618d404980bb015219b4338817303e102a606c8043014a033c6589099006e0444054901f06521292067c301000e010c0b981e48177007404380e1005618d409f95e302e6001c0a7835706020364172813f014a0d5401e84a5190211d424491d707f2275a049c1970057007400380430056049416b807b005f1c7c13e814e8057538496c807a803b0c1c003814f01f6007421584cb0252033a00ec307000e053c07d802b003a18f4077401d8602001c0a7836f060e03ec070802b04da010c0178129060a24d400e8635012500be0d3813d005e529a049c627008638dc35580bb0dae1b4c003809301a619bc87881fc81a7099c178409381b2029402180bb060e001c0a7835706020b940f880932e8901065f88b77074230642f88c08805704a4021800706020c1c0a780fb0082544401580cf8f6a4b64191402b81b2001c0a780a50c7a010c71b8627060e03ec070835701760c0426285990da61b5c355802b06161d8c96c823117c6044c83581fb092a264c3bd8ce3111235f2015c0d9000e053c0528043017611741b7830701f603841ab879306020b94a53802b267607c406980cf138a08c45f1811303f6125422882890dee031c4a884d5129635f2067c1f50127190c33680250dda024c06380cf122a246498880eb128e33241668b9c81d72e4c65486971921033e97f95871a41031e66d8ca114663592049cc0f1832308464f8c14808304a48f9801c800f024c1808129008232d4049843f0886001c0948301008202b423d81710ba102b63408416813319e46b8409381321014003809301b202ae12b83d8812702642028007087e010c17280d9060211d44a8835519d2044c049879903e212ec6be4099813202b406c8007015631a40528301000e2f341d8843f0886159205fd1a90e16479a055c09901b2254204cc3e501b2001c04c84750e32110c01b80d9015a0c0405f8099018e0d5405283c30156098c6cb8270818f02940bf845f238d02fe00383d90c8602b406c8037017e0294055c443087e0364056830101561e5c1b585fb078502ae1de80ab0ac902fe00384750c860c04003843f07ba010c172871902260c34920898313024c3445580bf014a513c1e78a9502fe08541ed83bf0256128c33940bf8e32190c92089811156260c986807b02fe19cc0638429051202fa063c30d289e2a542c183db0256128a056c0d9015a029205fc3b5114e1e8c21182e1244102b606c800708ea0c0401b843f08860f7402182e5094a02b4000826d017e05fc04581130ce23ba205fc77909121f6c4b3828d11824c44447929112f2261ca0c80bf1026024c5e68d4d0f1e1bdc4d5899105521a546998d7d0e2a13fa05fc3d909d60efa056c00701b20c041aa8113088612941ae803704da05fc03f808b281619c484940ab97e2) (ReplayFast.packedGroup 6 0x18d4094951117aa16dc00794e5009651141a083d5002e137411c821b11fe3a92017c00b0f661eac3a98635013e00bc0058175006e1ecc3a987df0c6a1dcc3d5816503fe0df47ac83d6805f00bc0058175006e1ecc3a987df0c6a1dcc65587ab00b2063c0ca94e129ca383cb2f805b0161016631a8585032a3b82017c00b0df605d401b87b30ea61f7c31a877319561eac38f809d005e039c1e8837d1eb2016416d40e78df6017c38f838300061cba017c00b26d205d43d9875319561eac071802f017655242bd40e38c6a07fc073809f83164382005c00b0fbe16143c78731013e18d418b81290796137204fc7df254e1614005878f0e621bec38f822280b30684870400b8e3e027c953865d0cc61984005863502fe188c02c86ff056e04d44cc80e303fe0e0c073c037245e0df40b740e38e3e016406dc003302502c67ac82da80b31c7c04f92a702da002c0bf87df0c6a188c06d80590e3e5efa02cc7df0e3e027c0b6800b0c6a4a9c0bf862301b601640af81b080b31f7c38f809f02da002c31a92a702fe188c06d86610cba01643ae8663006e0e741c192d900ae10f46ee80b1272e1a9c05280e3186e311c5ef8c5d03c6318a071c0e301ce0d743de8fc521d606d484740e7827632a2071cf1706ba329c5c9822d18f9036e00180e307062ab202cd2a70e3e05b4005862302fe18d432e809f0b0a1f7c2db85b10f0a539406d800300b2038e15e82b10361036e953866102da18d42d8865d0b0a16dc3c294e5010f601c39a405987062992005d2a70cc605b431a800b00ae097c636400b8e3e202c9538663013e1c7c1c286610cba05b431a83530b621d74307817f02f205f4c2e818d068a063c04384ef0b5a04d42c7821f043610340a98419041e1a6c1328355028a016406d800b20863d5c6118dd3234d002e0c08f41001640ba06dd1a901b61f048f34087831e4a9c32e8345031a19843118663013e0e140b6863506a616c42c28087042202fc58a9580817f000c39a40878c6a183cb91870703fe051405f808700660914073818101c64692073cf5702963152071c1811e8240bc07380e2810f16c42418735010e060a0c0c3570f8260dc052416d813e1c7c0c58cab032a0604b96816c83031c7c001805700de5f7481085c90e6905b60c5819502ea5ad40be80371956027c0ff818101ae05b20c0c17502fe10320b7cf590e09027e094809f0b0a1e4c2db861d254d027e2c2871f2e5a4b6440486630fbe073404f86eb0e021e4c398816f0fee0184206409f8fbe16143c98731062e027c3fb82990e3e202496c86632de210320b7c319013e16b20a6c00300c504e693b85551f1623ca08cc1dd30b104463218cb12f9635ca02ac14d00a9038e27d800b9c1218ac00588551239015602a8f81037a416a057c037196219c402ec11105ed0026004805d078a00fa02ec1190011009638080ae801300941e2805d00c6000c16380e300de0a0c7888009004a018c001829102e61f8c380817f02790096148805f254e1c04012817f00ba04e40199251142d04e61e282910e3e25f41cb805f254e1c040f78173004a05fc02e81770fc614dc18f866f08ca1cc409c868f12821cb209cc139010e5942057c7e3015d002614883c529a2000c135819317ba002403d413382fe11ca090c1b3164230ec1fe8be081b70d2406d41118a963e7205ec63d01723bdc099828f052653dc090868b036205bca8b40798c7a02e41e880bd165201e40908a87000e04ca05ec3d10172010c77b828f0526044203cc3d10f0a18f405c8b29024a048403c860908fa02f201ec63d01721c3401e92270902048411b825a80eb0f742b785730aea060401b82250332101407d80751b2e11d40528f65092a11440ed84890dea11cc00d4199830200dc0b98181006e08942074181836615d42b9819901f60dcc0318181081906660d98575277606642b9857500ea111421e8f91000e38843908dfb2f6e4ef40af86fb046a06dc0dc81bb979a25441b541b9888a4d440528e0f0f7a0d9a0dbc29f0546157451081c31e11069e24a83a7091106660d9837d257a10520cbc1b9036105b635e8ee702d906167e483251ee9060602f92a682e309541408fe9038242f2048c7ed0122428c0e08fd282db54ac82c41658006115a0afd8130e6a5efc5c2414d80aa06fc0e38f76809b01341b4414799520314642413f8006257209eca070ce504ee357872f0df6329a030c3cd2a2218d40948061049e37c2070c3cd00c30dc43c9944500c21d8c0a78a3101c104de2af8b2f0aa904d635988fe8257161418e411985be098208ac6f51aad01a60348b9282231e140c8818b0d32093c345410f8eb217b424f8672821b0eec0bd800308ae053c108804f229211bc39a97df2c720e6c498810482130eec04b4107902a309a082c31b05f103d66488ca10c520fea077c41f07f60efc07783e481e70dac0d48ba881df2c6c21c40eb8366465483f8edf0386084c0788fb881c70f1413540e1888a093c3e640d987c60752041c3d10105034e08383fa80e301c49bb40cf8f1e4e4202ac1c500a9032e1ea816c818f0f040c240c580064e9a060c40309d502ee00190cc816b000c8a440b3a49a0e343608d66802b1c9400a40a98fbe1452050c6490141024e188830280df01bc0a7407987a201e2030c061008901c6318858b0fc2)))) (q (q (ReplayFast.packedGroup 6 0x67a026c091006e002c6a88cff18be358c66d9475004a22b460c8fbd178500eeb91803705b20134042803b292a03c41a2819102e2289c0b3404d81fe01aa01dc2d92d0a013410980f101f232c40c8920f20a247248ce920d1fd200ec0a88275097e0524057404d85b25a1465887b90286056c0b08191241e42f482891c9233a483401d827501da12fc02680af882a0d1a042c017004a054a035c011002e084c0c88161292a2d7c179401780d60b64b42841500d60b6401b922f272e005a035c011004a02bc0358085042a03e42d840858f0a03e42da406b81920094008806b015e19c404280f90f0a1f8ca6782f301aa098408c40d582f6035208cc7210dd2081c08c40d581aa50cc0bb876304f62a3cc2c40d5852a0c6ca19408581920094008806b015e32c433880370f721dbc1ff9713042a16740c394470736014c7b0839d011207e49178085058217fc80140c9804a004420a80af8f0a5a14543854d15ca09844229537280e0322035c785002201ac02f87c880d701ac20a922f015d01ae65886710ade014c00880250fc6068c13087d12a4a01d412682eb0111004601280d500d62a1c0b9860b0c12502c3388cb1026202bc09a8b2f2f2a527c029872115ea04e47af819d002101ae0b9806a8263545c0c18ed72cb901ae06a80250fc6097c1308131059e19c429f805f0a9a276c0358785065e0326483817b019218da098c131059d04e639081dd13b604e2098c0d5004a5e54098819b293e05ec0c996dd01623f3c3c28466826319c402f825f0fc60bfc1cb8393032d0356012817305b2035471183932816182c01b813104c20bac7c840d585b205cca05860b006e035400b81318306083206ac173272d0226687842119fa313c5708cfe804b002401296850e3e056437e97bf011205aa012c17305220f140f78009006e60a43ad8763026219cc012841101aa0ad451c93b7002d009614883c503de05dc96d9717006e0a441e281ef004a105400b413397e20a245ce41258e762ff2090c7d50afe1ea49df983c823f196c6cb40ad8c9a107a02ac2090bed014e1d98055083212c40298f3900a9014e648854d2d0a002c02a812300a63d543358cc90622348c8628d2b1a3a302433b835080a701540059685045219bc01b8d210f0a2a1c2a68d231a56014c58d8cc9096e315202accf3023e0154056803704163eb493e80031d165f74810857b0e69047e056803700aa33cc082c20b08120f340b240ad815a015602a8d32815b33cc0568cc9020a047c6908057014a0174648411f820a33249a88d1d19223024061873b0722431416a8d2c820b002c69140ad99e601540aa8d32811314f404440558ffa12c4056803700aa00cc1dd810500de0d5c08f87fd005e2d240bf80430fc630246488c551a460c3432792dd130221ec455946b1a41047e02a811d877600fa056c17300ab3324056805518aa324468e83b307ea04744bf92231f4504763d197e3285a348c087c175006d04164a883b280ab0ecc40980a5015a015466483b30e421ff462a8c9109620e9c3be84c11a5619dc0818bb505165a344448789117e189c2be87850695040e39097b681bf1e1431a85850fc21eb425e87c8815b0ecc05680e112a1037606f81ca815b1ff425840a787a21512007c7e1001d0216042840107de3212048c09f190902163a68d0e80d342fc6b5404f814e2ea421083a9198100ce0c5802f0882111401980850122013c004800702aa073c0e8818d04fe06ec034855d144206dc0e18e451e0500ce0c5802f2516013c0aa8009037611d42208445036602b413f817f0122001c20c81cf03a206340c8811d02f60414019810f036609fc23a81690f2204cc4a8813b277a037437685b106a65194081410f83665cf408f80b705460ec40c28f4d01860bd2082c595048d0246027802f0882111400381b3008605543f18643073207440c6817f0322062c33980ad027a1fec3768091251616e4081c0090376044c23a827f051205a405281330f3a2544a40841f07b6260c1a683b28123190c00480690376044c23a827f14420b4c1868279014a04cc3ce835d1d425202034ce8704fd013e0178445072e1f8c3e8887b020500be0018877077608640d9802f073606440c592e2805f053c001802f08ad010e1dd804307ba0592021c3dd04420f74105806900860554225804f229255341cd82a50ec61dbc0bd817f020a043c3384069839e0f7411083dd041600dc02181550896452413593d503a2048409280690762024209ac135006d04ee22f83d8824b04941e383fd071d04d684c8016824b100c20083c881cf205465740e3843a032a04fc3fb1e72027c00596850cde06b41fd409f87f6153465396850cca190cbca800b013d02c64ed853f0e69027e091877b192232749c58ca0813b2a1c1c3840c80a715fc1128037257a190c54383dd0622517445488fb28d6014c4e740838a6a23c4a28405d8c9215fc3cd831105fa04bc1f9945d115223ec19d405b8c7a02e41058b29024a020a02cc3c105390156664830f186500be2799148802f015402e400f91fe4034375400b82ea005c005800f0f661eac3a9802f0c6a3b2c79e8129032a388c071402f8016003c40293770f661eaca7286351d964dd4c0386d6802f003c001800b100a18d4bef9374801f00bc00587b30f561d8c3a985850e3e) (q (ReplayFast.packedGroup 6 0x2c00f8149083d007e01380370042017400f89a9003e1dd40108027006e19242bf87d9001a1ee47ac879b0016009402f82eb2716014c40c8c4f061a01043a888b125b20f74a3540418cee0b4200fc027006e008402e800d0f720df47ac812f0b76002c3ef83e508420f0c3bc806d01de017c700878f190500360138037004216ec3dc800b0fbe1e4c094800d083e00b4210809f025e01741e1802500be007c3fb83150782609c02c836b1906014c1d08e0701365b042cc82e9297e0c2471d402d8016107c0138037004205541e1805d07f500360948321004e00dc01085bb0f72002c3ea8775103200b455d8cff1942000c0aa83cd2de204e40978cdb03562f0c18883f307524c2c145808d1fea0004006814520fe427c45f88c304d237ac57485bd10d20372016c775004e00dc010879b0b761ee42bf8649005a0554b7880ff00a64e2c9a180d3122a244cbc1812f115623f45ce8bf1139e174c16690cf0f8212143d8943f288100b640c87750252009c01b80210f361ee404882fd017a3302013c7b9036600b41618819004d00b63dc80be804f0e84013805f078610841fd83df06220d843d883db00422e343f383ab009e00b4247402788420084005841f0afe16ec020836b004e0e84040879302e601541e1804f010610e43bb96f707f5020e0b983c30b761e4c21082e9026a0f6c3cc83fa810301041b5842107420ba4144802707561c6c005841f09b21f6401083e505d60aec21c83e707b63bf41fd40558cee19e421c813507b50106010800b083e15fc3ec87b900120f0c11283ab00820154a118053087219dc378877707f6024c4ec83a080831ee400483e5091e002c20f87b900120f0c187877909b20084322879b0afe1b2a016c3a10f7200241e185eb0622508c016843913260f6a010c02126a200843d987b9008260e41c540418082008405483e50f66160c3fb87930016107c1e1803707561c7c3ef83a10e761bb44b4404180421ecc3dc800b103202b401b80b302aa4d440208ca118fa2fa4071873b192d010601087b3016659249a881550f72206405680370152002c0208c5f188e315c5ef8311023101063d99351000600dc3ba87d50fbe1f3cb78830b010e189c31e80530dea020c39a815526a23344b7887b30266021c31e80530fbe1f3c18b92a70c8600dc00580bb0af60204946804125aa50ec6714083af7a020a05dc1290f26132c6d44087879a04a43c9935102aa000c2c187b300161f7c9fe81170422036c043408380162ee45bb8bc301061cec2b080bb122d02ce3dc80210f66206405680370b0602a40058c4f19fe1fdc660935119f602cc5d4814b024902ce3d985830fee33040058cff0dee0492056c1b330720b0a010c0a90f720efc62e877509ce002c6a883bf02aa02fcb7880ff19aa327401b8bbf0042014a054c7b900161de405680a91aa2206467e8155017e335464e8037074e0fcca06931112f2045408240a9815a04c405980a882971bd43778053007a341a059c3a70f661ee4005838b1032052c96c803719fe19341ee80b30fd60492054c131015a090c09880ad001602a40a4c81919fd02a609887b3015a0c843dc871f0016052402986ff029e0d741be838b1032052c95380a9006e3304061802526d203cc1428d0704563e920a7cc7d202602420a4c131015a05240a5c8192f010526056862902621ecc3dc8963254e190c1ad80f3001226a2098c7b3015a1c7c005815526a24a9c321813119a2336c5f880db091a0d6cbdb8b9c82631ecc95386432c920f74056800b074e04c460c80b301b611fa098c0ad074e1ecc95386432c920f740aa8ba326a2002ca2c88c1117e4c34455810509de08cc650806b289e12746b2410581b6014a056c00b083e0efc3d9813100a61bfcbca83ab015a0554b24983909520f0c5d183a1006e158404140ad8f7204141d0813100a65e5421083fb061a0d8c1d5800b036602b41e1802501e64da449c8438815b0fa400580ad083e1de41cf947715fa22fc46188a1115620ac2598a950b02394cb1a4131a6a21ecc005841f06420eac098842102aa5924c1c83c3088e0e8401b81198106046439d413187f60e841b184190f661ee4098836b00120e2c7f54131861a002c20f84d50fb20c8414d86f912de24e41ed83e7087101660128ac70782016447540bd80b20982026c2290099015631e813102521e4c1ea80b9017a06bc02a81b081c71bd437786f700a6329c01e8b92805b1ec4013802d01c5050e1ae879d04a24ca2082c38b006d03ee2b9857501f503fe31e81290016000c082813912ba538407f4139879a000ca728ec32b66012c2c640e38fbe087407185c681b71c7c06d4135aeb61d74b1d40bf8e3e000c93e810504163a2cbee90210b9202fa098d6850cd2013208cc6ed0ac212a207fc66f254d03e67118f9081ab33441d38c5681935f045f840af8c3e1c8a026c04d150d02760218be2809b5a140f5804c810b230c988882b12f24cd439e857f022a0efa035c4ef1a82107c6b18ca11832134c38d90c50d750136026840d0016289c00b404dad0a002c337979500a60244321854d013a01343ec806b084233f46838c4f09261ea42bf93430cee5b3a035c09d2d0a002c337979500a6024401b86430a9a03bc4ef90c50c52048c3f8938b12e633546ac8c5d114600941ac830d1932) (ReplayFast.packedGroup 6 0x189c00280030dfe25749d38d451ae2190411e887d1ab1008e005801719c20e9c00280031aee358c231895d1a8a01e419f8bc48043002c00280031aee0eec0bf8c1f012e118c01b86ff2f4e25749d38bc51a8a522c6b8401f81c2001200ec00b1aee001402183f519c1005e21c800b000a005c1e6801d06e201140378067011e1f4200ec00b000a0f3401f80aa802f002c1ec83fb0f46005c20f83e5000a0e8438c801f09a21b7c26080a5092a00240b9836b006e04ec144801d2902136c4c1897f00a64aec37c8c3f0c35007e00583d907421c64002809d07f6005c1f2801f00421c8438e845307560f6cc2389ff13020efc4558ec502860292010c00b0df60014260875f0155007e00580170df60f94002836b003a1c8426080a5092a1f8c0b986eb006e0e64017401d80160f641d08719000a02741fd87a308a60eacc2385fb13020f0c455801d09760f6a00ec005077601dca4580a5012e00da00bc6fb000a000c1fd8015098203148aa872107b61cd41d581d70da20dac1d0800b07b205d4a458036802b002c052817f0929004620f83fb07ca111c21c83bf001a1e8c33b877f0afe5cac3638788801f002c31a96e50045003600583bf0c8611c46cb844c800b002c031800f190a003c5fe80110016007c0078bfd1a1e00dc0068cfd01822604455800519ca5de2006c00b003e00dc0078bfd1a1e00143f0858b001a05fc6609079190a0a3405287af039a00544de8cfb0e4248ac32d80af093e04da00ac00b000a05fc0079079014a32145fe8011849609449be8d08801b002c0078d0f17fa007c01b840308420014627800d19820a344e89311130e0044380801519f65d4491580530c4e262a00ac657285a2be40a340118016003c2108bfd1a1e313c0068cc1061e123c00f84130efa00dc201800517520e0c1648627245608bc67d400f800a05d4005801d0022003c40a8d7c801f002c0088005102a05fc00a906d001e029200ac005002220540bf8021002e00541f3402180161eb483680a4802f002c00b87ad00c5005e00580050022008440a817f19d206a46bb882f18d200560058005004205fc3f086350b0a07340be80170c4a005433a40218016041c008401d80160044083800502ea00140bf8021002f002c20980050022048c01b83eb004a4e5c00b80c3003a3f3200bc00b002d00760058195000a0044091803708260fac0129397003a1a64031401d833a18740c8801c804b002c01b817f2ebe196c7cf841321e6007484c80e4804300140ba800502fe002c01b8011024620546b08ce903c632ba00fc1750009005e40a8d4c802300140bf800b0022018c00283c300160e8414683d907da1c641fd87a30622003c1ed8a2904a210b421896b8801f1c0438e89db26fa24bc9d38189098e003c2fb40118016018c1ec83a107da1c641b582e9001a0f0c02783fb274228a446083db2522615c9be400d82fe0016005806304521ee400280110f720014006801f002e20541df847107421e84596828d12fe488c98283fa802f007c09183bf08e20e841fd88270496005a00fc00b070e1a8c2108cfd19fe2ff43d0857f0c8e1c64401898112fe4aec911934313a2014c627801f009e48a468381ed1909007e91193a11909004600881731981005e9be825107b50046006881502e60f0a006c00b1ad635842bf83d91a1e048c006802519d232bc3d4831107be0044239895900160f643be877b18d2508c6bb401180160c441ec81232a36463c6bb8d4d0cee1bbc1a88c26801b002c6b5800d0c864d3c0058d6b0022014c1ec8d0f02ae007c6be937d002e5cd408086d70199007e0058c2707b2343c09182af118225d408a81730e7e33a435197f4802f002c0088473002e002cb51401780160f646878157184e0ba400b817319d1005e00583d902460f848cb819d2315004639080310ae24df4b9a895c801b002c1ec8d0f02ae35ac6b0857f02e633a4006951b1aee19dc3bd96f7195d00360058d6b1ac20f64091805308e64e2c042873f0d4a0f7401c40058016029401b865f196219c400680250022005c0028add07b235ac56c8d0f1ac2055c091801f18d21df49c580532a3635dc33b9795184e0a1c6a6401f824600dc05283c1018e026c0d591e3214647a40c180eb01da12fc09682ef266d0016052865f003e008440a800b014a197c006802501e61e1417580172e4600443f186711962313c04480530c7a546c68382490456450c8a793c50342069423e901d29c2058c4f4914d000a41c2010c00b003e003400b80110ce20f04063809b042603dc0c180f12cba205401d8627090e1bfca6e8732803f003400b841f077e07dc01b802b07f50036010800d003e00860058cb1006e0f646b58d0f1ac233a409180d900a6546c6bb86770ef60124073401f9f96205467e8cc11d323212006c41f077e0f0c74c83fa8017002c05280570099002e0058021004e00dc006801f02aa00b401a804118be336c1d3823f1152488cbbf8c18808300d400f81550006009c01b802100ba010433b867919c25eec6714041806a003400f8155004e00dc010805d188e0c341ae857f005a1dd4005845d00061e6c2dd81210ea2014c458895d28d619bc1ee92c2806b007c016877502aa0034013803700421e6c0058c7d194230dc1d3830f0afe192436586cd0d9200d200fc0270122))) (q (ReplayFast.packedGroup 6 0x19dc002807900a618a426a81032e820054412874512fe5f8c6074015800a004c3ff80a5070e01e4000801100a6040c26a86ef01c21e8c33b80d50192192c1594011800a004c3ff80a50f4600340008677002201e402984d5002a1bc42298038802b00140818011800a004c3ff80a501c20f943c283f5070e0034000868706d60d5400c87af0021004e1fd8015002600144a880e1186d005600580010dde0e1c00680050832004c5258be317d2274400d811303b603d415380791725004e0058cae801f002c00283d1074e000400682ed12e6282c2398079017205348a494d0801b005c00a800d070e004c1908355061e00043bf800f0b0a18d43c2834b00390056005800d002e0e1c0078035000a2f345b78bbf00060054bf08bb90b0a18d40ba8d97022202c457c8bc6802b002c0068017070e2dbc5c9801306420d54016897e8027002c007800d006a005c1c380050b0a18d40708355186e31a462e83e517160fd414b8f8d18ae000c98881751b2e02c44c381111971003e005800d006a005c1c380050b0a18d40078f650f260f3403095110252004ca728bd5009649ea007c00b002a005c1c3800d04620ea400080a5006a0c3c102800b061e0ea4145888d12e60aac50580a30226003c1ae805309fa24b200ec8bf27d10036006800507a200d400180e10e0200a49eb80cb0c6a05d49fe851706a6009a006c00b002e00741f2830f07b200d41df87a1001a24341d0401d800a00d400b838700760e9c00e80a5021e06cc4a880308077001400b8387007600760ba801c8077002c13f403582ea1f8431a811f006a1ebc43d86030d321e146bc810b26fa1d2a01cc2b3074100d600580a5023e005c1c38001000a2e5c00a86ef006a32bc6a680391eca50941d38bcd07a23dec02984d3184e1c6c08d40398016005c08f8035195e0c446a68001002a1bbc1c386350b161a1c33b80050f264ff409480710c0a180415f80531cca1764269803904620ea474d870f0e261a9c6be40398016000c09483cd0f2608ec39a8e31082e552201ac9510029005e0058017014a05fc2444027801618d41e8807b0e02000c0bf8585143605e431184ab082e019473c401782fe005a011d48b17e1005e0058c7d002e0c341908ce9000200140018175006e2e5c3c285850c6a00741aa8b9d1dea50b4668811f1b2e044405884f8803b002c00183d117da105c10c82290255005e00280e1188d00060058017003a029400088131aed000600b801d000a000408e895100450096005806919b5008e00580a519d2008c0ba9423179a32bc188877526d20092011c00b000a508c5e68ce9195e0c440528003006e2e5c98588c1117e5eec98688ab1afa513c6134001802e0074005895118d2000467480a50046002c1d38caf06ba002c0028caf15f635f43f38c268003002c4a88023014a1dd400283bb001205cc0bf8c27179a007c01b8d6b05121bdc000802f0066009c029811512ea0abc46f802b9afa51946a64027801600dc3f1878f1322033c33981f301f1008e00580a500463d940d389510016008c7b28ba3014a35846748027179a00f40158031801635846578ce9006e2e5c11f88a9005b488ca06402b801632bc3d48775000a05d40348473013a2892013c00b014a008c7b28caf1ac21ea46748ba30eea009c01b817500d215fc015899108e62f8c4ac402b80163584640800b195e009c01b877502ea01a49c5936900a5009e11f93392615008e0058005000602943ba8419077600240b9817f006e022c3388033004600048ca90f701d2254456e8ad9195e31a46b08c27179a35ac18680a105ce17d42f740238012254400fc00b2ec9007600b801f00460072012c47317c60b22011c00b0faa001400186fb0982011c8aa93a70dc21b7c38787212516089c39a9275013a367c3688ec50046189c013802118d22f346138d7d1a9a35841d886f7051209443d3848b105245aca2c80728043001400193a70042009437b87a3000a000c9d387d50efa0ec40158d5b182a34ec144825110522264a2c84d919aa05fc6a8402b8016001400193a70056303c6a381410afe35040ba8a1b26e900ae18686412fc22604451832b06ae1f44127806f077626dc5f840278016001404e872100062fa46578b9301fa325c64e8c370c82194463e83bb02fe025c0288df5016d008e0058005013a008c6578b93192e32742e68c368047002c0118c69004b0ccc5ef4023801600143be830d004635845e68c271afa353424583b105920944039916a8047002c010941f12da486cc23956f02ea3202010cbc717722ddc4ff8bbe803b002c00f8017000a277c6308d77194e1e8c00e80210046358c0128bc50206351491d857f04523562012c00b0046358c6bb8017000a2224a0f8ce112da0eec04b921b183e00dc3a492dc8047002c00e8d77002e00945e288890045009600280171ef6431460f801b004705fc67040218016001400f8ca71aee318400b802119c20e9c3f58023178a0f440818f7b1a8a014c38b84d30236307a011c00b003e3184653801d0042005c6bb8ce10fd6008c313800500063e3498889870b0a009491581751b2e04440588094804b002c00b801f18c2329c01280531aee00846708f8d11820a2c00e87eb00461f546a280df0e2e0264b6d40258016007401080171aee33843f58023074e) (q (ReplayFast.packedGroup 5 0x2c002801500660eec03781b30daa1e14086815d008603840098003000e003411487350ce201d49b08f9100fa049c00f807f2e82255a00ac005006e0054084800b000a0054070800f00021a1c6748c7d17e21c6400b805301a21c0408180c519a2338c4ff80198452335200bc00b000a2f8c0078c7d01c2311c67480130006000403c863d0dfe25745ce822b016a5f7c1148020802b002c052800f09ae1222009c00f0786135c0058005001e0f0c1d083fb00860f6400380010c9e4b744c18981261a22ac00980a52d2e00441ed83e50e3a0c341ae83cf069e5b9c1df401380160f6400283a107f6001c32792dd12fe1e8c006844f000203841f289f90afe08a41df40078016001c0068d6b000a003c66d8c1919420eec20f80030dfe5e9c5e18813014a025c062895d006e3594a458d40800f002c002800d001e336c1dd87e3083e004c0048173052205dc01b8033005e001c3808017027a049c15c95ad0a91004e0058053001a35ac0078cdb18321c64000841f17860a242788c5f00230474002400f801600340008677000a0e1c0098311001e35ac20f80250ef602940088bc305160ea44448f8d0f12189c45f80e10afa1e141a58c5e80230044029800d070e003c01280a5083e0004343800501c2317c08183a700d500460068387001e009405280050022082c00a8bc30172005e0008687000a03840534015801600340098387001e00940528001083e1bbc3bd8d6b089e001414583a911123e3431388c100061bfc07080c512ba4dcc4478c5f1aca350490f82ab2df65bd2008c00b001a004c1c3800f004a029420f8d6b000a306400880e118bd004600587a3074e165c488400f8016000400883d90dde00540078c27002e00dc39d918f1a99005e0058011002a00140078c27070e004c5f18079014a0f441ec820b00b60c4c113812918d20d741ca400f80a6002c008800f1ac2004c613828d002e23044a34017801600041ec86ef0cee237c746802a801f002c002801507a2000400883d90ef6004c188800d089e19dc2dd87a90afe0bf40078e9506fe31a4489812900061c04189805326864d3c54280fb2f1d00560058011179a001404e800b002200546a683d907520a2c00086ef00260c4433b83891182237c6134015801600440068005002a04fc2394015801600441ec80010ef6004c1888005013a0b22008c01306220e1c00080050ffe0fd43d180a501c200443bd801506aa000cabc97e3002e257402986290d6e22241148bbe802f0014070838706aa00043bd878500260c4462b8bb900320b24a8e87610c4e418200ac01100021bbc3bd80130ffe02943d183f50622) (ReplayFast.packedGroup 3 0xb002a06cc00680010d0e003c00283bb006600bc0038053002e5cf43398003001200440528013102606ec13f8235003e1d5a003c00b001e000c0048011014a004c00380010c52044c0dd8b0f04fd005e3f183990ff5003e0058003014a003c2444003802a0004009877b000a001c007867701c2005c6238c7d1746000c02981210031000e005800f000a005c63e8ce9002a000c03c86ff12ba2e740628cd10046338a00bc00b000a1b543c280150366004c001800d077600cc037815d06f20ddc00b80530c7a1bfc4ae86130d36138409e80d70a91005e00980070c52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38464 : (runProg 6 (evenMask 217) (s38464,get4 s38464 0) p38464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3927 := (m.poolC true [37] [1, 2] 1 0 (by decide))
  have Z3946 := (m.poolC true [47] [1, 2] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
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
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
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
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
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
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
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
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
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
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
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
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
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
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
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
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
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
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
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
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h77 h78 h87 h91 h106 h112 h116 h120
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38464 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3221 64),Z7049,(R u1 Z4 1)⟩,⟨(R (R Z781 u14 14) u48 48),(R Z4232 u87 87),(R Z7794 u116 116),(R (R Z781 u14 14) u48 48)⟩,⟨Z1572,(R Z5245 u87 87),Z1572,Z1572⟩,⟨(R u106 Z2270 106),Z6189,(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨(R u68 Z169 68),Z3498,Z7230,(R u68 Z169 68)⟩,⟨(R u68 Z1008 68),(R (R Z4444 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z1755 106),(R Z5430 u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6498,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z379 68),Z3722,Z7456,(R u68 Z379 68)⟩,⟨(R u120 Z1223 120),Z4732,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1945,Z5627,Z1945,Z1945⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6737,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u77 Z637 77),Z3883,(R Z7625 u116 116),(R u77 Z637 77)⟩,⟨(R Z1444 u91 91),Z5074,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u57 Z2102 57),(R (R Z5851 u48 48) u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2973 121),Z6908,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3321,Z7096,(R u65 Z24 65)⟩,⟨(R u65 Z851 65),(R (R Z4286 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u64 Z1613 64),(R (R (R Z5293 u48 48) u87 87) u112 112),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u77 Z2334 77),Z6302,(R u77 Z2334 77),(R u77 Z2334 77)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3563,Z7253,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1088,Z4496,Z1088,Z1088⟩,⟨Z1803,(R (R (R Z5481 u48 48) u91 91) u112 112),Z1803,Z1803⟩,⟨Z2635,Z6544,Z2635,Z2635⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3749,Z7491,(R u106 (R u78 Z473 78) 106)⟩,⟨Z1288,(R Z4937 u91 91),Z1288,Z1288⟩,⟨Z1975,(R (R Z5673 u48 48) u112 112),Z1975,Z1975⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6785,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4064 u91 91),Z7689,(R u78 Z690 78)⟩,⟨Z1502,Z5113,Z1502,Z1502⟩,⟨(R u106 Z2174 106),Z5986,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z3011 57),Z6946,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3375,Z7128,(R u68 (R u65 Z62 65) 68)⟩,⟨Z911,(R Z4328 u91 91),Z911,Z911⟩,⟨Z1635,Z5329,Z1635,Z1635⟩,⟨(R u78 Z2394 78),Z6362,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨Z290,Z3594,Z7398,Z290⟩,⟨Z1119,Z4630,Z1119,Z1119⟩,⟨(R u4 Z1837 4),(R (R Z5514 u48 48) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2725 53),Z6588,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z545 u91 91),Z3795,Z7527,(R Z545 u91 91)⟩,⟨Z1338,(R (R Z4984 u48 48) u112 112),Z1338,Z1338⟩,⟨Z2009,(R (R Z5725 u48 48) u112 112),Z2009,Z2009⟩,⟨(R u57 Z2919 57),Z6829,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z722,Z4140,Z7719,Z722⟩,⟨(R u78 Z1532 78),Z5163,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2195,Z6058,Z2195,Z2195⟩,⟨(R u64 Z3071 64),Z6982,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3425,Z7197,(R u4 Z153 4)⟩,⟨(R (R Z968 u87 87) u91 91),Z4372,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u65 Z1689 65),(R (R Z5397 u48 48) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2441,Z6418,Z2441,Z2441⟩⟩,⟨⟨(R u4 Z341 4),Z3649,Z7431,(R u4 Z341 4)⟩,⟨Z1154,Z4674,Z1154,Z1154⟩,⟨(R u117 Z1907 117),(R (R Z5566 u48 48) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2745 117),Z6662,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3840,Z7580,(R u68 Z583 68)⟩,⟨Z1401,(R (R Z5036 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2030,(R (R Z5801 u48 48) u112 112),Z2030,Z2030⟩,⟨(R u121 Z2937 121),(R Z6872 u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u77 Z742 77),(R Z4190 u87 87),Z7754,(R u77 Z742 77)⟩,⟨Z1555,(R Z5207 u87 87),Z1555,Z1555⟩,⟨Z2225,Z6122,Z2225,Z2225⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7018,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3258 u128 128),Z7071,(R u1 Z9 1)⟩,⟨(R u78 Z785 78),(R Z4244 u87 87),Z7819,(R u78 Z785 78)⟩,⟨Z1589,(R (R (R Z5251 u48 48) u87 87) u112 112),Z1589,Z1589⟩,⟨(R u106 Z2282 106),Z6196,(R u106 Z2282 106),(R u106 Z2282 106)⟩⟩,⟨⟨(R u68 Z173 68),Z3505,Z7238,(R u68 Z173 68)⟩,⟨(R u53 Z1027 53),Z4452,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1773,(R Z5441 u91 91),Z1773,Z1773⟩,⟨Z2576,Z6510,Z2576,Z2576⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z3729,Z7462,(R u77 (R u65 Z418 65) 77)⟩,⟨(R Z1229 u87 87),Z4909,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z1952,(R (R Z5633 u48 48) u112 112),Z1952,Z1952⟩,⟨(R u117 Z2787 117),Z6750,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u77 Z651 77),Z3888,Z7640,(R u77 Z651 77)⟩,⟨Z1469,Z5079,Z1469,Z1469⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5862,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2977 121),Z6914,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3335,Z7108,(R u65 Z28 65)⟩,⟨Z869,Z4294,Z869,Z869⟩,⟨Z1617,(R Z5302 u87 87),Z1617,Z1617⟩,⟨Z2356,Z6314,Z2356,Z2356⟩⟩,⟨⟨(R Z250 u14 14),Z3574,Z7261,(R Z250 u14 14)⟩,⟨Z1100,Z4530,Z1100,Z1100⟩,⟨Z1815,(R (R (R Z5489 u48 48) u91 91) u112 112),Z1815,Z1815⟩,⟨(R Z2661 u116 116),Z6553,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z3775,Z7501,(R u106 (R u78 Z485 78) 106)⟩,⟨Z1305,Z4950,Z1305,Z1305⟩,⟨Z1982,Z5685,Z1982,Z1982⟩,⟨(R u120 Z2895 120),(R Z6791 u116 116),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u78 Z695 78),Z4102,Z7693,(R u78 Z695 78)⟩,⟨Z1509,(R (R Z5120 u48 48) u112 112),Z1509,Z1509⟩,⟨(R u106 Z2178 106),Z6002,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3015 57),Z6950,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨Z88,Z3384,Z7137,Z88⟩,⟨Z916,(R (R (R Z4342 u48 48) u91 91) u112 112),Z916,Z916⟩,⟨Z1643,Z5334,Z1643,Z1643⟩,⟨Z2414,Z6370,Z2414,Z2414⟩⟩,⟨⟨Z304,Z3603,Z7402,Z304⟩,⟨Z1125,(R (R Z4652 u48 48) u112 112),Z1125,Z1125⟩,⟨(R u68 Z1853 68),(R (R Z5525 u48 48) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2731 53),Z6602,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3801,Z7535,(R u4 Z554 4)⟩,⟨Z1347,Z5000,Z1347,Z1347⟩,⟨Z2014,(R (R Z5735 u48 48) u112 112),Z2014,Z2014⟩,⟨(R u57 Z2925 57),Z6834,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z728 u13 13),Z4156,Z7727,(R Z728 u13 13)⟩,⟨(R u78 Z1536 78),(R (R Z5175 u48 48) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2204,Z6068,Z2204,Z2204⟩,⟨(R (R Z3099 u116 116) u128 128),Z6989,(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3465,Z7202,(R u4 Z157 4)⟩,⟨(R u4 Z976 4),Z4398,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1703 65),(R (R Z5402 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2446,(R Z6442 u116 116),Z2446,Z2446⟩⟩,⟨⟨(R u4 Z351 4),Z3677,Z7438,(R u4 Z351 4)⟩,⟨Z1184,Z4688,Z1184,Z1184⟩,⟨(R u117 Z1914 117),(R (R Z5571 u48 48) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2751 117),Z6689,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3866,Z7589,(R u68 Z590 68)⟩,⟨Z1419,(R (R Z5041 u48 48) u112 112),Z1419,Z1419⟩,⟨(R (R Z2054 u48 48) u56 56),(R (R Z5821 u48 48) u112 112),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u121 Z2941 121),Z6886,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u77 Z746 77),(R Z4198 u87 87),Z7760,(R u77 Z746 77)⟩,⟨Z1559,(R (R (R (R Z5215 u48 48) u87 87) u91 91) u112 112),Z1559,Z1559⟩,⟨Z2237,Z6134,Z2237,Z2237⟩,⟨(R u64 Z3171 64),Z7031,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3263,Z7079,(R u1 Z15 1)⟩,⟨(R u78 Z798 78),(R Z4252 u87 87),(R Z7846 u116 116),(R u78 Z798 78)⟩,⟨(R Z1602 u91 91),(R Z5263 u87 87),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2306,Z6210,Z2306,Z2306⟩⟩,⟨⟨(R u65 Z202 65),Z3534,Z7244,(R u65 Z202 65)⟩,⟨(R u117 Z1058 117),Z4468,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1789,(R (R (R Z5447 u48 48) u91 91) u112 112),Z1789,Z1789⟩,⟨Z2605,Z6533,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z427 65),Z3735,(R Z7472 u116 116),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R Z4921 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1963,Z5640,Z1963,Z1963⟩,⟨(R u53 Z2817 53),Z6754,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 (R u77 Z682 77) 78),Z3951,Z7647,(R u78 (R u77 Z682 77) 78)⟩,⟨(R Z1473 u13 13),(R Z5089 u91 91),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u121 Z2126 121),Z5914,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2981 121),Z6934,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,Z7119,(R u65 Z32 65)⟩,⟨Z888,Z4310,Z888,Z888⟩,⟨(R u64 Z1621 64),(R Z5313 u91 91),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u106 Z2379 106),Z6326,(R u106 Z2379 106),(R u106 Z2379 106)⟩⟩,⟨⟨(R u78 Z263 78),Z3579,Z7274,(R u78 Z263 78)⟩,⟨Z1105,Z4552,Z1105,Z1105⟩,⟨(R u4 Z1822 4),(R Z5494 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2669,(R Z6561 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z514,Z3783,Z7512,Z514⟩,⟨Z1316,(R (R (R Z4959 u48 48) u91 91) u112 112),Z1316,Z1316⟩,⟨Z1995,(R (R Z5691 u48 48) u112 112),Z1995,Z1995⟩,⟨(R u120 (R Z2908 u116 116) 120),Z6798,(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨(R u78 Z704 78),Z4118,Z7700,(R u78 Z704 78)⟩,⟨Z1518,Z5125,Z1518,Z1518⟩,⟨(R u106 Z2184 106),Z6018,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z3036 121),Z6960,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3412,Z7167,(R u4 (R u1 Z92 1) 4)⟩,⟨Z935,(R Z4350 u91 91),Z935,Z935⟩,⟨Z1653,Z5346,Z1653,Z1653⟩,⟨Z2418,(R Z6394 u116 116),Z2418,Z2418⟩⟩,⟨⟨Z329,Z3633,Z7412,Z329⟩,⟨Z1134,(R (R Z4664 u48 48) u112 112),Z1134,Z1134⟩,⟨Z1871,(R (R Z5535 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u117 Z2737 117),Z6618,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3808,Z7561,(R u4 Z561 4)⟩,⟨Z1364,Z5007,Z1364,Z1364⟩,⟨Z2022,(R (R Z5789 u48 48) u112 112),Z2022,Z2022⟩,⟨(R u57 Z2929 57),Z6839,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u77 Z733 77),Z4167,Z7735,(R u77 Z733 77)⟩,⟨(R u78 Z1540 78),Z5184,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2214,Z6082,Z2214,Z2214⟩,⟨(R (R Z3103 u116 116) u128 128),Z6997,(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3471,Z7212,(R u68 Z161 68)⟩,⟨(R u4 Z984 4),Z4412,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1735,Z5415,Z1735,Z1735⟩,⟨(R Z2450 u112 112),Z6462,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u68 Z365 68),Z3686,(R Z7442 u116 116),(R u68 Z365 68)⟩,⟨Z1203,Z4702,Z1203,Z1203⟩,⟨Z1929,Z5586,Z1929,Z1929⟩,⟨(R u53 Z2759 53),Z6716,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 (R u77 Z627 77) 78),Z3875,Z7594,(R u78 (R u77 Z627 77) 78)⟩,⟨Z1433,(R Z5059 u87 87),Z1433,Z1433⟩,⟨Z2060,(R (R Z5838 u48 48) u112 112),Z2060,Z2060⟩,⟨(R u121 Z2945 121),Z6895,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z750,(R Z4208 u87 87),Z7773,Z750⟩,⟨Z1564,(R (R (R Z5228 u48 48) u87 87) u112 112),Z1564,Z1564⟩,⟨Z2241,Z6150,Z2241,Z2241⟩,⟨Z3183,Z7040,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3277 64),Z7086,(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z4262,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1606,(R (R (R Z5285 u48 48) u87 87) u112 112),Z1606,Z1606⟩,⟨(R Z2320 u13 13),Z6224,(R Z2320 u13 13),(R Z2320 u13 13)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3543,Z7249,(R u77 (R u65 Z212 65) 77)⟩,⟨(R Z1070 u87 87),(R (R Z4488 u48 48) u112 112),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1793,(R Z5462 u91 91),Z1793,Z1793⟩,⟨Z2611,Z6538,Z2611,Z2611⟩⟩,⟨⟨Z440,Z3741,Z7480,Z440⟩,⟨(R u121 Z1271 121),(R Z4931 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1971,Z5646,Z1971,Z1971⟩,⟨(R u53 Z2821 53),Z6779,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 (R u77 Z686 77) 78),(R Z4054 u87 87),Z7657,(R u78 (R u77 Z686 77) 78)⟩,⟨(R u77 Z1487 77),Z5102,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u106 Z2167 106),Z5970,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3001 57),Z6941,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3357,Z7123,(R u4 (R u1 Z36 1) 4)⟩,⟨Z899,(R Z4318 u91 91),Z899,Z899⟩,⟨(R u64 Z1625 64),(R Z5325 u91 91),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u78 Z2384 78),(R Z6342 u116 116),(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u78 Z274 78),Z3586,Z7284,(R u78 Z274 78)⟩,⟨Z1115,Z4620,Z1115,Z1115⟩,⟨(R u4 Z1831 4),(R Z5507 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2692 u56 56),Z6574,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R Z540 u91 91),Z3789,Z7518,(R Z540 u91 91)⟩,⟨Z1328,Z4973,Z1328,Z1328⟩,⟨Z2003,Z5717,Z2003,Z2003⟩,⟨(R u57 Z2914 57),Z6819,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z712,(R Z4130 u91 91),Z7706,Z712⟩,⟨Z1528,(R (R Z5141 u48 48) u112 112),Z1528,Z1528⟩,⟨(R u106 Z2188 106),Z6042,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3052,Z6972,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3418,Z7192,(R u68 (R u65 Z118 65) 68)⟩,⟨Z942,(R Z4362 u91 91),Z942,Z942⟩,⟨(R Z1657 u128 128),Z5368,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2426 u48 48),Z6410,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨Z334,Z3642,Z7425,Z334⟩,⟨Z1146,(R (R Z4669 u48 48) u112 112),Z1146,Z1146⟩,⟨(R u53 Z1885 53),Z5556,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2741 117),Z6638,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3833,Z7574,(R u68 Z574 68)⟩,⟨Z1395,Z5024,Z1395,Z1395⟩,⟨Z2026,(R (R Z5796 u48 48) u112 112),Z2026,Z2026⟩,⟨(R u121 Z2933 121),Z6852,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z737,Z4182,(R Z7739 u116 116),Z737⟩,⟨(R u78 Z1546 78),Z5191,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2221,Z6102,Z2221,Z2221⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7004,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3489,Z7223,(R u68 Z165 68)⟩,⟨(R u4 Z990 4),Z4420,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1744,(R Z5419 u91 91),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6482,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),Z3696,(R Z7451 u116 116),(R u68 Z372 68)⟩,⟨(R Z1208 u56 56),Z4722,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z1937,Z5596,Z1937,Z1937⟩,⟨(R u53 Z2763 53),Z6721,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 (R u77 Z632 77) 78),Z3879,Z7600,(R u78 (R u77 Z632 77) 78)⟩,⟨Z1439,(R Z5070 u87 87),Z1439,Z1439⟩,⟨(R u120 Z2072 120),(R (R Z5844 u48 48) u112 112),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2950 57),Z6903,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z764,(R Z4222 u87 87),Z7787,Z764⟩,⟨Z1568,(R Z5235 u87 87),Z1568,Z1568⟩,⟨(R (R Z2264 u42 42) u48 48),Z6174,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3208 u128 128),Z7045,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3237,Z7050,(R u1 Z5 1)⟩,⟨(R (R Z782 u14 14) u48 48),(R Z4234 u87 87),(R Z7801 u116 116),(R (R Z782 u14 14) u48 48)⟩,⟨Z1573,(R Z5246 u87 87),Z1573,Z1573⟩,⟨(R u106 Z2271 106),Z6190,(R u106 Z2271 106),(R u106 Z2271 106)⟩⟩,⟨⟨(R u68 Z170 68),Z3500,Z7232,(R u68 Z170 68)⟩,⟨(R u68 Z1010 68),Z4446,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1761,(R Z5435 u91 91),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6500,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z387,Z3725,Z7457,Z387⟩,⟨(R u120 Z1224 120),(R Z4904 u87 87),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1948,Z5629,Z1948,Z1948⟩,⟨(R u117 Z2784 117),Z6738,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u77 Z639 77),Z3884,Z7627,(R u77 Z639 77)⟩,⟨(R Z1445 u91 91),Z5075,(R Z1445 u91 91),(R Z1445 u91 91)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5852 u48 48) u112 112),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2974 121),Z6910,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3323,Z7098,(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R (R Z4288 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1614,(R (R (R Z5295 u48 48) u87 87) u112 112),Z1614,Z1614⟩,⟨(R u77 Z2336 77),Z6306,(R u77 Z2336 77),(R u77 Z2336 77)⟩⟩,⟨⟨Z228,Z3566,Z7254,Z228⟩,⟨Z1090,Z4510,Z1090,Z1090⟩,⟨Z1808,(R Z5482 u91 91),Z1808,Z1808⟩,⟨Z2639,Z6545,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z478 78),Z3753,Z7492,(R u78 Z478 78)⟩,⟨Z1299,Z4938,Z1299,Z1299⟩,⟨Z1976,(R (R Z5680 u48 48) u112 112),Z1976,Z1976⟩,⟨(R u117 Z2843 117),Z6787,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z691 78),Z4072,Z7690,(R u78 Z691 78)⟩,⟨Z1504,Z5114,Z1504,Z1504⟩,⟨(R u106 Z2175 106),Z5989,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3012 57),Z6947,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3376,Z7132,(R u68 (R u65 Z63 65) 68)⟩,⟨Z913,(R Z4334 u91 91),Z913,Z913⟩,⟨Z1637,Z5331,Z1637,Z1637⟩,⟨Z2401,Z6364,Z2401,Z2401⟩⟩,⟨⟨Z301,Z3595,Z7399,Z301⟩,⟨Z1121,Z4644,Z1121,Z1121⟩,⟨(R u4 Z1838 4),Z5515,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2726 53),Z6590,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z546,Z3797,Z7528,Z546⟩,⟨Z1339,Z4990,Z1339,Z1339⟩,⟨Z2010,Z5731,Z2010,Z2010⟩,⟨(R u57 Z2920 57),Z6830,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z723,Z4144,Z7720,Z723⟩,⟨Z1533,(R (R Z5165 u48 48) u112 112),Z1533,Z1533⟩,⟨Z2196,Z6061,Z2196,Z2196⟩,⟨Z3072,Z6983,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3427,Z7198,(R u4 Z154 4)⟩,⟨(R (R Z969 u87 87) u91 91),Z4380,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u65 Z1692 65),(R (R Z5398 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2443,Z6422,Z2443,Z2443⟩⟩,⟨⟨(R u4 Z345 4),Z3651,(R Z7432 u116 116),(R u4 Z345 4)⟩,⟨Z1155,Z4676,Z1155,Z1155⟩,⟨(R u117 Z1909 117),(R (R Z5567 u48 48) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2747 117),(R Z6666 u116 116),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3841,Z7584,(R u68 Z586 68)⟩,⟨Z1407,(R (R Z5037 u48 48) u112 112),Z1407,Z1407⟩,⟨Z2031,(R (R Z5817 u48 48) u112 112),Z2031,Z2031⟩,⟨(R u121 Z2938 121),(R Z6876 u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u77 Z743 77),(R Z4192 u87 87),Z7756,(R u77 Z743 77)⟩,⟨Z1556,(R (R Z5208 u87 87) u91 91),Z1556,Z1556⟩,⟨Z2233,Z6126,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7019,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3259 u128 128),Z7073,(R u1 Z12 1)⟩,⟨(R u78 Z787 78),(R Z4246 u87 87),Z7827,(R u78 Z787 78)⟩,⟨Z1595,(R Z5252 u87 87),Z1595,Z1595⟩,⟨(R u106 Z2284 106),Z6200,(R u106 Z2284 106),(R u106 Z2284 106)⟩⟩,⟨⟨(R u68 Z174 68),Z3527,Z7239,(R u68 Z174 68)⟩,⟨(R u53 Z1032 53),Z4458,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1782,(R Z5442 u91 91),Z1782,Z1782⟩,⟨Z2581,Z6514,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z421 65),Z3730,Z7464,(R u65 Z421 65)⟩,⟨Z1235,(R (R Z4914 u48 48) u112 112),Z1235,Z1235⟩,⟨Z1957,(R (R Z5635 u48 48) u112 112),Z1957,Z1957⟩,⟨(R u117 Z2788 117),Z6751,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 (R u77 Z679 77) 78),(R Z3915 u91 91),Z7643,(R u78 (R u77 Z679 77) 78)⟩,⟨(R Z1470 u13 13),(R (R Z5081 u48 48) u112 112),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u121 Z2121 121),Z5866,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6915 u116 116),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3337,Z7114,(R u65 Z29 65)⟩,⟨Z882,Z4296,Z882,Z882⟩,⟨Z1618,(R Z5310 u87 87),Z1618,Z1618⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6316,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩⟩,⟨⟨Z251,Z3575,Z7262,Z251⟩,⟨Z1101,Z4536,Z1101,Z1101⟩,⟨Z1816,(R (R (R Z5491 u48 48) u91 91) u112 112),Z1816,Z1816⟩,⟨(R Z2662 u116 116),Z6554,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z493,Z3778,Z7502,Z493⟩,⟨Z1310,Z4951,Z1310,Z1310⟩,⟨Z1984,(R (R Z5687 u48 48) u112 112),Z1984,Z1984⟩,⟨(R u120 Z2901 120),Z6793,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u78 Z696 78),Z4104,Z7694,(R u78 Z696 78)⟩,⟨Z1511,Z5121,Z1511,Z1511⟩,⟨(R u106 Z2180 106),Z6006,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z3026 121),Z6951,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3385,Z7141,(R u4 (R u1 Z89 1) 4)⟩,⟨Z917,(R (R (R Z4343 u48 48) u91 91) u112 112),Z917,Z917⟩,⟨Z1644,Z5337,Z1644,Z1644⟩,⟨Z2415,Z6374,Z2415,Z2415⟩⟩,⟨⟨Z306,Z3613,Z7407,Z306⟩,⟨Z1126,(R (R Z4654 u48 48) u112 112),Z1126,Z1126⟩,⟨(R u68 Z1857 68),Z5526,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2732 53),Z6606,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3803,Z7536,(R u4 Z555 4)⟩,⟨Z1349,Z5003,Z1349,Z1349⟩,⟨Z2016,(R (R Z5736 u48 48) u112 112),Z2016,Z2016⟩,⟨(R u57 Z2926 57),Z6835,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z730,(R (R Z4162 u48 48) u112 112),(R Z7730 u116 116),Z730⟩,⟨Z1537,(R (R Z5176 u48 48) u112 112),Z1537,Z1537⟩,⟨Z2207,Z6070,Z2207,Z2207⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z6990 u116 116),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3467,Z7204,(R u4 Z158 4)⟩,⟨(R u4 Z978 4),Z4400,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1706,Z5406,Z1706,Z1706⟩,⟨Z2447,Z6450,Z2447,Z2447⟩⟩,⟨⟨(R u4 Z352 4),Z3682,Z7439,(R u4 Z352 4)⟩,⟨Z1185,Z4690,Z1185,Z1185⟩,⟨(R u117 Z1917 117),Z5574,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2752 117),Z6690,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3868,Z7590,(R u68 Z592 68)⟩,⟨Z1420,Z5048,Z1420,Z1420⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z5822 u48 48) u112 112),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z2942 121),Z6887,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u77 Z747 77),(R Z4200 u87 87),(R Z7761 u116 116),(R u77 Z747 77)⟩,⟨Z1561,(R (R Z5220 u87 87) u91 91),Z1561,Z1561⟩,⟨Z2238,Z6138,Z2238,Z2238⟩,⟨(R u64 Z3172 64),(R Z7034 u116 116),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3265 64),Z7083,(R u1 Z16 1)⟩,⟨(R Z809 u112 112),(R Z4254 u91 91),(R Z7849 u116 116),(R Z809 u112 112)⟩,⟨(R Z1603 u87 87),(R Z5277 u87 87),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2316,Z6214,Z2316,Z2316⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3538,Z7245,(R u77 (R u65 Z206 65) 77)⟩,⟨(R u117 Z1059 117),Z4470,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1790,(R Z5449 u91 91),Z1790,Z1790⟩,⟨(R Z2607 u116 116),Z6534,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z3737,Z7475,(R u65 Z428 65)⟩,⟨(R u57 Z1251 57),(R Z4923 u87 87),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1965,Z5641,Z1965,Z1965⟩,⟨(R u53 Z2818 53),Z6755,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 (R u77 Z683 77) 78),Z3963,Z7648,(R u78 (R u77 Z683 77) 78)⟩,⟨(R u77 Z1476 77),(R (R (R Z5095 u48 48) u91 91) u112 112),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u106 Z2163 106),Z5954,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6935,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3352,Z7120,(R u65 Z33 65)⟩,⟨Z890,Z4312,Z890,Z890⟩,⟨(R u64 Z1622 64),(R Z5315 u91 91),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u106 Z2380 106),Z6330,(R u106 Z2380 106),(R u106 Z2380 106)⟩⟩,⟨⟨Z264,Z3582,Z7275,Z264⟩,⟨Z1108,(R (R Z4596 u48 48) u112 112),Z1108,Z1108⟩,⟨(R u4 Z1825 4),(R Z5496 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2688 u56 56),(R Z6562 u116 116),(R Z2688 u56 56),(R Z2688 u56 56)⟩⟩,⟨⟨Z515,Z3784,Z7513,Z515⟩,⟨Z1325,(R Z4960 u91 91),Z1325,Z1325⟩,⟨Z1998,(R (R Z5692 u48 48) u112 112),Z1998,Z1998⟩,⟨(R (R u120 Z2909 120) u128 128),Z6803,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨Z705,(R Z4122 u87 87),Z7701,Z705⟩,⟨(R Z1521 u14 14),Z5126,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R u106 Z2185 106),(R Z6022 u116 116),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z3037 121),Z6961,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3413,Z7189,(R u68 (R u65 Z115 65) 68)⟩,⟨Z938,(R Z4352 u91 91),Z938,Z938⟩,⟨(R Z1654 u128 128),Z5350,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2419,Z6402,Z2419,Z2419⟩⟩,⟨⟨(R Z330 u87 87),Z3635,Z7414,(R Z330 u87 87)⟩,⟨Z1135,(R (R Z4666 u48 48) u112 112),Z1135,Z1135⟩,⟨(R u53 Z1874 53),Z5539,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2738 117),(R Z6622 u116 116),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3809,Z7568,(R u4 Z563 4)⟩,⟨Z1366,Z5011,Z1366,Z1366⟩,⟨Z2023,Z5790,Z2023,Z2023⟩,⟨(R u121 Z2930 121),Z6843,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u77 Z734 77),Z4170,Z7736,(R u77 Z734 77)⟩,⟨(R u78 Z1542 78),Z5185,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2215,Z6086,Z2215,Z2215⟩,⟨(R (R Z3104 u116 116) u128 128),Z6998,(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3472,Z7216,(R u68 Z162 68)⟩,⟨(R u4 Z986 4),Z4414,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1736 u42 42),Z5416,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2451 u112 112),Z6466,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u68 Z366 68),Z3690,Z7444,(R u68 Z366 68)⟩,⟨(R Z1205 u56 56),Z4704,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1931,(R (R Z5591 u48 48) u112 112),Z1931,Z1931⟩,⟨(R u53 Z2760 53),Z6717,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 (R u77 Z628 77) 78),Z3876,(R Z7595 u116 116),(R u78 (R u77 Z628 77) 78)⟩,⟨Z1435,(R Z5060 u87 87),Z1435,Z1435⟩,⟨(R u120 Z2062 120),(R (R Z5840 u48 48) u112 112),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z2946,Z6897,Z2946,Z2946⟩⟩,⟨⟨Z751,(R Z4212 u87 87),Z7779,Z751⟩,⟨Z1565,(R Z5232 u87 87),Z1565,Z1565⟩,⟨Z2242,Z6154,Z2242,Z2242⟩,⟨(R Z3205 u128 128),Z7042,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R (R Z3289 u48 48) u56 56) 64),Z7091,(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z4264,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1609,(R Z5286 u87 87),Z1609,Z1609⟩,⟨(R Z2321 u13 13),(R Z6226 u116 116),(R Z2321 u13 13),(R Z2321 u13 13)⟩⟩,⟨⟨(R u65 Z213 65),Z3546,Z7250,(R u65 Z213 65)⟩,⟨Z1076,Z4491,Z1076,Z1076⟩,⟨Z1796,(R Z5473 u91 91),Z1796,Z1796⟩,⟨Z2613,Z6540,Z2613,Z2613⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3743,Z7483,(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1279 121),(R Z4932 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1972,Z5650,Z1972,Z1972⟩,⟨(R u53 Z2822 53),Z6781,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 (R u77 Z687 77) 78),(R Z4056 u87 87),(R Z7680 u116 116),(R u78 (R u77 Z687 77) 78)⟩,⟨Z1495,Z5106,Z1495,Z1495⟩,⟨(R u106 Z2169 106),Z5974,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z3002 57),Z6942,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3359,Z7124,(R u4 (R u1 Z37 1) 4)⟩,⟨Z901,(R Z4320 u91 91),Z901,Z901⟩,⟨(R u64 Z1626 64),(R Z5326 u91 91),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u106 Z2391 106),Z6350,(R u106 Z2391 106),(R u106 Z2391 106)⟩⟩,⟨⟨Z277,Z3589,(R Z7285 u116 116),Z277⟩,⟨Z1116,(R (R Z4623 u48 48) u112 112),Z1116,Z1116⟩,⟨(R u4 Z1833 4),(R Z5508 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2722 53),Z6576,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z541,Z3792,Z7522,Z541⟩,⟨Z1335,Z4976,Z1335,Z1335⟩,⟨Z2004,(R (R Z5718 u48 48) u112 112),Z2004,Z2004⟩,⟨(R u57 Z2916 57),Z6820,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z713,Z4134,Z7708,Z713⟩,⟨(R u78 Z1529 78),Z5145,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2189,Z6046,Z2189,Z2189⟩,⟨Z3068,Z6978,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3420,Z7193,(R u4 Z145 4)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z4366 u91 91),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R Z1658 u128 128),Z5371,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2438,Z6412,Z2438,Z2438⟩⟩,⟨⟨(R u4 Z335 4),Z3644,Z7427,(R u4 Z335 4)⟩,⟨Z1148,(R (R Z4670 u48 48) u112 112),Z1148,Z1148⟩,⟨(R u117 Z1900 117),(R (R Z5559 u48 48) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2742 117),Z6642,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3835,Z7575,(R u68 Z577 68)⟩,⟨Z1396,Z5028,Z1396,Z1396⟩,⟨Z2027,(R (R Z5797 u48 48) u112 112),Z2027,Z2027⟩,⟨(R u121 Z2934 121),Z6853,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z738,Z4184,Z7745,Z738⟩,⟨Z1548,Z5192,Z1548,Z1548⟩,⟨Z2222,Z6110,Z2222,Z2222⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7005,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3491,Z7224,(R u68 Z166 68)⟩,⟨(R u68 Z999 68),Z4424,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z1746 106),(R Z5423 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6486 u116 116),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z373 68),Z3718,Z7453,(R u68 Z373 68)⟩,⟨Z1219,Z4726,Z1219,Z1219⟩,⟨Z1939,(R (R Z5601 u48 48) u112 112),Z1939,Z1939⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6722,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u78 (R u77 Z633 77) 78),Z3880,Z7601,(R u78 (R u77 Z633 77) 78)⟩,⟨(R Z1441 u91 91),(R Z5071 u87 87),(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨(R Z2078 u112 112),(R (R Z5845 u48 48) u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2951 57),Z6905,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z766,(R (R (R Z4226 u48 48) u87 87) u112 112),Z7788,Z766⟩,⟨Z1569,(R Z5239 u87 87),Z1569,Z1569⟩,⟨(R Z2266 u42 42),Z6178,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3209,Z7046,Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3256,(R Z7051 u116 116),(R u1 Z7 1)⟩,⟨(R Z783 u48 48),(R Z4236 u87 87),Z7805,(R Z783 u48 48)⟩,⟨Z1582,(R Z5247 u87 87),Z1582,Z1582⟩,⟨(R u106 Z2272 106),Z6193,(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨(R u68 Z171 68),Z3501,Z7235,(R u68 Z171 68)⟩,⟨(R u68 Z1013 68),Z4448,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1765,(R (R (R Z5436 u48 48) u91 91) u112 112),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6502,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3726,Z7458,(R u1 Z389 1)⟩,⟨(R u120 Z1226 120),Z4905,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1949,Z5630,Z1949,Z1949⟩,⟨(R u117 Z2785 117),Z6745,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u77 Z641 77),Z3885,Z7633,(R u77 Z641 77)⟩,⟨Z1446,Z5076,Z1446,Z1446⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5854,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6912,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3331,Z7103,(R u65 Z26 65)⟩,⟨Z859,Z4290,Z859,Z859⟩,⟨(R u64 Z1615 64),(R (R (R Z5296 u48 48) u87 87) u112 112),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2342,Z6309,Z2342,Z2342⟩⟩,⟨⟨Z244,Z3568,(R Z7255 u116 116),Z244⟩,⟨Z1093,Z4512,Z1093,Z1093⟩,⟨Z1813,(R Z5486 u91 91),Z1813,Z1813⟩,⟨Z2658,Z6546,Z2658,Z2658⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3756,Z7494,(R u106 (R u78 Z479 78) 106)⟩,⟨Z1300,(R (R Z4945 u48 48) u112 112),Z1300,Z1300⟩,⟨Z1977,Z5681,Z1977,Z1977⟩,⟨(R u117 Z2844 117),Z6789,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z692 78),Z4080,Z7691,(R u78 Z692 78)⟩,⟨Z1505,Z5115,Z1505,Z1505⟩,⟨(R u106 Z2176 106),Z5990,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3013 57),Z6948,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3380,Z7133,(R u68 (R u65 Z64 65) 68)⟩,⟨Z914,(R Z4336 u91 91),Z914,Z914⟩,⟨Z1638,Z5332,Z1638,Z1638⟩,⟨Z2412,Z6366,Z2412,Z2412⟩⟩,⟨⟨Z302,Z3596,Z7400,Z302⟩,⟨Z1123,Z4648,Z1123,Z1123⟩,⟨(R u68 Z1848 68),Z5519,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2728 53),Z6592,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3799,Z7531,(R u4 Z548 4)⟩,⟨Z1340,(R (R Z4995 u48 48) u112 112),Z1340,Z1340⟩,⟨Z2011,(R (R Z5732 u48 48) u112 112),Z2011,Z2011⟩,⟨(R u57 Z2921 57),Z6831,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z724,Z4146,(R Z7721 u116 116),Z724⟩,⟨(R u78 Z1534 78),(R (R Z5172 u48 48) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2198,Z6062,Z2198,Z2198⟩,⟨Z3088,Z6987,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3430,Z7199,(R u4 Z155 4)⟩,⟨Z970,(R (R Z4394 u48 48) u112 112),Z970,Z970⟩,⟨(R u65 Z1698 65),(R (R Z5400 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2444,Z6426,Z2444,Z2444⟩⟩,⟨⟨(R u4 Z346 4),Z3671,Z7434,(R u4 Z346 4)⟩,⟨Z1182,Z4682,Z1182,Z1182⟩,⟨(R u117 Z1911 117),(R (R Z5569 u48 48) u112 112),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2748 117),Z6678,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3854,(R Z7586 u116 116),(R u68 Z587 68)⟩,⟨Z1409,(R (R Z5039 u48 48) u112 112),Z1409,Z1409⟩,⟨(R (R Z2051 u48 48) u56 56),(R (R Z5818 u48 48) u112 112),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u121 Z2939 121),Z6878,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u77 Z744 77),(R (R Z4194 u87 87) u91 91),(R Z7757 u116 116),(R u77 Z744 77)⟩,⟨Z1557,(R (R Z5209 u87 87) u91 91),Z1557,Z1557⟩,⟨Z2234,Z6129,Z2234,Z2234⟩,⟨Z3158,Z7023,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3260 u128 128),Z7077,(R u1 Z13 1)⟩,⟨Z790,(R Z4248 u87 87),Z7837,Z790⟩,⟨(R (R Z1600 u87 87) u91 91),(R Z5256 u87 87),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R Z2293 u112 112),Z6202,(R Z2293 u112 112),(R Z2293 u112 112)⟩⟩,⟨⟨Z175,Z3530,Z7242,Z175⟩,⟨(R u53 Z1038 53),Z4464,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1787,(R Z5443 u91 91),Z1787,Z1787⟩,⟨Z2582,Z6518,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z422 65),Z3732,(R Z7466 u116 116),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z4916,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1961,(R (R Z5636 u48 48) u112 112),Z1961,Z1961⟩,⟨(R u117 Z2789 117),Z6752,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 (R u77 Z680 77) 78),Z3927,Z7645,(R u78 (R u77 Z680 77) 78)⟩,⟨(R Z1471 u13 13),Z5087,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u121 Z2123 121),Z5867,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2979 121),Z6932,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3339,Z7115,(R u65 Z30 65)⟩,⟨Z885,Z4302,Z885,Z885⟩,⟨(R u64 Z1619 64),(R Z5311 u87 87),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6318,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩⟩,⟨⟨(R Z254 u14 14),Z3577,(R Z7263 u116 116),(R Z254 u14 14)⟩,⟨Z1103,Z4546,Z1103,Z1103⟩,⟨Z1817,(R (R (R Z5492 u48 48) u91 91) u112 112),Z1817,Z1817⟩,⟨Z2665,Z6557,Z2665,Z2665⟩⟩,⟨⟨Z500,Z3780,Z7503,Z500⟩,⟨Z1311,(R Z4952 u91 91),Z1311,Z1311⟩,⟨Z1986,(R (R Z5688 u48 48) u112 112),Z1986,Z1986⟩,⟨(R (R u120 (R Z2906 u116 116) 120) u128 128),Z6796,(R (R u120 (R Z2906 u116 116) 120) u128 128),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u78 Z697 78),Z4114,(R Z7695 u116 116),(R u78 Z697 78)⟩,⟨Z1513,Z5122,Z1513,Z1513⟩,⟨(R u106 Z2182 106),Z6010,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z3027 121),Z6952,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3386,Z7142,(R u4 (R u1 Z90 1) 4)⟩,⟨Z922,(R (R (R Z4344 u48 48) u91 91) u112 112),Z922,Z922⟩,⟨Z1646,Z5339,Z1646,Z1646⟩,⟨Z2416,Z6378,Z2416,Z2416⟩⟩,⟨⟨Z316,Z3620,Z7408,Z316⟩,⟨Z1127,(R (R Z4656 u48 48) u112 112),Z1127,Z1127⟩,⟨(R u68 Z1859 68),Z5529,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),Z6610,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3805,Z7549,(R u4 Z557 4)⟩,⟨Z1358,Z5004,Z1358,Z1358⟩,⟨Z2018,(R (R Z5737 u48 48) u112 112),Z2018,Z2018⟩,⟨(R u57 Z2927 57),Z6836,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z731 u13 13),(R (R Z4164 u48 48) u112 112),Z7733,(R Z731 u13 13)⟩,⟨(R u78 Z1538 78),(R (R Z5177 u48 48) u112 112),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2210,Z6074,Z2210,Z2210⟩,⟨(R Z3101 u128 128),Z6992,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3469,Z7205,(R u68 Z159 68)⟩,⟨(R u4 Z980 4),Z4404,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1712,Z5407,Z1712,Z1712⟩,⟨(R Z2448 u112 112),Z6453,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u4 Z353 4),Z3683,Z7440,(R u4 Z353 4)⟩,⟨Z1187,Z4692,Z1187,Z1187⟩,⟨Z1919,Z5576,Z1919,Z1919⟩,⟨Z2753,(R Z6694 u116 116),Z2753,Z2753⟩⟩,⟨⟨Z595,Z3873,Z7592,Z595⟩,⟨Z1431,(R Z5057 u87 87),Z1431,Z1431⟩,⟨(R (R Z2056 u48 48) u56 56),Z5830,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u121 Z2943 121),Z6890,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z748,(R Z4202 u87 87),Z7763,Z748⟩,⟨Z1562,(R (R Z5221 u87 87) u91 91),Z1562,Z1562⟩,⟨Z2239,Z6142,Z2239,Z2239⟩,⟨(R u64 Z3173 64),Z7038,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u64 Z3268 64),Z7084,(R u1 Z17 1)⟩,⟨Z811,Z4258,Z811,Z811⟩,⟨(R (R Z1604 u87 87) u91 91),(R (R (R Z5278 u48 48) u87 87) u112 112),(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,⟨(R Z2318 u13 13),Z6218,(R Z2318 u13 13),(R Z2318 u13 13)⟩⟩,⟨⟨(R u65 Z207 65),Z3539,(R Z7246 u116 116),(R u65 Z207 65)⟩,⟨(R u117 Z1067 117),Z4472,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1791,(R Z5452 u91 91),Z1791,Z1791⟩,⟨(R Z2608 u116 116),Z6536,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z3738,Z7476,(R u77 (R u65 Z430 65) 77)⟩,⟨(R u121 Z1268 121),(R Z4925 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1968,Z5644,Z1968,Z1968⟩,⟨(R u53 Z2819 53),Z6761,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 (R u77 Z684 77) 78),Z4050,Z7649,(R u78 (R u77 Z684 77) 78)⟩,⟨(R u77 Z1481 77),(R Z5100 u91 91),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u106 Z2164 106),Z5958,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2999,Z6936,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,Z7121,(R u65 Z34 65)⟩,⟨Z895,(R Z4314 u91 91),Z895,Z895⟩,⟨Z1623,(R Z5319 u91 91),Z1623,Z1623⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6334,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩⟩,⟨⟨(R u78 Z268 78),Z3583,Z7279,(R u78 Z268 78)⟩,⟨Z1113,Z4604,Z1113,Z1113⟩,⟨(R u4 Z1827 4),(R Z5500 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2690,(R Z6564 u116 116),Z2690,Z2690⟩⟩,⟨⟨Z517,Z3786,Z7515,Z517⟩,⟨Z1326,Z4967,Z1326,Z1326⟩,⟨Z2001,Z5696,Z2001,Z2001⟩,⟨(R (R u120 (R Z2910 u116 116) 120) u128 128),Z6808,(R (R u120 (R Z2910 u116 116) 120) u128 128),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩⟩,⟨⟨Z710,(R Z4124 u87 87),Z7702,Z710⟩,⟨(R Z1523 u14 14),(R (R Z5131 u48 48) u112 112),(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨(R u106 Z2186 106),Z6030,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z3039 121),Z6967,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3415,Z7190,(R u68 (R u65 Z116 65) 68)⟩,⟨Z940,(R Z4358 u91 91),Z940,Z940⟩,⟨(R Z1655 u128 128),(R (R Z5356 u48 48) u112 112),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2420,Z6406,Z2420,Z2420⟩⟩,⟨⟨(R Z332 u87 87),Z3639,(R Z7421 u116 116),(R Z332 u87 87)⟩,⟨Z1137,(R (R Z4667 u48 48) u112 112),Z1137,Z1137⟩,⟨(R u53 Z1879 53),(R (R Z5552 u48 48) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2739 117),Z6630,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3823,Z7569,(R u4 Z564 4)⟩,⟨Z1367,Z5021,Z1367,Z1367⟩,⟨Z2024,Z5794,Z2024,Z2024⟩,⟨(R u121 Z2931 121),Z6845,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u77 Z735 77),Z4172,Z7737,(R u77 Z735 77)⟩,⟨(R u78 Z1543 78),Z5186,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2216,Z6090,Z2216,Z2216⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7002,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3475,Z7217,(R u68 Z163 68)⟩,⟨(R u4 Z987 4),Z4416,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z1740 106),Z5417,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2452 u112 112),Z6470,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u68 Z367 68),Z3691,Z7449,(R u68 Z367 68)⟩,⟨(R Z1206 u56 56),Z4706,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1933,Z5593,Z1933,Z1933⟩,⟨(R u53 Z2761 53),Z6718,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 (R u77 Z629 77) 78),Z3877,Z7597,(R u78 (R u77 Z629 77) 78)⟩,⟨Z1436,(R Z5065 u87 87),Z1436,Z1436⟩,⟨(R u120 Z2066 120),(R (R Z5841 u48 48) u112 112),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2947 57),Z6898,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z756,(R Z4218 u87 87),Z7784,Z756⟩,⟨Z1566,(R Z5233 u87 87),Z1566,Z1566⟩,⟨Z2250,Z6158,Z2250,Z2250⟩,⟨(R Z3206 u128 128),Z7043,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,Z7092,(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z4270,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 Z1610 64),(R Z5290 u87 87),(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨(R u77 Z2325 77),Z6294,(R u77 Z2325 77),(R u77 Z2325 77)⟩⟩,⟨⟨(R u65 Z214 65),Z3548,Z7251,(R u65 Z214 65)⟩,⟨Z1084,Z4493,Z1084,Z1084⟩,⟨Z1799,(R (R (R Z5474 u48 48) u91 91) u112 112),Z1799,Z1799⟩,⟨Z2623,Z6541,Z2623,Z2623⟩⟩,⟨⟨(R Z464 u42 42),Z3745,(R Z7486 u116 116),(R Z464 u42 42)⟩,⟨(R u121 Z1280 121),(R Z4934 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1973,(R (R Z5656 u48 48) u112 112),Z1973,Z1973⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6782,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u78 (R u77 Z688 77) 78),Z4058,Z7682,(R u78 (R u77 Z688 77) 78)⟩,⟨Z1500,(R (R Z5108 u48 48) u112 112),Z1500,Z1500⟩,⟨(R u106 Z2171 106),Z5978,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3003 57),Z6943,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3372,Z7125,(R u4 (R u1 Z38 1) 4)⟩,⟨Z903,(R Z4322 u91 91),Z903,Z903⟩,⟨Z1633,Z5327,Z1633,Z1633⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6358,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩⟩,⟨⟨Z281,Z3591,Z7287,Z281⟩,⟨Z1117,(R (R Z4624 u48 48) u112 112),Z1117,Z1117⟩,⟨(R u4 Z1834 4),Z5509,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2723 53),Z6578,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3793,Z7523,(R Z543 u91 91)⟩,⟨Z1336,Z4977,Z1336,Z1336⟩,⟨Z2005,Z5723,Z2005,Z2005⟩,⟨(R u57 Z2917 57),Z6825,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z714,Z4136,Z7715,Z714⟩,⟨Z1530,Z5146,Z1530,Z1530⟩,⟨Z2190,Z6050,Z2190,Z2190⟩,⟨(R u64 Z3069 64),Z6979,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3422,Z7194,(R u4 Z147 4)⟩,⟨(R Z966 u87 87),(R Z4368 u91 91),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u1 Z1663 1),(R (R Z5383 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2439,Z6414,Z2439,Z2439⟩⟩,⟨⟨(R u4 Z339 4),Z3645,Z7429,(R u4 Z339 4)⟩,⟨Z1151,(R (R Z4671 u48 48) u112 112),Z1151,Z1151⟩,⟨(R u117 Z1903 117),Z5563,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2743 117),(R Z6646 u116 116),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3837,Z7578,(R u68 Z580 68)⟩,⟨Z1398,(R (R Z5029 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2028,(R (R Z5799 u48 48) u112 112),Z2028,Z2028⟩,⟨(R u121 Z2935 121),Z6860,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z740,Z4186,(R Z7746 u116 116),Z740⟩,⟨Z1553,(R (R Z5193 u87 87) u91 91),Z1553,Z1553⟩,⟨Z2223,Z6114,Z2223,Z2223⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7006,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3493,(R Z7225 u116 116),(R u68 Z167 68)⟩,⟨(R u68 Z1002 68),Z4436,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z1749 106),(R (R (R Z5424 u48 48) u91 91) u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6493,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),Z3719,Z7454,(R u68 Z377 68)⟩,⟨(R u120 Z1221 120),Z4728,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1942,(R (R Z5618 u48 48) u112 112),Z1942,Z1942⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6728,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u78 (R u77 Z634 77) 78),Z3881,Z7602,(R u78 (R u77 Z634 77) 78)⟩,⟨(R Z1442 u91 91),(R Z5072 u87 87),(R Z1442 u91 91),(R Z1442 u91 91)⟩,⟨Z2083,(R (R Z5846 u48 48) u112 112),Z2083,Z2083⟩,⟨(R u57 Z2953 57),Z6906,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z779 u14 14),(R (R (R Z4228 u48 48) u87 87) u112 112),(R Z7789 u116 116),(R Z779 u14 14)⟩,⟨Z1570,(R (R (R Z5240 u48 48) u87 87) u112 112),Z1570,Z1570⟩,⟨(R Z2267 u48 48),Z6182,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3211,Z7047,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3257,Z7070,(R u1 Z8 1)⟩,⟨(R (R Z784 u14 14) u48 48),(R Z4242 u87 87),Z7812,(R (R Z784 u14 14) u48 48)⟩,⟨Z1583,(R Z5250 u87 87),Z1583,Z1583⟩,⟨Z2276,Z6194,Z2276,Z2276⟩⟩,⟨⟨(R u68 Z172 68),Z3503,(R Z7236 u116 116),(R u68 Z172 68)⟩,⟨Z1023,Z4450,Z1023,Z1023⟩,⟨Z1770,(R Z5440 u91 91),Z1770,Z1770⟩,⟨Z2560,Z6506,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z415 65),Z3727,(R Z7459 u116 116),(R u65 Z415 65)⟩,⟨(R u120 Z1228 120),Z4907,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1951,(R (R Z5632 u48 48) u112 112),Z1951,Z1951⟩,⟨(R u117 Z2786 117),Z6749,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u77 Z644 77),Z3886,Z7639,(R u77 Z644 77)⟩,⟨Z1447,Z5077,Z1447,Z1447⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5856,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2976 121),Z6913,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3333,Z7107,(R u65 Z27 65)⟩,⟨Z864,Z4292,Z864,Z864⟩,⟨(R u64 Z1616 64),(R (R (R Z5297 u48 48) u87 87) u112 112),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2348,Z6310,Z2348,Z2348⟩⟩,⟨⟨(R Z249 u14 14),Z3570,Z7260,(R Z249 u14 14)⟩,⟨Z1098,(R (R Z4528 u48 48) u112 112),Z1098,Z1098⟩,⟨Z1814,(R (R (R Z5488 u48 48) u91 91) u112 112),Z1814,Z1814⟩,⟨(R Z2660 u116 116),Z6549,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u106 Z482 106),Z3763,(R Z7499 u116 116),(R u106 Z482 106)⟩,⟨Z1302,Z4947,Z1302,Z1302⟩,⟨Z1978,Z5682,Z1978,Z1978⟩,⟨(R u117 Z2846 117),Z6790,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4096 u48 48) u112 112),Z7692,(R u78 Z693 78)⟩,⟨Z1507,Z5118,Z1507,Z1507⟩,⟨(R u106 Z2177 106),Z5998,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3014 57),Z6949,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3382,Z7134,(R u68 (R u65 Z65 65) 68)⟩,⟨Z915,(R Z4338 u91 91),Z915,Z915⟩,⟨Z1640,(R (R Z5333 u48 48) u112 112),Z1640,Z1640⟩,⟨Z2413,Z6368,Z2413,Z2413⟩⟩,⟨⟨Z303,Z3601,Z7401,Z303⟩,⟨Z1124,(R (R Z4650 u48 48) u112 112),Z1124,Z1124⟩,⟨(R u68 Z1851 68),Z5520,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2729 53),(R Z6594 u116 116),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3800,Z7533,(R u4 Z551 4)⟩,⟨Z1346,Z4997,Z1346,Z1346⟩,⟨Z2012,(R (R Z5733 u48 48) u112 112),Z2012,Z2012⟩,⟨(R u57 Z2922 57),Z6833,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z725,Z4154,Z7724,Z725⟩,⟨Z1535,(R (R Z5173 u48 48) u112 112),Z1535,Z1535⟩,⟨Z2199,Z6065,Z2199,Z2199⟩,⟨Z3094,Z6988,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3462,(R Z7200 u116 116),(R u4 Z156 4)⟩,⟨(R u4 Z973 4),(R (R Z4396 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1700 65),(R (R Z5401 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2445,Z6430,Z2445,Z2445⟩⟩,⟨⟨(R u4 Z347 4),Z3675,Z7435,(R u4 Z347 4)⟩,⟨Z1183,Z4686,Z1183,Z1183⟩,⟨(R u117 Z1913 117),(R (R Z5570 u48 48) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2750 117),(R Z6682 u116 116),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3861,Z7588,(R u68 Z589 68)⟩,⟨Z1415,(R (R Z5040 u48 48) u112 112),Z1415,Z1415⟩,⟨(R Z2052 u48 48),(R (R Z5820 u48 48) u112 112),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2940 121),Z6884,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u77 Z745 77),(R (R Z4196 u87 87) u91 91),Z7759,(R u77 Z745 77)⟩,⟨Z1558,(R (R Z5210 u87 87) u91 91),Z1558,Z1558⟩,⟨Z2236,Z6130,Z2236,Z2236⟩,⟨(R u64 Z3170 64),Z7028,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3261 u128 128),Z7078,(R u1 Z14 1)⟩,⟨(R u78 Z796 78),(R Z4250 u87 87),Z7843,(R u78 Z796 78)⟩,⟨(R (R Z1601 u87 87) u91 91),(R (R (R Z5261 u48 48) u87 87) u112 112),(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨Z2295,Z6206,Z2295,Z2295⟩⟩,⟨⟨(R u1 Z176 1),Z3531,Z7243,(R u1 Z176 1)⟩,⟨(R u117 Z1056 117),Z4466,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1788,(R Z5446 u91 91),Z1788,Z1788⟩,⟨Z2585,(R Z6526 u116 116),Z2585,Z2585⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z3733,Z7470,(R u77 (R u65 Z424 65) 77)⟩,⟨(R u57 Z1242 57),Z4919,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1962,(R (R Z5637 u48 48) u112 112),Z1962,Z1962⟩,⟨Z2806,Z6753,Z2806,Z2806⟩⟩,⟨⟨(R u78 (R u77 Z681 77) 78),(R (R Z3946 u48 48) u112 112),Z7646,(R u78 (R u77 Z681 77) 78)⟩,⟨(R Z1472 u13 13),(R Z5088 u91 91),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u121 Z2125 121),Z5872,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6933,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,Z7118,(R u65 Z31 65)⟩,⟨Z887,Z4308,Z887,Z887⟩,⟨Z1620,(R Z5312 u87 87),Z1620,Z1620⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6322,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩⟩,⟨⟨(R u78 Z262 78),Z3578,Z7269,(R u78 Z262 78)⟩,⟨Z1104,Z4548,Z1104,Z1104⟩,⟨Z1818,(R (R (R Z5493 u48 48) u91 91) u112 112),Z1818,Z1818⟩,⟨Z2668,Z6558,Z2668,Z2668⟩⟩,⟨⟨Z512,Z3782,Z7509,Z512⟩,⟨Z1313,(R Z4954 u91 91),Z1313,Z1313⟩,⟨Z1990,(R (R Z5690 u48 48) u112 112),Z1990,Z1990⟩,⟨(R (R u120 (R Z2907 u116 116) 120) u128 128),Z6797,(R (R u120 (R Z2907 u116 116) 120) u128 128),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u78 Z698 78),Z4116,Z7697,(R u78 Z698 78)⟩,⟨Z1515,Z5124,Z1515,Z1515⟩,⟨(R u106 Z2183 106),Z6014,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z3028 121),Z6956,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3390,(R Z7143 u116 116),(R u4 (R u1 Z91 1) 4)⟩,⟨Z924,(R Z4346 u91 91),Z924,Z924⟩,⟨Z1649,(R (R Z5345 u48 48) u112 112),Z1649,Z1649⟩,⟨Z2417,Z6386,Z2417,Z2417⟩⟩,⟨⟨(R Z328 u87 87),Z3632,(R Z7409 u116 116),(R Z328 u87 87)⟩,⟨Z1128,(R (R Z4662 u48 48) u112 112),Z1128,Z1128⟩,⟨(R u68 Z1862 68),Z5530,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),Z6614,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3806,Z7558,(R u4 Z560 4)⟩,⟨Z1363,(R (R Z5005 u48 48) u112 112),Z1363,Z1363⟩,⟨Z2021,Z5750,Z2021,Z2021⟩,⟨(R u57 Z2928 57),(R Z6837 u116 116),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u77 Z732 77),Z4166,Z7734,(R u77 Z732 77)⟩,⟨Z1539,Z5182,Z1539,Z1539⟩,⟨Z2212,Z6078,Z2212,Z2212⟩,⟨(R Z3102 u116 116),Z6995,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3470,Z7206,(R u68 Z160 68)⟩,⟨(R u4 Z982 4),Z4410,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1734 u42 42),Z5411,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2449 u112 112),Z6458,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u68 Z361 68),Z3684,Z7441,(R u68 Z361 68)⟩,⟨Z1193,Z4700,Z1193,Z1193⟩,⟨Z1924,Z5584,Z1924,Z1924⟩,⟨(R u53 Z2758 53),(R Z6702 u116 116),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 (R u77 Z626 77) 78),Z3874,Z7593,(R u78 (R u77 Z626 77) 78)⟩,⟨Z1432,(R (R Z5058 u87 87) u91 91),Z1432,Z1432⟩,⟨(R u120 Z2059 120),Z5837,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2944 121),Z6892,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z749,(R Z4204 u87 87),Z7770,Z749⟩,⟨Z1563,(R Z5222 u87 87),Z1563,Z1563⟩,⟨Z2240,Z6146,Z2240,Z2240⟩,⟨(R u64 Z3174 64),Z7039,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3271 64),Z7085,(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z4260,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1605 u87 87) u91 91),(R Z5283 u87 87),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨(R Z2319 u13 13),Z6222,(R Z2319 u13 13),(R Z2319 u13 13)⟩⟩,⟨⟨(R u65 Z208 65),Z3540,Z7248,(R u65 Z208 65)⟩,⟨(R u117 Z1069 117),(R (R Z4486 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1792,(R (R (R Z5457 u48 48) u91 91) u112 112),Z1792,Z1792⟩,⟨(R Z2609 u116 116),Z6537,(R Z2609 u116 116),(R Z2609 u116 116)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z3739,(R Z7477 u116 116),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u121 Z1270 121),(R (R (R Z4930 u48 48) u87 87) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1969,Z5645,Z1969,Z1969⟩,⟨(R u53 Z2820 53),(R Z6762 u116 116),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 (R u77 Z685 77) 78),Z4052,Z7656,(R u78 (R u77 Z685 77) 78)⟩,⟨(R u77 Z1485 77),(R Z5101 u91 91),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u106 Z2166 106),Z5962,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3000 57),Z6937,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨Z35,Z3355,Z7122,Z35⟩,⟨Z897,(R Z4316 u91 91),Z897,Z897⟩,⟨(R u64 Z1624 64),(R (R (R Z5320 u48 48) u91 91) u112 112),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u78 Z2383 78),Z6338,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u78 Z269 78),Z3585,Z7280,(R u78 Z269 78)⟩,⟨Z1114,Z4616,Z1114,Z1114⟩,⟨(R u4 Z1828 4),(R Z5506 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2691 u56 56),Z6570,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z526,Z3787,Z7516,Z526⟩,⟨Z1327,(R (R Z4972 u48 48) u112 112),Z1327,Z1327⟩,⟨Z2002,Z5700,Z2002,Z2002⟩,⟨(R (R u120 (R Z2911 u116 116) 120) u128 128),Z6809,(R (R u120 (R Z2911 u116 116) 120) u128 128),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩⟩,⟨⟨Z711,Z4126,(R Z7703 u116 116),Z711⟩,⟨Z1527,Z5135,Z1527,Z1527⟩,⟨(R u106 Z2187 106),Z6034,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3050 u91 91),Z6968,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3417,Z7191,(R u68 (R u65 Z117 65) 68)⟩,⟨Z941,(R Z4360 u91 91),Z941,Z941⟩,⟨(R Z1656 u128 128),(R (R Z5366 u48 48) u112 112),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2421,Z6409,Z2421,Z2421⟩⟩,⟨⟨(R Z333 u87 87),Z3641,Z7424,(R Z333 u87 87)⟩,⟨Z1141,(R (R Z4668 u48 48) u112 112),Z1141,Z1141⟩,⟨(R u53 Z1881 53),Z5553,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2740 117),Z6634,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3830,Z7573,(R u4 Z566 4)⟩,⟨Z1394,(R (R Z5022 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2025,Z5795,Z2025,Z2025⟩,⟨(R u121 Z2932 121),(R Z6846 u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z736,Z4178,Z7738,Z736⟩,⟨(R u78 Z1545 78),Z5190,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2220,(R Z6094 u116 116),Z2220,Z2220⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7003,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3488,Z7218,(R u68 Z164 68)⟩,⟨(R u4 Z989 4),Z4418,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z1743 106),(R Z5418 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6478,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),Z3692,Z7450,(R u68 Z371 68)⟩,⟨(R Z1207 u56 56),Z4708,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z1935,Z5595,Z1935,Z1935⟩,⟨(R u53 Z2762 53),Z6719,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 (R u77 Z631 77) 78),Z3878,Z7598,(R u78 (R u77 Z631 77) 78)⟩,⟨Z1438,(R (R (R Z5066 u48 48) u87 87) u112 112),Z1438,Z1438⟩,⟨(R u120 Z2068 120),(R (R Z5842 u48 48) u112 112),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2948 57),Z6902,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z758,(R Z4220 u87 87),(R Z7785 u116 116),Z758⟩,⟨Z1567,(R Z5234 u87 87),Z1567,Z1567⟩,⟨Z2252,(R Z6162 u116 116),Z2252,Z2252⟩,⟨(R Z3207 u128 128),Z7044,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R Z7093 u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z4272,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1612,(R (R (R Z5292 u48 48) u87 87) u112 112),Z1612,Z1612⟩,⟨(R u77 Z2328 77),Z6298,(R u77 Z2328 77),(R u77 Z2328 77)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3550,Z7252,(R u77 (R u65 Z218 65) 77)⟩,⟨Z1087,Z4494,Z1087,Z1087⟩,⟨Z1802,(R Z5476 u91 91),Z1802,Z1802⟩,⟨Z2634,Z6542,Z2634,Z2634⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3746,Z7490,(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1282 u91 91),(R Z4936 u87 87),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z1974,Z5658,Z1974,Z1974⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6784,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4062 u91 91),Z7688,(R u78 Z689 78)⟩,⟨Z1501,Z5112,Z1501,Z1501⟩,⟨(R u106 Z2173 106),Z5982,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3010 57),(R Z6944 u116 116),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3373,(R Z7126 u116 116),(R u4 (R u1 Z39 1) 4)⟩,⟨Z908,(R Z4326 u91 91),Z908,Z908⟩,⟨Z1634,Z5328,Z1634,Z1634⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6361,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩⟩,⟨⟨Z289,Z3593,(R Z7290 u116 116),Z289⟩,⟨Z1118,Z4626,Z1118,Z1118⟩,⟨(R u4 Z1836 4),Z5513,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2724 53),Z6580,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z544 u91 91),Z3794,Z7526,(R Z544 u91 91)⟩,⟨Z1337,Z4978,Z1337,Z1337⟩,⟨Z2008,Z5724,Z2008,Z2008⟩,⟨(R u57 Z2918 57),Z6826,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z715,Z4138,Z7718,Z715⟩,⟨Z1531,(R (R Z5158 u48 48) u112 112),Z1531,Z1531⟩,⟨Z2194,Z6054,Z2194,Z2194⟩,⟨(R u64 Z3070 64),(R Z6980 u116 116),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3424,Z7196,(R u4 Z152 4)⟩,⟨(R Z967 u91 91),Z4370,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u1 Z1668 1),(R (R Z5390 u48 48) u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2440,Z6416,Z2440,Z2440⟩⟩,⟨⟨(R u4 Z340 4),Z3647,Z7430,(R u4 Z340 4)⟩,⟨Z1153,(R (R Z4672 u48 48) u112 112),Z1153,Z1153⟩,⟨(R u117 Z1905 117),Z5564,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2744 117),Z6654,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3839,Z7579,(R u68 Z581 68)⟩,⟨Z1400,Z5035,Z1400,Z1400⟩,⟨Z2029,(R (R Z5800 u48 48) u112 112),Z2029,Z2029⟩,⟨(R u121 Z2936 121),Z6871,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z741,Z4188,Z7751,Z741⟩,⟨Z1554,(R (R (R Z5201 u48 48) u87 87) u112 112),Z1554,Z1554⟩,⟨Z2224,Z6118,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7007 u116 116),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3495,Z7228,(R u68 Z168 68)⟩,⟨(R u68 Z1004 68),(R (R Z4442 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z1752 106),(R Z5429 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6494,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z378 68),Z3721,Z7455,(R u68 Z378 68)⟩,⟨Z1222,Z4730,Z1222,Z1222⟩,⟨Z1944,(R (R Z5625 u48 48) u112 112),Z1944,Z1944⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6731,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u78 (R u77 Z635 77) 78),Z3882,(R Z7603 u116 116),(R u78 (R u77 Z635 77) 78)⟩,⟨(R Z1443 u91 91),(R Z5073 u91 91),(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R u57 Z2095 57),(R (R Z5850 u48 48) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2955 57),Z6907,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4230 u87 87),Z7791,(R (R Z780 u14 14) u48 48)⟩,⟨Z1571,(R Z5244 u87 87),Z1571,Z1571⟩,⟨(R (R Z2268 u42 42) u48 48),Z6186,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u64 Z3219 64),Z7048,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38464 ok38464)
