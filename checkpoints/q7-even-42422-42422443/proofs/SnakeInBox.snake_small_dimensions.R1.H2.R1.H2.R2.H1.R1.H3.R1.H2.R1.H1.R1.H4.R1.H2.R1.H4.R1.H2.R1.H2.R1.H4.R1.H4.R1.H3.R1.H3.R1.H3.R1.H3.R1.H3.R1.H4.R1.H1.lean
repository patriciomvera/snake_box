import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s36828 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522863) (lf 1022424878693253158) (lf 155653)) (node (lf 1035920284480454790) (lf 1135020364855738446) (lf 6936723451720333836310) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 1008900881242652716) (lf 114912724033677) (lf 114912724033677)) (node (lf 135805324288167) (lf 9298122895628379537484) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1006739467) (lf 3342687) (lf 1022439175968505948) (lf 1006739467)) (node (lf 26941189349391) (lf 1135043453861691399) (lf 8117504229121800667168) (lf 26941189349391)) (node (lf 14698602707) (lf 1135030259721961518) (lf 14698602707) (lf 14698602707)) (node (lf 15906480301) (lf 1135030259721961556) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 117656804573212) (lf 675621317495668750) (lf 10403094675)) (node (lf 136901614280857) (lf 123151745237020) (lf 8191327260602071187536) (lf 136901614280857)) (node (lf 1794139) (lf 1008905281033994292) (lf 1794139) (lf 1794139)) (node (lf 16712114357) (lf 81373256507404) (lf 16712114357) (lf 16712114357))) (node (node (lf 14966595739) (lf 98964972666932) (lf 792721505279934496) (lf 14966595739)) (node (lf 127008023060679) (lf 94564711252012) (lf 127008023060679) (lf 127008023060679)) (node (lf 122610245099727) (lf 1117004865827602490) (lf 122610245099727) (lf 122610245099727)) (node (lf 1024121) (lf 138004279754856) (lf 1024121) (lf 1024121)))) (node (node (node (lf 1335443) (lf 3309881) (lf 1130524464560963632) (lf 1335443)) (node (lf 11879653543) (lf 1008923970718318597) (lf 6493974574551758274586) (lf 11879653543)) (node (lf 52232238784527) (lf 1008905279020367918) (lf 52232238784527) (lf 52232238784527)) (node (lf 7047258153) (lf 9298194953222417596492) (lf 7047258153) (lf 7047258153))) (node (node (lf 42334217805837) (lf 3309929) (lf 828743704692326412) (lf 42334217805837)) (node (lf 1466419) (lf 94563637493788) (lf 8560136017098110894116) (lf 1466419)) (node (lf 48934106488855) (lf 1135006070465806388) (lf 48934106488855) (lf 48934106488855)) (node (lf 909361) (lf 1008923970986836054) (lf 909361) (lf 909361))) (node (node (lf 10256777027746147745798) (lf 9060728860) (lf 7674521152677973508110) (lf 10256777027746147745798)) (node (lf 33538661785629) (lf 113255335444508) (lf 33538661785629) (lf 33538661785629)) (node (lf 1810525) (lf 138546787074102) (lf 1810525) (lf 1810525)) (node (lf 136356019618006) (lf 1022438071088152588) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 999887088542466190) (lf 3892756485) (lf 846767999343362086) (lf 999887088542466190)) (node (lf 5973286981) (lf 918828887084285996) (lf 5973286981) (lf 5973286981)) (node (lf 53332555800657) (lf 8456405050) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227913) (lf 1022439171270885398) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1237127) (lf 3227975) (lf 1022425979681292348) (lf 1237127)) (node (lf 11611234443) (lf 119855828156506) (lf 8191246166121964421146) (lf 11611234443)) (node (lf 8191291231262545068174) (lf 8456192046) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 909355) (lf 963883578411368526) (lf 909355) (lf 909355))) (node (node (lf 81605370723237347941498886) (lf 3252619) (lf 8117261023746805940236) (lf 81605370723237347941498886)) (node (lf 101716973740181) (lf 123151745138716) (lf 7231970450385677025328) (lf 101716973740181)) (node (lf 118211661586583) (lf 8043699249423435006004) (lf 118211661586583) (lf 118211661586583)) (node (lf 974899) (lf 1008926171754922074) (lf 974899) (lf 974899))) (node (node (lf 14563877015) (lf 1008900883457245228) (lf 7305793436785970806798) (lf 14563877015)) (node (lf 12685090977) (lf 8456405020) (lf 12685090977) (lf 12685090977)) (node (lf 68725987057693) (lf 8456405046) (lf 68725987057693) (lf 68725987057693)) (node (lf 136904835801273) (lf 1022431474152505358) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2617548835) (lf 123151745236997) (lf 990893083024130104) (lf 2617548835)) (node (lf 8560262142083443769540) (lf 1116987273641410604) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 123710025113761) (lf 1117015860944044090) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227927) (lf 1022407286104293408) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1187975) (lf 3473749) (lf 1022431477910601798) (lf 1187975)) (node (lf 103915460059301) (lf 136348368306276) (lf 8191147090228696973344) (lf 103915460059301)) (node (lf 123709085573321) (lf 123151745450030) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056395) (lf 9298276019115222040654) (lf 2056395) (lf 2056395))) (node (node (lf 9731956877) (lf 3506559) (lf 7674638245168773726220) (lf 9731956877)) (node (lf 30239992635415) (lf 1135006070465789980) (lf 8191345261806441168952) (lf 30239992635415)) (node (lf 66526426865689) (lf 98964502904884) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056371) (lf 1035951068054077536) (lf 2056371) (lf 2056371))) (node (node (lf 33537319477275) (lf 117653515911173) (lf 999881590581215254) (lf 33537319477275)) (node (lf 97926681079912863791333380) (lf 1117015860944044060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690034767) (lf 136347495727158) (lf 53332690034767) (lf 53332690034767)) (node (lf 139104664527069) (lf 101165002678328) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 99517413499043) (lf 963882476215304197) (lf 990906277163663440) (lf 99517413499043)) (node (lf 1679437) (lf 927836089694666796) (lf 1679437) (lf 1679437)) (node (lf 1859779) (lf 8265069198701746569292) (lf 1859779) (lf 1859779)) (node (lf 3195173) (lf 1044959918857977888) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548875) (lf 3424565) (lf 1022438072832983078) (lf 548875)) (node (lf 1384489) (lf 119852807913477) (lf 7674638250666331865110) (lf 1384489)) (node (lf 121509793800333) (lf 1008900882987483180) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076870068535266394278) (lf 8486484170782192386124) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403029131) (lf 3391845) (lf 666610819571761164) (lf 10403029131)) (node (lf 11142328842320922066958) (lf 136347898544135) (lf 8191327234213792120864) (lf 11142328842320922066958)) (node (lf 14698569875) (lf 1135033558256893998) (lf 14698569875) (lf 14698569875)) (node (lf 909391) (lf 8456536148) (lf 909391) (lf 909391))) (node (node (lf 12013723795) (lf 6711115781) (lf 828743704826544142) (lf 12013723795)) (node (lf 11585104750433446281258) (lf 138546787074076) (lf 8191345279398627213400) (lf 11585104750433446281258)) (node (lf 104576584825608357357961242) (lf 98964503035956) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147495) (lf 1022401787203895308) (lf 8121147495) (lf 8121147495))) (node (node (lf 1319055) (lf 1008905279020367877) (lf 891800697082265632) (lf 1319055)) (node (lf 127008023109831) (lf 810742494550982700) (lf 127008023109831) (lf 127008023109831)) (node (lf 1008928926708973774) (lf 1008919572671742010) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162371) (lf 1022407285433204758) (lf 3162371) (lf 3162371)))) (node (node (node (lf 106501) (lf 3473723) (lf 1022420481854636088) (lf 106501)) (node (lf 12416524453) (lf 1117010364392734806) (lf 7969741122048971030554) (lf 12416524453)) (node (lf 100949364644899552838074382) (lf 98964502642734) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136904835915945) (lf 1135019264740130892) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112709673787531) (lf 3457387) (lf 936830095749414924) (lf 112709673787531)) (node (lf 3959840803) (lf 94564711235612) (lf 8191147093527231856678) (lf 3959840803)) (node (lf 103367511432038939215151174) (lf 98961684119604) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 892977) (lf 1035945568885309526) (lf 892977) (lf 892977))) (node (node (lf 14429659287) (lf 810742499986800684) (lf 7674566188674247294990) (lf 14429659287)) (node (lf 12685058221) (lf 113256409186332) (lf 12685058221) (lf 12685058221)) (node (lf 53332555816989) (lf 981896874993221686) (lf 53332555816989) (lf 53332555816989)) (node (lf 8121147449) (lf 124804503027726) (lf 8121147449) (lf 8121147449))) (node (node (lf 1297054836503805968) (lf 119852807667717) (lf 828759098391986224) (lf 1297054836503805968)) (node (lf 7047159881) (lf 1008900880973873196) (lf 7047159881) (lf 7047159881)) (node (lf 53332555735073) (lf 1035945568885194810) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178765) (lf 1022408385213284378) (lf 3178765) (lf 3178765)))) (node (node (node (lf 204807) (lf 3457353) (lf 990895278759051324) (lf 204807)) (node (lf 33538124898317) (lf 123154362826848) (lf 6494001599448057430048) (lf 33538124898317)) (node (lf 8781650092016033906830) (lf 112156897542190) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 109412288176133264657432618) (lf 9298140911126400680014) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 927820697673220230) (lf 3375485) (lf 7674566187574735667212) (lf 927820697673220230)) (node (lf 103916265447573) (lf 138546786975772) (lf 8560172052492199690288) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 918833288486420532) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 111830139851395718072385586) (lf 119855223963738) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416458905) (lf 1116987273641295877) (lf 7969930266636251168782) (lf 12416458905)) (node (lf 4765294659) (lf 1035945568885194780) (lf 4765294659) (lf 4765294659)) (node (lf 68725718491165) (lf 1117010363385823286) (lf 68725718491165) (lf 68725718491165)) (node (lf 9187586568371679461560) (lf 1022439170734014478) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11476983971) (lf 136347495383045) (lf 936852086518841404) (lf 11476983971)) (node (lf 6107537483) (lf 918828887621337132) (lf 6107537483) (lf 6107537483)) (node (lf 123709622460577) (lf 136347495727162) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244315) (lf 1130500274231050272) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1187973) (lf 3178841) (lf 1044959921408114758) (lf 1187973)) (node (lf 130304007577765) (lf 8926511204) (lf 8117396142730743578656) (lf 130304007577765)) (node (lf 1008921229322191048) (lf 8456405038) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 893029) (lf 117654455763028) (lf 893029) (lf 893029))) (node (node (lf 10805715085) (lf 94560953008133) (lf 7674692288364302270476) (lf 10805715085)) (node (lf 11437512780695877238806) (lf 119852807667740) (lf 7969930291925018607676) (lf 11437512780695877238806)) (node (lf 136904298930391) (lf 9150548929844295155764) (lf 136904298930391) (lf 136904298930391)) (node (lf 9224480056518695862450) (lf 1117019159478976612) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51131384569883) (lf 136348368306222) (lf 792718206745051162) (lf 51131384569883)) (node (lf 112163408068740) (lf 136347495727132) (lf 112163408068740) (lf 112163408068740)) (node (lf 69825498701903) (lf 1135033558256894006) (lf 69825498701903) (lf 69825498701903)) (node (lf 1139548161054703804) (lf 124807724302404) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 810740302977712260) (lf 112159112331340) (lf 1044953870738718808) (lf 810740302977712260)) (node (lf 51132727140365) (lf 94564711563308) (lf 51132727140365) (lf 51132727140365)) (node (lf 107598678076773038304280644) (lf 963882476215369804) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211559) (lf 1022418281489170468) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 1022418282294476848) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 126450682986501) (lf 8117396137233185439766) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 9298194935630231552044) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7047274597) (lf 1008918473428697164) (lf 7047274597) (lf 7047274597))) (node (node (lf 11476787339) (lf 3539301) (lf 6936615359831718608908) (lf 11476787339)) (node (lf 3288719401) (lf 138546921832455) (lf 6789194542823244169252) (lf 3288719401)) (node (lf 12544308438262711230546) (lf 138546921832494) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 7449927727) (lf 1135043453861691476) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 126452897726492) (lf 990873291412176910) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 963882476215304220) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610379350171) (lf 9298276004821570879540) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523800663) (lf 1022413881831981068) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269911) (lf 1035926877187244037) (lf 999887088139354144) (lf 1269911)) (node (lf 8486466157489772093574) (lf 810742496564248620) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6510338141) (lf 1135020364117164090) (lf 6510338141) (lf 6510338141)) (node (lf 3326211) (lf 846759199962005526) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1220741) (lf 3547567) (lf 1022435875017654328) (lf 1220741)) (node (lf 15637881001) (lf 1008926172358901850) (lf 8117360110635189665818) (lf 15637881001)) (node (lf 131405666967751) (lf 8456159278) (lf 131405666967751) (lf 131405666967751)) (node (lf 1117020816129196200) (lf 1135020364117213262) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 918813498284261508) (lf 3457393) (lf 1044916486806503436) (lf 918813498284261508)) (node (lf 98968060313746) (lf 94566456066076) (lf 8191291208715307974694) (lf 98968060313746)) (node (lf 119311441748167) (lf 98962757861428) (lf 119311441748167) (lf 119311441748167)) (node (lf 663601) (lf 9150621006130030886998) (lf 663601) (lf 663601))) (node (node (lf 2214797335) (lf 918828887084204037) (lf 8560009904213916385294) (lf 2214797335)) (node (lf 138551150149804) (lf 113258154016796) (lf 138551150149804) (lf 138551150149804)) (node (lf 68725718605901) (lf 1117004865827602486) (lf 68725718605901) (lf 68725718605901)) (node (lf 8121032761) (lf 1022407284896333838) (lf 8121032761) (lf 8121032761))) (node (node (lf 1297089471455625232) (lf 126452897726518) (lf 936845489449074736) (lf 1297089471455625232)) (node (lf 14564270279) (lf 918828887084318764) (lf 14564270279) (lf 14564270279)) (node (lf 6510288929) (lf 1008926169741606970) (lf 6510288929) (lf 6510288929)) (node (lf 3162383) (lf 1022420479841370138) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598021) (lf 3490125) (lf 1044959920737026108) (lf 598021)) (node (lf 33538124849165) (lf 1135030260326170720) (lf 8117315077937450762272) (lf 33538124849165)) (node (lf 5436465225) (lf 113255335444526) (lf 5436465225) (lf 5436465225)) (node (lf 1941707) (lf 9298167932724164952142) (lf 1941707) (lf 1941707))) (node (node (lf 3288473615) (lf 3473789) (lf 6493992581253686394892) (lf 3288473615)) (node (lf 134702322458773) (lf 918833285130780700) (lf 8560226095687728234544) (lf 134702322458773)) (node (lf 1777753) (lf 9298086853637220974644) (lf 1777753) (lf 1777753)) (node (lf 2007251) (lf 1117012562812010586) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 94566926499884) (lf 8191345238716696985614) (lf 1269787)) (node (lf 13624729795) (lf 1008926169741606940) (lf 13624729795) (lf 13624729795)) (node (lf 139103322218701) (lf 1135026961187029046) (lf 139103322218701) (lf 139103322218701)) (node (lf 1040507) (lf 124804905730074) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 138547391594554) (lf 1044938477575929916) (lf 1351717)) (node (lf 13758980291) (lf 918828888695078956) (lf 13758980291) (lf 13758980291)) (node (lf 1013431976714698912) (lf 1135033558256894010) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490077) (lf 1022420480244023328) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1253521) (lf 3359067) (lf 1022439175163199568) (lf 1253521)) (node (lf 130304812884133) (lf 1135033558256893959) (lf 8117414157129253093408) (lf 130304812884133)) (node (lf 1008921229322158224) (lf 117656200593454) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8389501029) (lf 117656200593492) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027071633) (lf 98965106622492) (lf 8117450174931155845132) (lf 14027071633)) (node (lf 66524279136309) (lf 136347495350300) (lf 7674737355146901635140) (lf 66524279136309)) (node (lf 136904298930377) (lf 981883681524891700) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121131061) (lf 136347898544228) (lf 8121131061) (lf 8121131061))) (node (node (lf 51131384569869) (lf 138547525812270) (lf 891797398547382298) (lf 51131384569869)) (node (lf 56630687899719) (lf 1135033558256893980) (lf 56630687899719) (lf 56630687899719)) (node (lf 69825364418639) (lf 138546921832502) (lf 69825364418639) (lf 69825364418639)) (node (lf 8523800671) (lf 124809066479704) (lf 8523800671) (lf 8523800671))) (node (node (lf 30239724216359) (lf 1135019264605519877) (lf 8117261029244364079126) (lf 30239724216359)) (node (lf 100344827939109294114947084) (lf 8265105209906579554348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 107598678076771388835266596) (lf 1035940071327039564) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375405) (lf 1022425978070679588) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204359) (lf 3178809) (lf 1022425978875985968) (lf 1204359)) (node (lf 3825606697) (lf 138547525812308) (lf 7969930271034297679894) (lf 3825606697)) (node (lf 1695823) (lf 1135001672554086444) (lf 1695823) (lf 1695823)) (node (lf 7047274569) (lf 1008918475173527628) (lf 7047274569) (lf 7047274569))) (node (node (lf 7453250302387237781643) (lf 3457383) (lf 720657313635237900) (lf 7453250302387237781643)) (node (lf 11215841098488869093392) (lf 94561624227868) (lf 8117396144929766834212) (lf 11215841098488869093392)) (node (lf 1761367) (lf 963869282075590708) (lf 1761367) (lf 1761367)) (node (lf 16040911055) (lf 981902373222563926) (lf 16040911055) (lf 16040911055))) (node (node (lf 98966046916740) (lf 138546786828293) (lf 6124994650483552600078) (lf 98966046916740)) (node (lf 68723570860085) (lf 1035940071326973980) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956933029675162) (lf 119852807700534) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7986667575) (lf 1022424876948422668) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237135) (lf 1135006071070359604) (lf 882795696850763812) (lf 1237135)) (node (lf 5436416071) (lf 9150395803058917769260) (lf 5436416071) (lf 5436416071)) (node (lf 53332690018337) (lf 6711574586) (lf 53332690018337) (lf 53332690018337)) (node (lf 3547567) (lf 1022431474689376278) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3293509) (lf 1044959920468590648) (lf 188423)) (node (lf 3959791659) (lf 1117012563281772634) (lf 7674692296060883664922) (lf 3959791659)) (node (lf 113813078204559) (lf 123151745237038) (lf 113813078204559) (lf 113813078204559)) (node (lf 893003) (lf 963883576666538062) (lf 893003) (lf 893003))) (node (node (lf 1171471) (lf 3424627) (lf 8559964867118130970636) (lf 1171471)) (node (lf 11363716799950966136882) (lf 112155286683676) (lf 7674674293757002055728) (lf 11363716799950966136882)) (node (lf 122610110881943) (lf 98964502691892) (lf 122610110881943) (lf 122610110881943)) (node (lf 958547) (lf 1135024762298269782) (lf 958547) (lf 958547))) (node (node (lf 5972959257) (lf 94566926155820) (lf 7674638246268285353998) (lf 5972959257)) (node (lf 1515697) (lf 6711574556) (lf 1515697) (lf 1515697)) (node (lf 68725987057749) (lf 1135020364117164086) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775325369) (lf 846754801915494414) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1319057) (lf 9060728886) (lf 1044931880506163248) (lf 1319057)) (node (lf 15638012101) (lf 981879282807029804) (lf 15638012101) (lf 15638012101)) (node (lf 123710025212113) (lf 1135026961187029050) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293455) (lf 1022435873004388378) (lf 3293455) (lf 3293455)))) (node (node (node (lf 335897) (lf 3178833) (lf 1022435875822960708) (lf 335897)) (node (lf 90673421238057828838834188) (lf 126450683117573) (lf 7305703374689027883040) (lf 90673421238057828838834188)) (node (lf 101553310987325458780586000) (lf 1135020364117164078) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958091) (lf 113258154197070) (lf 1958091) (lf 1958091))) (node (node (lf 5435957261) (lf 3383707) (lf 8117315066942334484492) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 981883680853491740) (lf 7969930289725995352120) (lf 9002839869819446395028)) (node (lf 48934106603545) (lf 1008905279020630068) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023635) (lf 1135030259721994336) (lf 2023635) (lf 2023635))) (node (node (lf 14698111123) (lf 112159112134702) (lf 792716007721795606) (lf 14698111123)) (node (lf 46734412161093) (lf 1135026961187029020) (lf 46734412161093) (lf 46734412161093)) (node (lf 138553297944780) (lf 1117015860944044086) (lf 138553297944780) (lf 138553297944780)) (node (lf 2056411) (lf 96766956167216) (lf 2056411) (lf 2056411))) (node (node (lf 88255274378863047984037892) (lf 8456192007) (lf 990900779605524550) (lf 88255274378863047984037892)) (node (lf 14698537163) (lf 927836086876094508) (lf 14698537163) (lf 14698537163)) (node (lf 843875) (lf 138546921832506) (lf 843875) (lf 843875)) (node (lf 3244321) (lf 1022435873407041568) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646745) (lf 3490139) (lf 1022439175700070488) (lf 1646745)) (node (lf 8707655931444491223180) (lf 126452293746695) (lf 8117459193125526880288) (lf 8707655931444491223180)) (node (lf 6107603027) (lf 1135026961187029038) (lf 6107603027) (lf 6107603027)) (node (lf 8389500973) (lf 1135026961187029076) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812127763) (lf 113258757996572) (lf 8117504218126684389388) (lf 1812127763)) (node (lf 12416622761) (lf 113254932627484) (lf 8191345268403510935620) (lf 12416622761)) (node (lf 1117015867454570648) (lf 1008905279289163828) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 7852564565) (lf 1135033558391292006) (lf 7852564565) (lf 7852564565))) (node (node (lf 10478164998020239958028) (lf 98959939239941) (lf 999883789604470810) (lf 10478164998020239958028)) (node (lf 98531217821732469624815622) (lf 138546921832476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321435) (lf 981896874993221690) (lf 15101321435) (lf 15101321435)) (node (lf 8523849825) (lf 124809469132894) (lf 8523849825) (lf 8523849825))) (node (node (lf 88859811084653856798556166) (lf 1008919575289135182) (lf 7969714098252183502870) (lf 88859811084653856798556166)) (node (lf 114912724082829) (lf 8265123224305089069100) (lf 114912724082829) (lf 114912724082829)) (node (lf 108203214782563847118798886) (lf 8043744298613848326220) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522861) (lf 1022413883576811558) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 548869) (lf 3260721) (lf 1022425978204897318) (lf 548869)) (node (lf 1035920284480454790) (lf 113258624172110) (lf 7674593214670058078230) (lf 1035920284480454790)) (node (lf 130306960662733) (lf 8486511174787770613804) (lf 130306960662733) (lf 130306960662733)) (node (lf 128108608413863) (lf 963882478899740748) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812045835) (lf 3440993) (lf 1130525567025397852) (lf 1812045835)) (node (lf 26941189316623) (lf 1135043454599921784) (lf 8191291205416773091360) (lf 26941189316623)) (node (lf 14430134467) (lf 123153758814254) (lf 14430134467) (lf 14430134467)) (node (lf 1957999) (lf 123153758814292) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 119852807454725) (lf 720657313769455630) (lf 12013707411)) (node (lf 16711622825) (lf 6711361564) (lf 8191345275000580702288) (lf 16711622825)) (node (lf 52233044189211) (lf 1035926877187637300) (lf 52233044189211) (lf 52233044189211)) (node (lf 16980549813) (lf 124804503011340) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805764239) (lf 98965106884660) (lf 828750302298964000) (lf 10805764239)) (node (lf 118211393151171) (lf 1116987273641312300) (lf 118211393151171) (lf 118211393151171)) (node (lf 14967070935) (lf 1135019264605519930) (lf 14967070935) (lf 14967070935)) (node (lf 8389599329) (lf 1022401787874983958) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1597587) (lf 3359035) (lf 1022439173015715888) (lf 1597587)) (node (lf 12416524455) (lf 1008923973335646294) (lf 6936696432321592819738) (lf 12416524455)) (node (lf 52232104534031) (lf 98962757812270) (lf 52232104534031) (lf 52232104534031)) (node (lf 8121032777) (lf 1035940072937799756) (lf 8121032777) (lf 8121032777))) (node (node (lf 80999653353768227677749252) (lf 3359083) (lf 846758103201841164) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 963864884028997660) (lf 7674728330355460833316) (lf 3691421747)) (node (lf 52232641470535) (lf 98964502659124) (lf 52232641470535) (lf 52232641470535)) (node (lf 7449747505) (lf 9150593984532266614870) (lf 7449747505) (lf 7449747505))) (node (node (lf 84023517546404981246148614) (lf 94566925844524) (lf 8117261024846317568014) (lf 84023517546404981246148614)) (node (lf 68723570810925) (lf 963883575726948380) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555817045) (lf 8456192054) (lf 53332555817045) (lf 53332555817045)) (node (lf 2039929) (lf 999876089734742028) (lf 2039929) (lf 2039929))) (node (node (lf 1318945) (lf 113254932594693) (lf 936839991890935846) (lf 1318945)) (node (lf 7047028805) (lf 94563637575724) (lf 7047028805) (lf 7047028805)) (node (lf 6510321753) (lf 981902372551442490) (lf 6510321753) (lf 6510321753)) (node (lf 3260681) (lf 1044959918186889238) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1368199) (lf 3260743) (lf 936852083230507068) (lf 1368199)) (node (lf 94569476931722) (lf 123152013983749) (lf 7969930273233320935450) (lf 94569476931722)) (node (lf 8781587041621250719886) (lf 112155823800366) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 811083) (lf 8265123242996786741326) (lf 811083) (lf 811083))) (node (node (lf 9961593105863934074886) (lf 3449251) (lf 8559982881516640485388) (lf 9961593105863934074886)) (node (lf 103915996995749) (lf 6711263260) (lf 8191201142220318539824) (lf 103915996995749)) (node (lf 135804116066455) (lf 8265060178308352278580) (lf 135804116066455) (lf 135804116066455)) (node (lf 811091) (lf 1035947767908565082) (lf 811091) (lf 811091))) (node (node (lf 10805780629) (lf 94564711235589) (lf 7674728318260832927758) (lf 10805780629)) (node (lf 12685025441) (lf 981902372551442460) (lf 12685025441) (lf 12685025441)) (node (lf 68725718556749) (lf 981902372551442486) (lf 68725718556749) (lf 68725718556749)) (node (lf 1121531563521933528) (lf 1022435872199081998) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11208532131) (lf 123154362794042) (lf 999900282278887480) (lf 11208532131)) (node (lf 1663051) (lf 1135001672419328044) (lf 1663051) (lf 1663051)) (node (lf 123709890961617) (lf 1135030259721961530) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277079) (lf 1022408385615937568) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1253511) (lf 3490133) (lf 1022435875957178438) (lf 1253511)) (node (lf 103915460059277) (lf 138546787418117) (lf 8560081971703559094304) (lf 103915460059277)) (node (lf 123709085573265) (lf 6711574574) (lf 123709085573265) (lf 123709085573265)) (node (lf 1663147) (lf 1117005965742243918) (lf 1663147) (lf 1663147))) (node (node (lf 10805715087) (lf 3539327) (lf 8191147079233580695564) (lf 10805715087)) (node (lf 65424633159703) (lf 98964502642716) (lf 7674728343549600366652) (lf 65424633159703)) (node (lf 103971162662587912732344344) (lf 8043744285419708792884) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1859795) (lf 9298276029010826690656) (lf 1859795) (lf 1859795))) (node (node (lf 51129505521691) (lf 119852807602181) (lf 1044917586855002134) (lf 51129505521691)) (node (lf 97926681115941660810297348) (lf 1135030259721961500) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69825498701915) (lf 138546787418166) (lf 69825498701915) (lf 69825498701915)) (node (lf 139104664395965) (lf 124806918996024) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 99517413531813) (lf 981896874993221637) (lf 999913476418420816) (lf 99517413531813)) (node (lf 42336231399437) (lf 963864884029325356) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859747) (lf 927853680135880780) (lf 1859747) (lf 1859747)) (node (lf 3309861) (lf 1130531060557086752) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3473717) (lf 1130524463889874982) (lf 286739)) (node (lf 2751782949) (lf 123151745449989) (lf 8191147084731138834454) (lf 2751782949)) (node (lf 130306960629901) (lf 1116987273641754668) (lf 130306960629901) (lf 130306960629901)) (node (lf 9076843046387410583718) (lf 9150566957436944203852) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11476770955) (lf 3424613) (lf 5534662810227242549260) (lf 11476770955)) (node (lf 1450033) (lf 136348502573176) (lf 8191345248612301635616) (lf 1450033)) (node (lf 51133264076869) (lf 126452293746734) (lf 51133264076869) (lf 51133264076869)) (node (lf 909359) (lf 1117019159478976596) (lf 909359) (lf 909359))) (node (node (lf 14161207443) (lf 8926298140) (lf 846758103336058894) (lf 14161207443)) (node (lf 11585104750433446281242) (lf 8456192028) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 104576584825608357357895706) (lf 9150620987438333214772) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147479) (lf 1022405085738827788) (lf 8121147479) (lf 8121147479))) (node (node (lf 14966595727) (lf 1008905281503756340) (lf 936836693356052512) (lf 14966595727)) (node (lf 7896134315035445444742) (lf 810742494819418156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1843297) (lf 113256409186362) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 1022408384944848918) (lf 3195139) (lf 3195139)))) (node (node (node (lf 303109) (lf 3506491) (lf 1022424879901212728) (lf 303109)) (node (lf 15637749925) (lf 1135024762163740677) (lf 8117315074638915878938) (lf 15637749925)) (node (lf 114912858300615) (lf 3892756526) (lf 114912858300615) (lf 114912858300615)) (node (lf 136355080093896) (lf 963883575726997582) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 112711552835723) (lf 3506539) (lf 972858892768444428) (lf 112711552835723)) (node (lf 3959840787) (lf 1035922479140667420) (lf 8560081975002093977638) (lf 3959840787)) (node (lf 103367511405016791359471638) (lf 963869282075623476) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 860241) (lf 1117010363385938006) (lf 860241) (lf 860241))) (node (node (lf 14429642899) (lf 94561892663301) (lf 7969714093854136991758) (lf 14429642899)) (node (lf 16980091061) (lf 1035941170838618140) (lf 16980091061) (lf 16980091061)) (node (lf 51133398294605) (lf 1008918473160097846) (lf 51133398294605) (lf 51133398294605)) (node (lf 66528440295513) (lf 1022399588314824718) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10625756950164750401552) (lf 123154362794038) (lf 846773496901500976) (lf 10625756950164750401552)) (node (lf 99135754527527676485877828) (lf 94564711317548) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6510321697) (lf 1117010363385823290) (lf 6510321697) (lf 6510321697)) (node (lf 3195149) (lf 1022413882771505178) (lf 3195149) (lf 3195149)))) (node (node (node (lf 139269) (lf 3375437) (lf 1022438074309378108) (lf 139269)) (node (lf 33538393350181) (lf 1035951066443415557) (lf 6789149504627947126816) (lf 33538393350181)) (node (lf 1712209) (lf 1117004865827602478) (lf 1712209) (lf 1712209)) (node (lf 1958125) (lf 981897976920883278) (lf 1958125) (lf 1958125))) (node (node (lf 1187857) (lf 3391869) (lf 8117288045344570212364) (lf 1187857)) (node (lf 101716973625493) (lf 8456093724) (lf 8560181059691454447664) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 927840484922605620) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023669) (lf 9298194960918998990938) (lf 2023669) (lf 2023669))) (node (node (lf 14563942553) (lf 1116987274514333740) (lf 8117504219226196017166) (lf 14563942553)) (node (lf 13356277955) (lf 1117010363385823260) (lf 13356277955) (lf 13356277955)) (node (lf 123709890977997) (lf 1135024762163740726) (lf 123709890977997) (lf 123709890977997)) (node (lf 1121531562716496056) (lf 1044959917650018318) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12013854883) (lf 136348368306234) (lf 972880883537870908) (lf 12013854883)) (node (lf 5167996939) (lf 7896125292435443646508) (lf 5167996939) (lf 5167996939)) (node (lf 1013431976714764496) (lf 138546787418170) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277083) (lf 1022418281220735008) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1253509) (lf 3227993) (lf 1022435876628267088) (lf 1253509)) (node (lf 103915728511117) (lf 9060728932) (lf 8191183119025716002848) (lf 103915728511117)) (node (lf 8265082710607389065360) (lf 117654455762990) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1024109) (lf 1035945568885194836) (lf 1024109) (lf 1024109))) (node (node (lf 11879456909) (lf 94566925828124) (lf 8117414146134136815628) (lf 11879456909)) (node (lf 1515577) (lf 123151745204252) (lf 8117504244514963456060) (lf 1515577)) (node (lf 123709622509721) (lf 9298122882434240004148) (lf 123709622509721) (lf 123709622509721)) (node (lf 2007157) (lf 1135033558256894052) (lf 2007157) (lf 2007157))) (node (node (lf 33537319477261) (lf 138546786975749) (lf 828747003764080666) (lf 33537319477261)) (node (lf 112163609419908) (lf 138546787418140) (lf 112163609419908) (lf 112163609419908)) (node (lf 52232909938767) (lf 126452293746742) (lf 52232909938767) (lf 52232909938767)) (node (lf 1139548161054572732) (lf 124807858520134) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 810742502000967812) (lf 1035940071326973957) (lf 999920073488187484) (lf 810742502000967812)) (node (lf 51132458639373) (lf 1116987273641623596) (lf 51132458639373) (lf 51132458639373)) (node (lf 107598678076773038304280612) (lf 981896874993287244) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227943) (lf 846766896543399972) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 846773493613166640) (lf 1138821)) (node (lf 3288670245) (lf 136347495596037) (lf 8560117995003019984918) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 1035922480751755308) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66527500755045) (lf 8486511192379956658252) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13624270987) (lf 3359079) (lf 8559928838321111941132) (lf 13624270987)) (node (lf 3288719377) (lf 138547525828732) (lf 8117360116132747804708) (lf 3288719377)) (node (lf 12544308436063486623812) (lf 98959939256372) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523735119) (lf 136347898544212) (lf 8523735119) (lf 8523735119))) (node (node (lf 810731505810817156) (lf 136347495137285) (lf 999880490666934286) (lf 810731505810817156)) (node (lf 1548349) (lf 981896874993221660) (lf 1548349) (lf 1548349)) (node (lf 121510733439131) (lf 1116991672091082804) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523800631) (lf 1022418279878557708) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269903) (lf 1116991671687872517) (lf 1044923084413141024) (lf 1269903)) (node (lf 8486466157489704943750) (lf 7896017206044386557996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332690051105) (lf 113258154016826) (lf 53332690051105) (lf 53332690051105)) (node (lf 3416479) (lf 1022420479572934678) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1351813) (lf 3178821) (lf 1022438074040942648) (lf 1351813)) (node (lf 8560118009301034123428) (lf 119853479051269) (lf 8560081968405024210970) (lf 8560118009301034123428)) (node (lf 114912858267791) (lf 112155286781998) (lf 114912858267791) (lf 114912858267791)) (node (lf 1117020816129196200) (lf 113258154065998) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7527046280383705464964) (lf 3482023) (lf 6124994649384040972300) (lf 7527046280383705464964)) (node (lf 1482805) (lf 98959536537628) (lf 8560226090190170095654) (lf 1482805)) (node (lf 119311441748119) (lf 1035926877187293236) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577299093589848621104) (lf 9298194958719975735382) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 3825410071) (lf 918828890909671468) (lf 7305658328797149446158) (lf 3825410071)) (node (lf 1548473) (lf 117653516222492) (lf 1548473) (lf 1548473)) (node (lf 51133398229021) (lf 1135019264605519926) (lf 51133398229021) (lf 51133398229021)) (node (lf 8120901689) (lf 1022408384407977998) (lf 8120901689) (lf 8120901689))) (node (node (lf 10625756950164750401552) (lf 138546787041285) (lf 972874286468104240) (lf 10625756950164750401552)) (node (lf 15638012103) (lf 927836086473277484) (lf 15638012103) (lf 15638012103)) (node (lf 6510223393) (lf 119853479051322) (lf 6510223393) (lf 6510223393)) (node (lf 3211535) (lf 1022424877887946778) (lf 3211535) (lf 3211535)))) (node (node (node (lf 204817) (lf 3539277) (lf 1022425980218163268) (lf 204817)) (node (lf 90671650296583557193433100) (lf 1135030260460388448) (lf 8191102054232423186464) (lf 90671650296583557193433100)) (node (lf 6510223439) (lf 1008919572671741998) (lf 6510223439) (lf 6510223439)) (node (lf 1941675) (lf 1008919574685155406) (lf 1941675) (lf 1941675))) (node (node (lf 5435957263) (lf 3506557) (lf 6936714439023520940044) (lf 5435957263)) (node (lf 6936804533563976614036) (lf 927840484519739420) (lf 8191345257408394657840) (lf 6936804533563976614036)) (node (lf 53332287348821) (lf 927840487741177908) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007219) (lf 1135026961321525338) (lf 2007219) (lf 2007219))) (node (node (lf 50029725442067) (lf 98959536537605) (lf 693636815919464470) (lf 50029725442067)) (node (lf 14161600707) (lf 119853479051292) (lf 14161600707) (lf 14161600707)) (node (lf 1135030266232520908) (lf 119855223881782) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1007707) (lf 124805308383264) (lf 1007707) (lf 1007707))) (node (node (lf 55528357437477) (lf 138547525812282) (lf 990899680093896772) (lf 55528357437477)) (node (lf 14698520779) (lf 8486421102795223040044) (lf 14698520779) (lf 14698520779)) (node (lf 1013431976446263456) (lf 126452293746746) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522845) (lf 1022424878290599968) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1384593) (lf 3391835) (lf 1044959922079203408) (lf 1384593)) (node (lf 130304812884109) (lf 1135033558995271782) (lf 8191201133424225517600) (lf 130304812884109)) (node (lf 1008921229187940496) (lf 119853479051310) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7315693645) (lf 1008926169741606996) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027202705) (lf 3892543493) (lf 8560172032700990390284) (lf 14027202705)) (node (lf 11511025036863824265240) (lf 138546787041308) (lf 8191246189211708604484) (lf 11511025036863824265240)) (node (lf 136904298930329) (lf 9150566944242804670516) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389566565) (lf 138546921832548) (lf 8389566565) (lf 8389566565))) (node (node (lf 10478164998020239958042) (lf 8926511150) (lf 936833394821169178) (lf 10478164998020239958042)) (node (lf 56630687948871) (lf 126452293746716) (lf 56630687948871) (lf 56630687948871)) (node (lf 12913153249393756520526) (lf 927853678659469370) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 14093884496544902529118) (lf 120956211978332) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 56628540137507) (lf 1135019265209892940) (lf 6125039690877872898070) (lf 56628540137507)) (node (lf 100344827939107644646129676) (lf 9150548925446248644652) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 65428391796839) (lf 1117004865827668044) (lf 65428391796839) (lf 65428391796839)) (node (lf 3440941) (lf 1022431475628900388) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204363) (lf 3211577) (lf 1022431476434206768) (lf 1204363)) (node (lf 7046832169) (lf 8926511188) (lf 8117504223624242528278) (lf 7046832169)) (node (lf 52232238784583) (lf 927840484519739438) (lf 52232238784583) (lf 52232238784583)) (node (lf 7047274537) (lf 1117004865827799116) (lf 7047274537) (lf 7047274537))) (node (node (lf 1155085) (lf 3539303) (lf 738671712144752652) (lf 1155085)) (node (lf 11879686313) (lf 94561892663324) (lf 8560118002699601379364) (lf 11879686313)) (node (lf 52232775721031) (lf 981883680853508148) (lf 52232775721031) (lf 52232775721031)) (node (lf 16040902862) (lf 9150566962934502342742) (lf 16040902862) (lf 16040902862))) (node (node (lf 98966248267908) (lf 138547391594524) (lf 6493929531958414721038) (lf 98966248267908)) (node (lf 33539064438813) (lf 1117004865827602460) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956933029609626) (lf 123151745237046) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130791) (lf 1022425976460066828) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966513807) (lf 1135006071204577332) (lf 936838892379308068) (lf 14966513807)) (node (lf 5973286983) (lf 9297969755648862617644) (lf 5973286983) (lf 5973286983)) (node (lf 6510338129) (lf 126450682986554) (lf 6510338129) (lf 6510338129)) (node (lf 3383707) (lf 1022435872735952918) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 3342661) (lf 882808887701962812) (lf 319495)) (node (lf 3959808043) (lf 1135026961187028997) (lf 8117414153830718210074) (lf 3959808043)) (node (lf 122609439662223) (lf 126450682773550) (lf 122609439662223) (lf 122609439662223)) (node (lf 892971) (lf 8486466157483194499150) (lf 892971) (lf 892971))) (node (node (lf 43433863553039) (lf 3473779) (lf 5903651734897633214476) (lf 43433863553039)) (node (lf 11363716797751741530148) (lf 5637521436) (lf 8117396151526836600880) (lf 11363716797751741530148)) (node (lf 135804250415303) (lf 7600977391653600460852) (lf 135804250415303) (lf 135804250415303)) (node (lf 958515) (lf 1008926170010091610) (lf 958515) (lf 958515))) (node (node (lf 5973155865) (lf 981879282806915077) (lf 7969786151448175050766) (lf 5973155865)) (node (lf 1515681) (lf 126450682986524) (lf 1515681) (lf 1515681)) (node (lf 53332555767837) (lf 113258154016822) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905641238745) (lf 1022420479036063758) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15100813457) (lf 112155286781957) (lf 846777894948012088) (lf 15100813457)) (node (lf 14564335817) (lf 1008900880973905964) (lf 14564335817) (lf 14564335817)) (node (lf 123710025212065) (lf 119855223881786) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326223) (lf 1022438072027676698) (lf 3326223) (lf 3326223)))) (node (node (node (lf 598041) (lf 3342673) (lf 1022438074846249028) (lf 598041)) (node (lf 90673421238059478307602444) (lf 126452763508836) (lf 7674638256163890004000) (lf 90673421238059478307602444)) (node (lf 114912858317001) (lf 113258154016814) (lf 114912858317001) (lf 114912858317001)) (node (lf 1958059) (lf 9150621001731984375886) (lf 1958059) (lf 1958059))) (node (node (lf 3288604689) (lf 3408255) (lf 6936768482219049484300) (lf 3288604689)) (node (lf 9002857884217955877012) (lf 1008905279020367900) (lf 8117504242315940200504) (lf 9002857884217955877012)) (node (lf 66526963769431) (lf 98962758074420) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023603) (lf 123153758847072) (lf 2023603) (lf 2023603))) (node (node (lf 14698111115) (lf 113254932529157) (lf 828744804740825110) (lf 14698111115)) (node (lf 55531042054213) (lf 119855223881756) (lf 55531042054213) (lf 55531042054213)) (node (lf 138553499295948) (lf 1135030259721961526) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072701) (lf 124806382125104) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414891845003001860) (lf 9060728890) (lf 999907978860281926) (lf 88255274414891845003001860)) (node (lf 13893197963) (lf 8043708252224643252268) (lf 13893197963) (lf 13893197963)) (node (lf 811075) (lf 927853679062138956) (lf 811075) (lf 811075)) (node (lf 3277089) (lf 1022438072430329888) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646761) (lf 3539291) (lf 999917872787210328) (lf 1646761)) (node (lf 8707709976289488486540) (lf 126452897923174) (lf 8191246169420499304480) (lf 8707709976289488486540)) (node (lf 5704933443) (lf 119855223881774) (lf 5704933443) (lf 5704933443)) (node (lf 7315497005) (lf 119855223881812) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422740499) (lf 5637373957) (lf 8560226075896518934540) (lf 3422740499)) (node (lf 12416622745) (lf 5637619740) (lf 8560289157077627813956) (lf 12416622745)) (node (lf 1117012018962432152) (lf 8486511179185817124916) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 7852564533) (lf 1135043453995942008) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805797015) (lf 918833285130780677) (lf 1044919785878257690) (lf 10805797015)) (node (lf 98531217821735768226848774) (lf 810742494416715820) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025162959) (lf 1008918473160097850) (lf 123710025162959) (lf 123710025162959)) (node (lf 1040505) (lf 127553281785955) (lf 1040505) (lf 1040505))) (node (node (lf 88859811120682653817520134) (lf 113256409186309) (lf 8117288050842128351254) (lf 88859811120682653817520134)) (node (lf 121509793849485) (lf 981879283478380588) (lf 121509793849485) (lf 121509793849485)) (node (lf 108203214782563297027211302) (lf 963882477154910284) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408175) (lf 1022418281623388198) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155659) (lf 3309873) (lf 1022431475763118118) (lf 155659)) (node (lf 126455112851590) (lf 113258758389838) (lf 6789194535126662774806) (lf 126455112851590)) (node (lf 121510062301325) (lf 9150593961442522431532) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407143297191) (lf 8265123241897275113548) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812062219) (lf 3514795) (lf 1044959922884509788) (lf 1812062219)) (node (lf 11142328842871013457958) (lf 136347898544133) (lf 8560226086891635212320) (lf 11142328842871013457958)) (node (lf 14430134419) (lf 136347495727150) (lf 14430134419) (lf 14430134419)) (node (lf 909415) (lf 126450683117652) (lf 909415) (lf 909415))) (node (node (lf 14161191059) (lf 123151744991237) (lf 747678911533727758) (lf 14161191059)) (node (lf 16711622809) (lf 126450682773532) (lf 8560280156475442823248) (lf 16711622809)) (node (lf 52232909840411) (lf 1116991671688265780) (lf 52232909840411) (lf 52232909840411)) (node (lf 2023543) (lf 675616916563476492) (lf 2023543) (lf 2023543))) (node (node (lf 1319063) (lf 963869282075574277) (lf 846764700808478752) (lf 1319063)) (node (lf 127007486173379) (lf 1135001672419229740) (lf 127007486173379) (lf 127007486173379)) (node (lf 14967070927) (lf 112158642372666) (lf 14967070927) (lf 14967070927)) (node (lf 1024097) (lf 1022405086409916438) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1597603) (lf 3391803) (lf 1044959919931719728) (lf 1597603)) (node (lf 15637749927) (lf 117656804687958) (lf 8117288053041151606810) (lf 15637749927)) (node (lf 52232104501263) (lf 1116991671687872558) (lf 52232104501263) (lf 52232104501263)) (node (lf 108807751456828358694338600) (lf 9298276018015710412876) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81000833945388945089052676) (lf 3391851) (lf 882786900220870668) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 981879282806915100) (lf 8117450188125295378468) (lf 3959857203)) (node (lf 52232641470487) (lf 918833285130829876) (lf 52232641470487) (lf 52232641470487)) (node (lf 7315726417) (lf 9298167937122211463254) (lf 7315726417) (lf 7315726417))) (node (node (lf 10256777044238889312262) (lf 810742494416699397) (lf 6493974567954688507918) (lf 10256777044238889312262)) (node (lf 68723570810909) (lf 981897974504865820) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555817037) (lf 112155823800374) (lf 53332555817037) (lf 53332555817037)) (node (lf 8121147497) (lf 1022439170599796748) (lf 8121147497) (lf 8121147497))) (node (node (lf 53328528777241) (lf 5637586949) (lf 990883187419480102) (lf 53328528777241)) (node (lf 5973352521) (lf 963864884029079596) (lf 5973352521) (lf 5973352521)) (node (lf 53332555800609) (lf 1008923970718318650) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293449) (lf 1022405086678351898) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1630343) (lf 3293511) (lf 1022431477239513148) (lf 1630343)) (node (lf 1417261) (lf 123154228609120) (lf 8560226083593100328986) (lf 1417261)) (node (lf 8781650092566125297806) (lf 981896874993221678) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 811051) (lf 981897975176052814) (lf 811051) (lf 811051))) (node (node (lf 13892722831) (lf 3187075) (lf 6493974566855176880140) (lf 13892722831)) (node (lf 99517816152213) (lf 126450682675228) (lf 7305793455477668479024) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 918833286741590068) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 811059) (lf 1117012562409193562) (lf 811059) (lf 811059))) (node (node (lf 12416393365) (lf 94566926286892) (lf 8191237152325639897102) (lf 12416393365)) (node (lf 12416589985) (lf 1008923970718318620) (lf 12416589985) (lf 12416589985)) (node (lf 51132995575837) (lf 1008923970718318646) (lf 51132995575837) (lf 51132995575837)) (node (lf 1121531563521933496) (lf 1022438071222370318) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11476967587) (lf 6711361541) (lf 1044936278552674360) (lf 11476967587)) (node (lf 5302231115) (lf 94566456180780) (lf 5302231115) (lf 5302231115)) (node (lf 123709890961569) (lf 123153758814266) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293463) (lf 1130494776672829472) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1384583) (lf 3539285) (lf 1022438074980466758) (lf 1384583)) (node (lf 103915728511141) (lf 138547391594596) (lf 7674674284960909033504) (lf 103915728511141)) (node (lf 123709085556937) (lf 136347495596078) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224444023323630321834) (lf 1135020364251758670) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456911) (lf 9060073477) (lf 8560081960708442816524) (lf 11879456911)) (node (lf 11437512781245968695334) (lf 3892756508) (lf 8560172059089269456956) (lf 11437512781245968695334)) (node (lf 103972048137830297584074776) (lf 8265105214304626065460) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1859763) (lf 1117015861346893920) (lf 1859763) (lf 1859763))) (node (node (lf 33537051025421) (lf 123154228576302) (lf 720660612706992154) (lf 33537051025421)) (node (lf 918844288368394372) (lf 123153758814236) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332690001999) (lf 8456536118) (lf 53332690001999) (lf 53332690001999)) (node (lf 139104127525053) (lf 103364025933884) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6641602578041397330052) (lf 1008918473160097797) (lf 1044949472692207696) (lf 6641602578041397330052)) (node (lf 51132727140421) (lf 981879282807242796) (lf 51132727140421) (lf 51132727140421)) (node (lf 59930430971941) (lf 9150512914241415659596) (lf 59930430971941) (lf 59930430971941)) (node (lf 3326245) (lf 1022408385884373028) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548883) (lf 3506485) (lf 1022439172344627238) (lf 548883)) (node (lf 3288670247) (lf 123154362794068) (lf 8560081966206000955414) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 1135001672419672108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9076870067985174806694) (lf 9298140910026889052236) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13624254603) (lf 3457381) (lf 5903597691702104670220) (lf 13624254603)) (node (lf 26941189365801) (lf 138546921832453) (lf 8560280130087163756576) (lf 26941189365801)) (node (lf 102762974726248130400632900) (lf 1135043453861691438) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523735143) (lf 1135033558256894036) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 9060515868) (lf 882786900355088398) (lf 12013756563)) (node (lf 11585104750433446215706) (lf 927853678659469340) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 104576584816600607743361050) (lf 9298194940028278063156) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121147447) (lf 1022407284762116108) (lf 8121147447) (lf 8121147447))) (node (node (lf 1826977) (lf 98962757812229) (lf 972865490375082016) (lf 1826977)) (node (lf 8486430125394151096454) (lf 7527082324569524437036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 53332690051161) (lf 1035941170838618170) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227907) (lf 1022413882503069718) (lf 3227907) (lf 3227907)))) (node (node (node (lf 565253) (lf 3522875) (lf 1022425979412856888) (lf 565253)) (node (lf 12416589993) (lf 1135024762768031830) (lf 6789194537325686030362) (lf 12416589993)) (node (lf 114912858300559) (lf 119852807667758) (lf 114912858300559) (lf 114912858300559)) (node (lf 136355080093864) (lf 981897974504915022) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 112711552868493) (lf 3539307) (lf 990873291277959180) (lf 112711552868493)) (node (lf 12148170915) (lf 1116987273641295900) (lf 8560118003799113007142) (lf 12148170915)) (node (lf 103367511432038389123694614) (lf 981883680853540916) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 860209) (lf 1135024762163855446) (lf 860209) (lf 860209))) (node (node (lf 963853893275631750) (lf 94566925942828) (lf 8117288046444081840142) (lf 963853893275631750)) (node (lf 16980091053) (lf 1117005965339246620) (lf 16980091053) (lf 16980091053)) (node (lf 68725718605909) (lf 112156897542198) (lf 68725718605909) (lf 68725718605909)) (node (lf 66528440164409) (lf 1022405085873045518) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1297089471455658008) (lf 8926298166) (lf 882802293920530480) (lf 1297089471455658008)) (node (lf 13490512069) (lf 1135001672419295276) (lf 13490512069) (lf 13490512069)) (node (lf 6510288977) (lf 1135024762163740730) (lf 6510288977) (lf 6510288977)) (node (lf 3244301) (lf 1022418280818081818) (lf 3244301) (lf 3244301)))) (node (node (node (lf 204805) (lf 3440973) (lf 999902478013808700) (lf 204805)) (node (lf 26941055082509) (lf 1035951068658057312) (lf 7674593220167616217120) (lf 26941055082509)) (node (lf 53331750412365) (lf 1135019264605519918) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941731) (lf 1008919572940324942) (lf 1941731) (lf 1941731))) (node (node (lf 1140973581) (lf 3416479) (lf 8191075021639542636556) (lf 1140973581)) (node (lf 134702591025301) (lf 98959670804508) (lf 8117504237917893689392) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 8043708256622689763380) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056437) (lf 1035947769519194202) (lf 2056437) (lf 2056437))) (node (node (lf 14564139161) (lf 1135001672419213317) (lf 8560226076996030562318) (lf 14564139161)) (node (lf 13624713411) (lf 1135024762163740700) (lf 13624713411) (lf 13624713411)) (node (lf 139103322218715) (lf 117656200593462) (lf 139103322218715) (lf 139103322218715)) (node (lf 1121530463204868280) (lf 124804637294614) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12013887651) (lf 136347495383047) (lf 990895282047385660) (lf 12013887651)) (node (lf 6107553867) (lf 8043699245025388494892) (lf 6107553867) (lf 6107553867)) (node (lf 8302034753247350751392) (lf 8456536122) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3375389) (lf 1130504672277626912) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1384581) (lf 3277145) (lf 1022438075651555408) (lf 1384581)) (node (lf 130304007577741) (lf 1117019159478976517) (lf 7674692299359418548256) (lf 130304007577741)) (node (lf 941365585509941392) (lf 1117010363385823278) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 893005) (lf 1117010363385823316) (lf 893005) (lf 893005))) (node (node (lf 14026940557) (lf 98959536390149) (lf 8191201122429109239820) (lf 14026940557)) (node (lf 31339772813353) (lf 6711328796) (lf 8191291220809935880252) (lf 31339772813353)) (node (lf 136903762043081) (lf 963869284760207412) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121131109) (lf 126452293746788) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129505521677) (lf 138547391594542) (lf 846761402273595418) (lf 51129505521677)) (node (lf 1630279) (lf 8456536092) (lf 1630279) (lf 1630279)) (node (lf 69825364451415) (lf 1135043453861691446) (lf 69825364451415) (lf 69825364451415)) (node (lf 1139548160517701820) (lf 124808529608784) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 810742502202318980) (lf 1117004865827602437) (lf 1044956069761974364) (lf 810742502202318980)) (node (lf 100344827939109294114947140) (lf 94566456393772) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 107598382910851810972958756) (lf 1008918473160163404) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260711) (lf 1022420480512458788) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 1022420481317765168) (lf 1204357)) (node (lf 3825541157) (lf 138546787287045) (lf 7674692293861860409366) (lf 3825541157)) (node (lf 8707854107422429315212) (lf 9298276000423524368428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 57731273498665) (lf 9150593979034708475980) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11476885643) (lf 3408231) (lf 675621317361451020) (lf 11476885643)) (node (lf 3288703017) (lf 94561087356956) (lf 8191147092427720228900) (lf 3288703017)) (node (lf 12544308438262509879364) (lf 918833285130797108) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8523735087) (lf 138546921832532) (lf 8523735087) (lf 8523735087))) (node (node (lf 83572884127876) (lf 136348368306204) (lf 1044916486940721166) (lf 83572884127876)) (node (lf 33539064504365) (lf 1008918473160097820) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510733373595) (lf 1135006070600597556) (lf 121510733373595) (lf 121510733373595)) (node (lf 7986798679) (lf 846753702403866636) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966546575) (lf 1116991672560844852) (lf 792723704303190052) (lf 14966546575)) (node (lf 1646665) (lf 8043591158634331406380) (lf 1646665) (lf 1646665)) (node (lf 53332690018385) (lf 119852807913530) (lf 53332690018385) (lf 53332690018385)) (node (lf 3449251) (lf 1022424877619511318) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1613957) (lf 3195205) (lf 1130524465097834552) (lf 1613957)) (node (lf 1400875) (lf 1035947767908483077) (lf 8117396139432208695322) (lf 1400875)) (node (lf 122609573945487) (lf 113254932627502) (lf 122609573945487) (lf 122609573945487)) (node (lf 136355079848104) (lf 8043744299713359953998) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 918828891447050372) (lf 3359091) (lf 6493929530858903093260) (lf 918828891447050372)) (node (lf 33538930286629) (lf 3624255516) (lf 7231952435987167510576) (lf 33538930286629)) (node (lf 122610110881991) (lf 1116991671687921716) (lf 122610110881991) (lf 122610110881991)) (node (lf 974965) (lf 9298276023513268551766) (lf 974965) (lf 974965))) (node (node (lf 5972893719) (lf 918828891043889196) (lf 7674593210272011567118) (lf 5972893719)) (node (lf 1548465) (lf 119852807913500) (lf 1548465) (lf 1548465)) (node (lf 68725718605853) (lf 112158642372662) (lf 68725718605853) (lf 68725718605853)) (node (lf 66527500640313) (lf 1022413881966198798) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1319065) (lf 138547391594550) (lf 990888684977618992) (lf 1319065)) (node (lf 14027399365) (lf 94563637608492) (lf 14027399365) (lf 14027399365)) (node (lf 106389051217826615441096736) (lf 1035947767908483130) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3244303) (lf 1022425977399590938) (lf 3244303) (lf 3244303)))) (node (node (node (lf 335889) (lf 3408207) (lf 1022431477776384068) (lf 335889)) (node (lf 90673421238059478307651620) (lf 123154228822112) (lf 6789194540624220913696) (lf 90673421238059478307651620)) (node (lf 5436465169) (lf 113256409186350) (lf 5436465169) (lf 5436465169)) (node (lf 1958115) (lf 1117005965339426894) (lf 1958115) (lf 1958115))) (node (node (lf 2214731789) (lf 3539325) (lf 8191093036038052151308) (lf 2214731789)) (node (lf 9002857885867424759972) (lf 98961684070428) (lf 8560280138883256778800) (lf 9002857885867424759972)) (node (lf 48934106603593) (lf 963869282075836468) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056439) (lf 1035951066443448416) (lf 2056439) (lf 2056439))) (node (node (lf 50031738724379) (lf 98964972404782) (lf 720658413683736598) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 1035947767908483100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123160135155916) (lf 123152013983798) (lf 123160135155916) (lf 123160135155916)) (node (lf 1007675) (lf 124805576818724) (lf 1007675) (lf 1007675))) (node (node (lf 55528894341157) (lf 8456192005) (lf 1044942875622441028) (lf 55528894341157)) (node (lf 13758980235) (lf 9150503889449974857772) (lf 13758980235) (lf 13758980235)) (node (lf 1013430876934635680) (lf 1135043453861691450) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3178785) (lf 1022425977802244128) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1646737) (lf 3440987) (lf 1022438076188426328) (lf 1646737)) (node (lf 6936768500368374268044) (lf 126452293746693) (lf 8560136014899087638560) (lf 6936768500368374268044)) (node (lf 1728595) (lf 1035947767908483118) (lf 1728595) (lf 1728595)) (node (lf 7315693613) (lf 119853479051348) (lf 7315693613) (lf 7315693613))) (node (node (lf 7674638256168252850316) (lf 112155286536197) (lf 8191246158425383026700) (lf 7674638256168252850316)) (node (lf 11511308765289750265880) (lf 8456159260) (lf 8191291225207982391364) (lf 11511308765289750265880)) (node (lf 1117015867454570696) (lf 9298140896832749518900) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8389566549) (lf 9298276032309361573990) (lf 8389566549) (lf 8389566549))) (node (node (lf 85837127663781805736280076) (lf 9060728878) (lf 972862191840198682) (lf 85837127663781805736280076)) (node (lf 98530627489893313900199942) (lf 1135043453861691420) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025195735) (lf 112155823800378) (lf 123710025195735) (lf 123710025195735)) (node (lf 8523849849) (lf 124809334915164) (lf 8523849849) (lf 8523849849))) (node (node (lf 56628540203047) (lf 1135019265344110668) (lf 6493974572352735019030) (lf 56628540203047)) (node (lf 100344827939109294114897932) (lf 9298122878036193493036) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 57731273252903) (lf 1135019264605585484) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457325) (lf 1022435873675477028) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335435) (lf 3227961) (lf 1022435874480783408) (lf 1335435)) (node (lf 7046897705) (lf 9060728916) (lf 8191291199919214952470) (lf 7046897705)) (node (lf 44535523106831) (lf 98961684070446) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121032805) (lf 112158642569292) (lf 8121032805) (lf 8121032805))) (node (node (lf 24740957921293) (lf 3178857) (lf 747678911399510028) (lf 24740957921293)) (node (lf 11879686289) (lf 918828887084204060) (lf 7231970443788607258660) (lf 11879686289)) (node (lf 65427317923927) (lf 1008905279020384308) (lf 65427317923927) (lf 65427317923927)) (node (lf 7449944145) (lf 9298140915524447191126) (lf 7449944145) (lf 7449944145))) (node (node (lf 1237015) (lf 138547525812252) (lf 6936651389728249266190) (lf 1237015)) (node (lf 68723570860077) (lf 1135019264605519900) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224362949183415074970) (lf 6711361590) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16712130775) (lf 1022431474018287628) (lf 16712130775) (lf 16712130775))) (node (node (lf 1826967) (lf 98964502642693) (lf 990882087907852324) (lf 1826967)) (node (lf 7047028807) (lf 810742499382820908) (lf 7047028807) (lf 7047028807)) (node (lf 53332689952801) (lf 136347495596090) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178761) (lf 1022438071759241238) (lf 3178761) (lf 3178761)))) (node (node (node (lf 581639) (lf 3162439) (lf 1022424880169648188) (lf 581639)) (node (lf 3959775243) (lf 1135026961791287386) (lf 8560136011600552755226) (lf 3959775243)) (node (lf 131405532684431) (lf 136347495383086) (lf 131405532684431) (lf 131405532684431)) (node (lf 909411) (lf 9150548944137946316878) (lf 909411) (lf 909411))) (node (node (lf 9961448974183116652550) (lf 3506547) (lf 6493947545257412608012) (lf 9961448974183116652550)) (node (lf 11363716799950764785700) (lf 117653515911196) (lf 8191183127821809025072) (lf 11363716799950764785700)) (node (lf 119311441649815) (lf 918833285667848244) (lf 119311441649815) (lf 119311441649815)) (node (lf 974947) (lf 9150593986731289870426) (lf 974947) (lf 974947))) (node (node (lf 10268893333) (lf 981879285692973100) (lf 8117360104038119899150) (lf 10268893333)) (node (lf 1450145) (lf 136347495596060) (lf 1450145) (lf 1450145)) (node (lf 68725987057741) (lf 123151745450038) (lf 68725987057741) (lf 68725987057741)) (node (lf 136905641238713) (lf 1022424877082640398) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1843361) (lf 5637619717) (lf 936849887495585848) (lf 1843361)) (node (lf 15638077641) (lf 94564711350316) (lf 15638077641) (lf 15638077641)) (node (lf 123710025179345) (lf 123152013983802) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162391) (lf 1022439171539320858) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598057) (lf 3375445) (lf 1022439174357893188) (lf 598057)) (node (lf 97318390292645) (lf 126452897726564) (lf 7969786161343779700768) (lf 97318390292645)) (node (lf 123709085573325) (lf 117653516222510) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859787) (lf 9298194954321929224270) (lf 1859787) (lf 1859787))) (node (node (lf 5436088337) (lf 3441023) (lf 7231916387398939181068) (lf 5436088337)) (node (lf 9002857885867424645268) (lf 98962757812252) (lf 8191291218610912624696) (lf 9002857885867424645268)) (node (lf 66526963769429) (lf 1116991671688134708) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056419) (lf 9150621011627589025888) (lf 2056419) (lf 2056419))) (node (node (lf 119857170497674) (lf 5637521413) (lf 846759203250339862) (lf 119857170497674)) (node (lf 55531042086981) (lf 123152013983772) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826911) (lf 123153758814262) (lf 1826911) (lf 1826911)) (node (lf 8389369917) (lf 96766956363824) (lf 8389369917) (lf 8389369917))) (node (node (lf 95119098552483) (lf 112155823800325) (lf 1044943975134068806) (lf 95119098552483)) (node (lf 14698504387) (lf 8265069181109560524844) (lf 14698504387) (lf 14698504387)) (node (lf 811043) (lf 7896134317226884448332) (lf 811043) (lf 811043)) (node (lf 3326241) (lf 1130524463487221792) (lf 3326241) (lf 3326241)))) (node (node (node (lf 7379454317793767374980) (lf 3277151) (lf 1044959922616074328) (lf 7379454317793767374980)) (node (lf 8707709974640019669132) (lf 1135043453861691397) (lf 8560181050895361425440) (lf 8707709974640019669132)) (node (lf 5704933395) (lf 123152013983790) (lf 5704933395) (lf 5704933395)) (node (lf 16980484301) (lf 123152013983828) (lf 16980484301) (lf 16980484301))) (node (node (lf 5570224147) (lf 9060384796) (lf 8191345237617185357836) (lf 5570224147)) (node (lf 16711622837) (lf 117653516009500) (lf 8191345269503022563398) (lf 16711622837)) (node (lf 9150593986187843141784) (lf 9150593965840568942644) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 7852433461) (lf 138001326563388) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805797007) (lf 918833288956182580) (lf 738678309751390240) (lf 10805797007)) (node (lf 118211393167559) (lf 94563637510188) (lf 118211393167559) (lf 118211393167559)) (node (lf 15101321431) (lf 112156897542202) (lf 15101321431) (lf 15101321431)) (node (lf 8523817057) (lf 127558583746664) (lf 8523817057) (lf 8523817057))) (node (node (lf 127004935774371) (lf 1135020364117164037) (lf 8191075027137100775446) (lf 127004935774371)) (node (lf 121510062301381) (lf 9150566939844758159404) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407277777095) (lf 8486466156383682871372) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440943) (lf 846767996055027750) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 286731) (lf 3375413) (lf 1022435873809694758) (lf 286731)) (node (lf 126455045701766) (lf 117653516222469) (lf 7231916392896497319958) (lf 126455045701766)) (node (lf 130306155323533) (lf 9298167914032467279916) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076870068535266394310) (lf 981896875664425036) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9597722763) (lf 3375461) (lf 1044959923018727518) (lf 9597722763)) (node (lf 11142328842871013457934) (lf 136348368355448) (lf 8117540257918819696672) (lf 11142328842871013457934)) (node (lf 14698569923) (lf 8456536110) (lf 14698569923) (lf 14698569923)) (node (lf 1040495) (lf 136347495727188) (lf 1040495) (lf 1040495))) (node (node (lf 10403111059) (lf 123154362794012) (lf 792714907807514638) (lf 10403111059)) (node (lf 1116994424494424216) (lf 136347495383068) (lf 8560289163674697580624) (lf 1116994424494424216)) (node (lf 104576584825608357357961290) (lf 1135006070466183220) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523817079) (lf 1022399588180606988) (lf 8523817079) (lf 8523817079))) (node (node (lf 14966595735) (lf 981883680853491717) (lf 882793497827508256) (lf 14966595735)) (node (lf 127008023044291) (lf 94566456082476) (lf 127008023044291) (lf 127008023044291)) (node (lf 14967038159) (lf 963883575726948410) (lf 14967038159) (lf 14967038159)) (node (lf 991329) (lf 1130491477466808342) (lf 991329) (lf 991329)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 846777891659677752) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 1035945571099918422) (lf 8191075029336124031002) (lf 11879653541)) (node (lf 100949364644900102929465414) (lf 1135006070465789998) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136904835915977) (lf 1117004866230616140) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000834017446539126980612) (lf 3441003) (lf 891794099475628044) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 1008900880973791260) (lf 6789194543922755797030) (lf 3959873587)) (node (lf 52232641372183) (lf 927840484519788596) (lf 52232641372183) (lf 52232641372183)) (node (lf 893009) (lf 1008923972731666518) (lf 893009) (lf 893009))) (node (node (lf 118207768879251) (lf 810742499852582956) (lf 6789122473134578204686) (lf 118207768879251)) (node (lf 68723570745373) (lf 1008919572671741980) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725987057755) (lf 963882476215304246) (lf 68725987057755) (lf 68725987057755)) (node (lf 8121147481) (lf 1044959917515800588) (lf 8121147481) (lf 8121147481))) (node (node (lf 53328528777233) (lf 117653515976709) (lf 999890386674237478) (lf 53328528777233)) (node (lf 7047094345) (lf 981879282806997036) (lf 7047094345) (lf 7047094345)) (node (lf 6510321745) (lf 117654455763002) (lf 6510321745) (lf 6510321745)) (node (lf 3326217) (lf 1022407285701640218) (lf 3326217) (lf 3326217)))) (node (node (node (lf 139271) (lf 3342663) (lf 972880880249536572) (lf 139271)) (node (lf 24741897609229) (lf 123152013983751) (lf 6493992592248802672672) (lf 24741897609229)) (node (lf 8781650092566125265038) (lf 1008918473160097838) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 614443) (lf 9150566958536455831630) (lf 614443) (lf 614443))) (node (node (lf 13892706443) (lf 3219847) (lf 6936696424625011425292) (lf 13892706443)) (node (lf 103916265447589) (lf 136347495284764) (lf 7674728336952530599984) (lf 103916265447589)) (node (lf 8191327264458147414166) (lf 9150503893848021368884) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 679987) (lf 1135026961187111002) (lf 679987) (lf 679987))) (node (node (lf 14563877013) (lf 1035922479140667397) (lf 8117459183229922230286) (lf 14563877013)) (node (lf 103366442483872) (lf 117654455762972) (lf 103366442483872) (lf 103366442483872)) (node (lf 68725718556701) (lf 1035945568885194806) (lf 68725718556701) (lf 68725718556701)) (node (lf 1121531563521802424) (lf 1130524462279262222) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013838499) (lf 9060515898) (lf 882808890990297148) (lf 12013838499)) (node (lf 5167996995) (lf 7600977387255553949740) (lf 5167996995) (lf 5167996995)) (node (lf 123709890896033) (lf 126450683117626) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326231) (lf 1022413883174158368) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646727) (lf 3424599) (lf 1022439174492110918) (lf 1646727)) (node (lf 97318390243469) (lf 8456536069) (lf 7969822190140798730272) (lf 97318390243469)) (node (lf 123709085556881) (lf 138546787287086) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941613) (lf 1008923970718318676) (lf 1941613) (lf 1941613))) (node (node (lf 14026940559) (lf 9060139013) (lf 7231970430594467725324) (lf 14026940559)) (node (lf 11437512781245968695318) (lf 112155286749212) (lf 8191246184813662093372) (lf 11437512781245968695318)) (node (lf 123709622509769) (lf 963869283015376948) (lf 123709622509769) (lf 123709622509769)) (node (lf 1728691) (lf 1135030259856408672) (lf 1728691) (lf 1728691))) (node (node (lf 51129237069837) (lf 8926298158) (lf 747682210471264282) (lf 51129237069837)) (node (lf 109964384813188) (lf 126450683117596) (lf 109964384813188) (lf 109964384813188)) (node (lf 69825498701911) (lf 1117019159478976566) (lf 69825498701911) (lf 69825498701911)) (node (lf 1139548161054703836) (lf 124807187431484) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 774711505958748292) (lf 112156897542149) (lf 990910675210174552) (lf 774711505958748292)) (node (lf 44535388872717) (lf 1008900880974118956) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731139018789) (lf 927853681880711244) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162407) (lf 1022413883442593828) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548899) (lf 3522869) (lf 1044959919260631078) (lf 548899)) (node (lf 3825541159) (lf 6711574533) (lf 7674674279463350894614) (lf 3825541159)) (node (lf 8117504253868195217548) (lf 94566456524844) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908841) (lf 981896877409255500) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 3506533) (lf 6493893502061884063756) (lf 10403045515)) (node (lf 3288719405) (lf 138547391611004) (lf 8560289137286418513952) (lf 3288719405)) (node (lf 12544200349672429731908) (lf 136347898544174) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 7449927759) (lf 126452293746772) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 126450682527749) (lf 972858892902662158) (lf 14161240211)) (node (lf 94905178115550791936065562) (lf 112155823800348) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825607806998102042) (lf 1035926878798266420) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523800679) (lf 1022408384273760268) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111055) (lf 98964972798004) (lf 990879888884596768) (lf 10403111055)) (node (lf 8486466154191170060422) (lf 7600869300864496861228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332690051153) (lf 1117005965339246650) (lf 53332690051153) (lf 53332690051153)) (node (lf 3293443) (lf 1022418280549646358) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1155205) (lf 3350935) (lf 1022431476971077688) (lf 1155205)) (node (lf 15637815465) (lf 1135024762902249558) (lf 7674638252865355120666) (lf 15637815465)) (node (lf 122609573945543) (lf 138546787041326) (lf 122609573945543) (lf 122609573945543)) (node (lf 128108541313192) (lf 1117005965339295822) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 774698310208405636) (lf 3285391) (lf 999880490532716556) (lf 774698310208405636)) (node (lf 12148170899) (lf 1135001672419213340) (lf 8117504232420335550502) (lf 12148170899)) (node (lf 122610110882003) (lf 1008905279020417076) (lf 122610110882003) (lf 122610110882003)) (node (lf 7047094321) (lf 117656200708182) (lf 7047094321) (lf 7047094321))) (node (node (lf 1253401) (lf 94567060160556) (lf 8191075022739054264334) (lf 1253401)) (node (lf 139100905971885) (lf 1135020364117164060) (lf 139100905971885) (lf 139100905971885)) (node (lf 51133398294557) (lf 1035940071326974006) (lf 51133398294557) (lf 51133398294557)) (node (lf 8121032793) (lf 1130491476929937422) (lf 8121032793) (lf 8121032793))) (node (node (lf 1297089471455658000) (lf 126452763508790) (lf 891809493175287856) (lf 1297089471455658000)) (node (lf 14027399367) (lf 94566456148012) (lf 14027399367) (lf 14027399367)) (node (lf 53332287299617) (lf 117656200593466) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326221) (lf 846761398985261082) (lf 3326221) (lf 3326221)))) (node (node (node (lf 335877) (lf 3457357) (lf 1044938474623098940) (lf 335877)) (node (lf 33538393350157) (lf 1135030259721961477) (lf 7969741125347505913888) (lf 33538393350157)) (node (lf 5436465229) (lf 112158642372654) (lf 5436465229) (lf 5436465229)) (node (lf 2056429) (lf 9150593980134220103758) (lf 2056429) (lf 2056429))) (node (node (lf 2214731791) (lf 3441021) (lf 8560009903114404757516) (lf 2214731791)) (node (lf 103915996881045) (lf 98959939239964) (lf 8191291214212866113584) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 8265069185507607035956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007267) (lf 9298276025712291807322) (lf 2007267) (lf 2007267))) (node (node (lf 7969822190145161576596) (lf 1135001673023848492) (lf 8117540248023215046670) (lf 7969822190145161576596)) (node (lf 14161584323) (lf 117656200593436) (lf 14161584323) (lf 14161584323)) (node (lf 139103053766861) (lf 1117012562409111606) (lf 139103053766861) (lf 139103053766861)) (node (lf 1024123) (lf 137998776827926) (lf 1024123) (lf 1024123))) (node (node (lf 8338730055520019054755) (lf 138546787074053) (lf 999902481302143036) (lf 8338730055520019054755)) (node (lf 13893214411) (lf 8265060173910305767468) (lf 13893214411) (lf 13893214411)) (node (lf 1013431976714764448) (lf 1117019159478976570) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440925) (lf 846764697520144416) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1646725) (lf 3342681) (lf 1130524466708447312) (lf 1646725)) (node (lf 103915460010125) (lf 1135033558256893957) (lf 7969840204539308245024) (lf 103915460010125)) (node (lf 1008921229322190992) (lf 1135024762163740718) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 892973) (lf 1135024762163740756) (lf 892973) (lf 892973))) (node (node (lf 11879587985) (lf 98964972404764) (lf 7674728317161321299980) (lf 11879587985)) (node (lf 31339772813337) (lf 126450682740764) (lf 8117540273311982485564) (lf 31339772813337)) (node (lf 136903762043033) (lf 8265123228703135580212) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121131093) (lf 1135043453861691492) (lf 8121131093) (lf 8121131093))) (node (node (lf 51131384602653) (lf 138546786975751) (lf 882790199292624922) (lf 51131384602653)) (node (lf 47834058006599) (lf 1117019159478976540) (lf 47834058006599) (lf 47834058006599)) (node (lf 69825364451407) (lf 136347898544182) (lf 69825364451407) (lf 69825364451407)) (node (lf 9335178535360133824700) (lf 118757188722776) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1368103) (lf 1117004866700378188) (lf 1044957169273602142) (lf 1368103)) (node (lf 100344237589254090412032012) (lf 8043744281021662281772) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 107598678058756990325784612) (lf 112156897607756) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3309863) (lf 1022424878559035428) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 1022424879364341808) (lf 1138823)) (node (lf 7046766629) (lf 138547391594580) (lf 7305793441184017317910) (lf 7046766629)) (node (lf 8707854109071898083468) (lf 1116987274044571692) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121032807) (lf 9298167931624653324364) (lf 8121032807) (lf 8121032807))) (node (node (lf 13624369291) (lf 3424615) (lf 693635715870965772) (lf 13624369291)) (node (lf 3288702993) (lf 810742494416699420) (lf 8560081973902582349860) (lf 3288702993)) (node (lf 12544308438262711230532) (lf 927840484519755828) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 7449731119) (lf 8265123247394833252438) (lf 7449731119) (lf 7449731119))) (node (node (lf 810731505810817156) (lf 136348502523932) (lf 5903633721598635327502) (lf 810731505810817156)) (node (lf 33539064504349) (lf 112156897542172) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956933029675210) (lf 112155286782006) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7986798647) (lf 1022420478901846028) (lf 7986798647) (lf 7986798647))) (node (node (lf 1826971) (lf 1135006070465789957) (lf 846766899831734308) (lf 1826971)) (node (lf 4899528773) (lf 8264952087519248678956) (lf 4899528773) (lf 4899528773)) (node (lf 6510338137) (lf 123151745450042) (lf 6510338137) (lf 6510338137)) (node (lf 3514795) (lf 1022425977131155478) (lf 3514795) (lf 3514795)))) (node (node (node (lf 122887) (lf 3227973) (lf 1022439173552586808) (lf 122887)) (node (lf 3154485291) (lf 1117012562409111557) (lf 7231970438291049119770) (lf 3154485291)) (node (lf 131405666967695) (lf 5637619758) (lf 131405666967695) (lf 131405666967695)) (node (lf 893027) (lf 8265105228598277226574) (lf 893027) (lf 893027))) (node (node (lf 918828891648401540) (lf 3391859) (lf 8191029985643268849676) (lf 918828891648401540)) (node (lf 93091568025198314593337380) (lf 3892690972) (lf 7305739412282139934768) (lf 93091568025198314593337380)) (node (lf 135804653084887) (lf 1135006070465839156) (lf 135804653084887) (lf 135804653084887)) (node (lf 958563) (lf 1117010363788755030) (lf 958563) (lf 958563))) (node (node (lf 3825475609) (lf 94563637493765) (lf 6789194530728616263694) (lf 3825475609)) (node (lf 1548449) (lf 123151745450012) (lf 1548449) (lf 1548449)) (node (lf 53332555767885) (lf 113256409186358) (lf 53332555767885) (lf 53332555767885)) (node (lf 136905775456473) (lf 1022418280012775438) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15100813465) (lf 138547525812278) (lf 999895884232376368) (lf 15100813465)) (node (lf 14564270277) (lf 963864884029112364) (lf 14564270277) (lf 14564270277)) (node (lf 123710025212121) (lf 1117012562409111610) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260687) (lf 1022431474957811738) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598033) (lf 3457359) (lf 936856482887630916) (lf 598033)) (node (lf 90673421238059478307651596) (lf 123154363039840) (lf 7231916398394055458848) (lf 90673421238059478307651596)) (node (lf 6510223437) (lf 1117005965339246638) (lf 6510223437) (lf 6510223437)) (node (lf 2056431) (lf 1135020364117344334) (lf 2056431) (lf 2056431))) (node (node (lf 3288473613) (lf 3359103) (lf 7969741114352389636108) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 963869282075574300) (lf 8560289146082511536176) (lf 9002857885867424759956)) (node (lf 66526426882133) (lf 981883680853753908) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023651) (lf 1117015860944076896) (lf 2023651) (lf 2023651))) (node (node (lf 10404368996933625331722) (lf 3892690949) (lf 747680011448008726) (lf 10404368996933625331722)) (node (lf 1613893) (lf 1117012562409111580) (lf 1613893) (lf 1613893)) (node (lf 138553499295962) (lf 1035951066443415606) (lf 138553499295962) (lf 138553499295962)) (node (lf 2072827) (lf 124805711036454) (lf 2072827) (lf 2072827))) (node (node (lf 88253503491431971867082756) (lf 8926511162) (lf 936857584076980294) (lf 88253503491431971867082756)) (node (lf 13893198019) (lf 918828890439909420) (lf 13893198019) (lf 13893198019)) (node (lf 827491) (lf 136347898544186) (lf 827491) (lf 827491)) (node (lf 3211553) (lf 1022431475360464928) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384601) (lf 3473755) (lf 999917871176597592) (lf 1384601)) (node (lf 8707709976289488486564) (lf 126452763705446) (lf 8560172043696106668064) (lf 8707709976289488486564)) (node (lf 5839167571) (lf 1117012562409111598) (lf 5839167571) (lf 5839167571)) (node (lf 8389501005) (lf 1117012562409111636) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 112159246352412) (lf 7969930265536739541004) (lf 1204243)) (node (lf 11511308765289616048152) (lf 112155286781980) (lf 8117540277710028996676) (lf 11511308765289616048152)) (node (lf 1008925627905540248) (lf 981883683269722164) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389566517) (lf 1117019159881777254) (lf 8389566517) (lf 8389566517))) (node (node (lf 10478164998020038606860) (lf 98959670804485) (lf 990876590349713434) (lf 10478164998020038606860)) (node (lf 98531217785703672605851654) (lf 136347898544156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025195727) (lf 963882476215304250) (lf 123710025195727) (lf 123710025195727)) (node (lf 1040509) (lf 138003474448476) (lf 1040509) (lf 1040509))) (node (node (lf 88858040197222780681601030) (lf 112159112544332) (lf 7674566193072293806102) (lf 88858040197222780681601030)) (node (lf 121510062301387) (lf 963864886713696300) (lf 121510062301387) (lf 121510062301387)) (node (lf 108203214782563847118798918) (lf 112158642438220) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506477) (lf 1044959919126413348) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597579) (lf 3277113) (lf 1022438073504071728) (lf 1597579)) (node (lf 11342766245) (lf 981902372551442437) (lf 8560226081394077073430) (lf 11342766245)) (node (lf 61029271347279) (lf 981883680853491758) (lf 61029271347279) (lf 61029271347279)) (node (lf 7047258185) (lf 9150621000632472748108) (lf 7047258185) (lf 7047258185))) (node (node (lf 42333143965709) (lf 3260777) (lf 792714907673296908) (lf 42333143965709)) (node (lf 97318323159184) (lf 927836086473162780) (lf 8191201135623248773156) (lf 97318323159184)) (node (lf 52232775720983) (lf 98962757828660) (lf 52232775720983) (lf 52232775720983)) (node (lf 7449944113) (lf 981902374967394390) (lf 7449944113) (lf 7449944113))) (node (node (lf 10256632912558071889926) (lf 8926511132) (lf 7305586271203111387150) (lf 10256632912558071889926)) (node (lf 68723570860061) (lf 112158642372636) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956382669815962) (lf 126450682773558) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577781975) (lf 1022435872064864268) (lf 16577781975) (lf 16577781975))) (node (node (lf 1826959) (lf 98964973010996) (lf 792724803814817830) (lf 1826959)) (node (lf 5436416069) (lf 94561892745260) (lf 5436416069) (lf 5436416069)) (node (lf 6510338081) (lf 138546787287098) (lf 6510338081) (lf 6510338081)) (node (lf 3211529) (lf 1130524462816133142) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1171591) (lf 3211591) (lf 891816086956720188) (lf 1171591)) (node (lf 11611234467) (lf 119855693938778) (lf 8560172040397571784730) (lf 11611234467)) (node (lf 8781650092566125297862) (lf 138546787074094) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 909387) (lf 9298122896727891165262) (lf 909387) (lf 909387))) (node (node (lf 9961593089371192508422) (lf 3539315) (lf 6936669403027247153164) (lf 9961593089371192508422)) (node (lf 11363716799950966136868) (lf 119852807602204) (lf 8560118009296671146032) (lf 11363716799950966136868)) (node (lf 135804250415255) (lf 7896125296833490157620) (lf 135804250415255) (lf 135804250415255)) (node (lf 974931) (lf 9298167939321234718810) (lf 974931) (lf 974931))) (node (node (lf 12416393367) (lf 1008900880973791237) (lf 7674674275065304383502) (lf 12416393367)) (node (lf 12685090993) (lf 138546787287068) (lf 12685090993) (lf 12685090993)) (node (lf 53332555702301) (lf 138546787287094) (lf 53332555702301) (lf 53332555702301)) (node (lf 136905641107641) (lf 1022425976594284558) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15100813457) (lf 119852807700485) (lf 972878684514615352) (lf 15100813457)) (node (lf 15638143177) (lf 1035922479140782124) (lf 15638143177) (lf 15638143177)) (node (lf 123710025179297) (lf 1035951066443415610) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211543) (lf 1044959918455324698) (lf 3211543) (lf 3211543)))) (node (node (node (lf 79791760605869320014184452) (lf 3424597) (lf 1044959921273897028) (lf 79791760605869320014184452)) (node (lf 97318390292621) (lf 136347495727109) (lf 8117360113933724549152) (lf 97318390292621)) (node (lf 114912858316945) (lf 119852807913518) (lf 114912858316945) (lf 114912858316945)) (node (lf 1859755) (lf 1035941172449427534) (lf 1859755) (lf 1859755))) (node (node (lf 5436219409) (lf 3473791) (lf 7305703363693911605260) (lf 5436219409)) (node (lf 31339772698647) (lf 1116991671687872540) (lf 8117540271112959230008) (lf 31339772698647)) (node (lf 66526426865737) (lf 1135006070466052148) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056403) (lf 9298194964217533874272) (lf 2056403) (lf 2056403))) (node (node (lf 18143888236557) (lf 8926167086) (lf 990874391326457878) (lf 18143888236557)) (node (lf 97926090784102505085681668) (lf 1035951066443415580) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690034775) (lf 126450683117622) (lf 53332690034775) (lf 53332690034775)) (node (lf 114852565098911132447113276) (lf 138000521658416) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 99517145063587) (lf 112159246417996) (lf 972891878654148688) (lf 99517145063587)) (node (lf 14698504331) (lf 9150512896649229615148) (lf 14698504331) (lf 14698504331)) (node (lf 1892579) (lf 8043708269816829296716) (lf 1892579) (lf 1892579)) (node (lf 3178789) (lf 1022439171941974048) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1138699) (lf 3318163) (lf 999920070199853148) (lf 1138699)) (node (lf 8707709976289488437388) (lf 1135043454465704056) (lf 7969930276531855818784) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 1117015860944044078) (lf 6107619411) (lf 6107619411)) (node (lf 16980484269) (lf 1117015860944044116) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134659219) (lf 117653515763717) (lf 8560289126291302236172) (lf 10134659219)) (node (lf 136901614280873) (lf 119852807700508) (lf 8117540284307098763344) (lf 136901614280873)) (node (lf 1117015867454455960) (lf 9298167918430513791028) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16980582645) (lf 1022395190134030348) (lf 16980582645) (lf 16980582645))) (node (node (lf 1319067) (lf 98961684070405) (lf 747685509006147616) (lf 1319067)) (node (lf 127007486189767) (lf 981879282806931500) (lf 127007486189767) (lf 127007486189767)) (node (lf 15101321423) (lf 1035940071326974010) (lf 15101321423) (lf 15101321423)) (node (lf 1040481) (lf 127553281941608) (lf 1040481) (lf 1040481))) (node (node (lf 92370185240710) (lf 1135020364721520718) (lf 6789149499130388987926) (lf 92370185240710)) (node (lf 130306155323589) (lf 981879285223211052) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407277777063) (lf 9150548943038434689100) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457327) (lf 1022420480646676518) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p36828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x142242bc8b310ad506625886e8a81300c40199408a82f0ac437454158eaa08ec1845413856e223644688b31015504644588c30fe5503e3ff8828a68b4d14364540d83aa3fb2a05c20b201d502617e82d8a80f22cc44654058d1a17da3d0c8c10f42017aa01c85b035620bc3ee54018fb606c2674c05f19d2075a9ffc88b1186233a9fec1390b620e849ebc1b127ae13929fdc8690f7b23143de53f989e601f245bc8cd116e1b229fbc1ab27ab4f543e0486b90d623049fac7d903614fce18c8bbaa7e32e7418c8bc483671f640d953ed8a4e4fb2805c80510fe1ee27a3d0211e8e0a0c80553ef9ce6150c70253ed8a6214b46f653eba7d6157c2b085631c814fae9f58e530ad63a9a9f5c56d0ade38da9f4ce430ae23a5a9f3ce9f0aca392a9c0c5670ad238d2292d3810a4a385c2958e808a4b148c2928df4a7033afc70685371cf11eae9c087aaa7cb0e3c22453e38e1e1c5c6b853e1854a0a9c65053df9186204a9eec6fb1173230c45c86c8a7b7230443553d98faa1ec646287b0a7af21ac9eac8c10fb1228e9ea88a31d394f562b685711c914f4e44c8828a7a3231c3d540ef829603bc03e53cf863a0c6449353cd87761d0a9e4c5631d314e4642e849099d31f843cf4cc7904a2042163c2c705b929ae5348a6b00f92e66073807c9153053403e48798e2215b423f850910f2221441588e1061a19043b948a38ade38fa416c82d106221ea327c64f1969219e46188668c9f344c67493c91a2219fc5cc82390cfa331c3aa86510c9e1dfc67e88a3079233cc438854d27220c4c28d88d902a2208c18648a3a7923444343867f173208e468285d70cfa331c3aa86670c92228c45488d9116620a443b939119e64f3418d8adea79b4d3456f53b981e601f29a6c75502aa14cc9a653918fe2221c9e48d110efe33f4674867f173208e468285d70cfa331c33386510c9e21c41898adf0142337412b86f906ba1ab42f44ce999d24e446794ce9a792344433e8cc7277233a29e5c831105933a69e48d110cfa331c1e4855d0cfe2e6411c8d050bae1d543338d130d0e1dfc3248cfd115222cc43b850708fe33a244cc8b311314f263bb8d12a72f1d549cb53c7a67223229e2c47f0abe141a9cdc5d927354f0e32e86e30a394f061b985f6a66b14fc33d80a126694efe050835d07e54ef61e7840ca7771f6c3d1c7a300bd2076460881ca77314cc56f4ce98afa33a2410c87f10411e6e3cd87f0919722a432448718a9a1dac36885168f271e4c46544f9a772219a27ac8d910e1133627a807909f1131e26686d9098d4ee646188dca76f0f6c1eb80268bf717642fd53b58bbe1a641c4871f0c1908062ef85e304014ece3cd88a30c914ec62be85d2a75f214444287f68f2f1e5c43c4873919a21ca9d6c3df07ba009a9d5c3d507a2009a9d4c44f07e111be2378872a74f18442fc53a5912e23729d1c5e10bc6009a994c4810b06147a427c8b3109d22962a89328900319bc22783c501420fc23fdc4790a56141a144c5d90c9222943c987fb112a236c14485fb084a1dca3ccc79910014e863fe88979186225a9cfc23b05094e7611b828f05094c5698a8648a7370dcc2fd53998c9221dc45988a8a6674ccc3b953918af24e446895397854e0c229cac23b054e0c429c9c47709514e463bf8cfca71f141c1f8938d90e2236442552d78d621aac96b538b90e2236446447ff91661ffa9c4c7ff1166237a0ffc04303fd4e1e17a805f103e1e8e45787a2a70b0d2c1c645ff808617fc10042dd8066087c0e181e885a70b4c36982dca707010c11081fe815f00bc13580aea703231c3eb537f890214629bec0d50351040e08281030dd14dee018870102354de61d7843108d94dde25784b70dd14dd6018814500f94d8630183b326c14dce2ef86050cc94dc60e181e6a6df01141a883cf07154db6110821f04ed090e0e48242a6d70eb41d7840ca6d305341df9364a6cf1a641e78664a6c3010c9b053658086088c03e41138202044a9b1c101028a044a9b0c203004a0e3a9afc3af26bb10bc238535b808a0ecc03e52858d5a1ac4942535984de4d529abd35501621a0413b5355805e02ba3f0c8c70fc14d4e10f80430386080a9a8c0430442081241ec8c510794d3e232807ca6631d541e4815526621e6c4118871269b0c3c363850ca6631f34425933102e94d2e0ea83210f294d26181830500f94d1e1de807c8c6f18dc3af88c90f36208c45a83090c8a1b2231bc6370c761b2418493459172230c413534381fe0462990c7590aee4c823cac54506ba1be405085d70be2222c3ca93418fe6213498d864707e54cfe03884f6a67b2144324879711554cee0ac815b004d4ce646c8822a66f06e407a446f8f26236a234c46900ea11ba99ac44d078a0fc2985d30b0a3d4c6e33d931aa6674c7418653178bae1bec33a9316a66316cc1f8532f8cfa1552996c87108f20d743cd885d09194cae3ac83d30a394ca633e876ca32f0c840ea9196a64f0bf416b5325876e1d0a991c75909021604990c3d90a2d4c7e3ac84810b020f6428f531d91b620964668824a637028412c5319854a0c2298bc1d50be121663d888c510b14c5646688a4a6270a9c18753118ea611e42968506a61f0d2c1d6836691af236446b530d8a6e1232985c4870912009a5c1c351072518b611d8239170518ae315807b0c59) (ReplayFast.packedGroup 6 0xa9418754b784720c32a5ac08b26a952ce0a4807ca88b0f4ca2254b188ba52be2a585d0a95b1f440ba54ab871210faa54c34f06c9529e37e88b8a94b501c2f454a38c1e1d0aa50c01d056107960e381e4a93f0d2c1c5549d86ba12341f6949b909e2182a4cc6ed08fe135ca4154978aa2519aa4ac3bf0c0d524e27886270e85524611281fea91f0c943af548d86be20ec02f548b89ae12a2a44c3b107661d0aa43c8b711b552163cb88aaa9070d749e054818dfe5094a3fc3bf0e8d51f623185d2a8f706fc9a45479846218ba402c2310c651e7e402879ea8ef051408b547583aa204aa39c613266319cc99853c18a564f043fd547188ba51be2a885d0a8db236c43987faa7174e2c3af546b8cf21d7a986c35d09a611dc37c930ca8d31e2c3d954678cfa1d9aa32c6510ecd518e22e83cf087d518638a88df11ba226443388b10952183ca2fc4d10e9551762f4945b891a5166431888ea8af19f42a78766a8a708eca29545587b2153428b5453863e1d7c9e3830ca8a319f43b4544f8cfa1db2a22c54b0a2d50ee11381eca84b1bfc3a2541b845e18baa02c47927cb0f3428353c5853a0a6c03e53c1891a4e7642f8874a71f183c2f453578aea4d362408516a6630d742f453198ce21d7a989c23b06214c2e11786328883196422048d986960e3a3fdc3c90ff5204e37d881285131a5c14448cd8a664cc2465c753271d18de3a78636918f005c9f248c587924d3243cc75510f1230e3ac930a918300bc9ab48bf8e2a4f02438c75910e11e5633d8794917b1764a2248bb8ea250ea45ac6d9284922ce3aa931891631764a0248af8ea2506a456c7532789227e345939c8ff71d4c3fd430d8eaa0c322f4c5d70bd117de2ec85f683b300ac0ec41db8056076a0ebc02b03ad0d86016836086bf00b41af4363805a0d8a053c029014d028e01480a2814b00a405241238072048a090c0390241049601c8124823f00e408f40bd806e02f2060c037018102fe01b80be818700dc06141f9807607e20fdc03b03f507de01d81f691271d549894377807a0dda1bcc03d06f10dd601e837486f700f41bd45f98bb217e2444c8cd1111212646c8848910b236444947ed915e1fb2421c8af113d200e45788028f6f22bc3db4841915e210a3c6c8c10f1920de46088368fd723043f547c191821f02418c8c11081205e4188816901f20c440747f990621fe23e9c8310fa5218e442886290a3221442847d1910a1f42450c8b311950eae45983aa911722cc45848099186202242fc8c310bd2206461888a905f20bc440483b905e20ea437c82f10dd216e417885a908f20bc423487f90fe2282402c87f10091fbe43f87ee8fc721fc3f1478b918e1e2a41ac8c710691e2646287888fcf23143f346c9917e1b22455c8bd0d91229e45d86c8909322d43644649915a19223d3c8ab0c911e964538648875721241d5405f8f4e017a3cfc7a500bd1e763cf805e8f231e7402f40118f2200423c7c78f00211e363c680108f171e2c008544d86ba19cc37c83f3013609f40e885f0a6671a543a8815504764cca9d3c6850bb24e9a184c75506110c463aa831086171d54185430f8eaa0c3a3afc74f0ebd1dce3a887728a171d4c285450f8ea6143a283c7530a0d14263a985088a1b1d4c28645eb8bae17aa2f7c5d70bdd17b62eb85ec8be3175c2f8534b8cf64d2aa21c045288510ae022842aa8131c04a0445ff844217faa25c21f03fd02be07580aea70b01149c248a58eae2292994c75926514dfe3ac937ea6e3087c9b84243812a090a9b1c03126c54d861129360822700c408942038086080a103c043040d0e3e022838e872701141c9438d808a0e321c5c04507150e460228390970701145c14205808608120f3c03303cd146e3ac851a8a331d6428c451f8eb2147a28bc7590a2d14763ac851c8ed71d5c3b540b5805e02d2058c02f0161073e2f181ce86ab17841aa41198062046208ac0310229032601f80c88c1b177c306534380624d0a096c041025902ce01780b2816f00bc05b41178062045a08dc0310235182e2ef860a8c13177c30446078bbe181a0f2c03303c907b601981ec83d300cc0f441eb806607aa1b2c03506c90da601a836886cf00d41b3436b806a0daa3b7c7570edd1db63ab876c8ed31d5c3b447678eae1d9a9e1c759278508060218200a61f00d498747898f120042049c0930cc94ace35686b125650d4e1c785e106a61ba2a24c6e90222511a974c483090a009a937d2e924da16b493752e98b6616c497454478cbe197404c93a2a88b1a342fc442b8856510e1a8838ca8831b3c36b8742a87f19d40ea8254a87b0114263543b8d221c3c3b954398bae176477554378e1e1c44759542ba85615a42b38e3ea85739442b88ea48e9b50ac3a654358e3a13243688746a8671a543468c88a7cb007c1ed93e4a85715a42b18e488e9b39442b78ebe8e971d2c365874c8e7b1cf439d814ea7f313c49fc4e0da8562c746fa852f1c1950c627985d2a85f13bc263542da3d605b4857542ba85615142998e78a8572cfc2958b58a8530bf416954278a8e286a411c5d90d221c5c0fa85f88f371e6c41154258da212cc3a35423a7420a12409c5d7110e201c2f582b70c1e0bac3a242e7904e230c40982e6a843202c3fac8b30fe9507e1e69310a83b0dcc833531984764c62a0dc47f0ada)) (q (ReplayFast.packedGroup 6 0xe3ab09c5b10b6641aab08d3d10145583e1fe83b506c9583616f8f84abd700c4af5560b8bbe58265b4861116dd581e0a2811aac0b177c59d86111671580e1da80ed080211cab00c5df00ce019431755ff9eea05b478155fd9fd2179c81555fb8c222d7aaf6d08502c657b2abfc0ed2afd4fd63d093f4abf341cc3589024abef03b423553cd8dae1b3c1de93cca9131b5c3679488abeb056c0ac93a2abe708a40f455f18df6179c15b53e9a7d64fa2af7d06720f212847d055ed9f7e42140b68f7d1e4e57ae08095e981124e8aaf3c07900ee18baaf2c6cf0ecd578e43d93cb061557861e6850aabbf0ef4aeec0f308e1576e2b685631b49368e6d185671b6157660e582b0abaf050425e812cabab050425e95d3876213eaae8c34b06cd573e1ec84448983130426186e8ab9b088c10155cb81d64d52acec143022d524630694910c0d4b0e0a38112a53f1bb4ace50eda1da4a7c12692c2a98703c4a6155c987a6152c28d55c786ba56daae2c3d30a2d570e26795c1828213faad6c02103d122fe2ec88beab531aac21353678e322122562ca950eee2b22561c48109892afe1c4871f098906ce3d081b2957b177c9b34abb87a64ca255cc32905a92ade2ba937e956b15d4a224a95956e2ad4562870315662ae43b68abd0cfe0c5454a4ab9958a1c0c55982a50eaa2b0c55d8ab5114a2ae41ae86730dfe2b1cad685d72b52153455f84791092221cace4abd958a1c0c55982a515862aec55a88a515720d7437f8ac72b5a175c36895a90eda19fc54a823903aa187455e88870bdd2ad65628ac30bae1bfc563870315662aec36895a906261d8cad6832d156a2a5455b86750472075455e88870c3a17aa55ec7552b524ce4424830f08f211dc0a88abf157a15d428c55bf836e13ac2e955bd83aa229ca0385eaab5f4ecc3f855ad8e0e2b2aa3ec8a1114d2ad61958ab515652b165628ac70ef62b2a562d49715722aec562835d15852b16a4b8ab90cda525c55c95ad0a9a2afc55d85212b7a2b1456153c1837651f2562c4792b5217a43078611158a1c6c3a184d109d24f04ad78abcab7b0f2423c95a9110e223c27a885110c6141c1f6848d0aba112c26895bb837a174aadcd40710ed56de2f483ed2b6b214444755af8ada2b2a992c36b07724c92ad6d4970ece1dac333867f06260cac55d8ab915860d742eb8a952b522acc0ea85f1110e2244a03880f2b5e56b42748abd08ee2b2c3888751114e2ad61518ab4ab6708ac0f655b187720daaad7d5a90e0a1c745658abd156a1d4423b82a3109156b63a382eb057d56ae195876aab532b0c37c8abaab4f0bac2688746ab4b08e418455a38cfa53c29dec45d277956861ab8414ab3f1b6c16a559d8c3a17a2acdc6110bd156660a384f6902f208c0fa889b102e0ba2acbc46908e6039c2245561aac20d92acac73b0e6e1ba2093c0210036049ca90410b825a042608581090dd1564e1ba9591908e1eeaac7c64b0cb2104220bc4170ca2103aac6c40b07f61992a01c0dd28061162ac5c143022956263de811e87ff0ffc1b25587804200740ae854f066156161de8472ab070b2c08b5559877e5562223c8470f8d11062208446ab0303cc239557f880a11caabec0ed08e1002e08f800b03ed55ee3258659082555e60a584fcaaef1844758557580f601cc23855738c220d82ab8c39d0f4155be381876eaadb0fe42038664aad708c41df87410c6955a621980c8aacf0434ab2c08902b9558e44c88a6aac313dc22e838aaabf043437441c7838e07a2aaec5c309ed0b46115802102060b440f4555b8e6e12ec27d55598e8218caaabc6030c5d555624c84f6aaa7040408a487d8f6e21f2aa8c0890161553e736877b1ce155363bf8e7caa970b7c0e081faaa93020405f80a527a21ecaaa3c07108d9030604080c0aa8b03e40ab81210f821f22aa1c08b01da02c2a89c3d90b0a147a9dbd3b72a25550611481e6aa7f04c4a9980f90f6a1f04090553d8902132266ec6f90df61bb466e553b88fe11dc73c5539a68a22caa9bc0f9023d54d606880cf24b554ce04280beaa6303740699124aa5f00b40159198aa5b0e94839552ba0c6401c2fa907caa53127c838552788fe11dc73d5525aa4a344c37e8e92aa4b1bbc3788ce0aa4720bc3e35521a5d2132246cc3ad11b1547e11f8664aa3b099c0f353c99d5e4f24750551b8c1e1d2aa8cc1470235521e2eb9486aa2f134c23b8490aa2b03a405b55138d321992a88c0e1016d543e34a8772a9af1bd4a6b546b8dea51aaa86c67329d1542e2eb86f9117154261e483f2aa0f1bfc3a155058cfe1da2a51c4d12945540e0388114aa0319fca7fc32d0ed153f634c871f0712181aa7dc3bf0c6953e60ea86fb0bd553de3238310a9eb1b043b954f3863222caa78c70306561da2a77c63b0ebd53b60ea82b6a9d711e428454e986ba17c2a73c4e929b1539638f86e8a9c71174a70c3cf29571a64a5554cf8dee19e4a6754df810e009aa6ec15510f1536e38d94d2a9b31c74a69548f8dee523aa6bc6770ebd535626b848ca9a71c0417e8746a9a31c7c30454cf86461d7aa66c5d90e2e22e2a65c84911914eee9dd81a8a99301ec03b84fea90b1914a4253278e024c9aa63c66304f55316153830aa98703a420854c1856e52fe40786c8a97b088c10254bb80e211ca138c2710cc9522e23b948aa973) (q (ReplayFast.packedGroup 6 0x1b6428e48a9845a22a2bc0c3bd2eff08bc31a44bf897e04b2bbec0ed016d5dee1dd84fa816701ec03a82672a3a007405957798e3e182abbbc039026a1e82b50c2110bce07040ec409381ca0324b508092aeeb180c1c657738ca21112bb8c4e9098d5dbe2ca842108b15db610e813b0f415dae08a811b00365b5c0f19354aed303acb8f576790b21162bb2c65b0cc61122bb1c0ed080a5542bb0c741068d5d7e0a3801502295d76325865b04ed5d6e40187daaeb35c645a88b350a722d62babc71d099d5d5620096f0a68f08bc9a34095812e0254332575381e608bc14f575181e211caba7c5fd08620e32ba6c2ad004d5d2e2109548ae9317f433257478696583aba2c0e708d5331e15382e9198e0c22ba1c6470c82215c44c84270d5617daba0c3c507d95cfe37f9496ae7b523c15194caae771b4436c8746916b131c38e88b509895ce62f085df0dc61b5c2629737875e0e32143c68b050d5cd63b5876d0dfe1c0c32757238eb2101c04493c301155746b91840c881f574420757338cd2566ab98c5e100f20d9ab97c143022a554c082851cae5b0c5c185572b81d25c7e0449354ae3b06f4b8e9719ae32148c2948527167d5c760de971f2e3a5c9e5a88e730a8e3afab8ec1bd0a425c9cb8e9728813302ac1208098ae535ca459b854316295ca62a485471bd95c9e0de852116c63a042a2971d1c2d50aea158ee6ae3f1484b8f853f0a8214ec73c971d1be95c8e3409355082d5c7eb8f85392e462d62b92c51d0302145ab91c5390a4214dcb8e8b1cae431dfc5bc534d8b064d32b8fc521166a2cfc29e8b0f2e3b0f4cb8dc17f031a146ab8cd71916c614b459b57198a6a14bc74057178f465c5643684e4a6df110446c96f126de1a64222571380f601dc27b57118a062d0ab87c18d068d0e2e1c596c1071d557e087955e801f003c0ec570d805a0e7c3d14015803200540a383bb00f95c2e1d8807cad670214b5956cf82625b3ab84c7390e7e040a3d5c7ab01495c1e39784e4aad3039cab4567b81da59eab82c3bd0c695c0e2e2814b09fd09fe1df93ee84eb09d4329827ea7df052c9f757018a22155ab7fc01b26a95bf60a68741060d5bee3018202adf34f540d856f787660e3ab7ac40901615bce07480b0ade30d2c1d68364addf0edc27b56ed81060292b75c13127ee0482b74c23100f95b9e08f82f5104320843e256e58ca21122b71c0812dc3033405f56df810e038405856dd8692129c1ba56db84564d6ab6cc1012d4955c601e9570adaf005400c807c8027004c00b807cadab040c08a56d38732106c22c56d180e201d427f56cf80724eeab66c3bb01e211aab65c34d06c95b2645b88950bf55b1e00280a4ad8b045c9bd8102859b045c16082cd0dd15b0e23193f8ad831a6430456bf86960d9425d88d907161c6c22e84ccad7b0b24a3b56bb85924d8a045c08b011a1992b5cc3bb028212e427b56b7884202fab5ac3b906cd5ace20e80bead630d242fa8376ad5f03849aa53ef805e03a403e442d885a10dc33253ed869e0da2292d3ed0a4a4fbc29c853d1bd54fb69f685249c1b3834b5796b10a8e150c58956b1ad5e2cd42a48deaad5f14d42968531161d10f62c28516887310e421e8664ad5b128409056ab81da0fe404680b2ad530934053425b80ee01e4301863284a7094c31d825aad4f007c06456a5828e045299fc075267d5a8e10581c103b5000e42087a300060dd29fac0db27e95a8604880c8ad3f0eb421d949ea68f03cc9a3569d810a02f2b4dd09702c2428aa7fc67f0d9e53fa78bcf1702d60584784569984ee09f407580b0ad2f12847d156958bd65a4e4448894a6db4db41015691a0fa1664843568fabf62d72a9fc0cf2a7d5a367dc85af1f6d57a6b3595e8ad1716bc8184f63acfe3d8ab24c0cf1e813a1630b8e849c3f177c30e964906ba184470f56798bbe340c30b8d04a81759e4a058ff6ad1304e47b84f179f62057c78b5687828e13fab42c0df01a23d02b41c3b706cd55de2ef95771d555a0609e80ff0229342e3088d0aacff3d9c15a8f54acfb01dc0f1811aacf710140585679842e08447f25677805a00ac7f74ce9838233a2b3acf6702c23d42b39c0d501ba3c72b38cb190c262c5ab37c40906d159b67358e6cacd7005c03080b0acd3582c7df5667859657cab32d0730b5e41f2b31c08701915986b309025041a403ab30c21b04223fe225ac3b10969597e7b885af1ed959761d884feacb73df47b686af1eb559667b584a11e99595e4508829061d59561418f4aac17177cb0556538b8e1d9ab28c5031f39593e0a1811aac9b0c2c0b9964b8fa220aab24c5df1d173a1c3088e8aac8f37cc6f886131bdd591609093fb09c5590e0808118ac17582cb20c6170c3a2d9a089c11300c657aa3d5c7ab035557ce2f195f2ac7f185c30e8ed4ac7b4ce4403563b803602c2b1cc433071958de2f38fd2ac6b04c40905633807a00e47cb56318036045ab17c5b11fc139ae2ef8e6b0c2639a2b16c6d70dc6177c2f084cb099210bc1c6562bac561cbc3989030ac5740e4399907cac5303142225615ac2a16bc2d49074ac2b41b42d2906aac27584cb0a5627861e5896323850cac47178cb10c22b03d1587e9ce8490a8bb19cc1ae945cac3b58647e9561b8abe11fc28456198b664152b0bc5e106cd58567eb85ad1fb112d62ef85e1096a) (ReplayFast.packedGroup 6 0x1cb615286ef10ea21ec3cb885f10124f2c24882b9061e1cb432288aab17319a445058b3b166330ac5bc34d27da147ac5ac7030cfe0cbc3b458b3889e333ac58c5451c2d62be1ae90f0aa47548c2b958ad87b2161428d58ab8b064dfac54c2c30dd1629e1da843eb14b15145b158a3806600c416d580582a24c7aa26c3890e3e1a64a4842aba6963aea154c84f280e175c33998052899075e15582a90f121f7c0eb54e98ce65f74a7458a18bae4d12a27c54f289d50162b79404b12b1d54412989490f305542978878843f087c101446f88de4f92c4fc081019a029ac4ec3b709fd626e36884ceb1331c0ca2b589791663202c4ad879116d609e04a9826b11f574ca4855a181365682ba0d785077e608a291c523311d4cf699e9740b01b11e4c0658938282133ac48c6ef06ba516c94f588f8ac25012a41c4792905623642f848cb117150c2a38b1e905f20bc00858898bb21a3c1e688a0b10f203c46a44e184ce0b4a26fc4df09c206cac42c65d0dd118de15386f50c6d620e0a895c8affb5ff418758818a9660729d6c2ad27594e9e38a93a6b0ff0554286587dae9a1ba2c3dc6f50e9e11dcc0558798c8a1b14184587787b2146a31bc4770c6d61d6274871d2a7961ce2b5941eb0e3179c1b057c78a5a5f1ac37c52d0a8e2d6ac36c35d2e8161ae1d09716b0d3303c3088c128c0f1c6c3035867878a2282c32c697114118de38c8636b0c70554c005831a67213d423c81553061618602180450c19617e3318278b0bb07dc3f687c2b00311e4c00489f83ea227ac2dd407253d61669ec81aa8f57020c06a815f0f55615e01684948fbb20bc3ee580b8bb2602ac2ac71528f9614e0818118b0a31fbc3c7584f87b215dc28d541780460094a0b584d889e5d02c25c35d0df2175c1e4852b0cda501c42788a12662612634e83ecb08f15e428d5845913222fac21c6750bd160d6ada9834b0831234c1fc863115560f60aa982d307720b4186583989021ba2c1bc575158560d62959508b067054418758318a1a191c18654d588ee5352c17c647061d4a7e1ae929eb05b0554bf4562789ea4ce4b13582b80360452c14c0dd2bb5609eaaf815cb04b01e4c11c0770c6960862bc97a6b03f46d4bec90acb03b15e4ae497a72675606e8d597d921456066bc497e8b02f1f443fb5815904e604e28698118c8622e27b0cf611091603e23c8155301b600cbf4580b8e2a22e29d0c285274217e2c04c8810f49078615681e0b00f11e4345823b0eaa19b4bf497f70d7a1b14c015805846a2282c01c75510ea21ec45c93cb0c8a0c42bf4c52b2fd160061e6850cafef14ac1e497f683c308fc0f0427d8ca2198c13e57ed879e5fb2bffc033005e09d2bfec6c511415f6e29597daaff7028433d8256aff30f141f957f7a7325fa2bfac67b11415fce0a29552afe30b7c95457ef879a143abf6c45d08895fae30e8ef4afb71be41ae97db2fd311e4bf157e7a80e213ca2657e582d642c2bf1c3c90a195f8604580b0afbf05ac85057d58a565f52beec849110d5f6eadc85f0afb303ac05b57d78c961964206434d869a0da2beac6f90cd2187423c835d079217a4adc850cafa35f448da57d380be216c22c57d1a2d2058c8c055d3808a0e1c013549589f6574ca4a57cf81da5c7abe6c6111df15f2e30b8eecaf9315142978e0eaf8f11e428657c59da2398c2b58eb6af8719bc12b57c180460d9abdfc75308f222dabdec7070e2239b2bddcf152f6a3eba324c3c90c9222849e5887711895ee63fa88a10d42095abdbc7970a155ed604480b4902b0b9414287ff1029567e365959eaf67031422057b1967a37cc0508beaaf5f19c437985eaa75b1b9c15793ad0a3d5eb608e81a0af57146428d84892f530f7c01357a7890e0f7428b41e183c2073a9a7c467269d5e9637686f31d21508e0fa94232f31595e3aa9656af4708dca1f57a18ce6175c0ea823706424ecc3f8931aaf3f184c4114ab589022ad2438c76d0ca221c2bcec7510d2a08ec450882910ee0c44363850cab5f0a3c11b95af04ad434e050832121a55e6e66b83c919795a5633486112d2a5e663088822ab4b0a9418a95a4856f1bec4148827280e20242f58731056d3a1630e8e8485131d4414456c98bb25b22bb7c3b706d54ede2ef93b6a6bb16f49ae42cd828a0b32001c03d000555861d7956086a701141a948cb8792232abb6c3a52edd5d2e1d4976cadd70354ba555db81f25baa6d1d5db1b45049e0358126aab308c4aac48178e2e205aa41c6f929055e5e15395a4ae471014b9156b381a65acab54c0d72d515ade06996b6ad630e8cb5856bf87765afab56c1352d5957a601795e8aa930334aa455bf8afa56fa9e0c57f2781556e1df955aa9271c6ca4954b18aee52c225fc141097d5dd61d9977487ff0ef41ff574f87665d3abcac3bd261502661ea8098ad7316f4b5c56fd84625bf2b7dc2252df55b362e496cc887b0f6421e529f8cd24a7aac1c1452b0522fe34788be81830334060551d844e5472a9ac0d32a6954c606f9530a8ab15dca2a48bd8e1e22f2458c70f11615e4e1108202a72b1d549ca56af810e5ababc8c1432aa5598e0709662af1f0edcb0b549f875a527a215c3af0855512e0e1944aa70b0eb49c2537180664dc2ba6c2af2e995e3623f8e66af1715bc2855789905a0c3abc3c46f0ee55e161df84feaf07)))) (q (q (ReplayFast.packedGroup 6 0x616c7b0877b054e0c2c4148827280e2024bcf8cc9253e655ac2dcf610dde1dec1538b1f16da2b8c94f82f11122203c15c5815a94a0c4cc9742e5854e0b94ca354a58f025292be4cbcd316a3302a52d81531423d843bd94a51c1e2ffc5ad82391d921514050866d06ba4a7c447889110a21fe41fa86b12ff55296c0a98a10dde1dec38682a70eaa11e4be4852b294a2db423c875502aa60b4a429818af9311e47b086ef0ef61c34153875517ae2c7c11c97c902aa637ac0acf610ef60914c0a8e0f16b63b4cca1979f1016616c76458159ec21dec38698150eaa38a458f98b50e5a3322c50cf610ef61c3415398a132362ffc18d8b5ab237646c3aa84790a5652945b6831b3289646e5eb831b163d62867b0877b048a6284c0a8b5b1da60c5cca158158ef61c34153875508f214aca52981516d962867148b1f316a0c5c66454a58dde5292a60c3bb08d552962eb984106ba19cca524f618f024e44a6098a105e21bbc3bd870d0e460a9c3aa81bd32de2de4769979f0a962ad42bc88073236647c75c85cf028e11dc7b0596fb1421bbc3bd82a7114a65b4189832d1d922ffc33a861d31b165b62bc9908a9834e443aa98a10e1a1cb423c82f10dde1dec1538b79114a0c4c1968b6d1562175ca60596b8d5a404ac50c781314164261e9867d0a9e63bac50d90931421dec68a8cf70a9e19f41e998ef0af24e42cb4c23917396426c50877b0e1a0a9cc0a8ae2b1431e04c50464590ea21ec45c93cb0c8a0c3ac50d8a127231e1c9c858df9126209cc6f882ab143656c377877b0e1a1c8c153875516f206f4cb48ed3156a15e4ae494453212054423a83130652306411c8ef33142224acb4c70d054e6052cb3c22b05a5659657185451991658e18a8c18b2c33a742978b4cb2bf2de42978ed2aa8f01e4aa3595d844e0d1acadc703292d65662af815529d555be33e956eb2af3424ad5c7032b55611e0a89846b2ab11e423b8e9eb2a71e6c98d54ab8aea12041ec9323157e170ca555951af6a02d41ef9328aadf0cacab7533d878a4cf2ca7c5371c51652e2eb867311722134ca5594d904e0c3a3c7c87f0f1d652ec20835d09a20fb4ca4c44b0ba5651e1539414b28b303cc798bd6a9830754a60594397fe62d467b59258e3e6492287c82510e6143aca0c0c501e963c62ad98acae5b160cc785645826a591222ac455084d53de0aa972c8a1f53dc28758678cee619ac9fc5d70ce664e2c9ed5131ca164ee1ec85770a3d64e63aa869504762282c9bc755047219bc450581582aa6052c9ac1512a2564ce41295bcb2630c6c56e58158eaa1bbc23c9814a8db51b43b9446fb24615bc237592f8af221c62a68870b25b4f2c471882b0f2e11fc2b687730c7e143ac95c54d19b1600ec01850cb2530554bf1c5332fc55296453872f29496256c4a88dab0270554c09592784766062c92c389099d618e2979862b2471a4c2b78772a8cb06f42e8451b8a32146c3689464b217173c2e8991b077601c4236990b28ad648634985710ee55e7e37782a72f3d645e34a9916b23f646c0a685cea95b52b4415591d80e601c418359098a965114c8d85cf0da21b9cc84591b8b9e5dec2e8591984ba09a433259178d263162c8ac1bd068d644e9c18346aac71764ab18822b2232264411590f85160d1ac20c5d706ba6102c86d6630341538e2bd94e2b2171b44a2258f189021d6438f94e531e21312c84c2fb028e0b5ac83c13d025964169c8877b1ab9640e19098ff846e0a3cbfd58f38dde175cc7958e584760c6c050828f06121e6cbe15391a7221dec38686ef31c94cbe195870329e24cbc3b558e59b8a2d947608755054e11e40aa98158a5e600cc0a9624b00b08ec9e35391b1fe1decc808dc519063b6c3aa85d727223a9cc728e190ce66014443929eb2031dec5b258ff8dde1dec6e28b6519063b6c77382a7063e08ec3388547278d53962ef94e4b1ab2c04c6a8dbcb1df63bc3b3579f85e25a4e18b82b8a72308ec153870d0dde11dc45c8827272a0c240b49390a8e75e7cb499472a78f0c249e3875eb1fb574c30658fb845a4dd2c7cc071053d63de1c18354900b0ef440258f5806a00bc20a58e789fe132ac69c3c331a5601699c8c8331ce60149ca58f3afba4a7ac78c2ad275a0e1c99d54e589025392c77c6d10a2d56f618d9796a7bf19d4ade42e583ea209c9ef82e48e5b14bc39641af91ba1dca0d6c1ad00a606bac76c4810a3e63b49bf58bf8f0262faa77c8250f2653bc18453d3a72a4f4c41158ed87a6156ac75c547063e18dac74c13f0259639e3aa8e53190608ec34b562582aa589418857f58eaa08e4bfa58e587a6153c9a657f5878a5fd2c71c5d72fba4cc2a39c6ef28e563864318490b1bf22e43cb86430a195ff618d82390cde5ff2c6ec669051e53e4a08943eb1b70a9415e58d983aa53e4c6bc88d057963565dd934b1af5634e0a8851eac7b0a9411c81d5061e58f415e564bac9605dac68c70b2721633e1ac93f4a7231bbc23b84d710924e42c66c67f0ed90ade33a82b6b19712449ce8506856f0a9418a95a503aa0adac64c7510bb21a34a3e58c78e061daac62c30f31874ce444358c1904e53dac5fc77b1dcd1a5e34b83c5276561961e698648e5b11e437782a502aa0c5c396850d0c8e190c9a2830eb17b217c24857a9af4e5ea428b45fb8d1a17eac5dc23b061d) (ReplayFast.packedGroup 6 0x60e4771599196c220ac6e09991316a3014ade8d58b3232d84cc8882b1b8233f418b941518fd66466e082a71ab1663e18e8679047220ac469853502aa1d7c35d830e8f4f175c33983c50f4d503eca381f5281e0a12cc6c22b03cd662e0eb8cfca7371a3c9cd598987ba0d52bc5c3cd2f15661e37e82bcb19b152433b948eb0731ddc77253158112009a44bc7593071215619698cc8f4b1a3c1b985d90f4a4c5444b88552b5356a445f598589ba3b942698eb6b2f3075c019803105b158a622f9628a7cf4fac9f344f98bae13e26a1d3911a851fae01d87eab06b0c7c2a093c68e071504bac41d7b06a1c0c0eb99791d29660e18e8ab0b3034e4418e8baeb2ff0ecc1c6597d8c9610facbdc3d30a9610328a7c037229d075ec1a81d70e061a5ccbcc78103ad65b63ff939eb29707fc17c9912a9171c2ca4546979bb21a5c6b858e18d320e24c92818f0891608e33980a131c1525631583bf0d32608ca4a58c18a6e14ec58e44dd89ba6412c1ac77b03ad30d6349869518695e1e1948276ae370f14c9f42a987921a4ca0282a910ed5ba628f85bb0a39347e3238d1ea9eb03acaa84a85950a2cf42a48df2a9570d7499e53ff847661926e3d41f0a5a4e2a27cc35d0ce614dc27c482f88f20d7429584948e0315fc22045f98ea21a4c1e288a11052237ca7a830889f3113499e447d8ab610f223dc4f90ee507ce1ae98352a19075e38096e90e06075c3bf8ee30d0e371c33493ff1d9e5c6c3a885d70dd635b4c608eb5156a38941ae8b750a8a07cc227996d267907ce7718ecf1d6a2ad4712835d0e261a1c3348a8114fa1d442eb8e612f0e52ac98f85e91dea05446ea8887280e0a9c46b88852672229c3b985f9062211ec23e857303e608f441758c183ae5ba438087030efe3b8c9ff8ecf0af21c04b748703318239840eb971b08ee35b43bf8ee327fe3b3c36894451c4a0f14b7487010e064ffc76781d70efe3b8c36894451c4a1c4cb8d87511b8e1bac0de8b750a8a652c1538dd4b1831c0c38081d72e3611dcb748d6d0e261dfc77193ff1d9e1d446e385d70dd61b441ec85772642147ca22852102a238940de8dd5054e22e4c60994ab2e71d441539345272d65b66ea823b19194ffe0eb877727fe075c38087030efe3b8abc3c60f0c2253f477a53ff83ae1ddc37587030e02371c0eb93ff1baa1d442eb97870eee3a446b684790d0e1c4c15388b91092237444387730ada3ad4a7194fd1e023892bc3c7770ea23a446b68ef508f21c4c15386112ac632329ffc1d70e021c0c9ff971b8eee3a429ffd3ff2dd31ddc0eb53ff83ae1c043818e611baa1c0c3808dc70bae19a41e693ff10ee64e464653ff8e021c0cc318b74850f0a3c1434dd18c2222fa544c0f308d92a162a1854716350f2e3089330878f150c99893ff0ebd075e38087031df61c046eb870103ae3b441e388c91d2614b45bb831f30610f1e3808e930a5a371c33886eb0ebe375c18f8b7683af371c338870105661bac3688e930f0a3b942bc944516ee622c71381d70ebe0c7c6eb41d786ba2a24542867111a22324a03884f26725434998984d0c421aac73183ed07ea544c32383cb078e02840a88dd7063e075c1874dc79ba21c046e387771de13a2e1ec851e9d0b0f4c28f4dd3805a125a6e8c7811b8d373e2968b529b8f1c0c3808eef0ef63bca6dfc56d2f0e22ba6dac577288936a6344868b18b5366e7428e8a8c2f185c3088eee9b1b01e403b862f0e9535fe44093309a3f091c1f94cb3887e30ee1d8838e977f0ef4b7448cb8a66232a582d9731b7e37446e38d9b1a3e36a46c68db51ba615b43bd8dcf0dfe5cfca7895011afe2c146598bbf0ff621dc3fa99031875371e6e38d9aa93706f42e74dc79b8e2c1297cd49b0919371e6e88dc70cfa35fc6c68db50a5619fc5df86671a3e36a423f80a131c21aac465856d1ba53636cb98dbf1ba2347c6d4996d0af215346bf97a70a362c146e98dc71b360da42a2835d25f215c46c683d92e36064cc7785d10b9e192c1dd838f0891232e33d80a1119565de29a93e4b2eb15e4a224d1f9ba265cc68f8dbeac3f148c23c961eb2e71dfc6e9597185461bf445b54bf87761102780c60f2661347e2be8dd30ea21dec6e7871d0dfe13a4b9f94e732e206f45828d9b0e8e54046bf8cb30a9a174c1759607177e5df468f86fd06420a8c6da80a10e260ae423c8f01297d65c638e86ff09d2172c3a1996f8e8e0ef4a3c4dd19ba61ddc6e85967803a00840ae4ce9890251523f5c20b19d1002e3e087eb0015655e04080bcb28b1ba4aaf851302b9648637f8766b2371cfc25986e8b1e712ec22058e1a6620d74c1a5341814219ec9a058dfb1c22032a09c32128254f9623f856b27c957860aa85290ac25782a84c5332a1162861e488a0b0e30e8cc38576d81a65db2093c063024d61d63889920a9cb1d64a72550d8df254322fdc70f0bf5616e2ba9874a6631be499857a58df25e92a7cc67529f160569ad807d007e1102b9ec6f72e795e7e17c9966a94b0f24adb547380e618d2a09c67529f20754a0953918f021a5e34b9390a53f19449a64f61862e0c6c5ce470db28e324234bd79f0ef63d8471494a50e1a0a9c3aa8c9104761a5c75c847731e63bca34bce291de619b42eb929f28e6221c77c869729563992a16d42d23215e7ea5285790a9a146c0a895ab302a)) (q (ReplayFast.packedGroup 6 0x109450259bb8d9e1b5c7f38ef70e8a1d1ccd8c3bf323f177ca0d4c138bbe3bb460999ef1a1d3bde2ef991f1dee4e44cfd591fac5e177c2f1820730d318ac80758358ce260d27f2cfe51fce197c372864d0d9e3ffc13b82d5339158be7f386d70d9e183c3a299b0a02b2c140fa8c409fcf0ce47f34ff7b3e62ac234bc6971d293f9e1998fe7202a4144367864d0ed258bc812986905fa0be4c708ff70c9a197c13b82fd029a1b5c37195f933820eec2e185bd33a252b4c8f4ff78bc6079c7fb824b337561a67f3901506664144367864d0ed2197caf98ff704ee672280ada1733620bf4ce285e3060607a4367864d06661da4d0083390cbe193413b986934320c8c80a5a19851e61a2d0bc5df191618446434ef79dee35bc0fa8c8eb377305c3c08c18ac5f3f9c36786d70e8666c483e9a0b201e1934b17905f2c2e01e403d8395076a0c1c83982b329e266ec7fb802b342e4144afc83451fc204e406e99f30fd5685e7f386cf0dae1d0ccd8833f2bf166eecd88fe7337558be7f386cf0dae1d0ccd8962f3377599c7be5981b3763a52b17cfe73416197c326940b2c5e660419c8276b3033f9cd05940b330258be7f386cf0dae1d0ccd8907d074200b4d05900f00760cfc1a090251fc258bc09c93f4b3031b3c36b8fe70e8666c4326876920a267cccc08c18b42b16c482c562fac5e41f2d09c5e10d9e525c1b45a0fb41e4182d06da0d1fa954b6a9683a9074e41aaa96d52d20f968462f0960eb41f41cc2fa9004b41b3f0c2fa8fe0b417177c2f195ccb413177c2f0838f0b020e32d03da0716822de429c8b64b40f681c74185471dcd681e2a0853b1d2968161c69052b407414c2f38ff0b403177cbe659ff8592581acfed6371fc1678637c99e09fcf0ccc19c99f705fa588c2ef9479077a197c32686cf0ed209dc7f390150d6241127f3d9c91fe61ac47f359fb9d1e07d46a059f98bbe51e2cc0cc17178a66045f659f78bbe18aacfacd351bee389c9c88d84b3e767cc6ec8327161567ce18e831b16f167c63fc8258b3df53e4c61d8c32b4967b61df99e6b3d73d4ccf4c15f1ea1679e1178630b3cb3c641f49054b3934fc4ce48d14a7e34fc4cf1c323063a32e2cf0c671078d677e7858fc7049a3f02ceec2250405676e7e08fcb056a3f42cecc3bf0c61675e10a82191fcd675636b86cf0e8d674e7fd85f520596746019865f0c9a09ec0f180ed00f9673e2008364b39b177c2f084bd071d672e7f285e7200114f629c853d1bed5036191940cac6f58dc7e057cdaf9a3bcace4cef303aa3062ce3c7811bad67162ef8d090c22343ace1c0c7088967061a285c92bf166fe34286891cbd66f63a3862ab3771e0474959b98dae1b8c37286dd0d9e06140bf9448b36f177ccdac07500e618bacbfc5df0bc265facd8c5df336161a62ef9868b36366c430e99b38c223bdacd8c5df2f963bc2132c5e304ca089c0f359af8cba19342f083b5335b104c1b459ab8bbe18ac36b86cf068e66a63a383bf283551fe36b85df0d9e18ac112947eb34f0efc317547fa8fe18bacd2c6d70d9e1d12b2ad655201d668eb68999f877611c2bacd75907e9637611b98dca5ff667c2d985b125fd66863c387850c2e3bd2ccfd2870b5a4a02cc8cd131a12184c687550789d2541acc5cb770f022de2c7ac77b1d2162fec5f98e1b1ea63841fa58bfb17e64b63bf83f4b17f1df4c5f58f58f0e5d62c70c7851df55d66c828e8297330eec5cc47038e065c64bac853b1cf16136c8283f4aee7192cbb9561f8a76587ab72c6ff0882170c3b3864b2dc960e622e8440ab8b1204ae257ef80ce018c27b54678dfe519abd5c3b1077610fab85d7a726765eaab6dc14d09ed592e01996daa96f088c0ff54ad8082011426754698a96117420b5411a8d202faa07c35d23a53b9616f81fa9dc70114b854edd8cc6194cc7a4ed786360284a568e4e9d7b1be429b98409d4712041ec98e09cff0a94a7b4e4f863652da70ac8dd10120a9418a86fb03aa0af26e0c691281d3566388992c99fb0cb445247798ef20fd2287c56d08fe64b4287831111b619063208772980b11fcbf74b6186ba471a55fd64b061d0fd6c1c8ee31ab23af41fa94571ab23af41fa98391dc6153c5b08dc10da21bac0eb932b19fa3b5c0a883172c7a215460243f59c2a60e47718b61332221446e083f5180a08e418d80a1157e33f4ad585211dae39fc1ae83ef0d621aacbfd941126612afe5b08dc1063608e4ad288290fea4c6c0ea8ed687eb19b4772868730723b8ccc8886310a2370433f83f5316a540442a998b19fa1b4437585211cfe3b5c152835d0612613424a849710524f2c72786bf08ee1344a0388e30ee63a8c2f4855d0c222afc76e43f587ea3702ccec3af071d662ec1c8ee316c23704189831733161da2ccdc23b10521ffc44c9992b3330a9437b93c6a7371c549cd587d83ae1d6432e83df30f962163ac98850a3d665e18983152e696656387877285cb1c5c1725811ab4a589698e98749ab3356477287131b820a9c73f847930723b8c280875533221e5c5b0932f02aa14bcb128cfd0a1a209c37e9810a94f11e4a5355d98bbe1c7c1c48699324a1ba430681092bb162e61ed80c7089152e618b8155297131fe2eb98b88c7319ac3af43f5847631fa1f7c3f50c720fba318c5df0c61664e345882303ea1ab41425991b322) (q (ReplayFast.packedGroup 6 0x6214bb18f19335221f479e59a9807e17a2ccec49909366116510905290fb41742ef85e110fa5ce471b8393084a414a43ed05d0832405443e85729443177c2f0999c83a7530c82c859d20ba3da436b86e30bc65a042ab98451f2a3fe426494ff1e3200e4a06813530d228845a28ea117e221b404e87a30412074c0f38feea98716747b486d70dc61b9436796d9310a530c7e99991ac9e155cad18554a9873da4c228f19028e0eec27b84992db23ecca6180d52bb6658ac22c4050aa9530e0af8555080a3c622ced84520aa41747b486d70dc61b94367859d0b2a3f4c82c96d9298561167b498451fa66644bc88fb2b3233da436b86e30dca1b3c0a894c3b10a530acc1c0f9281a0482a61c65d0c9a562c2ab8555003653fc20894c326a961167b4984532f704c4cb1d6811f29611682e905501ba3da40d887d50fb21ef49ed984520b25a94c8acf6901ee03fc7ca940d2c69611682a905d1ed20e94c34940d308a03fc7ca586989c613742725845a0ba3da401886550cba177c2f08499281a126c7ca905300820e4cce193a2b06b5fcc81553158bc617840179314af5f5b7c78c40a38106035c05156e182fe3f4ab17c5df0412087482f83bd0c5d583633995b6aa8303b40738f191e7a550404080a289bf137cb8b55418bc6091412695411fdd53de10b905e9ff30e5436b86e50dba177c3679059073658b47fc54ef81ba06aaa06c4990bbe178424f84a720b230ec82953f1807608443ce4d618c223582828c087015d40a67d996d93429405604085df0bc25adcb70905508321094b9b90529ff30d4c82941f7841e0b7c0fb4fe7819e036c79a4fe58eee1dec7774fad8dae1b3ca3f874499173e3407f8f5a878f151c6a042ef85de35947f386d70d9e3f9464587450c1e3eb41e394ff06562ebc65199ef1a450f1e1778d7105de359437986711fca322c7d683130dae1b3c7f387450e8e183c2ef8d6b0caa197432685e11ff21e146ae84e91a825ad46a696f7078e34d4206997b30de16dc3af843f11a2611469d4ff99ff23ffe3c28d5c9ff3359437986710c1e177c6b5865d0dc619342f084e90b7a170c6a096b51a9a5bdc28b83c71aa634d429693bd20ca0dcc69d4fad8dae1b3c7f387450e8e0efc6b2865f0dca19342ef87691ae23fe43174c8b85de19343678c8b1f593fe6115827705aa2ebca068ca299170bbc6b78c8b1ae20bbc6b294ff06562ebc65182b71a453f9617783351fce25d4367864d1f5b1da46b88c8b8f0235ba4bac6d70bbe1b3ccd487449113177c2f197928f2722247e545e98062178c2f0808f0202009a177c79305de17a46438c910ce225d41948c2918822b2c6458c831f5a4f2c46a948f0a8e31a27d6c2a305de0c4c2f486d70dc61b9436794f7061631ec0a885793109322e2f482ef12ea0ca461482a3159631043c98c91190e19c437985df19160c4c32e86e30a821d7ca7788c9112a4ce4a7b830b18f60544a89932918b6374463849758bd21e4c6488c870ce21bcc1778313170e25d46418acb0a8231041538f9384724f1a77bd339102525d62f48acb0bd22e1c3c98c91190e19c4379897312ea0bbc18985e318820a9c11c93c70a4214d42a48c7b303a313a3c9c2ef065653fc2f48fe70bc607ac77b8fe90f26321c0ea8b869def17a43c982f129fe3f9c36b8c8718822e1c6478a79b3de183ca1249d58bbe178ccee47938bd230a2177c5e90f2627547f3902914f21b5c37186e50d9e3bdc7c982ef32f20b5c07f8191030a06640ce93a31f6262147e88f3b00fe04dc06780bd188231ec3d881550faa06a2177c2ef18513bde1778fe720521b5c37285df0bc61b3c16f8fff04064d4c11282d520a21d14cc842ef8bbe178c17782071ffd0bbe7f3902905de0acc2f182df1f263eb477b8077027a07a4b3f4fad85663f9c81485df0bc6178407f967f2c4607a4828807b0bea4104095838e9def06440c281991f623f4479d80cf2d3a1ec43ea81a9022e59d253cc041008629e2766cecd064a0c5c6ec4ecd96f20c645854a77a7e23764cb18d1493ab17a4367864d13aa29dc620831f06361da460c4a7794ee2c2a609cf8b1f4617d47cb4a7793aa660c367864d0ed22de24ead4ff13a927667d48f8305be3eb24eacc9118820c7c5654889ac1a3f0a3c9c5df191617a653b85df0bc6081c7f386d70d9e40547fd85e9066a0cf43c98dd733561d123c9c7230e621ccc80799ed200d17a62ef85e3040e3f9c80a8ffb1ff2304c18983371f8617a46eb873130d117a62ef85e3040e3f9c80a8ffb026e08645828dcd0dae193436787450c1e208c44a88890f2617a46ec94ff29e22f14a7c8cb88bd327644ea86f30ce217a43af85ab27ea0d6c6d04c139fce19343678769322a37643c28dc494f757ac030971e94f33e4c16f8ffe94ef58bc11d82a70bbe178c1038fe71dee0c4ca0a8829280e22644118a7514f23bb453d8ef90de619c49e397af14ee17a47fd83371f8604dc2d58e8f042a0cd41ad93f51ff129ee32694ff29e2304a53bc5df14ee3bb453d823b054e178c2f086f30ce24f1c2908ecd26764f0a766c5df1d9a14b4cfd4ef78dae1b3c7f38ef70e8a1d1c1df823b054e177c2f182070c9a1da4cdd9915068e052c0c481b9031a3f940fa8eed1df23b845b986f330693f9632a865d1fca3ccc80680332c9608ac801844900fa) (ReplayFast.packedGroup 6 0x3da4367972f0ece38320f8cf692d0207dc7d9815303e23f4c2e290590b8e16ec82e8f95026a660c3e3886f10d60cec81541f7adc207c67b487c91f665b6482c81f1074a4154b408ff883e33da43e48fb32db266a479e87c10346054c0f890550b725d8c82e8f19202a1ed49ed96810f9507c67b487c91f665b643e0844b1ed266a479e80cf20b207dc7ca881f1ed266a479e880510d207c43de8001024120167b4886b306907c601b85df0bc621a443687b10f7a1e8c09281210412001410180bd03e240023e4c7c102a63da43e485b90b6e415482c83a501ba2014435902b32c63da4b3396771fde29eccff903c94f7054c2c581612bb65b3c73394f690d7416482a83a502a6162c7b4873309ca5a047ca881f9cce1aac82f480582a6162c43547c99ed25a0482e87c90f82068c7ca99830f8e21bc3e5d05d1f2a503482c81530b16177c2e98ff909ca1c8c399872f2056201482f47c98f82054c2c58f690b865a9482a991501ba5be23e0d97b1ed1074e36b86e3008201142654157807e537a0a9c1d31ed2177c2f081530a0229ec81485111f66207c7e981431f5a16140c5818707263cf47ca9053010a03e40ab87c90f961f043db96ad2d66416482a9541877613da7d6c1d30b06054a40fcf6932c6550482c813903a6054c81485111f6629ec2808583103e682482984a1168a55142d7807f01064154b3d8f18903f207c9e683952a8241640e98153205214447d985df0bc241542d78fad0b0a0e4c1e0554183a6054c7b481470b0613dc1dd8a7b0bbe0efc82f96192d1d40a682d90291fa616ac7b481530dc6197428e8a7b0062178c2f08907267540a6aa08f6894f7054c32e86e32052416c28e81132e4a3f4a089cf6902de05b481e8f1914f60ca40895029903e054c0e98f690dae1b3c2888fb320525a94ace8fd302c240f4b5e8746ab3b5a9436b94d32b3940a60e981530a223ecc814881f0dae177c367801b2cf63c640af81651fa640f41a093cd0e8a1614aba862ea053074c814818d1fa557961949354aa83054c32e972ea053054c7b4865d0dc61934814905b0a3a10340b681012bd23c62814d05502a6074c7b485111f6605840af903d1e3258648149059096a5a04b52951920a658cc7ca99ff00360b3c1cc8131205602bcb3b901733ae4fd2814c81f1ed21b5c36784d1074a1d1ca2082c91f5a4d0c7ca4fad827203e4733986927f658d2733c5df0bc2126425096f720a5207e7d68fd31cce0fd47b496190b62207a733cfad1fa6054c0e9954120a6160c266905909ba57940e981530a223ecc7b496811f2a12845998e6702be16bc8148f1920aa5876202855aabcb41647b480310cba1b8c2f185e120b614742d28a0d267555067d68fd302a6074cd0484b507660ebc82c905f20aa16bc2c64fad831a074a40fd05907765a1a2c6c5df2c7d054e0a982ef0b1a1df4c80458d82a60bbc2c68f69103e1df47d68fb32db241647b4864d0d9e1da439996bb20553eb6c8281551b2d207e40f858d0a4221f4b8c4e978bbe59c23f6d82b26a9054e177992d05de054c3f685df20be1dfcb4747ed9ed2177c3f695591f5a4004b40902b1f2a0b7c3bf8aea8fdb3da436b86e30bbe1b3c82c94d30e8e4d0ca3c8f95077a0ecc82a9053099616b42508b4482a73da40a9905f334a16742c687ed103f155c82d47ed8bbe14a429a8edf0c223b622cec64d0d9e67fc3b441f7ad023da20a9c58d03a63da42ef96010b3a41641df95590c5e506c8158fad041208ac80b90011fde07040a98f3d0506658c09982df03ee0bd43f6881e82a73da42f48fb302a6066c7ca813305be5b9a2ced6010b1a074c7b486d70bbe1b3c268874728f20ef41d990550b5a167479e85e91f66055474b94d326853a5e82984d10dae1b8c7ca84cb094236922cec6d70caa197437180b908861624a699343099516362c6905b0aae19343678e970ed253fc195859c9d2f163482d8e9720523f4c7b494ff2a823c64bc8964f1f660cac0b2903ca05353fc0d190291e325874a61c4052ef940a67b4815f20513a5e2c6905b1ed2530c78c99911fa605ac74b54c3a9fe3da4a618fd32a8303a49aa801b2b15530e5188f692bd63ecc0b08e97a07a3da436b86cf1ce667fcc8283f50e8e0caca8c458d8b1a5c9c2c6870290fb1934af2459d954a2d4c2f18ad903d607547f7458d8c9a1484af241d38cba1b8c82e81d320b6145c2c68fb30a06167478c81670b222d422ced05d03a6416c2c68fb30a06197437185171ed200c436b864d0bbe178c2f0859d007e021cb5796df004e53fc20680ff1f2a503443e84cf075e58e243ece971686150474e459d9ed25a0482e81d320b616347d985030cba1b8c28b864d0d9e068419b903d0ede05a43ae8b588b1b197437181d30a2e3da4080858d2aca3c622c6cf693352026c2c6865d0c9a074c20a8f3d20b6417432a9055088a67942c784211bc116367b499a91e7a03340e9905b20ba163407880f31fa6405c2c9816d202a1ecc3d893d10faa55040d58137205516362c683bb0cba19340e9809b082a11ca2c6c1d320b641747b486d70dc64164cce858d2f225a047e984c902da2d120e9d05d1ed2074c43e96d90b3921f637286cf0dae1b8cc4281d320ba3da4cc8859f1fa516762cb905883a741742ce94c320b266747b486d70dc61b9436781d30a02))))) (q (q (q (ReplayFast.packedGroup 6 0x13140bd8de1164517a6089836d0cba195405c844b088623e401a94470eba1b5c05c86e30d9e23e437280350dba51242f083692d6a5e3c59083e1030e131459185e909ae1d0c596475d86da1b5c37185e12f1e03fc2658b231bc216842dd836916422c9c1f084d30bd3552478f45a1a0ea12847ce458f863a1d7a293c4770929066e1b6839902a6044c2c785a10a4219741b686550172112c22181130c9a177c2f08b291656066c2098365161a0ee41f486111e4d066e08985210cba0db432a80b90896110c37185e90a3a2c940cd875d164d066e290852703351d7629086e30cba147459285df16562ca42f083692d6a2c847df852d0c262cbcb9f8b2c8bd319741b686550172110c08986d70dc65cac53d94ff165e17a440f84cb16422c8c29c8de1164e21bc25094412c1641f22f4d78f0225168632e86550172112c2218fa50b4223e4af58f528b431484069844b0cba19342f084131e160d9404083e9014a0edc3d78fd910b6168422c45958eba3f422c7c5a70cba0db432a80b90896110c2c785210dc619740a8851d0b2a2cbcd098b268b2b14c4592458f8732034c7d6419b8c9a1b3c3b38b2e82a7044c3e4815303363c643e5419b9f4a02e436b86550cba17843678f0b33d6059c0b2978f1fb63f447ec9a11261e67fc7eb84431faa5ad47e58749083a3f8439a880482a71f2405c81130caa19740cd8e552f1e684498784430bd2163cb4085950b1616ec6f081531b0d165636b86e30dca1934367818d310a155c19b87688b1f044c987858f0b2a3954d08978f0686165436b85df0d9e0d043a3862b2cb517a6987978f0dae1b8c26281870995165678181651ecd163e0898e5534223edc05c86550cba110c7da841d0b1e585c7da865d0226684432a84431f6e5e3c7dc80350dae1b8c37286dd0d9e019ca248595030e13147de849b1b0d16562ca81871f79163e7da978f1f721b5c37185df0bc25ad4b408fbf09963e0c2508e390c2238ea26fc6e30dae132c83285e920e9066e05c81130caa19742ef8f1903364e1446c85870889066e3e4818d02263c6426f85e103365e3cb378e370b1e0f8479e81128b1f1b8c36b84c50dca1b3cc42865d0caa02e4221858f20c2418c7b488592ed9163e2c7906b20da126c2818e348b1f034cb5987bb10b65db4b69858f20e938de37186d7098a197432a80b908863ee47da8fb71f76126c2c785cb1c6d3eb6bb396b29f2f044c7cac5e12cdd066e7de90671e3241c41cc80d30dca1b3c36b86e3310a197432a80b90886137c2f0978f2cde41e484085a11ed21eec42d845907c2066a7b4c0d32a65066e840907120f216842e5819a89bf3c642ef8419270a054c2ef8419270a17847b483691e323edc07486d70d9e10248368169208a3db4bc7814309be41cc1dc8f950e8e67da26fd06b0e5e183c83086d70dc61b3c1a081870e923e6426584de9ed3177c20c9385083a3ed479e840920ca05a48208f6b02863da4b0b4f9584625b5cb5e4f69877241a408a801b015e1abc80c4f3d8bc20da278cc5e1076a673a3e4c17f0f91399e8409065094e3e7272ad9af2c2d390e9c093e882a7054c838841d20cd361e08985211c6e684c6c34de19c8657ba6c3ce3f1bc20c7c6c34e439c86126c24f8f969c87418c2538f9a9bc3177c71c8e3b1c7e19c4379875f11a2501cacd47c98f923d4a53dc041020e4c5247fc3b52c2d21be2f085bb2c2e5ad403399af262a041c435cfa30d563e6240fc5e12d691f2e3e59616900b177c72d86111ca91f2e1dc8fe10d563f5a3e4c1130f8304040fb45e9a10a3e7439784df894255da0fbd61703e301e408a419b9bc214cc72141538842109483041138226054c7d996d91ed1054e0cd8f3d022607c482d81530b1607dc2df85bd096a3f4c82a905302c6137cb5941f783e2066c79e811320b6054c2c585df0bc241740fb8fd302c617a41dd87c108321094d0247c1819e54cc26fc7b109bd17a60f881f70ba2054a0fbc11302a617240fb419b822607c482d81530b163da401f85e91f661f040cd8f950f9241742df8fd302621f2c78c99e50f551f2e3e0864d03e2197420696de8f931f240f8864d0cba1f04206803f1ed217a47d9905b02ce5eba3e4c1f120b600fc7b485e91f66140c326865d0f821034371851d2dbe6794589419b8f82415401f8f690bd23ecc08981f120b6054c2c5803101fe066c9d1905d00fe021c78c99e502ce036405287af10b65b4c82983b133991f063e081991f291f060a981130b923f4c01f8f690bd23ecc2de905d03e2416c0b1858b01f25034b1a87bd09bf1f540d6411383e2416c7b487c90226006c0808fb309be058c0b381691fa63c6481e964f01e2579226fd05903e21b8c7b496811f2a1f243e0865d0226040428e8fb301ee3fe482d81530dae137c7e985c120ba1324b8847c189321284c2244df826a054c2c585df0242576c3e380db10de405c27287232f2a1f02089c1f10dc63da4b4087c91ff23e5482c905b02a6162c32e958b022a04647e980792c5a288482984a102263ecc28e80f902c62d0cb22852b0a5a2c44cad9960822741640f88f692d023e543e4811500f258b4510905309420514815962f2b163f4c7fc81350072416c0a9858b3352044c79e8b3311fe033c26f47c983e207dc2ea81528f83582c82f41f783e2193432e840d20b6) (ReplayFast.packedGroup 6 0x164cb1a811f1bc20b7c00a822d206e129c816459383ee015c3e187bd10821f5442d816311fe419c2c981ac91ff0474052834906ea5ac42538de1210e0eecc8f485b814a3ef4b6e8fb4903f0d241ba46158196185406447c1b0ba047a30ac11d00a6015c0528419086a10cc733906502420d2422cc7c310820dd20fbc0db01ba3f9c7e9901b010e07dcb3d901e83ef036c7f38fd301ba406c0fb803f005e021c9d180f700a63d6caf58fab08b2106421a8433204640642c98503094e548c090445981b6037480d80a50c2a122c80e83bb1fa63f9c01f87c1019607dc0178087274603dc22c90230b7a11c230ac0db1fa63f9c01f86150f83058c7ad95eb1f551856b5794ff167e1ddc17744598b2606b43ea87bd2c6a12642538a21203107de01f802f010e322c9d1411387321e8a052c1132f1e044c2f096b50149054e2f196612a3a502a052c15303ee08440528f5702a6082410041f79efa02960a980a52cce682ca05418182be576a0a9c11303ee68440a9906b0d5641f20a9c11303ee68440a981a32c26044c2f08181022607dcd0881531c6a07dc0899a112a5a02943e0861508b239540a9813905d63e5c40f885b0f3a4f4473588ff1ed65fcc7da48ffb42223fc0a28dce91ff3db47a8841d08363ca40ca8f7890b7044cd088e3a88b339540a9813905d6044cd0885e12c2e0da403c84092ce6207c3ce805f27a2216c22c8f1d11fe39ae0af96ec903f00ac014881f1e053956d058fac9c6b032c71c9673010e5bd23e0c113261e054c08981f7342241cc06e9665027254b4834803d1c6a3c9c01487c1036538d60898f9503ed029608981f70bc238d40528e552cde3c9a72ac11303ee38d40529a110bc20da42048e3b8d563c7271ac65f0c9a177c2f182091c6a086c10e8217042240447f48ffb03ce09949b64e358412177c2f19039041e080c80740a5814a054c7b3811303ee6844a968e350f82054c06a802902264c3c71d90688f83054c089815f1efa1f047df4e3b807a06ca71ac6d70d9e1d240fb81530226582c0af9a112c2e01e46e7c6ab11ff3db4aa98fb6814b054c08981f734225994052965e8c2b4c3c08940a582a603540148f67022607dcd0885e12c2e0da4987807907c2554cb46808302be02943d686152ae2418c2d790608c2b185410e968a83ef044c47f81f6903f3c34b338f1283ef044c2f0864d03ee1974cd64615843a085c81796671fe507de0a981131e3207dc06e80db1c7241b480d8087015e41140b7881f1eda3c64b5794ff111241b432e86e30bbe66a428e930f341e21ba0fbcff903ee18547be486f96e22cec2968b548f772ce46e78b6a8c2b3fe43dd811303ee585c03a8067261e3fe478c8153006a57b430a8f7502c63d4230acf712d121b8ca9696150dae177c53d971f099658cca7f8e35043e21bc2a38ead1d6628ac30a86132e2d38d6b2c8f70843f1b5c3678e6b0e8639b20fbd0012aa6400408d81f702a60b2410f88d9a02a058c0b0904a843f07dcb3381131e323fe4a9681532c2a177c2f1821f1f7e3ee47d3960b027200ac10b82ff04063ea401d81b2843f07dcb3381131e323fe40a99615043e0bf4b05421f82263c64a968153006a178c2f0907d11b204e402080ff1caa009c0438f4a83ef044c78c8ff92a5a054cb0a80350dae177c2f185e10d9e1d247b381f71c6a582c02080ff1f7e009c0438f4b1c763954a8e9025043e59520fbc15302263c647fc81f702c621ba0fbc1531ff2044c78c8fbf1f6e3eec0b78fb10d5e3eac057801b03ed40567dd816f1f6138d6b34960b11b3054c08985df1f4638d4aed849911b14006b9881129ff3207c0894ff18df663627f7d75b05313f4e06d80d51e213ece09c81311f353eb601e803b20053da62d090649ecf04e479ec1372061395601b81530226177c0d587d50fb61ec4a998419270a39543d1802b1fe65acc7f84e5584120804a054e3bb0b25a7271cc0dd2c9138de32a865d2cc6067c21f4e359f7e41cc7d198291b0f41f4b4b906893b32d2c74d8d491b5605544ec427b8cbe19342f181eb02fa09ea402d6790c3a2012685d9610a8e14b45a147cb81f259120c0c3e106d1054e0a98113030223fc3e547c984624dd20cdc2cf2c45060608986d70bbe1b3cbc787c903020ee40cd99f6830306240c04b2b8d5657e2437d06d0d5642120bec5e30bc200fc04380270dc61b940c1817d022121663bb8d5a900b177c68596788b1b16341fa47c991fe044a3d7c5df1fca1ddc4519079210e1cbc3088ef483033d2c3558f4082a7054c0c081132c2e0ed42ef8419270a1784b5a87af2f1e1eee36b86cf0e86582a3d7d073083a41a23aec77b122d06060a98181022623fc08985e12d6a02e432a865d261e110c83485df0eb906060a980b90226195432e85df06da060440f88ff088641cc3aecb2b0c222ca22f4c7ef0f71126e36b85df0d9e1724315819ba8f21d1a0c0c153089619741b686550172110c0c081130bc25ad42ef8b2b165218447f04181833619741b686550172112c2218153022606042f4849b0eba2c8c24d865d0dc65c940c385890b7e16823aec6d70dc6061cbc784ca89375e3c840836d0dae1b8c83a84c509362c8a2f4c0e92f1e102440f80b729fe2cbca2082ef0eea2cb20c0c11302a6066c32e836d0caa02e422584430bd25e3c0c086d70dc6)) (q (ReplayFast.packedGroup 6 0x138e21a84e303ee035c06c811f1fae3e6480d8889200a0d1481782df205e41ac36b864d0d9e0d0c3a3876905de1ccc3bc8d6c886b07dc06b80d9023e10d47eb901b068a1b5c367898f076207dc06c843501ae406c44490051f3240bc16f991f20e623fc3a287311ac1263e0fb80d9086a047c7eb80d720360d14cd881f701ae036480d8889341e23fe0fb80d901ae406c44490051f3202941ab865d0c9a10442ef902f05be34bc04f8aee886b138c06583bb086a11c240dc18b099d10d647f81f701ae033479a81951036052c1dd84e30dae1b8c21a84cf09ed23fe40d814b09c607dc06680cb014a1b5c32685df0d9e164c47f81951e563d2c1a28f3711123ccc16f898f1dc6089c79885e71aaa0d0c3a287693341263e0528033191626b247fc345135e164c44488ff1a063d2c79f85f51e6523fe44486e5006600c4cbc89b111fe674c4c783432cfd26c60188f7c935f164c1dd85df11120d144d88d03006600c452d89af1efa02941ab85e7339657f416f8f889a0700fc2c983bb0dae1b8c36780ef0e8a55e426784352ae926c605285df1e563d2c7998f3705be26c46af89af0bce03bc1138f309917179c798481b877607dc06b80cd023e032c05283570bbe3cb47e3803f032a164c4448fc3341a206c454803333fa296a40dcfe11f0a1b5c2ef86cf1f961d1416f87311acd138e0fb80d7019a036408f80a506ae197432685df09c6206c6e785c91442170c2de8f851f8e3f547ed8fdf0b26222425383eb341a10546fe481b814a0d5c32e864d1916104440d4c8b8dae1b8c2e485bd1e5a0654267481b89ce13a4052864d0d9e3f5c80d85c533ce1d9c839881b05dd138e0fb80d9023e02941ab86d70cba1b8c32685df0bc21b3c27184cb099215ec1778615071a65fc2088fd720e616ec3b394891035138e0fb80d7023e02946458de91c6a38dc2718f850b82171c6f08d031f3938de05285df1fb240742e085c70b2622246f090752a560fac6fe4e35814a0d5c32e864d082a11742a885c70b72152c7e3859305de51043d744e38b16035c066811f00a6015c05285df1c6a3f1c7ea859311120d242509a0d06f237f4754883d06ba21a42714e35814a17042e38de11a0606247a24de983ee373e06680d9023e3f5c0c48f409a070fac2458de8991707dc06c811f144206f47eb472f8b921cba40dce1f1fc91cbe51082f3875e58b20fbc11f1e1607dc77f80d1067a3c420fbc11f03123c2a09ec14b2a81047e02b80a501aa033c0fb811f2ce63bfc2c988891e4e3c3c0ca8f1b069217d409e8f0705e63c2407c872f10360de422396349037065478d8499094e12847928f1f0b7a0eecacc472f823e035478142f3b3523c0a09ec0d5023e033c0cc8efe823f037408f8e39007e0bcc0cc813c85e757ac7b6413d81ba047c0fb80a50bc654747f9813d0bce41cc71c803f005e021c9d180cb0dc61b94088822f005e1b5c37185df0bc238dc0cf96f726b6051c264413d83ee0ce408f80dd03ee38e4444900520a241142f1951d1fe6014c02a86e50bbe1b3c81782d5056a340cb5187e110360bcc0fa8c22823f07dc44480cf023e04f47a18c8b1e7e02940fb85931e96178ca8e8f310bce1b5c2ef86cf1e6617d439787431dd11cbe2c9872f1e9504f6067811f19163cfc05281f70b263d2c2f1951d1e62179c01780cb0bbe0eec09e8f2b11123ccc2fa8a5d11523cdc16f8d5e827b0eec09e80a5019e047c6458f3f069207dc2c98f4b0bc6547479885e7005e032c0208141115201f479b82211e6617d40fd883930e20f8423641fb8382015c02a87ef0fc621fc0fd96a305e2189209ec0cf023e322c0fb85e32a3a3cc401786550cba11246e796b9005e047c2f181f72a3a033c7988c8b1b9e010420c8f3f0b263d2c0658e351c763ccc110807d027a3ca271dc0a50bce5ac441f87e12d460acc9a18f289c6b047c2f181f72a3a033c7988c8b08323cfc05285931e96179c2ef84611c6a682c19f8f331e765ac42fa883f160a1f84b5183152d4138d6067811f1e8602940fb85931e96178ca8e8f310bce1b5c36787491e6e163439a81a716d1373e20c80cf1e7e02940fb85931e96179c36b86e31e56373c1dd84611e86132c2508ea1034e2d1a6e7c0cf1e5602940fb85931e96179c2ef8dcf1e8658b42508ea90bea22247994dcf819e3cac05285e703ee015406585df11123cccb5885f5108a29743f788a92a963cda22cc05300ae1162645c0a503ee164c067811f1e96178ca8e8f310bce032c0228a21075e18542178f491b9e167c6454dcf819e047cb408f28991700bc0d186d70caa1b8c79584c911523cdc4448f3305be35540d097ed2aa1047e08f81958866185208fc1f7023e029401f95eb0dc6065453d88890b26178ca8e86d70bbe133c7be8f4d1ef23d547ab8f6b0bce17d42538ea891ff02941ab9a030bea672a42dc713054e143a08fc0870196047c06446158bbe1784b9b411f823e07dc2c9861503323e8a30ac11f0c2a06647c146158bc607dca8e8593010e047c21a84330c2a1b9436786d70dc662144448199014a177c7c48c132cf6179cb288ec28c2b06647d04593877a647a08fc1f7010e00fc01793a301ee59ec30a888900a6015c06580a50192106421a8433023e40348018349094e116622c8120823f1b8c372811d022203dc0fb80530196) (q (ReplayFast.packedGroup 6 0x275c47fc32102aa58f2460c6ad235921ae1ae80a121b9206e1e784709033428c8c2815f22d91eee09b91be8f2719e47c9477989d2173a3bac5d727661fc4a1f472f8df25172381c02f006a51a22d0c35d262d16563c08a868b1b5dd430180250405138e1a4805f108e55541ba400f8bce003cc38449b844a0eccaab445b9fde06c221ac0e7075e10ccb53838c86bf0a0c14c434380e601dcb1893548683034cb86427faa32075cb6a427b80ee01ecbe08114843f4f540d44201b09a2cda0fbc25f2969078e38b956283832c2c0e08b070dfe1ddc58441c183821dd458441c18dfe2c1c0bec77b1615055e33995c68177156c7428556802b005497a841d25e50056212842125e1004608f80111f0a07dc00a80bb1e5600fcb6f96af29fe055c7c680df1f321014b8e8f9c82af1b5c2ef86cf045e0d1413f99bc8177004406980d11f32164c7c64015802a047c0088f8503ee02ec7cc80d301be3cac7c696af29fe3e8c36b85df0d9e0d143a299a10b1902ee00a811f00223e140fb80bb080a5454a7f855a817700447ce811f1f0a011e32686cf02ad005608f80111f0a07dc065865d0dc6011c00a8fa301761cbc2e085c70b920bcc6f085171f3a342c10f40bb802200544354047814a0d5c32e864d0d9e53fcb2980b70aa2103200ac11f00223e140e08f9901a6062479540118cba1b8c32686cf0022005405d80470e5e1704b2985c70b92145c6f0817d03830ef424d417d8d9e1b8c36b8747099658ac7368d0b09bd055e3b3971c808f07dc00a81572efa1014b57817d008e032c9aa86552e46065632686cf0ece062a0bec33d0021055e008817d029600541dd815729fe02ec36b86e32e3a13fc27b8975008e065440d417d82ae53fc05d8015002207dc36b86e50bc61b3c1798a2102fa5c7483a90650b420704a8e859305aa1d24842964f0ef259b20e0c01129fe055cb8e817d017600540fb80cb008e193432f8277005e1b9436781c105ae09ea0e0d6df02865dac22d966282fb055ca7f801102fa062c7ba81430652046a0c5c7032e325c9a0bec6e30cba5c920abd4ff002a58740fb40bb802a00440fb815729fe02ec2e3961c817700440fb815729fe00bc32f864d06820d1413b966702fa02ea0abc01503ee5df4202887d03ee0054bbe84052d5e00441a280bbae3a011e80f80d11e89005600881f7002a011c05d802f02f9011e00a86e50d9e178c0fb80472a3a0b64008802f0bbe0d0c0be8f6312ea18ac4028f4b01a641ca023c015002207dc017817d008d005600881f701961b94367801502ae006c9aa964f157207dc008801502ae0404065801b26aa593ca7f864d0cba02941ab80b1081a1b5c37185df0bc61b3ca8e81e3008e08040c596e90b8a16ec26487470c5658ac4ec8b2b2a5241aa0c5c6d70dc61b943678557031662120abc1430dca178c3678157022e011ca8e834305a9005600881f7002a055c05dc345008f5a1479a80d320350056b33801103ee032c32f801b06820d14460401183ee047c37186e50bc6005421a80111fae034c06f8f2d1f8e22240ab951d20a2044447f96071fa2676c3c98c93063e2b32008c11f086a3e9407c80150eb607dc029805700aa032c05286e30dca004400c801b022202c49aa967b07c23f6c0238fc701a23cb40ca8fd50692070405d83bd13aa1f247e587932b122064419966305ea0d7c22e8539320902ee08f80a506ae67f405d41c1803659ec7ed826f0b2902ee08f81f70dc6197400d967b0a3a3f6c05d85470a6a39d205dcfdb0eb61eea023c6e30cba006cb3d851d1fb63e9405283570bc654742c980af33fa3f440b487ba8023047c7d281f70bc6055c79680d1010a3f1ca8e85931f8222244d680a5023e3f541a48fe1008e01540168fc3341a0704008878b108e1fa4b5880bb03f110d60fb811f014a0d5c2ef85e3086a3f5c271931502ae010c0228f2d01a23f1ca8e859333fa683452e44e3823e138a21ac11f01a6064c796401583ee032c00a971f29fe047c21a84e382023d4a21ac11f0bbe4c540ab8067008601145398f2d341a0344c8f8fc6802b07dc08f80a506ae19342f186cf09c600540ab8f2d01a23f1ca8e859333fa10d4a7f977d080a1d9a21ac593086a26b60d0898f885e185200ac4e3023e3e940fb80cb014a0d5c32e86e30cbe1b94326801b02224d54b3d94ff1fb6147400a89ad2a320eec4c799fd323e5e1a4d6c0a51fb20bcc2458a211cde12847ea4015823e006cb3d8fdb01964d54a7f80a504de59f47e8801502d23f642458b3e931f2dac76385290a063b642de8fde89c7047c0fb86e30dca178c7eb80d301be3cb47e3888902ae5abca8e9051022253fc27188ff8dca1b3c19c82d489c7581c3c999db194110d62ef85e31dd65e4cd064157805e178c2f0815683ef07dc21a80d7019a3cd408f81891f8d10d6271843505e628840fb80cd023e02941ab85df0b2623fc44483451f0a3cb47ec8fe1341a3f542508ea92c6e064cb3399eb169123fe2718593086a0bcc51081f7019a047c36b85df0d9e1d2444488ff135e263c7cd8fa31f1e304c4d649af8dae1b3c3a48fcb0bbe3f647f09a0d135b1cd46b3498f91121b5c2c986cf0e920bcc51085df2c56359c6a4952b094237840c58f3e91ff222419e879285e71b5c37182f309951de60528f5509ba3df4b2c85e71d55) (ReplayFast.packedGroup 6 0x1becb1e472d8ea61cb24e8c75330c9272e2979830936b1d4cc2549ad877a4d724cfce1f014926661a5956081df00bc1df822f01dd265610c93f49317099cbb4411381ba044a463c3e7118d260637e951692fb1ddc529476f8dfe1dba4b9c785152525b637f8063008a010403386cb0da2639a3cfc20d0f3e0d7a4b4c04500821204bab49678ff656e499842d983ae0b624b2c02f26911ede0178bbe8d93140c0b383e91625141612696a9000e07621bac4790e261a1cbdf86c928fa236c9e587730a0a0c42019c03316ea3b3c2998e24806700cc2a4853116ad00263db8841017e00241ba495f8cd219ac6b1495984520b2cad6958292ab0e7c01680dd026e1e724a8d77d016209b404549458cf6055411c97f6928301d40398632927b00bc36c87432e7608c4a594933826e167c0d8492dab925b7a463c0d51cd509fe0a3827e811f023c4634297841e0b7c17a88210249027604e829704a5095674486fb0cea0a9418a825531b1202e94e95b325c9095618a82a51d12075437d82bd0cea0c5411c81d510161fd43568254923f651c63448ef803e008c0ae486b826a04cc96f40ab8d02090405582788f3700bc36d86e7295a63dc0134703826a04822cad0ef2fb24b1a24bc6ff0c1e18443a1848f8e362c1220dc4970d72123a13ed12724960a0c92a406f805e03cc9a388a90e8901ae25e95d700460e3a019cb1b0a6a382a018c6f50a5a4e2cbe3402f80de106c017806b11de1bcc338827d006200cc17e940905a60a84189832910d6247ca1393c6883709f44eb406f80d609f42ca406d846e0c6cbfd879b328d01ae20d827d151d00d637b803480d30c64a79891b10521ab4c88403586326012017c41b04fa2a3c4a2827d08362a3c50d80350a8600bc4fb403584fa1c0c501893311a2286c427841b151e19ac01789f7089e61b4534402f84fa106c5478781150e24cc46887f50e06280c4b9893d00d601a4017803500da01bc5358941147e0f4c2a584150d0224b44a8894f851e5e8a4a0c5d704fa106c547866b0e9e25cc9ff89d6926709f449e8a1b13ae09f420d8a8f0cd61bdc18c89330ebd1c0e49e841b04fa2a3c4a78951128229544aa94cf1436150c29689f70e0628fa4aac27d12e6275c49e841b12b22a3a4a7c27d13ae24f413e897308362a3c4a08a55129e27dc4aa895991924ce4a794955883609f454798cd123d253e017803508ba252e1e78e54928b1e1452a4941883609f455c493d84fa267a49cd5a503aa3bda496ce37064624b2499c41b04fa2a3c2a3891e924f249c2d685b12315249e8ef85b32319248e35891c8923708ec6e0490b8df653b2475c61d31b921ae11d82391245106e13e841b150e21ac3c38a548837296c13e89ad1c72254200ac0152286451420d914090d709f450d88ef11d65cfc13e806900da25cc4fb891f1216254414f828f10d5242e71c88eb91d623be13e806d00d601a40378a6a91d723ac13e8a8690d700bc01a886a91d709f450d8031006a01b403786350c3a23bc47591d491df09f448f80311a5e154451f852f23d919263a9864891d709f44fb835d14351dd633a8774918314bca0248a186360754ca995a484fb1ddc3bd877f04fa25b44b489651c72296cb9f8a9512ce248c4aa895f2696256213ec8eb11420cd43bb89d10eee228453285d70cd209f44f988ef1332246c3bb8031006a0c5c5b08a1684fb01a4036829f14a21ddc0178033006a1a044e8833504fa105420885210a96117448d8a3d13fe05541e6979c91431ddc52886870ea200bc0198035118227cc53285d70cd2249c189890b129e0ca4340899913a209e4459823b0cc63b7441484110a96228422e8a3d079a27fa485c77714a21dec53f8927048a242a493c02f006609d44a7828f123600c44e8831b2355242e3bb894f046e0c4c485899929ce26d44e88a2d14ca1c4c2eb8a170df211dccb9490b85660cc2460c77711de266401880351216253cbff8a65062627444598829280e285c1ae88c12661242e3bb891b133200bc019828f014243440ea8a6491df1ddc3bd8a7f006200cca0482fd13a20a8448d82d3065263944a748eb91de242c4754915854e6392485d8b503ae1dec52d832b2b46252cc5189cb13de0a84c72891491df1dfc3bd806900da0a7c71c885514c20fd429085510a9a175c33489ef122a28e44e583c902aa5e72475c77f0ef623bc733877f0ef600c401a894b128a249c4a0973f0cd21bec49c88eb126615141ae8d03235a153435686b1294a24f2477c03100660a3c4778a451216262a477c031006623bc5308995121707548ca48ef805e00d4b9f8e85121607544c088ef10d625f2485c031005e242c4f480a1213d3a1601880332329399e19697fe9cab1a042084e3b8a2a057271cc6ff2a0138de0188033062650a49e74d618e26358271ac1d71bd30bf43a24dcf88f211ba6b3d9ef0d5a20a43fa943e9ac308e4cb94d5f8cf64efa528c7770efe294252dc0310066296a6a4c71332e534be33e802f006a0f4c2a784149a0700c401a940f006200bc4a2890b014242b2645c35d03aa4a92609c5790a2d2bbeaf8931695731e14547481b9036105252dc32b285127662eb93dc93ab0754869424f849e4a524d8d5e30a1126be2a38636935b286c48f8a69133e1bf4018803303aa4d2c4fb973f14aa14ec8ce854f147e)))) (q (q (ReplayFast.packedGroup 6 0x218c4288887110a1bcc2c58029005a284c2a183f31f1a18fc001404f8e3a60da025c4a3121e0aec2f886731f12223c42885311102233c4318887110a1bcc2c58029005a17ec1f98f8d0c7e000c50394e712fe633447d400380960134028804f005a374c24a84e50d7e21b400186110bed17ee2908543140e2824274871d26ae15d4561842b0b9517c637986731f12223c43185ef0be22692298c029005a0f2429883f28be31bcc3398f89111e218c2f7895d0de6243c01596948bdf00b42a185268577250c15d870f15190aee4a189b305761be450a42bb8ce600ac01685f1111e218c15d85ef14290aee50a8673005a00ac2f8802903e628ec546857912d61d44448880f110e221446b94070bb207d441185fb1176183c15d874b05fa265a2f7c02d09a213a424984771455128e4878943122623942f789f085770db401586fb0546229c15d84a305d628ac27488b48bdf2a344b5802b0bde28aca7389970df65a544d945ef92d617bc51d856d1176237c44c9799136517be55a8a2b151a06f42bc94b10bde61d44fe45ef91ba217c46f9407005600b4a228a150da211d436c86f90926528c2f748e78df25a52472c02d0ce21bcc7c4888f10c625244c9899111ca1344274849308ea11dccba8a1e91cb19c43798f89111e218c44088cf11ce2644443888511ca11940de85d491cf264401685210a961d7c2938903064a287ca73898691cb243c472899d2e76239c4b18ab51b6a25846e8895a91cf1d2c307973b104626a455a8db5134e37444d148e5921e2394bcc88e6933b0c141818f191e7617524c9c6711f12221c442890f12ba5e644d249498ce23e2444088cf111e218c379894913ba1484016852713c2539c47a948f12f525263388f89111e218c37981bd13ba26444a489e2932314b47cd494991ea151c0168dd30a4e13444f089478aea173a4a2c02b0632636a489c90f128a250c53e86711f1222044678ea91226151c5094945921e250c53e89c9063e244a4a1c029005600b44a18a5f128a27b42a8956f114a21544c9831312924c5c4e48675112208e4cf849459286297c4a28a370a9a56ac42a89931292284c9a58912928b297c014802b03e6284a4a1c947132228cc4c8899d1c7217643a989431212283c4e2868512892676b9f89e6932338e4b9f89910ce619d44984991928e38e4014802b1322267449d81f3126d26764c88947005200ac4ce890303e623ea4cec02b133a28243ca831b137d2676014802d2a12213444085ec9323251c71c973f0dfe23d44f1893113221dac4ee85210bda1be4a2c8f9a93230cac4bd88ff1375251e71c973f0dfe1534ad599210ed6199c1898991128e26ec4bd89eb13cd26460158925128624ac37d82a531ae3e624a3c9fb1322251c4ce89eb14cd27ee47988ed121227ae30882a514fd264634687510bb200ac4a3823926361fcc3f8888126724ecc1e285ed131a27ec1529833309d17b6015802d0c2217b24a3c979138a4d2c4de490f80563e4c5378991146a243c7d48a4b0a9a29d453686ff2e7e27ac3b599210626296433f8a110f2a251a53ac77b14e93ea63bf8a749f4f115c1f7499193222844297890e932326444874f99805600b437d85f093233e645828f9314de0c6c18b8947316a26427d0c7cf08f2217cc2b4f999f322c1435cc6bb0d7200a40aa81772c4e1f327ccc0291f3205dc3e7885f14223e6e23c98569f3305545824f97a84209627cac85f1012615c36382bc9e7f1a043ac83d30a96547c79f4f938eee29d27c6c029005a5fe27c4c02b005a1bcc2f84b99840a081c03d8025071900be0178b989f0700bccdc4f6b805e61f2771c02f1dc53d9e017970a9eaf00bcc0a4f55805e623a7a8c02f31f93d36017972c9e9700bc99d4f49805e5ea27a1c02f31013d0601795d29e7f00bcc0e4f3b805e4d3a79bc02f27593cd6017974c915300bc4544f33805e5b0a798c02f268d3cb601795ec9e5700bcafa4f29805e4eda792c02f2a413c6e01792e89e3300bca3d4f13805e4f12788c02f27f13c3e01793aa9e1b00bc9d148c3805e230a784c02f26c93c1e01793689dff00bc9ad4027805e009a03ec02f00f93bde34a8bbe9dbb1b6c3a34ea383ea3a8a755c39709c53aa637993189d474e6c9d298749d0b0814a5e82250e9539ae2eb86fb054622da733c1b7286139562438481072538de01783bb2771387e200836a9b8f1c74c8d4a2d8d1628b2089c03d022537063a994a68a0b084c282435f81a20d7a007c217001d23fe37d88fe914308e44504035854a00d26dfc77731e936a618c99988a1f1c4428747eb80561faa697c67330d9347e2c593e69a0718ec68f4bbf8e2236fa595c75327fd2ae637d9412951f1bd46e34a87b0de657a53fc6751fe1260629d898094d71b7c13f4341806e0d02534c44b1655163e33c858e94cb16047514a618dde535252dc3cf2c5114e629c98c0905f1be441741f38ce607ca4f7c6fd13dd275e18a89d694ab19ccbed481f872e207a035c3b100d5120e24198f694a71a1c6d44a51819a655a16ac1d705a90b6e0eb82da85af075c16b4a4583ae588251fc66f2f7128f637c984094731d54bfe4a2d8cde56ba50dc74f2e790a263878288942f1c3cc644a038ea65fda4ffc68528451156344845493ef14bccac49f38e9e619a4f7c2a52d2527a637e82b893af) (q (ReplayFast.packedGroup 6 0x64c251bc07500f60a7a51accb91b9a2f144d48b0b092e2ae2519c77f177528ae51586b10d5a4912515d22f0d5648ca50ac6ff28a22822508c6ad259d26fe18d89be941733845f682551b4127ee3bf8d969027204c976859f24d9204e2cd85b324e5123e33781d5102625dc24749f19416361415289f11422282c33795a5104e217c50a8e030e3a27ea50fc61133dd285658f89811bed284e2af847f136127eead29339062a1bfc4fd4a119c32282e4f88a0b054a0c5411c95a510524ce43ff88990efe19bc5038e131a56664c6234a078dfe1c6c5034a0f8cea51d2505c77f1af528262aa876a940f51d470849fd82aa5e2a4fdd4751c3927c671c8bcf1c721dfc5eb404b910e201c99889ef0c1e012a4f6c2a533de56943078829104e1d2ca03880905d62bba4f5c5d70eaa2e345d08a9d17a62f245e682a50df61c5c23c93451cfd279e5e38bd3117e2f2a4e0d3eb1381279637d82a50ce64cc41ae88872b6e4ce4323830893c7212444249e180460094158401380265b5c0ae49dd954e273e3bf8ab0938b03240d049c19c86347c76049bf847219ec32449bda92e15346529823195926ee68b82a3194926ce65682a31a3126a669182a31971269e1518b9e934b183c53f499d82aa3704ca643e3977a2eac60783e30efe30021f1cbe9133a303c3bd8c0b0dfe525c5e8866d170208ec55481bd0a8a268c5fd854d0af264bcad598210b9e146c18983692a325ed4ca391d3215a20a47b983e33271268ec16882d062126764ce8c0e93431bf4b0f499d8eee30324cbc2ad03cd264e2be85ce93231c744c6c4e905761d1a4c4c1cd0cc9261e10c81b2930b08ec186497f87ba3daa4bdcedb0c1e38e46e299ef181125e65b2934b1db525de30894f892d70c845e2496383ce0be4cae4961851e305a111c1ff044608943a2495d8f0e35724adc35d28b654324abc61d29f1254e0ea8a55232e2c7a4a6c787182d25262a695aa928b1e1c68949438c921b14c0c493f81421514856493b80f252ea49bc22b04620b62498c1d105b124ae15289d8924b337468286fd1d0d24660aa88f292270ee41a7836684eb08b4114827492130b5415681fe920b00a406b87a289cb04d427293fb0e05240e532931e91f7194432c83fb01165bca47acb03063a2daa479c239326e20a418647c192ce528ca41400b90ee21ec9e58a38800f083400587b5017a001400387c091db051cb7748e981f2127c0904507879214cc28348e5875e10ccba24311854e0554188464182aa1902363c1551c9d1906470882b06161b1c32048d7955a2b7cad28b0691ab372465a94f9178122ee3898d688d831a34cca464193620c343608640910b217440386fd13de569c248480dade24fb4bb784c48fef60ecc00463b8a5a0f3401898010c765e223e9c7871cc51f3e3c287871d7238e475b46bf887e0ef4acb46b99d5e1cbc70146018c024d4a33bc82b2b4918e60dc81b500f917c63a998a08bdb0f441aa44a3816a02dc00d9502892700a4015802d233a426c20491988837000c487841b0626124c2f68329094618e447989790dee19aca4788cf0be226f231cc90f0836124c2f6832909460c4c33b88ed0dee203440488cf0c7119de487841b092617b419484a3062619dc0a881550d721afc4068809119e19aca4746bf8e9e17644c4898707a64ca44c2897f0e2a1bd423b983f2a2d1ae615282a712ed19de01481770f9e1f4c40488d5101a1ae433b86bb0c711ae611d895289470c4c014802b149e24644e78997054a1ae40bb87cf1012128c15e46b982a21ae40aa8a2b157628ea35cc2a50eaa176438a8a150cf3260437e86be8cef00a455f45ed88360c4c2f68a4f0efe2a322f6c7f70bda08e411b89568bdb19e4014802b04b21fc43fa933911a21d7c35d83091109124e20d831309260ca42f686b90cee1fde3c2893e8cef221433b802900561fdc46b48858f0a27023fbc7f511a251ac3c28a0a8d7300a40158a4f139e253411c866d0d724ebc12c4493883617b424987f6901b1bdc4a247f7949e26244e087f71209124e487841b0bda124c48489c514c626343fbc6f7319a621c4a245ed93ca1e144f8441b862638e419585ed08360c4c0158a0b13ba23ec49b89bd04724c6c3fb88510d71106e71c802b005a106c4dd88f312f224ac37e85f12681106e71c8029005600b445d86fd054a17c415e87f3101a218c20d888511ea23a433d88d784720962442c84d0f9e00a4016817911ae24fc442893091af00a43e78179005600b49a085b113c922ee014802b005a25ec476892513124d0411c885f2636106c3fb87d110a205e4442c5af07dd17b671c86ff28ae22144c3897f11da17b44bc4885805200ac44288bb11f624dc4de866f0472055412c981702ed22ee015802d08f21bf424a8865101e0af415282a313412216014802b127626fc504866f04721bf412c85f10fe51afe23b983e8927124cada86b9805200b47d345fb81da11b22f8c02b1f2917be467875e8bdb00a40aa86b91f4205da249c6690bd906ee37c9732836f06dc0dd807c8007243c4a180030926298a298c0eb053d0aee0de857f27820aec2e944a38dfa2852249c0030eee299a1f9d45f09250aee230896480a31344025c2eb0e95000e4878943094619cc0258a7d0de63e244478863000617bc50940038ce6250c53e8f89111e) (ReplayFast.packedGroup 6 0x1c4c4c685630ade15b45dd8bb313222eda4c6ce390d0e51b45da49299c722f142468e3917da2ebc5c3823b13462ac23e0c48d03e238e44de8b95173a07c471c86870f822e44382871d28da15b45c947c183e238e449483e30dfe2e443e0877f0ade15b45cb8b8f131a2e4a4dec1f1137a1bfca288e3915de2b624dec48d03e238e450489bd0472295466d8add147660f252ac1f11c72175c52a8ad5137e1a1c5054a558bae08e40f886ff0ed2199c37c89b510521b1c3a98acd15c627b61538374937b0f240f886ff0ed614846578cb1195211e437c835d159e26f46af8497109a1344c46490b99861dfc664448d891a07c437f94511c72242c5688a9d162e27b457b490b921607c437f87690cce514471c8a55198a2e3465e8c950bae1be4652875304720a9c1ba8cc894ab1d5c37f87690c9a07c42468a591c722854485804b0ed61484a288a5507c62f2423c8a9f17620c5c4e58884953f1c6c4f58bb094b3614cb03811b0e36363252ac321232e45b40aa8d7c942b07b4ad983030e95242e24681f10dfe514471c8cc11c0e2e045e6448d809607c437f94510ed638e42468cc11c0e2f344f885c32a322c4c52c9197239256cc35591d0891b07c437f94510ed638e42468a15121613a42db951914aa2b445888af7153a2c5c2b687111c2a2a7a52ac155176232946bb83210ada473a485c1f10dfe51444854a158dfe51446c28155163d12360f886ff28a238e42468cc91c3a2f5c4eb8d84891b07c437f9451091a242e4f8850b8efe330a246c1f10dfe1dac29094511c7213a42db84f3023628545bf848d0ada45e2246cbcb064245b2025c1f10dfe1dac29094511c720544bda804b09a25dbcb6c848d0a1613a44858a5519822dfe5bf8cbe94ab29545ca8cf119ae2b641ae80a12149295652a895316fe339a52acb7f19a9254e37c932d2fd1242e67b8a0b1a122f3c664450b891a05440f886ff0ed2199c3b5852128a238e4285890b172e330c67c8d010bae1a1c66c97e906ba29545018877109e340a485c77f091a07c437f94511992142c24681f11c7205446848a0b19725fa443b99691369142e24681f119de1dfc67b448d8dfe1daca28855512a61bfc3b4864b0a161dac02596d928a25dbc2688e392f6a05440f886510a4217142e184e9121612345d58bbd179f293cbf44bbd8aba282c2b7856d174238aa5d5cb7b07c512365d586fd2fd211e443a885f091a0d745b6856d168d2eae5a0856d1665242e4858b3516862d4c55286fd08ee07544ad490b96f6242c1f14b7b86420284851495396f61bfc3b4864b0a161dac02596d91c72514432889f10b8613a44a98b131c0e465c5e6495382a22eac6fb8e1d12a62f5a5d5c55d0ade15b46ee8ba18326111250acba1163d142e37f876b00965b642688e3928a25ed40a887690ca2192c2908a150b8a170c27485b723c6297c2858b1f16262e865bf8b108a17142c1f18aa529062a82285c15103261114285844f1649142e1e4850b10ee501c5d086ab29f12e8659c8b6d168e1a1c388946c96ff1a1c5df4b7b83e238e4cb381ea96c30a944d94af9854a24e618a893894131bfca28858b14112afeaaf86e92942057254fc6870ee529d60f886ff28a238e44f88b8c8097065c025490b979a2f944858b6094df11fc23c8be294bf473c51ad0af02d64642025c6ff0ed2012c2b38a750ed6514415d855493ab118c230807c8acf1944325803f008a1122128c2510ac6159c671425199de15b4672424b8df21bf4684404b8dfe07c471c8a75060607b4a2897b513aa012c19c824f049643b2127ca9d15622a845528a990d0e1c4ca36424b849e092c12890e2849f093c86a404b946a275437f94511c7207c453a830303da1dac9b185210095242e52c8be506ba242a025d7b5239e054454f8c35157e1c4c3b988df11b6213c4398a6f14be2ee4bc5804a957f324c52f8b9e953f0c5c18d8a3b15de2e345c88b7b0df2601a51ac9d503e229d49b182eb1c7228d47b091ce93ab1bfca288e392f6a1da40f88a75060607b49b182eb02a2199c19c8a9f13aa282c51a8f61157e272c40389ef185233245ce891519452afe63d8e0f17fe24546a949d5957e27543498aef15f20f8c5e68bb9174e2dfc2eb83c5054e0c5c11d965695f32be47038b8193da35e257cc32121a602840ea90db051e31ca577ccad172a330464d8915183d2afe2b7804b183632ec5c78c97122a329a025cabf07c62f1c5d98bd900960c5c4e54abf957e31546c58de3122a34da55fc1d513da434c6b949d59bbe391466689d517b52a7e0f886ff28a238e454f8abf15b22a945a98ac393da2bfa55fc56f157d2a7e5948ad3153e27b457c4abf94162b8c558895316d92ae62b6856f164527b618a89ec955316cc2d8930094eb065c37f876b0e9629d41de94512b76155253ac74b0dfe1d1c38d941b02fe0d1a537ca6f29d62e5456c8cc110023332537d79b0a16335a536cb15089e2c9a533cdcd08de362a4b1c6f90bd507c617e86ff0ed219343b58e390eae299453382d712c6536c3a5998d045618bc01081f094cf1b6c156998d2849258e53296a504fe051c010871d03ce258c03d85c509ed299617e959f05a609fca694a63b1aa365a52fc321239d29665e683211981293e43a8a4b90be20ba485d0a502d6461a446c90b111a4c5a51dc3e3062a))) (q (ReplayFast.packedGroup 6 0x515c0bc94250efe33dc3bf8cb908f21dfc337860f02aa1b1c414882b11161e5ca75850d0b3618fc359828f1851093e3bf804b0656093c4d4824f0cfa648429086ff28ae05e438e804b062636ec23c88530c1e1f0462048538dfa1bfca12874305d61344c6f89e88f83012c18998dd1b99093e33e99210a421bfca2b871d00960c4c12b8d530dfe012c189871d0cfa6484290825702f2515c63d871d04ae0a94ca39339141e3b220bcc71d00960c4c71c86ff02f21f044058853049e214c40581790f8238e41f1871d00960cac18986ff0eae4c944f8854506ba0294c298335235a1ab435889e490a7202c71c8bc51c7228ca405c71d00961bfc12447c18e3a012c37f82491c722772127d4570cfa64842908257049e2fe235dc2a303c5095e152847902aa589c44242558666012a0bcc71d00960cac71c86ff02f22e5c124c4e903e30ccc3a3417980960cac71c825480971bfc3b5804b0a9a05e471c81f104922e5c12ac77f1739092671c81790492273c12a824902f238e43bf8bec84ab092471c817904ae0954151877f175d095e0bc8e390ea21d545e2425584921dfc12b86ff0ed6012c2a6817914ea38e41f1835d0df6175c0f887690c9a1484a288757178a0c5c12a870504a62fda12bc6ff0ed6012c2a6817914ea38e41f1835d049207c43b4864d28a21d5c38e932530a6471c18b877f1789092671c817907c61bfc3b5804b0a9a29d40f887690c9a1484a28875717ce0d745318aa717ce0f8c37d85d70eaa0a9418b824904ab4c94c2991c684931c1438e825317e105e637f876b009615343b4866728a238e40bc825713e2092453188a133de2be438d95fa849305e412b81d50dfe1dac025854d28a227c43bf82492b4a20a4a03950d04a90926025817904ae1bfc3b5854d28a227c43bf82490efe368212bc04b0dfe1dac2a681f128a2242c37f876b009615340f88257091b2b6c184c77f15c5095e0bc86ff0ed6012c2a681f10ed2514471c848d1a021bfc71c945103e2012c3b5817901421da42468cb90636199c290845704ae0d74670425784720fbc426884b10a6220499c87f90612095c35d86ad308512362a6848d0c131dfc657448d8142175c2a686510c960c6c304848d06ba1afe3bf992a8c130c6c11c86670aba17e42c2877f199d123624684690c1243a43bf98b28c135ed4bec98b725821ac4971448d891a439ca88977d2b9d1236b7898a706d50d6623b8d4883e71c6ca1241798dfe1dac025854d03e21484a2881f3091a18244f8877f1b7a290c73e8b5d148e0c5411c95a5014220a4413882b109e1fd440487d107de5fec4f7817906b2190609b89948c131dfc67c448d8dfe1dac025854d03e251442468cc508ae33e2246c6ff0ed6012c2a6945113e2115c6de8b5d054a639463e41f383e234246438dcd0dfe1dac025854d28a227c415298e516d9012e0f986411d9207cc320804b0efe3aea025c04b03e61f0424681f10dfe1da432694511c721d5c35f871d09d2614c40586091585202e5a9832101422decc0d977d12451afe37f804b03e61f043b585210c822d4c74c8e7508ee1bf46d98755054a569441393393016221438d8ec28c83012c0f987c1091a07543048b352a1a221c99c95a515fd1826450934b1b29093e3bf8bfe809707cc71c8bff00961dfc5fc404b83e638e437f876917fe1d443e083e30df6175c246804b03e219343b5852128a21d5c5f28aa506ba06f45d382a30e26093c38e8bef04a711dcc1f8526849f4c94c2991c722de05848c341f383e6094c6e6825303e6093c24683c90f82012c37f87690cce1dac29082a5062a08e4ad28829109e1fd45b680a102aa5fec1f88faf0d46595a129c1f3049e1d4c3e0848d0dfe1da43338253054a56944508939104e1c1438e89d908fe2d3a129c48d0792093c30487c1091a07c471c825315f5182612787c103e61234124d34b161507ce127848d07921d4c3e081f10dfe1da4333876b0a42514471c86410c12175c37d81d504a61a1c57d847906ba54344ad81f3110e13449d98a15092e092495095b1101518261278641091a1bfc3b58521138e366434384790efe36f468e871328da299c2b689911b4d094e050832103aa1bfc3b486670ed6148430494f9111e224442887f907e21ac412946098dfe1da4325860f092e1844a8c8b05232e1c6c9b886088d3f1dfc5ae46418f8256944158797105208e418a82a5091a1bfc3b486670ca2192c3b5852128a238e43bf86410d3e1afcc1687fb101b24342b7856d165226445a346bf87922ce405081550d0e5eec48c469fab4a20a43fa8239062a175ccf7943f0d3e17c2320d40707921d4c32086fd08f21feca028a170ada16842ae93c91c9a3b54a7e83890d7d190673e868718fd093e37f876b0a421f0424683c9125224bc40686411c72093a4d1c77f154d093e37f9451049d26363bf8be68c83055418b97b70c8120363e0848d00961bfca288e390aba15b44c683e317462e9454c835d0e3a20340aa8317246d26362b6856f0aba1bfca28876b0e2615543e082a51c720f8c37d848d0dfe1da4333864b0ed614844d1871d1319268e5f1980f1545263615283e30df6175c1e48753131a13a45378be313c62a8a4c6c1bd07c61d1c3a185d30606183c1de844b0c5e56dcc30835d05762f62497c929091a38e437f892f173e) (q (ReplayFast.packedGroup 6 0x2f9c44887670ca227ec6a4823b16f927ee23a8a6f18262f924ded51914b12246290854d13791fe671c804b0656279450589fb04aa27f444887f915f61bfc3bf8d97292e35d4c818c3693fb53e44bb860f03e62c124fdce3900960cac4f28a0b0df6175c0bc83130dfe08e44fd973f28ae1dfc69e8e732f1a35224fdc25513ca29e438d8a1f167622846f849e596723664025832b1c72282c71c83e3054a27940bc8e691cea143e0aa850e93cb0a9437f94571bde639463149958a8a1cba455c9951155278e23b8919110927862eb8d4893bf1dfc5f849dd86ea32543bf973f1939273e7578e9f2696515c701492f8bae24ba4e3c155061e20b445749bda9ba2f923d2d7430f49141e2838cac9367028415186c50ea20cac189854d16c20f245168c2a934f15b43fd499590c626024c8d73f0efe36924c6c77f1601125e29080a126961e5465c8c9319561d443898477092e25e427a877f195e15344d985078ada141a4bcc35d110e1fc4425933107de340c35797c2892f1be42eb8a3d1092134444384972661256e6528d7d1762251e0ea919c92735df4878492f909251d2494c3e305620a3c62442b18a8a366463182b119b50d665818add0dfa0d62127c01d049d248e2a28a630baa474cbbe835d127e0f8a1acc3e316da2bb45b38b47047217641ac438f86a627841c7488d82c647aa43dcc4f17ae3324c6e8e1c90a70a941538ca2901701ec23947c18042045a33bc1552f1264a231fc2a5134d165664a82a7194913e615287c086130a3c48d42e7af663d5a0a7c1b5029d0396072807c85570aac93385ad24c90aae2d985b125b1092615387130ee6236c41295bd061605545ca41798e3a012c37f824902f106ee153871305ce53120bcc17900960cac71c8a0b055606ec0bc804b065638e43bf8b3717ce336463082b1854a6392155c1790556202c4fd42ab82f23682123c77f19b106ee0bc81bb048e5cfc59b877f1681091e0dd8179161d06ee0bc81bb048e0aac6f6877f1bed0aae0dd824702f21c7471c86ff09d206f42be87470a46173c6f58d751792277c6928df70a420aecade8ddb10561e5c4fe424f80360ac2123c24f02f2091c37f94572e7e1c7402583131c720aac0aa898d054a08e41879339141e5532155c77f1ce5093e0bc804b065638e4505424782f236840bc973f13f506ee0dd817900960cac3bf8ce0837705e4025832b03765cfc66c41bb82f2012c1958cbc82f3012c195824f0c7e05e443d8cc882f338e4025832b02f2093c155863f0e3a1bfc992890b0cee091c1ae86f90a6e115c18480a107de213444098430376183ca7e877f1a1d0c26155804b065618fc184424786ba14dc2c5846908ae415c95185950142091c569868909f116561ae83ef0b2a21343568d7e8cef0aac31f804b06561dfc684463f8556162c12781790e3a012c18986ff0c7e4c944858677111a115c491846910a607541ae92a290a70aac33b885292471c7499282a50472248c98f8151061e4ce45078852924714dc2c585551916214a2f8c5f110ed214e3bf8b6c8cef05e431f82ab00960c4c29d8853111a4d2c3bf867701421f444288177266a054498f8e5892334ce4ad2490b80960cac71c81ed2b660c0ca12488d849e0aac2c589f090f71dfc15548538dfe012c189871d0c7e0aac29d825702f2162c127832b1c721d5c2aa87670c9a614c3bf8e0f0a76115c49f977d23c118fe155863f0556093c0bc877f0d4737349a58d848557093c025832b1c720aac40598d5195d0aae38e804b0dfe092415545238a9a251a1bac0a10cde08e41e4982d02aa21dc43d884f0fea4f2c1f897fb0d4628e2155c1790472093c025832b0556330c56d837519de60b467c89b510ed0dd6025832b05562b6c1278cc30a8a05e433782390eaa1c7418986ff19f2175c37c835d014a225c150837512064c7c67d8151318a5cca1baccc3199e62cc344933c855705e4127871d00960cac1898e3905560dd458a82a504721c7437f8b5d264a0754507835d2672223418782eb02a2509498f95b308d229b4951437580962c5437e832b1c721bfc2aa8b5108f214ac5ae932503aa0d744ad92a509a22852155c24f02f21c7402583130dfe0dd4155852f04ad0aae1558e0486eb1bfc1ba8521253e1d9a1bac48102f21c7402583130dfe160c1ba80a12b4a20a4415933912f21f44442868702ee1b0cc69993686eb27c4127c71d2e7e19f4c908521049e0dd402586ff28ae36c423c8853065632bc0bc83130a4630e2429c04b065632bc18988530f830a8c68d45238c1e63746de437582f219bc12786ff28ae5cfc38e804b06560dd46778af91d750dd6b9f824f00960cac37f83130e3a148c33e99210a42095c23c815502f2340411c87550cde0c3441587970a1a327432182a706ea1be467c4523849e5cfc5b28179049e5cfc0258b010dfe515c5a8832b06262bac56d82a508f21d4cbcb8713104e27645ae424f849e148c31fc77f1615148e12786ff28ae148c3bf8b5a8a4711e431f86fd049e05e43e082390eaa1dfc59886890a460f3443b8c7f16d91f06152867d0e3a012c18987570efe2bd448593b50f822dca485caf50f822dcc34c8abd07120724a4847c18eaa5334413994715951b1e021822500f918fe127804b06560c22127c04b0666093c37f804b06561c7433e99210a42) (ReplayFast.packedGroup 6 0x1bfc158949702f20cac71c8253110a179c36c871b13ce51544f543598bae15141ae825283e71bfc158949704920a943aa824704961bf412a81791c7207cc5fb8bd708ee19b42a283e30bae0d7412984950e0a2184a129407271d07ce37f82b1292e0924125824704aa012c19583131c720d640f982ef0dfe525c3ab89bd1c3a15141ba80a11d92153449f981f2efa1ac48f041f388ee0a9437e934b14fe123c30781f31c450d6637f82b1292e092c123824902f23abc9a58e0285630924123824b02f238e437f82b106b22fdc75788ff139d0d661588249048e09541ac83cb092e123477044978e3625eca12448d88ee1bf42478eda87970d64123824904961bf429d9517123221721acc24708ee0ac412482a50eaa092c37e82551c721bfc604853b09a6545c42e84f513ee2ffca2b89f106b21c14a12860f132a0f8a1accebd07c50ac612482a50eaa091c12586fd00960c4c71c86ff06b211dc388877f0562123442488b911ba0f2c44285210a8a1d9c33e89f0891b175c1f143cb88ee1d5436c871b1752300cc05887930ea209c5fc8bdd326a5312158c24b06b219bc388824708ee092415286fd00960cac18986ff07961c6c1288d552f2e4ce443c88851d760ac4a2b8a068797012c189824704920d641e5823908ee1bf46ab8d490bae3b521e5c23908ee1bf42ec848f1a9235521acc1791c72277c12482a5048e092c12a817900960c4c1ac81d514fe661c3078611100e509499c871b2b7a351a1acc1790efe3a82125c1790496125c2468497049238e4025824704960d6415286fd062611dc4d1851b0e360f2a28dc4970e22091c23b804b0492092c1ac86fd06261bfc33782510d3d125e71c8179048e092412583590dfa1bfc5588b4f16da19bc23b848f16e61c6c57c448f8bae0a943aa87152fba25da246c77f16890f2e3aa83cb30161dfc5af43cb904e1dfc5759797154d0d664c68b0a84970924123817900960c4c71c824b16162a6c57e8359160a17641e582a315c90f2e38884770ea21bfc37e8849110e123c58143598096092c12386ff292e2bdc71c8a9b0492095419587570bbe1c6c3a3985312162c0cbb781d506ba4662125c6ff292e091c12486fd04aa05e471c8755054a092c5588aa3153a11dc388835915561c6ca1283e30c1e638a1acc71108ee1764424888707960f8a125c249054a1d5437f9497048e1bf412a817900960c4c3378239049614842a68359091a2c4458984770e2215b424b8b1930162374a878a94892f1c6c1288b16891b05e412a824704921bf437f94970eaa0a943378239049614842a68359092e2d0c23c83c9142e2d2438d8747284a12345a34497809605e412a824704921bf437f94970eaa0a943378239049614842a68359062611dc24b851b16aa17646a48ae88a3705e412a824704921bf437f94970eaa0a943378239049614842a683590a171c4434385078ada51b224bc04b02f2095412382490dfa1bfca4b8755054a19bc11c824b0a4215341ac871108ee1a1c189871b04a22d4c406946c86b31bfc58f8b4f32aa2d6c1e4835916e61c6c3a3942516da1236268860f0e5d0d662ec868530a9092e12486ff292e091c1258b1f16da0d74c619316849708e43378249054a1d5437f9497048e05e402583130d0e092c5a38b110bae0754a86888726724ecc18783c50792054459198ad168509461528755125d092e388824708ee092415287550dfe525c37e824b15da2b9c2eb81d529d1092e388824708ee1a1c11c82490dfa09540bc804b06560c4c71c86ff2f2e35249e598110bae238c5948359121a1dcc38d855d0e8e50940de85d10c523cca124c24704aa05e4025832b062638e437f824b0d0e09241288acf152e2b5c4788acd0e225e5c9e588e30ee661d42ae856d15a606f456c94550a9a3d9c37386d92e761d9c2e8942512163ccc3298225039d094637f8249292e162c71c804b06260cac0bc824704961d44128851b192a32945c6859508ee1c44bcb88272a163312128ce3900960cac0bc848d19322e4c1288caa891b012c1958e39091a2e2c050824708ee151437f8249292e0c4c0bc824b19620d743ca849712f213d40de8507304215e41b489390ba1123671c804b06260cac0bc8255048e092c38884770a8a1d442468b89054e0f8c2eb86f9147a229c26894071e021d2a246c2470a8a1bfc12494971c72012c189832b01420dd41288c9b0a9a60840de857906d2174464f977d315d09460508239048e1514025831306560a9cbcb98e510524ce43fa931b12f2308a124ce3900960c4c1958179048e092c24682490c121dfc64e8b97054e639461042498c121bfc12494570a150926343825104922e2464e8c9b0a762772125c6ff173a32e46518ae319da08e4429871908ee092c68086bf1992515c67b81552f1227da35fcae3173a6394614424b8eaa2b8ca4b996519920284684824b0bae1e5442489788a373394a4b8cbe848f012c19587f919c2012c1958ad502f233546548313048e1484a6e86bf19ad091e025832b0d0e091c025832b15aa38e45c88ca919b6175c37f87670cfa32f44df8cd70ca619444c1825502f20c4c0de85790a363d9c28b85cf02a21b9c36c88f3284a242c1e28193039e332c9b096e48ff305e4025832b062638e437f89e50bae1bec50587f9176a2a845f18ba30efe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23ce06d88f2939f23cc06f80d72191271e01580292135188ecfe99df07c5186630f86230c323ba24dec131026e483a4ddc1111e1926ce2f09416931b00e44c64991805a03744c8492981b624a2442c92901be22124d1c21b0426086416e929a8c2302049be86110fae0a3cb0849479346251a4d2c9a525920e5c96549a587460e74962499d933a0b7616e863e93470e7c1d392c8933b085410e929693230e7c0d9498d807600dc88c49838086088403e495ba896256cca5497d8b3e2aa23ddc2550f7525ee3bf897c92ef58fc1fa495b855a0b6a4a7c0812d6d039601f80e4928f4b441d192c6927f1aac9064939a1ca1aac87048f391e6035406e90e091e7431406c925a819b23cc89280cd2189077e0ef82d8926b0b7c84e43e9a36a46c484f9181220e46dc1f496ea925f04dc098915a925354d4a9891389247496c3559262923346e435591b09217089c11682d891ff46dc8838425235d23ce06a80cf211d232e4658a830ef62a4a478c7810f0a0fd2465c7770f022a2a456cc81051e301a448c2ad055e3cd47a083549037206c239488581a244a2440c045075a01f243cc037223d203606880d72119041e083812c8ff303b423947f38d6243ea3e5c6b123c91afe3bd8e468d77126434f46a38c9a1974208469f883a5accac8881e8cef4334913816524e5194e32992bb04264a62329c21504324a4a31fc63f0ca6086c10692ac8ca718fc9538211257d18fe107821d04324aaa308c1a927b202f2304c58b0efe63821bdc4a12d5a111c1bd4459869211622ffc81902d65a6a2cac71f0995146e0b29098800f0a0c00344f9a14204dc84a8297213913968c1917f092f04cc14b4495841a08648ff448f8f6a5b8a246c129029d110e0ae9989004d0fce27493b087971bf424a4369829203c43db435983ae62a2017c03f005d0ac61a48831106e55cc1bb425781f20e943e584dd09c9095609c813b2305094e32e86550885092e073803f029a1eda124c1c30bfe010c1dc937132323c3cb654247829613da0f9c35d07c506fe03b98f882f30a94c6f9986811f1bf435d404b9c72091c124824b011e05e4129825702f2091c0f98477011e092c124825500960cac1898e3905620f2c3f981bf0a8a2ec46be894f186506fe71c804b0656095412382490496023c0f9847702f2095c15883cb109a1d5c37f854d0ece19344de87110ea21bf47b981bf06b2221c4dd8848837f1534c1083690eae1bfc3b3864d137a474c0df880106ba24fc6c597b5309d0f2e3ab86ff0a9a1d9c32689bd0dfa220442f83590a8a06fc248893f09a25454bbe85d486b32ec44fe8d7c856309243bf8179011e38e4531425782f2023c1248e3904ae1dfc5318179011e0924123824b1c720ac45dc8d79269636ca158c247049614bc12486fd03e6095c3bf817908ee023c025832b1c721bfc3ab81bd06b2217c158852709221d9c1ab84d10c9a26f450a892312b50d662b687110d0e06ba158c75102f2091c0f98477011e092412586fd04aa012c1958e390dfe217c24884d10e8e1c6c582980b0c7e26cc4dd425782f2091c0478249049638e4129c6a3178905e612381f308ee023c12486fd00960cac37f973f28ae19f4c90852102f237146dd95170ea6217427a88ad1a4626a4321936682f31bfca2b973f03e6023c124824704aa05e402583131c721a1c3bf8da3177613e41298b050e3650944d28dbc84a71c443a884770dfa602c0d741f3811e05e46d7899103e5094622788ca83e7023c0bc824b1c722edc12382491aee4d2c6d3408f8492091c125817900960c4c37f82a50562525c047866f0472095c2a281f31bf607544eb998702ce3e5a0f9c257048e092c2a286ff00960c4c0bc82490562525c0f9808f04a60d641288d2886b3092c0f9808f048e11dc3ab86ff00960cac12b85210ece19344de82390562525c12486fd062638e46a485d7066a24a47ac4251849607cc0478711048e11dc37f82570a421d9c32885450cde0ac4a4b82490dfa012c18985790a2e1b641288d2c84af1bfc025831302f2091c124824b0562525c0f9808f04a608e437e825708ee278c36c871b07e60d6469483cb1c110fce37f804b0626091c124824b03e6023c12b89e30e361b6423b81790562525c1298239054a1bf4c72835918ea30b41e5c5d91a91095e0bc82470492092c04782a504ae4d2cc728c6a86b31bfc2a687670ca2304a12bc6ff00960c4c0bc82470492092c158949703e6023c129832b0eae37e42a687670c9a19444de8dfb13ae251c0a897831215094e11c82a50a5e095c1ba89c70e0a1c6c6fe85d91339023e37f82b1292e09241528755048e092c37e817900960cac1898e39011e2f2c2a281bf17de11e412b982d0cee1c14a4241bf8dfe525c3ab854d30421d9c1b4864d07c626f4a07408f9c720f8c0f98711048e11dc37f82b1292e0924152875504961bf412a804b062638e42eb89d9109222dc46e880710ba2254cc381d106b2094c290852f179a023c30785e707e5023ec1086ff0ece194c3258e39292e24d412a817907961d1ca12948109e6023c3148f11037e1234c3a8bc6891b15dc4ea85d0811f24d44f3862f28aa15dcc2782250dce122404781cf004d0f2e36c871b28aa279a129c24704921bf41258755054a07cc388835900960c4c23b85d71092201ccc388b7112a) (ReplayFast.packedGroup 6 0x116c3ea8f470f7a56540908f9c979f4204841955e979b407c810955e97971c74a12992128ce192c3288445089256141c499b4852f0fa42c3841909de13b4b6c8499009606445e5829715312f2e49780cd0a4a463c5d1942d22be44442cf81b10faa1ec43de80bf000a04825e3ce170eee386214bc04b125e033420c87230932117c5de942d154a062c356918f1412457c888859f0d8e06c48e087d5052e1ec4b7190d8977b012c5d148ad92f61ddc4564a398e3a1b44308d30f099d0fa60c8817f0096184438e96d9032e0fa40448b110316057439d8021021e088c2678a5932fe557c3a6c6b120410fa602583e90d6228e45d143e9954a0fa2308c46928ce0f84ccf80f1019613b4abe96d9032e0644497874d048a062c308942d231e44442cf81b10fae4f44c4f90ac8e9b667c078819708d2519c276957d2db2062c308942d154a1d348c746118ac218425ccc60317311d362cf897b0eee1d325dcc0e7333d2ede2209419176b197432a844485bb0b744ce4b258b0e11022b1d89f051e29422b0cbb50ac22cc42b18b248ac315842b48b5a976b2d94593856f16a1001e0b690952112001c84e4a99aaf62a625d9c0d122592ec62d494ee97570f3cbeb843e97530efc39b84fa974f1b5c36a8b93962a4d524f8cb9313e265f24bdcc09051e320a4b9c97b12e6295a508d2d714224c1a5d1cb55173f1e14b904b5596ca1ddc5b143d1876e0f44bb74b2196422d542a385351c592d0e06780db22791d763ae892095732e7c55c8b250ae22d0a5cfcb4f16b615ac5984b95af8a2e542b7856d1c792e5672385711d352e4e4f882790cb610fa5c8c5e10bbe197432a8cb285872e44161918f02c245da161c2c302d245925c8d185058647325c7c13702624842446d191111a45e2308c0cd22a24b4c87e92e1251604dc3084b8d819e03548484b89a896081c15682d4970f5da44de4b0f9e5a3f8240cc819161e45940b39098947328e48c54b81962a5f3a5bfc6690cde0f8a5bed021203e09fa0f6c99703d92deeb1d958a96cf0bf41a34b61877e4c2a054c0a9015a3cd41984b37966e4a2a5afcb152d5d2d766e1831719fd2d565908e310a5e3922590cb21165e14b45924b53aaa206825a4caa5168f1ab4504ca0923252cee9479131084a49f2544c3bb151126c623c89b0901b19ac3368b1c819b20340664b39a67e667a56dc28315b52cde93c842522592cd68b5815f21412c8e16286b115410b168b9918b02be42a20e3c2c50456071a48cc9192411264605281b313220e5c8304b19b36a554250aca150d622a92209d1810d62462a1e8c4170cfa104c1e88366962f342c5994b158d02098c3324aa195424602589c3bf0e892c462ab818b15ad2c3e40c816302da425a406c0db10192c368f086b1236924a6340823f04f12216494888494b34b3452c80d122952b66890913f05be44d22a9c55315b12c0eb358f132fb12c06be88ad38d622b4a51dc6c9147649c252cca59259924fe358893e927305848e847f392721ab43f949198d5a487a27ec06700c613f23e5c9190d5a1f2a478c8f116ea1e1c5b14aff816209cc0454afd867e25d257dd01f15f31ab484242c983ae0b243a24aef84324eea56cc52515af2b6456b4aed84fe1934c90852515d7407c358906c95a72b4c8c54ad98d622b62574c3bb08e52b962ef99a714d12b76025855a95a72b4c8f04adba2721ab48a64ad98d564b5256bd2cd0d5a4c1256ac7851591206640c918e95a7058c8b94ad18c5201f2534d5f914d21ab480d4923a50a248a566cacd0a350b0e0b7816322d9079616181e4959b52d4ac64ac3822e5b1400d935515392aaebf892bc9553175c50d4aa7a302427c0b591aa9533105c1e783b706ce0d2c21f4a59a4364b6c957914b148f04cc53f4a43af1e2a7a33bc6770d93291c52c90eb02be48ea33bc6770d92290c0b8c16902e242ea523c16102de291a504ca0923d919de54c867702de05c48644677953219dc0b19238954b46048da816d213d29be53791929547299c8bd4aa1a2d2057c84f46c9a44649cc93886c9218d2a7e326865d08192a76326865d0829265e16b899705a52a6694092eb02d643e24ddc6e50dc626ea541c0ff320d29fe16f800690f300e443c4a7580f629d253cc07500e213ea319c3bf0c6629d603b84fa9347144c2ab499d933a268c9488217257d20668bb815f215917fe0a683068a3717fc40c851b22c929bebf291d094db05ac8544a6782be42c2531d9eb1e1667a47814a5982da058c85f4a55845e0392523c16b2181290e33b8a3ba196059491244b595b62d8c18c8b0084a712d41294a39a15205b48f04a3384be09b43324677a18e19dc93692230d9249c2516d5d10161287e8c991d102de47b250bc651298d26f64de9185213205c48c749bd937a05ac0b790ac937b47340b690a2925f24bc4de4a1594da115c2298b0c941f5904b04427187620e42130c26104e128260b690b0940f08e4b2b49fd8bae176477641c5838a07aa4fdc687337d27c6328985e93d704dc8de49e7a2fa460c15a918493cb47248de82b52335185e30b97eb1dd5278e5828dad274e372a4efc03d007600dc89949cf805a00a485248f391e6273a43cc03d10f127761cc839f242d26f68aa8133230518fe10482050c7d1abe35789bc933b268c4ce46af826204dc90286af2425)) (q (ReplayFast.packedGroup 6 0x23fc88382b1091d024625e89a5139e12e4277871d09da2ee401784190412063c08481371ebe02448d4418fa1ba438c158859f0fb206b40c98aa0821300f406a84e3235903f61fe84ed2afe12f425c84ef0932036c35691dd01fa042402d90b123aa44548f78349084a564cb7141098d5a036c4e7810921fe43cc849859f072e1094004940082131ab40849115084a47ba084c6ad01b6475440f818f10620a443da8a51222903f61fe83f708060f84276957f097213bc38e8bb9005e106410480fd026e3e048e28091885a1cfc6e38091021207343cd40fd939e063c07e90f2831f00f475540fda5f6167c3d5818f247d03ee0469328801b1c741648bc717a2040c0d48add07fa0f84276957f0e3a0b2429084d109322e4c14a800d01aa427a006d1b9000b04c401c89cf213e46b41d182c70f461f0c0928121000a003407e80fb05c50b1e1088217043a467c8ca82c723510b8e1d18f591eba00e43d0948d0f3a1eb441a80a730e20d8412291950df24dc4248919f10ba0b8c424429582620ff4276957f0e3a0b244e783e10932036c35690b123aa0a540d8859f17ae47ba14ac0390faa1f5c3ed87b10f7a4f440908005014e0a5414787a314a20e5c88a893f23b92f5e025970097270b248ac82c917252f4638e82c90f9506a638e82c903522f1e10f918088b31ab4867421f8d5a464a0d4c4ed02061c7416487cb2afe12640d480cb01aa036c066999f08e62f4485e841908660ff407c90df08b243720d4c1030e3a0b2427687cb2afe299c24c81a907c22f5a0d4c21f178e04c40d487d50fae1ef49e896c702412f5e574846901ce161c0d04bd3826206a2164c2c92a31299e5508bd717a61ab45334bd782be1ab48bd421f97a204c45eb821f21792f5e5c48bd38d5a430a5e8d0b50d5a42e25e3d15917271ab48b1493f88662ee248cc93f12312e26098821f81f2087c0904b7d81f258d25bdc28f17892d7e3568aa4960312049954aed978e1dfc3c28e2894d706247c14a438a8a357a50ad4bd171126a63a9988892a714ac4a9485390a626a20c0c0d50301025e04b8e3a91d304e4474458d845e16321afc20d06bd082e105954a937703a45bd425384a62ed247dc66111f5013e274804e90b31b6453544838e3a541a1ebc3d709050aa63a882a88f3f00ec3cf406f877601ba26fd44109bd20862c395d890371c7c7aa47f98e3e3d423a6c1d71e99154e76087771d7d105e3bf87771d010fa61f4877f10b10fa67ff8d70865f01f479a8936821f022c5c941038666043cc55832f082e051c0c581032f0a13fc1dd8ad682070fa420b951903ae0cbc08798ab0316051c08a871d0aa61d345768a430205154e0a3951901da0ca43f64417882e0cbcc5f4417866e105a20dc29719021ddc6414417821e105c580832f1745105e087871d09da0fa43fc83f92afa161c20b803f010e10dc2198199099e26ec36f8b5e882f13b41f4957d0b0e1fe4203960301da13bc197810f3156068425e976517962af4391818b0836154c3b38417251a1ab492f4767807a00dc8a345538d8e277c8c7841797465f44446859f23a647048ec83d5872e1902197c3e90eae21f41ea832f04fe1c74b6843d590fa1d5c1f4804b2da2105c0a584ff065a0eec1db94b526aa5454beb83d50cfa199220bc04b07d2105cb6f867d0ece1b2c36885532cc6161c1e7840d076e4c3cae14553877655f421984ff0b0e624a20bc04b2e82043c50a858710360682197c1472a320cbc3f643e9882e2df41f48147021e62ac41085250aa65e1438e8aed0e9b1d34837482187d2043cc55932f2a31105e5be83e9028e043cc558499082e0edcb0b84ff17a21c744104b7d87d2043c1dd8b7d2ea22ba423480e70b0e5a040d04bcb8cae19842244b7d821e0fa45e983bb028e62ac24c84ff0e3a2f2c410c723028e5a04a8c811503160acc07b8b7d04fe3e7c81a81330242086441082f697a70eec5e8c757028e13fc38e827f17975e3c54e4b0d87125eca54cc77b155928e623c872e87d328e40878a992e3a0fa45864a9990322e8a51cc3e900965d043e549138456073a14bc77f052d0fa60878a990b0e244c0c480c50332206457483e91745244e0878a99066e2f2a308c71d14721d1448986109797161c40c81a110362f2c5d14a999532668c234881928ce2e8a5e7d4a92de2133a54cc3bb0cc703c42384439a9fe1b2c3688439099d043e0c9810e87d32a6433e84330ece0f46365989a83bb5b44cd18a2c821f5b64087858326464d34ae2865108d20774aa896d132422c34d038ba30eee1dfcc588e8083bb043c99185832b8a11a49a68651090205640ee98bf0ece0f44365817b0296597426741dda69a198c32885832f4e120427684ef12d21c74c908f491ed60cc413c81dd266e01f2087c10f2da20fa4b8f8855317d206e2c38129097a52fc27f43e9821e0fa4ba096d12db223bcb4187cb077611cc33e881a942b668c3e543d1b3465d0456b99a307a2105cb6c8a15231616ac5e6c3f50ef65d621f4d8bf021f05fc08740c381a2030c8058298852f1e14648410f87d2161c5e596d9052e062c04495670b0e1c7427784ed093206440ae892f0042043ca268207179a2ed456b8a590e9a56525e6c10f01ee006404480ed2f9e4d6403e82450466082439d8bcd179e2f447ed8fdd2abd2f465a1859f0362) (q (ReplayFast.packedGroup 6 0x301c18a8dc292a303cc4a84b8b9cf62b663bd8e7694672b6492e912b24ce47e4523924e92a3254451994b52ad92e265848ae1062a2aba337c66b0cde2aba58ccecd19720c7c68a4b119e621d2a56ec0ed2aa101d603a947295b32b6406d80cf22752b6692e80d122552b3e1478c6895573a542698eb88a7b14f4ca78e9494ff2d9cc5f480b927664744058306946f28dcac04a67a9a61b6c99349e99d9a2b8a4d2c3b5075e0d524b0ce8d1c42543477546978d2e3bea4aec327171524fe18e8323159d24ae3bd8e2491ff16c483a48f38e221c4c6a248978bae1d5415297dd262d22463aa892a90d766d4ac24831b30a39c440fc4db09a63a4a2d3c5a725fd16462c887dc86032e3c43591fa85ff0c0417f47dd903e165c2cf92868b4f169c2d585a324fd16462c887dc903f4c242d8928a8fbb168c2d592888f570f8c4958b9a8f370be40ef45638ac62dda158c1d709020ac2046d6af016a5df404684448dff50b4b8f888c83bf0ab40ef46718ef62d5a178cdc51a02357477082f11905184630891908213167c0844423a2c2444c21191c28c2345e40af90ae8ae763cc5db456396822c2c9c88af489cb02941f583e51e39138ec4b8cfe89733b3c25bc77b1da512560a3989c85e30bc4172448f8cba3cac9944459807e0114220443788f2632a216cea90ce22cac46842ff85fe01f2211ca7f234d100e98e950e87f74f84a0a93cb11c61b0445d950e87ef00d45654387854627a21c1c2ef05931dfc5e642c78706009a0e6c1cd0f0a1dfc73241cd9ca61ddc72841098b364a02081c6ff09fd001619a8004801b012c27f400589320014081978f070e29a41dd957f0dae0b2408494ff0096178c19581eb058e0fdc0e6800c87ef0eecb81400d8022177c3118a63001a3efc5c48fa2858f0eecae04109820600141c38a69058e0fdcc5f83bb0dae1b8c36784ef0e8a156cb808303099e042430a43f78bc6178402083f685930b24b434387820600142ef862b2c02178c2f0804b070e0fde7a58556870f040c00285df069218aa1acc95d1add001619b80048693012c04842c782060246048855a85632244a7241cd832e07345e691810b3e46da14ac3f5320a37b213ed31f0aa902a6598877b1659001600280a92e810796994931f07be03220e6d8bf065a07165e687870efe258464740a9815206440e640c186920e5c1bc40a9800a1cec38e8103039a09f406080a90aaa156cbda8759090214543b2826316325d2426740c18b060302054c27d02060734bb180050e825b6439d871d093202a40608481099e126c0e240a9820609f4002873b09de0efc0f280a8818302242ab95670eae6512054c3fb08161c74025855701821d6444b8969052a01f4317838701510a5603986290d36043a0f2c1cd0562040c13e9763110a0fec20483e1011200143a096d9125e1cec38e83bf0a42126420c94e1164a111425886570dd2557cab381e50f36012c2808493039618bc4c6820907d2106c14a82c715560b8e2cf81b10fba15ca163d2092416481c2cd839f2fa50a563588ad90506468a13ec103039a001439d871d077e0a5413e85550ab611a43ac84810b0605640ad8515112e1d942678bcf058d09f60e68197020600140e6829503260ff41fb84032db21cec3a082e30e3a1c8c24c804b0aae03043ac815902b6225c1638b99083609f41ac91f5092e49221acc4e5222e0a0c8f942e3839a040c002829503260ff41fb840307c21d04b6c873b0626033449781510e3a1c8c24c804b0aae03043ac815902b6225c15082c717320b8c8ac91a9092e467a171ca530d520b8c27c8359084606c42cf82970506469a211c7d50fae1ec49e8856286b3442424b910485c71254171916122b6455c880893305061f543d88a5085c742dc8598f052116167c1418c5308b630e42118a06858f10c44c4879a852b040c56e8103039a001439d871d052a160cb8088ef0eae1d94c1396b52b1d0a560028741039a5b6427783bf09320a5415880f50d8e07160e29180852b040c00283bf09de1d040e696d9052a1cec15880f50d8e2634479892f0e3a1c8c025855701821d642408eff041218a4308838d13660acc16386b10b6606c43ec87db103a5c3417b92b4858f46f417b881d0fb224cc8f142b18326073214ac3cf0c22563c5d042918d620b120e6c10315ba040c55d81cc83cb08ac13781e484c320f41bc41cd8096155a0e2c7230d6247dc932818f892e4932084c45f12e601f2006c6ad1542283a002c00d020604241dd96872afe148426884992da2668cb8184ff08e605041f083fd0b0e063c0668bc7000a2f342cf91ee800b1ab40029158831f0034084810307765c0cb43957f035a064c0c741ad84021e1c0d4c77f16ed063e5338bc6821304242c184b716221d5c13f87ca821328440068109066e248a084c59f179903f6a8c87ca8183133c2408556801b0cdc00640919576155a006c71d09da040c24c800d096612e425e809115ba0b24491957f07c2100c1fb83fd01fa460422c86ad24fa49dc8988b3b103e20fc41893d10f6a627c14780c081fb248c5dc84370832087c7e4926324b2495c2168349103e20fc41a9871248e0d6413081c48123040c56e810317a2003438e82c901fa46e4081871d0592003425c84bd09da2f44abf83e101fa46bc1fe89a508060fdc048909f235a) (ReplayFast.packedGroup 6 0x1bf411d89e092bf309c633847732e117ae38887510bbe2bb40eb87771a4234e42b8987511be237446d940710e60c246a887590ef635b438d82fd29b61d1413f8d3f1ac6257c30784770bae1be42f5867711712d760eb94db29262d9c2798f1295db1c443bb8d211a7230bc650857115d92ce646484f5119e1d3c23f853530252cd623f81550ad6216c1844b278ef634446468aed862e100a56bc77b1cc129fe3bd8dd4948f1e047314a35aa761c64c8b88a3146a36446cf8db90a5e11ba51ad53b0e320a9c28787731cf22714763442d935e14d431b8e331d1231a42eb842c935f26bc73d413d9aa634ec6b28535027a65da4e2c6f9290d24e637a86f31b3101a649c8069133b012c100493980d22d52498c5550ed923ce1e6939927c90a260fa828880d32edc03448af88fe1914457485b854a1bc4322c7550c890c260aa8c04821b11fcc94406980d23714773831f126101a61848687317e01a43bb8ea51ab6216c640810d12724e5425a815129b6534c76f86d91d4664f2086c23b1ab623ccc5f8829104e4f2c3ff88991012238ccc987731dbe1574a6d810d19fe0bac4f78e8092733204ca38d5a92632e846ae48d3b36a18bc77f83bd0881043625a973b07d20434773885b15ae054405d410d8eee19ac7538d011db63a0cd0387190bae0432456cf4b1d1502ee05d851880d301a426646af966a460a33bc2a1126113868bd81612325103691e893924e901a60258b55009601a475384d11d06681c7738dc508ee1bd427198bd119d097638c82a7117104f63cb88d31d5101a6025806904ba157409e8b5d09c104f62ab80690b1219dc09e88ad079e1a0420686ae915b062c2ab933f0cee04f445686af85860ca4357440dae264cfc476975f08190976034855d04ba012c3bb8dc300961ddc7528711180e106ca8788db32660fa212ec04b04ba0f4c034858516721d6433b813d0d02267417e832914fe25d41348a6511da099c208499d809601a42ae84b500961ddc7528dc319fe1c4420d8403880622ca12ec0690b0a1a1c3ac933f0cee157409e804b0ab64f0c12e80b7103209fc382871b0ee61ddc0e68aed11be50e46e197f5180d097633b804b0ab62e4c99f813d04ba22b60a39519022a0ca400d80b114750976025855b0cee04f4161832904b9138e18f866b0dea1d7a270c4e30e2213841844677832e01a22a9c1f52349138e3bb8ea489c3154c999841a86131ddc6e142d3aa1e4c749894223adb2297a0e5c6e30dae291a086c477143502ce0e5822280d3012c09e806906720cd44ba933f2e260a7c086825d16aa5c4c99f82692d0223b40a381152ebe216427b8ee300360abc05d89c505aa14645d580b30ced09a6270851a84bb12d4271410da67e5c4c14f97ef066a0ce402584d102a22d5418496d917ba4c9c16983bf0dc20434156826704d20974a0d8f29115a2c9c51a48ad87d20b4c13389bd15ae14845cb4309896a0c2207ec77701f901a6025813d00d20efc3a08347062613dc0a08147133a0684271832916aa5abc4568aa089c70fa45d08ea51dce3a0423b84e2933b0c4c025815117b50c26184899d03152f6e1f48ad717431ddcd038b9695af3a947738dc31d023b6438c8751298a0a9c23b85d70df24d124cec3090a422e4cd0383d30a2e11d4271c3e90eee1c4c6e184e319fe209c4488ed88d5f2d545d0866b0aa6106c3bb853501fb371401a8d0080d304f4268806901fa1abc5b395188d5f012c35793270dce2b5a357c4b516aa0b0c290830880d3064c034813d01fa0d1c0a68303267e13dc77194be81fb012c03484d106260ccc5ec86af0612075c19487450e3603f2357c521087a062a184c3e9172e3a946e18e8109c633fc37e8477317a209a07ec41b07d203f46e18edf0612301a07ec41b07d21ddc6e28ee112f6246a034cb3900d2051c3e5406980d20bf407e4069809604f45f18069321a2d54305ca2b1246057c3f9406997c6012c391813d032622141a3831300d20cc415981d70e8a1c6c31f8a11124650ac5ed86af03621f6440e82f708360fa43bb82e51dc101a61a3888500960ca4961892f00d21c6c99f971309ee3b8c1ca83b710f2182ca25952f133a1e843ec81b1124501a60348a10964f2c9ca15831f17b52f8e54187ca97b736945ed8dc497af175c37c8d60972f1ddc7538bd71d051b5636686d50e892b5e05d8b96948f1b947959884827b0cec19e84cd027a012c0bf818d048e0efc56b40d181a2291a330c65514421122034c0692855195e32b866108892f760eb82d70db61d125edc5711b1101a620d877707d2371477080691a012b5eb8e8bd901762b5a5ecc6d10db21d1257fcec102aa3712205c40b15fe02da205c40b021d2f5e31b8dc497a31d64328865907a65f825e7c5b3229125f6a5b991284b70ecc12d86c68d4702941ab86a288e301e403884708b37166c4be8bce8b3725f4944859b24fd0ee61dc86c6979f16b42cb9282978f16b48fb4bbb8b66490a5dcc5e30bc23d2c9e14b27964e2d925a2ca8303412c9e5a28571164d2ede0258bcc9743216c7734b9785862d525aecb5d064e0c7c5dd4b5d980e0c6c6e144b5896a2d7425a831f064a32ba42dcebf1d4a370c6ad815510b5059e863816724452e4eb948e17314a3a025c7ccff0eee3402191cb93171e0c8c9f94b9399fe32bc18e8b96971f)))) (q (q (ReplayFast.packedGroup 6 0x2f143c08dd7027e0ca417e8b6716ba0a6c14e8b051e22546c411413f88ee348c38c874f1972214c4ec8dcc827b0c7c459831f04ce04f44d78535027e31a437a83c709c504fe3358535054e0c7c09f413d837a0784a58813c83c31c64153826918d211dc0f085d7190d09a62a482a7063e19ac09fc23b278e18dc3798e88821704fc0854267863e30c46a0854709c6232413389cb1aa5099e0de8267296234d2133c7591a82151c27188c9267223443fa823b063e06f417798ff175e1e046b78267061a328c0a8832905fa544c5b382690db209fcb9d44558e0e1c446d5445188ee0b82214c77b1d890fee2eb88f287271b0c35e86c50c8a14321c8c77b1a210e1e1ae87a710c62982170c755054a1bf4a9c42d38ef63232144d4c5185d09c613c8330847b389c6fb93911a69072e7318e33272234ea0b7c2a531a104f66fb98eb1a6902f662d808f8ef6315a018c0bd127202f401880690eee38fca1b808f1d3a36b4c9188731d39023e21685790eb23acc6d68a2f1c7e1d4473781bd1a9604f4cba854b1e8617ac23a86d90dc6173c23383bb04fe3c444b2879b17b233ac307808f18dd04f6700866d1c020f14637823b051102f6018813d02de3be47328a8d1bb202f476981cb0d2d02f61b9868f0e2a176423f856b079a0c2443b887510ae22644338429084e115445f84a9095a1a94228861b2eee2cac4d487b5047a02f20e5c13d02de00c43ac8dd91df235c40e58e9505de0c4c18b8d1514ca074477988e71921072e6ec8e65039620a438641cb9132374477940519d2a34541c38051092105be018813d13f605bc6c98b05039636ec13899c683970dcc38a85d90cd61d3c0e5427182de2c1438a85d91b2619ac17787591b421bd42a384771a46286c65c82fd04e21d7c1898a651b9a31040e8969484e311dc1b9871511a2233c44c886730f622fc9cd82e10c1e517c25541cb8a6a072a0f0c74f0dea151ca6584e2839715accbb88f32e8621da0b7c16f039607842a384e311a2233c44c987b1ba20a9c6b241e19a823a2418f8dd1112a209448f41cb9ad663ac747416f863e19ac72f8d3b1c660a9c37a854730f617ba09ec777006201a40b78a7f00d200c43bb816f13f604f44518ad703960dcc3bd83911d9d04f603480310eee05bc56b81cb06e615c40de877b027a07846b641cb8ef63bd20b7c16f1b222c146908ea3187d05be4fd871102de228c0e5831704e20b4c1b9839305fa61d4a30847f1aa23a8c63c439399ea4f8428742d39d960c243cb88e130e909c6724815518b234e415382d28397228c0e5827106e607846a88391879a0c2443b8857113256a2138c7111d964ccc64441cb8e2239249998c5882df09c42b881cb06e60e440de813d8af204f493d816f02c205ac97e924121ea476c0ac97632d4a174a1c8c1cb03c20dcc2b88579037a04f49738d3f08ee0e4419882fd28c21b021c8d2e706520fec61741e186e615c4388987511be236cba18825272d072e2bc875914e635a4c3a88df11b6501c41295bd18220e4418983171a1a28540eb81e103963d0c53281d112c10e464129947191109c672e81bd1a722784189831719a22d9c62c828b047627fc72b413d84e20e4c5c183911caa26942e9403180d204f433b895f1b5e3a7c0aa8e41079a3ae418f866b006239c24afc7771d3a228c71f86931b5a352c389877310e7236c43998631cdd19de33b89399d7236bc18f88b39ce2151c27188c926723534ca38c708cef1ddc6d68d4b0ef63ad45178e3f0af206f4637867732ea152c2f585cf08ca119c78889650e5f18a45ec46779c021dec75a82a7145e63945fa86771052651c189831716ba33aa33bc3c5327e3ab2216c77b1d6905a63bd8dfe827b01a40b4813d1ae239946ec8c910e320a9c216869703ae1d5454981bd0e360bf4a6d874509a213cc74a860f0c523bcc23b85d70cd21be44538995165638a47698f3b0bd510b60b4813d1bb232443aa8d71054e345476688b3104e34546b887191d2a11dc4ec8ef2861315ac184413d82d206f409e8d9313b610b40eb87811bae1c6c17e94db0e8a13442798da10c1e18a46e689390a8e11dc3978d851e7617ac6dd83cd0ad610da2f5c579295d10b63358d230e3232e46d0854708ee2aa46e6413d82d204f4c7582a70e320c7c3a78c691c6610b47448a530476651c2eb86f31052209c4f988b91bee11d4cba43c7854e1c6418f88c916724ce4ca38c7a827b0c7c618866b04ce328c0eb87811ade1c6c17e87451a8204f46b2860f0dea151ccf0857928a6620c69a42678cd608ec1e38da882d3177c3a887110bd61ddc0b48d9130ea237c46e940704ce075c3bd8dd50e360bf4a6d87451b3e28d46e5860f08ee1d642eb86690df209fc45c867712c5099e6c8987511b61c443a88cb71b3e11dc7358dca82d31c443bd82a70a1e257c1338e61191a3b3c2b898750af20b4c46f88db02a2213c41295c9328e38940b48165078a19b49d4426783ae1d440de85df0e360bf4a6d8745146a18a43ac857904fe27141898b6714ca265c1338b5d14be15c450049c593c261d446d88252b7a651c4e249e19c62316472b84770476175c37c8d48938b2e144b8832916b9257e15387110ea2257c18b8cdf19a2341c23b89c530e9257e388875113c261d446d8825328e61e44af49e199a238c462c8e5708ee) (ReplayFast.packedGroup 6 0x3d9424f8a831f2105de230846304ea27549ba82fb07220c5c7b282e0813f0a9c23b87190a8a0c4c1949947072220a441388910dfa0b84427885f1012149c15c8491057a190c2ee83a105da04ec0ec83f10fc2027c3ce4107837a1d6456e967b2dbe102c4a8801b034263a41a340c78faa24ca035c051027a01ac25c869702aa0b4cc7a86950a5e2efc216406b80a201a4018813d037a031c39087590afe52c42e98b9114f218cc13f806b0f960cd430b8a6e80d75b7caa8806a818f15fc34c95cf08b20f642ef843f018a0dfc04d96df070a031c14280210ba65a940c9851b058a1ac419a8aa08137152cae48f3f2e3e103a028c069006204f42bf80510136118c22e81071c1a156413382a705fe05dc11d93e303ea526c2e484f3037607a408a80210036081c915925102be02c486c41e98586206418996df2f5a331a0ddd9672aa6081c8d2410780d206f409e80690062026c230845d08961c8c02880030afe05d42e7852105321d2cb9d860f3276041ca0d8346820f05443aa831303d23244637896f189a319c6178c89286650dc08384770cda0a9c41488272796533444c888b11c61bf445886b30ee6309c1b884a7065206ec5c286411dad07a6189815104760c3441487f511320a2419482a1104607a2150cd3331fe2eb2144c15104760c34413880910be20a4445889927c2590c15088231d663be45388e211d1a343438c84770d0e0b84cc389ef07960a24b268f6f042a04ecc6742a19ad234fc6a58ca10bb24f8c228429985d60aec17e8971136e29cc4cd831705c90a26710866d0d6505d622e85c309e662b421e955315ba26f40ba833317b105d62e198ad09e6554c22e8add137a056c2bf97a708c2118c36382891ece0cbc0ba823f06610a264b889b7143229cc4fa85450aa505d623184f308c21b1c2e1843d0dce15fc7b389131e65026e0348031027a026c0de80510afe1744290826702ea0bfa0bbceb31df2143c76541758afe17442ac85d309e22e442908e6708b205d40bb89651e2201ac0638289045e183c1a38313328e20a444c88231d663be4a6e8eca85131b5414481e12d5e182c113833514c90a2608d87cb066a3c4cae5851a80d701ac2204177818a5ecc035c06b034105d62bf85d311de30ec0c99838813701a40de809a820f2614144409b80620f643ac80690afe116409e80511cce52c42e98b9109e2026c18181070c1e1cdc39d976f045e08ac13f8347062605d40f0879b126e0a843738f37115a05440c983552b9e0db4341829927c650dc77c41758afe0e3c19887012dbe27c2083c073060615fc2e984f12962399c0288bd93276554caa8810703ae1d1436d890b0f95041e083955302a2064c9f084590eaa110461d80252872081c0bb834714be0a2c78984ab061620a441387f50ffe226425684a5096e1ad40ba44b7b01612dc45c4177866a1f2a04dc069006215fc2e984f129621d6422c813d00a23c4406297b32b9e196c0bb862f013512de3b88ef885330c2c41487f5113217dc64481e99c4263fc608417785fa1ce439f838e813701a4018813d0afe174c27884591e2203149b780512f6601ac0d081510ba230ec01196a5040a263400f8e670a421c8c0018755125e05dc3a286db0e0a026c993834727c20a2c14e8b030956297c1858829104e1fd43ff8899095a12940bac7ab04725fec6268d331236388204dc0c501960c4c19a863f3282026c05a824503c24f84185882b0fa205d40d887d90fb61e8440189470d620a6456d92b282ef01a4018813d00a215fc2e984f108b23c44062977328725ecc03581a102a230ec01196a5040a009400f8e670eaa1bac0eb93e103d205dc1a396991606297c255830b1052209c3ff8899095a1294c0588b911763be2256cc6f1a963acc11d9992894b129423b920118ce34fc0fa8e8c89570c5c18d8b9a82ef01a4018857f027a075c9f085d10ba60144bd9806b018a06840a8852106260cd418599411056026c3e8817688671a641bf86270c0d04fe0eb813e850b3d2c46140518d321c6cc30857f037a12a41b3846308ba11844b28e0d0ab2099c2e782ff1e6613cc31496c10c0e1d140f781fd08661bac0eb937b32260c4cca3882710be20241428eb92a4e0142142d94710521ffc11d85590d2a1c4c1428cc7023a0684aa88b4686cf15fc0de86990e3661842ef85d10ba6156427883cf14b6518c4b28f11070a18a41b396c10e8a07f436681d732260cc458a894a89531a6438d98610952118c23089650956536c3a5973b0c5264ec03e96430322053a255c6990e3661842e18f330e5e10f2254c3d9037a1a6438d98610afe11142e9843f018a3c44278838512ca18a45ec96c103fa22b21e3c77b1d9d09a6134831185a63242134c269047612dc3bd8eb91ae20c44415879702aa35640868e2885ff0a9c6488c6f0a1e31e2133cd4b1ae230bc1338d5084d33ad477d8c8d00663b3c133c1551ded04fe17f8746827b1ddc03480310afe06f409e8daf13b6368409f845d04ce0c9c1928bc519721e042e98dd709e613c40f0426788ba11dc2a386f50cd61d7c467885f0ba6134424841e186523c4c5b3413f93b606f42bf813f06260c9c1928bc519721e046eb8b6716ba0bf414d829d1e221d2c2e983bd283504fe6d086f50cd6151c3af88d111321fd44678d8513b6348c0de8c4131fe)) (q (ReplayFast.packedGroup 6 0x36742858d80811b01ac018808d00d1043611c97fb0fe213d499c88c4813f0f244df831b00a1023604f857f037a51c4025808d021a05bc1449391047a2ebc0b4c52f02d108f6025823c851314bc60b81691c4d05be297847900960554c5a816f062e0a940ba872d0e161c9439386b882eb389cc938c8e82df332468997d51a110436297857f037a51c40aa8687021a2efc297804b02de4e445d281691a4d05be2978bf302d237fa086c68700960554a8086eb0ef604346ff980718d904362978155177d027e046857f037a51c402581550a021d540b7809f1bee553c5f6810d07920c6c11c80a110ee002c31e8a3e813f15fc0de9471316a31a46708df704761a2c18b866d013d05be02581550d0e1dec0b781750ada39b20bac57f037a51c402581752f6237cc5f580b71e4626fa0b7c04b10aa14845df954e820f4d2c764408d811a012c0b781071292350c74d410782de012c04e810682df012c046847702de2524c5a82510852175c37c877b17fa353c18d8d6084a33b449c88d5282df012c0ba857f037a51c404e816f10aa173c05b8a752a3253ec1288a091da21874764416f811a0274290816e84a315fc0de947100961dec6798e0b17fa0a94c728c7682df012c3aa82511da233dc76485d702dd094623b87110ef633cc63b8ec5062e175c170417594f24f0204ec57f037a51c4025854d264262b4c9788550b9e1b64b2197b50139041e0ba8e9e811b02340258949171502360258b8b0afe15341ec9321315a6424c9798ef0db2590c325867f011a06f42e7809da92a282419a8b5e80d701ac0188069009602746c98dd71b5e368437784d7020e36ec1e6856b0a5e10da04ec069006201ac0258289053209442a884550ea215b423f877b292e656c4528d8f1b3a27344e486eb196a0c4c6e483cd0a5e230442a85d710ee21d45e084371172501c3fa880903aa136426a82a311aa0afc04e8621270d094612882998ef636aa128c56d0ef6363c6ce8d8104a214bc33f832d05523722144c06b00d200c4025877b020e36da128cdab1b0209445e042758ef636da035c03100d601a2128c47f04a109a63bd8bde83d315140f497fa82ef0f34005409b99c23a4c73d8e33062e026a0bac77b1d3505a618d8374811f391c717983d1bc901ae529810700d65cfc047816918e2323c63d8c690e161cb4cad8c2882d35cfc13481552e7e19f4a789497114a1bac18981690a5e1dec6368c250e220a94457416998a23194bde8c5d166a3072047c08f02d215440ba973f0cfa05dc297815504761d5442a94f116fe099c13a8d0919da0fec669427582aa08ec152872d31761af4385882913a23902133cc171de2275c689417784761d547198e71079a0c2443b8c7f1d1105d6b9f85510cfa3b4442a94f11ec22154a788bff19ee23ac764408fae7e023c0ba81550a5e05a41334175ae7e154433e885529e21dec74d8e4717fa6044679408fae7e5ef456c808f02d30c4c452408f8ef62e54999406b820e012c035808f18b631c46278c8f18f631a42b59499190d023e0ba816902ee09a4c168877109e023c2278d2f0ef63212134c77b18ed05de3bd8c6482d31dec625406b94a608ec0b4806b047a19b418d83170eaa650c2998177305a293c1f198b51a1105de7198e7107f63a22035c23b0eaa08f4336806b02ee15147258e9f1da20e1c76441e9a75e2002035ce331cf60f140aa806a82d3294c0f48317063605a4336831b062e08ec134827502aa601c35b8a0284eb151433686bf078a113c13a877b30ea3a6a13ac8df11b6213cc9c882507e21b140b2931284d309a40aa83c90a665e7477b85d71cd109a666b98b517c905a613497c902aa14bc77b816884d332f4c5a8bc884cf1dec13341e9847607a4336826915b21afc3bd8b951d3617e4388987508ee1adc362989484d305541e4853300a25e720f4c1bb03d205543bd852f04cf08ec77b87f71c7907a63bd8e0a83771dec6f9409f9cf6027c744417782aa250a0bac1750a66151462f4175988a14bc621413d8bae52aa083c5790a9a06f4025990a813f175c324409b8e162cd2035c5330c92014635b8392806304f402880690062376461f806b1b5a026c6cf8a7f160a11740de8dad08ee1c443a8857f1cce34842e981f502ed026e22e83cf1b3e1a5438889d30afe177c34c8a5b28c60db41bf809b1b720d9c2b68dd508f6522a035cdd914fe36b46ec8c3f1b3e027c5828d83037a11dc34a87110ea2274c69081f500d636e40dd846308c205d44b2874b0c1e22f4af38106837736b46cf857f1a42027c58281f5037a11dc38887510ba6399c0bbc4f113c6041e2ec89d3112a226ccb88799196e227c0f08bc2813f367c6c18dad0d2a01ac6dc84a914fd01ae388850680a301a4018813d00a201ac22e82690eb2117434b892b0cda63d4169844b0afe06f408398ad087a2b7436c86e30ef6173c75a8a8114fa35b413f82a7137a639404f8c14820f06f434b82d304761174495866d31ea112c2bf85c311961dec75a8a8114fa35b438c8477054e639460a809f0376041c77a81e902ee0d1c14589ff1ddd07a60de8add2cf65b7c79b801b03422d14c7482d6820f06f41ec875931ea0b4c22e84630afe177c34c810702ee0d1c14d99192b3e0b54484860d1e6e0ab41c2815b050906ee23b82d307222c9c18b82e1208e) (q (ReplayFast.packedGroup 6 0x24bc18483810b3e108a184ca330b2e0c22254c4e92869129e0029434894b46048c1917f220603448aa4489a222457c14c91a501a22a9223fc091058511f67058ec51b6e2ff44508cf288f713fc2634459a5724adc91691370d3e4ad222ac5cf0b222f32228cb370185110e2cf8597231910fe2cd8bcc85572a8c398849709f2057c8a942858556063c2d985b108162f3c21f828487f70fec7e4418f855628cc2d68733031e2f1a21fc0d1243110f64d184c8834b03ac0d24437805a00ac95241a5834a5f82219c11b023201c4b7f442da31e04dc8e044298e3a049a1adc35b2469103e8dd97df2305102e870922f02be496a1fdcf871e5e3f340688fc4879f2aecca843ab8e3a160cc558481032213221c9d3430a350e1e12a809b093208fc8e583a9230a2e342cc93d6870346dc2cc91b286fb0df41c0869a86ff4d0cb2181a085d30ba48bf437584c609cc33242c788b20b1c22042d791de12c416b838c86e7131c0228f2486e310c4332436f8d961b4426243678d961b44264435ba3e2448c91880d12455030e89680c324a105c61ad8b431765059e51d86c902e2059a1adc45b231d0d560d887d927ae453c3d0432fa3b2058c8b84321a25a49448fd926901a2497a185d28d16762c82184d1fd24c249ac92980d1225d000601480010242425212dc25b0c06250217fc24d03b10bee855815f22e90ba684e815f22cd0b4e0b091c884ab1eec12a82d2850b48a40af90d6847f0a1411f82fa85cb114c0e5c1cb1b250b5e2ef8abe812b081c38f860501290b4e933813723190b1627784ed00f90afe3138ad083ff07fcbbc869a856b3c5c7e842598e3e1a6a0b5c9e702d6428415a909a848f29b48c5424182724f5a0fbc5fd0d3505868c5816122e50756270840c812b177c04a955f328a206c04b8988824f046c08c9519024d069ea648ee2834b03ac0fb958c82f30fe45c0410983aa19d412c409d8a5214ec73d409b813a1e1c04d810900961dfc75b409d813a01aa04dc031048e0424025809b0efe344a04dc109009605e4018809d034e026c3bf82d30349026e2c58589009613342b284db0e1641ec3be81a5054a090404d41a78212012c018858b099a05e42b2809d048e114c3bf881f1d26375c29d8981062e218442f884f110616d40d182bf0a9e069c17442bf8096162c2348e2724de20041968c16848f1e1c018424189a641dc33c41a7ac860464244932a82f30274084803100961dfc3e9410982f2091c0848d1482f30bfc084803102f209020d2cda11b76134c4d04179813a091c732803108a615946ec8b190e46162cd038e95155611dc37e898102f22184432885f101e220c4f785b5042a069c0d28ef31d2a11dc2298a91151a175c15f8719270e0dbc1ad861f0755091e3c28030813b027412380310efe0b1215ec31b05790b164a28030857b08e4050867b1199091e04e8031048e1dfc3c38eb6848f00c43bf809d058a0af419082d700621e1c7688529048d0af616b80310efe0b945ff8c17178a14a415e42d785fe00c43bf858532121e1c16b42ff8c1200c217dc31f12b9091e7688dd7048e305a176cacf17d90ba6749853b23cd0b967b0896a85af389c7498c1726963bc2162c0310efe0b1404e80310b1662fc3e788550a9e251415c878705a73b4474989f7273a2602162c09d00621dfc018858b317e540436888550aaa544cb2184cd065a20c44a287871bae0c5c8e542bd88fe157c0aa870b10b6142215cc7871bad030e14180c2850b08fc2558cb6847f0c8418b83251785027604e81098efe00c204ec23f009600c4084824100960ae415e809d197234541628b9c813b012c15e809d05721e1414242c5b31e05543cb961a850b376460c8247854a08e40aa830f105a586a04ec09d33c60c945ce4109847e00c4025810904831e1475c41098096161453b83310062042412382410d3210cc38d986114b625940bf858b068e204c0df84f71621091e018858b00961614084833107b21d64177851f315a1b4436c985304821b6434c843330c2296c4b28acd0db21b4412386390c521d22084c04b050a00c42c5804b31e21a64219871b30c2042211fc04b00621f3c018823f1632214c3c282b91bb23b4c0aa8dd914263b4a11fc23f0f9e00c211fc23f050b0904018423f847e1a64219871b30c20b14084c5850062162c29e855b2c8611f414287dd267e2ba4aa8810928590a1636881b9048e24f211fc58507b200c42c598f10a3e1b64243823f048327f43c28e951df211dc38a82be847f1a042c283d90eb21a6455e9861048208fc14242c58d02056c0ac858507b21d6434c8abd047e3d9c7a58513070a110c1fe843e857f376468a8e950eaa0a9437e88aa857b1e1476942b98a8214a476942a99cb2334c6f38be1269638ca150d1832382058c8b54299a382460c0b690a0820f2ffc67b8e0f020e39ea0d7c1f50d1a17641518711035e22dcb648811094e0ba2144c3730f4906be34a82a3299a06ba0b7d7530e95027668a83211831023668986f71df500c6046806b006201a4144816f013a36ba0b7c031011a05bc0258298851315fc0de9470813b361404e8dbb1b4214bc23f804b1bae135cc488dcc82df01a4018806b011a15fc0de9471013a012c3bd816f1b6d02764a4809c847b1d446c08bc1196a36dc6e48c3d07921a1cbd0416f9bae) (ReplayFast.packedGroup 6 0xdc093871f2a32131c21a85d2806f4d0c0d0809b09560c4ca8c84c709921c7c21a859b006d01d60018347065a10cc025809b0afa161c0cb80752a32022c5e685b30b6243dc0af8bba8117022c04d80032a3215f42c38075032e067c1a3832d08664d0c02584990132029c055c3f50ef625ea053c18f04b6248a04cc40b24ba48848fa85ad04ad022e04d80032a3215f42c38075032e067c1a3832d086612ac9a1804b062612642ca808b050a00da045c205040e01dc3e0407588e2046a01bc3f50ef60bc2001c3470136126419881110116162c0018191032612a4b21892f0132033403a844b0156131c2e78001006e06c43ea87d70f624f440568279098e12a412d858b03621f5c9e882450932108c27c80c307c22ad405399670c5601fc38f83728187131c1d784990ab2140424082e30992106438f894108d902b62908245093209e435086a90d5a47a47bf90b1222a3dec9fe8a51313e5b8c140933c806f026c24c808b0b16000c0c88193022212a4b2180990156131c000821f04b61292000c0cd125e46040d891070faa1f6401b87bd000245648d991a9024a5d2c16f91b904b6467a055c0750132026c088808b0006590c0c884a9032612642e18279154a1ab450480ab091212940b684f881570894b8240758006064c04c80cd0322026c088808b2c8624bc254858b068e0cc41228499015609e43e5825b00ea06c43ea87db0f621ef440180ad236e441c8d8894f09f102ae045809b0222174c27380030326026407a95bf019a0644b21892f0952162c1a38331048a126446587cb00fa1b1c104822b138e01d40d887d50fb61ec43de8803015602b635880c3024a46f416f91a2815746dc88391b10226253c85340998006064404d81110116590c49784a90326162c1a3833109320224131826f04e60264bb18add01da173c55a845d07f2119427588ef2aca004c07b84850156133c30a838d015a1ab406780db03621f543de812122c607dc7a78178819f18541fc80cf04b607dc1fd8178819f08cc7f19372815b24bc04d8499230202b40d880cf220d02b63ea87bd02424562055c71f095902661a383310006064404d81110116590c49784a90326162c12284992b7e174c2e8888500ea06c43ea87db0f7a200c04c87cb33ee096c0568ab50156559435880f70242030e890835f240502b6044855901621d6428a89410bfa0dd2055c499156a102405695651dc603dc1048121223648241a092068133022c2c58003032622140c8809b0222590c4978347066209bc03a81b10faa1ef43ec85d309ce1744adf80890952126443c8701119602accb385592aca3c6c04c80f7099e1ab435881210e3e18ac90f40ab8eb21204247851506ea096426740998a42126455a8409015a124cab2801301ee082409087a113ba482203ac0032c86104a001c08b0b1604441a38331048a026c24c80030e461c74274842907e612a4b9d84c50e96173c12a8199261e126c07d82e9019a2a84106807508b60a0c88793fd221901d64e79103231a1e7c1d091868007022c055934303ca000c40c8aa10b860a42001c09b068e0cc4088808b01564d0c0cc827903ca139c09595d7096604a408e80410b16091413780750b8603b4c5597d1111a0a843568219013238342fd80b1085a1d9c8f68171083262e400f807f0d8e0a4c061869906ca0cbc49980030faa4fd43d88397017e443204cc21901da01f4446858b048a117404c84012a5e17b401382ab065e036c4998137007a1f543ec845b27ea1ec440e839705ee0bd41518817221a109416881fd1cb50b462128283164254cc91542ab911a0c2c363845122062c84212918880eb026c088808b01564d0c2e887cb33ee0aac2ac932900ea2f42155c1110116174429080ab2686026c1a3833103321f2c442826f03ca139c09595d7025201042c5824509321024056849300fa1b1c10489df08260aac35891bd23ae27ac8d18641072e116c14191428557116409b81b10fb646c4b868113258909e63c0877b0d2d079604d83470662044404580ab26860664094812b0082173c2e980fb15421ab40a783bd03ca156498f807508d9079655086ad029e02643408f3b045624a413c865b103618aa07dc4052cf603ec2ac414f9546464a055c08b0222026c0d080ab125a079403880e702362c8a055c09b0222022c05595190556053c0d042ab834220642e8990d08ba5b7a0a7c5c30ab21f2c31594e32cc62c8a055c09b0222022c0d083470662126426385cf0ba615642338405086a55a438f80ab024e512c0a786af05d2592c155918d22aa1ccc24b41cf8e3e10d2045c111068e026c0458191094e62fa045c111068e0cc404d98bf0e3a10a40028349094e5cec3a394ad116a1d2cc76818b2fa220647bb8f7502561b4c24d826304de073c04581f708622b4a045c27301160dd41a8802682230d1c198809b0b0615f42c3819d032e0b4425b871d000a0d24b9d874707021d2c0c588191eee3dd436981f709360ecc131826f04e604440458375039e1fe4a2142d1832e067c0ce809b0b0e15f42c18347093212ac25b87230e3a00141a4874709961d2c08d811903160c0436686cf261e126c23882d1086e0c8444285a714b2194c1aa839f074a4bda25bc09b0afa62fa256c69b174d12ae36886df0db21b8cc2943818e3a5cec2654309819a))))) (q (q (q (ReplayFast.packedGroup 6 0x29c044871d03220eaccb38372815b023c025800301360d240c880ab8e3a10f2053c3330585023e0008003179a16442cd84051015000e0cb818d0006012c0474099a9920c1a001c0990136161c2be8583000502660cb818d0136000404796070afa160c19688550096146c2aa8405012e0ce43e54097846218d403c8306812b581c000408f80020ccc04d857d2c0e11fa046d7cf28de5ed200ad5c50025001e2be80968003000419e8001066a026c00080a7000e025c046808f09d6139c00a88a52efe2c0c53789bd0d56170c12391c8811f000419a809b0002029c0038097011a005424685d30b9e154404780f30a4609542c584992f02146c2078a6f0322064ccb3873106ce131c9c187692a024de4327943b29a2279c0b58619171a4f5c8e5408fa9862c0ca8083af06dd023627483f309521d2c24680411e6100560008335002901d66df877715ae35b476780378e26373a00ac01502a2026c00080a7000e025c0c988cb04f200dc27384eb1e265da45c3823f044614842e191c90d561a9c5378b61045e01f40468b0d0eee2b5c210910a806f00540c98191013600040538007012e12342e985cf098e5d8c79883af14be29bc7898386802b000419a8007013600040538097002a13ac27384e90a360b0c07580fb05a6232c3558f1300fa08fc117840c802b174c2e780fb066a146a003c09b00ea001404d8001014e005404a8075000e054402596d129922f3414f88550efe1e1c29088531a26375c18b964d0b3e473a003c00500965324003851b12da00dc5e6812b0252575c0cc8e370efe110417282d280eb025404d8001014e0054047833503220d9c03a950128a228da047c335091a012c3ab80070a360b0c36586cf0da225b43b081a5179a13140478098812b026c00080a7002a1264c5f87230156001427784ed001611fc0c880952ed22e1c2078557015a240c9a891a1092e4572056c09b0002029c00a98bf0156001423f84ef09da02545c385212ed2002caee8813015a1ceca1d8a6f08362dfc35580fd13ca33fa056c0a7013662fc0558005001613b400095dd002a11fc0c8871d09de02545c385570902133cbb4840f14be064c39184990e8a16348d08497039a44742109214812b0a6c14e80951e2502ae04d98bf0002029c00a9435116a1d2c246822f1dfe03ac0c8809181222062053c1970136161c2be8001014e012c19a80ab179a5464cd182d30efe0b92055c04b0136161c2be8583066a06740018bcd000e0a7436586d10efe1e1c2658d131bae4d7c18b926e814f026c2be85830aae029ca8c80050585029e04d857d317e1c8c2c185570316161c00084990e96577c97f8335033a12d4977927125d60c041d280dd27ad02360468efb191e514c6eb4097a686046c1bf9519024e56fc0e784c6812b25a4009408f86fa3c4a045c367034e0f4203ad435087d00de3ab81a1321a0cd4b57800704be09b421c4015a686046cb21951908520d9c0df950101221152001cbcd0efe1e1c4a68dd71da2398c0aa868902ee5782000c003000206d40de809b02fe061419b818d000e0d9c1e883b10205001ea2887690ed6155432893288007000c00081bd013605fc19b800706925c748e6800b96321dfc25a4007800206f4c5f4003ac9e0006001804b006e01d40458097014e06440c9892f019a00042e78aa505321ab400340018016029c0c9819102a2000c04d8037012e162c0458075068e0cb402587570626126429087630eca15342a885c332ce12342638045000202540f5808f08fa02ac11e862d061a20ac3cb978b002a02f2055c2671bad023e356877b0186214ca92887b020e282c05a91bf0e4e6032003ca0929f6089424484a502da001c49a9094802b2754a26862b0465002e053819303220544001809b006e025c03a8347065a012c3ab83130ba6174427385210ec615342a888ef06ca02ac38087cb0c1e18ac38f84cf08ea002c3bd823d08fa18b4186808f105a5e2a005ca53055221ec0838a0b002a0f141ae97e307c6002c6e640ab896212ec55f8bb505ad029e001809b006e025c0458075068e0cb4025831310322a8435786110a9a154459185c3091a029c39980cf0d5a053c055810f05da214c6eb80ad02e902ae1de88190b864f0436393b50c55029e17d918c812f022c03a8037068e000c196804b0eae026c00280a7015606440c98367098e0bcc5e6845506121d9404b40ab9542184422180aa814f026c001804b068e0cb403a808b006e2c8c0c88193093200142cd84c701560002045c075006e0d1c001832d0096026c053808b2f9e530cbbe80ed079e5f4437f82a108ba030c067810f05da375c0568266821f15bc05ec269051e02f2067cbfd051e31da061c77b0e520bb405a939104a21cb465140b596f63102056c15504a1022e001809b068e01d4053804b065a022cb5787570ba21d8c2a880b72f6a02d403981a10036093c25984bf15ca1ba2053c09b00960cb4002808b8132022c5e640998b36530c2c84097848602540109587012e0dc4234408b8ba6530c2e74075806e0d1c001832d0096026c2be81970116001403a408b838a2a8203ac19d0136161c2be834700060cb43ab807508d25aac076957d2aea101c179935f26aa043c1de801d03fd01d604d857d0006012c5e68927006f0d1c001804b00ea590c9a1809b0342) (ReplayFast.packedGroup 6 0x1934088803d0ed2197437185bd0a2e033208fc1650d9e0444326803d0ed2170c2ad411194d2040e01e976102c902be32e86e30a2e383455c9080807b2bf401e40a7833e029201ec165014e1934c90803d015e0014bf78bb9031500f6053901f02ca00147ed8af9014a177c2f08c3b20ca0e5c01e811f009e00b43a09033026e2bba057c6d70d9e02bc0888165020616f4053864d324202bcb6c93c30b16177c2f080051876013c3a08171014a00b47ed903320ca407c01e83d48207040c05786d70d9e0442081c1c5014e02941ab8a9f02ca02bcb6c93c30b16177c2f080051876013c326874103366484081947f1f5a3834052802d1fb640cc09b8990821f3d6c3568f7c815f05942c580a70bbe17840028c3b009e0294016865d0dc61934c9080af0b7a145c087874102e23f6c8199065203e10b408f803d072e261a0b8c5df1c1a21bc58b845d15725074590410f8cba1b8c28b80cd08ba07fa066ce0d15f502be053864d3242059405283570cbe1b9454f8a6915ca66dc1158937015e554413840af814a0d5c54f93c3021d029e0b280050dae1b3c0b8814733fe5b6408a801b014e02bc1028165014a0d5c32e86e30c9a16dc2e1851f019900162748004814f05c40b29519059e67fc08181472d02029c00896d9009e1b5c2ef85e10d9e30ecb1981fd040b2c4c27b41fd8bbe178461d80a5005a1974371858b0b6e170c5c8851f13222ae47ef417182ca07f40b886d70d9e1d140fb81652c02081402784e90b6e2e447bc8f2b157108160fb8165009e197437184e90b6e147c5c881ff95723de20b8c16502e207f62e181f682e305943a0817083ef013c5de416582ca67520b3c8891f5905960b3816483e342142d2907c834f2cccb028d8682cb05940d341e583ca3f642d18fda83cb16ac47f41d5823e3f1c06b8f0a839f122c7b841cd90fa14920d3c339034d071608f8fd701be3f1a0d3cf5b0d623db20d2c0a5005a502c3ce97170fc23fd480396a120f9059636b85df0d9e05943a1419f921a23f41ae88f6803b0074052419d8afa2a0a081c10333ae084c7f441079f66041a0b5c16b1e7a3f620c7c0a5073e0e8483541778dae1b3c0f84111b3fe1d12027c001009e1b5c3678de8809f05dc0888147077e1d0402786e50bbe063c27b800505aa066611599a6831f54640884179adbe094a0bbc1110dca177c0008937334d05d611582d482cf0bf4b0341118dae534c000404f8b16013c2748030819b1044088404f82ce03ec2e580cd0dae1b3c3a3859d009e044a0b5c13b02723f2a081d9d72021033608180fb014a0d5c32e86e30c9a05ac28b8415324203320b5c14f02d505c619f8a6882d705ac025804f814a0d5c081865d0c9a171c20886cf0dae1d1c3a185590252013ca4499f882d7044c0b3c6d70bbe1b3c3a1874702cb4f34a3c400f8fc220d400741038206053e2748128820703ec37186d7020629ec26481298b1600c2089c0fb0ba5041e7ec81351f0900ee01d80391f15040e07d858b0dae1b8c36787430e8e08c408180e902923bfc262803082071b3c36b86e50dc603ecc4285d3020603b420281070ab104460258558821f383457540b78cbe193413b99b7016d0436b3a8f52820f5cfca7f80b682071b5c2ef86cf0e8665bc2ea40fd9e2e0ad478581651f4903ee2c5857d006103367068f7481870c6c08640bd80ce0184239409b8032026a05ac5f5144d02b61fa8a490c262932055c06700ca18c2053c0a71f9604cc7c240a7826204dc7c7409b80c6045204cc0210229025e60b8e271bae0af4768409580020cacc5f408fabfe3d4a046c3af080a57da00ec3970742418a00ac92b1c51002e7ec8fb902be3c7a001d36b07190006001833b0001001eb6f8b5280070074001800b000e000419c8aa52dfa2d1a005c003003a00049b1833302cd000e005801d10aa001c00180010866005404680a6803b00040038339003a0004003800b002b012c0a680988017026c003808f09d200140018429012a26f4000830308fe13b40a6800b01da005456e400b8136000c0478429000e13a400280950016204c8e6818b2b8a2e4a04ac00106720004003808f01361d0427480030852001404b8095154d025e04d8007011e13a400084ed0e82155c001842912d2259407687ca811f000400383392c0e5bf404b808f1691025e0008007029a026c001830704520ce4c5f84e7323a3c24b7e9607011e174405397cf06665d7450f94d11b36185c35685472369023e0008007067262fc00ec5c32c0e5bf43e540078136000c04785d3003a00042e7830500960c0c04b8191000d025e263985b008a3cec2ac401d80020ce4000800726c600741998aa7012e02563568a6e811f0004003936301360074001808f0322012c0558333137902461288dba811f000c000800726c600741998a5f08862f32003c09b003a000404780070129023e00e809b0006023c214804b0121023e00e8001011e0256199851a811f0074047809b000600049a19477028a131c00d8307067208c4ab4860a811f000c00081a106660e4a00ec0950006000404d808f0ba6173c07694c32ec61014b3d966b2a865b7c00e81a106660ce4094897d0f6e02b424180fa815b075404d8003034204a40008307045209dcbae867f29a2185c3c0877733663bc2047c08f013602540018001015a)) (q (ReplayFast.packedGroup 6 0x760018079011e00f42ef8977003a14fc29b9604811f01e40078003000e00f426696d1299202547f0808f20e6530499181cc811f00f405283e50b520a5203cc007001e000c01e80a506ae5b44a648079015a01f41dd8a9f000600f42ef800729920254842897720da0294053808f1d2e0d7422683e7165205e479040ad800e051c7ba40a7811e00f40528b1b06ba2da2047c003000e3f6c07e96d9011d01e6003800f000600f4a64809500f2421204ac03d33b1023e003803d012a236200ec10d0a763a5c01e8b1a801f001c001803d0bbe003c0f28976801f040c0038003007a2c3c7f081f10401002e0e9803d015601140218041000e177c842900920ca3da405a4003800e21f4081800b001e001c05283570cba19342ef85e1011e4ef400185bd0dae0bbc01e86e3014e051c00e977a814f00f42ef811b1ef9023e177803d014a029c05781068017040c0378007014a0d5c54f803d001602b483983e5020e0bba005c00f020601bc00380a506ae2a7c01e865d27864d5c1778a7900165b64aa8811909ca023c74b406f80de0bba086c03d0bbe591a07ec0071ee902b601e85df0c2e01e44cf85430a5a381a053c03d1b7d01be01e85df0c56001c08d9084801f001c2e785d5131e162c177806f2d020bcc2bc8031000e00f42ef862b2c16069c26f8d871a15002e5428e2516ea15147484007807a1b942f1800700ca0064005800f0b8a562c08694ff03ce1d7404a82db0001003e08680070c9a02b4a7880008017001c0318067007a029c27f8007007a002c053864d0d9e1da404a80ac8017001c053800b007a02ac022804300821b5c37185df295a13f46f08a291446289451386132d226832005c0a701fa001c00b800b2cf6003a07ec007007a247448b8783120d003e053800700c601840328067007a025400780fc815b074c01e80ab008a01042ef8901122e243448886131b0d003e28880128017029c01e800700ce002c04a80ad2d0e003a056c03d0156011402085df03a6584c51180ad1b0d029e003806300c2005c0328067021a53fc2a8854d01364d54053801314c50436003803d1195001e003803d07050076b4084ce802303cc1dd88a8801f002c0cb810c801700f44784007801e1934367800b0ed2044400385930b720bbc2e1803d023d002e088800f000e164c2dc85c30b8e162c132833f02d658acb408593007a029401685df00220bcc510888902ce3784a058eb130d654aa003c00f0222171c2e185b9000e075401e85df0c561b5c2c580a5005a0d5c32685e3029253fc2ce94f12d0205acb159643024e07ac16e8a210c460074b198de103665c5c00541498b8616e401e85df0c560bbc08fc11f0a961174b9c87ae823f170c2dc86550cba1b8cb40855905e6147c51099a92aa61124aa340078cbe1934a61800704ee599c1a34007a98603b420283292686001a088c2ef0c9a01bca788001022101de3bd8b3c80df00f43bb85df0c56185c7be400f80ee003c177803d0c9a177c367806f33da0cd43b4811902371ddc30b41198d4600f405290731e4e0f9c083c777125501de32a800f0b6e171432e86e50bc601dc08396d92d025464037951d01d60b54c7d97ab3219041e32686cf00ee1da4177803d0dca178c037951d05b6041c7b187770721041e19c806e819b1ddc7f28dbf06ba24aa057c35d1fc901e601e85df1b35003e007864d0d9e1da403bc33500dd003e0de800e80771ddc3bd8b74801f02bc08f85d3033a047c03b818f0b1600f4052802d0dae1b9436e85df0bc61b3c008810700de5474075814905aa222401d81032c5603343ce811b023210cc03c801b048a02c40d283e109320d4c6c386172c16201400783251fd9052600885d3031e00f4052802d0bbe178c08180fb2c163f847d196cf2b9a054a08fc11f032e174a08fc077021a044601e81032c163df2081c03d33ed01de03b80af8d46013a03bc0af00de09ac07587ed00ee14c2057c6e500de0994135833f05b20cc2037c03d0bbe18ac534404f8ba615e42ac403d82ca00f402785c903ed013e0a680a506ae2a7c037803f02ca094c0308017009e19740578a2d120e23e447b844d09ca41b205bc31d0f2501be05b803d023e17240a5810301e20eec03e81710c9a05243b7804f014a0d5c36b865f0dca1b742ef86cf00de1d14112822b10d6062416a827715863d8cb8e81111565052601e80b7023e171c078865d031a05fc0c4999f0692198208fd9d5020700f405b80f102060eec4b24103807a052405b80f10f6e510205bc165007a1b5c367810302ee05940a68171020602941ab8a9f007a1b5c37286cf0e8a047c16a80b72a3229aa057c4e9015d05de0778744829b05340b24103807a0d140814171807a05dc0a5800502e21724aa0417182ee00140a6864d3242013c5d180af8c9a64840528357153e00f402785bf172202ba0a6c03d009e17145de4111a03e40241418f44821f073c05240cd819a08741088ffa819b40e4107900e807b00f44ba8339007b00f41a382fd02ca053406680a506ae044454f8a9d01da00f432686d70cbe1b74af98277158605943a0810e8223059408885c3007a19343678769009e2e8a08fc6d70bbe1b3c0cc874482071d0453440cd807a1934367876902ca1b5c08883bb02061d1408f817108d25b6c99180cc82e3047c0b286cf0206) (q (ReplayFast.packedGroup 6 0xc20f1c1cb0002026c0f1832b039600fc02081a101f625ca0f1c1cb0a360b0c202966a83bb018c022804100ce160c4b4847a83ab1dfc4dc41d380c2019c2b3867d08d9071633981c4839f162c3bf878712e6012c54541cb83962474025875c83971ddc490414195ae3992017c1cf03a664940a094fd2f0a1c7c34c986129fa0efc9da822503a664940a0807d0e765ecc22f802f264a565c5e583d707b6072c41041d3a9fa0efc9da82250e3e1a64c3081d32f0a01f400287412f6603cc22f9751068d074e259942f304a53f20e7d4fd077e4ed4112871f0d32618427589d505cd073600080a48397075c79a810c838b11e41e4949c825b000456f40978f0e1dfc04b409f8a66027a08fc1632bb503fe07f812d097e047a0ddd5932a6506ce2238b7c834f0b7c0989536823f12cc08f41a5877a1b1a0cfc1ef03ea4ed477a419d8a86535a0cdca4f0ff506660cc84e902f10666274857d02e1063e38b818e832b0efcbcf807c831f1a440fa93a08317487496e82df256101e611f8078809f013c2ea4179802a173a0bbc0150b9905c6020943c82df14ac1e489b5046a5f9a0b5c16709d23a4a0b3ce83176e105a09ed38d1a5d042ea8283e281fb12044bf9328819f0acc00040a5814a2b0406780a515aa2b02067c78700962b1a052cac5159501be052806e816b17a45284047808e2d3c3858b76815702ac18840ad8afe5192055c7770f02323a03cc07917110026069841d001102462db8014811f573c2208699187501d600a84f309e213a429080751e2604a43ad808f0eee3fda03ac01509e613c427481290a4201d40f0810a80eb01d4047c777016901d61898b670eb608fc03c406d811e38a2027c16f068d005603a80150a9a013c5ad804b0ce1013e00a854d00ea03f42a88001316a0acc5c5809104ea1dec705804f18ee353c067806c80eb01d400a80ad01fa15440b3877b00ee02ac3368a95047604f20b3c77b160d04f63a98af116d2175c37c89ec815b01d407e856280eb000400a98b5002a154403a80ad023a11e4025877b1b022f546988e1b06362f5a08ec04b33e902b66fb804b037501d60008015316a03f403a80150a4203ec00085d308960f24a788667023a2134425885f09ea60b4056882f0ef63722056cdd7015a373208ec3ed07e20d7405083e280eb005407e8521000262d408e86870ef601d208ecc6917da350448a8da081fb012c00a40cd996a62d45e040af846e07a2056c6ef07920d7430e89672c1a1574ca440759b3a027c5f5404f97fa62d46794015809e148403a80ad002a2d642a580af16f22cfc2258b1d165e2c243498751101a2b2411d813d16d502be00a80ad00ea2d6402785b90076118c3ac82bb16122bcc021874b2e76183c7458151015e2dc4a6d871b057e590c08681910e7902be9e98ac8802b02b403a804f0b1600c400080150a96119c2328ed301fa0f1a00ac04f0b1600c408e80af015a156400a869715ae0f14225852100621a5c00a80010e9a1dec7778617019a5e94b06411d8002162c01880ad009e118423180fd0ab212043a6951302a20c4434b877b1ada3bd46ea999b272902d65a78b4115ea18dc58540ad816a00ec05680b50a42539c085c66b0eee2b8c1fb8b0a816b1ddc3c080ad015e3a4c6b78dd7063e002c4649339328e323a057d4d9000102b603a858b015a152c01880b4815b1ddc094852116822d3c58f803b161611dc37a874f015e2bd438c80ad15c627a4a6b88cf11222db2056c2fd29b61d2c5b9860f03c62b2a03ac0750a02013c2dc844b0a4202b45bc8559167e117423384650d0e2cbc1e6856f280a21dc3cb885711c2109c3bd836d16ea259445a8103b0ea2d32056c075009e16e422580ad08ba119c2328103007653642148965091a1d2c25482bf0c1e04743bb8af515962dcc4298816820700ec2808ab912ca1d2c307877716822cc4a0f86890cd621dc547888b0626643c3594075809e148408180ad08ba162c000803129ce1a5c280827900e9000e001810a82cb000cc134153800609220a6c00314c9052600188fa827f000c42c4127800609fa049c0030125047e00182cc8237000cb84411980061302089c0032b2904460019376821f000c332410d80061ba2081c777009e02b422e858b000200c4a7381cb04f23a4c6eb8d6f063e0554153863a81fb1c7409f40ad8a021562027c04f0a96044c0568b590a9602d63bb8b5a815f0a9c57a40ad822614840568b79167e00ec23c83f30ba62d34388857f08de2cba056c1130076044c2e98777015a02bc2be8b4e815f19ac2ae87530afe2cc41e6941f151e21dc4f494d329b61c141448b72815b1ddc5a040ab8ef62c6a053c7070e262bc204fc155013d029618f8327178102564219714803f007c01283dd1185023e3c08e2680f324fc54d8319152d01be6ea831b182900ee01d998a808f1c1c3888b4a80871b4c76e403d8b0a22b2007c6fb112d002e2a384e2800f0e6c1bd4003800e002c02380028017001c43e806e8007001c01e80a506ae177c2f18003001e019402180450156002c7ed9a0d1fc2293452e963703ce53fc53985411221002e007809b0015007613087908017003c0318067000600f427f800b021e3dc42d28a0c801f003c003801d000601e40ca803d000e13340528357153e2a7432a865d0dc6145cb91858103b9) (ReplayFast.packedGroup 6 0x40ec1db827b002d084677e94772dfa046c82785ff045a65aa100c0590fc2581c0bec5dd0bae0acc16581db1fd504f64ce8b5482075e7436186b70d7a1b14c01400f801e00ec007810316f22d043a78543027a2e8c2bc822f037a2d3c585807508ee173c2688af50e320a9c51e8b6c827b040c5ad83e1001e1564108822316822de41e28ba3037a04f443b987326222d3c2ae8778827b2d042a1884f1a5e2db2081c00f044608440be81030eee2d6409e8b6a82071ddc112817d001e088c10883e1020661d45a68583045e11a42ad82010ad24c0a117c583037a08a601781788207148429c971d040215e42e784e90205089646f800f04461ddc58480a52e362daa0bec00f0eee2cfa0abc57d037a05e2007c17d0096088c108815716ee0b2459e822516d22ddc1ae813d16ae2da43b6973510e219fc2ba8aad008e2d2c23b800f160d04f6295813d280908965bb85210a9a2d5c59e9405027a2da20abc17d044608443bd83c50d1219b45b68b410dda18740ab85210ed6631c42a8229038106a63ad81a9040105f6189804b04460f14344832d065608940be83c50d1219b43bd82298eaa2ac45718b6d0472175cc048956844b2c1c556812d16d21d5411c8775051e02920eec04b133a07740d44223844a081e5978207044508963bb8b308423113c5988777089e2cbc108822380962cb2108c44f040f1dec59841ef83de0e2a100c99d16c507a6281816316a107565a781d500961ddc5a641d58ef62d2a0e2c5c7002900d601a81c4833b012c6eb4035800208040ce850115c619a40ea8b79150e00d405241d583d22d9402581d483d35cfc5bb81e9056e2ac20e9c4f5267260bc114419d833a07160008b0a833b074c10382110bce067442e81c51bee2c7c10fc4790a5e0f2a0e2c19d10ba20bc100419d8402081c11184f5305a07147668b79043e06720e2c207054a1bec2eb875308f221240e98211044613d4c1687fb0a560f242f2860f0a0208949d985f316e608bc5a794fd0ac22cc4241841f16ee1cac0e2422f8a56127434e81c4844b081c11184f5305a08ec0524223a67213d46fb8b1f2972191c11442118446191c11284f5042237dc58f822988f214bcc3f421184020844a864225840e221c112950d0401088e11184790401088e1118207110e0894a868b41325220b4a5c4225900e0a946fb8b1f062e661a111c207267252e458f8207267252e40e985d70ea60f2433993b316820d74295950d111e2144c24421f9496233a0e9c1d304024cc4108c88f10c620ba103c00115c508163bf8166840300045a041ff837a00520fec6ef0de21bb466d40918b7602420fbc063000107c62be817883d713a40bb41e999fa07840f2c04b059107860f081e3ab4600020f0c04b065a2ddc45281dd8f0e26720eac78716ed074e0008b1e839f62d400041cb9bee1ddc3bd8df5009637ca053ce7b014e012c5c540a98f0a059a053c7771cf100be0ea81cb005e01dc27485630152029c3bd81d310aa073c54c41d38a4215346e78b56839f2c1c11c95ab332e2b7c46b8d6716d100be2bd802e839701dc27481cb160e073c55a8b5708f2074c0eac4e90075074e3aa8b6f0bb21544ad1949716ee215456f86eb0e1e2da45078aad054a4f7a0e7c4e903962c1c3aa8b6f0d0a176403b8b1b0cda073c0e985210a5621545ab8b69141e2ab42ba84810a2e4cc411c83c33011074e03b84e909a2074c56f86fd054a2dbc5bb870f03aa2d5c6748b2d078a113c5b48a0f02ad07563aa8479147a2da20e9d5ab129214845ab8b69141e28e20e7c4e916ea1ddc5bb41cb83961dec5b941cb80ee1e040be85d90e12072c55a93910eaa1bbc3bd8af30aa2568c5ad885515c611e45b68ab1054a5f744ab41cb8d0a176403b878102fa4e44268877b163e2bcc33681cb16b625242ba84810a9a4dfc28b8ae310e221540a883c3054a0c4c5038ab0839711e4295989116d901de5a084e900ed049609893f7024900be1c4802e832b00045d1400d801a0652048c00d012105de006817682f300340bc40fd801a03f203ac00d00e900560068014803f003400f4011801a00420dbc00d06d1065e00682be82e300341624161801a07820aec00d036d00f6006803c81df00345ae40bd801a63ea04dc00d056101f60068e3680d700349f74067801a03ba032c00d0f91018e006897e80c3003479b4045801a22a2020c00d1e6500fe0068f30806f00347894027801a3c4200cc00d004d005e006807c80272594006c00d0032072c01f80450026005c220800d0b1601aa00bc00d002e00660e78068802f03ec0e5400d801a06f4006857d00820114bb880130032005c01f81a1119617442a6815c801b003400980450032005c01f8041164a07740ae81a10aba00dc4fc877f140900de0e5803700c605540304037806e018e4ed877f138500de01b806194821dfc5184037839601840b38a57135614bc01b40618032005c0e5815d0136004c0ea84530a521dfc153816113622872006c18d12e605c403180670019004e031806100ca019c0e98197017a004c0e5800103ae515c4b941978b16074c0e580610032005c033819702ba00c40b88ab50902170c990846c83a7078c0f281e90b82171c0e983370ed907a60f281e30396019c3318001031a159ca7841e592e6078c0e580450082162c2e085c9098e)))) (q (q (ReplayFast.packedGroup 6 0x3c54014803901061e2c3f4904301b2001c81d8009208e0edc024807304121e7402a83a7209d00ae0049047000e40ec1db806b04f63d9200dc4192cc5002601e8fcf1eca03fc7c8800901f201c2004d043074a001c81d80ff1f22002479c802b0e061f0c4208045003500ae07f8f91093e01648264009a08600f47e78f6502860e94003903b01fe3e44046805d005600a47f58f1501d2028c38187c300125dac1d6903e814700f47e780291e2a03a40158feb0286001c81d80ff1f22128481f88812c96089ccb5904e80bb034c003903b01fe3e4401c80490bba176c3c5805d0f7e106420e8121207e1264a4f408d9eca0214038d7911f5d01762ee85db28210166003903b01fe3e4424c84a12d3e40fa01ed0430346134401e8177007a16bc06e83a5000e40ec07f8f91009203ec0d587d5107a011481f96f107c2500c20c857d293d01162ed85d909420de201ec5af01ba0e940b384dd048200b6003903b01fe3e44250801ba61e40fa003c0ff0bb6175c022801b208e0e841b083631eca0f842459049000e410c1f38f1513763f3c00a85af09ba15541fa80690e3a160ca9e4007808a006c8238f65000e050c2eb85db07420d8c245904906c20f8400a893a8043166482640078036411c2eb85db008a0e841b1848b20920d841f08f6501fe3e442ec95531f5e03e4010802d207e0054003402dad5a111c09a4007800e011400d90471eca176c2eb83a106c20f841b1848b209200847e780ff1f22554c7d780f9005a00e402485dd11ca0ebc0468f3908d63c545c6808501e6057c3c5878920261ecc3ce87a901460a345284007808a006c8238f650bb6175c1d0836107c20d8c245904900423f3c07f8f912aa63ebc07c85d90832001c81f88e5085e3ce4826849f2a7d0086ac585c70aaa008c0108105007a11a200dcf65008a012477e85db0bae051c02e904f07460d841f080591f9e01c481380b520860f9c06e8f15022a546409384a30042006c08d82b3059609140588a791fd61fac039871f04063ff205ac01132d501c602e904f043a01647e785d70bb601141d1836107c2051c01680ff1f2200e477e85dd2db2045409f9519024e3ebc07b807120860f9c4aa8f150f165b7c0428f3880e30eec02f85c30b7a412428c98c71c19017e27b871d09fd01662eb85db008a017482783a306c20f840a389bb2f223c541f383eb208641242e496cd04fa016202ec1471dfa017c81f805d2086049c01f9013009217645d4873709325e14060858b0b9220f47e787d501b606c202ec05f207e175c2ed804500ba0d841f081471dfa0f9c78a95531f5e5b7c0938f390d762ea202fc1471dfa556c093405d877e051c2ee85d700ba015c1cf8397208640fc01f901300a63f3c09980f10fd2005cb2587e11fd6076c0ec82b3048a09341a18f1480a70efc0298f390496039c8138055135a1f9c063904c80a7051c01f9013077e03fc7c8805300ca1b1c81380d11ff9014e2ee85d901da3c540298ffd050602d40fc405381da3c5404086031732106421780bf2ab241343d880c7204d011641c88330fde1ec4022839500ba0e841cf83a3072e411c821904f207e014c8098f6500aa039c0768f391e2a2944b71828308322e647fe405581fe3e442ee85d9028e019436390271dca3ff2029c0450746413c1cf90430742411c01f81471ec901160978fcf10661ef441c87e301fe3e4403890471eca051c02280cb01b6037402980552026410c7fe8faf0022069c81340459eca00b441d8071208e03fc7c880390092017c02290130432083410d8213204e3ff48278feb0e823c1c165991c808b03fc7c88039009220ec016805f041201c48238f65028e20d403e9043008a3ce407283bf209e4fc410b8ffd28963faa022c071208e3d940a3812f1f9e20dc3d68833107a00b4064903f008a03ac78a88c72db23eba064c5db0bb210741bb40719eca176407f8f91106620f409a903f005a20ec0978fcf01923ebc41c887f0fc600e402480df00e20514813805b209e015402f8215041e3fac7fe81c32df504d625080c080ab17742eb805501b603548098f152e3e262c12281d91fd5037e0168833025e3f3c06495531f5d03263de80ff1f2200e42ee85db16fa03e447484a10f12413481f807f010a020c79c8f15087603840644045907620e407f8f91007201242ec85d707623b8c104805f01a6037c79c901314aa260c0228227209e3ff481381fb1fd504ce07f8f910bb20e841cf83a3072e411c821904f207e052c07881a5036e592c098cffd204e082c7f5412f9eca20cc01680ff1f2200e42ee85db2b1603dc08087891f5e02140c48f38803b176c2ec839b0039043e1a5974f07fe5bec30181c90856043a04ac7350752025402d41198fc24f442eb97552de23c541f0850481ff5a047b2405b8bb2175c39a821d0752189202cc3bb2ab9014e06e80db2086404c110807c809301247e781311f223d9409b90270272411c0978efd01fd0126024804daf223d92024c05300b6176c7d78049204e04ec09990471eca3e440c38a83209a060c24c84bd1e7240fc21281ba80933ebc7b2805b1dfa176c2ec8201107e01247c88a83268612640eb82c106f2046481f4049809a012402d8059025e17742ed85d7026a03e4823821102fa1f7c3f28789107602140418f391e2a038cb6f83e106c2) (q (ReplayFast.packedGroup 6 0xe40258b1b1c16033c09689490592389a01cc501009600f4028807d02aa00e40eb98b5065656ac997810b17aa254c26881fe807300f401c805100fa14bc0aa84790a02012c0968059054a016c3e6885d02e6087c24881a309a202140f98bd4810b0cb433f8855002a24c203ec4790eaa012c58d8b69155a2ddc2eb86f9065a62d433f812d054a05bc43b88a70ee21fea028c03d08f200e4025823900a22da45bb85d70df201566a48af080a300f42978155047211e401c804b02d2386c37c80511a623524713403d80962cf40e5803d17d6027c35080c2807b012c0e78b3c8073012c02a8039167a0c6c18b803d17d501565b4831b062e0f8c01ed8b5025900e602585d70df200e411c867506362ddc02a8af08073012c01c812d316a2ab45ea8a4f305900e6189850100960c5c58d8aad16ee066c33f88550aba15b4498805703aa06f40178176805b0cdc0c281bd036a06e401c807d007a62fc2c19899010a2f343c381ad0592305c15c8e27005a2454647403d807a01f601c8337036a06e4043800100f900e619b81bd036a06e401c804b032a021e38e82fd29a638d40b8800d0456004201cc1bd034606b4c5f80392b4656acc5a85210592025c57f8e191b8a3b5c60440858116541203dc001027a2e7c025803880e704f40d6804b173d019603d8073126e005c0328174810708c40ba40118022562a040c00100d501fe0a08777148d019e98f8abb00cd01f6025822f1745000e25e95d50e7e000a036c10700d901c6c458b7880d72b8c3bd812d00962b843bb8ae280cf003c58e405fab56000202ec75504b9016e0aa81d280a3190c028405983fa249202bc5c3038901563a989ec80a71c8c13c404d8ea206ba024d5e711a501160888572807f0ca4077403d837a00e600081ac805b0b241ac4029837a07740de8ba2804b29dc3bf83228047008c77087771dbd008e3bf87851df100863c287870efe06746ec401da7222bda00dcdbf3301001600294d880071ce40014011855e0b52004c2f932ba0b52003cf65000e40ec00483b50022387c78a4011800e40ec00e814700120ed407f8f910092175c011801b20260044079803f00fa260c1138025204e413c7fe8feb0fd21fbc1ce82df0fc21f1481f96a313320acc24c811701ee048a00dc023000e40ec00e80091dfa006c827839d207e5afc093401b804200740a38007207600241da85dd0bae006c3dc8029002e015411587e91fd61f8417f401b8042001c81d801d028e006c00483b501fe3e4401c85dd0bb61fbc02a80e71e72020401487b50f1a03dc08a4029803a008c02b8021001203c47e78053207e039c79c80072076051c1da8efd2dc629442128283209a3ff42de88ed092a017c25781130e7602ca011c021003a001c81d8009076a176c2ec8023107a1ec43f380252026035c356904f00aa03c40738fcf1e72014cb71903f084a0de482684990b7a23b2012c01d028e001c81d8009076a03fc7c885d9002203cc03e8983044e04c2011c021003a006c0048007207603fc7c88039009217642eb889d0f22035406b8fcf202617240338495209e1c8c3124021803a051c004820900fa404c10c8213204e25647f5401d8012001c81d80ff1f220124823802d004a3c5400e904907fa5d1cb07903f00460e6c022958b107a211c7e788690f8e2df47d780150aaa61a42888020804b00b40048007207603fc7c884012eaa26ec56e903f1f9e3ebc1cd81b30089007600e8feb12b200747f58029000e40ec07f8f911dfa17742ec9027007a013482796b5004a0d3c1a581c7148a40fc086839b008a18044228ffd0fde3b92026c02d009202542d2958b1f9d00f600d8007207603fc7c880390bba176c01180f702025ad47d7904f01061e3c02d4029800e40ec77e8959204e087410c820f209e404c7fe96b50046054a00ec007207600241da801d04260854809902701e602f200ec01d0b4a3f3cbc880291f5d00760168049003a413c1d48095204e00f44369706807b006c003903b00120ed407f8f91007201243d18905019602f4809401d80360024003903b01fe3e4401c85dd0bb6176401e9027003a3f3c07881432f220ee47d78ffd01f2020cc28820a803b00b400d8009000e40ec07f8f910072012477e80d502da0074092903f05be043c7fe403d805a006c003903b00120ed407f8f91007201240a281b700ca00fc7e780cb202605b400e81ab207e04643eb4029805a006c07f8f91007217742ed80f901061e2c3df87028037001c81d800900523c5420083b506d50026003903b1dfa17640049047076e006c4878f65028e049c015c71b0e3e13ea00dc01b1eca0024b6c90468037410c07f8f911f5e03e400d8f39010a017200dc02b1f9e03fc7c88faf20860374003903b007a01fc0418f1501c2013402c85210b52047c24c801b207e5a7ca4f904d30ee17440f4401ba08600ac7e7804917621f5441e85db0bb20e6400d837680b3001c02c903a809b001c035903a807b00ac7e780ff1f2203e4003903b007201242ee85db0f161f5c01e8f1501c2021c026806b82c60166b7a9048809b00ac7e780ff1f22410c06e8bd2807b057c9be402b800e40ec0049047076e410c0a5804d1f5e00ac78a80290106016479c80e3002e00f47b2405981fe3e4407c805c807b176c2ee80ff1f2201347d780f90056) (ReplayFast.packedGroup 6 0x1c044805d2b7615b4043871109321344019800f006a0db49c9886711ba543c052403588ba518cc1c96af2b1d003e278845d04724dbc05c80a52a1e4e241434007837a1ddc04380a50d2a017401984770aee08e43888499007605e414784f1010a0a9c00382eb06060bf43a080130e721cfc40a8041006a07bcbd94007810a13cc043828f037a1d6411c800f068e001c03c814d044e017a003c033000e02746a4400f86260cd402a891b001e075c03e80ad08c601fa00dc5d70035027637c803880bb0174585407f8e36065c3a2402f805e07c202ec77700fd00ae00486f5009600aa02bc0a5001253cc585404b95ea2d0423b80090dea01742eb8b6c802306f40088072807b02ac0344011827e0cdc19e81bd00d200040c2804b067606340c4817f0a3200443c2803d06b61dfc010815500ad012e19e809d00950046a2583370021027609f81432aa6133405382fd2e1d00f63bf809c804700f40114071807a01c2012c03d004902c601e8ff6815f00f45c740ab807a2e7a03cc03d00f100ee01e803a814f00f405d40a3807a5f32050c03d0cdd027e01e841a813700f414b4099807a0fa204bc03d11e9025601e9a06812700f49f04091807a3832046c03d1db1022e01e8ef2811300f45ac4087807a2aba042c03d15e501fe01e8b0880fb00f45b84077807a2c72037c03d1d2901b601e8ede80cf00f47734063807a370a030c03d1d49016e01e8eb880b300f460c4057807a3b4a02ac03d0661014e01e8d14808b00f46034039807a2daa01ac759090e26ca019c03d167d00ae467858e803f00f42ac401d88ee006e37c805c801f02440de800f001601d4004c00916f1003e01e80150eee015c01d8b3f03d613c45a6800f0e821cfc17e8739002628442b6857116b22cbc3ac83d9018a5ecc2228699071d003e38884770ea20d1c1898af3014a2c24ca382a7104e542c5b5400b806a00e401d800f00161ddc343803500721824c5f8031156a3b3c6b68713003614bc23c8dd502aa11bc73094e3191a3bd49ca93d3033e20a4356996c801f00d401c803b00da19b400587770c1262fc018800f1d9e00cc1e48dd502aa040c646400b806a00e4c5f81bd006a00e4c5f800b01f600ea005c035007200ec77d8609317e00c46b78179001e05ac7688dd7054e0c7c005805b1191006618982e0801f00b400f801930b615d455a848102f2139c27596d9001e015c56e935726462a24236802f154a1ab45048941005607da007c01f0aea05e4b6c801930b62ad42e88515001e53d4044801d000201543e5401d8aea08a2007c57502f20064c2d8ab5008a014c007807715ce007458d40538aea0164022801f02f25b640294055aede026c3154053803215d42e8854d02f213ac273985b156a000403f806d0156014c01b83290f9603d4006405380a6006c02a806f051e02ba02cc193003d011600f815b02b215d42e8854d02f20064c2d8759007600040c981d7058e0ab4022401f8aea120428f8ab526fe00b432c865100ae64ec00c985b0eb2162c24c81a12dbe0164031801f0002075c03094e50c55007e2ba937f0a9a1204c9d8ab5003d018e48c8a2b0fe6060449140598126068200cc22f00322adc9ab817b0aea04ac240800100c612fc0bc40198322153455a84813276006400fc00f00ce1ddc58f40198aea007c095932907be0064b408057156a000402c80fd0e3e12fc261834d0c5600541e0815d0f9608b40ef405f83ce02640f64017877a03c400b40598e3a03f202ac0350072015201ac03500a5015660b87771829014617e8047808e62fa025c0470aad00f601c80358ef60026004804b0ac5002601a83e10072012c01e805500a2011c02f8057002a073c000832b29e2192c01895bf09ce0164bec977f0012256c53794d10c3a5f2a004d6d9022a5a0415781a10012039202cc3472ad61f2c25196d90c15014601e804b00a22f3202ac1bd008f2edc01ec787007100d608e803503c62db201ac03d1b0a011c6dd805532b600d202ac0390f0e3712023c059161500f608e803d00aa568c01a403d807a078402c8ab0807b0f4c2a798990eaa00e437685d70096016403582a512ae00f444381510a3a2c0423a804710910166c4c800080ab568c0008b5a807b0a944ab8239062a631201cc0392b46000401c803d009622940d4403d807a00e402595a3025a0c4c1968059167a2ab45838b5716ee1bf423c823916d2175c02a405983c600e201ec0390096568c096867d289e515c2a783d306260cb4368932b02a200040e08aad16d208e4152830f1052501c3fa93172b42042201cc04b007200f458340518122017a01ec03d0072012c6ce8d810a8a017c2a68db708f20f2400081bd056600540668dc909a21be41ae92f9148500f602580390592375a01cc04b007200f4028805f00fa01641fa407d809615340e78bfc80b3016401e804b182e073c02840598b160792028c03d0072012c5568b5700b2215201ec039009601445ab803d129206b201ec04b00a22cf401e8245025a2da42d088872672235a02cc54d03510146000805f0072012c02880a70a9a0b247494051a9e21944025803d00be00e40288ec50a9a0b24778405180961484050831b04721e544bc933900a256f46a7405186ba1484025854d07ea0b246b7845711260fbc0a8884d2652217c9868eb6807b))) (q (ReplayFast.packedGroup 5 0xbc03940038016000c00e858b0efe014402c80050136008404c801f051e08dc00c800d001e0c4cca388270116002400d401d801600140188006800b00b400240038eee1e1400580031b8a302404c82a700361bd404a80b6800700740188003169d00160028016803b13a40ab40038252000a007c00f068d005e0078b66802b019400b400f801e0054013401b8152006a00cc0470e96536c307801c802b00540df8339044e0cd402f40158016005400783390516011c04f80250e96536c04c860f0046063c11d8018804b0a6c023829d02e200943c28068804b009404c8015001500ae0eb94db028e01fa012c0330016005400c809f04760a2c3bf80250046028c0c7402580661dfc005801500320a9c3aa829d0536003c0eb833929b61c6c04581710e8a009c2eb8669005601bc30781d10e3211dc37c80248067002c00a8019013e08ec1538755053a0a6c007828b00ce1c4c0b3803500da536c019817108ee00aa01ac9ff011900ce00781d706721c6c0468745004e175c37c86690c1e0744012c8a7280e258a007c00b001e005403d401d831e008a00dc20500dd003e000805d00f20204019800b00020214145833d00660734049941510521fd411d800f0002007438984030aba0664003400f801e026400c8025013e651c11d88290fea007400d877f287e023200ec059287e022a00cc019003900ce03d8001066a0ce419e800b00ea005402784e9000d005614d829d0029009e19a833905aa1b840a6800a802b0cf40138179002a264c07d8006805700ac00f806080571ddc3c28ea6803f1dfc02d401d8042371200cc77f0031006e3bf804480331ddc031400d805206f42668001002206e400c814b066e00345ee4019837a00b402380130079003e00780ae80270bf4000400f8f0a1dfc029400783aa00ec0398003837a000c003805d0096004c4138685001e00fc5b94013800e000c57a805d00961ff4413800f065200fc5b38b73051602940fa939e801f000c02b806a8007001c24c805d0e2200ec055813d00361ddc04281bd0afe02940bc84f109e600cc01b816108ee01ac007873f0dfa0c0c0098739009a0104bd980c500fa5dcc32b8003070a068434c808f02c9003e0078019068d006e02e8777010a081cc3a88dd00720024019400f8bae00e2004c5d70039001e0038563000e2ac4058807315ea017411c8009037a01d45a0804b005601c4413986f11260f4cc23400780e6001c3bb8087040e00cc02e808530ea237411c800f08ee006c04b400fac4a4e5a003c777000e017404382390d0e02842bf800f00ee02242b680330122007c4d3907f0be1003e22e803b0eee) (q (ReplayFast.packedGroup 2 0x400c80030011000600b8013000a5a040a1833d000200b40dc817f03120634001801100563a14021874b2e76005404180490036003c4e04005800200140008017001a299a00bc0170001006e00d92a9257a482c16f809880370264358818a80330ca4004400f8a3e14640a48a1680130004003c029000e) (ReplayFast.packedGroup 0 0x3800101f600040de800102f2053c00540018016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36828 : (runProg 6 (evenMask 217) (s36828,get4 s36828 0) p36828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6607 := (m.poolC false [33, 39] [60] 0 0 (by decide))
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
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h10 h56 h64 h78 h79 h95 h96 h106 h114 h120
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u91 := (R u96 (R u95 (R u79 Z1585 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36828 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3543,Z6418,(R u1 Z5 1)⟩,⟨(R Z966 u87 87),Z4548,Z7217,(R Z966 u87 87)⟩,⟨Z1963,(R Z5172 u114 114),Z1963,Z1963⟩,⟨Z2648,Z5678,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z176 1),Z3757,Z6690,(R u1 Z176 1)⟩,⟨Z1132,Z4723,Z7475,Z1132⟩,⟨(R u121 Z2121 121),(R Z5296 u87 87),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2789 117),(R Z5772 u106 106),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4016 u78 78),(R Z6884 u10 10),(R u65 Z418 65)⟩,⟨Z1436,(R (R Z4819 u78 78) u93 93),Z7834,Z1436⟩,⟨Z2295,(R Z5402 u127 127),Z2295,Z2295⟩,⟨(R u121 Z2976 121),(R Z5957 u10 10),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4274 u106 106),(R Z7070 u10 10),(R u79 Z735 79)⟩,⟨Z1799,(R (R Z5067 u87 87) u114 114),Z1799,Z1799⟩,⟨Z2438,(R Z5529 u93 93),Z2438,Z2438⟩,⟨(R u64 (R u56 Z3275 56) 64),(R Z6164 u10 10),(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3586,Z6480,(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),Z4593,Z7295,(R u68 Z1002 68)⟩,⟨Z1986,(R Z5201 u87 87),Z1986,Z1986⟩,⟨(R u56 Z2679 56),Z5700,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨Z248,Z3799,(R Z6737 u10 10),Z248⟩,⟨Z1235,(R (R Z4758 u78 78) u106 106),Z7529,Z1235⟩,⟨Z2198,(R Z5325 u91 91),Z2198,Z2198⟩,⟨(R u64 (R u56 Z2868 56) 64),(R Z5796 u114 114),(R u64 (R u56 Z2868 56) 64),(R u64 (R u56 Z2868 56) 64)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4048 u78 78) u127 127),Z6911,(R Z515 u15 15)⟩,⟨Z1517,(R (R Z4849 u78 78) u106 106),Z1517,Z1517⟩,⟨Z2348,(R (R Z5429 u91 91) u93 93),Z2348,Z2348⟩,⟨(R (R Z3050 u91 91) u127 127),Z6014,(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4313 u91 91) u93 93),(R Z7097 u10 10),(R u79 Z753 79)⟩,⟨(R u4 Z1833 4),(R Z5090 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2465,(R (R (R Z5550 u93 93) u106 106) u127 127),Z2465,Z2465⟩,⟨Z3353,Z6222,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3645,Z6542,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4648 u127 127),Z7380,(R u117 Z1059 117)⟩,⟨Z2025,(R (R (R Z5234 u87 87) u93 93) u127 127),Z2025,Z2025⟩,⟨(R u53 Z2729 53),(R Z5724 u127 127),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z304,Z3854,Z6775,Z304⟩,⟨Z1317,(R (R Z4777 u78 78) u87 87),Z7644,Z1317⟩,⟨Z2230,Z5355,Z2230,Z2230⟩,⟨(R u57 Z2922 57),(R Z5822 u127 127),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4162,Z7009,(R u68 Z581 68)⟩,⟨(R u96 Z1644 96),(R (R (R Z4867 u78 78) u106 106) u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2364,(R (R (R Z5472 u91 91) u106 106) u127 127),Z2364,Z2364⟩,⟨Z3098,Z6078,Z3098,Z3098⟩⟩,⟨⟨(R u1 Z814 1),(R Z4393 u93 93),(R Z7124 u10 10),(R u1 Z814 1)⟩,⟨Z1865,(R Z5112 u93 93),Z1865,Z1865⟩,⟨Z2489,(R Z5569 u93 93),Z2489,Z2489⟩,⟨Z3425,Z6294,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3712,Z6630,(R u68 Z160 68)⟩,⟨Z1107,(R Z4682 u114 114),Z7431,Z1107⟩,⟨Z2061,(R (R Z5270 u87 87) u106 106),Z2061,Z2061⟩,⟨(R u117 Z2749 117),Z5750,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3885,Z6823,(R u68 Z361 68)⟩,⟨Z1355,(R Z4797 u78 78),Z7727,Z1355⟩,⟨Z2258,(R (R Z5381 u106 106) u127 127),Z2258,Z2258⟩,⟨(R u121 Z2941 121),(R Z5846 u127 127),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z655,(R Z4217 u87 87),(R Z7050 u10 10),Z655⟩,⟨Z1735,(R Z4886 u78 78),Z1735,Z1735⟩,⟨Z2403,(R (R Z5496 u91 91) u114 114),Z2403,Z2403⟩,⟨Z3201,(R Z6125 u10 10),Z3201,Z3201⟩⟩,⟨⟨Z895,Z4477,(R Z7159 u10 10),Z895⟩,⟨Z1924,(R Z5147 u127 127),Z1924,Z1924⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5656,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3489,Z6342,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3566,Z6434,(R u1 Z14 1)⟩,⟨Z970,(R Z4557 u106 106),Z7232,Z970⟩,⟨Z1968,(R Z5177 u127 127),Z1968,Z1968⟩,⟨Z2661,Z5682,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z206 65),Z3776,(R Z6713 u10 10),(R u65 Z206 65)⟩,⟨(R Z1155 u31 31),(R Z4727 u127 127),Z7480,(R Z1155 u31 31)⟩,⟨(R u121 Z2128 121),(R Z5305 u87 87),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u56 (R u53 Z2809 53) 56),(R (R (R Z5778 u106 106) u114 114) u127 127),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4025 u78 78) u114 114),(R Z6890 u10 10),(R u65 Z427 65)⟩,⟨(R Z1469 u31 31),(R (R Z4824 u78 78) u93 93),Z7843,(R Z1469 u31 31)⟩,⟨Z2318,(R (R Z5407 u114 114) u127 127),Z2318,Z2318⟩,⟨(R u57 Z3001 57),Z5966,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u95 (R u79 Z739 79) 95),Z4285,(R Z7075 u10 10),(R u95 (R u79 Z739 79) 95)⟩,⟨Z1808,(R Z5073 u91 91),Z1808,Z1808⟩,⟨(R Z2448 u127 127),(R Z5535 u93 93),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3317,Z6178,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3594,Z6494,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),Z4612,Z7327,(R u68 Z1010 68)⟩,⟨Z2003,(R (R Z5207 u87 87) u127 127),Z2003,Z2003⟩,⟨Z2701,(R Z5707 u127 127),Z2701,Z2701⟩⟩,⟨⟨Z258,Z3806,(R Z6742 u10 10),Z258⟩,⟨(R u57 Z1253 57),(R (R Z4762 u78 78) u114 114),Z7575,(R u57 Z1253 57)⟩,⟨Z2210,(R (R Z5330 u93 93) u106 106),Z2210,Z2210⟩,⟨(R u64 (R u56 Z2874 56) 64),(R Z5802 u114 114),(R u64 (R u56 Z2874 56) 64),(R u64 (R u56 Z2874 56) 64)⟩⟩,⟨⟨(R u79 Z526 79),Z4128,Z6940,(R u79 Z526 79)⟩,⟨(R u96 Z1537 96),(R (R Z4853 u78 78) u114 114),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2352,(R Z5446 u91 91),Z2352,Z2352⟩,⟨(R u64 Z3059 64),(R Z6030 u10 10),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4337 u91 91),(R Z7107 u10 10),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1838 4),(R Z5095 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2469,(R Z5554 u93 93),Z2469,Z2469⟩,⟨Z3372,Z6242,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3656,Z6553,(R u4 Z145 4)⟩,⟨Z1084,(R Z4652 u114 114),Z7411,Z1084⟩,⟨Z2029,(R (R Z5252 u87 87) u114 114),Z2029,Z2029⟩,⟨(R u53 Z2736 53),Z5730,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z330 u87 87),Z3873,Z6787,(R Z330 u87 87)⟩,⟨Z1326,(R (R Z4782 u78 78) u87 87),Z7665,Z1326⟩,⟨Z2238,(R Z5362 u127 127),Z2238,Z2238⟩,⟨(R u57 Z2929 57),(R (R Z5827 u114 114) u127 127),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4177,Z7022,(R u68 Z589 68)⟩,⟨(R u1 Z1663 1),(R Z4871 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2368,(R Z5478 u91 91),Z2368,Z2368⟩,⟨Z3102,Z6090,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z849 65),(R Z4409 u93 93),(R Z7131 u10 10),(R u65 Z849 65)⟩,⟨(R u53 Z1879 53),(R Z5128 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2498,(R (R Z5574 u93 93) u114 114),Z2498,Z2498⟩,⟨Z3445,Z6304,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3725,Z6646,(R u68 Z164 68)⟩,⟨Z1115,(R (R Z4690 u114 114) u127 127),Z7440,Z1115⟩,⟨(R Z2077 u120 120),(R (R (R Z5276 u87 87) u106 106) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u56 (R u53 Z2754 53) 56),(R (R Z5755 u106 106) u114 114),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3977 u78 78),Z6842,(R u68 Z371 68)⟩,⟨(R Z1367 u31 31),(R (R Z4805 u78 78) u91 91),Z7754,(R Z1367 u31 31)⟩,⟨Z2274,Z5387,Z2274,Z2274⟩,⟨(R u121 Z2945 121),(R Z5854 u114 114),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z662,(R Z4242 u87 87),(R Z7056 u10 10),Z662⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z4891 u78 78) u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2409,(R Z5501 u91 91),Z2409,Z2409⟩,⟨(R Z3206 u128 128),(R Z6138 u10 10),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z914 u114 114),(R Z4490 u114 114),(R Z7165 u10 10),(R Z914 u114 114)⟩,⟨Z1939,(R (R Z5151 u106 106) u114 114),Z1939,Z1939⟩,⟨Z2581,(R Z5663 u106 106),Z2581,Z2581⟩,⟨Z3500,Z6358,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,Z6450,(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R Z4569 u106 106),Z7244,(R u4 Z980 4)⟩,⟨Z1973,Z5185,Z1973,Z1973⟩,⟨(R u56 Z2667 56),(R Z5687 u114 114),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u65 Z213 65),Z3783,Z6721,(R u65 Z213 65)⟩,⟨(R u56 Z1189 56),(R Z4731 u127 127),Z7501,(R u56 Z1189 56)⟩,⟨(R Z2159 u10 10),(R (R Z5312 u87 87) u127 127),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u53 Z2819 53),(R Z5786 u106 106),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z436,(R Z4032 u78 78),(R Z6897 u10 10),Z436⟩,⟨(R Z1473 u31 31),(R Z4840 u78 78),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2325,Z5415,Z2325,Z2325⟩,⟨(R u57 Z3011 57),Z5982,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u95 (R u79 Z743 79) 95),Z4293,(R Z7079 u10 10),(R u95 (R u79 Z743 79) 95)⟩,⟨Z1816,(R Z5078 u106 106),Z1816,Z1816⟩,⟨(R u64 Z2457 64),(R Z5540 u93 93),(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3327,Z6193,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3620,Z6514,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),Z4624,Z7339,(R u68 Z1016 68)⟩,⟨Z2009,(R (R (R Z5221 u87 87) u91 91) u127 127),Z2009,Z2009⟩,⟨(R Z2716 u114 114),(R Z5715 u106 106),(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R Z276 u78 78),Z3829,(R Z6746 u10 10),(R Z276 u78 78)⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R Z4767 u78 78) u127 127),Z7620,(R (R Z1282 u91 91) u93 93)⟩,⟨Z2217,(R (R Z5334 u93 93) u114 114),Z2217,Z2217⟩,⟨(R u64 (R u56 Z2879 56) 64),Z5808,(R u64 (R u56 Z2879 56) 64),(R u64 (R u56 Z2879 56) 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4141,Z6944,(R u4 Z551 4)⟩,⟨(R (R Z1551 u78 78) u93 93),(R (R Z4858 u78 78) u127 127),(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨Z2356,(R Z5451 u91 91),Z2356,Z2356⟩,⟨(R u64 Z3070 64),Z6046,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4352 u91 91),(R Z7112 u10 10),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1853 68),(R Z5103 u93 93),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u64 Z2473 64),(R Z5559 u93 93),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3382,Z6254,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3677,Z6562,(R u4 Z151 4)⟩,⟨Z1093,Z4666,Z7419,Z1093⟩,⟨(R u56 Z2036 56),(R (R Z5258 u87 87) u106 106),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u117 Z2740 117),Z5736,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3877,Z6794,(R u4 Z340 4)⟩,⟨Z1334,(R Z4787 u78 78),Z7676,Z1334⟩,⟨Z2242,Z5371,Z2242,Z2242⟩,⟨(R u121 Z2933 121),(R Z5836 u127 127),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z599,(R Z4186 u127 127),Z7031,Z599⟩,⟨(R u65 Z1698 65),(R Z4876 u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2388,(R Z5486 u91 91),Z2388,Z2388⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6106 u10 10),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z864,(R Z4414 u93 93),(R Z7135 u10 10),Z864⟩,⟨(R u117 Z1903 117),(R Z5132 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2504 u128 128),(R Z5579 u93 93),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3456,Z6310,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3733,Z6662,(R u68 Z168 68)⟩,⟨Z1120,Z4703,Z7449,Z1120⟩,⟨(R Z2081 u120 120),(R (R Z5284 u87 87) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u53 Z2758 53),(R (R Z5760 u106 106) u127 127),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z3988 u78 78),Z6859,(R u68 Z378 68)⟩,⟨Z1398,(R (R Z4810 u78 78) u91 91),Z7797,Z1398⟩,⟨Z2285,(R Z5391 u114 114),Z2285,Z2285⟩,⟨(R u57 Z2950 57),(R (R Z5861 u114 114) u127 127),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z672,(R Z4248 u87 87),(R Z7061 u10 10),Z672⟩,⟨Z1773,(R Z4896 u78 78),Z1773,Z1773⟩,⟨Z2418,(R (R Z5508 u91 91) u127 127),Z2418,Z2418⟩,⟨(R u64 Z3217 64),(R Z6150 u10 10),(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨Z922,Z4505,Z7184,Z922⟩,⟨Z1948,Z5158,Z1948,Z1948⟩,⟨Z2585,(R Z5667 u106 106),Z2585,Z2585⟩,⟨Z3527,Z6374,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3581,Z6466,(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R Z4584 u106 106),Z7278,(R u4 Z987 4)⟩,⟨Z1977,(R Z5192 u127 127),Z1977,Z1977⟩,⟨(R u56 Z2672 56),(R Z5692 u127 127),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z225,Z3789,(R Z6733 u10 10),Z225⟩,⟨(R Z1203 u32 32),(R (R Z4753 u78 78) u91 91),Z7518,(R Z1203 u32 32)⟩,⟨Z2189,(R Z5318 u91 91),Z2189,Z2189⟩,⟨(R u117 Z2844 117),(R Z5790 u114 114),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4041 u78 78),Z6904,(R (R Z491 u78 78) u106 106)⟩,⟨Z1507,(R Z4844 u78 78),Z1507,Z1507⟩,⟨Z2344,(R (R Z5423 u91 91) u93 93),Z2344,Z2344⟩,⟨(R u57 Z3015 57),Z5998,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u95 (R u79 Z748 79) 95),Z4306,(R Z7087 u10 10),(R u95 (R u79 Z748 79) 95)⟩,⟨(R u4 Z1825 4),Z5085,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2461,(R (R (R Z5545 u93 93) u106 106) u114 114),Z2461,Z2461⟩,⟨Z3339,Z6210,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3639,Z6526,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),Z4638,Z7356,(R u53 Z1032 53)⟩,⟨Z2016,(R (R Z5228 u87 87) u93 93),Z2016,Z2016⟩,⟨(R u53 Z2724 53),(R Z5719 u114 114),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z281,Z3837,Z6762,Z281⟩,⟨(R Z1311 u10 10),(R (R Z4772 u78 78) u87 87),Z7637,(R Z1311 u10 10)⟩,⟨Z2222,(R (R Z5339 u93 93) u127 127),Z2222,Z2222⟩,⟨(R u57 Z2917 57),(R Z5816 u127 127),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4150 u106 106),Z6976,(R u4 Z564 4)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R (R Z4862 u78 78) u106 106) u114 114),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2360,(R Z5462 u91 91),Z2360,Z2360⟩,⟨Z3088,Z6061,Z3088,Z3088⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z4368 u91 91) u127 127),(R Z7116 u10 10),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u68 Z1860 68),(R Z5107 u93 93),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2482,(R Z5564 u93 93),Z2482,Z2482⟩,⟨Z3388,Z6274,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3689,Z6610,(R u4 Z155 4)⟩,⟨Z1101,(R Z4673 u114 114),Z7427,Z1101⟩,⟨Z2052,(R Z5266 u87 87),Z2052,Z2052⟩,⟨(R u117 Z2744 117),(R (R Z5742 u114 114) u127 127),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3881,Z6814,(R u4 Z347 4)⟩,⟨Z1338,(R Z4791 u78 78),Z7718,Z1338⟩,⟨Z2246,(R Z5375 u106 106),Z2246,Z2246⟩,⟨(R u121 Z2937 121),(R Z5841 u114 114),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4206 u87 87),(R Z7041 u10 10),(R u79 Z638 79)⟩,⟨Z1723,(R Z4881 u78 78),Z1723,Z1723⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5491 u91 91),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6121 u10 10),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z887,(R (R Z4419 u93 93) u127 127),(R Z7154 u10 10),Z887⟩,⟨(R u117 Z1911 117),(R Z5138 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5586 u93 93) u127 127),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3471,Z6330,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3739,Z6678,(R u68 Z172 68)⟩,⟨Z1125,(R Z4707 u127 127),Z7470,Z1125⟩,⟨(R u57 Z2089 57),(R Z5290 u87 87),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2762 53),(R Z5766 u106 106),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4008 u78 78),Z6870,(R u1 Z398 1)⟩,⟨(R u96 Z1431 96),(R (R Z4815 u78 78) u93 93),Z7812,(R u96 Z1431 96)⟩,⟨(R Z2291 u106 106),(R Z5397 u114 114),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2954 57),(R Z5868 u127 127),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z678 u10 10),(R Z4257 u93 93),(R Z7065 u10 10),(R Z678 u10 10)⟩,⟨Z1789,(R (R Z4903 u78 78) u127 127),Z1789,Z1789⟩,⟨(R u79 Z2431 79),(R Z5524 u93 93),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u64 Z3267 64),(R Z6158 u10 10),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z940,Z4528,Z7197,Z940⟩,⟨Z1954,Z5165,Z1954,Z1954⟩,⟨Z2635,Z5672,Z2635,Z2635⟩,⟨Z3534,Z6402,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3548,Z6422,(R u1 Z7 1)⟩,⟨(R Z967 u91 91),(R Z4550 u127 127),Z7221,(R Z967 u91 91)⟩,⟨Z1964,Z5173,Z1964,Z1964⟩,⟨Z2649,(R Z5679 u127 127),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z180 1),Z3760,Z6692,(R u1 Z180 1)⟩,⟨Z1135,Z4724,Z7476,Z1135⟩,⟨(R u121 Z2123 121),(R (R Z5297 u87 87) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2806,(R (R Z5773 u106 106) u127 127),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z421 65),(R Z4017 u78 78),(R Z6886 u10 10),(R u65 Z421 65)⟩,⟨(R u96 Z1438 96),(R (R (R Z4820 u78 78) u93 93) u114 114),Z7837,(R u96 Z1438 96)⟩,⟨Z2299,(R Z5403 u114 114),Z2299,Z2299⟩,⟨(R u121 Z2979 121),(R Z5958 u10 10),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4276 u106 106),(R Z7071 u10 10),(R u79 Z736 79)⟩,⟨Z1802,(R Z5070 u87 87),Z1802,Z1802⟩,⟨(R u79 Z2440 79),(R Z5530 u93 93),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u64 Z3276 64),Z6170,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z6482,(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),Z4596,Z7297,(R u68 Z1004 68)⟩,⟨Z1992,(R (R Z5202 u87 87) u114 114),Z1992,Z1992⟩,⟨(R u56 Z2683 56),(R Z5701 u127 127),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z249,Z3801,(R Z6738 u10 10),Z249⟩,⟨(R u57 Z1239 57),(R Z4759 u78 78),Z7540,(R u57 Z1239 57)⟩,⟨Z2200,(R (R Z5326 u91 91) u127 127),Z2200,Z2200⟩,⟨(R u56 Z2869 56),Z5799,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z517,(R Z4122 u87 87),Z6928,Z517⟩,⟨Z1518,(R Z4850 u78 78),Z1518,Z1518⟩,⟨Z2349,(R (R (R Z5430 u91 91) u93 93) u127 127),Z2349,Z2349⟩,⟨Z3052,Z6017,Z3052,Z3052⟩⟩,⟨⟨Z758,(R Z4325 u91 91),(R Z7101 u10 10),Z758⟩,⟨(R u4 Z1834 4),(R (R Z5092 u91 91) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u64 Z2466 64),(R Z5551 u93 93),(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3355,Z6226,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3647,Z6545,(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z4649 u114 114),Z7383,(R (R Z1070 u87 87) u93 93)⟩,⟨Z2026,(R (R Z5248 u87 87) u106 106),Z2026,Z2026⟩,⟨(R u53 Z2731 53),Z5725,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3861,Z6777,(R Z306 u15 15)⟩,⟨Z1319,(R (R (R Z4778 u78 78) u87 87) u114 114),Z7649,Z1319⟩,⟨Z2235,Z5356,Z2235,Z2235⟩,⟨(R u57 Z2926 57),(R Z5823 u114 114),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4165 u114 114),Z7010,(R u68 Z583 68)⟩,⟨(R u96 Z1646 96),(R Z4868 u78 78),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2365,(R Z5473 u91 91),Z2365,Z2365⟩,⟨(R Z3099 u128 128),Z6082,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4396 u93 93),(R Z7125 u10 10),(R u65 Z840 65)⟩,⟨Z1871,(R Z5113 u93 93),Z1871,Z1871⟩,⟨Z2491,(R Z5570 u93 93),Z2491,Z2491⟩,⟨Z3427,Z6298,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3713,Z6634,(R u68 Z161 68)⟩,⟨Z1110,(R Z4685 u114 114),Z7432,Z1110⟩,⟨Z2065,(R (R (R Z5271 u87 87) u106 106) u114 114),Z2065,Z2065⟩,⟨(R u117 Z2751 117),(R Z5751 u127 127),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3886,Z6826,(R u68 Z365 68)⟩,⟨Z1361,(R (R Z4798 u78 78) u127 127),Z7742,Z1361⟩,⟨Z2264,Z5382,Z2264,Z2264⟩,⟨(R u121 Z2942 121),Z5850,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z656,(R Z4221 u87 87),(R Z7051 u10 10),Z656⟩,⟨Z1736,(R Z4887 u78 78),Z1736,Z1736⟩,⟨Z2404,(R (R Z5497 u91 91) u114 114),Z2404,Z2404⟩,⟨Z3203,(R Z6126 u10 10),Z3203,Z3203⟩⟩,⟨⟨Z901,Z4481,(R Z7160 u10 10),Z901⟩,⟨Z1931,(R Z5148 u106 106),Z1931,Z1931⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5657 u114 114),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3495,Z6344,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,Z6436,(R u1 Z15 1)⟩,⟨(R u4 Z973 4),(R Z4561 u106 106),Z7235,(R u4 Z973 4)⟩,⟨Z1970,(R Z5180 u114 114),Z1970,Z1970⟩,⟨Z2663,Z5684,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z207 65),Z3778,Z6714,(R u65 Z207 65)⟩,⟨Z1182,(R Z4728 u127 127),Z7483,Z1182⟩,⟨Z2147,(R (R Z5306 u87 87) u127 127),Z2147,Z2147⟩,⟨(R u56 (R u53 Z2810 53) 56),(R Z5780 u106 106),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4026 u78 78) u114 114),(R Z6891 u10 10),(R u65 Z428 65)⟩,⟨(R Z1470 u31 31),(R (R (R Z4825 u78 78) u93 93) u127 127),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2319,Z5409,Z2319,Z2319⟩,⟨(R u57 Z3002 57),Z5970,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z740 79),Z4286,(R Z7076 u10 10),(R u79 Z740 79)⟩,⟨Z1813,(R Z5074 u93 93),Z1813,Z1813⟩,⟨Z2454,(R (R Z5536 u93 93) u114 114),Z2454,Z2454⟩,⟨Z3319,Z6182,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3595,Z6502,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),Z4613,Z7328,(R u68 Z1012 68)⟩,⟨Z2004,(R (R (R Z5208 u87 87) u91 91) u93 93),Z2004,Z2004⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z5708 u106 106),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z264,Z3808,(R Z6743 u10 10),Z264⟩,⟨(R u57 Z1254 57),(R Z4763 u78 78),Z7576,(R u57 Z1254 57)⟩,⟨Z2213,(R Z5331 u93 93),Z2213,Z2213⟩,⟨(R u64 (R u56 Z2876 56) 64),(R Z5804 u114 114),(R u64 (R u56 Z2876 56) 64),(R u64 (R u56 Z2876 56) 64)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4133 u93 93),Z6941,(R u79 Z532 79)⟩,⟨(R u96 Z1539 96),(R Z4854 u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2353,(R Z5447 u91 91),Z2353,Z2353⟩,⟨Z3060,Z6034,Z3060,Z3060⟩⟩,⟨⟨(R Z780 u15 15),(R Z4344 u91 91),(R Z7108 u10 10),(R Z780 u15 15)⟩,⟨Z1839,(R (R Z5096 u91 91) u114 114),Z1839,Z1839⟩,⟨(R u64 Z2470 64),(R Z5556 u93 93),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3373,Z6246,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3671,Z6554,(R u4 Z148 4)⟩,⟨Z1087,Z4653,Z7412,Z1087⟩,⟨Z2030,(R Z5255 u87 87),Z2030,Z2030⟩,⟨(R u117 Z2737 117),(R Z5731 u127 127),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z334,Z3874,Z6789,Z334⟩,⟨Z1328,(R (R (R Z4783 u78 78) u87 87) u127 127),Z7671,Z1328⟩,⟨Z2239,(R Z5363 u106 106),Z2239,Z2239⟩,⟨(R u121 Z2930 121),Z5830,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4178,Z7023,(R u68 Z590 68)⟩,⟨(R u65 Z1689 65),(R Z4873 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2376,(R Z5479 u91 91),Z2376,Z2376⟩,⟨(R Z3103 u128 128),Z6094,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4410 u93 93),(R Z7132 u10 10),(R u65 Z851 65)⟩,⟨(R u53 Z1881 53),Z5129,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2501 u128 128),(R (R Z5575 u93 93) u114 114),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3446,Z6306,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3727,Z6654,(R u68 Z165 68)⟩,⟨Z1116,(R (R Z4692 u114 114) u127 127),Z7441,Z1116⟩,⟨Z2078,(R (R Z5279 u87 87) u114 114),Z2078,Z2078⟩,⟨(R u56 (R u53 Z2755 53) 56),(R Z5756 u106 106),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3978 u78 78),Z6844,(R u68 Z372 68)⟩,⟨Z1394,(R (R Z4806 u78 78) u91 91),Z7755,Z1394⟩,⟨Z2275,Z5388,Z2275,Z2275⟩,⟨Z2946,(R Z5855 u114 114),Z2946,Z2946⟩⟩,⟨⟨Z666,(R Z4245 u87 87),(R Z7057 u10 10),Z666⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z4892 u78 78) u114 114),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2412,(R (R Z5502 u91 91) u127 127),Z2412,Z2412⟩,⟨(R Z3207 u128 128),(R Z6142 u10 10),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z915 u114 114),Z4493,(R Z7167 u10 10),(R Z915 u114 114)⟩,⟨Z1942,(R Z5154 u106 106),Z1942,Z1942⟩,⟨Z2582,(R Z5664 u106 106),Z2582,Z2582⟩,⟨Z3501,Z6361,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,Z6453,(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R Z4577 u106 106),Z7246,(R u4 Z982 4)⟩,⟨Z1974,(R Z5186 u127 127),Z1974,Z1974⟩,⟨Z2668,Z5688,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z214 65),Z3784,Z6729,(R u65 Z214 65)⟩,⟨(R u56 Z1192 56),(R Z4732 u127 127),Z7508,(R u56 Z1192 56)⟩,⟨(R Z2160 u10 10),(R (R Z5313 u91 91) u93 93),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u53 Z2820 53),(R (R Z5787 u106 106) u127 127),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4037 u78 78),(R Z6898 u10 10),(R Z487 u78 78)⟩,⟨Z1500,(R Z4841 u78 78),Z1500,Z1500⟩,⟨Z2328,(R Z5416 u127 127),Z2328,Z2328⟩,⟨(R u57 Z3012 57),Z5986,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u95 (R u79 Z745 79) 95),Z4301,(R Z7080 u10 10),(R u95 (R u79 Z745 79) 95)⟩,⟨Z1817,Z5079,Z1817,Z1817⟩,⟨Z2458,(R (R Z5541 u93 93) u127 127),Z2458,Z2458⟩,⟨Z3331,Z6194,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3632,Z6518,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1018,(R Z4625 u114 114),Z7341,Z1018⟩,⟨Z2010,(R (R Z5223 u87 87) u93 93),Z2010,Z2010⟩,⟨(R Z2717 u120 120),(R (R Z5716 u106 106) u127 127),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z277,Z3830,Z6751,Z277⟩,⟨Z1288,(R (R Z4768 u78 78) u87 87),Z7621,Z1288⟩,⟨Z2219,(R Z5335 u93 93),Z2219,Z2219⟩,⟨(R u56 Z2882 56),Z5809,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u4 Z554 4),Z4142,Z6964,(R u4 Z554 4)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R Z4859 u78 78) u106 106),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2357,(R Z5452 u91 91),Z2357,Z2357⟩,⟨(R u64 Z3071 64),Z6050,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4361 u91 91),(R Z7113 u10 10),(R Z784 u32 32)⟩,⟨(R u68 Z1854 68),(R Z5104 u93 93),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u64 Z2474 64),(R (R Z5560 u93 93) u114 114),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3384,Z6262,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3679,Z6602,(R u4 Z152 4)⟩,⟨Z1097,Z4668,Z7420,Z1097⟩,⟨(R u56 Z2038 56),(R Z5261 u87 87),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u117 Z2741 117),(R Z5737 u127 127),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3878,Z6796,(R u4 Z341 4)⟩,⟨Z1335,(R Z4788 u78 78),Z7682,Z1335⟩,⟨Z2243,(R Z5372 u127 127),Z2243,Z2243⟩,⟨(R u121 Z2934 121),(R Z5837 u127 127),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z606,(R Z4189 u87 87),(R Z7037 u10 10),Z606⟩,⟨(R u65 Z1700 65),(R (R Z4877 u78 78) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2395 u106 106),(R (R Z5487 u91 91) u127 127),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6110 u10 10),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z877,(R Z4416 u93 93),(R Z7148 u10 10),Z877⟩,⟨(R u117 Z1905 117),Z5133,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2505 u128 128),(R (R Z5580 u93 93) u127 127),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3458,Z6318,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3735,Z6666,(R u68 Z169 68)⟩,⟨Z1122,Z4704,Z7450,Z1122⟩,⟨(R Z2082 u120 120),(R (R Z5286 u87 87) u114 114),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u53 Z2759 53),(R Z5761 u106 106),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z3993 u78 78) u93 93),Z6861,(R u68 Z379 68)⟩,⟨(R Z1415 u32 32),(R (R Z4811 u78 78) u91 91),Z7800,(R Z1415 u32 32)⟩,⟨Z2287,Z5394,Z2287,Z2287⟩,⟨(R u57 Z2951 57),(R (R Z5862 u114 114) u127 127),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z675 u10 10),(R (R Z4250 u87 87) u127 127),(R Z7062 u10 10),(R Z675 u10 10)⟩,⟨Z1782,(R (R Z4897 u78 78) u127 127),Z1782,Z1782⟩,⟨(R Z2423 u15 15),(R Z5521 u93 93),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R Z3237 u31 31),(R Z6153 u10 10),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z932,Z4506,Z7189,Z932⟩,⟨Z1949,Z5162,Z1949,Z1949⟩,⟨Z2618,(R Z5669 u106 106),Z2618,Z2618⟩,⟨Z3530,Z6378,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3582,Z6470,(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R (R Z4586 u106 106) u127 127),Z7279,(R u4 Z989 4)⟩,⟨Z1982,(R Z5197 u87 87),Z1982,Z1982⟩,⟨(R u56 Z2673 56),(R Z5695 u114 114),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨Z228,Z3792,(R Z6734 u10 10),Z228⟩,⟨(R u96 Z1219 96),(R (R Z4754 u78 78) u93 93),Z7520,(R u96 Z1219 96)⟩,⟨Z2194,(R Z5319 u91 91),Z2194,Z2194⟩,⟨(R (R (R Z2857 u87 87) u120 120) u127 127),Z5793,(R (R (R Z2857 u87 87) u120 120) u127 127),(R (R (R Z2857 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4042 u78 78),Z6905,(R (R Z492 u78 78) u106 106)⟩,⟨Z1508,(R Z4846 u78 78),Z1508,Z1508⟩,⟨Z2345,(R (R Z5424 u91 91) u93 93),Z2345,Z2345⟩,⟨(R u121 Z3027 121),Z6002,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4308,(R Z7089 u10 10),(R u79 Z749 79)⟩,⟨(R u4 Z1827 4),Z5086,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u64 Z2462 64),(R (R Z5546 u93 93) u106 106),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3341,Z6214,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3641,Z6537,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),Z4641,Z7358,(R u53 Z1038 53)⟩,⟨Z2021,(R (R Z5230 u87 87) u93 93),Z2021,Z2021⟩,⟨(R u53 Z2725 53),Z5720,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z291,Z3839,Z6764,Z291⟩,⟨(R Z1312 u10 10),(R (R (R Z4774 u78 78) u87 87) u106 106),Z7639,(R Z1312 u10 10)⟩,⟨Z2223,Z5352,Z2223,Z2223⟩,⟨(R u57 Z2918 57),(R Z5817 u114 114),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4157,Z6977,(R u4 Z566 4)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z4863 u78 78) u106 106),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2361,(R (R Z5463 u91 91) u127 127),Z2361,Z2361⟩,⟨Z3092,Z6062,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z793 79),(R Z4373 u93 93),(R Z7118 u10 10),(R u79 Z793 79)⟩,⟨(R u68 Z1862 68),(R Z5108 u93 93),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2484,(R (R Z5565 u93 93) u127 127),Z2484,Z2484⟩,⟨Z3390,Z6278,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3696,Z6614,(R u4 Z156 4)⟩,⟨Z1102,(R Z4674 u114 114),Z7428,Z1102⟩,⟨Z2057,(R (R Z5267 u87 87) u127 127),Z2057,Z2057⟩,⟨(R u117 Z2745 117),Z5744,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3882,Z6819,(R u4 Z351 4)⟩,⟨Z1339,(R Z4792 u78 78),Z7719,Z1339⟩,⟨Z2248,(R (R Z5376 u106 106) u114 114),Z2248,Z2248⟩,⟨(R u121 Z2938 121),(R (R Z5842 u114 114) u127 127),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4209 u87 87),(R Z7042 u10 10),(R u79 Z640 79)⟩,⟨Z1726,(R (R Z4882 u78 78) u127 127),Z1726,Z1726⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5492 u91 91),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3158,(R Z6122 u10 10),Z3158,Z3158⟩⟩,⟨⟨Z888,(R (R Z4420 u93 93) u127 127),(R Z7155 u10 10),Z888⟩,⟨(R u117 Z1913 117),Z5140,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5653 u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3472,Z6334,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3741,Z6679,(R u68 Z173 68)⟩,⟨Z1126,(R Z4708 u127 127),Z7471,Z1126⟩,⟨(R u57 Z2091 57),(R (R Z5291 u87 87) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u53 Z2763 53),(R (R Z5767 u106 106) u127 127),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4009 u78 78) u106 106),Z6872,(R u1 Z401 1)⟩,⟨(R u96 Z1432 96),(R (R (R Z4816 u78 78) u93 93) u106 106),Z7815,(R u96 Z1432 96)⟩,⟨(R Z2292 u106 106),Z5398,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2955 57),(R Z5872 u127 127),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4265,(R Z7066 u10 10),(R u79 Z732 79)⟩,⟨Z1790,(R Z5057 u87 87),Z1790,Z1790⟩,⟨Z2432,(R Z5525 u93 93),Z2432,Z2432⟩,⟨(R u64 (R u56 Z3269 56) 64),(R Z6161 u10 10),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨Z941,(R Z4529 u114 114),Z7198,Z941⟩,⟨Z1959,(R Z5166 u114 114),Z1959,Z1959⟩,⟨Z2639,(R Z5674 u114 114),Z2639,Z2639⟩,⟨Z3538,Z6406,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3550,Z6426,(R u1 Z12 1)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z4552 u127 127),Z7227,(R (R Z968 u87 87) u91 91)⟩,⟨Z1965,Z5175,Z1965,Z1965⟩,⟨Z2658,Z5680,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z186 1),Z3763,Z6694,(R u1 Z186 1)⟩,⟨(R Z1151 u31 31),(R Z4725 u127 127),Z7477,(R Z1151 u31 31)⟩,⟨(R u121 Z2125 121),(R (R Z5300 u87 87) u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u56 (R u53 Z2807 53) 56),(R (R Z5774 u106 106) u114 114),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4021 u78 78),(R Z6888 u10 10),(R u65 Z422 65)⟩,⟨(R u96 Z1439 96),(R (R Z4821 u78 78) u93 93),Z7838,(R u96 Z1439 96)⟩,⟨Z2310,(R Z5405 u114 114),Z2310,Z2310⟩,⟨Z2999,Z5961,Z2999,Z2999⟩⟩,⟨⟨(R u95 (R u79 Z737 79) 95),Z4277,(R Z7072 u10 10),(R u95 (R u79 Z737 79) 95)⟩,⟨Z1803,(R Z5071 u87 87),Z1803,Z1803⟩,⟨(R u79 Z2442 79),(R (R Z5531 u93 93) u127 127),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z6174,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,Z6486,(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R Z4600 u114 114),Z7303,(R u68 Z1006 68)⟩,⟨Z1995,(R Z5205 u87 87),Z1995,Z1995⟩,⟨Z2690,Z5705,Z2690,Z2690⟩⟩,⟨⟨Z250,Z3803,(R Z6740 u10 10),Z250⟩,⟨(R u57 Z1242 57),(R Z4760 u78 78),Z7542,(R u57 Z1242 57)⟩,⟨Z2202,(R Z5328 u93 93),Z2202,Z2202⟩,⟨(R u56 Z2871 56),Z5800,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R Z518 u15 15),Z4125,Z6934,(R Z518 u15 15)⟩,⟨Z1519,(R Z4851 u78 78),Z1519,Z1519⟩,⟨Z2350,(R (R Z5444 u91 91) u106 106),Z2350,Z2350⟩,⟨(R u64 Z3057 64),Z6018,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z771,(R (R Z4329 u91 91) u106 106),(R Z7103 u10 10),Z771⟩,⟨(R u4 Z1836 4),(R Z5093 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2467,(R Z5552 u93 93),Z2467,Z2467⟩,⟨Z3357,Z6234,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3649,Z6546,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,(R Z4650 u114 114),Z7386,Z1076⟩,⟨Z2027,(R Z5250 u87 87),Z2027,Z2027⟩,⟨(R u53 Z2732 53),(R Z5726 u114 114),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z316 79),Z3866,Z6781,(R u79 Z316 79)⟩,⟨Z1322,(R (R Z4779 u78 78) u87 87),Z7660,Z1322⟩,⟨Z2236,(R Z5357 u114 114),Z2236,Z2236⟩,⟨(R u57 Z2927 57),(R Z5825 u114 114),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4166 u114 114),Z7013,(R u68 Z586 68)⟩,⟨(R u96 Z1649 96),(R Z4869 u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2366,(R Z5474 u91 91),Z2366,Z2366⟩,⟨(R Z3100 u128 128),Z6086,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4397 u93 93) u114 114),(R Z7126 u10 10),(R u65 Z843 65)⟩,⟨(R u53 Z1874 53),(R (R Z5114 u93 93) u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2493,(R (R Z5571 u93 93) u127 127),Z2493,Z2493⟩,⟨Z3428,Z6300,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3715,Z6638,(R u68 Z162 68)⟩,⟨Z1113,(R Z4686 u114 114),Z7438,Z1113⟩,⟨Z2067,(R (R Z5274 u87 87) u106 106),Z2067,Z2067⟩,⟨(R u117 Z2752 117),(R Z5752 u127 127),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3906 u87 87),Z6827,(R u68 Z366 68)⟩,⟨(R Z1363 u31 31),(R (R (R Z4799 u78 78) u91 91) u93 93),Z7746,(R Z1363 u31 31)⟩,⟨Z2267,Z5383,Z2267,Z2267⟩,⟨(R u121 Z2943 121),(R Z5851 u127 127),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z660,(R Z4226 u87 87),(R Z7053 u10 10),Z660⟩,⟨(R Z1760 u106 106),(R (R Z4888 u78 78) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2406,(R (R (R Z5498 u91 91) u114 114) u127 127),Z2406,Z2406⟩,⟨Z3204,(R Z6129 u10 10),Z3204,Z3204⟩⟩,⟨⟨Z911,Z4485,(R Z7161 u10 10),Z911⟩,⟨Z1935,(R Z5149 u106 106),Z1935,Z1935⟩,⟨Z2573,Z5660,Z2573,Z2573⟩,⟨Z3496,Z6350,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3569,Z6438,(R u1 Z16 1)⟩,⟨(R u4 Z976 4),(R Z4564 u106 106),Z7236,(R u4 Z976 4)⟩,⟨Z1971,(R Z5181 u114 114),Z1971,Z1971⟩,⟨Z2665,Z5685,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z208 65),Z3780,Z6716,(R u65 Z208 65)⟩,⟨Z1183,(R Z4729 u127 127),Z7484,Z1183⟩,⟨Z2157,(R Z5310 u87 87),Z2157,Z2157⟩,⟨(R u53 Z2817 53),(R Z5781 u106 106),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4028 u78 78) u114 114),(R Z6893 u10 10),(R u65 Z430 65)⟩,⟨(R Z1471 u31 31),(R Z4838 u78 78),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2320,Z5410,Z2320,Z2320⟩,⟨(R u57 Z3003 57),Z5974,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u95 (R u79 Z741 79) 95),(R Z4289 u114 114),(R Z7077 u10 10),(R u95 (R u79 Z741 79) 95)⟩,⟨Z1814,Z5076,Z1814,Z1814⟩,⟨Z2455,(R Z5537 u93 93),Z2455,Z2455⟩,⟨Z3321,Z6186,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3596,Z6506,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),Z4614,Z7332,(R u68 Z1013 68)⟩,⟨Z2007,(R (R Z5214 u87 87) u91 91),Z2007,Z2007⟩,⟨(R (R Z2714 u114 114) u120 120),(R Z5709 u106 106),(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩⟩,⟨⟨Z270,Z3809,(R Z6744 u10 10),Z270⟩,⟨(R u121 Z1270 121),(R Z4765 u78 78),Z7586,(R u121 Z1270 121)⟩,⟨Z2215,(R Z5332 u93 93),Z2215,Z2215⟩,⟨(R u64 (R u56 Z2877 56) 64),(R Z5805 u114 114),(R u64 (R u56 Z2877 56) 64),(R u64 (R u56 Z2877 56) 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4134 u93 93),Z6942,(R Z543 u91 91)⟩,⟨(R u96 Z1541 96),(R Z4856 u78 78),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2354,(R (R Z5448 u91 91) u114 114),Z2354,Z2354⟩,⟨Z3062,Z6042,Z3062,Z3062⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4346 u91 91) u114 114),(R Z7110 u10 10),(R (R Z781 u15 15) u32 32)⟩,⟨(R u68 Z1848 68),(R Z5100 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u64 Z2471 64),(R Z5557 u93 93),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3375,Z6250,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3674,Z6557,(R u4 Z149 4)⟩,⟨Z1088,Z4656,Z7417,Z1088⟩,⟨Z2032,(R Z5256 u87 87),Z2032,Z2032⟩,⟨(R u117 Z2738 117),(R Z5732 u114 114),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3875,Z6790,(R u4 Z335 4)⟩,⟨Z1330,(R (R Z4784 u78 78) u91 91),Z7674,Z1330⟩,⟨Z2240,Z5365,Z2240,Z2240⟩,⟨(R u121 Z2931 121),(R Z5831 u127 127),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4181,Z7025,(R u68 Z592 68)⟩,⟨(R u65 Z1692 65),(R Z4874 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2377,(R (R Z5480 u91 91) u127 127),Z2377,Z2377⟩,⟨(R Z3104 u128 128),(R Z6102 u10 10),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4411 u93 93),(R Z7133 u10 10),(R u65 Z854 65)⟩,⟨(R u53 Z1885 53),Z5130,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2502,(R (R (R Z5576 u93 93) u114 114) u127 127),Z2502,Z2502⟩,⟨Z3451,Z6308,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3729,Z6658,(R u68 Z166 68)⟩,⟨Z1118,Z4697,Z7447,Z1118⟩,⟨(R Z2079 u120 120),(R Z5282 u87 87),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R Z5758 u106 106),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u68 Z373 68),(R Z3985 u78 78),Z6845,(R u68 Z373 68)⟩,⟨Z1396,(R (R (R Z4807 u78 78) u91 91) u114 114),Z7756,Z1396⟩,⟨Z2276,(R Z5389 u127 127),Z2276,Z2276⟩,⟨(R u57 Z2948 57),(R (R Z5856 u114 114) u127 127),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z667,(R Z4246 u87 87),(R Z7058 u10 10),Z667⟩,⟨Z1765,(R (R (R Z4893 u78 78) u114 114) u127 127),Z1765,Z1765⟩,⟨Z2413,(R Z5506 u91 91),Z2413,Z2413⟩,⟨(R Z3208 u128 128),(R Z6146 u10 10),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z916 u114 114),Z4501,(R Z7168 u10 10),(R Z916 u114 114)⟩,⟨Z1945,(R (R Z5156 u106 106) u127 127),Z1945,Z1945⟩,⟨Z2583,(R Z5665 u106 106),Z2583,Z2583⟩,⟨Z3503,Z6362,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,Z6454,(R u65 Z21 65)⟩,⟨(R u4 Z984 4),(R Z4581 u106 106),Z7251,(R u4 Z984 4)⟩,⟨Z1975,Z5190,Z1975,Z1975⟩,⟨Z2670,Z5690,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z218 65),Z3786,(R Z6731 u10 10),(R u65 Z218 65)⟩,⟨(R u56 Z1195 56),(R (R Z4751 u78 78) u87 87),Z7509,(R u56 Z1195 56)⟩,⟨(R Z2161 u10 10),(R Z5315 u91 91),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u53 Z2821 53),(R (R Z5788 u106 106) u127 127),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4038 u78 78),(R Z6899 u10 10),(R (R Z488 u78 78) u106 106)⟩,⟨Z1505,(R Z4842 u78 78),Z1505,Z1505⟩,⟨Z2330,(R Z5417 u127 127),Z2330,Z2330⟩,⟨(R u57 Z3013 57),Z5989,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z746 79),Z4302,(R Z7083 u10 10),(R u79 Z746 79)⟩,⟨Z1818,Z5080,Z1818,Z1818⟩,⟨Z2459,(R (R Z5543 u93 93) u106 106),Z2459,Z2459⟩,⟨Z3333,Z6202,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3633,Z6520,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,Z4629,Z7349,Z1023⟩,⟨Z2012,(R (R Z5224 u87 87) u93 93),Z2012,Z2012⟩,⟨(R (R Z2718 u114 114) u120 120),Z5717,(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩⟩,⟨⟨(R Z279 u78 78),Z3833,Z6752,(R Z279 u78 78)⟩,⟨Z1299,(R (R (R Z4769 u78 78) u87 87) u91 91),Z7635,Z1299⟩,⟨Z2220,(R Z5337 u93 93),Z2220,Z2220⟩,⟨(R u57 Z2914 57),Z5814,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4144,Z6965,(R u4 Z555 4)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z4860 u78 78) u106 106),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2358,(R (R Z5453 u91 91) u127 127),Z2358,Z2358⟩,⟨Z3072,Z6054,Z3072,Z3072⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4362 u91 91),(R Z7114 u10 10),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u68 Z1857 68),(R (R Z5105 u93 93) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2476,(R Z5561 u93 93),Z2476,Z2476⟩,⟨Z3385,Z6266,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3682,Z6606,(R u4 Z153 4)⟩,⟨Z1098,(R Z4670 u127 127),Z7423,Z1098⟩,⟨(R u56 Z2040 56),(R (R Z5262 u87 87) u114 114),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u117 Z2742 117),(R Z5740 u114 114),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3879,Z6803,(R u4 Z345 4)⟩,⟨Z1336,(R (R Z4789 u78 78) u106 106),Z7683,Z1336⟩,⟨Z2244,(R Z5373 u106 106),Z2244,Z2244⟩,⟨(R u121 Z2935 121),(R Z5838 u114 114),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z609,(R Z4190 u87 87),(R Z7038 u10 10),Z609⟩,⟨Z1706,(R Z4878 u78 78),Z1706,Z1706⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z5488 u91 91) u114 114),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6114 u10 10),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z882,(R (R Z4417 u93 93) u127 127),(R Z7150 u10 10),Z882⟩,⟨(R u117 Z1907 117),Z5135,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2506 u128 128),(R Z5584 u93 93),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3469,Z6322,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3737,Z6674,(R u68 Z170 68)⟩,⟨Z1123,(R Z4705 u127 127),Z7451,Z1123⟩,⟨Z2083,(R Z5287 u87 87),Z2083,Z2083⟩,⟨(R u53 Z2760 53),(R (R Z5762 u106 106) u114 114),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z384,(R Z4001 u78 78),Z6866,Z384⟩,⟨(R Z1419 u32 32),(R (R (R Z4812 u78 78) u91 91) u127 127),Z7805,(R Z1419 u32 32)⟩,⟨(R Z2289 u106 106),Z5395,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2952 57),Z5866,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z676,(R (R Z4252 u87 87) u127 127),(R Z7063 u10 10),Z676⟩,⟨Z1787,(R Z4901 u78 78),Z1787,Z1787⟩,⟨Z2428,(R (R Z5522 u93 93) u106 106),Z2428,Z2428⟩,⟨(R u64 Z3265 64),(R Z6154 u10 10),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z935,Z4508,Z7190,Z935⟩,⟨Z1950,Z5163,Z1950,Z1950⟩,⟨Z2623,(R Z5670 u106 106),Z2623,Z2623⟩,⟨Z3531,Z6382,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3583,Z6474,(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R (R Z4588 u106 106) u127 127),Z7280,(R u4 Z990 4)⟩,⟨Z1984,(R (R Z5198 u87 87) u106 106),Z1984,Z1984⟩,⟨(R u56 Z2677 56),(R (R Z5697 u114 114) u127 127),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z242,Z3793,(R Z6735 u10 10),Z242⟩,⟨(R u96 Z1222 96),(R Z4756 u78 78),Z7523,(R u96 Z1222 96)⟩,⟨Z2195,(R Z5320 u91 91),Z2195,Z2195⟩,⟨(R u56 Z2865 56),Z5794,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z493,(R Z4044 u78 78),Z6907,Z493⟩,⟨Z1509,(R Z4847 u78 78),Z1509,Z1509⟩,⟨Z2346,(R (R (R Z5425 u91 91) u93 93) u114 114),Z2346,Z2346⟩,⟨(R u121 Z3028 121),Z6006,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u95 (R u79 Z750 79) 95),(R Z4309 u127 127),(R Z7091 u10 10),(R u95 (R u79 Z750 79) 95)⟩,⟨(R u4 Z1828 4),(R Z5087 u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2463,(R (R Z5548 u93 93) u106 106),Z2463,Z2463⟩,⟨Z3351,Z6218,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3642,Z6538,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),Z4642,Z7360,(R u53 Z1043 53)⟩,⟨Z2022,(R (R Z5232 u87 87) u93 93),Z2022,Z2022⟩,⟨(R u53 Z2726 53),Z5722,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3840,Z6767,(R Z302 u15 15)⟩,⟨(R Z1313 u10 10),(R (R Z4775 u78 78) u87 87),Z7640,(R Z1313 u10 10)⟩,⟨Z2224,(R Z5353 u106 106),Z2224,Z2224⟩,⟨(R u57 Z2920 57),Z5820,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4158,Z6978,(R u68 Z574 68)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R Z4865 u78 78) u106 106),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2362,(R (R Z5466 u91 91) u106 106),Z2362,Z2362⟩,⟨Z3093,Z6070,Z3093,Z3093⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z4381 u93 93) u106 106),(R Z7122 u10 10),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u68 Z1863 68),(R (R Z5109 u93 93) u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2485,(R (R Z5566 u93 93) u114 114),Z2485,Z2485⟩,⟨Z3422,Z6282,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3707,Z6618,(R u4 Z157 4)⟩,⟨Z1103,(R Z4676 u114 114),Z7429,Z1103⟩,⟨Z2058,(R (R Z5268 u87 87) u106 106),Z2058,Z2058⟩,⟨(R u117 Z2747 117),Z5745,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3883,Z6821,(R u4 Z352 4)⟩,⟨Z1340,(R (R Z4793 u78 78) u114 114),Z7720,Z1340⟩,⟨Z2254,(R Z5379 u106 106),Z2254,Z2254⟩,⟨(R u121 Z2939 121),Z5844,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4213 u87 87) u106 106),(R Z7043 u10 10),(R (R Z650 u78 78) u93 93)⟩,⟨Z1729,(R (R Z4883 u78 78) u114 114),Z1729,Z1729⟩,⟨Z2401,(R (R Z5493 u91 91) u127 127),Z2401,Z2401⟩,⟨(R u64 Z3174 64),(R Z6123 u10 10),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z891,(R Z4473 u106 106),(R Z7156 u10 10),Z891⟩,⟨(R u117 Z1914 117),Z5141,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5654,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3475,Z6336,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3754,Z6682,(R u68 Z174 68)⟩,⟨Z1127,Z4721,Z7472,Z1127⟩,⟨(R u57 Z2093 57),(R (R Z5292 u87 87) u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2787 117),(R (R Z5768 u106 106) u114 114),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4012 u78 78) u106 106),Z6878,(R u1 Z402 1)⟩,⟨(R u96 Z1433 96),(R (R Z4817 u78 78) u93 93),Z7827,(R u96 Z1433 96)⟩,⟨Z2293,Z5400,Z2293,Z2293⟩,⟨(R u57 Z2956 57),Z5914,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4266,(R Z7068 u10 10),(R u79 Z733 79)⟩,⟨Z1796,(R (R Z5063 u87 87) u106 106),Z1796,Z1796⟩,⟨(R u79 Z2434 79),(R (R Z5526 u93 93) u114 114),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u64 Z3270 64),(R Z6162 u10 10),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z947,Z4545,Z7199,Z947⟩,⟨Z1961,Z5169,Z1961,Z1961⟩,⟨Z2645,Z5675,Z2645,Z2645⟩,⟨Z3539,Z6409,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3563,Z6430,(R u1 Z13 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4553 u106 106),Z7230,(R (R Z969 u87 87) u91 91)⟩,⟨Z1966,Z5176,Z1966,Z1966⟩,⟨Z2660,(R Z5681 u114 114),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z202 65),Z3775,Z6702,(R u65 Z202 65)⟩,⟨(R Z1153 u31 31),(R Z4726 u127 127),Z7479,(R Z1153 u31 31)⟩,⟨(R u121 Z2126 121),(R (R (R Z5302 u87 87) u114 114) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u56 (R u53 Z2808 53) 56),(R (R Z5776 u106 106) u114 114),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4024 u78 78),(R Z6889 u10 10),(R u65 Z424 65)⟩,⟨(R Z1444 u91 91),(R (R Z4823 u78 78) u93 93),Z7840,(R Z1444 u91 91)⟩,⟨Z2316,(R Z5406 u114 114),Z2316,Z2316⟩,⟨(R u57 Z3000 57),Z5962,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z738 79),Z4281,(R Z7074 u10 10),(R u79 Z738 79)⟩,⟨Z1805,(R (R Z5072 u87 87) u127 127),Z1805,Z1805⟩,⟨(R u79 Z2445 79),(R Z5533 u93 93),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z6176,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,Z6493,(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),Z4604,Z7304,(R u68 Z1008 68)⟩,⟨Z1998,(R Z5206 u87 87),Z1998,Z1998⟩,⟨Z2700,(R Z5706 u127 127),Z2700,Z2700⟩⟩,⟨⟨Z251,Z3805,(R Z6741 u10 10),Z251⟩,⟨(R u57 Z1248 57),(R Z4761 u78 78),Z7567,(R u57 Z1248 57)⟩,⟨Z2207,(R Z5329 u93 93),Z2207,Z2207⟩,⟨(R u64 (R u56 Z2873 56) 64),(R Z5801 u127 127),(R u64 (R u56 Z2873 56) 64),(R u64 (R u56 Z2873 56) 64)⟩⟩,⟨⟨Z523,Z4126,Z6935,Z523⟩,⟨Z1520,(R Z4852 u78 78),Z1520,Z1520⟩,⟨Z2351,(R Z5445 u91 91),Z2351,Z2351⟩,⟨(R u64 Z3058 64),Z6022,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z773,(R Z4333 u91 91),(R Z7104 u10 10),Z773⟩,⟨(R u4 Z1837 4),(R Z5094 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u64 Z2468 64),(R (R Z5553 u93 93) u114 114),(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3359,Z6238,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3651,Z6549,(R u4 Z144 4)⟩,⟨Z1082,(R Z4651 u114 114),Z7399,Z1082⟩,⟨Z2028,(R Z5251 u87 87),Z2028,Z2028⟩,⟨(R u53 Z2735 53),Z5729,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3868,Z6783,(R u79 Z322 79)⟩,⟨Z1325,(R (R Z4781 u78 78) u87 87),Z7661,Z1325⟩,⟨Z2237,Z5360,Z2237,Z2237⟩,⟨(R u57 Z2928 57),(R Z5826 u114 114),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4169,Z7018,(R u68 Z587 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z4870 u78 78) u114 114),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2367,(R Z5476 u91 91),Z2367,Z2367⟩,⟨(R Z3101 u128 128),Z6088,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4400 u93 93) u114 114),(R Z7129 u10 10),(R u65 Z845 65)⟩,⟨(R u53 Z1877 53),Z5127,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2495,(R (R Z5572 u93 93) u114 114),Z2495,Z2495⟩,⟨Z3430,Z6302,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3719,Z6642,(R u68 Z163 68)⟩,⟨Z1114,(R (R Z4689 u114 114) u127 127),Z7439,Z1114⟩,⟨Z2071,(R (R Z5275 u87 87) u106 106),Z2071,Z2071⟩,⟨Z2753,(R Z5754 u106 106),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z367 68),(R Z3914 u91 91),Z6840,(R u68 Z367 68)⟩,⟨(R Z1364 u31 31),(R (R Z4801 u78 78) u91 91),Z7751,(R Z1364 u31 31)⟩,⟨Z2273,(R Z5384 u114 114),Z2273,Z2273⟩,⟨(R u121 Z2944 121),(R Z5852 u127 127),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z661,(R (R Z4230 u87 87) u114 114),(R Z7055 u10 10),Z661⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z4889 u78 78) u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2407,(R Z5500 u91 91),Z2407,Z2407⟩,⟨(R Z3205 u128 128),(R Z6130 u10 10),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z913 u114 114),(R Z4489 u114 114),(R Z7163 u10 10),(R Z913 u114 114)⟩,⟨Z1937,(R Z5150 u106 106),Z1937,Z1937⟩,⟨Z2576,(R Z5662 u127 127),Z2576,Z2576⟩,⟨Z3498,Z6354,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,Z6442,(R u1 Z17 1)⟩,⟨(R u4 Z978 4),(R (R Z4565 u106 106) u114 114),Z7242,(R u4 Z978 4)⟩,⟨Z1972,(R (R Z5182 u114 114) u127 127),Z1972,Z1972⟩,⟨Z2666,(R Z5686 u127 127),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z212 65),Z3782,Z6719,(R u65 Z212 65)⟩,⟨(R u56 Z1186 56),(R Z4730 u127 127),Z7486,(R u56 Z1186 56)⟩,⟨(R Z2158 u10 10),(R (R Z5311 u87 87) u127 127),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u53 Z2818 53),(R (R Z5782 u106 106) u127 127),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4029 u78 78),(R Z6896 u10 10),(R u65 Z431 65)⟩,⟨Z1472,(R (R Z4839 u78 78) u106 106),Z1472,Z1472⟩,⟨Z2321,(R Z5411 u127 127),Z2321,Z2321⟩,⟨(R u57 Z3010 57),Z5978,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4290 u114 114),(R Z7078 u10 10),(R u79 Z742 79)⟩,⟨Z1815,Z5077,Z1815,Z1815⟩,⟨Z2456,(R Z5539 u93 93),Z2456,Z2456⟩,⟨Z3325,Z6190,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3613,Z6510,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),Z4616,Z7337,(R u68 Z1015 68)⟩,⟨Z2008,(R (R Z5220 u87 87) u91 91),Z2008,Z2008⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z5714 u106 106),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨(R Z275 u78 78),Z3823,(R Z6745 u10 10),(R Z275 u78 78)⟩,⟨(R u121 Z1271 121),(R Z4766 u78 78),Z7619,(R u121 Z1271 121)⟩,⟨Z2216,(R Z5333 u93 93),Z2216,Z2216⟩,⟨(R u56 Z2878 56),(R (R Z5806 u114 114) u127 127),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z546,(R Z4136 u93 93),Z6943,Z546⟩,⟨Z1544,(R Z4857 u78 78),Z1544,Z1544⟩,⟨Z2355,(R Z5449 u91 91),Z2355,Z2355⟩,⟨(R u64 Z3069 64),Z6044,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4350 u91 91),(R Z7111 u10 10),(R (R Z782 u15 15) u32 32)⟩,⟨(R u68 Z1851 68),(R (R Z5101 u91 91) u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2472,(R (R Z5558 u93 93) u127 127),Z2472,Z2472⟩,⟨Z3380,Z6253,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3675,Z6561,(R u4 Z150 4)⟩,⟨Z1090,Z4665,Z7418,Z1090⟩,⟨(R u56 Z2033 56),(R (R Z5257 u87 87) u127 127),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u117 Z2739 117),Z5735,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3876,Z6791,(R u4 Z339 4)⟩,⟨Z1331,(R (R Z4785 u78 78) u93 93),Z7675,Z1331⟩,⟨Z2241,Z5366,Z2241,Z2241⟩,⟨(R u121 Z2932 121),Z5835,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z595,Z4182,Z7027,Z595⟩,⟨(R u65 Z1694 65),(R (R Z4875 u78 78) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2382,(R Z5485 u91 91),Z2382,Z2382⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6104 u10 10),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z859,(R Z4413 u93 93),(R Z7134 u10 10),Z859⟩,⟨(R u117 Z1900 117),Z5131,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2503 u128 128),(R Z5578 u93 93),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3454,Z6309,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3732,Z6660,(R u68 Z167 68)⟩,⟨Z1119,Z4701,Z7448,Z1119⟩,⟨(R Z2080 u120 120),(R Z5283 u87 87),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z5759 u106 106),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u68 Z377 68),(R Z3986 u78 78),Z6857,(R u68 Z377 68)⟩,⟨Z1397,(R (R Z4808 u78 78) u91 91),Z7759,Z1397⟩,⟨Z2278,Z5390,Z2278,Z2278⟩,⟨(R u57 Z2949 57),(R Z5860 u114 114),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z668,(R Z4247 u87 87),(R Z7060 u10 10),Z668⟩,⟨Z1770,(R Z4895 u78 78),Z1770,Z1770⟩,⟨Z2415,(R (R Z5507 u91 91) u127 127),Z2415,Z2415⟩,⟨Z3209,(R Z6149 u10 10),Z3209,Z3209⟩⟩,⟨⟨Z917,Z4502,(R Z7170 u10 10),Z917⟩,⟨Z1946,Z5157,Z1946,Z1946⟩,⟨Z2584,(R (R Z5666 u106 106) u114 114),Z2584,Z2584⟩,⟨Z3505,Z6370,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,Z6462,(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R Z4582 u106 106),Z7265,(R u4 Z986 4)⟩,⟨Z1976,(R Z5191 u127 127),Z1976,Z1976⟩,⟨(R u56 Z2671 56),Z5691,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u65 Z219 65),Z3787,(R Z6732 u10 10),(R u65 Z219 65)⟩,⟨(R u56 Z1198 56),(R Z4752 u78 78),Z7510,(R u56 Z1198 56)⟩,⟨(R Z2162 u10 10),(R Z5316 u91 91),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u53 Z2822 53),Z5789,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4040 u78 78),Z6902,(R Z490 u106 106)⟩,⟨Z1506,(R (R Z4843 u78 78) u114 114),Z1506,Z1506⟩,⟨Z2342,(R (R Z5419 u91 91) u93 93),Z2342,Z2342⟩,⟨(R u57 Z3014 57),Z5990,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u95 (R u79 Z747 79) 95),Z4305,(R Z7085 u10 10),(R u95 (R u79 Z747 79) 95)⟩,⟨(R u4 Z1822 4),Z5081,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u64 Z2460 64),(R (R Z5544 u93 93) u106 106),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3337,Z6206,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3635,Z6522,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),Z4637,Z7354,(R u53 Z1027 53)⟩,⟨Z2013,(R (R (R Z5225 u87 87) u93 93) u106 106),Z2013,Z2013⟩,⟨(R u53 Z2722 53),Z5718,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3835,Z6761,(R Z280 u78 78)⟩,⟨Z1310,(R (R (R Z4770 u78 78) u87 87) u93 93),Z7636,Z1310⟩,⟨Z2221,(R Z5338 u93 93),Z2221,Z2221⟩,⟨(R u57 Z2916 57),(R Z5815 u127 127),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4149 u106 106),Z6971,(R u4 Z563 4)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R Z4861 u78 78) u106 106),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2359,(R (R Z5458 u91 91) u114 114),Z2359,Z2359⟩,⟨Z3086,Z6058,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z791 79),(R Z4364 u91 91),(R Z7115 u10 10),(R u79 Z791 79)⟩,⟨(R u68 Z1859 68),(R Z5106 u93 93),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2481,(R Z5563 u93 93),Z2481,Z2481⟩,⟨Z3386,Z6270,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3684,Z6607,(R u4 Z154 4)⟩,⟨Z1100,(R Z4672 u127 127),Z7426,Z1100⟩,⟨(R u56 Z2044 56),(R Z5265 u87 87),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u117 Z2743 117),(R Z5741 u114 114),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3880,Z6813,(R u4 Z346 4)⟩,⟨Z1337,(R Z4790 u78 78),Z7685,Z1337⟩,⟨Z2245,(R Z5374 u106 106),Z2245,Z2245⟩,⟨(R u121 Z2936 121),(R Z5840 u114 114),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4197 u87 87) u93 93),(R Z7040 u10 10),(R Z621 u15 15)⟩,⟨Z1712,(R Z4880 u78 78),Z1712,Z1712⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z5489 u91 91),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6118 u10 10),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z885,(R (R Z4418 u93 93) u127 127),(R Z7152 u10 10),Z885⟩,⟨(R u117 Z1909 117),(R Z5137 u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5585 u93 93) u127 127),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3470,Z6326,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3738,Z6677,(R u68 Z171 68)⟩,⟨Z1124,(R Z4706 u127 127),Z7466,Z1124⟩,⟨(R u57 Z2086 57),(R Z5289 u87 87),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2761 53),(R Z5765 u106 106),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z387,(R Z4004 u78 78),Z6869,Z387⟩,⟨(R Z1420 u32 32),(R (R Z4814 u78 78) u93 93),Z7808,(R Z1420 u32 32)⟩,⟨(R Z2290 u106 106),(R Z5396 u127 127),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2953 57),(R Z5867 u127 127),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z677 u10 10),(R Z4253 u91 91),(R Z7064 u10 10),(R Z677 u10 10)⟩,⟨Z1788,(R (R Z4902 u78 78) u127 127),Z1788,Z1788⟩,⟨Z2429,(R Z5523 u93 93),Z2429,Z2429⟩,⟨(R u64 (R u56 Z3266 56) 64),(R Z6156 u10 10),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨Z938,(R Z4510 u127 127),Z7196,Z938⟩,⟨Z1952,(R Z5164 u127 127),Z1952,Z1952⟩,⟨Z2634,(R (R Z5671 u106 106) u127 127),Z2634,Z2634⟩,⟨Z3533,Z6394,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3585,Z6478,(R u65 Z30 65)⟩,⟨(R u68 Z999 68),Z4589,Z7281,(R u68 Z999 68)⟩,⟨Z1985,(R Z5200 u87 87),Z1985,Z1985⟩,⟨(R u56 Z2678 56),Z5699,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z243,Z3797,(R Z6736 u10 10),Z243⟩,⟨(R (R Z1231 u87 87) u120 120),(R Z4757 u78 78),Z7528,(R (R Z1231 u87 87) u120 120)⟩,⟨Z2196,(R (R Z5321 u91 91) u114 114),Z2196,Z2196⟩,⟨(R u56 Z2866 56),(R Z5795 u127 127),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4046 u78 78) u127 127),Z6910,(R Z514 u15 15)⟩,⟨Z1510,(R (R Z4848 u78 78) u127 127),Z1510,Z1510⟩,⟨Z2347,(R (R Z5426 u91 91) u93 93),Z2347,Z2347⟩,⟨(R u121 Z3039 121),Z6010,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u95 (R u79 Z751 79) 95),(R Z4310 u127 127),(R Z7095 u10 10),(R u95 (R u79 Z751 79) 95)⟩,⟨(R u4 Z1831 4),(R (R Z5088 u91 91) u93 93),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u64 Z2464 64),(R (R Z5549 u93 93) u106 106),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3352,Z6220,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3644,Z6541,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4646 u127 127),Z7375,(R u117 Z1056 117)⟩,⟨Z2024,(R (R Z5233 u87 87) u93 93),Z2024,Z2024⟩,⟨(R u53 Z2728 53),Z5723,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3841,Z6769,(R Z303 u15 15)⟩,⟨(R Z1314 u10 10),(R (R Z4776 u78 78) u87 87),Z7641,(R Z1314 u10 10)⟩,⟨Z2225,Z5354,Z2225,Z2225⟩,⟨(R u57 Z2921 57),Z5821,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4161,Z6986,(R u68 Z580 68)⟩,⟨(R u96 Z1643 96),(R (R Z4866 u78 78) u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2363,(R (R Z5471 u91 91) u106 106),Z2363,Z2363⟩,⟨Z3094,Z6074,Z3094,Z3094⟩⟩,⟨⟨(R u96 Z804 96),(R Z4389 u93 93),(R Z7123 u10 10),(R u96 Z804 96)⟩,⟨(R u68 Z1864 68),(R Z5110 u93 93),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2487,(R Z5567 u93 93),Z2487,Z2487⟩,⟨Z3424,Z6286,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3710,Z6622,(R u4 Z158 4)⟩,⟨Z1105,(R Z4681 u114 114),Z7430,Z1105⟩,⟨Z2060,(R (R Z5269 u87 87) u106 106),Z2060,Z2060⟩,⟨(R u117 Z2748 117),(R Z5746 u127 127),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3884,Z6822,(R u4 Z353 4)⟩,⟨Z1349,(R Z4796 u78 78),Z7723,Z1349⟩,⟨Z2256,(R Z5380 u106 106),Z2256,Z2256⟩,⟨(R u121 Z2940 121),Z5845,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z654,(R (R Z4214 u87 87) u106 106),(R Z7049 u10 10),Z654⟩,⟨Z1734,(R Z4884 u78 78),Z1734,Z1734⟩,⟨Z2402,(R (R Z5494 u91 91) u114 114),Z2402,Z2402⟩,⟨Z3183,(R Z6124 u10 10),Z3183,Z3183⟩⟩,⟨⟨Z892,(R Z4476 u106 106),(R Z7158 u10 10),Z892⟩,⟨(R u117 Z1917 117),Z5145,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5655,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3488,Z6338,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z175,Z3756,Z6689,Z175⟩,⟨Z1128,Z4722,Z7474,Z1128⟩,⟨(R u57 Z2095 57),(R Z5295 u87 87),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2788 117),(R Z5771 u106 106),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4013 u78 78),Z6881,(R u65 Z415 65)⟩,⟨Z1435,(R (R Z4818 u78 78) u93 93),Z7833,Z1435⟩,⟨(R Z2294 u106 106),Z5401,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2973 121),Z5954,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u95 (R u79 Z734 79) 95),(R Z4273 u106 106),(R Z7069 u10 10),(R u95 (R u79 Z734 79) 95)⟩,⟨Z1797,(R Z5065 u87 87),Z1797,Z1797⟩,⟨(R u79 Z2436 79),(R Z5527 u93 93),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R Z6163 u10 10),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z4546,Z7216,(R (R Z964 u87 87) u91 91)⟩,⟨Z1962,(R Z5171 u127 127),Z1962,Z1962⟩,⟨Z2646,Z5677,Z2646,Z2646⟩,⟨Z3540,Z6410,Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36828 ok36828)
