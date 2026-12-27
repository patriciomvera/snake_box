import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s30220 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 16510779576) (lf 548869) (lf 548869)) (node (lf 95119098552483) (lf 837768495797583924) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953559221) (lf 846753702403866636) (lf 12953559221) (lf 12953559221)) (node (lf 104576584825608357357961290) (lf 8117414151631694954518) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 1006739467) (lf 3277089) (lf 1006739467) (lf 1006739467)) (node (lf 12550758563) (lf 1135023663256404052) (lf 12550758563) (lf 12550758563)) (node (lf 14161633475) (lf 1022424878290599968) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 7231970443788607258660) (lf 1876069) (lf 1876069))) (node (node (lf 46732801155093) (lf 3260743) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959857203) (lf 981896874993221678) (lf 3959857203) (lf 3959857203)) (node (lf 1663115) (lf 138001460691006) (lf 1663115) (lf 1663115)) (lf 109412288176133264657432618)) (node (node (lf 10805747853) (lf 3391859) (lf 10805747853) (lf 10805747853)) (node (lf 135802505322647) (lf 1144031965579231290) (lf 135802505322647) (lf 135802505322647)) (node (lf 6107619411) (lf 6936723447322287325198) (lf 6107619411) (lf 6107619411)) (lf 1085497268139327664))) (node (node (node (lf 1597575) (lf 8389369917) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 918834388467810358) (lf 56628003282983) (lf 56628003282983)) (node (lf 4228341807) (lf 1022405086275698708) (lf 4228341807) (lf 4228341807)) (node (lf 68725718605901) (lf 7674566195271317061658) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 9887797121270128132100) (lf 3440941) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 90673421238059478307602444) (lf 139653278654564) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 117111747322053) (lf 1022431475628900388) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003056068993060733092) (lf 7231979452087373643814) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5838921751) (lf 3408215) (lf 5838921751) (lf 5838921751)) (node (lf 33538661834789) (lf 7822257255745224917044) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510062301381) (lf 8117206980551277395980) (lf 121510062301381) (lf 121510062301381)) (lf 1941613)) (node (node (lf 2214813719) (lf 3539325) (lf 2214813719) (lf 2214813719)) (node (lf 101717107974313) (lf 1144040762075037760) (lf 101717107974313) (lf 101717107974313)) (node (lf 46734814781461) (lf 6789122476433113088020) (lf 46734814781461) (lf 46734814781461)) (lf 2007219))) (node (node (node (lf 1613957) (lf 3195139) (lf 1613957) (lf 1613957)) (node (lf 3288670247) (lf 1035930177802911802) (lf 3288670247) (lf 3288670247)) (node (lf 4362592313) (lf 1022405086409916438) (lf 4362592313) (lf 4362592313)) (node (lf 14832804045) (lf 7010555469509138186272) (lf 14832804045) (lf 14832804045))) (node (node (lf 2214731789) (lf 3473719) (lf 2214731789) (lf 2214731789)) (node (lf 26941189316623) (lf 139649519829036) (lf 26941189316623) (lf 26941189316623)) (node (lf 15503794375) (lf 1130507971886301232) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266394278) (lf 7231970454783723536440) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3825410069) (lf 3318163) (lf 3825410069) (lf 3825410069)) (node (lf 134702591025301) (lf 1144031965176578100) (lf 134702591025301) (lf 134702591025301)) (node (lf 14966988943) (lf 7231970430594467725324) (lf 14966988943) (lf 14966988943)) (lf 15906676941)) (node (node (lf 4228046863) (lf 837764097616855084) (lf 4228046863) (lf 4228046863)) (node (lf 94905178124558541550665754) (lf 8855419056655101018196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1098999269653250196) (lf 6493947550754970746902) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 7852564565))) (node (node (node (lf 1106053) (lf 3260685) (lf 1106053) (lf 1106053)) (node (lf 12416589993) (lf 1080969472611582016) (lf 12416589993) (lf 12416589993)) (node (lf 106115691323553) (lf 1022413882771505178) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832771233) (lf 8191345248612301635616) (lf 14832771233) (lf 14832771233))) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 91882494649641645356941328) (lf 1144031964639707180) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 13490512069) (lf 1130512370738184252) (lf 13490512069) (lf 13490512069)) (node (lf 16175145189) (lf 882809986475393086) (lf 16175145189) (lf 16175145189))) (node (node (lf 12550627475) (lf 3260777) (lf 12550627475) (lf 12550627475)) (node (lf 93696104730989123407855654) (lf 8855419040162426601526) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1513271052884082704) (lf 7231817309306648477710) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 1974385)) (node (node (lf 2885984291) (lf 98964972404782) (lf 2885984291) (lf 2885984291)) (node (lf 68723570860085) (lf 9298239996915272777818) (lf 68723570860085) (lf 68723570860085)) (node (lf 135804653068439) (lf 6936714444521079078934) (lf 135804653068439) (lf 135804653068439)) (lf 7986667575)))) (node (node (node (node (lf 155659) (lf 2056315) (lf 155659) (lf 155659)) (node (lf 99517413531813) (lf 954862085975212084) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091061) (lf 1130511268005314572) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825607806998102042) (lf 8117423158830949711894) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 9597722763) (lf 3457315) (lf 9597722763) (lf 9597722763)) (node (lf 26941055131661) (lf 139652204912724) (lf 26941055131661) (lf 26941055131661)) (node (lf 55530505150531) (lf 124805307891744) (lf 55530505150531) (lf 55530505150531)) (node (lf 107598678076773038304280644) (lf 990882084149723172) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10182981059645284720644) (lf 3440973) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3691405331) (lf 1026940568519524398) (lf 3691405331) (lf 3691405331)) (node (lf 44535388921925) (lf 124807723810884) (lf 44535388921925) (lf 44535388921925)) (lf 1941707)) (node (node (lf 14832377997) (lf 3539315) (lf 14832377997) (lf 14832377997)) (node (lf 9076653869361651925142) (lf 8855464078357723643962) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430150867) (lf 7231970431693979353102) (lf 14430150867) (lf 14430150867)) (lf 958515))) (node (node (node (lf 1335443) (lf 1139548161054572732) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1080963975053443126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200686117047) (lf 846758100450377748) (lf 140200686117047) (lf 140200686117047)) (node (lf 16980353243) (lf 7010609509406131847194) (lf 16980353243) (lf 16980353243))) (node (node (lf 112711552835723) (lf 3408175) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511141) (lf 139653412855910) (lf 103915728511141) (lf 103915728511141)) (node (lf 7822338331541218279556) (lf 846767996055027750) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029942616103) (lf 8191183127821809025072) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 118209782145171) (lf 3178841) (lf 118209782145171) (lf 118209782145171)) (node (lf 33538930286613) (lf 1144016572013559860) (lf 33538930286613) (lf 33538930286613)) (node (lf 8707854109071898132676) (lf 6936651388628737638412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7584194605)) (node (node (lf 2214780943) (lf 3277185) (lf 2214780943) (lf 2214780943)) (node (lf 12416639145) (lf 1144030867275546700) (lf 12416639145) (lf 12416639145)) (node (lf 51132995510293) (lf 6936714443421567451156) (lf 51132995510293) (lf 51132995510293)) (lf 2023603))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 3825541157) (lf 139650459451397) (lf 3825541157) (lf 3825541157)) (node (lf 4362575921) (lf 846759199962005526) (lf 4362575921) (lf 4362575921)) (node (lf 6376087639) (lf 8191183119025716002848) (lf 6376087639) (lf 6376087639))) (node (node (lf 5436088337) (lf 3227961) (lf 5436088337) (lf 5436088337)) (node (lf 91277957943850287122169894) (lf 1144013272941756460) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15503909063) (lf 124806381633584) (lf 15503909063) (lf 15503909063)) (node (lf 62129454243941) (lf 8117459206319666413624) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5973155865) (lf 3424613) (lf 5973155865) (lf 5973155865)) (node (lf 9002839869819446395028) (lf 1144039661758087220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14966907023) (lf 5903633721598635327502) (lf 14966907023) (lf 14966907023)) (lf 15906480301)) (node (node (lf 10551960982613441822734) (lf 918828890909671468) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 105016045559963) (lf 9298239993616737894484) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232775721031) (lf 7674539171474529533974) (lf 52232775721031) (lf 52232775721031)) (lf 2007269))) (node (node (node (lf 1646727) (lf 3195157) (lf 1646727) (lf 1646727)) (node (lf 3154485291) (lf 139650862153735) (lf 3154485291) (lf 3154485291)) (node (lf 7121298999747529801888) (lf 1044959918455324698) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 122060556337312) (lf 7010510435711887654948) (lf 122060556337312) (lf 122060556337312))) (node (node (lf 10134659219) (lf 3522881) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 1144039661221216300) (lf 132504104607917) (lf 132504104607917)) (node (lf 15638012101) (lf 103360737509436) (lf 15638012101) (lf 15638012101)) (node (lf 16175145161) (lf 8191345269503022563398) (lf 16175145161) (lf 16175145161))) (node (node (lf 14698373275) (lf 3391851) (lf 14698373275) (lf 14698373275)) (node (lf 105015777091763) (lf 1144046258962169910) (lf 105015777091763) (lf 105015777091763)) (node (lf 16174948557) (lf 6051252710184853962766) (lf 16174948557) (lf 16174948557)) (lf 7584161873)) (node (node (lf 12013838499) (lf 105562176487470) (lf 12013838499) (lf 12013838499)) (node (lf 68723839311917) (lf 9298240002412830916708) (lf 68723839311917) (lf 68723839311917)) (node (lf 1108007568553951382) (lf 8117315072439892623382) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2023639)))) (node (node (node (node (lf 77978150488493595035746308) (lf 2072827) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 1135006071070359604) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356244535) (lf 1130491476929937422) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956933029675210) (lf 8117504223624242528278) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 13624270987) (lf 3260709) (lf 13624270987) (lf 13624270987)) (node (lf 26941055082509) (lf 1135026961791287386) (lf 26941055082509) (lf 26941055082509)) (node (lf 55531042086981) (lf 1022413883442593828) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132901) (lf 7231916401692590342182) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 12147957909) (lf 3211601) (lf 12147957909) (lf 12147957909)) (node (lf 12148170899) (lf 139653412601902) (lf 12148170899) (lf 12148170899)) (node (lf 51132727140421) (lf 124807858028614) (lf 51132727140421) (lf 51132727140421)) (lf 1958091)) (node (node (lf 14832607381) (lf 3187075) (lf 14832607381) (lf 14832607381)) (node (lf 35737953558581) (lf 1144046259230605370) (lf 35737953558581) (lf 35737953558581)) (node (lf 14698602707) (lf 7674701296663068655630) (lf 14698602707) (lf 14698602707)) (lf 811091))) (node (node (node (lf 1089541) (lf 1148555360443547838) (lf 1089541) (lf 1089541)) (node (lf 100616656707747) (lf 139650191646774) (lf 100616656707747) (lf 100616656707747)) (node (lf 1144019871287689398) (lf 1022424877485293588) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 14832853197) (lf 6493992592248802672672) (lf 14832853197) (lf 14832853197))) (node (node (lf 7527046280383705464964) (lf 3309873) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 139654083944560) (lf 130304007577741) (lf 130304007577741)) (node (lf 8412670172896167501956) (lf 1130507971215212582) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214782563847118798886) (lf 8117414165925346115632) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 963870386017198214) (lf 3293529) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 93091568025198314593337364) (lf 8412580087702768582708) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854107422429315212) (lf 6125057699778824273932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8389501005)) (node (node (lf 6375612431) (lf 105562042269703) (lf 6375612431) (lf 6375612431)) (node (lf 12416622745) (lf 1144034165810479180) (lf 12416622745) (lf 12416622745)) (node (lf 117112149942421) (lf 7231970434992514236436) (lf 117112149942421) (lf 117112149942421)) (lf 1859795))) (node (node (node (lf 1630343) (lf 3211529) (lf 1630343) (lf 1630343)) (node (lf 7046897705) (lf 918839886025949248) (lf 7046897705) (lf 7046897705)) (node (lf 4362543137) (lf 1130507970141470742) (lf 4362543137) (lf 4362543137)) (node (lf 1827031) (lf 8117414157129253093408) (lf 1827031) (lf 1827031))) (node (node (lf 11879456911) (lf 3359035) (lf 11879456911) (lf 11879456911)) (node (lf 26941189365801) (lf 8412553061706957799468) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436416071) (lf 846777891659677752) (lf 5436416071) (lf 5436416071)) (node (lf 62129454227497) (lf 7305793462074738245692) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12416393367) (lf 3359079) (lf 12416393367) (lf 12416393367)) (node (lf 34638441930791) (lf 1144052855897817140) (lf 34638441930791) (lf 34638441930791)) (node (lf 1071971074081079438) (lf 7231799294908138962958) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 7584210991)) (node (node (lf 1297071879269580816) (lf 1035922481221517356) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 9224227824150619963546) (lf 1144034166481567830) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 47834326425623) (lf 6936696430122569564182) (lf 47834326425623) (lf 47834326425623)) (lf 16980549845))) (node (node (node (lf 1646725) (lf 3326229) (lf 1646725) (lf 1646725)) (node (lf 3154468899) (lf 1135019265209892940) (lf 3154468899) (lf 3154468899)) (node (lf 869298094524989600) (lf 1022413883174158368) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 827491) (lf 6936768495413189017636) (lf 827491) (lf 827491))) (node (node (lf 10403111059) (lf 3178821) (lf 10403111059) (lf 10403111059)) (node (lf 864788446778294416) (lf 1144052855360946220) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6107521091) (lf 1022438074309378108) (lf 6107521091) (lf 6107521091)) (lf 893003)) (node (node (lf 12684894363) (lf 3539307) (lf 12684894363) (lf 12684894363)) (node (lf 105015777091735) (lf 9298023806540972556346) (lf 105015777091735) (lf 105015777091735)) (node (lf 14027432137) (lf 7010483402019495477262) (lf 14027432137) (lf 14027432137)) (lf 111225344864161882050265136)) (node (node (lf 1351717) (lf 126452763508782) (lf 1351717) (lf 1351717)) (node (lf 106115557187757) (lf 1144052859253260390) (lf 106115557187757) (lf 106115557187757)) (node (lf 12691760790363645214744) (lf 8117360108436166410262) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 17114783927)))) (node (node (node (node (lf 1597573) (lf 2072701) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 139650056749063) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4362592311) (lf 1130507969604599822) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956382669815962) (lf 6493974574551758274586) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1155085) (lf 3227943) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 1035953267547095140) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125907571876035) (lf 1022421580024102948) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307497435301) (lf 7231952430489609371686) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7822230218758660702340) (lf 3375445) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824083) (lf 7084369478396991160372) (lf 12550824083) (lf 12550824083)) (node (lf 100344827939109294114947140) (lf 5903597691702104670220) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2056395)) (node (node (lf 990895282853200020) (lf 3416479) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 94298575369917379513745432) (lf 8855401031261475225664) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14698569875) (lf 5903633724897170210836) (lf 14698569875) (lf 14698569875)) (lf 2023669))) (node (node (node (lf 565253) (lf 25770819696) (lf 565253) (lf 565253)) (node (lf 8486322021408760414342) (lf 954865384510095418) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1581121) (lf 124804502585364) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 7010510433512864399392) (lf 16980353229) (lf 16980353229))) (node (node (lf 1140973581) (lf 3522869) (lf 1140973581) (lf 1140973581)) (node (lf 8707709976289488486540) (lf 139654889250940) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12027736542807803314182) (lf 124805710544934) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407277777063) (lf 8117450194722365145136) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2214797335) (lf 3440987) (lf 2214797335) (lf 2214797335)) (node (lf 99517816152213) (lf 1144026467618357300) (lf 99517816152213) (lf 99517816152213)) (node (lf 14966988999) (lf 6936768482219049484300) (lf 14966988999) (lf 14966988999)) (lf 16980517101)) (node (node (lf 6375563287) (lf 94566925844524) (lf 6375563287) (lf 6375563287)) (node (lf 1531963) (lf 1144046260438564940) (lf 1531963) (lf 1531963)) (node (lf 990909030104334484) (lf 7231979442191768993812) (lf 990909030104334484) (lf 990909030104334484)) (lf 2007157))) (node (node (node (lf 335897) (lf 3326217) (lf 335897) (lf 335897)) (node (lf 15637749927) (lf 981890280809250880) (lf 15637749927) (lf 15637749927)) (node (lf 106115691421873) (lf 1022405086678351898) (lf 106115691421873) (lf 106115691421873)) (node (lf 17114587355) (lf 7674701306558673305632) (lf 17114587355) (lf 17114587355))) (node (node (lf 11879587985) (lf 3506491) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446959) (lf 1144019870011621420) (lf 62126769446959) (lf 62126769446959)) (node (lf 7047028805) (lf 882808887701962812) (lf 7047028805) (lf 7047028805)) (node (lf 15638257893) (lf 8560226102284798001212) (lf 15638257893) (lf 15638257893))) (node (node (lf 1269787) (lf 3539303) (lf 1269787) (lf 1269787)) (node (lf 34638307680295) (lf 1144026467752575030) (lf 34638307680295) (lf 34638307680295)) (node (lf 1712209) (lf 5903651735997144842254) (lf 1712209) (lf 1712209)) (lf 1974511)) (node (node (lf 12953329817) (lf 139649519812613) (lf 12953329817) (lf 12953329817)) (node (lf 35738222026805) (lf 1144052858179518550) (lf 35738222026805) (lf 35738222026805)) (node (lf 103367511432038389123694614) (lf 720658409657204758) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16443416757))) (node (node (node (lf 1384601) (lf 3522847) (lf 1384601) (lf 1384601)) (node (lf 3959775243) (lf 139651667558407) (lf 3959775243) (lf 3959775243)) (node (lf 13356277955) (lf 1022420480244023328) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 8560081973902582349860) (lf 1876195) (lf 1876195))) (node (node (lf 14161240211) (lf 3293509) (lf 14161240211) (lf 14161240211)) (node (lf 1080969475564830864) (lf 1135007169977434158) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 14698520779) (lf 1130531062436134972) (lf 14698520779) (lf 14698520779)) (lf 909387)) (node (node (lf 14832328853) (lf 3441009) (lf 14832328853) (lf 14832328853)) (node (lf 135802102669463) (lf 1144026468021010490) (lf 135802102669463) (lf 135802102669463)) (node (lf 16174948497) (lf 8191075022739054264334) (lf 16174948497) (lf 16174948497)) (lf 1085498367919587536)) (node (node (lf 55528894341157) (lf 17046741038) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685107373) (lf 1022405085738827788) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 7231970436092025864214) (lf 1794139) (lf 1794139)) (lf 16577798329))))) (node (node (node (node (node (lf 90119) (lf 135256306679992) (lf 90119) (lf 90119)) (node (lf 99517413499043) (lf 864790093427638324) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953559213) (lf 1022420478901846028) (lf 12953559213) (lf 12953559213)) (node (lf 104576584825608357357961242) (lf 8191201127926667378710) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 1812045835) (lf 3293473) (lf 1812045835) (lf 1812045835)) (node (lf 12550758539) (lf 139652204494853) (lf 12550758539) (lf 12550758539)) (node (lf 8338874188302428700867) (lf 1022425977802244128) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930430971973) (lf 8117414159328276348964) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 10182836929063844724740) (lf 3293511) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3557187619) (lf 139651667558446) (lf 3557187619) (lf 3557187619)) (node (lf 14698504387) (lf 1044959920871243838) (lf 14698504387) (lf 14698504387)) (lf 1958125)) (node (node (lf 12684894357) (lf 3424627) (lf 12684894357) (lf 12684894357)) (node (lf 135801968320663) (lf 8412697184591615311930) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839151171) (lf 7010555459613533536270) (lf 5839151171) (lf 5839151171)) (lf 974965))) (node (node (node (lf 1204363) (lf 114852565098911132447113276) (lf 1204363) (lf 1204363)) (node (lf 56628540153895) (lf 954863185486839862) (lf 56628540153895) (lf 56628540153895)) (node (lf 4228309039) (lf 1022407285298987028) (lf 4228309039) (lf 4228309039)) (node (lf 68725718556749) (lf 8117288053041151606810) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 9887797121270329483268) (lf 3457325) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318390292645) (lf 1080990363332509798) (lf 97318390292645) (lf 97318390292645)) (node (lf 125907840344261) (lf 124805576327204) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 8117450189224807006246) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 100615582834835) (lf 3424599) (lf 100615582834835) (lf 100615582834835)) (node (lf 33538661834773) (lf 8043618184630142189620) (lf 33538661834773) (lf 33538661834773)) (node (lf 130306155323589) (lf 6936642381429482881036) (lf 130306155323589) (lf 130306155323589)) (lf 7584194661)) (node (node (lf 2214813711) (lf 3383707) (lf 2214813711) (lf 2214813711)) (node (lf 101717107974297) (lf 1144046259633258560) (lf 101717107974297) (lf 101717107974297)) (node (lf 51133264076869) (lf 720657310145576980) (lf 51133264076869) (lf 51133264076869)) (lf 2056439))) (node (node (node (lf 122887) (lf 3227907) (lf 122887) (lf 122887)) (node (lf 3825541159) (lf 1080966174076698682) (lf 3825541159) (lf 3825541159)) (node (lf 4362592305) (lf 1130491477466808342) (lf 4362592305) (lf 4362592305)) (node (lf 16980353237) (lf 8191147090228696973344) (lf 16980353237) (lf 16980353237))) (node (node (lf 3288473613) (lf 3506487) (lf 3288473613) (lf 3288473613)) (node (lf 61027123601455) (lf 6862999537914772619308) (lf 61027123601455) (lf 61027123601455)) (node (lf 14430036163) (lf 1022424879364341808) (lf 14430036163) (lf 14430036163)) (node (lf 9076843046387410583718) (lf 8117414170323392626744) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5972893717) (lf 3514795) (lf 5972893717) (lf 5972893717)) (node (lf 6936804533563976614036) (lf 8855419039062914973748) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14966939847) (lf 7231979437793722482700) (lf 14966939847) (lf 14966939847)) (lf 15906676909)) (node (node (lf 6375530511) (lf 837764097751072812) (lf 6375530511) (lf 6375530511)) (node (lf 94905178124558541550600218) (lf 1144034166347350100) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1761367) (lf 6936669408524805292054) (lf 1761367) (lf 1761367)) (lf 7852564533))) (node (node (node (lf 1187975) (lf 3293453) (lf 1187975) (lf 1187975)) (node (lf 15637815465) (lf 1135012668140126272) (lf 15637815465) (lf 15637815465)) (node (lf 106115557171377) (lf 846761398985261082) (lf 106115557171377) (lf 106115557171377)) (node (lf 14899970256) (lf 6494001601647080685604) (lf 14899970256) (lf 14899970256))) (node (node (lf 1812111379) (lf 3375425) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766697) (lf 8855419034664868462636) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027399367) (lf 936852083230507068) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388489) (lf 8117450202418946539582) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14698111123) (lf 3309929) (lf 14698111123) (lf 14698111123)) (node (lf 93696104730989123407855638) (lf 1144034164334084150) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1513271052884049936) (lf 7674539167076483022862) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 7584211049)) (node (node (lf 87650737709102135901454371) (lf 100064484048942) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723570860077) (lf 1144046261378089050) (lf 68723570860077) (lf 68723570860077)) (node (lf 135804116066455) (lf 8117306065240637866006) (lf 135804116066455) (lf 135804116066455)) (lf 1684411688424226870)))) (node (node (node (node (lf 548875) (lf 1024123) (lf 548875) (lf 548875)) (node (lf 125905692598437) (lf 981883683739484212) (lf 125905692598437) (lf 125905692598437)) (node (lf 16980091053) (lf 1022431474018287628) (lf 16980091053) (lf 16980091053)) (node (lf 122610379350227) (lf 8191210135125922136086) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 10403029131) (lf 3178789) (lf 10403029131) (lf 10403029131)) (node (lf 24741897609229) (lf 139652338728967) (lf 24741897609229) (lf 24741897609229)) (node (lf 55531042021443) (lf 1044959918857977888) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280612) (lf 8560280132286187012132) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 12147925139) (lf 3457357) (lf 12147925139) (lf 12147925139)) (node (lf 12282405043) (lf 1080983764853276718) (lf 12282405043) (lf 12282405043)) (node (lf 51132458688581) (lf 138001863344196) (lf 51132458688581) (lf 51132458688581)) (lf 1941675)) (node (node (lf 14832607393) (lf 3252619) (lf 14832607393) (lf 14832607393)) (node (lf 9076626847213796245654) (lf 1144039662160740410) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698586323) (lf 846754801177296910) (lf 14698586323) (lf 14698586323)) (lf 974947))) (node (node (node (lf 1597587) (lf 1139548160517701820) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 1135007170581987382) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551866551) (lf 1022420479438716948) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810651) (lf 8191201130125690634266) (lf 1810651) (lf 1810651))) (node (node (lf 11611021453) (lf 3440943) (lf 11611021453) (lf 11611021453)) (node (lf 97318390243469) (lf 139653412601863) (lf 97318390243469) (lf 97318390243469)) (node (lf 8412634141899923931268) (lf 1022420480646676518) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 65427989127239) (lf 8560118009296671146032) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 819738705199775878) (lf 3211609) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 31339638464533) (lf 7527136372163099492404) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117504253868195217548) (lf 6051252709085342334988) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8389501029)) (node (node (lf 4228128791) (lf 3309953) (lf 4228128791) (lf 4228128791)) (node (lf 12416639129) (lf 8855401037858544992332) (lf 12416639129) (lf 12416639129)) (node (lf 102762974726248130400632900) (lf 7010501419716539875348) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056419))) (node (node (node (lf 1171591) (lf 3547567) (lf 1171591) (lf 1171591)) (node (lf 7046766629) (lf 139650460065850) (lf 7046766629) (lf 7046766629)) (node (lf 4362575905) (lf 1022420479572934678) (lf 4362575905) (lf 4362575905)) (node (lf 14967070935) (lf 7010609512704666730528) (lf 14967070935) (lf 14967070935))) (node (node (lf 5436219409) (lf 3277113) (lf 5436219409) (lf 5436219409)) (node (lf 91277957943850287122169870) (lf 1144014372453400620) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8486466154191170060422) (lf 990888681689284656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498697) (lf 8560280143281303289912) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 84628054252200188107210772) (lf 3457381) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9002857884217955877012) (lf 1144040761269731380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16040845455) (lf 6493929531958414721038) (lf 16040845455) (lf 16040845455)) (lf 9298240007367613317292)) (node (node (lf 1318945) (lf 954857687928700972) (lf 1318945) (lf 1318945)) (node (lf 105015911211163) (lf 1144046260975435860) (lf 105015911211163) (lf 105015911211163)) (node (lf 65427317923927) (lf 8117261029244364079126) (lf 65427317923927) (lf 65427317923927)) (lf 2007253))) (node (node (node (lf 1187973) (lf 3227925) (lf 1187973) (lf 1187973)) (node (lf 3020251171) (lf 139650862735424) (lf 3020251171) (lf 3020251171)) (node (lf 869299194305118368) (lf 1022407286104293408) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 14899871904) (lf 7231871364596804927524) (lf 14899871904) (lf 14899871904))) (node (node (lf 10403094675) (lf 3547567) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 1144040760732860460) (lf 132503030833297) (lf 132503030833297)) (node (lf 15638077641) (lf 124807186939964) (lf 15638077641) (lf 15638077641)) (node (lf 16175145129) (lf 8560280156475442823248) (lf 16175145129) (lf 16175145129))) (node (node (lf 981886983751221386) (lf 3441003) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 101717107957927) (lf 1144052856032034870) (lf 101717107957927) (lf 101717107957927)) (node (lf 1712329) (lf 6493974567954688507918) (lf 1712329) (lf 1712329)) (lf 7584161841)) (node (node (lf 11476983971) (lf 112159112134702) (lf 11476983971) (lf 11476983971)) (node (lf 68723570810925) (lf 1144046262049177700) (lf 68723570810925) (lf 68723570810925)) (node (lf 1108003719927611542) (lf 8191102048734865047574) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023607)))) (node (node (node (node (lf 1138821) (lf 2089211) (lf 1138821) (lf 1138821)) (node (lf 8412490009117514285188) (lf 1135006071204577332) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356244527) (lf 846754801915494414) (lf 35738356244527) (lf 35738356244527)) (node (lf 9224371956933029675162) (lf 990874387568328726) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 11476885643) (lf 3309861) (lf 11476885643) (lf 11476885643)) (node (lf 33538393350157) (lf 1135026961925505114) (lf 33538393350157) (lf 33538393350157)) (node (lf 97926090784102505085681668) (lf 846766896543399972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705812644037) (lf 8117360117232259432486) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 14295441557) (lf 3244369) (lf 14295441557) (lf 14295441557)) (node (lf 12550856883) (lf 1135039055815114798) (lf 12550856883) (lf 12550856883)) (node (lf 44535388872717) (lf 138001997561926) (lf 44535388872717) (lf 44535388872717)) (lf 1958059)) (node (node (lf 14832607373) (lf 3219847) (lf 14832607373) (lf 14832607373)) (node (lf 31339772813353) (lf 1144052856300470330) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430134467) (lf 8117423154432903200782) (lf 14430134467) (lf 14430134467)) (lf 811059))) (node (node (node (lf 106501) (lf 1148555359906676926) (lf 106501) (lf 106501)) (node (lf 127005875298467) (lf 864793391962521658) (lf 127005875298467) (lf 127005875298467)) (node (lf 139650863194298) (lf 1130511268542185492) (lf 139650863194298) (lf 139650863194298)) (node (lf 14832804045) (lf 6936714450018637217824) (lf 14832804045) (lf 14832804045))) (node (node (lf 1171471) (lf 3375413) (lf 1171471) (lf 1171471)) (node (lf 6936768500368374268044) (lf 139654083772423) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1630279) (lf 1022424878693253158) (lf 1630279) (lf 1630279)) (node (lf 108202919607636519910162470) (lf 8560136023695180660784) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 963870385950048390) (lf 3342681) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93091568025196665124454420) (lf 9298023803242437673012) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8707854109071898083468) (lf 6936714439023520940044) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8389500973)) (node (node (lf 6375858209) (lf 112159112134663) (lf 6375858209) (lf 6375858209)) (node (lf 12953526441) (lf 9298185946023162839116) (lf 12953526441) (lf 12953526441)) (node (lf 134705007206597) (lf 846758099712180244) (lf 134705007206597) (lf 134705007206597)) (lf 1859763))) (node (node (node (lf 204817) (lf 3227913) (lf 204817) (lf 204817)) (node (lf 11342766245) (lf 918839886160166976) (lf 11342766245) (lf 11342766245)) (node (lf 4362477601) (lf 1130517865746268182) (lf 4362477601) (lf 4362477601)) (node (lf 17114587351) (lf 8191201133424225517600) (lf 17114587351) (lf 17114587351))) (node (node (lf 14026940559) (lf 3391803) (lf 14026940559) (lf 14026940559)) (node (lf 35737416622125) (lf 9297996777246626889772) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973286983) (lf 855787289937690684) (lf 5973286983) (lf 5973286983)) (node (lf 108807456308923179341512744) (lf 882808886963765308) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12416393365) (lf 3408231) (lf 12416393365) (lf 12416393365)) (node (lf 65425170178103) (lf 9297996782744185028662) (lf 65425170178103) (lf 65425170178103)) (node (lf 1071978771065159822) (lf 7674521152677973508110) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 7449927727)) (node (node (lf 1319065) (lf 1080958477495304236) (lf 1319065) (lf 1319065)) (node (lf 9224218816401005428890) (lf 1144039664039788630) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 65427317907527) (lf 7010483406417541988374) (lf 65427317907527) (lf 65427317907527)) (lf 16980549813))) (node (node (node (lf 1253521) (lf 3408153) (lf 1253521) (lf 1253521)) (node (lf 3959808043) (lf 1135019265344110668) (lf 3959808043) (lf 3959808043)) (node (lf 1597507) (lf 1130500274231050272) (lf 1597507) (lf 1597507)) (node (lf 843875) (lf 7231916400593078714404) (lf 843875) (lf 843875))) (node (node (lf 12013723795) (lf 3195205) (lf 12013723795) (lf 12013723795)) (node (lf 1080969475564863656) (lf 981883680853491758) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6107521035) (lf 999902478013808700) (lf 6107521035) (lf 6107521035)) (lf 892971)) (node (node (lf 14832378011) (lf 3285391) (lf 14832378011) (lf 14832378011)) (node (lf 135802505339063) (lf 1144019870951145530) (lf 135802505339063) (lf 135802505339063)) (node (lf 16174948557) (lf 7231844330904412749838) (lf 16174948557) (lf 16174948557)) (lf 132507192074449)) (node (node (lf 55528894275619) (lf 131950321729582) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953559227) (lf 1144052859924349040) (lf 12953559227) (lf 12953559227)) (node (lf 12691760790363645214744) (lf 6936804516513626652694) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 16577781975)))) (node (node (node (node (lf 1138823) (lf 8389566557) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 139650057429044) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 1022424877082640398) (lf 4362592303) (lf 4362592303)) (node (lf 1810525) (lf 6936696432321592819738) (lf 1810525) (lf 1810525))) (node (node (lf 42334217707533) (lf 3309863) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421184014633310388236) (lf 1035953267681312868) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 117111747289283) (lf 1130507971080994852) (lf 117111747289283) (lf 117111747289283)) (node (lf 134705543946405) (lf 8560118003799113007142) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1237015) (lf 3424597) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 1144014372990271540) (lf 1482805) (lf 1482805)) (node (lf 100344827939109294114947084) (lf 6051171644292049518604) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2056363)) (node (node (lf 990895282853200012) (lf 3441021) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 11511025036863824265240) (lf 1144031965981884480) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8043744303020015894674) (lf 6789077440436839301140) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056437))) (node (node (node (lf 1155205) (lf 25770819648) (lf 1155205) (lf 1155205)) (node (lf 1035927981128999046) (lf 981886982274367546) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 4362592317) (lf 1022438071625023508) (lf 4362592317) (lf 4362592317)) (node (lf 1810637) (lf 7231871362397781671968) (lf 1810637) (lf 1810637))) (node (node (lf 2214731791) (lf 3359031) (lf 2214731791) (lf 2214731791)) (node (lf 8707709974640019669132) (lf 139654889177095) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 98531217821732469624815622) (lf 846773493613166640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 8117504237917893689392) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3825410071) (lf 3473755) (lf 3825410071) (lf 3825410071)) (node (lf 103916265447589) (lf 8412670159695316156468) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040730823) (lf 7231916387398939181068) (lf 16040730823) (lf 16040730823)) (lf 16175177933)) (node (node (lf 4228079631) (lf 94567060062252) (lf 4228079631) (lf 4228079631)) (node (lf 33539064487979) (lf 1144052857508429900) (lf 33539064487979) (lf 33539064487979)) (node (lf 1098999269653364884) (lf 7674728321559367811092) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8389566565))) (node (node (node (lf 598041) (lf 3178765) (lf 598041) (lf 598041)) (node (lf 11879653541) (lf 1026926277083037760) (lf 11879653541) (lf 11879653541)) (node (lf 106115691421857) (lf 1130491477735243802) (lf 106115691421857) (lf 106115691421857)) (node (lf 14967087313) (lf 8117423164328507850784) (lf 14967087313) (lf 14967087313))) (node (node (lf 14027071633) (lf 3522875) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672361) (lf 9298077842039919706156) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973352521) (lf 1022424880169648188) (lf 5973352521) (lf 5973352521)) (node (lf 16175145191) (lf 990895278289256508) (lf 16175145191) (lf 16175145191))) (node (node (lf 6107389979) (lf 3178857) (lf 6107389979) (lf 6107389979)) (node (lf 34638307581975) (lf 8855392018564662329398) (lf 34638307581975) (lf 34638307581975)) (node (lf 62127843418185) (lf 6493947546356924235790) (lf 62127843418185) (lf 62127843418185)) (lf 17114718439)) (node (node (lf 12953329809) (lf 139649520541740) (lf 12953329809) (lf 12953329809)) (node (lf 35738222026797) (lf 1144039664308224090) (lf 35738222026797) (lf 35738222026797)) (node (lf 122609976631447) (lf 8117288050842128351254) (lf 122609976631447) (lf 122609976631447)) (lf 2023543))) (node (node (node (lf 1646745) (lf 3178785) (lf 1646745) (lf 1646745)) (node (lf 11611234467) (lf 139651668041804) (lf 11611234467) (lf 11611234467)) (node (lf 13624713411) (lf 1130506871300915232) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 6936804524210208047140) (lf 1892579) (lf 1892579))) (node (node (lf 7748434236364146507923) (lf 3342661) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855301943827363070096) (lf 139650190983214) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 13758980235) (lf 1022424880303865918) (lf 13758980235) (lf 13758980235)) (lf 811083)) (node (node (lf 12684845197) (lf 3457393) (lf 12684845197) (lf 12684845197)) (node (lf 105015642841239) (lf 8855392020763685584954) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728595) (lf 6125057700878335901710) (lf 1728595) (lf 1728595)) (lf 1085498367919587504)) (node (node (lf 88253503491431971867082756) (lf 17046028295) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100906021037) (lf 1022407284762116108) (lf 139100906021037) (lf 139100906021037)) (node (lf 52233044189267) (lf 7305757412386998288406) (lf 52233044189267) (lf 52233044189267)) (lf 16443580601))))) (node (node (node (node (node (lf 155655) (lf 16510681272) (lf 155655) (lf 155655)) (node (lf 125905692565667) (lf 864790093561856052) (lf 125905692565667) (lf 125905692565667)) (node (lf 16980123837) (lf 1130507969470382092) (lf 16980123837) (lf 16980123837)) (node (lf 104576584825608357357895706) (lf 8560136009401529499670) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 2885787659) (lf 3359011) (lf 2885787659) (lf 2885787659)) (node (lf 837764100167843978) (lf 139652204896340) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1613893) (lf 1022431475360464928) (lf 1613893) (lf 1613893)) (node (lf 59930430971941) (lf 7231979450987862016036) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 10182981044251920580612) (lf 3342663) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3557187603) (lf 139652204494894) (lf 3557187603) (lf 3557187603)) (node (lf 14698504331) (lf 1022425980218163268) (lf 14698504331) (lf 14698504331)) (lf 1941731)) (node (node (lf 14832378005) (lf 3473779) (lf 14832378005) (lf 14832378005)) (node (lf 7010591510958326464662) (lf 8855419042361449857082) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107586627) (lf 6936804512115580141582) (lf 6107586627) (lf 6107586627)) (lf 958563))) (node (node (node (lf 1335435) (lf 1139548161054703836) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 1026920779524898870) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691405495) (lf 1022408384810631188) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832853205) (lf 8191075029336124031002) (lf 14832853205) (lf 14832853205))) (node (node (lf 11610988683) (lf 3522861) (lf 11610988683) (lf 11610988683)) (node (lf 103915728511147) (lf 1135033558861054054) (lf 103915728511147) (lf 103915728511147)) (node (lf 125908377215173) (lf 1044959919126413348) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 6936804530807277813808) (lf 1892455) (lf 1892455))) (node (node (lf 118207768879251) (lf 3473751) (lf 118207768879251) (lf 118207768879251)) (node (lf 29140480991253) (lf 8855274923874838855732) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724033677) (lf 7231790286609372577804) (lf 114912724033677) (lf 114912724033677)) (lf 8389533805)) (node (node (lf 4228128795) (lf 3178881) (lf 4228128795) (lf 4228128795)) (node (lf 12416639157) (lf 1144052856703123520) (lf 12416639157) (lf 12416639157)) (node (lf 51133264076821) (lf 6125057704176870785044) (lf 51133264076821) (lf 51133264076821)) (lf 2023651))) (node (node (node (lf 188423) (lf 3260675) (lf 188423) (lf 188423)) (node (lf 7046766631) (lf 1135009369605242938) (lf 7046766631) (lf 7046766631)) (node (lf 4362592289) (lf 792716004433461270) (lf 4362592289) (lf 4362592289)) (node (lf 16980353229) (lf 6936804522011184791584) (lf 16980353229) (lf 16980353229))) (node (node (lf 5435957261) (lf 3522871) (lf 5435957261) (lf 5435957261)) (node (lf 34637770711055) (lf 7084360466799689891884) (lf 34637770711055) (lf 34637770711055)) (node (lf 15503777987) (lf 882802292242808880) (lf 15503777987) (lf 15503777987)) (node (lf 9076870067985174806694) (lf 8560136028093227171896) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3825475609) (lf 3375461) (lf 3825475609) (lf 3825475609)) (node (lf 9002857885867424759972) (lf 1144034164199866420) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14966939791) (lf 6789068429939049660430) (lf 14966939791) (lf 14966939791)) (lf 16980484301)) (node (node (lf 10551960982613844508694) (lf 864785695381127212) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 94905178115550791936065562) (lf 1144039663905570900) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232775721043) (lf 7010456384819777716246) (lf 52232775721043) (lf 52232775721043)) (lf 7852433461))) (node (node (node (lf 1253511) (lf 3326221) (lf 1253511) (lf 1253511)) (node (lf 15637881001) (lf 1135012668274344000) (lf 15637881001) (lf 15637881001)) (node (lf 106115557171361) (lf 1022420479841370138) (lf 106115557171361) (lf 106115557171361)) (node (lf 122060556337312) (lf 6789149506826970382372) (lf 122060556337312) (lf 122060556337312))) (node (node (lf 5570207763) (lf 3408193) (lf 5570207763) (lf 5570207763)) (node (lf 132503030833321) (lf 1144034163662995500) (lf 132503030833321) (lf 132503030833321)) (node (lf 15638012103) (lf 1022431477239513148) (lf 15638012103) (lf 15638012103)) (node (lf 15638241481) (lf 8117459212916736180292) (lf 15638241481) (lf 15638241481))) (node (node (lf 12550627467) (lf 3342697) (lf 12550627467) (lf 12550627467)) (node (lf 93696104730989123407757334) (lf 1144039661892304950) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12396716465226405969936) (lf 8117261024846317568014) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 62129856913489)) (node (node (lf 11208532131) (lf 102263507337262) (lf 11208532131) (lf 11208532131)) (node (lf 35738221977645) (lf 1144052858447954010) (lf 35738221977645) (lf 35738221977645)) (node (lf 1108007568553951430) (lf 7231871356900223533078) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2089207)))) (node (node (node (node (lf 286739) (lf 1007707) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 1026919680013271092) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808194401697964) (lf 1044959917515800588) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 122610379350171) (lf 8191237156723686408214) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 10403045515) (lf 3195173) (lf 10403045515) (lf 10403045515)) (node (lf 33538124898317) (lf 139652339130454) (lf 33538124898317) (lf 33538124898317)) (node (lf 55530505183301) (lf 1022408385884373028) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076771388835266596) (lf 6789194543922755797030) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14295408787) (lf 3490125) (lf 14295408787) (lf 14295408787)) (node (lf 12550840499) (lf 139652607197230) (lf 12550840499) (lf 12550840499)) (node (lf 42336231399437) (lf 1044959921273897028) (lf 42336231399437) (lf 42336231399437)) (lf 1958115)) (node (node (lf 12684796045) (lf 3309943) (lf 12684796045) (lf 12684796045)) (node (lf 9076653869361651826838) (lf 1144040761672384570) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916739) (lf 8117414147233648443406) (lf 14295916739) (lf 14295916739)) (lf 974931))) (node (node (node (lf 1597603) (lf 1148555360443678942) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 1135007170716205110) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 105565935583414) (lf 1022421578950361108) (lf 105565935583414) (lf 105565935583414)) (node (lf 121510733455565) (lf 990876586591584282) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 13758505101) (lf 3457327) (lf 13758505101) (lf 13758505101)) (node (lf 130304007577765) (lf 139653412872294) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412670170696942895236) (lf 1130506871703568422) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 65427989127207) (lf 7231970450385677025328) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 963853893275631750) (lf 3227993) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33538661720085) (lf 7896071253637961613364) (lf 33538661720085) (lf 33538661720085)) (node (lf 8707800064226900869260) (lf 6936696424625011425292) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7315693645)) (node (node (lf 6375612439) (lf 100064484048903) (lf 6375612439) (lf 6375612439)) (node (lf 12953526453) (lf 1144031966787190860) (lf 12953526453) (lf 12953526453)) (node (lf 102762974726246480931749908) (lf 6936768486617095995412) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2056403))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 3825606697) (lf 139650459451399) (lf 3825606697) (lf 3825606697)) (node (lf 35737953509409) (lf 1130506870629826582) (lf 35737953509409) (lf 35737953509409)) (node (lf 1827035) (lf 7231970441589584003104) (lf 1827035) (lf 1827035))) (node (node (lf 9731956877) (lf 3309881) (lf 9731956877) (lf 9731956877)) (node (lf 91277957943850287122137102) (lf 7084387488397454164012) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1646665) (lf 1022438073504071728) (lf 1646665) (lf 1646665)) (node (lf 62129454243881) (lf 7231979464182001549372) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10268893333) (lf 3506533) (lf 10268893333) (lf 10268893333)) (node (lf 9002857885867424645268) (lf 9298239976024551850036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1071978771065159878) (lf 6936651389728249266190) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 1957999)) (node (node (lf 4362346521) (lf 981879285692973100) (lf 4362346521) (lf 4362346521)) (node (lf 9224227824150620029098) (lf 1144052858045300820) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232775720983) (lf 8191048005539336503318) (lf 52232775720983) (lf 52232775720983)) (lf 2007221))) (node (node (node (lf 1253509) (lf 3277077) (lf 1253509) (lf 1253509)) (node (lf 3959791659) (lf 954875280114745420) (lf 3959791659) (lf 3959791659)) (node (lf 869299194305052832) (lf 1022408385615937568) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 14765654176) (lf 8117315080136474017828) (lf 14765654176) (lf 14765654176))) (node (node (lf 12013707411) (lf 3359043) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607913) (lf 9298239971626505338924) (lf 132504104607913) (lf 132504104607913)) (node (lf 1663051) (lf 138001326473276) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 999920069864292440) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10805797013) (lf 3457387) (lf 10805797013) (lf 10805797013)) (node (lf 101717107957911) (lf 7527136375461634375738) (lf 101717107957911) (lf 101717107957911)) (node (lf 1974481) (lf 6789122473134578204686) (lf 1974481) (lf 1974481)) (lf 62129454063665)) (node (node (lf 12013887651) (lf 116557158711342) (lf 12013887651) (lf 12013887651)) (node (lf 11658630518499585720364) (lf 1144052859119042660) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1108007568553853078) (lf 6936768487716607623190) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17114783975)))) (node (node (node (node (lf 1204357) (lf 2056411) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 139650056749061) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592315) (lf 1022420479036063758) (lf 4362592315) (lf 4362592315)) (node (lf 9224371956933029609626) (lf 8191345243114743496726) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 13624369291) (lf 3162407) (lf 13624369291) (lf 13624369291)) (node (lf 33538124849165) (lf 139652607549530) (lf 33538124849165) (lf 33538124849165)) (node (lf 97926681079912863791333380) (lf 1022420480512458788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644005) (lf 8560081975002093977638) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 117110136316053) (lf 3260753) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388643) (lf 139654083772462) (lf 12282388643) (lf 12282388643)) (node (lf 51132727140365) (lf 124808529117264) (lf 51132727140365) (lf 51132727140365)) (lf 1859787)) (node (node (lf 846764701211852940) (lf 3375485) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 35737953542185) (lf 1144026468423663680) (lf 35737953542185) (lf 35737953542185)) (node (lf 14430134419) (lf 990869989521817614) (lf 14430134419) (lf 14430134419)) (lf 679987))) (node (node (node (lf 172037) (lf 9408965512754617893054) (lf 172037) (lf 172037)) (node (lf 819747502366670982) (lf 864793392096739386) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 139650863194294) (lf 1022425976996937748) (lf 139650863194294) (lf 139650863194294)) (node (lf 16980353237) (lf 7231862355198526914592) (lf 16980353237) (lf 16980353237))) (node (node (lf 79174434898054) (lf 3424565) (lf 79174434898054) (lf 79174434898054)) (node (lf 8707709976289488486564) (lf 139654083960944) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 56630687883331) (lf 1022425978204897318) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563297027211302) (lf 8117423173124600873008) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1253401) (lf 3359067) (lf 1253401) (lf 1253401)) (node (lf 101716973740197) (lf 1144019870548492340) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027415751) (lf 7010501415318493364236) (lf 14027415751) (lf 14027415751)) (lf 7315497005)) (node (node (lf 1812127759) (lf 138547391594503) (lf 1812127759) (lf 1812127759)) (node (lf 12953526425) (lf 1144039663368699980) (lf 12953526425) (lf 12953526425)) (node (lf 134704470204565) (lf 8117414150532183326740) (lf 134704470204565) (lf 134704470204565)) (lf 1728691))) (node (node (node (lf 335889) (lf 3260681) (lf 335889) (lf 335889)) (node (lf 11879653543) (lf 954868683044978752) (lf 11879653543) (lf 11879653543)) (node (lf 96716463925156082222497824) (lf 990874388038123542) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 2089183) (lf 8560136014899087638560) (lf 2089183) (lf 2089183))) (node (node (lf 11879456909) (lf 3440955) (lf 11879456909) (lf 11879456909)) (node (lf 26941189365777) (lf 1144016571476688940) (lf 26941189365777) (lf 26941189365777)) (node (lf 5436416069) (lf 1022421581634715708) (lf 5436416069) (lf 5436416069)) (node (lf 13282128667113555558440) (lf 8117450201319434911804) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12416458905) (lf 3424615) (lf 12416458905) (lf 12416458905)) (node (lf 31339772698647) (lf 1144016572147777590) (lf 31339772698647) (lf 31339772698647)) (node (lf 1071978771065127054) (lf 8117243010447808053262) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 16175194343)) (node (node (lf 1319057) (lf 1135001673023848492) (lf 1319057) (lf 1319057)) (node (lf 9224227823600260169882) (lf 1144040763551432790) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232641372183) (lf 7231844335302459260950) (lf 52232641372183) (lf 52232641372183)) (lf 16443547861))) (node (node (node (lf 1384593) (lf 3408159) (lf 1384593) (lf 1384593)) (node (lf 3154468875) (lf 139651667558405) (lf 3154468875) (lf 3154468875)) (node (lf 4765294659) (lf 1130504672277626912) (lf 4765294659) (lf 4765294659)) (node (lf 811075) (lf 7674638258362913259556) (lf 811075) (lf 811075))) (node (node (lf 14161207443) (lf 3227973) (lf 14161207443) (lf 14161207443)) (node (lf 1080961228892078224) (lf 1026919677798285358) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1679563) (lf 1044938474623098940) (lf 1679563) (lf 1679563)) (lf 909411)) (node (node (lf 10403094669) (lf 3375473) (lf 10403094669) (lf 10403094669)) (node (lf 101717107859607) (lf 8043699252721969889338) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027432081) (lf 7674566188674247294990) (lf 14027432081) (lf 14027432081)) (lf 132507057856689)) (node (node (lf 55528357437477) (lf 138547391594542) (lf 55528357437477) (lf 55528357437477)) (node (lf 103916399665325) (lf 138001326563388) (lf 103916399665325) (lf 103916399665325)) (node (lf 1549287205854838808) (lf 8117396137233185439766) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 16577781943)))) (node (node (node (node (lf 1204359) (lf 8389566525) (lf 1204359) (lf 1204359)) (node (lf 30239321546787) (lf 837769595174993974) (lf 30239321546787) (lf 30239321546787)) (node (lf 34638576148527) (lf 1130517865209397262) (lf 34638576148527) (lf 34638576148527)) (node (lf 51133398294605) (lf 7010483408616565243930) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 9887652990688889487364) (lf 3326247) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90673421238059478307651596) (lf 1135032459349426276) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 125907840311491) (lf 1022424878559035428) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229124) (lf 7010609516003201613862) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5838675991) (lf 3473749) (lf 5838675991) (lf 5838675991)) (node (lf 33538930286643) (lf 7084387492795500675124) (lf 33538930286643) (lf 33538930286643)) (node (lf 100344827939107644646129676) (lf 6936615359831718608908) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1663147)) (node (node (lf 990895282450497676) (lf 3473789) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 11511056563710617518104) (lf 1144034165005172800) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1744981) (lf 6936651393026784149524) (lf 1744981) (lf 1744981)) (lf 2007267))) (node (node (node (lf 1220741) (lf 25770721344) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 1026922978548154426) (lf 1384489) (lf 1384489)) (node (lf 35738356228145) (lf 1022439171136667668) (lf 35738356228145) (lf 35738356228145)) (node (lf 2072797) (lf 6789194540624220913696) (lf 2072797) (lf 2072797))) (node (node (lf 3288473615) (lf 3408183) (lf 3288473615) (lf 3288473615)) (node (lf 8707709976289488437388) (lf 139654889267324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12027736550504451858438) (lf 1022420481317765168) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 131407143297191) (lf 990888681219489840) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5972893719) (lf 3490139) (lf 5972893719) (lf 5972893719)) (node (lf 103916265447573) (lf 8855392017465150701620) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027382927) (lf 7674638245168773726220) (lf 14027382927) (lf 14027382927)) (lf 16175177901)) (node (node (lf 6375563279) (lf 810742499852582956) (lf 6375563279) (lf 6375563279)) (node (lf 34638576050203) (lf 8855401042256591503444) (lf 34638576050203) (lf 34638576050203)) (node (lf 1098995421161226388) (lf 882786896731209748) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8389566549))) (node (node (node (lf 598057) (lf 3195149) (lf 598057) (lf 598057)) (node (lf 12416524453) (lf 1035933476337795136) (lf 12416524453) (lf 12416524453)) (node (lf 106115691389105) (lf 1022407285701640218) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967087265) (lf 8117459193125526880288) (lf 14967087265) (lf 14967087265))) (node (node (lf 14027202705) (lf 3195197) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446957) (lf 1144026467081486380) (lf 62126769446957) (lf 62126769446957)) (node (lf 7047094345) (lf 891816086956720188) (lf 7047094345) (lf 7047094345)) (node (lf 15638257865) (lf 1044938474623008828) (lf 15638257865) (lf 15638257865))) (node (node (lf 50031738707987) (lf 3211625) (lf 50031738707987) (lf 50031738707987)) (node (lf 65425170161703) (lf 1144030865799151670) (lf 65425170161703) (lf 65425170161703)) (node (lf 62127843418129) (lf 6936669404126758780942) (lf 62127843418129) (lf 62127843418129)) (lf 1958119)) (node (node (lf 1335331) (lf 139649519812615) (lf 1335331) (lf 1335331)) (node (lf 68723839311931) (lf 8855473103149164445786) (lf 68723839311931) (lf 68723839311931)) (node (lf 118211661586583) (lf 8191075027137100775446) (lf 118211661586583) (lf 118211661586583)) (lf 7986798679))) (node (node (node (lf 1646761) (lf 3211553) (lf 1646761) (lf 1646761)) (node (lf 12550774955) (lf 1026937272199315540) (lf 12550774955) (lf 12550774955)) (node (lf 14161584323) (lf 1022421579755667488) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 7231952429390097743908) (lf 1859779) (lf 1859779))) (node (node (lf 1220629) (lf 3162439) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 139650459451438) (lf 1466419) (lf 1466419)) (node (lf 1663171) (lf 1130517868430622782) (lf 1663171) (lf 1663171)) (lf 811051)) (node (node (lf 14832328845) (lf 3482023) (lf 14832328845) (lf 14832328845)) (node (lf 100617327796375) (lf 1144030866067587130) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839167571) (lf 6936714440123032567822) (lf 5839167571) (lf 5839167571)) (lf 1085498367919390896)) (node (node (lf 88255274378863047984037892) (lf 17046757422) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091067) (lf 1022408384273760268) (lf 16980091067) (lf 16980091067)) (node (lf 51133398278219) (lf 7674692293861860409366) (lf 51133398278219) (lf 51133398278219)) (lf 16510779624))))) (node (node (node (node (node (lf 548871) (lf 16376463544) (lf 548871) (lf 548871)) (node (lf 125906229436579) (lf 918833288956182580) (lf 125906229436579) (lf 125906229436579)) (node (lf 12685058221) (lf 1022424876948422668) (lf 12685058221) (lf 12685058221)) (node (lf 104576584816600607743361050) (lf 7674701301061115166742) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 1812062219) (lf 3424547) (lf 1812062219) (lf 1812062219)) (node (lf 1417261) (lf 139652204494855) (lf 1417261) (lf 1417261)) (node (lf 55530236715075) (lf 1130517866417356832) (lf 55530236715075) (lf 55530236715075)) (node (lf 57731139018789) (lf 8117459195324550135844) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 83418980840614172431630340) (lf 3375437) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3959873587) (lf 139652338729006) (lf 3959873587) (lf 3959873587)) (node (lf 1679437) (lf 1022431477776384068) (lf 1679437) (lf 1679437)) (lf 2056429)) (node (node (lf 12684894349) (lf 3506547) (lf 12684894349) (lf 12684894349)) (node (lf 9076653869361651925158) (lf 1144034164602519610) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107586579) (lf 7010609502809062080526) (lf 6107586579) (lf 6107586579)) (lf 958547))) (node (node (node (lf 1597579) (lf 1139548161054703804) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 1035927978779656246) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200686117051) (lf 1022413882368851988) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832853197) (lf 7010555466210603302938) (lf 14832853197) (lf 14832853197))) (node (node (lf 13758472331) (lf 3359023) (lf 13758472331) (lf 13758472331)) (node (lf 97318390292621) (lf 1135033558995271782) (lf 97318390292621) (lf 97318390292621)) (node (lf 125908377247941) (lf 1022413883576811558) (lf 125908377247941) (lf 125908377247941)) (node (lf 65428391796839) (lf 8117396151526836600880) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 118209782161559) (lf 3490135) (lf 118209782161559) (lf 118209782161559)) (node (lf 33538930286629) (lf 9297996781644673400884) (lf 33538930286629) (lf 33538930286629)) (node (lf 121509793800333) (lf 6124994649384040972300) (lf 121509793800333) (lf 121509793800333)) (lf 7584194637)) (node (node (lf 6375612443) (lf 3211649) (lf 6375612443) (lf 6375612443)) (node (lf 12953526455) (lf 7896161338824648720460) (lf 12953526455) (lf 12953526455)) (node (lf 48933972254741) (lf 6493992585651732906004) (lf 48933972254741) (lf 48933972254741)) (lf 2023635))) (node (node (node (lf 319495) (lf 3293443) (lf 319495) (lf 319495)) (node (lf 3288670245) (lf 1135009369739460666) (lf 3288670245) (lf 3288670245)) (node (lf 4362575929) (lf 1022413882503069718) (lf 4362575929) (lf 4362575929)) (node (lf 1826911) (lf 7010591498306157215776) (lf 1826911) (lf 1826911))) (node (node (lf 3288604689) (lf 3211577) (lf 3288604689) (lf 3288604689)) (node (lf 61027123585063) (lf 9297969755648862617644) (lf 61027123585063) (lf 61027123585063)) (node (lf 127008023044291) (lf 1022431476434206768) (lf 127008023044291) (lf 127008023044291)) (node (lf 1908841) (lf 8117423177522647384120) (lf 1908841) (lf 1908841))) (node (node (lf 5972959257) (lf 3391845) (lf 5972959257) (lf 5972959257)) (node (lf 9002857885867424759956) (lf 8855464075059188760628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16040845511) (lf 5682272792713718054926) (lf 16040845511) (lf 16040845511)) (lf 16980484269)) (node (node (lf 10551960982613844508686) (lf 864785695515344940) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 94905178124557991190806554) (lf 1144040763417215060) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 48934106587207) (lf 7231817313704694988822) (lf 48934106587207) (lf 48934106587207)) (lf 2072821))) (node (node (node (lf 1384583) (lf 3178773) (lf 1384583) (lf 1384583)) (node (lf 1400875) (lf 139650862719040) (lf 1400875) (lf 1400875)) (node (lf 106115288670369) (lf 1130507970409906202) (lf 106115288670369) (lf 106115288670369)) (node (lf 14899970208) (lf 6936723459416915230756) (lf 14899970208) (lf 14899970208))) (node (node (lf 1812127763) (lf 3440961) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 8855464070661142249516) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027399365) (lf 1130517868296405052) (lf 14027399365) (lf 14027399365)) (node (lf 15638241449) (lf 990900775847395398) (lf 15638241449) (lf 15638241449))) (node (node (lf 14698111115) (lf 3359083) (lf 14698111115) (lf 14698111115)) (node (lf 93696104730988573316399126) (lf 1144040761403949110) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1712333) (lf 8191048001141289992206) (lf 1712333) (lf 1712333)) (lf 7584210993)) (node (node (lf 11476967587) (lf 105562042269742) (lf 11476967587) (lf 11476967587)) (node (lf 68723839311925) (lf 1144040764490956900) (lf 68723839311925) (lf 68723839311925)) (node (lf 999917328870719638) (lf 7674593214670058078230) (lf 999917328870719638) (lf 999917328870719638)) (lf 2023655)))) (node (node (node (node (lf 548883) (lf 1007675) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 1035926879268028468) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 1022405085873045518) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 8117459187627968741398) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 11476787339) (lf 3227941) (lf 11476787339) (lf 11476787339)) (node (lf 33538393350181) (lf 1026940570734198874) (lf 33538393350181) (lf 33538393350181)) (node (lf 55531042054213) (lf 747687706351681572) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132933) (lf 7010555472807673069606) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 117110136283283) (lf 3178833) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 139653278367790) (lf 12148170915) (lf 12148170915)) (node (lf 51132458688525) (lf 1022431477910601798) (lf 51132458688525) (lf 51132458688525)) (lf 2056431)) (node (node (lf 14832279693) (lf 3449251) (lf 14832279693) (lf 14832279693)) (node (lf 1515577) (lf 9298239979323086733370) (lf 1515577) (lf 1515577)) (node (lf 14295916691) (lf 8191201123528620867598) (lf 14295916691) (lf 14295916691)) (lf 974899))) (node (node (node (lf 7158066364012550996100) (lf 1148555360443678910) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 139650191630390) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1144019871287689398) (lf 1130507970007253012) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 14832853205) (lf 6125057710773940551712) (lf 14832853205) (lf 14832853205))) (node (node (lf 13758734477) (lf 3260721) (lf 13758734477) (lf 13758734477)) (node (lf 103915728511117) (lf 139654083772421) (lf 103915728511117) (lf 103915728511117)) (node (lf 8412670172895966150788) (lf 1022421580158320678) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273252903) (lf 7674692308155511570480) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7896026202252887867526) (lf 3277145) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93091568025198314593337380) (lf 8043645206227906461748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898132620) (lf 7674566187574735667212) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7315693613)) (node (node (lf 4228128783) (lf 102263507337223) (lf 4228128783) (lf 4228128783)) (node (lf 12416622761) (lf 8855419052257054507084) (lf 12416622761) (lf 12416622761)) (node (lf 121510330785989) (lf 8117360107336654782484) (lf 121510330785989) (lf 121510330785989)) (lf 2056371))) (node (node (node (lf 1368199) (lf 3178761) (lf 1368199) (lf 1368199)) (node (lf 7046832169) (lf 139650460082234) (lf 7046832169) (lf 7046832169)) (node (lf 4362543153) (lf 855766399216762902) (lf 4362543153) (lf 4362543153)) (node (lf 17114587355) (lf 7674692299359418548256) (lf 17114587355) (lf 17114587355))) (node (node (lf 10805715087) (lf 3326265) (lf 10805715087) (lf 10805715087)) (node (lf 1450033) (lf 8043618180232095678508) (lf 1450033) (lf 1450033)) (node (lf 4899528773) (lf 1044959919931719728) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227529) (lf 8560145037491505184828) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10805780631) (lf 3539301) (lf 10805780631) (lf 10805780631)) (node (lf 1499191) (lf 1144046258827952180) (lf 1499191) (lf 1499191)) (node (lf 999913480043151502) (lf 7010438366023221690382) (lf 999913480043151502) (lf 999913480043151502)) (lf 7584211047)) (node (node (lf 4362346513) (lf 1026915281966759980) (lf 4362346513) (lf 4362346513)) (node (lf 9224227824150620029082) (lf 8855419057754612645974) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 48934106488855) (lf 6493974572352735019030) (lf 48934106488855) (lf 48934106488855)) (lf 16980549861))) (node (node (node (lf 1384581) (lf 3293461) (lf 1384581) (lf 1384581)) (node (lf 3020251147) (lf 1026932874152804428) (lf 3020251147) (lf 3020251147)) (node (lf 869299194036617376) (lf 1130494776672829472) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1859683) (lf 6789194542823244169252) (lf 1859683) (lf 1859683))) (node (node (lf 14161191059) (lf 3490115) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607889) (lf 1144046258291081260) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107537483) (lf 990895278759051324) (lf 6107537483) (lf 6107537483)) (lf 893027)) (node (node (lf 10805797005) (lf 3506539) (lf 10805797005) (lf 10805797005)) (node (lf 105015777091751) (lf 8412580091001303466042) (lf 105015777091751) (lf 105015777091751)) (node (lf 1712273) (lf 6936696425724523053070) (lf 1712273) (lf 1712273)) (lf 7583965233)) (node (node (lf 8338730055520019054755) (lf 125353251864622) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115557187765) (lf 1144046262183395430) (lf 106115557187765) (lf 106115557187765)) (node (lf 48934106603545) (lf 7010555464011580047382) (lf 48934106603545) (lf 48934106603545)) (lf 17114783959)))) (node (node (node (node (lf 1335429) (lf 2056379) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 139650057412660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356211759) (lf 1130506870092955662) (lf 35738356211759) (lf 35738356211759)) (node (lf 9224362949183415074970) (lf 8560280124589605617686) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 7453250302387237781643) (lf 3211559) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90671650296583557193433100) (lf 139652607565914) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97926681115941660810297348) (lf 1130506871569350692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474179749) (lf 7010591501604692099110) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14295670933) (lf 3342673) (lf 14295670933) (lf 14295670933)) (node (lf 12550824099) (lf 139654889177134) (lf 12550824099) (lf 12550824099)) (node (lf 51132458639373) (lf 124809334456408) (lf 51132458639373) (lf 51132458639373)) (lf 1859755)) (node (node (lf 990879889287708812) (lf 3391869) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 35737953542169) (lf 1144030866470240320) (lf 35737953542169) (lf 35737953542169)) (node (lf 14698569923) (lf 8191345238716696985614) (lf 14698569923) (lf 14698569923)) (lf 111830139851395718072385586))) (node (node (node (lf 303109) (lf 8389533761) (lf 303109) (lf 303109)) (node (lf 1035920284480454790) (lf 918836587491065914) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 139650796044470) (lf 1022431474555158548) (lf 139650796044470) (lf 139650796044470)) (node (lf 1810645) (lf 6936723457217891975200) (lf 1810645) (lf 1810645))) (node (node (lf 1187857) (lf 3473717) (lf 1187857) (lf 1187857)) (node (lf 8707655931444491223180) (lf 139654889177093) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12027664485213765386246) (lf 1022431475763118118) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 131407277777095) (lf 7674728336952530599984) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1677910037) (lf 3391835) (lf 1677910037) (lf 1677910037)) (node (lf 101716973740181) (lf 8855355988668131672116) (lf 101716973740181) (lf 101716973740181)) (node (lf 14966989003) (lf 6936723446222775697420) (lf 14966989003) (lf 14966989003)) (lf 16175177957)) (node (node (lf 4228079639) (lf 17046740999) (lf 4228079639) (lf 4228079639)) (node (lf 7084382990303170461848) (lf 1144040762880344140) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1098999269653364932) (lf 8560136008302017871892) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9224480056518695862450))) (node (node (node (lf 598033) (lf 3293449) (lf 598033) (lf 598033)) (node (lf 12416524455) (lf 954868683179196480) (lf 12416524455) (lf 12416524455)) (node (lf 106115691421881) (lf 1044959918186889238) (lf 106115691421881) (lf 106115691421881)) (node (lf 14967070935) (lf 7231979448788838760480) (lf 14967070935) (lf 14967070935))) (node (node (lf 14026940557) (lf 3473723) (lf 14026940557) (lf 14026940557)) (node (lf 62125695688749) (lf 9298023798844391161900) (lf 62125695688749) (lf 62125695688749)) (node (lf 5973286981) (lf 1130507972691607612) (lf 5973286981) (lf 5973286981)) (node (lf 13282160193960348811304) (lf 8560172059089269456956) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 828750302635278484) (lf 3457383) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 65424767508519) (lf 1144019870682710070) (lf 65424767508519) (lf 65424767508519)) (node (lf 1071978770662473870) (lf 8191029986742780477454) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 17114734831)) (node (node (lf 1581217) (lf 1135001673158066220) (lf 1581217) (lf 1581217)) (node (lf 1548349) (lf 1144046261109653590) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215151126) (lf 7674566193072293806102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16443547829))) (node (node (node (lf 1646737) (lf 3490079) (lf 1646737) (lf 1646737)) (node (lf 3959775267) (lf 139651668025420) (lf 3959775267) (lf 3959775267)) (node (lf 97322144410151951708749891) (lf 846764697520144416) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 811043) (lf 8117360116132747804708) (lf 811043) (lf 811043))) (node (node (lf 12013756563) (lf 3260741) (lf 12013756563) (lf 12013756563)) (node (lf 1080969475564863632) (lf 139650056749102) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 13758980291) (lf 1044959920737026108) (lf 13758980291) (lf 13758980291)) (lf 1007727)) (node (node (lf 12684845205) (lf 3408241) (lf 12684845205) (lf 12684845205)) (node (lf 135802102669479) (lf 8855355991966666555450) (lf 135802102669479) (lf 135802102669479)) (node (lf 16174948553) (lf 8117288046444081840142) (lf 16174948553) (lf 16174948553)) (lf 132506789224625)) (node (node (lf 55528894308389) (lf 138547525812270) (lf 55528894308389) (lf 55528894308389)) (node (lf 12685107381) (lf 1022401787203895308) (lf 12685107381) (lf 12685107381)) (node (lf 1549287205720621080) (lf 7010609507207108591638) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 16577650871)))) (node (node (node (node (lf 1335431) (lf 8389500989) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 864791192939266102) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228341815) (lf 137998239465486) (lf 4228341815) (lf 4228341815)) (node (lf 68725718605909) (lf 7231844337501482516506) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 9887797105876965343236) (lf 3375405) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 90673421238057828838834188) (lf 139653278638180) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 125908377182403) (lf 1130511269615927332) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074085041039229092) (lf 7231970444888118886438) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 3691175955) (lf 3490133) (lf 3691175955) (lf 3691175955)) (node (lf 31339638579221) (lf 7527109350565335220276) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912724082885) (lf 7674485122781442850828) (lf 114912724082885) (lf 114912724082885)) (lf 9224444023323630321834)) (node (node (lf 990895282853150860) (lf 3506557) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 106115288719541) (lf 1144039662563393600) (lf 106115288719541) (lf 106115288719541)) (node (lf 48933972369429) (lf 675621313871790100) (lf 48933972369429) (lf 48933972369429)) (lf 2007251))) (node (node (node (lf 1351813) (lf 3162371) (lf 1351813) (lf 1351813)) (node (lf 2751782949) (lf 1026922978682372154) (lf 2751782949) (lf 2751782949)) (node (lf 35738356228129) (lf 1044959918052671508) (lf 35738356228129) (lf 35738356228129)) (node (lf 139103053717709) (lf 6936768493214165762080) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 5435957263) (lf 3424567) (lf 5435957263) (lf 5435957263)) (node (lf 34637904994343) (lf 981879282806931500) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430052551) (lf 855780692867924016) (lf 14430052551) (lf 14430052551)) (node (lf 9076870068535266394310) (lf 8560280138883256778800) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214797333) (lf 3539291) (lf 2214797333) (lf 2214797333)) (node (lf 101716973625493) (lf 1144030865664933940) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040845521) (lf 8117360102938608271372) (lf 16040845521) (lf 16040845521)) (lf 16980484325)) (node (node (lf 6375858203) (lf 819749699107340332) (lf 6375858203) (lf 6375858203)) (node (lf 94905178124558541550665770) (lf 1144031967324061780) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9003002017000365523092) (lf 5903651740395191353366) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389566517))) (node (node (node (lf 79791760605869320014184452) (lf 3244301) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637749925) (lf 1035933476472012864) (lf 15637749925) (lf 15637749925)) (node (lf 106115691389089) (lf 1022408385213284378) (lf 106115691389089) (lf 106115691389089)) (node (lf 14966988961) (lf 990879885126467616) (lf 14966988961) (lf 14966988961))) (node (node (lf 1204243) (lf 3244349) (lf 1204243) (lf 1204243)) (node (lf 91882494649641645491159056) (lf 1144030865128063020) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 7047159881) (lf 1022425979681292348) (lf 7047159881) (lf 7047159881)) (node (lf 15638257833) (lf 7674728344649111994430) (lf 15638257833) (lf 15638257833))) (node (node (lf 50031738707979) (lf 3228009) (lf 50031738707979) (lf 50031738707979)) (node (lf 93694038668630720082395158) (lf 1144031965310795830) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1513254010118275088) (lf 7010456380421731205134) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 2089199)) (node (node (lf 2617548835) (lf 139649520558124) (lf 2617548835) (lf 2617548835)) (node (lf 33539064504365) (lf 1144040763819868250) (lf 33539064504365) (lf 33539064504365)) (node (lf 122609976533143) (lf 6125057705276382412822) (lf 122609976533143) (lf 122609976533143)) (lf 7986798647))) (node (node (node (lf 7379454317793767374980) (lf 3244321) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11611234443) (lf 1035944471454072916) (lf 11611234443) (lf 11611234443)) (node (lf 14161600707) (lf 1130507970812559392) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 8117396144929766834212) (lf 1859747) (lf 1859747))) (node (node (lf 46732801122323) (lf 3227975) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691421747) (lf 139650862153774) (lf 3691421747) (lf 3691421747)) (node (lf 1794251) (lf 124807321157694) (lf 1794251) (lf 1794251)) (lf 614443)) (node (node (lf 14832607387) (lf 3359091) (lf 14832607387) (lf 14832607387)) (node (lf 105015642742935) (lf 8855401027962940342330) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107603027) (lf 7231862345302922264590) (lf 6107603027) (lf 6107603027)) (lf 1085498367650955440)) (node (node (lf 88255274414891845003001860) (lf 837768495663366196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115557138605) (lf 1022413881831981068) (lf 106115557138605) (lf 106115557138605)) (node (lf 52232909905947) (lf 846759199223808022) (lf 52232909905947) (lf 52232909905947)) (lf 135256306679992))))))
set_option maxRecDepth 524288 in
private def p30220 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf845b74c058f461e6c40042e18f461e6c17088009107103c23745c18af21df2170c5c110261c3c40b8fef04ca1ba436d82e1110630147fe877d15422e7c7f68be7088a0bac587840d074a2d941128cb0980b1c3c23190029107170440988171106115c23283a718fe2e2c5b2841d161d220e60282e11fde1ba413285c110261c3c40b8ffd081a1df41d2900117163fb45b280d90822220a602c2e11fde1ba413285c110261c3c458877d05d63fb2458c8131ff90b867fc8fef0db609942e08813102e1d840328135076205541da83ab081a0a1c6028c7319820b84441c42f18fd0b86063845305c222c40e88941110532c64098817085e3ffa602c2871026205c3bb82af055210bc11d90071a02301465850079026205c8008b8b08262c3a602c04719fa301464d84db006603140ef805f03fa401644688509983205c1da83ab02aa17044098c7319813fe67f785c10e1e3fe4801c56d0ef933062178cc098e74004221844518e540064098b9e9fff08ec6584ffd8af23fb27fcc6db0dd209941c783d71026202440b84631ff210341d28b9f17162ba45b28be704da104418387df04460d841df8ffb9e0e22f27fcc81305d63fdc7f68813102e0eac2178b9f17162d945f38411044632c27fbc04f1e7608dc1d580171e9921562fb805f10aa24ba7f9cff310a53fd626d81470bee15944968ff39316244a7f8c2eb00fd3fbe3d1879b0ff9223e4c5888e9fdb2a7c550807e8b831eac3d1870f102e1e6c37085c10ef61ffc34f8463055210327f5c81317d93fa6409881708653f9e2bc807e8b831eac3d187cd0dc21ffc19d869e8b730bbc176807e8b3316e43cf85c08b2f3f2430b871f0b32165c13f8fe584f600ba7f1c47f08f216da780c3f91e013f8618c831709ed3f7e406830702b63c3c30188db91b623ac49f4fdd90261fb43ad882e9f8f1f847e34f7990223de27edc12112721764491c98f12453f6647588da9faf23047eac97d12ad3dfe3808f7f11ad3f4e16982ca9fa3203c183841f077d3f3e26486be9f9b3c8c4ca4f7d901e10447be4f31901e10540ad8fcb07821bfc7984fcb882a3bea7e4c7150f62185a7e3c12106cd3c661fe88171e313f1639c88269f87205c189842507a93f062b485509f7f0c4c21a4fbd89ea14a27cdc4e900fd18b627c858b0c5a185a77ac8171de60f4c77a831706323e6a7ddc85500bd3bce40b871d05020a0c77948c993162322466c9411199175e2c085d6909b213444f4fb992da1c027dbc75710593ed631488290f3e18427ccc8170f6a0c5c18c8f990c31184e40b86130f6a0f527d9c4a70a513ec62c485e89f5f1e843da85ba9f571d247d54fad84fa0fe47d5c0af057124d64d189348c871f4432188289f530ff440b86389c1704847054fa781e204ca2f6c58d0b1e00ba17bc26305e10bce17b807505e5179e2f687a70bcd3e963ac871e89fb140427e802e9f4713242ab854d01a602d235ac6730d693e8633d875d09921fcc3624f9589ea3e527cfc7ef105925a612c82530d3d259e33d867f046d24f642689670e0122a638082c912d226644544849909224f27cec0af057524de4cc89369f3714147ccc503005d13de27d84f7005d3e5e36486b09e2319f433f802e921725f448546398c723c427cac7491e9d3e4e09085d89f2315fc30e86009f1f19e43a18f4e9f1b1ac47c5c8ab131e25527c4c27305913e1e13482d705913bfe77f87009f073e0c15d4f858e261c3c21283cc9f07035417c4f818e0224ec7bfc97d12d93df618383be9ef709cc18383c69ef318d43e888249eef180428d89351346241a7bac935134626527b9c97d11593dc607481189edf013c11a4f6d887a0e627b5c39d00be232c42ac97310a93da602786b9046d3d9e01f825303ca08521a6c371076d0d0e1a187a106993d960278255046903b607780ed0f6d3d8e18683cc9ec304ac3fb812c9ebf0c2c1c44f5d8cbe1df27adc76f0ac53d6601e815300fd1af633d86bd0e3d3d5e0f2821304221f5c1a34f5583ca084a7a9c7cd068d1a4e1a387d90d2612b27a8c04f04f608da7a7c81704fa1c7a7a6c04f04ae01fa7a5c05109ca01fa7a4c463055e0bea7a3c3b71e8b1f341a54f4382da05c41a54f418302061c1a5488d9326223279ec2531e793cfe1d886e116613cf602781e504713cee0278255047523f64c888fc9e73199c33181d303aa3cde2b8807e9e6b202c7998605078224d43c4884d132a208a799c80b11a223644268849132a24f430186050f0e1bc44114f318f2a181a797c27d057605f41e94f2d902218f420287c710513cae1d983b500fd3ca6275807e9e4f3c9c4118995109a23444bf83bf0dfa1e5a793c6ef0de61e5c1df8f259306263c46a46258b161894785c8150c9a3c2a791c9a311a13bc677886189e43205c13e83f107a13c0e33887c30e5e3c0a78fc30d06953c7649a857f0922213448c85aa9e3720443a3840b1e331f1c4134f178cf21a7278ac7f70f6d3c4e08b81989e231d1441548e9875a0d1a425c84b11d13c3e0ad83c69e1b04840e24657902a164432b8f0b89fe1842784c679094e1a8a783c99911a53c1618083be9e0707e43464f0184fa0f4277fc99912d13bf6406857f0c3e180277dc80d02b60f0a77cc3ad1def045c1a34ef58c2e1ed41e94ef38c2e3bc62cb8599005d3bbe039807905f5) (ReplayFast.packedGroup 6 0x321c50887c303f230cc67382cf13aa1f2c02086710d8e2a944fa806f00c2005c11b82cd1456321c50887c319ad0b3611282cd08a638ea643c03d007e321a453c2a914c634143d186db0d8e01041708a9d0f8230cc4538ce78eb21df2643c30b19cd0b363a987df044a3e3416648a780d601bc17882cf154a27d43a9803b0082229c6434c758636298c036804100de28ac1db822507223a62453c7c10ce21cb434489451346229c63a4cd78076010466b88a7134625143448d018e5a321e6438a7099af1d4c63acc75059530ce15489f51a0a1e8c36d8aa50ea61b1c02082e1153a1ddc66b8c331a01341660f87e5157134063388ced13aa1cbc16982690d120b2c4a28cfd9346229a676c03d007600fc15b82bd04ce09f41eb8a45101e3df41df8a2b05fa0c045088ce7874a0d22619c6711865335e3d187770d8e01041708a9d0ce200ec01f82a90f321f3460f8a1103f22754658c2b7057a099c13e83d7148a203c18083bf186723444d189450d121cb46194cad83f2325264fc03d007600c40208c07190230c46868081027e1b2c7fc4c9b9fde017a60dc06f00c219ec00b82370082306c6868cb30d5e14f46824c978ae6321e31d853298ff017c7f780a298f701ac0098061007e010405a8d7e98eb00ec01f826704e6319c15d4c6f86560cb422a4c6787f2291262dc3a7084a0e1a629c27d18a30fe415d4c11982200ec01f8d1b018235a2608c03b007e3042621c7590ef530ce2b98a70985f15a43bc4c1f881e2ae460ec757105d306601d803f0ef61c4c15b4c11817602e46954c098eaa270a602c6551f6d297e0fc8e66947f00fc0208e651d361a1c74c4a358eaa1b02500c40f071e10ac1d28a4513ea2844407827306020f6422a83bf10133c8c47147a38eb2270a38cc26905911a763f487fc86b70e9c3f587fe85c319e43e486e10d390aa640982a915720d6c154803d0076010450086c705c2205440988090f5a1c6440b879b0ada14b42de87bb0e5619c454a8a4b14ee2a1431083dd0922208c80b868886b715b41ad470f875a0d222b0c97d12950d6e154803d0076010450086c705c2204c3d687190e1e1e6c3be852d15720d6c17485610b7a2a122b0c81314ee1eec395803d007600fc020867110121ebc3cd84910c461a246048c33193e25244c7899b10460f5c14a832d069626f21adc81314cd0aa651f87a30e1e1e6c2b6877d180a4044154879b0f4628fc50086eb0e1e15b43be82e1180a403c3408813102e158452f879b0f461bac80786db088210ec63a8c7b06b630440dd866d02fe316a1adc8151026205c068807f02a20eac6218ff7016a31bc046835b18b62d8c0ad8b548ac31e6c3d18a3f0e1e1df48078813102e1584068807f1fd231fc5b9841f16ae0eac4004561947e1c3c3be879b0f46403c6438761182202fc2b0891512e626a441e42a9a0261e6c3d18a3f14021bac387856d0efa0b8460286db0d02204c40b876110020aa451a80b701a230642b0891512e6220460e8c1f035e10cc6804c1d828e074260cc70f0ada1df451f82e10d02280437586db180a404c3d1879b100228d40688813102e30740d7843319f928d603f82a9183205446298a35035633f260cc07f026a1d840648561122a25cc44081d08ac3158c2b084db09a213542838d131a1611e42554a358756204c40b842e8553112c2228813102e1d8451a80d100fe3d641788135075610bc6588d0119ae33f4617804709b60aa406480350ac6326c489823f182f262c429805e946b204c40b8a3500fe05441d5842f183206a46284a359026205c03982eb182e319c67e8a3519cd319e02182eb00e6205c64b81a90346335c6288c67081a03c41d2812a982f0bac0398813102e305c60c8a35881a0e9451a4c9785d602dc0398813102e1d8451a83a506de08642068cad19da325c11f84db028e00dc7f9c5631fe6017a802c05f200a07ea80bc949131e266a80ac15100fd404e2b68c050e1e1df451f87a30f3640461778f2b1001403e4008a0582aa2812566c99913021e5a562d00d159a0f84562500d87c60fac58e500b818e0742804c0391ffb169c7fe8105200f24ac434c99310d140065648fff87c22b527fec4d70bed3fe602f809d1fdf21744284feb90fe074279fc7df16d522fe4c788be99f31f0c670c98f13061e5a496c98b125933067ea88d698e718745dd4c058e321c3c5b7c04b00a2154242ec99310b9297e2198c7e946b16e42174a0581b201fa500c70f138715b43bc48b187c60f844de42e1947e1eac3d1870f102e1e6c1708b6f11621b843bd87790d3a1ffc34f826101ba010403f8f4d003e01443608cc118e6270c51a8a5f180a0f8c1f089c7041e28124e1c70f0f561e8c36080511026205c4e18c051559270e1f483e707ba270c1078a0098e71c3c3d587a30d82014440b8aa7148e29946398c04998309841d682e9042131ce1ed83d913ae083c5094c0599f232b43578ce0916328fc3878c0511620984375877a947f1e8c3cd86e90ff922c65b78a3f1162204c80082ef1fd922c65b7870f116128fe5b7870f147e22c6458877c95a3036c03f4a3f96de0b8440b8feb18e60fa41ee8ad1147e28f47f84c738872204c40b8fed01b231ec222843319ad2dbe7f786e105c21c3c2b687791fd630141d583b502aa204c40b842f200e31fc66b844b1e7e)) (q (ReplayFast.packedGroup 6 0xd0c1a4830d08b6291420e8e688b431b6c5528a2b0fbe01041708a9d0ce200f450887c305fe1e5c2bd85a11502339e3e585bc95232a445088c6f8f9a321a548c3a70fd627d403780610f461b6c00b823711c61b1c02082e1153a19c43e18a91070e0bf41898a45101e09cc69589d50e5e0f7c34589451346234421083be952327d4035803b0026018401f8461084a116c52282bd016a27541ef8e671ce20b046be48e38f461b6c55287530d8e01041708a9d0ce200f401f88e314561f7c11286b112a626644698a9114221f341d6834306920c341eb82fd148a2806407827314012a4601d803f03f20bfc4ea82e9056e0af4133827d07ae29144078a01883a0efa471c04105c22a7401d803f0fd60e9c4718387061628440fc89d512ab0ba468d48e3807a00ec01f846108b60af41a189d503f22842455c2cd115601041708a9d0f461b1c4fa8a630ce21b6c55282a91a0a1c645088ced13aa1f0c01d803f18a62914407827306020f641df88d113462514345872d14e2238c15b82bd0e3a062c29848e380821e8c01d803f0eee14b4299871d03160aea455c04105c22a7433887a30d8e1b6c55282a91a0a238c38cca6313ea1d4c3e68c8714561f7c11286b112a625544cc898f11a622ac38c48e3855227d45318d050f461b6c55287530d8e01041708a9d0ce228444718a2b0fbe089435889b59fae339a471c04105c22a7450881f913aa1f0c15489f514c634143d186db154a1d4c16686c70ce200f401d803f18a62914407827306020f641df88d111ae268c4be894512da238c15b82bd0e3a062c2988a710e5a1a24380849109de2a0454887cb0b1616fa471c2a913ea298c6828a45101e09cc50883d906020efc46b897d115a23444d188e300820b8454e81f903ee1e8c36d8aa50ea60b340e582cf0eee31bc1658455071e0e5c68682a913ea298c6828a45101e09cc50883d906020efc46889a3128a01041708a9d0f861e8c3638671136a00f401d803114021a246de8d251b761cb426d80b918fd314e01d803f18a536e601e803f18e9350e18683f70695340639786710f860f9417f83910d1631ee197894b929625f445b477384da0f6c7be42cd8f461b6c01e8061002e00fc03789f5046e0b343b988a7142231d61d684010685229e3d186db154a1d4c363804105c22a74338803d007e1f0c4538a2b0fbe089417f8c8f1cd63694358895112a6268c4cc894513021a2c3cb872d0af616845388a810f9619042df48a780820b8454e87a30d8e0e9c453846f08522ae2453c7c30ce20b3c17489d50e5e09a43458949131e228414c83d707be11ac2128a448ee70b3403780610f461b6c00b823713ea2a94035803f14c61dcc50887cd190e28ac1128e2f0896114c7338e63080e0bc23b9ca63059a01bc03087a30db6005c11b89f5154a01b401f831b0ee628ac1db8225072239923b9c04105c22a743d186c713ea0b345318ced13aa1f0c1548d05007e1dcc4538c75071e113c63d4ced8f8619c439782d304d20f943458cb18532326e4a4898f114131d601d803f056e0af4676827d07ae234452289a3060222cc19748a780820b8454e8a630f461f2c3fd8a81114e31d263dce3108a239ba63ac03f008238d4739844d1cf91dce02082e1153a0aa44fa8d05059a01bc03087a30db6005c11b8aa500d600ec3bb82f1050e32c463a8c7b1a021dca63dca63007e010471a8e6b08a2088464d8e7c98eb31d463d4cb18f461ddc3f5806f00c21b6c00b82370f421fec658838a859b1e8c36d8aa513ea1d4c363804105c22a74338803d007e0b346bf8a110f9a0eb46438343069228ac1eb83ff07de0bf43ef822513aa29143588269101e10746a14d7f80820b8454e81f913aa34ae1748d2a9ad31ac46a1ccc1077d34ae01f803b1a37100c15e47199a3633b44ea82d30e31346e4fa806b007600fc03782cf05e20b24133827305760fd45224ce785fe0e441b04cd78e261df23b9ca010ee601041708c7515391dce3f582a913ea298c68287a30db62a943a9804105c22a74338803b007e1dcc3bb8ced056e235c133827d12fa29144b6880f0e02335c4178ab899af09f42198fb70ad2196453884ef15210b362b6804105c22a7463a82cc992f3dcc46b4c758cda18ec31b8a7109222a02500c04105c22a743e58a81114f124453880410076325a166c2a91a0a01bc03087a30db6005c11b8aa500820b8454e82cd19ae229c67389f500d601bc16782f11402298c0208a2b18ea08945088e3b0896101c74f4a01850e298c0208c87142207dc6868c9b1cae280455c4d0d8fd6200264dcc870fd626d401e804119360da43db8d0d1a2718dc2cc4c9b817600f401d803100823b7c6dc8d431dc204fc040809d09b6326a686c06d00de0d3400a8019008206c40d48e0d0c9a19442cd4d0b9e4a1e5a453ccd714c601bc03087a30db6005c11b89f5154a01041708a9d0eee342c1128a2b190e28443e188a69a1738ec2298e90914f01041708a9d03f2229c4ea4cd780de01843d186db002e08dc4fa8aa500820b8454e87990f421ee43e687fb142207e463a89d50716229c658c06d002a01840968c338ca219aa453c2a91a0a1e8c363804105c22a74338803b007e1ddc65842cd855227d45318d0500de01843d186db002e08dc55286c700820b8454e8671114e2a043e582cd1456) (ReplayFast.packedGroup 6 0xb8401e82a90d7a062c0b88fc90a6216fc46987310e5629ba469c1cb081e0f9c3df880b10020e3c22a88e51332265c4698823088628ec30f8a3893031ec438b879d00d600f401d803f008201bc66d8c2b05760bc465e82d30b7a33ac2d389ca8d7b0b341f3831b050a00643d2804105c20aa435e840d050e26041f3840f0f4a30143d2870d0cf600ec0208aa9136e229c2d081f70d8e1a1c3bc8c071902306c0608c9e8d7b1c5c035803b007e01bc15d8c7905e2114c65e4019859a0aa400c86bc94230fdc01e803f13631f3478f46bd942226c451a86bd14cd28d64d8806100de005c5088235054a010417086bd085f01840378017046a00fc0208a2f13f22a7c554842f1496105c33887530fbe08947508e6907ba09cc3438f7d19821ac24d8c9b1007a00fc50b87cd1a8528463f5896d98de301450b401980c201bc00b8019046a0a9402082e1055225b44d8c7e5180925b6036831b00de0edc0308017046a28bc53389f9153e2aa420b82ff072219c43a987df044a28fc1b086c7118a1ac447589588d7b1f942168c1c888709cc78242a58db61f9c51a428598a625b200cc2a90fd6301402082e1153e00643f5831b059a01ac0098061002e00fc03782a90ce21cac15286bd05e210343068237050a0fac0fc8e671ce2110c4f382c1016a35f2221c1f907d6110c4538fb70eae3d7235ec2a90fd6301453382cd07ce0aa415287eb13f2292c20988a708661af44fc8a4b08260f9c2d08a110d8e3062152c7eb00d601bc1528a6713f2314c17889db03f233b43638c4280331fac02082e1055200644c0cc05153d006600c896c850b005c00982851016276c4e089c5137227443ab83dd04e60c0420987530e3e0efc2768f7e92db01ac03782f111c71d64801460d8db61d543bd42a58856307200cc2a9059a006462987eb054a307453389f914960f9c20988a6854b0b3400c8c530e5619c41a787bf101601ac018801300c2103c15289b113ce28cc1f08273060202d41df8c1111a2268c4a288b30d1a1a2c197833309b205041288f6a854b103c15482cd0032314c3f583e7114e3edc1f3872b0ce21efc405803d0076005400982a50d8e1a2c4a4898f1336208c30d88e2854b18343ab8c190ef20a944c048a78e5619c43df880b13f2292c1398301077e23444d1894511662654346868b065e0ccc41186c7071e16a43ff87cb1509006616687eb0552006460e8a670fd6307454888a70d7b302c1f38c19183a01044fc8a4b08261af4152896d1d9d302e36d8aa895230f9c3f58c1d114e27e45258a110826306436385a094230f9c3958671101601044fc8a4b08262a442d082a512db1a1c76648a7862609f41fc83cc80330b3439587eb0f7e202c01e803b002a004c154840f00321b6c45389f114ba0f9c6298a4104e60c041df88d113462654411861b15523edc471c64f11c5229e00c86c7081e0b3439586710f7e202c01d8041114e279c3a98c5314660f84139830112da0efa453c0190d8e103c16687eb05520f9c6298c050b41183601e803b002a004c0cf81950c1a05aa2d0c72b0ce21efc405803b0082292c2d089f904e60c041df84ed11a2268c4a289950d12208c30d850b0a6229da00cc7eb059a0aa400c8c0b114e29743aa8a350ef20dbc3ff87cb14aa124460f48a798161a1c60c87eb06360f9c50888a69817103c39587eb0f7e202c6058a5d13ce1d5451a877906de1ffc3e58a5518a628cc1f0827306020efc46889a3132a208c3118c1f8ae62942605cc190fd60f9c6058a11854a284435ecaa90eaa1afc51a86bd0a6a1de2605c03d007600fc02082bb1c9a1c4c22887791d820dbc51a8aa91f6e196c0cf4019881e0b3439586710f7e202c01d80410032314c6058a3313ce0f841398301077e1d4c4b6c8d111ae268c4be8945132a25b434488230e02186c28584ed0a622942605cc19081e0b3439586710fd60c6c40582a907ce229c1528a11152316842768fa4914f01b401e8031008201bc72a8ed71b6e114409f8ec5069a38140708ffd1db9006660c82cf081e0b3439586710f7e202c154868718a6006451989e707c209cc18083bf0ea6234446b88d5134625f44c78995115a25b44c1882305921c0430d86ad09da1e5c2bd85fd14b21934308401980de018400b86a5046e1fac18d82cd05520f9c45380190ff9229e60c840f054a229c508cfb70eae1de44c0c5370e3d238e0b58196914f1d641f3872b0ce2202c38f84ed0b43292c4fc827306020efc3a98f7e80331e7c352806d0076018400c803f008201bc03882bb1c9a3a7c38984510d5e1de47608ed1069a132c29c85e8859b0b343ce87b30b421c3c50887a30db62a940308017007e01bc4fa82371302229c51588e3044a3232387c03d007e1c3a4c0c06f00c21e8c36d8017046e27d42d082cd0f3a2a446438a11114f35fc453471983f234022d0ca63059a1e943d186db154a1b1c02082e1153a19c415489f5183e1c6450885a113aa22ae0fc8cec8b4327d43a987150e2e1b1c01d803f00820adc15d877707ae14b45388c670a131cb43e18671101e09cc18083bf11a2235c4d1897d128a25b434487010a1a142460542cd859a1e8c36d8aa50d8e01041708a9d0ce200f40308017007e01bc4fa82370ea622ac4718a9114561f7c1128c8f1cd636943588953133226042d087cd075a))) (q (q (ReplayFast.packedGroup 6 0xfc10a4217807e085a255c041095512a602084a8895f010425744ad808212b2258c04109610f3640b83cc879f205c1e743d1902e0f421e9c81707a51a8e33c86a29057204441548279022209a412c8111049278640589e08c5b205431648d1807e2342170c73705c1302e40a8fc892cf013c4b34c0987c630160ad8f331df52906520875f16d102464098090948328d45b4483f907e004251ac8130fca024632a882c811f02d404780910e3d11fe265867d08fe1eda50ec7b701f6282a507c71705060a043db85938b2616540174a0b8e2e282a506c1432011282e38a80971e21113e5058e45089e38fa505c45108a63a92504c19f0332022c0584a038f3a1e943fe49ff8f921b843fe49f18e5e07e414c49e59c72114474b49e1901a2f924dbc7e90eb219ec36d8fce936701442f3460d85d618324d7c44f08a63922472c3ab11c926b63e487fc93071fa44cb85e892db1fa4403c7cb100120164028799100d255e0a8880091cb0ea403f48d180ce007c10a48ad9ae637540da8e1e914f388c6ed81b51aed228e3ac85690ef91c3e3e587fc8c1b1d642e0445b9ad6113c6b64061875a0d0a00cc019007a00fc63a806085ab107451742d1937e26e420e89c0859b19cc3a987df141108d64e889bf1372270433987530fbe08941398d6880c30aa41688981142e0aa4168898100820b8454f82cd0552006438789ad05a2116c4c08061002e01bc16a834f046a27e430682a503f200fc7348853844a2aa216ac2a9059a006438789ad05a2116c4c089f90552260416a842114950b5613481f90ce20b3439987bf003226b421c880b007a00ec018803f008234d46d58e8510a60c0422188d11346251444f88b3132a25b43458299065e208c388824f09b20b540a0861b0a2e3dac29889b290a707e413487330f7e202c50e83a7146a075c411846f133a0b3c4be88a30531116e4c0845b13f21c3c4db860d883a292a22dc03b007e01bc22d89b913c60ba415b87eb074e18347a883870f42200222dc70f136e10844c08a4a85a30b3400c82a90e1e26b4405804105c2018400b806f081e229c1a78235054a0b444f08a0d13fe283c3388273060e116c1df42d180c201bc00b82a9059a006438789ad114e0d3c11a82a5081e202c02082e114060b444f78a3d153209a4221867308b708943ef875311ae25f445689570eb20b2447286b085a30b3415480190e1e26b44538a030e660bfc3df806100de005c1a78235054a103c405803d008219c40fc82d113ca27c413683bf0fbe234446a89a3131e265451f8983104627b43cb861b0f9615ec2df42d185520b3400c870f135a229c50181f9002e1ccc3df806100de0d3c11a840f101609a4168844311a2268c3ac896c85a307e4152840f059a00644d68439007a00ec018803f008226bc52082251cce36947358d3108b611647178e63027e030416881d1146a21fc736898b0c6e214c51c848f00bd282611286b0935b00ec01f83d712aa22c44ff83eb1381255617482bc914f103c387880b00820b8401e89550e66229c4f08a0d13fe09a43dd89ad11a2268c4ca8a08935b00f401d83c31df60564505862b03ae065a453c733081e10e4405804105c200c43df88a7143a28944d689e304e60c04221867103f223444d18945113e22cc345868d05320cbc199824f09b20b5451dc1411ed5229e02082e1081e1fac21488a6946b09a40fc86710f7e1ccc405861b050a26f451a8301088623444d18945113e28fc346829f0a2e29b251aca370c4628e24dec03d00821662426c84d11a1229e54f81f9114d255601d803f140625544de4a03881e26de387803b007e25543df880b00820b8401e89b91382273c221872b11a2268c4ca8a34932f1e7c400470f932e1f34186870e932f01840378017132e08d4152803f007626dc02082e1140626045178a3b13b60fac50b4a3b80c201bc00b823513b600fc4fc8a17153e2aa40fc8a3a940701840378017132e08d4152803f007626dc02082e1084e280a504c823180a186c2cc8a08980b202c411861b0c460a145034a918ce22514459868b065e1b1c1c787fe947f1eec39586711016251445989950d1a0ccc2d48822947708941f98e66946b208c51a861b0b32272a51ac7bb0e56202c411861b0c460a144e44a03802a01b4030812b002601ac05a806f002e08d401f89f9142e2a7c51789db15520fac0fc822514050a9633d82a49407399c6ef8d7b08b606a471749b785d209f415b49978fd60c4c62d82370db630224c0c7e5183925b63388945113e1a2c14c88e58d8e0b3c3bd48d39cf637841aa8e668d7b0cbc14c85a1916e10be4be88a2850b00ec02085730a650066166880b00820b8401e803f055200643ce867b0f660a142d0842f14b6279c5198a5d0d7a280c39587bb18de0d2c1a48a1f07ae0e3c20e8307044a1f7c4118361117e266a217c7a50cf625b42168c1d085d16861428019059a010417082a90b421efc3d2880b14b6279c519872b07c21af4411899513462344221840f183a299a35ec7150f621e7401e803b0082186c29885bf14a2188c52a45a180321e9415485a1180a27e22d0c2cd07ce0a1400c87a50cf60104170803f05521af460e8aa91496104c64c8cfb153e1a1c2d046bd80321c5c01f803b050a0c6c16683e71302103415b82cf0f4a1c543d8879d0082) (ReplayFast.packedGroup 6 0x3fa638983cc9fbf1f6408b85ba9f9f1f542554fc98dfe18227e2c5890b753ba62e78ee89f730c341a34ecd87f23b327dbc14f02553ed61078fb38e861a8a7d6c26d06020f127d3c27d07993e8e18687b69f3f0a0c2f64f9d82aa01fa718c4f91c613dc63f38f709f2f1f9c2648801076a36aa7c8c4c90a993e363cf87991f1938fe36c8e3e9f1b13242f24f8788fa12a27c2c7ed0eb620b27bfc749015e14ba7bec7c519c13dee47589129eef1b1c3fe4f718db21b0a7b1c6370cd91b0e35f86c30e0625a47b14ef582d23bd27b6c4f90c4e05a430b4f6b8fce3da636c87fc9ec73dbc0f2869e9ec3086c25986c49ebb242c48e4f5b83aa19b27abc6dd0ff93d56089819e9ea316242db4f49895616da79cc2591edd319e0788c669e5f075c3354f278c7a198a792c4bf1b553c3e24988e100bd3c1639f87cf10493c0627287fc9dff023c2a84ef18dca26b2251c74109463c5a477c84911dd377e2488dde9dc3023405a4edf82a204aa76ec56f0cd53b460ed8f2a9d9f09943764ecd84fa0f4a762c3f707a53b0613083b69cc718d47314ea59d32181271fc7411c7d38be27f8d250f4e38ba750c72d1af5377e30e8ddf12c13a667ba88229d2f1ccc4114e918c7619b2742c40507fa10b26bfc7e900f220146bf88009cfb18cc25385890faa16da73dc56709ea1d043198fb29ce318f44144e6f8ace13d42a64e638fa2398a31cc4050c7139b63198e698ace39960eb866c9cc710144144e578d1239562d58e49923e253271fc4a71e2d31d639f8f788e8b1d7c63a463f8e8a18fc41246458e8a19144124e3b8b02188471ac4ef0c0138c631386109c5f18ac3084e2384b6086270fc7c70ffd383639f87cf05cf18f441242e385ce0b8c03f4ddf8b56246c49c4dd5926a3bf2329c7ef0ca634926dec0f1025536ee397868a9b6f13bc3024dab8bce17942ca812a9b4b098c6bfc7c90dd935ee24886889ae71cac4114d6d84e60f1a6b4c7e51a49350e32a8d24946b1d7c51a4d3584c620122a7c7110a9d34c623c84ca9a571f944004d258ebe20b268dceff12a5341641f884492c313bc4b04a918f862a4211ac2d1046934063ae8fa298ff00cc63f4597902a165a604c80d1eed1a4e0208692940b18ec79c49ab902e3cba4d1c80b1e4d26661368c08811f012c0474997883e3f7a4c9c8151de1264601f8f56931f03247fa498d902a3ed24c5c24d1ed9262626d8f5a930f203c787498587d240324bfc7a7132d110e407844292ab1cf44aa497d84c228124bdc7e90bd50d360a8834c92e71d447c349718e923e724b7c41d1ef525864068f9092bf03547a446b38ce61aca1e1c80f07851a263388688820700d408141fd806e07f20ffc03703fd07ee01b81fa892b00e424a44938072124a24bc039092d028601980a0813b00cc04e409f8066027a051c0330145041e01a81068453011c114422b808e08aa113c047044d08be023822e821300d4084422d808e08b2082c035020912e602484b88977012425d44b7809212da25ec04909791ac633986b0928f26644a3488993462222439c9a310e5215e4d1885692a3268c4a848bb934622ea008c973002123de4b988f6912325cc448486192e621824a1c97312c122be4b988ae922b25cc48a490192e62402421c98b108523fe4c5895e91eb262c47a489993162262435c98b10d523ae4c588fe918b23ac46248b991d622e2452c8eb114921e6475887888ef250c23b49279286249a48fc943123d24364a1890c90ef250c43b496592fa3ee20f1c97d03c525264be897a90b3263c42c48b5931e22d248dc98f123523ee4c7894891c3238447d494191c22592499c8e11265245e4708916920b238448247e392821f8a4b1c94112c5226e4a0889a91272504449496b928226aa420c993108123ce4c988f291bb264c46e483f932220fa44ac99111291f8e4c687e28f2f26243cb48ef930e1e5a476c9850f2d22264bf87968e0325c4380488792de1c02442c96b0e0111de477847690e723b423b41e39112078a42cc88703c5215e44281e2829721cc0a5405f90b2017a428c85700bd213e428805e908b213c02f4011908a0042423c8470021210e4218010908321040084ced89221cb43e0851d01320aec0f8868c93031d3c3398f96877f203c1df43c7901e0f1a1e0c80f07810f1640783c49047202c4114605901a1812304c80d0c11180640686008c0720343014607901a181a345c6710d151a36338868c8c1b1cf430648139026260260ec8131839228e39d88a299831d247d642858e760a12154c8110551327e40b8f00991f20447e24c8790263eda63ac8131f3d319e0268f6098b709547b44c5384a63dba621c3131f09190e408864292d319e44b44c1f807a3dc260dc04d1f4d18e640886389833205c7b14c1184a63d5211bc04f046d08e60278238899701442654831902620c2417c813105d20ce4098832905b204c4164835902620d211dc04f0475084e01f82128c2b205430a43d5902e0f5230cc8150c31184640a86108c2f205430b4829902220a20f7c67f03dd120e33e84828d8b19ec362412d809a04b2097c04d025d04ce02681328263013409840b5809602d2058c03b0161046601e811882570134095469f8cf21a7a350c6790d411b0e33d86c28d8319ec36046bf8cf61afa108c03f0421086601f8218842b)) (q (ReplayFast.packedGroup 6 0x15563eb86a28a9f153c2aa50898826105c5aa507da0fa222a843c49311c22192842c7cd0ff940f603c903c871b0e340824d3585f2098469a50838f321e9c2dd50818e061c44297438d91c221c21c2c38d0f520e1283fcfd511d941f644a8228a0f71a5c25640f781ee1eda83cc0e10209028e02b805d099a028a83bc05b00ae01740fd889310de218c83ac10300120272051c4ad09521a0428381fd111e217c051507386f20db43db5071911e217c04e504ba0960412837c0e3020941b64348104a0d707fc1158895111541a6449886ea0cf096c10a506589fa4152831c2ff07220cba1c3c7eb070d3e6e0208f9a96e3136c0648ff2964f1a5c2584ad796662b5c1ef8b70958f2c9c1ed8ac695a70f941ec8ad29b5b18ec7bf4d239b5a36a41488d22a0c3342c221505f8b4a041282ec371026134c62708d30958b0aac1094ac3987e0cb46524985958a26141ee83e71585416e020803b0a5904563158114a0b30c3482c83cf0fd610d282cc817061a1f341e987170f6d2d1e13e9059168d3c5640b83131e2941663d083d2a0af053c0984115822a19545f150558eba1c7a6b8c1b51ae1414e45a8330a0a31c2c1e94f3388323cca827c2ff203d40be3de902ea09b0c4c21283ce9d2f1ef474b4bcf8e5a2f3a825c86110d9411618083d9078140f603982f8822b18f408a500989de1472799c1210fc236ea5eec2fd07a52d1e3a383fb104d26963f58b46822b045432a8bf2822b045430d8bdd134a24fc4248fd9133e19545c88f330f122eae0ad8baa9e670f748208fca97bb045430d8f3317ba18dc31d8bcb17721ef439889610fd621244cf882307ce2d1c5a74f9781e204b2799cf9717bb17e45ee4dbb87220bfc1b14b778832056c5bb4d7b874a2b9a6b4c27d07f20f325f4c12106c52eae1ee84151e652e261398efa96f710b44174b7787ba35a25a6c3130f6d045632a811517452d1e3e69044822b18f408a4b3d862610941e64b378eba1fcc26486be8f7307e43e1868a822b1ee408a89a58c3619444d28581177a2dfc319815b1755269630d86030c02056c277903c822b17e408a84250626186c32883f30c760f3c0ac8baa903f10941d383f308d51ee632a89a51092267c49f8fd9127615842fc81150c361fac1d38ef92056200440287b90f921b1c31d8bf316ee056c804881f07c22cf459b8d7b168d2bb61f0844295cf0c2c7a949a58bf2045418984251f4e21244cf893b0ac2197457389a515da2d343f583a7100220143dc87c90d8e2fa40fc8dba934b186c4d24ae7884a0e7c1f7846a934b0c4c2128fa70fd60e9c77c902b100211ac4d287c907ae2b9a5bbcb7b16ee2e243988d7a95cf2b9c4114fa787e23e9a824c3a708d53bde1cf830b0fb2100477b5047884209cc4c35045874a2002804c82320121cc41808b36a0870e9c4b650418de6208a819c30b074a0d12810c3012037056c1e2500990461bcc39883c516ed3fa60fc832e9f2f10ac18987f1208220ba77cc7cb1c170e9c4004ae78e561ccc5734be18afe180a5eec1150c3619545d186370c762f2c5dc87bd0e62258449d88490ac2267c41183d707ce0fa45a78aef061a1f347668179069607c41078beb179f12443464b13841e0d2a418c4350bad1fbe1c788008e8b0fdc60c45d787ee406a08ac11517c2175c520861b0c6e2c4a2ebc1150bae20c45f94115822a2f8c2eb81150fde29043a28b84978308947e34b0b89fa1c7a3a2c307083e202c7c28bdd161619cc3ef82250c6e2f043de8745179e15f47e38835918a1e5a3f7c1150bae0fcc5f18a41084e2c2c211875f106a1fbc5e790091c1535a61838f32932f283c1e948338f960fcc1868ef89063109c1f9883110661ea47f441158c3629046b481151722265c31b8bca932f15fc4cb827316293e463ae8f90822b18dc6b48115169e1efc52082ff1016175c5e5857f0c762ee44b08939124640cc7cb8bd702421f842ec8ce1096619c45f58f718f923dc27cbcf8d1f2d3cf637d86009bd71efc3999020822b0c341f787cd075a0d1c1a28d69162a175c5208115179637ac4b0863b177137ae1d6893b1faa1a944028bef0d8e0b3208ac3ad148225b408a8bd70d4a04c40908bef1e7a08946f54d698bae35a2820c71307aa05fc1e6503f8fca20c281ec63b16ed175e32a85d717e540ee3f386c48baf19545f186550ca227842eb8a40a0731f247b549a58f7e1ef459e46a58fce40aa2ebc43917ae04843f085810c6e18ec5e58bb90f7a258449d89391faa248c2ec85d709a620f481c89a5169e40cc47e82ff0d4a12e433a8ce0a07340ac1d687e7100a2fbc36382cd162940de3f4902aa06b40ac5a74f5784fa11ac23683cd076a0b8c3d08f56a0672d3c5f7903185fe1efc80f502f8e62208a5c7c307171d40b63988e98a0571f341d68800a05305340955027841e1a7a812c2250591408e3ef8225059a3f5e7eb8360a0430fac411501f8ce61f7c670501d87e6205c3f487cd075a0c34507834702f20f4a80dc30d079d406620f8b90a0271f6408b85bca0230a0c1e84bab8c0a180c27785811755403613683e31fa140260998c1b01e60f3a5e4c21b0d892e3e17f8b2496272c4c5c78bc904e615fc4cb48e98f9a23a2801c71d05712ef62c0857f17793ff609087e10bad3fde18383c09e673ccc1e04ff591721e5a7f7c2570475) (ReplayFast.packedGroup 6 0x313462591251a52016c6ce80eb1bfe137c702853b0d1e028c89b85b101ee00bc04a80930e3d03de23c84cd095644dc3ea86931bfe137c702868f0a76313462585230f6e07b429a871e8147133423c8693189631340878dff09be3814347853b01d6378402880410a3e1c7c049802f03ba07b413d916d1bda0a4405185b50b620d043db40a388f2043c0518de080b745a489280fd01ee34a4349810f1bc211e40288041099a3134625853b00b61a3c38f8093005e077413d916b0a4245b46f6829120ee0cac6f9916f04ca3e6c0aa819ea2db0374131877705e945ae07b8c4d099a11e4349853b18961a3c38f804100a2024c017828103da44dc25587d50a461edc2c5816a8a4713341a040f78a6a1a4a02dc4790d2614ec8928d2900823134625802901ee141c02d851f0a461c7a02dc05100b645ac4368861229614f46a640f788f213346268c4b226e12ac3ea834101ed4496349816f1ba214e429e8dfd9c0606c46a6496992d208da35bc30f005d1a6627a852e821f043c349d16d1bf9043e08784cd2249043e34984cd08f21a646268c4b22e214d4253856922d2097c08786ec8d2711e4266911f22d1043e23c80510082097c35b871f03ce00bc10a810f0d2545c6266847922e21a662918699095545c66268c4b0a7614e429e85350e3e380c6a68093037a370a8b7c0db033d45b626d8dfea2d741bc0828dc301be024c01751699bfe137c7025167860244748808330a2cb1cc427786210a312b460a78ad09ff70c1c1b38ffb077d23de26a85a30a2223dc2494fa3902e3e8a7a7cecd1e9e3c460b281611e21458e068808e8c8b1f1c32251618fd225fc2f2515f8e723de2165c75105954576339874f1279456e18683ef11d1456636d8804a2af0c4c2128fa6a2ab08140f7452b8a5614bc3a090e087130c4c21283a70711454e3d3879f0ff941e609b9078a2a305441b8812aa29f153c698913709ea1d742a950db8eba436a07cc525016103de07c80f6a29b14548a5c08122953c263a08f08a29702e404f51498e821a7a8a3c4d91f7545167dd9143925e17d215ec0f103290ace159870b057945060e981568d271394011801d002a00a4015907b0d2e17b410a83110fb21a4c89fc7f90f6d23de47b85f0a27b13a425650e38422438c10a513b8b8604c289cc9150ac544de23c84e1095144d6041809ea267099403f513184ae0eda897d09502590e061bd83810f6d44b6074812ca2570dcc1b487b6a253005400e807ea10f004c00d807e801f003c0048517210e027a265c517013d11ee23d84aa86831fa43f384ca866b0cd410a433782320cdc1a087b6a24f1d74360512588f2425a891c13f20dd448601a81d110fa21fc4348c17000a041288fc697095541ee274907aa1bf094c86f506d806a41b287ec73d21f944761ec8413088512be23e84ae98e731cc5f242a18e6e1e8a14bc2970de60a8234ac6951ecd446e07181430b4a401e08290070be144662ed80f502592406132825d0d3d00064808fbb000212da794c0dd1e51445e01c84d71f75254e3a3879d0816209a4a3c68b128e254a885c717221544561d290f4a2170aec88582b8a22721b408240cd819a444604480b4a21f00fc01d82baa21b020c04e510b8cf219fc8335109807200dc64e500583be401283acc17109e217c4349074a20f00d401c8c30a20b1ddc7674a0d81c6283267dc96511ae0f12616cc2d0b4e33ea873c5c921cd440e3b78c90a1eb19e433f90f4a2033c8c45950ff8dfe181a72bc6790cfe097c10a4c898e5a124472b4c819902169c64450fd85d61df287dc0d70ef926d63ef8417059a08944da50ef807a43ba87cc6790cf601a403386eca1ef1e943ce84eb0ff93c063d2879d1e0143d612e8214a1e71f0c343832ea1e309941db50ef81d6022c78850ed8cf219ec875c07b00f21bb2874c93f1fb20f02813c7d7204d439e26d84b71ef6157a872c851119a262a2f9c5f3120224ba871c7431e2d438623c84ac91ef23dc49745e38bba178c3db4c1f829a307a86fc1e5042118fe3e8863e95eb1efc3dd8af4a1bb0c5c14083cca1b71b1479c86bea1b31d2415d50cb8fca432a7ccc7b51f31264e38e82810506264a86bc66b03b2076c86986e921ab1dfc2338804a1a73cac03f90d18dd62012867c4912169433612e8218a05b1d5436d87788a4f16f429385ba8f0338ec310902c8eff1e04381877e985f1cec6174c8f8f8e323a307c14f0259182e3da860b0c1e3bcc1ea50cb884e20ba864c2ff0fc22222863c15102613e6630c85051f31431626487f30bc93fae60b8feaa1871fac5a650c18e860ae285fc4850d1142f636d835a969b205c5a64f098faa3c22718c1211bed192e3258e30a1770b7414c50b986260f327c2c6551f093fd683182ff1fe942de2b0893aa16b1a2428c90b3921a2532858c64f105942be12f8218a15b13a425850ab8f4e16343fe90a989d212aa853c30b0f6d429613683be9f3f1ed48488f9f07a53ef62b38fbca1471ea41a250a18622042c1a3509f857a0ae4101827f005d18be2c5862f1fbd42763f583a51ebd426e25385bea04f1d0c813495992b223141b350998dd6006403f50978ace12a284ac0f501e61eda849d03b0dd914ce29987090a55424618b828107a5423e001809e8d1f1a3c29184aaa0db41b4427508d88960742845c33f0231)))) (q (q (q (ReplayFast.packedGroup 6 0x33ea214c7f1085230725c4c421171146160b48ecca21f1c742818505221e00ba86dd1a92309409613482d32049390679190969bdf13243f990da9b0739046f781a91b0522a63398753044a22a28e3c743238d473620a91cca3cf203c78391e6a41b094c11b520b89ca179a692c6591a49479e8f38acca41310541df45698e7615a434c4e5b9b2638240d48e5aa40f15a427a8f7ea40b101c186827d1e9e25c41018fe0a407139c25843a382b646521a3c30b02220e8c1a3478b82b61e2a8d4c041007e1a8a8c2d185235148063638b36a3ff06e41b14ddf8afe377a8fec063005d47ee0a9811889f313e46d651f98252165407d51c7841e15548e38b12941f1fdc507491380a2164c2f180fa90d721ac4894d69886a35a28fbcadd05a62c0a8fac6230c3e2ec28f9c52f235b46b429849a3860e1ef44d151f18ace19928f7c7e90f9a0c345078ec4a3db1d7435f512d8db22cda84ec7cd06160e9484e8349022244b28f5c7bd101647a62be91b4a3cf1bf43c983be934715f44d151e58b9633828f1c61f17c1460e30f91829d8b0c34762474b9cb60f2472846918d221d2a5f4c7e117d147863f386bea39712448e551df8f421ea440149a38fc2268a8eecf23126a0f7430f8f30a3b7013c02886c4a3b313bc28d4973844a25ca8ebc3f90c9547568ca81a712c1474e0f282368207038c08148f5806a00e42d64495922623d424a51d1999624f28e7c7d7132d46d633991b4908f226c423461589fe193430a51cd82b6465446d90449c93392434651cb8b5a402407e80990329472640783070ee61f84685476589221f0433884ef0c3a1c9c2b0890b12ca3a843b28518a0671f3481950b3a166402630e90088787181c37f83c2a38f12148e2c0fd0b5937ee6fd9194a38712142d651c191aa181c37d8ce0a36b1f746704f8b85923e2c35851998c7602bc8db91b48f1715fc3a88273101e1c9c8ca8f810f161e4c8de475f8ebe46628dfc0eb023146f64078939127e33847ec86fd078d46ee3a182050569465630e9194a373050c8a251b7880e074c088919a9f0318742778f80a36b1d24389908121b2443c1048f36a33313d48cc452b8a66138429551b3807e00ec15951b182d603ac0cf51a98aaa46a434f51af88fa46a28d6c571095946ae3839027235313a42544bb38e4e1c8c5d951a78ace1a62589c7d71625464630e9190a34b01e403982f0a34703540584f819f0246528d0c26105e1467e10182baa33b35bc6e881c31ca5398607891509bfb35dc6ed81c31cc1363e6fe81ad0352363a8cdc63b015e067a8ccc5670aa518663d386189a5319cc3ef82251a5146463e08491232246562bf9194a32f15844858ceca32b13bc3035193911225128c8d0b70d19463e36c918d8fce1b028c5cd8d1ca206a47005185840e00ba1e7c435079d45fe8c2917f15dd46267c08606a30f1b245f84eff8e261c5c38e8efea30b0b741698b14a30715fc303518181ba0bea240c4810b35184e309871d0c2945fe16c8ac0a2fb1ca414e517b8a6614bc02084f69f3320342bf8acc9327264c7cc83d4a2f33f5435a4ebd9d7a36bc2d38eb8a2ef0ba439e877ca2eb09cc1838361844a0d841648f731181428e3cc90a29f6b3ed4098814d068d45ce39587bb0d1545c611981eea2df13e405787490a6145ae1868ecc9e6f15d479b51698e7a459e13e82b499f709cc3a9880f19f5447e1ec8723223e213484b512587ca0b4c890c26913e1447e0fc826d217542e613e90b89deb159c27a8dac8c9718ac77a45918b22192a885c31307a5419e3a490d920ce0ae2752c4ef0c423a924c6c82b0e1226324a3c7230d92251c84c50e193e2429645289a09fcf15dc7f34fd78fbe08947eb90998d920b3284bc30107be4292845c13f224141de3749098a0cb19ec8324997902e265a19bc153066d0006024800089c7138c84b4b71828e2dc2507c817141d11fe028847e981313bc6044ddf8f82377a6bfc07b1afd26461298990821f0504087409589ce0252568c04d15a1417e09f8104822b191c08a4ef98fd63be2439c67510e5216633b885883c719dc0f148578cee215a23bc67508ed262606589889b3b03546ce449384be124a347c4eb0d1d0cd612e8334a0bb0534896500789d2447a7f2c70522152d1e0a9908a87f70fec5a34ac584b62b127dac15120b938fe3e48e3e92df203c4b7495f84c2257a629c4e121c11c1e3eb8fb485531c1c1544c1183ca314a35bc03f18210c4618886b69fc313dc7f0816107a53ca60ac8ecc8b2f050c8034167815e19e427c85970a621c7c0b18167093a3f92702c40b1055321e3f28c869bff1b841708755226e1afa6fdc8db078937e637087c906b537b63fa86c49b3b096c15582fa9a532b3445e8360989b136c065884498970f648b34b278b6216d43db44b78b9217cc2e484b68d27077c0fe45358f921a7a291c75905f1147e2748b2689271a5c10a434181c6050c82f4007807223d460b8007092507b60688ee080b7016c6fc84d71bfd043e195810881f3114c0e8405b80b637ec2698dfe814703f40cf40958082035c292807f004212aa02dc4cd08f21a4c02d859d095214942908d291c0202546e180a31b3a16946ff4095812a1a4a02dc69300b602546e140f781ae03e204ac5390a7a380c0de8d4c8127098c794405b8d2611e40288041099a) (ReplayFast.packedGroup 6 0x2bbc4a98bf30e562abc55987150f621c146068ca503ee4b6c645905f187e414c198819102ee22dc30b856117c61a2431084850a622ee296dc7150f62062c0b8861718d2056c5f1505f8e5604fc0608c171f7631fc42f886d25320274004905e8a1319e45f587c306024b6463d8aef0cf62fbc38a80dd162a1d4c20985091b5a2ee28fcd2db1c162e8c33c8beb074a44545a791f915de213458a51f98cf22fac5a787c31c162e8c96c8ab515621c543d887170f661c1433f867d12a60adc5f98193015e05ec052818d0c2e2ee40178be323f22f5c96ec6490f014b6e7058ba3074a4b6a96cc3db07ba4b6296dc67917d61c5c38290f5169e0ad41ec8cad15dd4b66577895317e5382e3d2879d1c154b5e3d2879d1001320633c867d191644f4640523984d248e296acb97106e2f2a969c0d923414b463a186d90a69414e8298822a59f0cf41db52cd8dd21bac03f4fc18eb2014402584f51f811fb63ad87ed23b5463e3ac87090a6e1de2083c6db23c10036083800d03fd3f4e1348fd2a0531fa44004c118c4e159c2994a57a31e1d0c36c8c110a6918660b4861894ab295452b807e9db703a48144db59daa36d42d38eda909b44744269124a59719442b38662884f109c32a903e92b3256435a52c98fe2350a64bc753192d193e13082f48c2313fc32786110f4e350a808c0b51dc24042963c1d703354b1618087bf247d4b0e0908ffaa5833c8c5004ded846637b27bec57f1ef9484e3389212a37303148dc4f1388023c4a8ecc7310c42476295fc0ab05654af680b8bcea57726742b08334a5731d4416682250ed60b2295bc72d0f764ad63108822992f10745008225192e0b22959c25f042537de18b828107a937ce6c38e4b035237da6c2cd85035237ca958c26905a622a2769c7cd007e00f41a44db39b6616a47695005808e4012957c58102b61822956d24b12754aae3288781177d4aa61f18ad88a5314a40c9852ca54f1c74294454d8eb21532952c29f01860a62903c5611d41228e0ac88308ad3130c2a642f7985e15a4451920701aa0bda145c6ff05153a462b98e90a42f1f8490b52a38afe124430e85aca16712448598bce924b24942ec52a182b24a6a7b0cf610bb10b2e13482d705954a7e3248e3aa53b056c94dd195127615844859256a533188c75090171045472e2bf91caa4af1244750876922c946663a49198a40b100492b5199a3324812184c30910854a5e200929583ae11aa785c62b1e150a8637082a0a52711c41d38436a1631f948584b8d946a2e32145c28b0a394a464b090b7179d4a3e2b984f8a51b0ba490c528b81b20bea899c4eb22654a263e382e69a1b0e9c6865005847e4012291c0d10a46458a943c13102561fa484a52858f8e2092941cea1092242ca93fc62b24fd346e68d82cca50308945d044b789a612da93fc1690c2949166f583eb03f249144cd527d8c922e6a3ecc3f7022e1f647dc527b89ae136c8b244098812190a93cc4ef12c945c61f083dd1669077e11f81de979f1f045e74ea18f823a825d9c72517651ee618a9170866b1cbc3dc41e983d20cd27abc3f11ead31ee39787b903f231ea442d01f110938be3278e2ea4ef089458b4e058e8e3812377c57f0c3e3cf441186ef0de2338449c8efca4eb15fc30f83c6989f048462791c8a01b1ccc806527387be2bc23e9c4090fa53d767ae851ca2f318f48bc51a98afe15f45e8473f8e7e46a20b3d1b3102a18c40b35271883a2bda1e3c41f078d28061838a008a37191c28d51f18ca247c2937c273077d146e0ac851a9e0f11e425549879e0e24dc4c3526d8eb2154256dc72715b542fe36390be96171d64585526b8faa16ea934c1e50925499e3888530930f182437f8986a4c7194493152658ada19aa931c6370ccd498632886628fa71f4c738498d8c9a18a44c6525f8c6e16247ef525d8ca2199a83ec62b24b9077e0ef907d03fd30be3ac8c2ea4bb1934334525b8e121c443bd525983ae11b292bc1d708e1495615182ad0e3d494e426829c8caf18ac32b52518ae61dfa927c2e90e7a238a926c437244541fe339907f0599492e7ea82cc8a3719940cd85590a35492605384fb0a5d436e3a084f721b600ba860c27d218104be0a6812ea1b7127429447d78fae436a8e7c273247d4706139872b247d196618691ce878f0c1c406815b237a47041e346198cb213fc30c8d24a48f1cf43bd523f9f9a0efa806c3e3201a3f367e68822a42f192491f4167a42e059a922c8b5065d490e1308f58a48301cc17a5053a0a6266a361cf17226e1b0a28dc0990a3548b614a9008a2f310149164f3d9336265467089351e7943fe84a8132924b45e449243c7a1fe0f1a91fc41f060e203c2bf815b237a182437dc6ff0df6342c4c351bd883e0c1c0ad91bca47b1084221523b8d6e0e2a91cc72305ae1ee491bcc9b13e147b63fa91eca46b031c7f5523383f21ee44a58332a2030c0413681f9078a4404199523199c248be49c8600a45b1ce4415522b9e462512914c7d3081220a2913c7d30812209a912c1f9147d26860ad861f1df623647ec88491342487a911c40324430ba4236521f90461bc48c1521d8fe2307290dc7130571486639e82b8a42f1c4c7d5504d87e6413290ac30104e60f12872c24d21c945be318916ea4271c8c4b252119e46406a907c199033e022c0b54cfb8ce6)) (q (ReplayFast.packedGroup 6 0x1c343d986790e0a19fc3ce8cf707ce0f741f485bd06962b143bd45bd8e1a1c543d987051652286c7a78ac88327028c01d92d702c61c3438b87b30e0a09940c98a0b07a60e943748b710efa035c2de88e507ce286a5b8c1630756099401d870d0e2a03543bb81ed1e961542505d2d704ca028c21c81630e1a1c141eb86e90b7a1df4157c0d5055e46822dec7b10f3a16f496b83ab074a028c01d90f702c619e406b88e51fda286c54487c30e564a642b98a7a8327282c96b82650146026401d843921ee058c38a87b10cf21e741d283ab0dd210342de819302f602bc055861711ca3fb454b8a8914f61cac9414a0b8146058c37480fb01aa282a07dd2d7222a028c01d843902c61c3438b8705056a1df450e80d7197a239407d82d313f928761ee83e915a9033e39592988147033c21c92d721ee058c33c8705222a0ea41d283ab01462874143840d25d60fa467b8c950dd2238c7f681f9143528760b192d7019e44541d483a5014610e438b870501f60adc4e18a0ba5ae058c38687150e0a238c3bb8b6e8f571c1400c904281f74b5c1d290f702c61c144ef840d15e2238c4c28cf6814710e41c7870d0e2e1c1407d80a3056e10345788985197a1df422980db18f1028e21c867901b20bac2068ac115d22bc45648ad5082609cc39587bb130a4b14625861b014503ee21c8761050e103497583e9192a300c01b829119d632f406c80d101ba31e460a8ce512ce010c655823f16e1033e96b87170f66033c505806b00c6445407d8f1107a60f541b887ab17ee114c0d08c468f57018c03587a50f621ecc3d5879d01a2037450e8191039619b207dd2d702c6033c505806b00c6072c3d887170f662fe406880dd05d6317407d83d297f31c3438285c09417282c96b8439050e468487b81630cf244541d283ab17f227e44fe8b0f15ee4b3496c4bf9a5ae0eac1d490f702c619e41698bf9199e1ba47f64bf9a5ae0e9487b81630e0a22ac1698a1b11c6333a505c0cf25ae43dc0b187170f661c145fc89df18ba0f541b888e314152fe696b83a507f23f92505cc57034231a2471c3ab20ed033e471828708724b5c38b87b3019e0f4c0b081651416303c8d08bf918f20a4c6384c0f82c2059450592d721ee058c3d9879d181e44547a14a0b8cfe19f403591fc819f238c143843925ae43dc0b187170f660fdc505817107aa0dc4607806b00c6033a607c439050e4b4c0aa86790e0a461c13286e920ee3fb450d88ab13f9282e96b83f721ea0a1c87b81630f621c5c3d9870519162fe4635829118e200648d0877701a2018c78880fb87aa282c1b880fb032219b2471c43925ae43dc0b1870d0e2e1ecc38292ed07f2277c4ed8c5d07aa0dc40678c8b188231640da83ab259a303c06980d10ef9033e3d287b10f661eac382879d0306287406791a111c54bb63d9871707a64b5c3829115057631764ef89db1e2108de12c823697ef3174630829117ed4bae33c8ba515e22d445c983db11723252974caf117260f6c5d252e79e220f4a972c70511c54b6e38687050ef948d60a39234995b32b456c4ff18cf219fc01f825b1fe2084a8c3c70d0e0a1dea656c3eb1959440e31984aaa1ef1b1c4e1c1630e1a1c144e150438e1a1c143bc90f701ba23926d6d18717d9302e16b8b1691732fb40fc8af082c7382c0b1466f8fba1ac22cfd04320b90cc601b82491fd5058e0b18c0b106e058c96b8c0b0cf619e4501826520be0e9476784cd09d613a4972910300e2445487c86c7071e1c541738bcd16a20cc43378d091b5a12445dd43318e1a1c543d98705179a2d443e0866f1e9e36b45c98bbb07b20c042488ea1129e22e4683833101fa167a337d2db15e1167e3e0867b17e22aec884870d0e2a1ecc33787051e9e36b45c98bbb101e0c042488ea10aba3274618894503ee050c2cf88890fba4512972c7b10f3a4b9a881cc0b02c619e4173883717d90b9e382879d05cd302e96b83a51406058c96b910312a62e9433c8b9f166a1f0c3918c0b0e2a1ec433d879d1d9e13ac27492e516e60f846d68b9525322e5c973c6370b6d171e6728ceb101619b463c861b0192051c41191451336171c8da52e5a5ae058c8818a6b14ce1c3438a87b30e0a3d3a971c30107c20cba881cb3521ea302c33c8b9f0cf62b640fc8ca51d9e099482f84eb05f6440c65052e1a5b22cd296fcc270b4e330a96dc2fb05ba07e464852d983f232928fccbbb106e2e5282fc6790cf601dc03a86ec98cb2e5c16e8ade987f05cc1e94c0b8cf219ec5cf86c91741142657f82d715b10d3612d821282c74b5c0b1834c877b07e457741639562058c5c88ab50e1a1c543d9870514061b1c7a78e0b174619e45f58aef11562c520b1d2d702c60d361d28b4e82c719e45f58e0b17464b641c791f9059e14a4577895317e60c6c2848fe521ea098455a8ab10f621c5c3d9867f0cfa25c40528bb9005e058c30d817d18ca302c0c780fb077a0d3466a4c0b8cf22fac3958e0b17464b6420a92c482c733c43108be302c6302a284d1f91c160e9488a83ab0a1114a618087c304da07e44f885a1065d142628486c7140514265a783010cf22fac3e1895f04c20e3c5d192d9156a2ac438a87b10e0a1e7463d8aef12a62fcc395850900fe133461f84eb09d214a45dc9299179616dc0c885bc987f19e45f587c306020e3c5d192d918f6) (ReplayFast.packedGroup 6 0x341c2d38c3688cb4b7c664435982f643e482f826521da3e6c3d88ce71796061c5d1867917d6441c33d8ecf1e021b1c12380cb08a617041ac8c39186230d423a85a3092230ec873865d18790d660bd867917d62acc33d8ecf099a43e482f826521da3e6c1ac8d09092216a45dc863b1a2d0d660a18ff2832332846488ca3193a308c3b785a71795061e33c867b02f63b3c27580950cfe099411c83ad1cae061c1ac8457032232846488c8d19321dbc15f8b1483230d6420186790cf605ec76784eb06b211940c390f920be09948768f9b075a395c8848439099a025433f8239077a19b40bf81910b7a091c3b78d15196e321402392348b7b33246618c27141a31821acc187075a395c33c867b02f63b3c27590f90e2e1c143ce8827056a0d642de8cbd19ca32543b783bd97d60ef45a745bd8cf222e42938ca119221dbc5f9435980e21c5c3d992e683271c1438b82b5194e32dc6468cab0ede0a3c577418782f643e482f826521da3e6c1d68e57221210e433c867b1d9e3c0427584cd012a19fc11c87170f661c143ce845d08ce118c1e68827030e064c65c8cb7196a32346578c6d195601240a380c9055e11141ac8b17083a2e4a222d27116510d661f08b8b03ee3faa157cb6b16360f845aa41938f3a1c1441387b30e2e0f3404a86790cf6011c0c98b6516ce2dac58d8b550e461eec18083e1192a337c11f85c683271e7438288270cf219ec1578be717da2d2411187250f7e064a157c79d0e0a209c15787c30f762d42157c7230f3a1c1441382af0446064a157c7b30e2e0f3433d8bf116962e341f08cd5083a2c420c9c0470f3a1c144138439044a2c5c1578d0f1a22064c64142af844a1ecc38b83cd055e0d2e57e83e115ed0abe0238cd506b2171a0c3c79d0e0a209c04a86790cf62fbc5598beb16d22d3c5c78bf317221f0c1f0872b1956337c11185c682f71c143ce92e50b7a0abc0bd83b505de061c1a542af8e1a1c545b7417ba5ca16f437487610cf6025433f826504721e94386879d088a32e465b877b201e19b4636817b02a63d647f892cf21fa03546468cab17fa112c157417b8cf219f461289c3227a32cc2d38a0d172e263c62f844b0a2632ac0bd8bfc8ef732dc38a8705008200ec82d8a771966144c5fe44458ef61eac97285bd0dd2099436380950f4a19e433e879d13f22bfc807866d138644f42228b048f574b942de86e904ca025438687170f661c143ce81531eb24b3c87e8827086a2bec57f8ac1162e0f341f48afd082233523bdd2e504ca025438b87b30cf61dec3d5807301b2282c9678435079a422463e844b19a9282e97285bd0f560364336867b012a1dec37486c70cf219f44e1913d11c6111622285c093871ec433c867d13851eae33d80950ef64b942de86e904ca1ec433c87050cfa3d64178895320ee055433687ab11c6270e8818ce691c72f1c1128b5c8f571b1c33c867d0b3a170489e84448ef74a045ab45c199023082222c4450b8210d467f45c1886a30b22dec6790cf613ac882434b904e41da175cb73083a2d5a173c8a5053d058e19a922b212d03ee6508bfb0a26327204ac2e706960f5c04a8e0b174a19e45cf872b14ce29ac07d92d721ee058c3868705074a0eac9668b350b820b3c1758ad915fe07e419a826919610d2e04a8e0b14ce2e945358679173e03ec96b8163222a0e941d592cd166a0d2c1758cac8697382c04a92d701f6299c535816307562fe496641938192051c7f541878e1a1c14231877c81f7025496b90f702c6064c0c38ba5073e1dec07d8cf6830f4b5c87b81630e2e061c1a5839f0ef633dc59e85268697061c04a92d721ee19e45cf8ad9069643d4970434b874a4b5a0c3c09525ae058c38687150f661c141a58a6b14ce3d3c0c3434b8e2e1c141cf82e90ef643d415a4187a5ae0e9404a8b7314d64b5c87b81630e2e1c1487a917119ee061c634817b0695061e87b809516e645c467b92d721ea29ac0b187170e0a16f46458187069516f687b92d7034a0684681837118ad064e04a92d721ee058c33c8193067a43d4652877b173e2cd40fc85bd15b11dee386870508c61dea2ded2d703260cf487a809502c61c5c3828a6b031a0d2e3d582b68327025496b90f702c61c5c3d9867919ee064c87a8ca5069605d41e988b90b7a2e948b88b729173149c45c8b508a4f149c80045bd8e2e1c1417482b48a4f0fac1f18b28869743dc96b90f5194a33dc04a87170e0a303415d829515b22bc45648b3d1ffd064e87b8cf7012a4b5c38b8705073e0cfc5d28ca50326303415d82af852a2b620c9ca6b007a1c5c3d9867f0cfa43bc1e98b7307c62b6408580a5005d03ee87a8ac316a1028e3d9879d031e3d043364095812a2af405192d702c61c3438280fb11c6035487d40fb812a4b5c1d28b51222a028c21c90f702c61c3438280fb158616f467b40fb812a4b5c1d28b51157a028c87b90ef031a1c5c3d98cf707a60f645c9409593864b5c0b180a303260ea40a9803b0f6219e433e879d0dd203ec0c785b7012a12ac96d80d51f824b3207dd2d702c6028c0c986e9074a05d41d481530e2e1ecc08c818d22520f4c06a80fa8327064c051843925ae058c3d886790cfa1e741d483ab012a4b6c157834b09d244f429384aa8327028c21c92d702c61c343828193069616f6157877a8697028c01d90f702c6))) (q (q (ReplayFast.packedGroup 6 0x276c54f8a7714961efc60882851509004e17c80190e760104170803b007e255400b806f1ede0a940098a2b13c626fc5128a21144e202c13480158ea60b9a009c06f002e3dbc152804105c200ec01f895505f2004c4fa89d5153a2a941128a5e80270bfc03780171ede0a9417c80190e060104170803b007e25543b0880b0026276c4dc89d1139e432c11282351cce1a1c74f401380de005c7b782f900321c0c02082e100da01ac01d803f00e2004c7f68a9913de432c1128a3d1a6e399c148898e802701bc00b8f6f054a00fc0fc8e670026214c4fc4013807e01bc00b8f6f03f2399c023803b1a660104740803d1b521efc17f843900da01ac01880150026204c05a812b1afa234c6f080b9071e117c09b8c7b1c6613641228fea850b0c044fc826905f22ae41f58733101600ec01f804117662a7c0fc8e811a660a1453b82e70a2e208c91f899d058630325fec9e7138a0b5c5fe42b780d600ec01f806f0e261d5c15b4bfd93ce29745198a1f131f09cc64b48258f863fa239fc27304da26e217cca0b05f1143e4b087fd12761b1c90342f98c7a28d44fc8ab10ea20be43228a770e5a2ff462087c700d600ec020806f104a20a43a383d713b60bd413482d71d7234ec662850f131e1f4c50b42f98e7e01b4035806f00e228d47f642b785f20ada620ca7709222a1261ec72f131d30ee01e804119ce1ed44bf845d1f4d30e63e38e70986f145475b4c358fb62a42618c5a91ced30ae035803b007e01bc3a4827d056e43641f882f88e030fc4159450b8e7a0062173c3eb0e6219c40fc8c2d1e060b9c6f5899d085e30ac4b242e78a16145c1738700985b0fac3988945129e23ec49e88a513360a7c2878dea9857143414f41078eaa041a613c3f31679309660889c4984700f401d81d70c56067a503c2730f7a206402082e100321c8439d873d116249bc91f8f230c462724503922514dd22c601e803f07ae01844584a079032006439d8db9140d272639d873d13912a6602082e1054a2a62610c2ff174d305630f87bd0e623a644b04c118922188c6014c0f8e760062606c42f13e1280e01f80411405301e183923e980737ac80b8f0297ff0fcc2364bfd8c6a26f25fdc7e717f31b6c3fe49d193a60a944e84bf7864a16b23d5c30b0f550a163198284976700fc02087d50e6e1a8a5d3c67119f12e3e3988ea496e306f40da8ddc96df35e40dc8d48958b00f402087cd1da61ed42df4ac39c3a35c46e94a0da1d2180a505c7392511280e3e48fb2938720dc53349a183ae067a147c733051d263e338893d113e27c24c0c7c11911257e19a83df246d209e18087c50c461cc441349538076010460848b989223c0a413c3e11f9a0f02404c63713791f3e8ee89a1132a41023d5c39f1da51cfe3e7873e8f3b15b4797477b88aa2024822471784b2139435d86ec8e2b1384783470d95fe105457e47058fbe41fa345c72d219d19fe28b85a3174d19f6071906c8b8f09947cd45c1889a3faa2dec2651eb115761f188228a13053c7cb4475809a01442f5446590ba4432061c2910106030c04e433f8e5a42d207cc0c701f10cf623392d2867744ec25d428f84da48fa11ccf231521064e2938b9324e62d4204ac79d0f4a0254400419195d62b2c1128ac0830f1f7c3a9841d22e905ee57d841f15f903ee8bf85091745028e1488c7e812b280c04a86790cf609940bd90f921da3b3c82f8f9b099a13ac0c383b701f6064419f833b067a0c6c38b870501460aec17d82390326168c66184751a0d08e666484751a29064e33d80950cfe08e438b870505760bec0c984651942331c224828f15b111968848475199a061423244758ede11d2232cc9117fe31c40628295028e401219ec26502f643e482f90ed1f3619e433d8ecf09d6061c04a83b701f6064419f833b0f3a1c1441386c70e2e33946758cdb0b4633c431d818f0b8e0aec3b782fb19790cee3ce8705104e1ec4809835885732ee441b8bba83231e7438280fb104e099404a817b21da061c1db831b0cf219ec76784eb099a01c487c905f1f3619fc11c86c70f621ecc7a38ce704260d64143870d0e2a1ecc33c87050cfe0ae419e833b08ca2b140c8883707ba3d3c5c841918e2a1c142969107012a19e433d8b57173e2e845348ba3172a12446838d09196630c4603855d0446064219dc2cf067611d62248ba2867b33ac66d85a718550ae60f8879d0e0a209c04a86790cf62fcc5f68bf116d61c8c3e087df0d16251447d895112f2260411182b91b3a119419dc76f08e90ae633d8bf10e9e19e45f6872315760a1c88387150e2e1c1415c852d059e2eec3b884910aba34246188c070323050c83a40fb84ca02540bd90ed030e0edc18d86790cf63b3c27584cd21f2417c7cd867f04721b1c38a87b10e0a0f5c19e833b19ce064417d895f050e254c29683590b8e2ecc2de85c101f62eea2e3cbeb17e62ee4067c7c1019d16f633c8bb30b822fb45dd84911a1216f468345c1906e1ef45cf9299172916f6883867917da2eec2ae8491196630c40a1900486b34b545e6419182f643e482f826521da3e6c3d88095030e0edc19e8ce7067619e433d8ecf09d61c140c8835908ea1dbc23292d5244e2f3223acd151a0e30dc66385a725aa31944a98bcc86b305ec87c905f04ca43b47cd87b119ce19e433d8ecf09d62f2c23283591a2a) (ReplayFast.packedGroup 6 0x4c04987771ddd08d63e585ba80e31fa4387406f8e5209a416b8298801f2f140fc87c30e5e19c418d8287150e203c180826d07be003c19a895f246631ec0b1806d128a253c0a0824d172e3c8c45283c5254a0a7c071906f20da21b426688af10c244d4283848d096201bc2028bcd185a0b0c3b382de80df3a048578ed6801f2f14007806f172e2134582400f87be09b41808bc503f21f0c3978a87179a08d46f5823925c60ccc038825102820f1446b8561085e3c0c952829f09b2003a11cc72f150e08d46f586c707be09b40fc88b70ac210bc7818299053e0b3c3b58517179649445d440718e5e2f3454383df04da0c040fc87c315064b8c19982510282038c082886d10de233403888d70ac210bc78192a5228d01c61ef9097088201c41ce423587be09b418081f90f861cbc4ce899b132a158421788b51e463c0c14c92a525c60ccc1e284d9049a050433e406f8d8e0f7c1368301101e2f140fc872f0f8e0d6c5ae806f0fb61fa43f38bbf178e2c14500841d11c61d4c46b88d51ff63f545d385d10d6901be180806e80e32804582406f95224b04582406d8f860f7c136895f18f610f40b1406b84da0f6c904406182a24a1c3e683b6808324d47918f30807f004c79b8f7e807b004c026901480631ef430f8e992305009e01384fb235a492200cc26d24a6280200bc0390a26135478740138032005c170801318de00c4020806114ce279c50f87e5060e107401e838f1fae29743ad8b7a807b00c400b806113ce004c6378a1f083a0c1c1398a6700820b4400c87bb0e5601b4035803d007e01bc038834307ae280491f88d70c363f54562909914aa297430f875b21622962030cdb9002501060098db9002631bc00b82e114ce0b9c53040318026005c17080308033005c1708013003200c66dc8a328033005c009803d007e010400c870714b60ffc0304019802e004c3e6806d00d600fc020806f00e200c42aa8fed14b600643f283ad0ffe3e1437640318062273c0098017138a1eac4df8307007e01043e686a10d8e0b84168880b11621b6411a403185a20f8c0098db9002631bc00b82e10f9a00fc0208a5b0d421cdc36c8bfd14c1005e00b82d108be0b5200bc01704721d5c018842b0473004c63782d1106e005c3f282e1087210b417c89d3105e005c21c823885f3005c21c82e105a2004c1f482d3106e0be422f8c6f1452263c551842d1fb9117e00b92c908570b8421c842d1026005a17cc2d1106e005c21c82e10026290c63782e7885a204a00bc9f905ce276c169801685cf004c00b82cf080e46ca00bc01318de0b441708a4b07ba27e400b806f1ede28bc4c7883715520a9455842e19422004a16ac83713e5006617c801885a30be451a8ab8856f1efc1f091ce84731c0c15b403b85ae4482009c23905f228d455c801313b600ec6f5861b137a2a14311861f14ee254c54a403b946a08e44fc82d105c2292a009ca3505a2292c11c82d500262ac417c8ab90e4a0f8417382f915721efc01e803b1046186c20189a085cf27e4170c2f915722654791842115d90b4616a8013146a2ac417089f9059e0b5c16889da85c30be451a8ab913f208e4009806d00d600ec020806f00e20b8453b856709ea30ac299852d13b6186c3a083eb04d237ac8708fec85c30b541f98a3505f22ae40098ab105aa1c9440589f90ea208e401d804105c20b444ed83eb04d232ec7568d390a1a145c49e89951bd50b8616a8013146a2ac417c8ab900da01ac01e803b00de01c417a8c3b14062a147f682e108c2308c0ca92a115290b8617c8ab91f4e3c843da815925363c2c54a42d5802628d455882f913862ae2168c03b007e1c02142c1af0382373a009c013047328d450b40918b02181a018c7f10121004e00982f900820b840188ab913ea2a7453188130f86006439e89d5109a44940fc83e5148a228421588b520c628aa018c01305f220240188a85050a01bc036806b00e201041708fed05f2304428589da8063010417087e5190e191c018823914b629f41f38c151a4a2a3a11cc03105f2006439e82d1047227b460889b885a301b4035806f00e2309452a423985f2006439e8c870c8e204c3ab83e70472272c60a90b1139908e61f387bf109a44940fc8c111472228421588b520c6288a018c2f900321cec40987bf00820b8411c89c913d629bc1f3884d224a07e451b88a1085622d48318030850b303c53b423985f2303c528403185f2303c5104015a12e07e411c401385f201b4035804100de01c401882e100321cec39e8013069e10a41428ab913b63fb453b880b04d230441738a850ea61f2c85e8aa88027202417c80190e7a00c400983d707e600544ea89b9137e0b444e589c105fe281a00ac06f002e3dbc15282f900321cf439d804105c20b545408a3913da29fc53e8a6d10161cfc00a42d580de005c7b782a505f2006439d804105c200fc16a8813081e117c4fa8a2b153a2a9453881f9044a1244735445f85f2006439e873b0e420104170845f0e7e4b143118301140e27aa22fca3d182228da16ac2f913f22ae45178a4b05fe0b54503428593f210a44f1400f801e41b2009c0130063285c32a8c8680270be400c873b0e161c0c02082e1007600fc4aa803100260a1455c89d521960f7c522428591620fac4e090cb13b500c601d803f12aa0be42148b3d1572)) (q (ReplayFast.packedGroup 6 0x1ed42c684e70a4a03dc58984aa98cb18dc0cf4c618bbe04ca62fc74318bb1f2478b469b8f9a0ce43db45b38d3616cc2584c5998b2317412782411d35317662c8e8d048a3aaa62cc24304a2093474a4331828a0cc24f9c31313e51fce3f985ea98af098c34f4c4b9ade386c0da8dd08377371470e81a91abd06de62581bb034a06dc6a44c4b9586068c0d08d4e96e32dbc5b881a1034e355a5b7cc4b16e22dba625cd591b7e070c712400389aa000a53bc27314ed126e24d802e988f0eb4235464f81aa193a620c15b126a3c8c7e48efa947b1f9c51e4c3b8cce198c61bc15501b60b82616c5810c92180a615c61f23c63dd474b4c25827a173c2fa4c2389be09448a246b78f421ed42db400d82820cac006449589aa12542af447b83ca316c02784e90d2e1adc92a84f708f5183e84a860e96e3068c5b84c0f80f24902606cd5b1c3206a46e04a7d8ce20c0440787dd232629f25fec1f913e2326c5e74a9995322b525fcc11b114e06840d48d6497832ee45818add167248e45da4bb386020c1c58d4b7b883a2d625b6c0d100fd2cae34b90ae963f13d43ae8550938b19444e24ac5809e096403f470585fe1c124c1cac513052c2e3e08f1d2329005618083df00292ba62b7856b00fd2b463848703009601442ab4acd8f821f145a44ac58fd2179c55287fd09923b3a55cc7e70dd9252e412894b1e052ac603b807d05e92aa63f48fb0801f2cfc56f800f16f92a963f4920b0ff92a8e2108b54943f1b1c50f4a9f9b9a06a46b34a9d96aa0bfc5944a99959610745604a2f8c6e28ba54aca3515d12a4631a866693a7076c0ec89d3002615dc86a4a8f875a4a5a517ca2f0af23f7c00983b112fd170612685c0950b1ef490f49cf939e3f7a540c21b1f4129fe20c82ff101a16040908acd117a36ea036c30100d929f6364833494db056431e8a6c94ef1d4449e4a71892239545e74a6f901a4622536c82910561e8482842f984be099417c4a6789ae125a531c41d056d298620088e8939f0fdc4e74a5f86022e9a52ec27b22a9296e274847d09592966130825d056515963b780cb0ac927e61e990910f660c644fc46f98ab23c9a37ac6f90dea48c233cc6790f921eda52ac7430a6929461858344949700d409f80c71089291612d834494871f9c36c87c90ffd28f63e38bf88f2b1f9c36e870e87831e541e04a398ce20cb419191930d1920b6381882c946f1ce43bc425384a6474a519c2d710a528be3878a2b8c6e1e9c7ef43f587ea45ac13e830d16261d0c1078175057528a66988550944f203493c4a258dc21de21ccc3990a65288e3e58d2a94431b8481345798af23d6a502c72b140a257a47ac0330072187427787271eba23d2306c73d0c1a004c3d149c58f921fa43fe88010dca1b9c1d383b5144201444e289bc94431fa46d549c5938a3b7250fc38f1009285e4838935253d28461da83b3138a27ac3364a0f875a4812504c03700721f0c34648f58afe23d22d0c3330b420a7a502d0171409281e3de861f0afe23d448e890b006600e43989008940b00dc01c87bb0d19280e50183e707ba2c7a501cb6d07c22caa009c01325992806009919893f3004c58549f58026436a32cc0130cb127ce0098a0e9227004c48949ef8026475a4f6c01323dd27ae0098f368c97004c32549e780263f9a4f1c01315a1276e0098fe08623004c18849d58026435a049c0130125274e00990d28c17004c30549d18026427a4e7c0131f3d27360099064932f004c4cb49cb802640724e4c0131ead164e0098592938b004c76849c380262822171c01305c5239600988e492fb004c4be49c180263bca2dcc0130b7113f600984fc89ef004c27b45ed802617b24dfc0131e9926f60098f4a9373004c502402f802600ba03fc01300fd26860098f2a8a2314444d08ebb0a263ae24d0c517186d144669f8d3d0a2234ea4c9c7a91001257e3dd8d728f5f004c3d78319062e09f4585495384763fbc12c88048f6319c43e182ff15991eb63d887a70f5a1e7c87f42038f9a045c10185ba8ddf202c37748e38ca24992469c80d1ef922c62118bc0856f0c0415b48af87c24b12145c6f3051521be3df92448e371ef493a46b58e361ad2429c26d12bd14a61ef8528908f1efc971455d8e661572417c7c12545202639692828f571cb485947678c923ff22e8c3df0ba1138e3969190895f138c25747658f9a3d0a3adc0d101690d1e3e683468eaf1f347dc473f8f9a3e8a383c7cd21410d163e6834487ff16241ff470182a6201237ec2e907e245a20b3c74102cd1aee4068f3c8d6b1c2c77f46a1901a3e0234ac7cd1f6919f63e18c7a8ba31f0c88045558e12443a2a5c72921751516406876489c71e7c855401788f2138a001c513000e217c04f80030016005a23fc6bb08fd14363e686948407004c8b583f50f9a045c0b28f1f040617b2054c013094e163c2f684f7015214c2285c01302d2182c4c944fb8dfe1bf4406857f1efa48ba230c1a31aa908d62c482348163018c00d840b0161117e38187090aa110ae0d781c11bad0ffe028804d12f50e6633681810b310d6e4b090b71d410d262a585450e3d0be63e6834885cf054488c9073025604c42f0909485c3004c8994229808e211c11442df82820cac1cc42d58066031442842d189aa00e40648145109d0b0e00987a70ffa25fc1328f9c8473) (ReplayFast.packedGroup 6 0x17ae3f4897f0bd5335e3858cd6827317a467887b5132d04de09c813699e31e643cf85e8826f04dc678813d1b311b7e36c8c5c808701140218d4c8dbb1b7436f4cbd89b617d22e2c5c523c9289665e8ade8e6f1cdc51244a38f921b9425144a58dca129462f4d3f961a2f7c1128b629a7b138c5a44d2f813234ba610c6730ea6289a20bcb0d16c6105c5ce44c58fc23082119c7f523da449c26282329a77105c3a9902485a70b4c13482989a7345b44024d3792be2ed2699c7cb0bda430a698c91b238d34be39482d71a5709a414e4d218fce1b643614c97a102325c29944c18eba130436e91e096eb1f345ba88009a3f24b42fa4d19901e0c043e290609a2f20dc5b94ad7841e4b42054c749015117262178ad6878717342e48e0e87830f041e145838cea160c6704d158eba4632688c7bf171d1fbe3d087a90fdd343e36392389a13287c6944d078fc20c1c6704d0388260ada0f7c281062e07ba67fc7090e221de267cd18f24d933de70d81b91ba133c609c81371b45185e1749246876f044c08b83b68c17182c30b4ceb88f2401a0f3c1e70699339e2738f86846f1b6c11b4ce58fd6330a66fc7eb10021e841c54aa388462a8a3fdc7fb227d0dee079837b0265336e0d181a11a99080610081ee999b09f494645b982221ba42dc4c59999a36d20e0cc590382396a227c743089d33563d3897f2056333e1da811887131fac1c44ccd9b66168c2d28db09993030405d8d20998f1e9c2db449b8e9231ac7d5853104fe09ec24d4cc5a0322902661c7cd214d32f616b8b049973111458d4b3b8f7a1eec3df8b3a996f0e9c40248e9a0561ea44744c958e66325265ac671101e0c048c98f029967376c72e85cf1cbd32c618083d923cd297e4078a5e995f0c2c1d290330fd648ea4e1c11913852dd61d88b74995b1fac4ff4cab8e7a3e925bdcb0316f62de262ccc59035606a46c94c599c1206bc6aa41bb8376437c62c4ca7809601442a74233846600ba4d7c9af1d52114472147cf8f7a187c20a87ce994b0bfc3774c9b97622b945a28c1117b52e0e2088b6296eb0ebc03f4b238db2317a567cb75159e2e0c6088b22992b1cac54a40158e5e00525b8c0cf15292dbe5c8842116292a7e6fe8c9b1c2a06a46cb42eb85d62bfa215cb7116de2a7c0d6842a8f67056c64a47af85ae2b52053c7b30f5d000e0628002804f029c0134a01880e2802612cd8f23392dc60ac8b70855b1dd41564b0b89a6309254ec61d16151d7e5d98a9c85bf092416f413f8caa1d7a09cc13f02711a4e11f869284171b9c1054ca38e5a472a489c029122527263f389c88ef70f643bd4ca18f7e414a64ec4172561276e38e89da850b360c1428d4b035635aa64dc1ad03623552386c70d0842106c5b947ff8f921b9c3ff4c998faa426a58fd10b0869295605d80c11a3928a658f8a288417082c52a4a3b806a28ea514c4f5210228a42994ad783e201ba416c0d31dc120ae4c28ad6905320a4415879910591a8e1d68470889f081435144498892113a64bcd311cdd10b6216903e992b15fc5064c9189de00c263fc62b02d5113e63f844e991b25ac41d4c8b8ed21dbc7594c898806067a642c47d0b35320e3b48e748ddf1ef43774c6d8e06499a453c8a71906068c6364c839ac606846a94c7f8896111c71e4c0d8f8e20a2561cc7f181922b64568ac3034606846a84c7f8ede1da475f4c0d9d761dac7754bf9981a2fe40d181a11a952fe66b581b51b9d229e6eb8d75036a3882230cc7f17f2118445346df8dbe01fa640c7bd201907066ed81c11aed07ae18a81eb070d0c461888f52825f03a40974b2187ba2c8263fcbf91b9531f613189d098f70a9c158871e98d71c248014b138e06486a56dc6710ce62f9a0b5d129210e05aa234c40305c611a24b3c7250e522b6a2c7c0250b1d0dae1b589670f6d145e0d581a91b21001e28b800683772c4c12482511d15002e0dd800a8b1f00a40b5458b8b1e162c9074c698e164a9a561cd610352371a215c1b11a8d06de6a9842b1c0d002e56181b71ab207046df4007800e31a401c8c1710be145c265800b1e1d31a642f908e96db05940174b139cfe092c7654a61911a07fa4f4c04f04aa01fa1e3c581078d1a4653087a92055065e31b8196855b0ab434849d180962db24e3c0b70dda012c03f41bb836e06ec0d781ab1a8d200e3e683af10051bb637689d1138d16362c68d7493a3031405f8d18938f34bc05c8d748ddb030406480bb1a3d16362158e58861f1d841794197832e31aa07bc4e701ed065e3b08197080e045c187819f1fbe420c3da82f914c21bb4204c0d91a690c3e20380af022e3f7c2cc87b50b1a401c7a24197938e09940cb81170b3213a4204830f0b7e28d4317cabd106e29aa0cbc117138e0ec47ef858f0b3213a431782650cda31a407b83f70036065a4e3c1170f9a420c40045bf83a6075403f430f822e1f3420083ad11d20d0c3da830f0b7e1a5c95946ed880e045c7ef85990f6a16342c784e91e8a2c4c80386ed015e3eac3a4871323b6274200dcae9003605aa07bc0d701ed26ee4dd89e905ae271a224c449089d31e66cd8da10352351209bc13f026d31c6292900698df0144270807e98db06a46e44c6b822e420c8424137828604dc6ec41398272051c6cf49bb85ba0b644dd40f7a10e03da634c117033e06640458fdf0b32))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc43f48c330ca22cdc7d084c909823e342b78ac512ae179a2c1c63d0c7618dc31589e10216120c25a8ba516d610644b08939117e186c1fb8831061a05640bc81651ea626c40f8929117da081c1c78b6b0b062f643f081210d620d942598f7124ee2fc225ac9611092267c30d902f096a1a543d8cb4f07ce2e8a34ac7bd1092267c49d890b0ac224e42bf883724ae2cd45ab8b9f1bd6413c3e48ad917421d0c69044b58c362584424899f205e0f5c39884ef106205640bc89b103e24a4425a8ba317d60fa41fa8aee896b15fc41b8b9f07ea12d22c1c7e90b261cfa25acad916ae10d457f82f301f6108c3a88269197e29ba241c10b0c6e18f41ac410b87e6042c1b3c42520910c268488dee8217042c1f9830904fa30cc4e2856f0ad6194408a89831342358c18ec99307a50c2608583f30ca2120a0f3cc330ca204562b7856b099226848b0410b82160fcc315863d13c218dc31d81e7055a15fc08a8bbb16722eb45ac8b030f7a0bfc10f8bb70eba15fc5ac8b030f7a0bfc10f8bb70fce1f843248423024209f452b831d176a24e43d891e3117a05641b187ef07a5087e3f08834822b079c1f981151e5e15bc2b589a1132611c476682e302f2306c0ab41158c7a18ec31b862b13c2042c156857f03ce0a1c1dc86470cb604544b0893b127215844858309043e1f9c4e4875d081e295c1b3831d16d6495c5b2436792c224ec485856117b2495c5e9431d85fe248c45f87e102423d847e3421f87720a1c32383090f8a23d44b0893b1216158449c827d07e6205c4a9821f16d62d9c5af8c1523d6495c17e831d06462d947d38ecd14ba1d0c105817902fa306c10a834908ba31e210fc7c50c8e258449c8923117e24ec485857f04fa205c17f904f17e22f545888aab02421d9c21187e1098a160c2ec836724f617bc1b18be70972087c1c7874311fa264c1a488451d9a05f4376430992c224e4491893b1faa3dcc2bf843916a22d0458d8a19142a2bdc45689730f7a30543f0812116960fb42ec92b9203e237c25a827504e20c22156cbcd17522cfc5ae8bbf0f7e4a7c17f85810fc224e480f8ba7178e40e45e241e78c7a18ec31b810b03ce0fcc31589e1055a120e797837b076a0ecc574437b9a7211c2156c61b0c8e04544b382ad17762ce45d68b5915ba0fac45842ad8afe13bc4b0893910920dec15684830d2a25ce2118b1a855b2584424899f1276158449c857f115a25cc5b582ad159525ce4b98deb117240e45f6497395c2131481c8a94915b258449d890b0ac22d4492b90391691120e4b0893b1ee6212449c84ef0afe120c34ac7c50d2a229e8278d6704d22b2a34acbf1055a2baa241cb1b169625cc564437b962e2bdc56082ad87d630520f3cbcd17522cfc5df8adf0f7e0fac96e410b87e6205c315863d13c218dc31d89cb061a1a448158cf10d4a0eb4351837b02f204440c7869502161f6c851840f100a0b3c8b583d321220ab412d851f01262ac413387130e3a0a0c0f3802f1ab23cbc4e3868108e6120c2598647022a259c6b88d73114e12544564d738afe13bc4b089391092248c6b98afb1ace2d9a6b9cd731ace3e4c5ea4d739f262c1a6b8cba9160a2d745e384ef115135ae32a866a9acf19cc3a9888697bb05645ee479384e6411c3c98a269acb0f744d14d6381e236f476f8d7e9a67117423183cc9a3719cc1398d1a812b025469947fb812a1fea1c0c09507011a6e04a869a99cb02546724c7b812a31ea655c0951955330e04a8cc29ac30254897460f812a183a23dc09508f5018604a806085cf02541734349812a0d226afc09524a9357604a92868a4702542914d5b812a3e52489c0951225356604a9162964f0254593473f812a1cfa6abc09522550cde04a83368bc702542f14d55812a42525a6c0951699354e04a90c29aa3025478a408f812a023a076c09501d91c7e04a871e8f6f02543db4d4f8fd22dd2652c7330e622b72458c7e1194920d63398835116135365cb804116f9352e21189729a9320dc59a4d43906e2e722a8c0950eb21c2c38e85509a4f1c2c389877899f3250c8a145519a92154267bcbe30c922f5a633c09518ce44ba678c3ef188d1bde39e827d0ded33565ec864917c93336185838a996b4884174929296631efc3dd8b308d632f645b585811fb630b2111c2230d61328e5d68b59176e2c0c9568c2c95a72f445b18bb11a7e04846f38de50a26349a563cb9b173a4a7c5ca4a8588323c3253fccf7034e06b46e14a7d873e2b9a4c9c7a113250ae615c8b948c2733e42a7460b8c16184a538c7c319691a560778cd486f70dec34a40a78e7a029a151c3f11999079e15181e686d71f04651425784ae0daa00dc64d0035260e678898294731f0c51c49f98fc229fa4c2c7c314f91bde40b89f88deb1bdc37a49258fba249201fc63b007d20ae30f8a84801b092400643e38f8229c2147c3e3051d1e96415898515a62b1a04ac7a51a8602521a2c25f06890e167af8a51070a1fd490644139606104c5bc4d498eb215048b1877c8bc317840974c6b8bda16ea1b9c3730861085658982b318d63e3c10a44d189a212e47bd85629a8f361472247d18c7e1f42645cdc3035235723e8c7d11e0a3d2233dc67b102a13fc82a4aa599163b643b58eae85871fa42f38cf10bd2014455282c28acb245c2b24d458a4a44da3d7c7af15f9) (ReplayFast.packedGroup 6 0x1cc43de83dd04e6301a1a4c67311090cfe3e486d90e861b0a182c83715fd09d635182cf115109c65be8b5d160a09c420e82730d4a0eb490282cf1ae109c65ae8b0514c62cfa10ac3370329079e1fb8756839b0f741f38b24821728d408541bd88062c4a08dc9391c69042e31e862b0216046c5f2414b82c22db208dc10b0c6e18ac5e1863b17621cc45f1861b106e2e7408d8b8703ce2d8c0a5866b037a07320a5c62b0c762ec431b8bc303ce2d8c31e89e10c36196c0a541e7934a1fac1d38cb7168a200436383e10f92033c5ed414b97621cc40a58bdf0d4a07365a28a631619052e61983070f7a09c208dc62b02162f8c41b8b9d0c6e2f0c3de863b0c7a186c1f983670296046c0f38be317861ef441b8b9d023619ac0de8b4507e60d9c5b18bb113c22f448d487e116c60bfc3de84c10eba15bc0e689a11112290c10a411b87e60d9c5b1866b037a2d1417f89e117be1d3c3ef82750fd22c3469f8423055e15ec2f485e5023612cc4ac42af85fe3424382427587e60d9c5b18bc313c209c65e891a9043e2c320a5c65b0c5620dc5ce863717861ef431d863d0c36052c6198b630d4a2d1417f8bc30f7a2ec44f08bd123521d743f081cd111240e410ac67117b507363de8731123226548178deb15ca295c5ed8491147216b20a5c65b186604763158bdf16c60fcc31b8bc30c7a278431d8bd123522c344a9821f05fe2d148ad902b075a063c76d90a3100a147c56941158eba3e4486284c91bda165427e410b821618dc31d863d022a04740a58bcd17762e4c5d291cd134a2d420a5c2b906b21cc4277814b134a1cc42778d1702b645c4018411d822a18f431b863b0c3604745dd8bcd0fd626941d38b51100a20043e286c70f9207345f6411d822a042c31b863b0c36047410a8bb916f21c9411089a5167108860ad87bd06020f844118031132a1bfc9084215823a04de39884ef0f7a1fac4d283a7100a200436387c9039a2e2c5a4815b026d0736277849106b60cfc32385591e5d04765d48b7d0e62056c5be89a5167e1efc1f08823132a3c8c90a8b04822b042c31b863b0c7a04545dd8ba916b22ee45bc87bd0e36485c3ef8bad176e079c8fc4115821618f431b8115179a2e4c0ad8b6b074624fc7ec896f162d0456085862b0c7a278431b863b0c3604541ac873109de04740a5cb911746056c1ee8030823b345c1d1893b121615843de8695106e495c5ab8b73173e1c6c80687df15b22b5c5d04115822a29046628b9117961c6c0ad87db104e40d208ac9e1023a052c32381151e5d06f620083ad0d221a8c40281110125045632486470e6213bc21b81a7022a32e455181bf15fa04de1f08030822b1ef42bf81370f162d545948b81138a04545c58b8d0d921c120d3c401188d052e60a83d7086e11b4235814b1546311c1a5414b92c224fc7ec8c1507ae24e43de857f188e0ed43af82af03260b8c80f8137208e13045c6413795fa2bdc0ad8826823b2df45ae811d0c8e19247978bbf0ad615bc3f48b75022a27144d08d7f001e10dc234411d82b613bc302893f1fb225bc582410b821618ec31e82b9096a120c085863d0c360474323866b0ab213bc18988170fd6269409b8b510f8a15bc2b588e512fe201433c86c70d162fb209bc9a50c8e19ac2778731026e2d3c5d1864907ce2f5c018856f0ad6069c0de8d3511ca116c29e9160826f1ef42778313102e20dc3f585590ade15ac472897f100a19e4363868b173d047631e8137096a042c5d2811d0cd615bc2b58d3511ca26ba08ec1370c7a12d44d28b510fd6120c5f98b1702162e9416c87510836258449d8f730ac224dc18988170c5618dc32d865117b204740a58ecd15e20bcc45c8fd317da02cc3e48bf905ce20020a5c9a516a21fac58b8313102e05f40b08165029608cc36386d906b62fb20a5cbd90f8a1c9c55d8ab712c224ec4a48fd5109224e4277857f13c22fc41108d67236a099c134827504e20c1410a8af0823b04041cb81cd023a17bc0a5422197da36b41ad42158ea21c9c3e486790e861ff42cd83490d8e11cc37687710cde21042ad8221109d04de2418961096a042c60a83d7134a1ec44d287eb0e62281c424899f127625247ea890b0ac224e42778313102e18ac31e89e10c6e18ec30d883724ae2cd45348aff173e37ac3a887c90cf22b6440087fd235e42e41058b231d9a113c1d586c70dca39845d0817902fa05840b2821515d2271c09b8d67005e164c167827504e211cc5cd877123d619bc2ad83050442341225ac10b0c7a18ec15c8483021618ac31e89e10c3612d4323866b0ab2160c5f98cd50ade15ac5d28b6b08321c9c32384ef0afe353c5a887c507220bfc3f791d5232a05640dc86b107ae0fe457882dd08aa239c45f904f06be2a045f847ef8f8a24ec49c890b209e14645f88491166e1b645f64583896a191c33584ef090615fc085862b0c7a278431b863b0c361ef439885830fde29045a78ba30c9210641f3839105fe2f5c8178031133606e445f904f06be2a045f747ef8c8e19243de857f106e1a5459a8b57173646540ac86b107ae0fe48178ad9133630448278b9f225a2e82358c7e9102e04e41e787a112ae35722c1c3f710620c340bc8f531e8a09741d88ae8896b120c2bf810b0c5618f44f086370c76258449c88bf096a2e945b5858316a21f14799904f17b2)) (q (ReplayFast.packedGroup 6 0x26ac62c454da23a2c3225fcd4d178511d65e18b97167e0f9c5c743cb91c61fa41e5869d0f3e11d4402863f12fa15dc67f8651097e153231fc3cb0ada1dfa2f5c8e5024e17aa2f7c7311676208a1e5c6510dd20f2c37585bf24c90f2e32884fc82d711840e083cb02d517a63ef85828b7329ec5448a9706b62a822cdcfc1185e1ba437585bf1d21163e2d285f08b071d4c1128f8a878f1f841e3455b86f619b22a8c34d0ccd147e4ab8d608a1f0fac41244838f9a27cc24144fd809a26ca260c99b1236267448585610afe188c39887bd09222f3c750882f22ca40242d5824b09ba46e225acd550265120e1f78b3c88e73b347df8c9e88db1fa439f4233a3da01441194469963e0f4222dc3fd1871114e1fe8c8e889f075c40f4417826603cc20b4429946a2eb21cfc19b0332033476d8460870b09cc3ee822525850bae1cf838484e30bac844827085ef28d4572413f8c6639b431f82f7060a10a4066813e885318cc73682f70ace498431f83050ace19547c28c96860b2c5c1828b148827159c385863b234e3ef40568c530d6909c613882ea88234aa45b94387a4fa2e7209bc13702150d9e2088d6482f72a8c0bd434b8fd61f346b08cae84eb3e1c33c419196062ce45da912515b904de1a58137069a06449324137869a10a409b879c846f2e7460a8b948323191c31586370c761fac4d289ff167606445e18ba9167e2e5c1f392aa83d70f9c59041918c6e26943f589ff1676191c31d861b032207ac189811d0e7a0fe476689ab02b207c48f18849133e08dc13a83e7182a34da13acd3d167108de5ca84e3173d047608e841d23ee2b7459c8b03176a0fa413490e11d2d07ae3238215182a2ce45bc8b9516062ed41808413238106464d287eb13fe18ac31d861b03220c4c64d873d07f226ac0f88bb1168a2f6c5ce83e7257a257a0c8cbb1168a2e1c58687310e1a0ada09bc34d021618dc09b81910542207c1b3800e826f196c1a6810b0c5618ec30d864703220a841d38cb713261d648bb8c95103e09d40f5840f192a04dc1108999159104de09b8b7883d70e9c15487bd20920e1c23783d7046e1dd441181eb0e3e26542768dd484eb09d45678c9504e610844578b44882f3b6c8638f52869b042c053834b8ada35aa177c2ff07ce1bba053c2ef0f9a18f4053863b177618dc5e6862b17ca042c0c88bfb17e20d2c1d1919511462e4a1a5c63d174a18dc5e6862b17ca15fc5b589e11276105c7b98b93069a2bc469d8b1685df18f40538b510c7a029c5b5863b177618dc5e6862b17ca042c177844f06962582227c63d0c6e2f343158be5174a1f142bf8b6b13c224e445f904f1e662fc44db8bd885df2f345f2857f1776278422782ef12c1113e3e2893b127215848278bf10eaa1b6c3f3861713fe2bc445c8bec882f24fc7ec8939060e1dcc80f8af10f8228845f643978ce21f0c4fc4367880632d21a6c30d1ad10d2e323926485df191c3ce427195f6104457e4215a2e22dcc1f38b288323100422d411d994a2e541cb8c14814f042c31586370c76186c053811d03221c345d88bc316c62e745c3834b161906469268bc316c62b946408b86823b029c08592650c5618dc31d863d0c36196c08e81910e7a40b432382150c8e0a8432887a30d8e09c45bc815b194509c64b0835b12762f9c587924b16c908565be8b9716ee2d720c8c61b0c7a18ec31b862b0cb604741a6861b0c7a18ec31b862b0cb604744f089530e1a191c21b82150f7a15fc65286470ec20a843288adb03222de45ac8add172a47245d64191832230541ee8396842b2df44cc8ade823b10dc1549223034e04745fd91590db60a943f3879f07661dfc7b78463004a00a42c791a30429047632389e10a4e3294138857f0f7a30545bd83671605029e085926505de196c08e810b0c56029c20b834d97f61b6c15287cd0efe0d344024417886a254c20b40a7814e042a20bc4171a7e2e744f28e390896114c74e8e8f07f20fdc8d28ec0883b3054398839707ce0fa45648a950f9a143a1cbc9611276242c56c8397173d0bbe32d811d02160bbc5fd86db205a0a943e6877f100a1cf41a6d1a522610bbe08e84350cb6191c1dc810b0c5618f44f087610c6e18ec15080a705de10741fb834c883b1ef42bf8953083a2c0c5ac842306cd107621a8190869b4374418874502f2335c1a689b08323305439887bd083a113c21d83e90896064471c42ef85de2ea2053c0a71ad10bbe582873109de2d745e38adf193a2e5a13acb0116122afc6088af2823b042c1f9856d05de275413a862b0c6e19445e187bd0239116e1d686910d4616e440242efa2b21b6c3f3877f08ba0bba1b3cb59176e0abc59c427584ea1ef42bf865b0c8e0fcc21c83b9021618ac31e89e10ec218ec3ac82a10ca20d9c8bb840f08b62c0c32382a916b22edc5d68121044a0abc3a98925167212cc348855102f23b1222dc7bd0e62305420e844f92c224ec4858849127213bc2bf883d134e23742278aeb072e2f9a227cd67114e09a41f6441d92c224ec4858b0f15820e5e248922d252109d632d83f3021618ac31e89e10c6e18ec13a42ef88da11ac17783b500261ff43d08d27079909d63ac865122ee0d9c207827517510d9e236846b05de0ed400987a30e1634cc156c7a10f521ff213ac73109de2c145ae8adf178e0ab413482748697) (ReplayFast.packedGroup 6 0x1d3c3578c090e3e1a84550828d0e86277a058c0510ca22a32028c051009a02c42f38a8c8163013c54481a701622af400f804b009a041c54b862b153e159c3118a7a820f06dc00f85670e7e192453d84ef156a1d3c3398021009e2a2430f87250afa1ef4405801f0ab2013460a8961020e302449d85611216259492b83bb051a2a8452789df23560e2450d8a3113fa1e7415741b78ada007a058c0b1003d069e00f81d70cbe19840d380b18c5e02c20d3cad1250902c62b68ab4809f18dc00f83ff151a189454b804f157a15b455a862f032e3be40eb8a1b1462199c3df80b10c8e159c083c581101a29ec71d8939236a1cfa027c63700a2013c010806700d24a248af8c750fa21c0c849915281630c1c17f8a4f1066286a00fc1070f16069c55a862f00c6019c31e87d31c0a3c1417d80b1003e2a82058c62f0c7a3c14702802100d2191461c8a53016212ac4dd8510803f007c03382111436277c16e81f908b6320c3d241a78f16041c55a878b020e075c031804b009a019c4fe879d043e06dc0d387690ede286c14282f5080611ac824838f14620bfc811873e843f0144025854f03ae10141e6843707e628c44fe8abd1ec62a243de880b00c60144027804d0e7e193432886b5044a2a5c8d48a8d0c3e087c09082fd05fe37a41e98a1b02f2456a1e6c1d7080a2af43928f631512109421583cd0c9a2a5a215c61f084a1fac2f28a4f0442286a202c06500c60074202863d0fa618e47318e0513850f3603280630096013403380690cd231fc21541078ee6204c22f87730096014493689fd09fe2a5c7e08a7b0e621c742768ca70c8e184c36387591016041c39b873f0eea2a842dc87530f760ffc54687dd0f02160471d83d7127624e44b28ce104e60bf41e68a4e88bf1dcc03180510096019c3d987d70f46282c53287b10c26117c3ac926d0d8e1df438e82f10b0627dc52389b507f2306450947d78f6645e4028804b13ee117c3ac8fc124da45dc3be8a7309da13fc4eb82cf15261cd4134880d157a1fb4553842311511ece5058a2d243a2af23d8c051020e2a9a3d1c8130f451e965278a1b13be214c55047a394d6106c4fe479d8f3a01344fe8a4f08460e24518479d884227f23bac6710ce62a6a2c1c2cf0fbe018c03389f705e209cc39e87790d8e160a2f2c04f009a1792357c49100a2013c30f835b1dca1abc751477394161e2c55e83cb0eea012c02886130d8e1b8493684ff14161e2c01080691f8212ac38e85b914f62a5c5508a8d0c6e1eec2cc86b70cda1e040b68183022e0f4c0eb87730f491e661348c208f171954653477580a2012c323854e8ee711cc219473f80a2013c556875d207517961d28ccc89fb420c7e285990bca1f5438a4115966e3e8412c84fd024e2ba408a471b89923dc2388c7c523d11846315861107b31c4410a8b9307b22e92388c21516a11bbe28687b68ddb355c40045719db6067220ecb330f4a3bd45018621163a10745968649078e2c649649170883b2c74599865322e10f1e0ad8581060e107c1e3881d1419076e0eb8403015e466c089810d03b615c420e46db9996289a361ce13034206a471681ed1b29163608586648a2f051406385c0836f163428b81b68cb32f9466a896086971f3476289f322d60fdc1a3881706960e943ec83f71af6205c67280ef20661fac1a387cd06263b1432c870b050635843eb838b08fa1b7c12946b1882a4112351ce030342394a34dc51f195d1a563a98d1a8d231cc4648466f8f9616ec2cc91530b8e25fa301c0f11f6d0ce634b83390d362c9c52d45778f32331a2afc4db029221422a6c4eb1589127628a855f10d6041224dd04b2299107631b8e648297052c6ad43c9887240f20a5c3f904fa25c40a58205005a330412d80af0e921c4401f863b03a63d548f9414b87f202bc13e814b20cd0d8e18c81611d99052e1fc89db1f1e09f44b88cc104b602bc01f863b03a631b40cd849d0295076e32082e3093507660ed81d900fd0a963bb866c838b188c817411d8796166c152861f023a07143f589ff146a2ce45a08b4909de192494f841d182a24ec39e83d7042a09f48cb41c5823a0a941e5859b146a187c59c8b41166a2c6c324929f08320d9c3f08121182a24e449f8b2907ae0fa4223844b117e21e456481c506c609f45ee411d946a04721c3c9611272246c948832d105d0a8623083c923150476152854d0796166c1c38b790c7e0a845ca83e7085215fc30f87bd176a19c44af89f9132a2d6449a87eb0626180c0ac8ecd02390e1e152861f079615dc1c3902f133a266c4ca82a10ac2246c49a866f179e0c94417466fa53e2f4a1c3c2ff07960f9c190838716ae4a446568b9e8aef0a94277857f0c3e1ef42ce880b0796166c2bb83d7042a0f9c1f58b9b158e2b6449d89390e7a09f42b0890b236a33b45d08b9f0fce37fa2bbca070c3e0f2c60a902f0542192454584c117a515361e5859b07c20c042a68577070e473431fc649085115de30f8bab046d153630f87e5183a321c20786470f650a9651a87bd10160f2c2cd8bd123ea46a45d88b45173a1cc41f38823133a266c4ca856112363c8c2a68b87054a2f7c82791b516c632b45ed849117ee2f3a152c7bd23ea2ec439888231336246c5a2880b0fce041c15289ff0e2a3d9c5ed8491182213142d68ae516c603f439e83f90626))) (q (q (ReplayFast.packedGroup 6 0x7ee30f8220837f411c58140cf9752033c5d681bf16f207ec10ec45b177507ee49a857f0f8619c4406861f03ea460c56e81591d9a0bf4189888916b21f7c5db8ecd06260fe418441bf8e4619c440681be819f24d43918671101a033c5bc81bf94ee2c0a0bec649255d033e2e1845b177618fc77e400182fa0d6c324810300da05f4406857f10120d6c30e89810f8613bc34580c509b63a844a28935232a253448f882f0d5e124406780ff0106253c45285590c8e23d433885f5126224a4495893312d623f442e809d23aa06fc0dc81f903f601bc000888906060c7c10e84bd08ee27ec41f421d9d42253c42589450e4645741448455107500060fc8ea1129e229403785f5126225ac44d892f128a254439187610f1e19f410e87e30e9e4574135883b072a000411386b2843b1c641c9914514d2075c2c641fb91fa22ec391828d14720c8c194915d0fc612f41af8477008e20fc10e805e819f12443918c11019e443451c885f0b96347a0bec06d02061a040f08bcd02fa2efc0fd81d7026e49720fdc76106b105f65e6876106b218842c08723101a4a7c3e18939109213144cf8b5d1046113c1f08b7c80db040c3e1806d1796120c39681fb179a18840fa824b172e0f9c411899d0ac245cc0f884830c422e5c1f38823132a2f2c56f8b970e7a120c31085f9097e205c13e83f922d20aec1728523160a11cc20d815902fa05bc5c7874b03623632125c62103ea2b7c12583e116fa1bf4151915703e202645ae9173128a25344a8890d23b22c142ac82cd22ee1d545e3424b8c4207d456f840305d21cf439687c3104626744ca85611e4645cc0f886fd056a2df4133902083f701b434081e188b63c6c007406d83c22ee4081806d02062eec30f81f515ba17e4927811c80db2ee439c83a122f23c6456e8b7900da2e520fad2bb1bd507860818ea11012251449a91950c3a15fc4c084ef0f861a2c26d80c503c2443443289170ac507862bf84ef1012040c3e1861d0d163a844c084db03c226a447d899b1bd620e20f0c0c52271040e3408b391432285459f84ef09221874566857f03f6191c0f088091d42260434580c5128a253426d8559126a247c8ca882f0d5e020c081886d122a21847dd809d047a0a1c0fa82190ac60a1c11e876105b616340eb928b1cf242b473941e1967207ec59f857f0d022b3430e849103c2247449d882f0b561abc8ca84df020621c449986490be907863638b3f0e5a187424884ef0ac2242c5e785192012092c06284dd052a0214145907103c10a5659f84910e5a242c80484ef0c3a146406285590ac22f3c3408acd142a28643388a270a8a1d345a785631fe628dc4888b5110ba1abc48c891b126a266c8c18823052a4432357c57f0c3a124441781430b5507ee3968b3f0c3a12442778a15143225841ad8ddf252224ec49c824b09be242c48d8519201220bc0628143109e22340f085451fe507860f0828b03f51a861368301092222e45fe894b128a10f4720457b8afe09b418085d1078a235c46c856110923c0c2d4860688db15ec2368bbc8cdf19241e58bbe8cd319cc4fc466581b2460433645998cba0d32257c5bb095e166232dd05d026604c43d685bb0b3200ac03d8fce8c9718dc3324231946a2bf2100c231040118be13d919e8a031f0472485aa84ff09fc280871e8c0b2f8430284ef0905184e17f87c50afe13bc393880d0ce61d3c3ef901f06921e5c49c84fb118a47fc8ca4465a362066a205c46512550e862058c8e86170c2c3e6905d1ac20de47a9420987420824528460d8fee330a1fdc15907f50cfe3f3833e8c1704dc3364483946a2ea21ffc3ff0cd90836373820d0a690bae3e68817184e41342128483068e0a0463382ea8bdb28d45e14285850a052a08ac4c90ca204542f345eb8fce1c3a2f2c7e70f2a0b8c40345c7893e00ba1dfc307077d076e32e813681db03b48fd401b8036076a2c6c01b0b190d2e00d834a8b7f006c33745bd803617aa2a8c01b0aa1076600d81d88297006c0a544838036120a053c01b014d0d3600d834c8217006c0854137803604da2dcc01b0ded164e00d8b748b07006c61b4555803631aa2a7c01b0db904e600d8138812b006c04a450b8036182a27bc01b248512a600d917a8623006c1884461803616fa22fc01b187510ae00d89ce880b006c57443ff8036274a1e6c01b145d0eee00d85c68713006c30642e380362842054c01b0151080e00d8202807f006c01f42e18036142a11cc01b04710abe00d82e08543006c2de40138036004a142c01b1401059e00d8166844b006c4fa421f80361552108c01b13dd070600d89ec836f006c4f541a78036192a0b5c01b13cd024e00d8092820f006c7cd40b18036273203fc01b132d01a600d859280cf006c171406580362392031c01b1381014600d84f6809f006c2f6404d80363402025c01b137100be00d802e8043006c03f401f9342006e51a801a803b18f432a903f25923a14414401b80ca00740108069009e2a240d3801b0c7a1f4c7828e05080a286c08c84ad154223444ef81f9141629ac4ef806300ce2ad417d82dd1ce630c46d3401b803e159c00f8051157a069c0278a89004201a425480b10afa29ec39886230cb6191c2ac806500c60074025804d00ce01a40e0846102b215b4326853f0a6e006c39f8ab5152e05ac40b82a10ce6) (ReplayFast.packedGroup 6 0xfec5dd406d8afe1b1c3e18671101a16b478d8bbb0e5601b4346894511f6266c41183e714722e54072d15716b243243ef8085975a2cdc5db406d9e362eec39583f90afe1f0c2d680ff0b5609f440b8a7514f20a1c363867103e60cb419288231336234c3ed808509da13cc036885b195602845dc86c9176e1d7435f91371daa35040c48136810b3c6c5dd872b1046265449a899b06c60fe42bf8671101a460c30081590c8e17147668c9f175a477c8a8813880db13c4279883e8023009400081030f8617e4008868500da26540428ba91e362eec8fa83e11045021603689951232241c00080110d0e040c0fb8685006e0c0401282870f861a042778221032215fc30e9009105e1abc2d58519018a0cb426f80e5109e2174886809d010a37ea072cf1b157501b600080110d0e040c0f98685006e00941438681126a01b427780e5150e05040c8862107c208846888e35133a05740af8585044d05060728a8702060004012801100da3c8c34381f30d0a00dc18082870f861a04338880d043a050444485850b0e17fc2fd819109de0c041f08221078a267413c82279216210c28c851d10be031404e4141950e13bc49a878d032218841108607133a05740af890b0a32147426e80c50282443210ec0e5150e040c0008025002201b427789350d0e07cc342803706020a1c3e186810ce220342c081911112188411085d30c0e2674439815d02be242c42185190a3a217c062910c8283217c475884310e61aac25e40e582060004008802500da24d41d1406d9e362ea43428226802301b41398b03043a24d4036827704f21bfc37981030602009414387c30d0208b45438a83032218841f08221133a266c2b088b50d1a0ccc19784890282004407280e30c0d00460089112845b19c4406857f092218742718bcf0f564a444448501129a172c486891f0a321abc062840b197901b6081868100da15fc241822d132a092a116c06d0afe120c39684ef15062a1c2c3858502060c0400087c30d0219c44068f23127a064431083e1115e208c1e2899b02be22d4423833304a205040828867112a20fc42b86a906a20b1c116406d82060c043e18671101a08740368888843b00940818681128a265410e8bcf04970644110c62107c217ba10ecba90136078e78d8bba81370c041f08a3e80db040c012806d126a1f6c00086810ce22034277872d127a1a9c04d83a3032307845e6409b8e5a203433884ef127a1d3408189350602000436387c30d0218841f085ef0c0e28144ce899b02ba057c2b088b5179e1a34199832f150e2f1c2448141020a1b04433821b03c620fa036c5f917523c6c5dd872b23ea0882012c00102061f0c3408671101a0094007857f00da29e453a8add16f21cbc0fc830107be09b40c8821d13e24a9414f824f037e026c04f810110be0ccc2e88899116e22cc0ae85611e46222434690970916210c42b835d057e092a10ec3df060207e4397857f0d8e1f0c450842f11f622d452f899d0d1a0ccc19787db0b520e3c6f58e1f177506fe13683df060207e4397857f0f86305c422885f112a06fc07f821d053e228444f88fb116a297c791832f078a425c0af835314762134125868d10b2122c41f424b8d5a08b210ec09b013d06fe13683df060207e439787c30ba216840af809e832315fc26f84d90d961b3c2808bb71772187c51e8bba81370f7c04184f30af501b63408025001e15fc00081030f8613bc39684910c3a01b40fc8c1111721eac94883e3129a00cc04d8647121a247c28c86af0df2064c5c98abb060229c44a585cb184501b63408025001e1874248872d09de000408187c313b227740c8819300da2bc20c8c02515aa040c340800f1e5a473456c4025832200941f98f2d00021b1c08187c303ae06fc56f8af1043a0e1c3248ae1166e2bac36483cb15dd087630e872d10461a444ce899b02b2242c48d836a837f064401281d707e63cb4081821d179a0fac0df421d83f2187445c84e3129a0564486891f06d506fe08181f9032200940eb83f30d0218845028c1118062a1c2468137033b3a0c7288e23219a3ac428b8ec28323040c5d48add03222e540eb8f2d1776187c1f9819d02b2413409b839e833b3cb45dd861f1bd6075c4ce842f07d607e4615863f1606238c0378bb88323087456e810317521a0430f8deb133a10bc0c840258206009456f845b172e2f343108deb133a10bc8928b04804b040c0128ad91822116c5d240258002040c01289d913ba033c57883fd14da27744ec861d09221cb427787c30d0246542718a9d127624e40fb84df1216246c28e85190d5e0314427885d013a021422985450779033e30e84910e5a13bc3e183e700db208c348899d13361584485891b179e14748b286af03ee020c26e80c51ff100960818c1103f222e427187ab129a253c0ac8099123e2294417912501fa2c5c1fe863d033900060008ba900da1c8c08187c3004a25144ba8995066a2b7478d8bbb0c3e208c8fc83d703ae04dc581866d0ea215643b882cf08e201362b7856b003d0096000810300da06fc5bc80cf09da24d45d4857f0ec21f0c338880d04d62d6417f90c911122eb43ef8bb704963c6c1fc8bbb1bde0094848815923c6191c026426b8ec2092c78d915723f1092e581868115ba2f041f588ab17763cb45ca41bf9e460c040df42279776)) (q (ReplayFast.packedGroup 6 0x6140c08cef1802020c04f84cb0a0e145466c8ce3164e339c19b41018302300207fc16d18c503961f782ea801f003c5e240cf942e4592042c10b0cd901be5c58f051725009e3408001004a1cec2b9863b09ea469c7de8c53019a49b2012c0250872009c037402580de00940008085019e052c5c840cf8296026e68b8b92810b3c6c037c0e5019e3cb4042806f18162fca037c0cf00de0fac012808501361ebc5c8409b810a0b3c04d806f019e07e400086810c76075c1f98471219a3a0a042c09b00de033c0fc872f004a003c3408acd010a0fac6f5899d133610bc45a89f1052e099c37f8269013200c411881591f862bec17f833301fa0fcc0eb8194810b033c7968b1704d22fcc0128b9300de07e4397800f0afe1a045668001101a113c1f9808481373cb403780cf03f21cbc012800f0afe1a045668001101a187c5c98bf3162e0fcc227826905ae021604d8b6b0132251c14d8bf1010a2282072c0010c76191403780cf03f2003c2bf8681101a0bcc07d80e50c3e2fcc58b8ba511561b1c6d687690ace34547b38e7481cb19140fc8681159a39dc7b38217219a08648578e93005a00a40ee81bb1d4e01f403c8ebf095a046475c8daf0072122c07f8329063e03945f98567158503960fc86711bd628fc4ce8889085e1ab44f8826904de08a2067c02515aa2bbc0008fa915e220dc56c80010c7639a204dc63b03ae066c0cf8161199e156a013c02500021a042fc8749029602bc5b984030c76075c0138464810b23ec262833524022f62037c025165200040378f2d03ae2d442b3860a80df3ea40084025801e0004012806f010a2d3c59a86390e460ee43408acd03262d4430f8823132a3c8c5c48af6810b01bc012800f0afe1a045668671101a0c040428aef077a2acc39783df04da033c5f9861f104607d4601886f051e026c4ce899b091e0944444842f116a0d4c9528a3b0665033e042806f174618e40004085804a000432280010e460ee4340800f159a064c04281fb15e10216180850704da484413681f90e460c044a2889f116628fc5048335254a0ccc55d86cf0da204040df406f804a003c000806f010a033c16e80e4819f003c012806f019e2d443228000819f0004007802500de033c072c64515e1033e000800f004a021488f84410a510216037864517e501be1dc8681159a1cac30f8527104626742178837169e2bbc1de830104da21bc147843d053100465a78d4916a1003e0088681001e009677a8000802300042cd8b3f0022116c5e68adf07d62f2c0128bcb0d9e000459f8011010a2d7422d8bcd15be0fac0fc872b15062a1c34083590ec61dac1f9863b03ae067458282ff03f21f0c406826900de108c61e86bd1142227c2fe8cfd174e0d5c164408588b6166c2278358804b48e4582401182960006036848300222df422d8bcd020600940429157172e0f9c95b8995126a0c4c00086c70f864a7c5df80cf166e2f1c364866f1795033e2fc845b179a3ca423a408580da120c0088b7d004a00043638103010a033c5e587590c2d033e036802500222df40818001090602143648bc7019e0fc422d8bcd0d8e1da41b191d90132075c09b819f0e020462067c45b179a1b1c4838935253e2cdc5df408596ba0bfc22d8bcd0c421cb427787c3172e0f9c1c892b7133a266c48588b5065e43cc0f8851d06b2026413e873d18a101b6012808506c60fe413e8f1b00da1874277857f00021b1c0818681019e0c4c766815902ca465449d80e5232e1cf41198dad17e5033e06781030afe01b400080251e361b1c40685f9027205045b58b3717b2131449c865882830094042806d020615fc30e80e5232a056476687a90f423ddc0004139820601b430e857f000200940428f1b0d8e2fc4072919502b20ab476640cf8afe01b430e81030f8612440008025010a033c2d683f904fa3c6c39684ef0ce220343648139147205042b09197179e1cf41928bf311a6266c95b41418f861a04338899d11da17bc17f8b6a827300043648025010a0fe478d806d0c3a15fc0818f3f0fbe03945b4919502b216e2067c3f904fa3c6c30e84910e5a13bc2bf82870d8e1f0c338880d123a24642b0890b232e24d45e790090a321c0c39e919503e207dc04c8083018a0564159809d1d9a424442f82fd0f520c4c47f88891eca1b0406786c90fbe2da2067c72d09de1874248851909ba2fc492b86d6810b009478d806d09221cb400882870002040c5248a4d1726033c5b98403010a24742b0890b179e40240f8809924ae25545c8408580da040c2bf861d004a3c6c0088b9301ca46540ac800114920a1c52680cf16e6100c24887c30d0216b409c8909121623ec4ce8085179d04e630e81d706d5039624887c30d0224ec49c88490ac2246c4cf8bcf0b5a021619685ee80db0044012800102062de4072806d0d0e1a0c78d8bbb06c6039413e88170d8e1f0c0428b9507ce208c4cd88b520c62d641898ecd02b2059401884ed046632ac5db86c91771021613e88170d8e1f0c338915716b20bfc0428bb70d922ee4174925b195502160428f99124215fc3ae8b37175a18fc09085d909664782042c7df0fc20212072c61f03c501b60088b790afe009400086c702061f0c338880d00da247448c891b0ac224d44cd81390d1a3c6c5dd882307ce0c845ca80e5111104e6378872b0c0e) (ReplayFast.packedGroup 6 0x33d466e800918ee119c030400d9db630a2004cce3019219d4339876909a1001e0688c1301b231dc0a8800317ea06c467981af19a60b9c22e87cd1d81000e0018ca9001205441b88cd3000e3364006823d048a090467a8cbb020e036406880a118ed00360068c29006a001c66c800902a2000c654804719d20d3c02986770cea19cc115889d1136241402c825d017632ec01e8ce309b6214405b8c6f0972337201ec4e701ba00f205dc00900b209741a786770ce6000c654822b112a00346148035000e33641b88cd3008e33a40298c4d19c6139c4f1803d18ee034c050c1af182501661a786770ce6000c654822b112e22340038cd900120544674867119261a4c143805909b6137c6718cf50126099465d80f70522300202cc34f0cee19cc0018ca9045619c4004800d113a250444d8c29006a001c66c8151008e014c42880b707761b5467a400d800e3364004837906da000c654834f17ea19dc339867101d22c9c60f8b470636324c11f906a800f00241b88cd302a2000c6548ce9069e19dc33a86730ce2135c0068c2901d2001c11f82450482324c67a8cbb168e167424b88f911e2226c47e822f058a304c63e84e519ba12ec2e1812c801b33a426b800906e2334c0018ca9069e014c33b86730b4e027c47c88e1113621c4115822f04820b1465d8c1301a23b8402c4009800632a4674834f0cee19cc66882430456225c479800d1852002466c808b89ae027a004ccd1000632a4121834f0cee19cc1158897111a0034614805d19262b9c674889d1282028c67a886910ba014c2748b2b0d2e124c143802d095a401c2ce8507015e041460080090141017633b8671065607fa006cce919a20d3c33b8673000632a4121822b113a25040518cf5112a21ec44b885d17ea05340038cd909d2003460f85b10b6a0e04669805d18ee05b40c08c63180200cc045826304be32ec0618c9281170d3c33b8673000632a4121822b1136011c674802113c602dc2af8ce280bb014c21f900b03a232ec05b8263020d003652887eb0671001e1a786770ce6000c654822b112e23cc44a804719d2014c33a86710072135c42284970b4633bc0c2818f18ee0304600400399d22fd433a867106ea0df41c18cd100ba1674006814d164e336426b849711f2258c0518cf5000614343db85891ac1000e674837519a201742ce86710cea0df41c18bf5001a2c9c66c84d7092e23e44b180a319ea23cc4708039029a0dfc6698053192609240018c77000e02dc02f80490366040c66e85df19e5001e12c89bd0a9a3374671804905a1000e0298185030233bc6008007000602dc2a68ce2801b01741bf8cd306ea33441c1837d19d20d3c0298c2915ce0034463895d011633640518cf504b213a49348c9306560b7c4c5843f197631dc0a780d90041028e339867104a2137c36a408b80ba1214689400d985216746688ce917ea19d43388869111a23cc0068c9303ca3d9c3ea87b7009e022c5338cd8811716246148ce90b5e33bc1a08c630a12022c0cf405d86fe334c1ba8cd106fa33a41a780530ce619c402e8cf504a2137c36a895d1282258c47988cf073a0e6c21f843d063631dc65d8c1f029e036412a8c2900420cac64989910556300404f8cd909c2139c66e8ce300920b5204fc6750ce2169c24b405d86fe334c1ba8cd107060df41a78bf50cee19c402e80bb197610f404f87b71986143460f8c9318520b7c1958a61118d027e1c1837d17ea1e7c06a813d017632ec02e825906fe334c1ba8cd119d20d3c029804909a6028c67180cb013e336423e907b14a2324c60f803718520cac87240a399d2134c024805309d6278c63b80c7013e33648d7847d20f6141c2928c930146300206ac0bb1976017412c837f19a60dd46688ce9069e014c33a86730b86177466e804909a612ec48188fd119a262c18d8c1f185200d45258c4d18ee338c27589e2817702ec09481270126338c07a85dd19ba035405f80c5027103d667480bb024e024c67184db0b86017412c837f19a60dd4668838306fa0d3c5fa86770cea19cc338860d0f6e307c2868c2919260cac0ff888b111a23f446384bb05be337421f89bd01b231da05dc05d06fe334c1ba8cd107060df41a78bf50cee19c405d87b71986143460f8c9318520cac0ff888d118e110416f40bb87060df45fa879f01ea02ec06a813d99ba139423f40bb87062fd405d8ce30192183c63b40bb84b213ac4f18c77018202ec09ccc01019a304a06acce909a6012402e837519a2014c5fa86770ce2027c66c847b14a2324c60f80371852213c1958a60813f33a42698049069e014c33a86710072445c02f88cb11c2125c2d3839b18520c6c60f405d84b20dd4668837d17ea015402e809f0492093407a8c931976079423d8c5b19b204f409c89910426053406a80770dc60bd209ec79f19d2014c5fa86750ce6170c2ed85e3024e33cc66e80930976338c47e84b711ee243c2d38cef0ac630a40c28761021504e66af821f0901035633a86710126008467180d51802144c24a4103834a3e5c631409f97ea090c1288249195233d4649837d07061bba02cd06f18c5014e0298c77028e33a2029c0531852050c674405380a63b6c624813d19d1014e02980590cee19cc1a78ce9028604f40a48c29189233440b680e906da0dd41bc8c63195208ac44b885d17ea)))) (q (q (q (ReplayFast.packedGroup 6 0x29c05b80bd900a1ba43758460816f186c05381550eb202dc05dc77f0ef21cf419e40b78af2004a05ac3b502d60ffa053c66d011219aa051c30b082d02863728460813f2b943248ae081271984085408b82fa24ec49f8fd90f25022632a81db0cba042c315863d0b3218dc4d28cad007901e61e5810a80ab01e403d8ab90e01011e04388d4808b28d40eb8045008e0152036c59d00d9021e4078d0680ef01dc2df408388460e12030c7df0445017e13d820080bb075c945405986ee095a02bce451ba20d5471b4055814e0a944024047808a075c0238053869a19b2024c165005d011e1da82ed02d501160eb82e9074e1fac403804508b2011c6fc83a71e5a156c315856d0c1600f2023cdf90fd60aa43e690370d3501161d381d708d610041d381d70fd6201c6fc8f2d196e1ddc305866d0c5600f65f6802717c900e65a9842115f100d604988048067108c20f823080571f847fd402988963802006cde31d12173c74340098216199a003c04909a6145a002c58909f9000e6748007001230a400280031892014c0068c770cbe19846798cef0386169460980290a7a3372004c005001203fc00280031892068463b81b90cbe33ca014c4d30be600aa003c0050006001c6244009801a31da003c5cd0b9e33cc29c8cdc800b33a40018c49000e31dc00280e101ce03fc614400599c6001c63b80090052318c0028c2900a605bc600803302e633ba019c0c509b6169424e4029800a30a426d8003189206e4679865d223633ba002c02900a600144948cbc805300d40198101185100260038c7719c6000c6248009182606d4631817319de014c0b68c290b4a126c0b78c008013000c62485cd007233ca003cce309b6000c624803d185200a40018c4901c200d40298009126606a460980390b2e163c2ce8cef000e33640018c49120a00ac66e863b226d00f667184db000631240d081a918c6304c0bc81ed19de32ec0ba8c01006614542b280088073000c62485cf0a923372015c6750ce6173c25d400799d219c433a800709ae125c2d18cef011630a40018c4902f2318c0c281a118ed00a60d68cf2801b000c62481a9035a304c2a08cf2800f001c63b800d09aa133c6718cdd000631240d4853d182500360038c7711c200e4004c0031892011402981a1035206ac6318c1319a607b465d80c700be0934120824f048e33446548cf5192607941b78f38800f23c401c800719d2169c0028c28800f238443880031892001c83c8c28800f23c401c80058006312402286770cea06040b68c0118c6020c073883e8007000c0068003000e180c63180e3000a33640298ce90b4e0e34045400798ee33a40018edb1852001466c805309ae169c04f88f311c224ac43885f12246170c01e400580063b6c0038ce3000a32ec33986710012415c7db80f3008e250c448802919ea093c26e876d0da500a60118029005630a45fa805519a20c44126805d0926324a02ac5950ff5011e49780030012415c2e1800719c6014c65e8ce88013001465d805318ee002444080f88013001c6718ce9122a00144c48cba800f33a427380051976000c029800918ee031c00380471db630a402b815119a2093422680590a4a018466e8d450b3a01548458c9309be33ac67a4061818e012426985c080b300240018edb069a067a02bc0031db600846de80d70329011e01a8033185230040a680d70041001e11e807900ea002463b84e7000a32ec00186770cea36f409581311db6318c01180df01e630a4003803519a20eec4df8cf51952137c02380b51496304c043883e8013139c0028cbb0006014c33b8675029e278c30180db047a318c82b8fb71db6008c06f80f3185200d40038cd1077626fc67a8ca909be011c05a8c13017a021c68240079852008c11e86730ce2001c67a825f0a9a324c654832b03be0b0405a8c12800f30a401185c318c6139c5fa86750ce6137c051895b12ba23f4434888d09760d0402e8cdd19de324c48985210b650016001800709ce0024668800518ee053c4f18093047a096c67a8c9319d2028c4ae888d00ba0032002c00519d100f660d8c62800b001c0018005025e30a40e5834d19de169401e405584920174834810e807b014c33a86730cce14e466e84d30bee24a447e84b8800b001c0048cd1000a33a2004c2610079001600384e7001230a42e181cb0006001402b84df19ea024c092805480af014c2c7806080ab001c0018bf509a6337463084790a7633cc34781b11ab2304a002c00709ce00242e18053126224a4496889312c623f443f80a319ea024c3bb800500ae0f240e840059852072c00386750ce6001425d80550182337402e8c0108f231c464940098b860374029814d09ee024c6688cf519d2137c67c80a2800f001c668800900b2170c63b8ce319d2136c06480031db600166748c770006014c614800500c30d346774005806a16942c78597125624bc496800510d221fc7dd8109072a074202cc00918ee0164609806101e2068c6314061800604ca02cc059180202243ad4059800604bc004813301320af2004cce901b2053c0038cd119c6014c26d800913d20084654823d04c6096c0238cf51926028c01b894112c6017c16a80bf18024444609400989b6053c00186750ce613a42708cf519ba028c4ad88fd0675001e0018bf502a2098400383bb18de) (ReplayFast.packedGroup 6 0xf5c0d340bd81ce02f40cb812b07ba0f345c840bd817a073409580e707ba10e4060818c81ab10143f486510b1a3c9423040bd817a10ec09580e707ae10e4219844b088e391c4c981851ea502f607383d70e0e10ec05e81cd02560f740f5810501aa111c21c84331d8d041639e80af0ae618ec08240d5847a035411140bd8876073409580e707ba10e40f5821514422e2c947862b016e08f424880bd08663b8a05ed203017a19b210ac12b07ba2df20f5c12b07ba10e40c641cd943a04ae21c812a81cf039c41b81cc81cf10e410a843903ea047407381ea803b007411a41f383e62cba122c5c911ad08a6403822905c5090e13e874304163e0c8b3424185820d920d1ce4b1b0e37cc0d18dbd1c510236328808c807309b43998a270c42235c4ce926f0f121572019c033007108fe402880109d63692028c0510a6108f651a8b78845f4924112405980022e740ca8233170e0f741178b45047a2d8c02c83cd016e0f2c2f689a317a108ce119823d845e26945a24233800208bc5a2830d1ad208741fb856d19ae030c07981d505e108be0008195063604742f6808f8c6e023a116c22d1c260f0c70a422d845a3bb42ea8ee6845b0f0c77440e981d206c2115c7eb0e1d08a633684eb0e1d089e0eb80528447188c2f64221898e1fca10fc8010b061ff210ec4350e89086653f86a31c55085e3a987df06c105464059030800300040a8409b8002026a100c001057107fe0008c72807b000401e4039800200e2008c001002107de00083d883eb000430841f3800210720f4c001060907960008cd483c700041ac41e180024ba20c9c0010325077e00089e083b7000479f41c380022aea0dfc00117d906ee0008ab6837300045e641b580022daa0d9c001162d06c60008bd8835f00045c941ad80022fc20d5c001174906960008bba834300045f9419d80022bc20cac00117c90646000840c831f00045a8406380c637dc28583d50a06141418c802e831b000404d8b9083131fd4573905d08663d7a02fc31500bd060e00085330a220ae20bec8d9132a212441541778002343477c87c90079058e51a8aca82a7000420892e88287059476640e9800204845b540d382b20f3a05dc3db04da3f2a04bc7350f310056577801517d501665c38b83173900764b6807104ca0eda005c16303f21cbc3e1826d07be0c0446b88d50ac210bc45a8f0313e24a94412833309b2093451d4001803a1f4c70688111e5a1f1c32280010c6a190c8af8f79095e1c0c384870b0e8e02ec548866d01d205dc22d810d031a050c86680590e1e1fac2f0854106e6002a02cc4eb0ff243c41578ecf01a61ee404b802f009e3f8c02c86c48287000431a86451c1a1f1c2578f2d017619b422d864302ee2a44408880712fe1fac2f085410286002a074c15301d21c0205dc1830c8501be4038805217e15da000c6450fa602ec70680011e5a1f4c05d8e0d00de05ae0138b9e80df1f4c05d8e0d103205ac0138b490c7a116c8e6806e82d71f4c70681e0817705ac706863d02fa30e40c1818f0bda0f5c22d8a0b0fa619147968f1b173a02fc0c4816b1e5a2e740b5863d0175063e32287c7095d05f60be80a683132b8c5a18baf0d422e120becf1b1e5a18f42b6922902d6383422d817d017e2d145728b87025a2f8a0becb9d02d705ac0be8171131905f6314861482d719340b54143828610c20b5c6290ccd057e0e580a682bb355c1b7836914ba013a05fca3517b502ee7829229181a4a145a28bdb07fa1d1c5c3812d15c9023e2b680df0af23d8c0e980128113022404780df01761ba405f80c2811f024c042862b0c7a28d40eb808f02a32f8c6a18be4811f18f40eb8a3502e6062c0ea8093011e10cc38681511c4e056c5c8408f902e057421a831307a61c2c389871d011e154a0aec3d120221c4c38e855282a310cc386809b02b6389a0a7c65d021505260848a4082871fac376408d87e62cf48268c4321ba1c741418161011a00bc26185568283075c5ff413d9a16406a09cc55900a504c60eb8550825b105488f412b8caa4b2421641098c921f8440583c710360422094c30708321604324815b130e21d45424127815e100c96340c9819215c2092c04f24d604343ea802f009e127c2db410f822e344a084c307083e160437d817d0b0246f2083c407041246dc3a480af036e041631784a8811713bc045410382ee420a002cedb000a196a080d05d14fa105a07fce23219a11c203eca3516c901d603e807505f20084150834481f305b43b2825d1ea503de1d881110ead03d6132834481e7098452240e9a1d61f9c40340e78176288a071c5891f8a354476d40e18b22193427f86270e823ef42b3852f019a453a06fc0bb1009036e29686610a6103665f1802717d5035e13a84b0819709f406583d30f4245ac3d4831303ae035c0aa90f10ff9035e065827d0639035630f86210905032e0b7827d21820acc06b81e907a603540b980cb0cc5035e13e921901961634065827d132630fc33140cb8196201406a80db14b205542b5802081ab199c13e92190215032e159827d24320024275825f08c10236046882d0ad200ba064c6031db6067a063c153237d0316022846e800300045da40bd817a02ee061815503aa004c2b680ba818715b405340c187620e2205dc759017502fe8688460816b0ecc05a40b78ada)) (q (ReplayFast.packedGroup 6 0x31540ac8a6e802b053c0498f2e801749fc5c8800b006a2e8c20a801517de002c5c88ba300b62694520405b804a00440258bd701062c5200ac00b0f9a20540258bd7004a00545d1801100b6027c20387e70a3e01fc52084311c6101fe1d2818880b700545d1800b0f9a2e4440a804b17ae15f401287bd0fce147c4d28a410862313a00ac03500172e440258bd70afa00942ce8b4f002a2dbc02d8bb900fe2fbc58a8aed11aa002c52f80e117d501fe01283e10afa19cc3ee8d191629002e5d181d715661f8452083a7148600345f5840300162bba00ac015169d01ce0328800802b00943de804b17ae15f45c880731482105402d8bb90b3a1fac78580e11dea1e7c00a4073882a3ccc3f08cb11179016e01286230e620adc58a404b8cae016c01280110ca616745f187e900e6269406c8b4f0f920204400869d17220c4c0258bb90d2230540ac864700fe00240c5845e809701cc32987e90b3a269406c87c910020ea402540738ca62f8c012805b0022290420c80731722056c7fb91dd02f901ce02d8653004a2f8c5578ab30022170c40b8073177230540e284c10c8e2fac2a887c903aa074c6ae82c280e7290402d86530fd201cc3e68801075e012e328804a80e72f8c21c859d004a03645a787c9135a200436c90f117de05543ef80090c8e0bba02dc05b00e502060ad81fb07c20c0437986f1078a236c8c140738ca62e8a036c5e70a7a2a7a02dc1d703990036238800d2529015e78482050152326202ac4250119012631d92ca80871fc46924037901e160409e4035941e008c5474025946a0682011c045001b075c0068c0f08ba00d4042400d801a28d422c845d03ae26943528085086e08fc01a88e907ea0152006c02508b2075c006819f008a042a006c025008a11640eb800d0216066a006c45d100a075c22e8a35008a07b400684590192309401180cd008600dc12d8cdf010a01b421b404381d6303c0c68118806f3d9c52182528047003422c81ed03ae03240bc918b08ba351c01284390492008c52180371a5a35bc6e8813b0092217c464839d069e3cec02b40378492010c52a814503a20cc443f805b119206a41ce834f06aa3cec6c0402383ae11740068459019207b46a3824902f2462c02180eb0046009451a8439006e29540a281d1066221fc266805b119206a41ce8d1d069e04841aa8d8104aa08ec21b87e7030a201c0a584b11b1619fc6c4403783ae11740068459019207b46a38249006e05e48c5804301d6009451a84391a5a35bc6e880b9010204ec024885f10b623244478c17073a13341a78057023e10dc12a8f650476061401681dd050a0a1c255883f03fa121c7264049810202e48a6809d1c9e0a1c1bd4023819200340228a3508b211740eb87e912da008c03981ed237e30943808d7f12fe1fcc4008a4304421c5c3cd8048819b38cc6be81a91bc101260758437181e061c0f7804880e7036c10c80d1086e15042a486b50639008e22e896d01920034022845903ae01cc08c91bf00461d6c06d407380e61c040918d7e81933b6c2cf8c1e804b0334006804508b211740eb802512fe021408580350192055c0ba80da819311640eb814d033203c4785920e804b011422e81d7084a264c402808522da00d47668175039a306c8a0400d808a075c0e08025102e003404280090a6e14fc63d406d89d614dc29c853f1f1e424a006c1c108ba075c0228459146a00940bb8085006a04d4085827d13260f4c0f6842507720a1c21c80c9039a14e400683ed11ba21f45a0818f104232cc664908c801b117402281c103ae116451a802502ee042c6448085006a0a1429f85371f1e205c13e8d5f0a72073408984250192084409a899307a607b4036800d104200f2006ccb3001a1b0c664908d064e21fc6fa8ec9125a2c2a036cbbf17a201b45e94177804a109409841238a9e01ec26485bc804b28d40e084370fd6075c022808508ba08fc01a809308b200940ab819f02460ac4153867b241d009651a81c1086e1fac0eb8045010a117411f8cb71a1a1e6c004864712fe00d404985591df2116420782cf029a337c35c8f0b0a6e31ec77a8465033609fc0ac8721043632dc3638d0d0f9205dc06c8821004a1d443b8897712ea24dc67e86051f122e1a012cb0d004a2c3a0e6c65100110706022845908ba075c085855a831b34e47b141878a8e150c6af418588ba01143f38c0f100e04620c0ca41106e06d2095c16b00b104960df819d03f2063a082c7c90079037e0d681b50366061c0d740138026037a07cc637014a049206dcc4b19b6322a05ec6e708c1027e008809f017a20dc577859b15ba189456f80df0d8e1b845b8409f887228d402c8a35020a2b7c00880f9013e305456e859b01b5041651a80db146a03e4570809f0022166c56e87810f7e0f3456440f9946a0f2c06dc83715dd0306328845e817b1864095408f862e35a203ac0751005004651a80c1017a0f9c1f483d70872208441b881d01f2036c008811d011e2cfa06dc2850466036c8b583f5177205645f5810503c611b48ca84e3092224e40f8891b238a26c2082c637040503e65648aef01b7030c18681d503a6036c418821d02ca05843b280f90e160a04017802101ce35a410940e78dca126462e40db902e33941d28d7b0fb21c1c0b681811d8a0d2c0e0870b0e3a321406d40c1817a) (ReplayFast.packedGroup 6 0x6b2029ca35035e004c0d887270366010404581948027004c51a81a48027010405a8439106e004c065805d0905004e05a883700a608f406180d103aa004a029c053016a03742148837016e0174241836716b2269407f8b39176a1cac6818b0280bb18dc038805d0185037602980b5087203c406e405380a620dc05a4109917a2fa205ac0b5023a28d408480351671042611e811f00822d645d880810906042404f8428823f01045d880811df2120a05ac0b5023b28d45ca40b583ae0fcc04180b4821b043406140b5826e02d400a408d83ae023208cc1d7074e025a06ac1d701c101d63f4807501a903160b2828308d10046008818f07ca067204bc403002900160418004808b025c4ce4009881e0fcc004804524b1002606281d7001103160eb844f0b32103c0628083889e020a062c0b5018901be1c7806e822f13d42958a28821b075402e4041821a193408b80090081045e83e810d8c9a18ac785879f0f4e0432089c4190369043610f866280a7195402940db80220f8406d405d83a6004a02bc0f300b9014632080af0e92015c78484a7021a0814028410f8e8208340db410b833a0b5c0d941078db217aa05cc3a507ee079c528870720ba02e465740eb81d6101c38341018aaa013c08685c70b6d009639892b4800b0094002400d8ec20032041c7610105004e009800481ff32b40024045808a001206ac76101a903ee3b082428187030c00240f78ec2060a000c761000100263b08008816f02dc00240b5816a0012078c76104010316062800481931d8406440858ec2021206ec3cb0009032e08e800481831d840f440938ec2078a03fc761012501763b0805c80ef1d8432740718af20012036c76101f5014e643800480871d8477740418ada0012012c045028100362048d3501ba029a005c5e9143e085a003c3f90195001651a80250086002c5e580050082186c40d862100fe19c40038ba3001a2d3c029896d100e2f5c3f589f90301014e0058bcb000a010430d8043004a001c0068b4f0f962e8c310807f0ce22ee440d805303aa01b45eb89f916d21fac032821f09420e62036c7cb013e01c47a884e900c9014e2b380a6801b045c51589a500ee1c3c403859304ca0ec420281d500a5001e0128043000a01043108bb900162f2c003800d1721001e0128043000a01043108bb900162f2c00d8aef00fe206c30d80c104da001c5a783012036235c2b0809d00dd001e012804300162f2c77b925f148204245eb400580162f2c01283d700222e8c0028b9107c201b45a74005800a2d3c012801117460fac577915714820bfc0788939117e0f5c0058bcb03ae005458a838f08462fa49318bd6800b009441083b9000a00445d183d700162f2c0eb863724be001a078c02510420ee4002801117460f5c0058bcb00862d3c1f58aef22ae052c5dc8db702b2075c31b839e81df18cc11440eb8c76041a072c80f0d2903861e581cc81b707d40f940d9a3ea07fa03dc6330bc901de03d807681a30fdc07b40cd8c3a184a064c66505f5016e11b81aa80ab1f2c25740418182002c5e580430bf2009431b804119ee2f5c02d81d700aa208c3c08995177224d473d801b185a05640ad8f1317220ef41f980ff1d05016e0208bd7008617e467b800b179618dc06080251746016c5c880cd133a26542178935185a4a7c0ac842b019103360128043018217e40208cf71746016c5c8800b179618dc4af882317d61efc5a7811707ee3f7c08789b10d2e454a02dc15b082a301437f8f34808303040058bcb008600942c4925f169e1efc411899500b62e8c3e587e90082027c5a68b9080b7002c02d8bca80ab002c5e58043004a1efc02a8b4f17223bdc0a440c981822ee473d814b077a2bbc1698b1481830094398872b00fd01b608b87cd0c6e075c2c585ba80ab002c5e580250f7e20cc5a7400780862f5c2c08101000d00160128011008617e400586470182032467b8bcb1722015431b81d70c9647c4002806c8193010c32484270ca62dfa060c0430c922e8c3298b9881731d04103822e8153159c31d85d70e8a43740b282250825027e31b82351db61944554400d83ae0fcc006809d8c6e075c11482e3094215da046cef90aa1020e0eb822707e615bc2b5801f0019005600a929480ff002c5e58bb91cf62faa031c43500c5010e0218e2f00fd010e041807f00860d3c3268130810701fc005862503c501fe51a8be280b7075c085896d0fd20304387404380862d8402d800b1df217b202dc04316c24b2400040438c4a002c5ad800b00862f2a025c57f02a100560118470801728d40258bd7004a002c67b8be30f7a005400887811772167403f80d90e822d3c02d8b910872187c31d8285013e1ccc6f5899d234e10bc58a80fb013234aa03fc02500162f8c00a805b1722012c5eb8cf70f7a00443c08bb90872167431d83f7050a027c615856702b220c476290591af631a40778c8480b700443e74015974600d400a400788022abc0728b15073e290421181590fc204846168e091bb624e449f8023117e248c43c8df10ece17640e48007048100560058be3009633dc0128b4f01022e4400a9157209a2bbc0ac83eb18550056012800b17c62d3c0408b9107e6075c00a861f009633dc5eb857d0f7a29043f0812105fe1aec27d86f51bd62bbc1428363177204cc1cf873109de))) (q (q (ReplayFast.packedGroup 6 0x44c0dd81c3033a004416e803d0f0e1e0c3e181bf003a06c407481e517d2230446188bf1faa249c47387670bb211540a384b309a6073c42a8f71035a1d3c3668060807b000451a819d05ba00c40dc8637036a063c40b87cb003a013c3fe8801036203a425a90f113f2010c6224031946a063c000859d0f8a012c08981b5072200c4009804100b2017401e804f019a3da40d64031946a0004022819d0022012c39482dd00623db421a82e08063063c0da82ff0f8a00042ce81df00b2017401e857f0e82128c0188461009e26b436386d9035a1d3c80f897902721dc2027c7e70fd206b433481b08097000451a804500221fac0c787c50b3a012c02081df00b2017401e857f0e82128c01884611002029c2ba80648097000451a8045033a004416e818f0026012c0df8bfd04d206ca025c04106261fac40b86790f92004c0008a35008a067416e859d01b2012c34e902904ca1b948d780ed08c201e40648ebc8097011451a8001033a0b7402c872903ca258449d81b3061e1d4413480890db5011651a80010b3a205c0a583f906c609f40098727008a0c4c3f580c508e606cc8c281590ea20b6402c805d007a46546a9874301f624ec7788205129202c406b896900d2317c28f86c707161dc4032855903aa0212022c14b146a08440c78001036a0e4408980130b3a016401e80cd067e06b2018c9010dce290c3ff8535035a1f6c3f581f10ce63fd40da40079c7e004a001cb5516fa012c5c64001808228d40008003000e28d45b94007800e012451a800701521c9431d8ef515b22e6c2c08031032e39ec59a8b31173e0fac01b8b570456343c09f40378ce2202c86482ff128a22cc037850e8063001c51a8ef515b2159c31d80a9172e187c01b8b35006242946f54037946a2e6c003863b061a0fdc045841716ae048470887690ede385c6f880f5019100c651a8007015205ac59a874107d61a646978afe80070ee40038ef5146a054c0038a350ace3bd431d8003032e056c054809315b230ac323866280070ee400380a901b600c477a81910006001c51a85671dea18ec18080a901021efc0ad87250126498456c87cb1cf62e6c1368fad173e00dc79181f9186900c60548a351a91001e51a8013008201640038b97006202a43108ad9032e2cd46f5899d0c6e02a43108ad90e4a2bfc187806d0ea209a436d4031800e010400980a90e4a00c402c8b9716e618840cb80db166a1efc4118995126a3c8c5b9815b0e1a0f02018c0070062065c5cb4031800e00c45cb87cb008a1fac1898d531d9a050c31b804f00be201c02a83ab02da1014053404596ae004c054804100b218840188b9f166a001c5cb880b1ad21ed431b86b71f5e1c540228b9b025e160411684c50c8e046a022cedb12f500c63e483f9000e01040098059172e00c41898d53028603ec102804e806302a459a87bf09de18844058b5705fe00c43d487db0fce1fa47668ba117360564339858111de0242018c3f9011e129410580f908c2201c1db8c64800f010400980a90e4a202c2ce87bd0c460004277857f000e2d5c022805b00620bf43d48057061a35240b5820b067e3bc45d084610e9e413c3ef81370692242449c84fb0a36465202bc041000202a40098b7300ae4a745cf4057815201040008007008a00c417e805716e62d5c00984ef0b3a1c9419f902717421b1c0728afe80af2d5c2bf87bd0b3a004c40581f702d6071419f899b203e2e82018c05b008a0104000801300ae00c202dc0450152001c5ab8041000215fc2ce801307ae101c0e28d4902d6266c0a8833f174100c65b9815b0afe13bc05486230f7a1c9494d80310c0e2e7c0fb8d311271015e02280a9000e2d5c02080010afe004c27786230f7a16744058ecd02b24a6c3038b9f12720cfc1fa8ba1209e3522022c00700820004054859d0026011402b812b173e0c341fb80d32535015e054801300820004003804515b215fc27786230e4a016c1eb83eb1a920c341e781590c0e24ec48580b5017201cc14691d92012156424280a702de015c07b40b982e604da039c0a9002601040008ad9000e011402d86230afe13bc1f58d4907ae0c341e781590c0e24ec48580b5102e1f240688d5d00e603cc06440b58ede0a4c8ec407396ae02a43928ccb1be2289c090874f17361c6c5d0405b81522b6427786230e4a202c0e2899501820c3c036875104d202248e8404595b22d5c31187bd16e60c1c138828e800f2694054800716e6010400080811a91001e0208001002602a431180450ab21da4003927d06b62e7c03981d5014d0116020800101521c9400984ef018215fc311800724fa2e6c71a805b1812033c42483d7013212445cf8045001a4302022c75101521c94405830f15b201b413480891996221a003c0c10152194408a80e11742269400680071a922b640228dea815328d40d540a382c210d4054408b8c7603441fb8817014632bc08780b8807f101c1a38209007d01ce3f587c91de201ca038c6370f961fa407186511f6101763e687cb0209014e51a80530ea206ca029ca35035e004c3938041032a017402981b9074624ec49f8fd90f2606ca029ca3500a6004c08a81ad035e065c0c78301008206540ad84ef0e4e3be40fb8cfb0365017651a8053008206540d78013036606d418384ef101e1c9c139904711ae484c61081bf0e36) (ReplayFast.packedGroup 6 0x963388581008d004e00e800d0056000c003800f013e030c0008ef900321c9416b8025007e01f402b8621131e004c03d804a804b006416b8269003a00ac0018007001e000477c809f01960034061872503f248e450f86bc803300ac001801d000e003c00687250002016c04a8af500aa075c09b8ef900c202c40508581006d001e0008083000e01340004007803a003406180030056202c0658007008602f4049805f04621efc00c8b8d0ce61f7c018899d11da00942c080131cfa028a018cf731a950066134875100561c940008e3f00261884012899d132a289c49a87911c6a191c0464007803a0034061800300561c94003861b0c42004c73d874101b200c402280b5003202648d34007803a0034061800300561c9402480410f0a1efc06e80b3012a01740628751131e00e4003803c80831c94001801d0092032c00680c3104626744ca8f2300ee0104083803c80ef016c066926e80831d3c339802b0e4a09b45138e7b0025000e00e802b0f7a187c020807900060ee406480d1051d000e020800103ae00ac00e859d004e187c3de872500ee00541eb83f3104600fc02f899b1486000a03bc077008200040eb81370056187c00683f308c6115c06780d11d6901de1c780410002075c09b802b0c3e00740068725013e030c065805f019e328475880fd00ee067a03cc0410056187c00e800d0e4a016c02e816314c6027c05e404180560074000844f0b3a009c0208057009b1f2468640418056187c3de8725003a0034000844f0186208c4ca8f23018d00ae000802b089e26946868cb70f921b1c020800d01160bdc048808f146602fa015c04100f2022c211800d05ee0b5c134800103ae00d409b8667010a023c1f582ff001601fc3f380d5013e02240488121005614fc29c8bc8807f013c03e805714c6015201ec725171a029c01e8a6301510036020804d000200d400680d5011200fc04d809f0102028a006c001001a02dc00986210c46013402085ec801b170c0008403013a075c09b809f002a199c04280d1001a431c2a08e5a8093012402180b514c600c204ec11900010136000840303ae3d8c0268014805300040eb809d01de18b4014801481ab0354000409f81060002030c0011df2027a019c009006500f601e819700c1037602e82d70129031e0408b89012902de0578403016e186c0eb801b2336066c0638014816f00d400080b6800728d400140db946a042a06cca351449035e51a80de81a728d4092400f946a003a013ca35004d034651a817a819f28d43d740cd946a2a62065ca350ebd032651a8bb2818b28d422240c3946a064a060ca3503b502f651a8ad4817728d40e140b9946a06fa05aca3516b902ce51a8b1a816328d457d40a9946a2d9a053ca351621028e51a8b80814328d4583409b946a2d0204aca3515ed024e51a8b54812328d45c3408f946a2d12045ca351619022651a8bd080ff28d45ef4079946a2d8a03aca35037101ce51a81b480e328d40d9406f946a06c2036ca35035d01ae51a81ac80d328d40ce4065946a0652031ca35031d018651a8b4a80bf28d4594405d946a2b2202dca351581016651a8ae080af28d45c54055946a2c3a027ca351691012e51a8be6809328d459f4045946a2b7a021ca3516f900fe51a8bbe807b28d45e34031946a2c12010c3ad0802083c813820b06861b94088802100ce4afa014c17f0205007601a800080230054000400d946a10da000c00d032e1f3400088370022205c51a83f7061a03440dc81a700b2007400980d9134a20c40da8d5d02b2465449f887900ea06c40f280e900622a1403f8028806300740098011146a00341fb81a700b2000441b8197037226944188159232a24fc43c81b5036207940af8a84803b00344d28011146a00340cb83f7014620c2008ca35000220dc02980490136010402c815b0002105441b80530c7600340cb81b90afe06c40f28011036a0e9400e80eb033a078416e826d0176310446c889f10ee45f42b381c7013202cc08b401d800220dc04d804100b2112c00e893f1fb22e240d9401d8136000420a88370082079402c800d032e06e42bf844b1882227c0d88011036a056c02986090dfe13b401f819d0a9607c4219909c8023056c20a83070252261c2288108801b28d40008837001a00040c781af00a6004473d81bf025a00f2008c00d03ee063c0d78053003a00c400081590d62235c217863b002206740c882dd025a09b40df917d0a961d043e4809903e2067c34f80c7014e08e4224403182b200040b8816f02da00c401ecef5033900c60e586b111ae10bc20a82dd025a09b43bd81bf0a960cac3a087c9094607c46918c5708c1007600680530c76063c0d7830103ee000400e819d03220b74035812d04da235c0df87c9094610bc3a0917d0a9602640f8819b017a1a7a00ec00d00233bd4029400d800220dc51a8001031e00c40dc8011001a067451a87eb0366201c38783a907561b1c4558405037e02847b1400d946a00c40dc863700220c4c40b800102960fe485c8ecd0286004c3e587eb012a06cc016805f05b20034403870f0756057402a90a9080a05d42884011946a00c40dc8637002205a40314011946a016401881b90c6e06d40c7800100220fe403887cb03620e5c0df808f018a0402008ca3500b200c40dc8637031e06d417f80010722)) (q (ReplayFast.packedGroup 4 0x9b4005400d8002001c0eb8023000602e40028053094601b41d383b50766118c039806713a2107c06181a28017343446a8fd100e50026001800500a618ec00080b909461f243f482e31001001e00180b9000a014c3a084a300da1f240008071000e076410586e7041a108403480c32292018c1228442800f000c0388001000e0f5c200840300c601a406d800911061ca4001800500da09cc0298507000210e422188d7085e3dcc14e82cb2296323443140098006000420180db017200143e4838f074e3dac06b4007800602e400280530e82128c0008011071e0eb41d3801f015a001c06d80c301ae1b647b88e3f0dbe005c55240078002000c019800500a602e40288fab02ce0acc0de807504f601942bf8003017200040108063000a014c02880750f8a01b418080b7041601c440787c900e6295c0358673018234a438288891a320ca436389192386438a002c0030172000401a8001000e008c002400780060004227807300c60bfc03883f300121f240eb8015000e01a406d826900163dac035400780020fcc3a190c106c609f48dd80a5015600bc073801e8007007400380030f761efc0274003803a00ac0018007001e000477c8061013e032c00680c3003200c413480130166017c027809b018a00941df4031952a058c05e805900ee) (q (ReplayFast.packedGroup 3 0x354037800500da15f413680c30d02034c18087c30e4619c405d8001087223ec45a8087066a0ccc41286cf0da228ec9528071113e3c8c91e40098006018c0368301101e001c03280530c6200143e180d500de1c8c34080010806006c8b784f9015e049c03a848518a6139c0388159095a10846b6802d11ae235483385610e221c4c344806b0d8e4782003c00300c600140008027000e01a404f801b00a5001e0018007013e01b2003c00500060354037858100020ee44c2805300f601aa002c001000e075c0118003000a01b4407805301721f2454780630602003400a8a43012e39ec00483d700d601a403a806f0e22) (ReplayFast.packedGroup 1 0x868001006a027c001800700ca014c002802900e90016001800900d2030c00280630016228401d80708017000c031800900d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30220 : (runProg 6 (evenMask 217) (s30220,get4 s30220 0) p30220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3927 := (m.poolC true [37] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h63 h64 h78 h87 h103 h108 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30220 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z891,Z4260,Z891,Z891⟩,⟨(R u78 Z1538 78),Z5989,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2316,Z7253,Z2316,Z2316⟩⟩,⟨⟨(R u1 Z176 1),Z3472,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),Z4582,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u65 Z1703 65),Z6318,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z7523,Z2560,Z2560⟩⟩,⟨⟨Z456,Z3647,Z456,Z456⟩,⟨(R u57 Z1242 57),(R Z5250 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6584 u108 108),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u53 Z2736 53)⟩,⟨⟨(R u78 Z689 78),Z3835,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1386,(R Z5558 u63 63),Z1386,Z1386⟩,⟨(R u57 Z2095 57),Z6961,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 Z3174 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,Z4322,Z924,Z924⟩,⟨(R u15 Z1567 15),Z6110,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2356,Z7301,Z2356,Z2356⟩⟩,⟨⟨(R Z253 u14 14),Z3530,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1102,(R Z4692 u63 63),Z1102,Z1102⟩,⟨Z1749,Z6378,Z1749,Z1749⟩,⟨Z2610,Z7597,Z2610,Z2610⟩⟩,⟨⟨(R u15 Z512 15),Z3718,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1293,Z5330,Z1293,Z1293⟩,⟨Z1961,Z6727,Z1961,Z1961⟩,Z2753⟩,⟨⟨(R u15 Z706 15),Z3879,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1422,(R Z5646 u63 63),Z1422,Z1422⟩,⟨Z2145,Z7071,Z2145,Z2145⟩,(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3319,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),Z4402,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u64 Z1613 64),Z6174,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u78 Z2392 78),Z7425,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨(R u4 Z345 4),Z3577,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1135,(R (R Z5072 u63 63) u87 87),Z1135,Z1135⟩,⟨(R u103 Z1797 103),Z6460,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2661,Z7689,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z560 4),Z3756,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1330,(R Z5389 u63 63),Z1330,Z1330⟩,⟨(R u103 Z2012 103),Z6840,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u117 Z2785 117)⟩,⟨⟨(R u15 Z722 15),Z4134,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1470,Z5764,Z1470,Z1470⟩,⟨(R Z2188 u108 108),Z7176,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3376,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1013 68),Z4454,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1640,Z6246,Z1640,Z1640⟩,⟨(R u112 Z2495 112),Z7483,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R u1 Z389 1),Z3613,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1208,(R Z5164 u63 63),Z1208,Z1208⟩,⟨(R u68 Z1848 68),Z6544,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2703 124),(R Z7771 u108 108),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u78 Z631 78),Z3797,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1363,Z5484,Z1363,Z1363⟩,⟨(R (R Z2054 u39 39) u48 48),Z6924,(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,Z2859⟩,⟨⟨(R u1 Z817 1),(R Z4190 u87 87),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1507,Z5833,Z1507,Z1507⟩,⟨Z2234,Z7205,Z2234,Z2234⟩,(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3105,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z901,Z4274,Z901,Z901⟩,⟨(R u78 Z1545 78),Z6000,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2321,Z7261,Z2321,Z2321⟩⟩,⟨⟨(R u65 Z202 65),Z3483,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1079,(R Z4588 u63 63),Z1079,Z1079⟩,⟨Z1718,(R Z6330 u108 108),Z1718,Z1718⟩,⟨Z2581,(R Z7557 u108 108),Z2581,Z2581⟩⟩,⟨⟨(R Z466 u14 14),Z3674,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u57 Z1251 57),(R Z5286 u87 87),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1925,(R Z6610 u108 108),Z1925,Z1925⟩,(R u117 Z2740 117)⟩,⟨⟨(R u78 Z693 78),Z3841,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1390,Z5573,Z1390,Z1390⟩,⟨(R u121 Z2112 121),Z6993,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3207 u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,Z4354,Z940,Z940⟩,⟨Z1586,Z6129,Z1586,Z1586⟩,⟨(R u112 Z2377 112),Z7353,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z264,Z3538,Z264,Z264⟩,⟨Z1113,(R Z4706 u63 63),Z1113,Z1113⟩,⟨Z1760,Z6409,Z1760,Z1760⟩,⟨Z2620,Z7640,Z2620,Z2620⟩⟩,⟨⟨Z535,Z3725,Z535,Z535⟩,⟨Z1300,(R Z5339 u63 63),Z1300,Z1300⟩,⟨Z1971,Z6754,Z1971,Z1971⟩,(R u53 Z2757 53)⟩,⟨⟨(R u15 Z710 15),Z3890,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u124 Z1429 124),(R Z5671 u63 63),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2154,Z7085,Z2154,Z2154⟩,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3337,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),(R Z4417 u63 63),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u64 Z1621 64),Z6193,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u15 Z2414 15),Z7441,(R u15 Z2414 15),(R u15 Z2414 15)⟩⟩,⟨⟨(R u4 Z352 4),Z3583,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1151,(R Z5087 u63 63),Z1151,Z1151⟩,⟨(R u103 Z1808 103),(R Z6474 u108 108),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2667,Z7714,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z566 4),Z3778,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1338,(R Z5407 u63 63),Z1338,Z1338⟩,⟨(R u103 Z2021 103),Z6902,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u117 Z2789 117)⟩,⟨⟨(R u15 Z731 15),Z4142,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1476,Z5784,Z1476,Z1476⟩,⟨Z2194,Z7182,Z2194,Z2194⟩,(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3413,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1027 53),(R Z4467 u63 63),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1653,Z6286,Z1653,Z1653⟩,⟨(R (R u112 Z2504 112) u128 128),Z7492,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z3619,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1223,(R Z5182 u63 63),Z1223,Z1223⟩,⟨(R u68 Z1860 68),(R Z6549 u108 108),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 Z2709 124),Z7827,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u78 Z635 78),Z3803,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1368,(R Z5505 u63 63),Z1368,Z1368⟩,⟨(R u103 Z2059 103),Z6932,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u64 Z2876 64)⟩,⟨⟨(R u65 Z845 65),(R Z4204 u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1515,Z5858,Z1515,Z1515⟩,⟨(R Z2238 u108 108),Z7223,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 (R u117 Z3136 117) 121),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z911,Z4306,Z911,Z911⟩,⟨Z1554,Z6044,Z1554,Z1554⟩,⟨Z2342,Z7279,Z2342,Z2342⟩⟩,⟨⟨(R u65 Z214 65),Z3493,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1088,Z4642,Z1088,Z1088⟩,⟨Z1729,Z6354,Z1729,Z1729⟩,⟨Z2599,Z7570,Z2599,Z2599⟩⟩,⟨⟨(R u78 Z478 78),Z3690,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1271 121),(R (R Z5306 u63 63) u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1935,(R Z6634 u108 108),Z1935,Z1935⟩,(R u117 Z2744 117)⟩,⟨⟨(R u78 Z697 78),Z3866,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1395,(R Z5583 u63 63),Z1395,Z1395⟩,⟨(R u121 Z2121 121),Z7003,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z35,(R Z3260 u128 128),Z35,Z35⟩,⟨Z945,(R Z4368 u63 63),Z945,Z945⟩,⟨(R Z1602 u79 79),Z6138,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R u78 Z2383 78),Z7399,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨Z277,Z3550,Z277,Z277⟩,⟨Z1118,(R Z4718 u63 63),Z1118,Z1118⟩,⟨Z1764,Z6416,Z1764,Z1764⟩,⟨Z2635,Z7648,Z2635,Z2635⟩⟩,⟨⟨(R Z544 u79 79),Z3730,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1311,Z5346,Z1311,Z1311⟩,⟨Z1975,Z6793,Z1975,Z1975⟩,(R u53 Z2761 53)⟩,⟨⟨(R u15 Z714 15),Z3923,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u124 Z1436 124),(R Z5686 u63 63),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2171,Z7129,Z2171,Z2171⟩,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3352,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),Z4422,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u64 Z1625 64),Z6200,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u112 (R u103 Z2432 103) 112),Z7449,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩⟩,⟨⟨(R u68 Z366 68),Z3589,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1183,Z5109,Z1183,Z1183⟩,⟨(R u4 Z1825 4),Z6493,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2679,Z7741,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z580 68),Z3784,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1346,(R Z5417 u63 63),Z1346,Z1346⟩,⟨(R u103 Z2026 103),Z6909,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u53 Z2810 53)⟩,⟨⟨(R (R Z784 u14 14) u48 48),Z4170,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1497,(R Z5795 u63 63),Z1497,Z1497⟩,⟨Z2204,Z7192,Z2204,Z2204⟩,(R u121 Z2978 121)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3420,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1036 53),Z4506,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1658 u128 128),Z6302,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7502,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z3632,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1229 u87 87),(R Z5192 u63 63),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u53 Z1888 53),Z6554,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u53 Z2724 53)⟩,⟨⟨(R u78 Z681 78),Z3809,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1373,Z5519,Z1373,Z1373⟩,⟨(R u112 Z2067 112),Z6937,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2882⟩,⟨⟨Z864,(R Z4234 u87 87),Z864,Z864⟩,⟨Z1528,(R Z5868 u63 63),Z1528,Z1528⟩,⟨(R Z2264 u48 48),Z7234,(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3158,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z916,(R Z4311 u63 63),Z916,Z916⟩,⟨(R u15 Z1559 15),Z6068,(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨Z2347,Z7295,Z2347,Z2347⟩⟩,⟨⟨Z228,Z3501,Z228,Z228⟩,⟨Z1098,Z4674,Z1098,Z1098⟩,⟨Z1741,Z6366,Z1741,Z1741⟩,⟨Z2605,Z7580,Z2605,Z2605⟩⟩,⟨⟨Z490,Z3707,Z490,Z490⟩,⟨(R u121 Z1280 121),Z5314,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1945,Z6716,Z1945,Z1945⟩,(R u117 Z2749 117)⟩,⟨⟨(R u78 Z701 78),Z3875,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1415,Z5621,Z1415,Z1415⟩,⟨(R u121 Z2128 121),Z7038,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2930 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u64 (R (R (R Z3285 u48 48) u60 60) u63 63) 64),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z967,Z4382,Z967,Z967⟩,⟨Z1606,(R Z6150 u108 108),Z1606,Z1606⟩,⟨(R u112 Z2388 112),Z7414,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u4 Z335 4),Z3570,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1126,(R Z4730 u63 63),Z1126,Z1126⟩,⟨(R Z1788 u39 39),(R Z6430 u108 108),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2646,Z7663,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z551 4),Z3737,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1322,(R Z5362 u63 63),Z1322,Z1322⟩,⟨(R u103 Z2008 103),Z6819,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u117 Z2781 117)⟩,⟨⟨(R u15 Z718 15),(R Z4122 u87 87),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1447,(R Z5704 u63 63),Z1447,Z1447⟩,⟨(R Z2184 u108 108),Z7137,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2946⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3359,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1006 68),Z4438,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1634,Z6234,Z1634,Z1634⟩,⟨(R u103 Z2441 103),Z7455,(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨(R u68 Z377 68),Z3595,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1191,(R Z5126 u63 63),Z1191,Z1191⟩,⟨(R u4 Z1834 4),Z6537,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2694 124),Z7757,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z599,Z3792,Z599,Z599⟩,⟨Z1352,(R Z5453 u63 63),Z1352,Z1352⟩,⟨Z2030,Z6917,Z2030,Z2030⟩,(R u117 (R u103 Z2835 103) 117)⟩,⟨⟨(R u112 Z803 112),(R Z4185 u63 63),(R u112 Z803 112),(R u112 Z803 112)⟩,⟨Z1501,(R Z5816 u63 63),Z1501,Z1501⟩,⟨Z2215,(R Z7197 u108 108),Z2215,Z2215⟩,(R u121 Z2982 121)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3467,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1043 53),(R Z4511 u63 63),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u65 Z1689 65),Z6310,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7510,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3639,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1233 u87 87),(R Z5220 u87 87),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u117 Z1905 117),Z6564,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2728 53)⟩,⟨⟨(R u78 Z685 78),Z3828,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1377,(R Z5531 u63 63),Z1377,Z1377⟩,⟨(R u112 Z2076 112),Z6943,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z2906 u128 128)⟩,⟨⟨Z882,(R (R Z4250 u63 63) u87 87),Z882,Z882⟩,⟨(R u78 Z1534 78),Z5970,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2295,Z7249,Z2295,Z2295⟩,(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 (R Z3102 u108 108) 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z895,Z4262,Z895,Z895⟩,⟨(R u78 Z1540 78),Z5990,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2318,Z7254,Z2318,Z2318⟩⟩,⟨⟨(R u1 Z180 1),Z3473,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),(R Z4585 u63 63),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1706,Z6322,Z1706,Z1706⟩,⟨Z2572,Z7527,Z2572,Z2572⟩⟩,⟨⟨(R Z461 u14 14),Z3649,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u57 Z1244 57),(R (R Z5257 u63 63) u87 87),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u117 Z1914 117),Z6594,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2737 117)⟩,⟨⟨(R u78 Z690 78),Z3837,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1387,Z5560,Z1387,Z1387⟩,⟨(R u57 Z2097 57),Z6973,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3183,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,Z4330,Z926,Z926⟩,⟨(R u15 Z1570 15),Z6114,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2365,Z7303,Z2365,Z2365⟩⟩,⟨⟨(R Z254 u14 14),Z3531,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1103,Z4694,Z1103,Z1103⟩,⟨Z1750,(R Z6382 u108 108),Z1750,Z1750⟩,⟨Z2611,Z7608,Z2611,Z2611⟩⟩,⟨⟨Z522,Z3719,Z522,Z522⟩,⟨Z1294,Z5332,Z1294,Z1294⟩,⟨Z1962,Z6738,Z1962,Z1962⟩,(R u53 Z2754 53)⟩,⟨⟨(R u15 Z707 15),Z3881,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1423,(R Z5649 u63 63),Z1423,Z1423⟩,⟨Z2147,(R Z7077 u108 108),Z2147,Z2147⟩,(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3321,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),Z4406,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u64 Z1615 64),Z6176,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u78 Z2393 78),Z7431,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨(R u4 Z346 4),Z3578,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1138,Z5074,Z1138,Z1138⟩,⟨(R u103 Z1802 103),Z6462,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2663,Z7693,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z561 4),Z3763,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1335,Z5393,Z1335,Z1335⟩,⟨(R u103 Z2014 103),Z6848,(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R u117 Z2786 117)⟩,⟨⟨(R u15 Z723 15),Z4136,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1471,(R Z5767 u63 63),Z1471,Z1471⟩,⟨Z2189,Z7178,Z2189,Z2189⟩,(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3378,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),Z4462,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1643,Z6253,Z1643,Z1643⟩,⟨(R (R u112 (R Z2501 u108 108) 112) u128 128),Z7489,(R (R u112 (R Z2501 u108 108) 112) u128 128),(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z3614,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1219,Z5168,Z1219,Z1219⟩,⟨(R u68 Z1851 68),Z6545,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2704,Z7772,Z2704,Z2704⟩⟩,⟨⟨(R u78 Z632 78),Z3799,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1364,(R Z5487 u63 63),Z1364,Z1364⟩,⟨(R (R Z2055 u39 39) u48 48),Z6926,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,(R u64 Z2864 64)⟩,⟨⟨Z833,(R Z4194 u87 87),Z833,Z833⟩,⟨Z1509,(R Z5834 u63 63),Z1509,Z1509⟩,⟨Z2235,Z7211,Z2235,Z2235⟩,(R (R Z3024 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 (R u53 Z3110 53) 57),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z903,Z4282,Z903,Z903⟩,⟨(R u78 Z1546 78),Z6006,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2322,Z7262,Z2322,Z2322⟩⟩,⟨⟨(R u65 Z206 65),Z3488,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1082,(R Z4619 u63 63),Z1082,Z1082⟩,⟨Z1720,Z6342,Z1720,Z1720⟩,⟨Z2582,Z7562,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z472 78),Z3675,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1265 121),(R Z5288 u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1929,(R Z6612 u108 108),Z1929,Z1929⟩,(R u117 Z2741 117)⟩,⟨⟨(R u78 Z694 78),Z3854,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1391,(R Z5576 u63 63),Z1391,Z1391⟩,⟨(R u121 Z2115 121),(R Z6996 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3208 u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,Z4362,Z941,Z941⟩,⟨Z1592,Z6130,Z1592,Z1592⟩,⟨(R u112 (R u78 Z2378 78) 112),Z7359,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩⟩,⟨⟨(R u78 Z268 78),Z3539,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1114,(R Z4707 u63 63),Z1114,Z1114⟩,⟨Z1761,Z6410,Z1761,Z1761⟩,⟨Z2621,Z7641,Z2621,Z2621⟩⟩,⟨⟨(R Z540 u79 79),Z3726,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1302,Z5340,Z1302,Z1302⟩,⟨Z1972,Z6779,Z1972,Z1972⟩,(R u53 Z2758 53)⟩,⟨⟨(R u15 Z711 15),Z3891,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u124 Z1430 124),Z5676,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2157,Z7086,Z2157,Z2157⟩,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3339,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),(R Z4418 u63 63),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u64 Z1622 64),Z6194,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u112 Z2428 112),Z7444,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u4 Z353 4),Z3585,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1153,(R Z5101 u63 63),Z1153,Z1153⟩,⟨Z1815,Z6477,Z1815,Z1815⟩,⟨Z2669,Z7728,Z2669,Z2669⟩⟩,⟨⟨Z569,Z3780,Z569,Z569⟩,⟨Z1339,(R Z5411 u63 63),Z1339,Z1339⟩,⟨(R u103 Z2023 103),Z6905,(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2805⟩,⟨⟨Z758,Z4150,Z758,Z758⟩,⟨Z1487,(R Z5785 u63 63),Z1487,Z1487⟩,⟨Z2195,Z7184,Z2195,Z2195⟩,(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3415,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1030 53),(R Z4468 u63 63),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1655 u128 128),Z6294,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R u112 (R Z2505 u108 108) 112) u128 128),Z7493,(R (R u112 (R Z2505 u108 108) 112) u128 128),(R (R u112 (R Z2505 u108 108) 112) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z3620,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,(R Z5186 u63 63),Z1224,Z1224⟩,⟨(R u68 Z1863 68),(R Z6550 u108 108),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z2710 124),Z7838,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R Z651 u79 79),Z3805,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1369,(R Z5508 u63 63),Z1369,Z1369⟩,⟨(R u112 (R u103 Z2061 103) 112),Z6934,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,(R u64 Z2877 64)⟩,⟨⟨(R u65 Z849 65),(R Z4206 u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1518,(R Z5859 u63 63),Z1518,Z1518⟩,⟨(R Z2239 u108 108),Z7224,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u124 (R u121 Z3029 121) 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 (R u117 Z3142 117) 121),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z913,Z4308,Z913,Z913⟩,⟨Z1555,Z6061,Z1555,Z1555⟩,⟨Z2344,(R Z7283 u108 108),Z2344,Z2344⟩⟩,⟨⟨(R u65 Z218 65),Z3495,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1090,Z4644,Z1090,Z1090⟩,⟨Z1734,Z6361,Z1734,Z1734⟩,⟨Z2600,Z7574,Z2600,Z2600⟩⟩,⟨⟨(R u78 Z479 78),Z3691,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u121 Z1274 121),(R Z5308 u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1937,(R Z6636 u108 108),Z1937,Z1937⟩,(R u117 Z2745 117)⟩,⟨⟨(R u78 Z698 78),Z3868,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1396,(R Z5586 u63 63),Z1396,Z1396⟩,⟨(R u121 Z2123 121),Z7005,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3261 u128 128),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z958,Z4370,Z958,Z958⟩,⟨(R (R Z1603 u79 79) u87 87),Z6140,(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨(R u112 Z2385 112),Z7401,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z281,Z3563,Z281,Z281⟩,⟨Z1123,(R Z4719 u63 63),Z1123,Z1123⟩,⟨Z1765,Z6418,Z1765,Z1765⟩,⟨Z2636,Z7650,Z2636,Z2636⟩⟩,⟨⟨(R Z545 u79 79),Z3732,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1313,Z5350,Z1313,Z1313⟩,⟨Z1976,Z6796,Z1976,Z1976⟩,(R u53 Z2762 53)⟩,⟨⟨(R u15 Z715 15),Z3927,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u124 Z1438 124),Z5696,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2179,(R Z7132 u108 108),Z2179,Z2179⟩,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3353,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z999 68),Z4424,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u64 Z1626 64),Z6212,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u112 Z2433 112),Z7450,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u68 Z367 68),Z3591,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1184,Z5113,Z1184,Z1184⟩,⟨(R u4 Z1827 4),Z6533,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2689,(R Z7743 u108 108),Z2689,Z2689⟩⟩,⟨⟨(R u68 Z586 68),Z3786,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1348,Z5429,Z1348,Z1348⟩,⟨(R u103 Z2027 103),Z6911,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4174,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1498,(R Z5806 u63 63),Z1498,Z1498⟩,⟨Z2206,Z7193,Z2206,Z2206⟩,(R u121 Z2979 121)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3433,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1038 53),Z4508,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1659,Z6304,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7504,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3633,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1230 u87 87),(R Z5200 u87 87),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u53 Z1891 53),Z6557,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 Z2725 53)⟩,⟨⟨(R u78 Z682 78),Z3823,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1374,(R Z5520 u63 63),Z1374,Z1374⟩,⟨(R u112 Z2070 112),Z6938,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2891⟩,⟨⟨Z873,(R Z4238 u87 87),Z873,Z873⟩,⟨(R u78 Z1529 78),(R Z5871 u63 63),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R Z2266 u60 60),Z7238,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3170 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R Z4312 u63 63),Z917,Z917⟩,⟨(R u15 Z1561 15),Z6070,(R u15 Z1561 15),(R u15 Z1561 15)⟩,⟨Z2348,Z7297,Z2348,Z2348⟩⟩,⟨⟨Z244,Z3505,Z244,Z244⟩,⟨Z1099,Z4676,Z1099,Z1099⟩,⟨Z1743,Z6368,Z1743,Z1743⟩,⟨Z2606,Z7586,Z2606,Z2606⟩⟩,⟨⟨Z493,Z3710,Z493,Z493⟩,⟨Z1288,(R Z5326 u63 63),Z1288,Z1288⟩,⟨Z1948,Z6717,Z1948,Z1948⟩,(R u117 Z2750 117)⟩,⟨⟨(R u78 Z702 78),Z3876,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1418 u60 60),(R Z5624 u63 63),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2131,Z7042,Z2131,Z2131⟩,(R u121 Z2931 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u64 (R (R (R Z3287 u48 48) u60 60) u63 63) 64),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z968 u87 87),Z4390,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u64 Z1610 64),Z6154,(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z7415,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩⟩,⟨⟨(R u4 Z339 4),Z3572,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1127,(R Z4731 u63 63),Z1127,Z1127⟩,⟨Z1789,Z6453,Z1789,Z1789⟩,⟨Z2649,Z7674,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z554 4),Z3738,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1325,Z5376,Z1325,Z1325⟩,⟨(R u103 Z2009 103),Z6821,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u117 Z2782 117)⟩,⟨⟨(R u15 Z719 15),(R Z4124 u87 87),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1452,(R Z5707 u63 63),Z1452,Z1452⟩,⟨(R Z2185 u108 108),Z7146,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3372,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1008 68),Z4446,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1635,Z6236,Z1635,Z1635⟩,⟨(R u112 Z2482 112),Z7457,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u68 Z378 68),Z3596,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1195,Z5136,Z1195,Z1195⟩,⟨(R u4 Z1836 4),Z6538,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2697 124),(R Z7759 u108 108),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u15 Z615 15),Z3793,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1358,Z5469,Z1358,Z1358⟩,⟨Z2042,Z6920,Z2042,Z2042⟩,(R u117 Z2843 117)⟩,⟨⟨(R u112 Z804 112),(R Z4186 u63 63),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1502,(R Z5827 u63 63),Z1502,Z1502⟩,⟨Z2228,Z7198,Z2228,Z2228⟩,Z2999⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3469,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1056 117),(R Z4512 u63 63),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u65 Z1692 65),Z6312,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7512,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z436,Z3641,Z436,Z436⟩,⟨Z1234,(R (R Z5221 u63 63) u87 87),Z1234,Z1234⟩,⟨(R u117 Z1907 117),Z6570,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2731 53)⟩,⟨⟨(R u78 Z686 78),Z3829,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1379,Z5547,Z1379,Z1379⟩,⟨Z2083,Z6946,Z2083,Z2083⟩,(R Z2907 u128 128)⟩,⟨⟨Z885,(R (R Z4251 u63 63) u87 87),Z885,Z885⟩,⟨Z1535,Z5974,Z1535,Z1535⟩,⟨Z2296,Z7250,Z2296,Z2296⟩,(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z897,Z4264,Z897,Z897⟩,⟨(R u78 Z1542 78),Z5996,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2319,Z7255,Z2319,Z2319⟩⟩,⟨⟨(R u1 Z181 1),Z3477,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1070 u87 87),(R Z4586 u63 63),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1712,Z6326,Z1712,Z1712⟩,⟨Z2573,Z7531,Z2573,Z2573⟩⟩,⟨⟨(R Z462 u14 14),Z3651,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u57 Z1245 57),(R (R Z5276 u63 63) u87 87),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u117 Z1917 117),Z6602,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2738 117)⟩,⟨⟨(R u78 Z691 78),Z3839,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1388,Z5562,Z1388,Z1388⟩,⟨(R u57 Z2100 57),Z6982,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3205 u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,Z4346,Z935,Z935⟩,⟨Z1580,Z6118,Z1580,Z1580⟩,⟨(R u112 Z2375 112),Z7304,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R u78 Z262 78),Z3534,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1104,Z4702,Z1104,Z1104⟩,⟨Z1752,Z6394,Z1752,Z1752⟩,⟨Z2613,Z7633,Z2613,Z2613⟩⟩,⟨⟨Z523,Z3721,Z523,Z523⟩,⟨Z1296,Z5336,Z1296,Z1296⟩,⟨Z1963,Z6740,Z1963,Z1963⟩,(R u53 Z2755 53)⟩,⟨⟨(R u15 Z708 15),Z3887,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u124 Z1424 124),(R Z5652 u63 63),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2149,Z7082,Z2149,Z2149⟩,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3323,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),Z4414,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u64 Z1616 64),Z6185,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u78 Z2394 78),Z7434,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R u4 Z347 4),Z3579,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1146,Z5075,Z1146,Z1146⟩,⟨(R u103 Z1803 103),Z6463,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2665,Z7695,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z563 4),Z3775,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1336,(R Z5396 u63 63),Z1336,Z1336⟩,⟨(R u103 Z2018 103),Z6890,(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R u117 Z2787 117)⟩,⟨⟨(R u15 Z728 15),Z4138,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1472,(R Z5778 u63 63),Z1472,Z1472⟩,⟨Z2190,Z7179,Z2190,Z2190⟩,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3380,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),Z4464,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1644,Z6254,Z1644,Z1644⟩,⟨(R u112 (R Z2502 u108 108) 112),Z7490,(R u112 (R Z2502 u108 108) 112),(R u112 (R Z2502 u108 108) 112)⟩⟩,⟨⟨(R u1 Z396 1),Z3615,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1221,(R Z5171 u63 63),Z1221,Z1221⟩,⟨(R u68 Z1854 68),Z6546,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2706 124),Z7799,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u78 Z633 78),Z3800,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1366,(R Z5498 u63 63),Z1366,Z1366⟩,⟨(R Z2056 u48 48),Z6928,(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z2865⟩,⟨⟨(R u65 Z840 65),(R Z4198 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1511,(R Z5837 u63 63),Z1511,Z1511⟩,⟨(R Z2236 u108 108),Z7219,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u53 Z3122 53) 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,Z4290,Z905,Z905⟩,⟨Z1548,Z6022,Z1548,Z1548⟩,⟨Z2325,Z7269,Z2325,Z2325⟩⟩,⟨⟨(R u65 Z212 65),Z3489,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1084,(R Z4620 u63 63),Z1084,Z1084⟩,⟨Z1724,Z6350,Z1724,Z1724⟩,⟨Z2585,Z7567,Z2585,Z2585⟩⟩,⟨⟨(R u78 Z473 78),Z3677,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u121 Z1268 121),(R (R Z5291 u63 63) u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1931,Z6622,Z1931,Z1931⟩,(R u117 Z2742 117)⟩,⟨⟨(R u78 Z695 78),Z3856,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1392,(R Z5580 u63 63),Z1392,Z1392⟩,⟨(R u121 Z2117 121),Z6997,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3258 u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z4364,Z942,Z942⟩,⟨(R (R Z1600 u79 79) u87 87),Z6134,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨Z2379,(R Z7388 u108 108),Z2379,Z2379⟩⟩,⟨⟨(R u78 Z269 78),Z3540,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1115,(R Z4708 u63 63),Z1115,Z1115⟩,⟨Z1762,Z6412,Z1762,Z1762⟩,⟨Z2622,Z7644,Z2622,Z2622⟩⟩,⟨⟨(R Z541 u79 79),Z3727,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1305,Z5343,Z1305,Z1305⟩,⟨Z1973,Z6783,Z1973,Z1973⟩,(R u53 Z2759 53)⟩,⟨⟨(R u15 Z712 15),Z3915,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u124 Z1433 124),(R Z5679 u63 63),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2161,Z7108,Z2161,Z2161⟩,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3341,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),(R Z4419 u63 63),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1623,Z6196,Z1623,Z1623⟩,⟨(R u112 (R u103 Z2429 103) 112),Z7445,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩⟩,⟨⟨(R u68 Z361 68),Z3586,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1154,Z5102,Z1154,Z1154⟩,⟨Z1818,Z6478,Z1818,Z1818⟩,⟨Z2673,Z7733,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z574 68),Z3782,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1340,Z5413,Z1340,Z1340⟩,⟨(R u103 Z2024 103),Z6907,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2806⟩,⟨⟨(R u15 Z764 15),Z4158,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1495,(R Z5788 u63 63),Z1495,Z1495⟩,⟨Z2196,Z7185,Z2196,Z2196⟩,(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3417,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1032 53),Z4474,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1656 u128 128),Z6298,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R u112 (R Z2506 u108 108) 112) u128 128),Z7497,(R (R u112 (R Z2506 u108 108) 112) u128 128),(R (R u112 (R Z2506 u108 108) 112) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z3621,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1226,Z5188,Z1226,Z1226⟩,⟨Z1871,(R Z6552 u108 108),Z1871,Z1871⟩,⟨Z2715,(R Z7843 u108 108),Z2715,Z2715⟩⟩,⟨⟨(R u78 Z679 78),Z3806,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1370,Z5509,Z1370,Z1370⟩,⟨(R u112 (R u103 Z2064 103) 112),Z6935,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,Z2878⟩,⟨⟨(R u65 Z854 65),(R Z4214 u87 87),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1521 u14 14),(R Z5862 u63 63),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R Z2240 u108 108),Z7228,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u117 Z3148 117) 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z914,(R Z4309 u63 63),Z914,Z914⟩,⟨(R u15 Z1556 15),Z6062,(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨Z2345,Z7287,Z2345,Z2345⟩⟩,⟨⟨(R u65 Z219 65),Z3498,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1093,(R Z4646 u63 63),Z1093,Z1093⟩,⟨Z1735,Z6362,Z1735,Z1735⟩,⟨Z2601,Z7576,Z2601,Z2601⟩⟩,⟨⟨Z482,Z3692,Z482,Z482⟩,⟨(R u121 Z1276 121),(R (R Z5309 u63 63) u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1939,(R Z6654 u108 108),Z1939,Z1939⟩,(R u117 Z2747 117)⟩,⟨⟨(R u78 Z699 78),Z3873,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1405,(R Z5597 u63 63),Z1405,Z1405⟩,⟨(R u121 Z2125 121),(R Z7027 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3263,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u87 87),Z4372,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R (R Z1604 u79 79) u87 87),Z6142,(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨(R u112 Z2386 112),Z7403,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3566,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1124,(R Z4720 u63 63),Z1124,Z1124⟩,⟨Z1779,Z6422,Z1779,Z1779⟩,⟨Z2639,Z7656,Z2639,Z2639⟩⟩,⟨⟨Z546,Z3733,Z546,Z546⟩,⟨Z1316,(R Z5351 u63 63),Z1316,Z1316⟩,⟨(R u103 Z2004 103),Z6797,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u53 Z2763 53)⟩,⟨⟨(R u15 Z716 15),Z3967,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u124 Z1439 124),(R Z5697 u63 63),(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z2182,Z7133,Z2182,Z2182⟩,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3355,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1002 68),Z4430,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1627,Z6217,Z1627,Z1627⟩,⟨(R u112 (R u103 Z2435 103) 112),Z7451,(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩⟩,⟨⟨(R u68 Z372 68),Z3593,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1185,(R Z5114 u63 63),Z1185,Z1185⟩,⟨(R u4 Z1831 4),Z6534,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2690 u60 60),Z7744,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u68 Z589 68),Z3787,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1349,(R Z5430 u63 63),Z1349,Z1349⟩,⟨(R u103 Z2028 103),Z6913,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u117 Z2833 117)⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4182,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1499,(R Z5810 u63 63),Z1499,Z1499⟩,⟨Z2207,Z7194,Z2207,Z2207⟩,(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3462,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1039 53),(R Z4509 u63 63),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u1 Z1663 1),Z6308,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7506,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z428 65),Z3635,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1231 u87 87),(R Z5202 u87 87),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6561,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u53 Z2726 53)⟩,⟨⟨(R u78 Z683 78),Z3826,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1375,Z5524,Z1375,Z1375⟩,⟨(R u112 Z2071 112),Z6940,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2898⟩,⟨⟨Z877,(R Z4246 u87 87),Z877,Z877⟩,⟨Z1531,Z5914,Z1531,Z1531⟩,⟨(R (R Z2267 u48 48) u60 60),Z7244,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3171 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z919,Z4314,Z919,Z919⟩,⟨Z1564,Z6080,Z1564,Z1564⟩,⟨Z2353,Z7298,Z2353,Z2353⟩⟩,⟨⟨(R Z249 u14 14),Z3506,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1100,Z4686,Z1100,Z1100⟩,⟨Z1744,Z6370,Z1744,Z1744⟩,⟨Z2607,Z7588,Z2607,Z2607⟩⟩,⟨⟨(R u15 Z500 15),Z3712,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1289,Z5327,Z1289,Z1289⟩,⟨Z1949,Z6721,Z1949,Z1949⟩,(R u117 Z2751 117)⟩,⟨⟨(R u78 Z703 78),Z3877,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1419 u60 60),(R Z5631 u63 63),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2136,Z7043,Z2136,Z2136⟩,(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u64 (R (R (R Z3289 u48 48) u60 60) u63 63) 64),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z970,Z4398,Z970,Z970⟩,⟨Z1611,Z6158,Z1611,Z1611⟩,⟨(R u112 (R u78 Z2390 78) 112),Z7423,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩⟩,⟨⟨(R u4 Z340 4),Z3574,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1128,(R Z4732 u63 63),Z1128,Z1128⟩,⟨(R Z1790 u39 39),Z6454,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2658,(R Z7678 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u4 Z555 4),Z3739,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1326,Z5378,Z1326,Z1326⟩,⟨(R u103 Z2010 103),Z6823,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u117 Z2783 117)⟩,⟨⟨(R u15 Z720 15),Z4126,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1461,Z5757,Z1461,Z1461⟩,⟨(R Z2186 u108 108),(R Z7147 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3373,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1010 68),Z4450,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1637,Z6238,Z1637,Z1637⟩,⟨(R u112 Z2484 112),Z7470,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u68 Z379 68),Z3599,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1197,(R Z5137 u63 63),Z1197,Z1197⟩,⟨(R u4 Z1837 4),Z6541,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 Z2700 124),(R Z7761 u108 108),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z618,Z3794,Z618,Z618⟩,⟨Z1359,(R Z5472 u63 63),Z1359,Z1359⟩,⟨Z2046,Z6922,Z2046,Z2046⟩,(R u117 (R u103 Z2844 103) 117)⟩,⟨⟨Z811,(R Z4187 u63 63),Z811,Z811⟩,⟨Z1504,Z5828,Z1504,Z1504⟩,⟨Z2230,Z7199,Z2230,Z2230⟩,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3470,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1058 117),Z4566,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u65 Z1694 65),Z6314,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7514,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z440,Z3642,Z440,Z440⟩,⟨Z1235,(R (R Z5234 u63 63) u87 87),Z1235,Z1235⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6580,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u53 Z2732 53)⟩,⟨⟨(R u78 Z687 78),Z3830,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1381,(R Z5550 u63 63),Z1381,Z1381⟩,⟨(R u57 Z2086 57),Z6949,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2909 u128 128)⟩,⟨⟨Z887,(R (R Z4252 u63 63) u87 87),Z887,Z887⟩,⟨(R u78 Z1536 78),Z5978,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2300,Z7251,Z2300,Z2300⟩,(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z899,Z4266,Z899,Z899⟩,⟨(R u78 Z1543 78),Z5998,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2320,Z7259,Z2320,Z2320⟩⟩,⟨⟨(R u1 Z186 1),Z3481,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1076,(R Z4587 u63 63),Z1076,Z1076⟩,⟨Z1715,Z6328,Z1715,Z1715⟩,⟨Z2576,Z7548,Z2576,Z2576⟩⟩,⟨⟨Z464,Z3671,Z464,Z464⟩,⟨(R u57 Z1248 57),(R (R Z5284 u63 63) u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1924,Z6606,Z1924,Z1924⟩,(R u117 Z2739 117)⟩,⟨⟨(R u78 Z692 78),Z3840,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1389,(R Z5565 u63 63),Z1389,Z1389⟩,⟨(R u57 Z2102 57),Z6992,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3206 u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,Z4350,Z938,Z938⟩,⟨Z1583,Z6122,Z1583,Z1583⟩,⟨(R u112 Z2376 112),Z7334,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u78 Z263 78),Z3536,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1105,Z4704,Z1105,Z1105⟩,⟨Z1755,Z6402,Z1755,Z1755⟩,⟨Z2618,Z7639,Z2618,Z2618⟩⟩,⟨⟨Z529,Z3722,Z529,Z529⟩,⟨Z1299,Z5338,Z1299,Z1299⟩,⟨Z1968,Z6751,Z1968,Z1968⟩,(R u53 Z2756 53)⟩,⟨⟨(R u15 Z709 15),Z3888,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u124 Z1427 124),Z5663,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2151,Z7083,Z2151,Z2151⟩,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3325,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),Z4416,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u64 Z1619 64),Z6186,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2401,Z7435,Z2401,Z2401⟩⟩,⟨⟨(R u4 Z351 4),Z3582,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1147,Z5086,Z1147,Z1147⟩,⟨Z1805,Z6470,Z1805,Z1805⟩,⟨Z2666,Z7701,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z564 4),Z3776,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1337,Z5404,Z1337,Z1337⟩,⟨(R u103 Z2020 103),Z6901,(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u117 Z2788 117)⟩,⟨⟨(R u15 Z729 15),Z4140,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1473,(R Z5782 u63 63),Z1473,Z1473⟩,⟨Z2191,Z7180,Z2191,Z2191⟩,(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3412,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1023,(R Z4466 u63 63),Z1023,Z1023⟩,⟨Z1649,Z6260,Z1649,Z1649⟩,⟨(R (R u112 (R Z2503 u108 108) 112) u128 128),Z7491,(R (R u112 (R Z2503 u108 108) 112) u128 128),(R (R u112 (R Z2503 u108 108) 112) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z3616,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,Z5179,Z1222,Z1222⟩,⟨(R u68 Z1857 68),Z6548,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2707 124),(R Z7823 u108 108),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u78 Z634 78),Z3801,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1367,(R Z5502 u63 63),Z1367,Z1367⟩,⟨(R u112 (R u103 Z2058 103) 112),Z6929,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,(R u64 Z2868 64)⟩,⟨⟨(R u65 Z843 65),(R Z4202 u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1513,(R Z5856 u63 63),Z1513,Z1513⟩,⟨(R Z2237 u108 108),Z7221,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 (R u53 Z3123 53) 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z908,Z4294,Z908,Z908⟩,⟨Z1553,Z6042,Z1553,Z1553⟩,⟨Z2334,Z7274,Z2334,Z2334⟩⟩,⟨⟨(R u65 Z213 65),Z3491,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1087,Z4626,Z1087,Z1087⟩,⟨Z1726,Z6351,Z1726,Z1726⟩,⟨Z2598,Z7569,Z2598,Z2598⟩⟩,⟨⟨Z476,Z3689,Z476,Z476⟩,⟨(R u121 Z1270 121),(R (R Z5302 u63 63) u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1933,Z6630,Z1933,Z1933⟩,(R u117 Z2743 117)⟩,⟨⟨(R u78 Z696 78),Z3861,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1394,Z5582,Z1394,Z1394⟩,⟨(R u121 Z2119 121),Z6998,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3259 u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R Z4366 u63 63),Z943,Z943⟩,⟨(R Z1601 u87 87),Z6136,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u78 Z2381 78),Z7398,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R u78 Z274 78),Z3548,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1116,(R Z4717 u63 63),Z1116,Z1116⟩,⟨Z1763,Z6414,Z1763,Z1763⟩,⟨Z2623,Z7646,Z2623,Z2623⟩⟩,⟨⟨Z543,Z3729,Z543,Z543⟩,⟨Z1310,Z5344,Z1310,Z1310⟩,⟨Z1974,Z6787,Z1974,Z1974⟩,(R u53 Z2760 53)⟩,⟨⟨(R u15 Z713 15),Z3919,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u124 Z1435 124),Z5683,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2167,Z7114,Z2167,Z2167⟩,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3351,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),(R Z4420 u63 63),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u64 Z1624 64),Z6197,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u112 Z2430 112),Z7447,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u68 Z365 68),Z3587,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1182,Z5107,Z1182,Z1182⟩,⟨(R u4 Z1822 4),Z6486,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2678,Z7739,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z577 68),Z3783,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1341,(R Z5414 u63 63),Z1341,Z1341⟩,⟨(R u103 Z2025 103),Z6908,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u15 Z766 15),Z4166,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1496,Z5792,Z1496,Z1496⟩,⟨Z2198,Z7190,Z2198,Z2198⟩,(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3418,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1033 53),Z4490,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1657 u128 128),Z6300,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2507,Z7501,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z422 65),Z3629,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1228,(R Z5189 u63 63),Z1228,Z1228⟩,⟨(R u53 Z1879 53),Z6553,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2722 53)⟩,⟨⟨(R u78 Z680 78),Z3808,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1372,Z5515,Z1372,Z1372⟩,⟨(R u112 (R u103 Z2065 103) 112),Z6936,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,(R u64 Z2879 64)⟩,⟨⟨Z859,(R Z4230 u87 87),Z859,Z859⟩,⟨Z1527,(R Z5865 u63 63),Z1527,Z1527⟩,⟨Z2246,Z7229,Z2246,Z2246⟩,(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 (R u117 Z3149 117) 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z915,(R Z4310 u63 63),Z915,Z915⟩,⟨Z1558,Z6064,Z1558,Z1558⟩,⟨Z2346,Z7288,Z2346,Z2346⟩⟩,⟨⟨Z225,Z3500,Z225,Z225⟩,⟨Z1097,(R Z4648 u63 63),Z1097,Z1097⟩,⟨Z1736,Z6364,Z1736,Z1736⟩,⟨Z2602,Z7579,Z2602,Z2602⟩⟩,⟨⟨(R u78 Z485 78),Z3696,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u121 Z1279 121),(R (R Z5312 u63 63) u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1942,(R Z6674 u108 108),Z1942,Z1942⟩,(R u117 Z2748 117)⟩,⟨⟨(R u78 Z700 78),Z3874,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1406,(R Z5616 u63 63),Z1406,Z1406⟩,⟨(R u121 Z2126 121),Z7031,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2929 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u64 Z3279 64),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z966 u87 87),Z4374,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R (R Z1605 u79 79) u87 87),Z6146,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u112 (R u78 Z2387 78) 112),Z7413,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩⟩,⟨⟨Z334,Z3568,Z334,Z334⟩,⟨Z1125,(R Z4729 u63 63),Z1125,Z1125⟩,⟨(R Z1787 u39 39),Z6426,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2645,Z7661,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z548 4),Z3735,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1317,Z5359,Z1317,Z1317⟩,⟨(R u103 Z2005 103),Z6808,(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u117 Z2780 117)⟩,⟨⟨(R u15 Z717 15),(R Z3971 u63 63),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1441,(R Z5701 u63 63),Z1441,Z1441⟩,⟨(R Z2183 u108 108),Z7135,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u121 Z2945 121)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3357,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1004 68),Z4432,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1633,Z6226,Z1633,Z1633⟩,⟨(R u103 Z2438 103),Z7453,(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R u68 Z373 68),Z3594,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1186,Z5125,Z1186,Z1186⟩,⟨(R u4 Z1833 4),Z6536,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2691 u60 60),Z7746,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R Z595 u108 108),Z3789,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1350,(R Z5442 u63 63),Z1350,Z1350⟩,⟨(R u103 Z2029 103),Z6914,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u117 Z2834 117)⟩,⟨⟨(R u112 (R u78 Z800 78) 112),Z4184,(R u112 (R u78 Z800 78) 112),(R u112 (R u78 Z800 78) 112)⟩,⟨Z1500,(R Z5813 u63 63),Z1500,Z1500⟩,⟨Z2212,Z7196,Z2212,Z2212⟩,(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3465,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1041 53),(R Z4510 u63 63),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1680,Z6309,Z1680,Z1680⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7508,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z3637,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1232 u87 87),(R (R Z5207 u63 63) u87 87),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u117 Z1903 117),Z6562,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2727 53)⟩,⟨⟨(R u78 Z684 78),Z3827,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1376,Z5528,Z1376,Z1376⟩,⟨(R u112 Z2073 112),Z6942,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2904⟩,⟨⟨Z879,(R Z4248 u87 87),Z879,Z879⟩,⟨(R u78 Z1532 78),Z5966,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2268 u48 48) u60 60),Z7248,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3173 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,Z4318,Z922,Z922⟩,⟨(R u15 Z1565 15),(R Z6084 u108 108),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2354,Z7299,Z2354,Z2354⟩⟩,⟨⟨(R Z250 u14 14),Z3527,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1101,(R Z4690 u63 63),Z1101,Z1101⟩,⟨Z1746,Z6372,Z1746,Z1746⟩,⟨Z2608,Z7589,Z2608,Z2608⟩⟩,⟨⟨(R u15 Z505 15),Z3713,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1291,Z5328,Z1291,Z1291⟩,⟨Z1951,Z6725,Z1951,Z1951⟩,(R u117 Z2752 117)⟩,⟨⟨(R u78 Z704 78),Z3878,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1421,(R Z5642 u63 63),Z1421,Z1421⟩,⟨Z2140,(R Z7048 u108 108),Z2140,Z2140⟩,(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3317,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z973 4),Z4400,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1612,Z6162,Z1612,Z1612⟩,⟨Z2391,Z7424,Z2391,Z2391⟩⟩,⟨⟨(R u4 Z341 4),Z3575,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1134,(R Z5065 u87 87),Z1134,Z1134⟩,⟨(R u103 Z1796 103),Z6457,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2660,Z7683,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z557 4),Z3741,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1328,(R Z5381 u63 63),Z1328,Z1328⟩,⟨(R u103 Z2011 103),Z6825,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u117 Z2784 117)⟩,⟨⟨(R u15 Z721 15),Z4130,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1469,(R Z5760 u63 63),Z1469,Z1469⟩,⟨Z2187,Z7173,Z2187,Z2187⟩,(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3375,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1012 68),Z4452,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1638,Z6242,Z1638,Z1638⟩,⟨(R u112 Z2489 112),(R Z7479 u108 108),(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨Z387,Z3601,Z387,Z387⟩,⟨Z1207,(R Z5156 u63 63),Z1207,Z1207⟩,⟨(R u4 Z1838 4),Z6542,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2701 124),Z7770,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z619,Z3795,Z619,Z619⟩,⟨Z1362,(R Z5480 u63 63),Z1362,Z1362⟩,⟨(R (R Z2052 u39 39) u48 48),Z6923,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,(R u117 (R u103 Z2846 103) 117)⟩,⟨⟨(R u1 Z814 1),(R Z4188 u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1505,(R Z5831 u63 63),Z1505,Z1505⟩,⟨Z2233,Z7202,Z2233,Z2233⟩,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3471,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1059 117),Z4570,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u65 Z1700 65),Z6316,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7518,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z450,Z3645,Z450,Z450⟩,⟨(R u57 Z1239 57),(R (R Z5246 u63 63) u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6582 u108 108),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u53 Z2735 53)⟩,⟨⟨(R u78 Z688 78),Z3833,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1384,Z5555,Z1384,Z1384⟩,⟨(R u57 Z2089 57),Z6951,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z2910 u128 128)⟩,⟨⟨Z888,Z4258,Z888,Z888⟩,⟨Z1537,Z5982,Z1537,Z1537⟩,⟨Z2308,(R Z7252 u108 108),Z2308,Z2308⟩,(R (R u124 Z3100 124) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30220 ok30220)
