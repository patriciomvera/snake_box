import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s12416 : Store4 := (node (node (node (node (node (lf 90119) (lf 44535523106831) (lf 3260681) (lf 9298276004821570879540)) (node (lf 5436088337) (lf 16711884953) (lf 3375481) (lf 78069486813198)) (node (lf 15503532199) (lf 132506789404873) (lf 117656804573262) (lf 792723698531827748)) (node (lf 2039993) (lf 8523800679) (lf 131948911902764) (lf 2039993))) (node (node (lf 122887) (lf 14564352197) (lf 3260709) (lf 9150666047623862812768)) (node (lf 12147957909) (lf 53332555800609) (lf 3441023) (lf 999881590580625428)) (node (lf 15637749925) (lf 7584211047) (lf 1080981567373705302) (lf 96761184485424)) (node (lf 14161584323) (lf 13872496543863466033208) (lf 1080989262411497516) (lf 14161584323))) (node (node (lf 1187975) (lf 12618104419557713788998) (lf 3457359) (lf 6493920523659648335884)) (node (lf 10805780631) (lf 843875) (lf 126452897726508) (lf 999887088273063958)) (node (lf 1450033) (lf 140753663492272) (lf 1135030260326170720) (lf 140750642249788)) (node (lf 118210990497987) (lf 14020088513050138345532) (lf 1135006070465789998) (lf 118210990497987))) (node (node (lf 1155085) (lf 9076798002144061472918) (lf 3457381) (lf 6125039686479826386958)) (node (lf 1297089471455625232) (lf 108203214782563297027211302) (lf 138547525812270) (lf 6494001599448057430048)) (node (lf 12416508055) (lf 8121131061) (lf 1144040758250029158) (lf 8560262136579375169606)) (node (lf 13490512069) (lf 17249067261) (lf 1135039055815114798) (lf 13490512069)))) (node (node (node (lf 548875) (lf 62127843434569) (lf 3195149) (lf 1080990361923141710)) (node (lf 11879456911) (lf 1558312547454246986) (lf 3187075) (lf 1153029266276384782)) (node (lf 3288670247) (lf 9150666052579047833768) (lf 126452897726542) (lf 90164114718756)) (node (lf 16711622809) (lf 16712130775) (lf 1035926877187244076) (lf 16711622809))) (node (node (lf 1171591) (lf 14564237461) (lf 3457327) (lf 9371981942711529554020)) (node (lf 117657945956486) (lf 123710025179345) (lf 9060335621) (lf 747678906165018644)) (node (lf 26941055082509) (lf 8523735143) (lf 123154362794074) (lf 1153029268558086192)) (node (lf 1459205866317692932) (lf 136904835801273) (lf 1080990361923141676) (lf 1459205866317692932))) (node (node (lf 1187973) (lf 122610110881943) (lf 3211609) (lf 1153011673955860492)) (node (lf 12416458905) (lf 107598678076773038304280612) (lf 138547525812268) (lf 1153018271696814102)) (node (lf 16174686353) (lf 958563) (lf 1035953267681312868) (lf 17180622908)) (node (lf 8486466154191170060422) (lf 2097405) (lf 138546787237934) (lf 8486466154191170060422))) (node (node (lf 5301985295) (lf 66526426882073) (lf 3457383) (lf 8560009904213916385294)) (node (lf 15100813457) (lf 135255501365414) (lf 98965106835508) (lf 140748226265120)) (node (lf 16510288038) (lf 16980582645) (lf 1135039056553410672) (lf 8560262142076933308496)) (node (lf 14027399365) (lf 17249050873) (lf 1080962874132250676) (lf 14027399365)))) (node (node (node (lf 172037) (lf 15101206729) (lf 3162383) (lf 9298239994716249522262)) (node (lf 11879587985) (lf 139653010940118) (lf 3416479) (lf 8560226076996030562318)) (node (lf 7046832169) (lf 909387) (lf 138547391594574) (lf 1153018272770555942)) (node (lf 17248493745) (lf 2089207) (lf 136347495546924) (lf 17248493745))) (node (node (lf 204807) (lf 118761350267028) (lf 3309881) (lf 9372026979807314968678)) (node (lf 5972893719) (lf 141302345441489) (lf 139647037456389) (lf 828743699457835028)) (node (lf 11068532865974057410596) (lf 7449731119) (lf 136348502523994) (lf 140749300269104)) (node (lf 15369543875) (lf 9445854497302006923448) (lf 1144046255204073516) (lf 15369543875))) (node (node (lf 1253521) (lf 122609976631447) (lf 3391835) (lf 76969975185420)) (node (lf 1319053) (lf 134705543946405) (lf 117656804573230) (lf 122055857520662)) (node (lf 33538930286613) (lf 111830139851395718072385586) (lf 1117018059967332359) (lf 122059749982270)) (node (lf 5436416071) (lf 14093884496544902529086) (lf 138546787336238) (lf 5436416071))) (node (node (lf 1140973581) (lf 14564384969) (lf 3457387) (lf 8560036925811680657422)) (node (lf 55528894341157) (lf 62129454243941) (lf 1026919677798285319) (lf 999907979665391648)) (node (lf 1515577) (lf 2072821) (lf 1135043454599921784) (lf 127558247841884)) (node (lf 15638077641) (lf 17249018081) (lf 8855446060660679245876) (lf 15638077641)))) (node (node (node (lf 1220741) (lf 6107619411) (lf 3326229) (lf 1135039055815114842)) (node (lf 1243006692703223812) (lf 139653010940118) (lf 3539325) (lf 140747018567694)) (node (lf 12416524455) (lf 7584194605) (lf 1008923973335646294) (lf 1153040263003439142)) (node (lf 17181376672) (lf 2039929) (lf 136347495645228) (lf 17181376672))) (node (node (lf 335897) (lf 134154915709076) (lf 3227973) (lf 9372081032898448162936)) (node (lf 3825475609) (lf 1153045214564909216) (lf 8926216236) (lf 122055723286548)) (node (lf 34637904994319) (lf 13577312605488510795824) (lf 1035951068658057312) (lf 140749836877880)) (node (lf 47834058006599) (lf 1007707) (lf 1008905279020367918) (lf 47834058006599))) (node (node (lf 1646745) (lf 9076798002144061571270) (lf 3375457) (lf 666610814337318926)) (node (lf 2214780943) (lf 1892455) (lf 131950321729582) (lf 8560262110191096102934)) (node (lf 134702591025317) (lf 16510779602) (lf 1144039658738401380) (lf 17181687870)) (node (lf 5973286981) (lf 17181958390) (lf 1135032458745249838) (lf 5973286981))) (node (node (lf 2214731789) (lf 136903762043033) (lf 3457393) (lf 999895883829346318)) (node (lf 1026919682362613892) (lf 66528037642341) (lf 1135006071070359604) (lf 1153040262600785952)) (node (lf 11511308765289616048152) (lf 2007221) (lf 1144052852877934716) (lf 11511308765289616048152)) (node (lf 1704132) (lf 3514795) (lf 9298185932829023305780) (lf 1704132))))) (node (node (node (node (lf 155655) (lf 12322920481182758551622) (lf 3293449) (lf 9372062981116543303732)) (node (lf 5436219409) (lf 9150593986187843141784) (lf 3408249) (lf 140747018305550)) (node (lf 126455112851590) (lf 136905372803273) (lf 9060433998) (lf 8560081973902582349860)) (node (lf 12416622761) (lf 8523800663) (lf 136347495284780) (lf 12416622761))) (node (node (lf 188423) (lf 14564352149) (lf 3309863) (lf 9372026976508780085344)) (node (lf 1482901) (lf 53332555735073) (lf 3473791) (lf 6493992585651732906004)) (node (lf 12416589993) (lf 8523751535) (lf 1117010364392734806) (lf 140749300006960)) (node (lf 14161600707) (lf 136905775456473) (lf 1117018059967332396) (lf 14161600707))) (node (node (lf 1253511) (lf 12618104419007622332438) (lf 3244369) (lf 666609714691473420)) (node (lf 12416393367) (lf 1876069) (lf 131950321729580) (lf 8560009908611962896406)) (node (lf 62125695688749) (lf 132506722107568) (lf 1135030260460388448) (lf 140750776483900)) (node (lf 127008023060679) (lf 114852565098911132447113276) (lf 1144013269854748718) (lf 127008023060679))) (node (node (lf 1206973497100812292) (lf 9076798001593970114710) (lf 3359079) (lf 6493974567954688507918)) (node (lf 1319065) (lf 128108608413863) (lf 139646903238702) (lf 7674638256163890004000)) (node (lf 16577405079) (lf 8389566565) (lf 1117024657909678192) (lf 1153040265150922822)) (node (lf 14027399367) (lf 17249067257) (lf 1135043453861691438) (lf 14027399367)))) (node (node (node (lf 548883) (lf 62128917192783) (lf 3244301) (lf 1117024657037197390)) (node (lf 14026940559) (lf 1558312547387064394) (lf 3219847) (lf 999907978457432078)) (node (lf 3825541159) (lf 9150666052578913616040) (lf 131950455947342) (lf 90166127984676)) (node (lf 68723570810925) (lf 2040055) (lf 1116991671687872556) (lf 68723570810925))) (node (node (lf 1237127) (lf 16443449493) (lf 3309873) (lf 9372026978707803340900)) (node (lf 1677910037) (lf 141302345490649) (lf 117656804573189) (lf 792714902438805524)) (node (lf 33538393350157) (lf 7449927759) (lf 126452897726554) (lf 1153030368069730352)) (node (lf 11953940559313576148996) (lf 9445854497302812360920) (lf 1144040757645852716) (lf 11953940559313576148996))) (node (node (lf 1253509) (lf 135804250415303) (lf 3227993) (lf 792710504392294412)) (node (lf 14563942553) (lf 107598678076771388835266596) (lf 139646903238700) (lf 999900282412793878)) (node (lf 131953274978448) (lf 958547) (lf 1080989263820882020) (lf 17181687868)) (node (lf 1035945575462789254) (lf 2072820) (lf 139646433083438) (lf 1035945575462789254))) (node (node (lf 81605370723237347941498886) (lf 12691792317210438467608) (lf 3211625) (lf 1153009475066789902)) (node (lf 2617548835) (lf 127558852591782) (lf 98964972716084) (lf 122056528609312)) (node (lf 16510288022) (lf 16712114405) (lf 1144046255673950320) (lf 122059750080592)) (node (lf 14564270277) (lf 17249050865) (lf 1116991671688085556) (lf 14564270277)))) (node (node (node (lf 303109) (lf 16175079633) (lf 3195157) (lf 1080989262411497562)) (node (lf 14027071633) (lf 15034212566) (lf 3441021) (lf 1153035863346249742)) (node (lf 7046897705) (lf 13355992209000642658378) (lf 138547525812302) (lf 140748628918310)) (node (lf 17248493729) (lf 16577781975) (lf 1026938369496236076) (lf 17248493729))) (node (node (lf 335879) (lf 134154915823764) (lf 3326265) (lf 9298276037806919712880)) (node (lf 2214797333) (lf 123709622460577) (lf 98964972404780) (lf 999900282278576148)) (node (lf 11068532865974057410572) (lf 1974385) (lf 138547525812314) (lf 140752387964976)) (node (lf 15369543875) (lf 9445854496202495295672) (lf 1135043453861691436) (lf 15369543875))) (node (node (lf 1384593) (lf 118211661586583) (lf 3473755) (lf 140746884087820)) (node (lf 1220749) (lf 134155989721284) (lf 9060433966) (lf 140747555192854)) (node (lf 31339638464533) (lf 2023669) (lf 1117018060974129252) (lf 1044949469739221054)) (node (lf 5973286983) (lf 1720444884832141374) (lf 1117015860944044078) (lf 5973286983))) (node (node (lf 2214731791) (lf 16711885015) (lf 3285391) (lf 1153012773601722382)) (node (lf 88253503491431971867082756) (lf 66527500755045) (lf 1080962875541815348) (lf 1153030366995988512)) (node (lf 66524279119913) (lf 16980549813) (lf 1144050653720461432) (lf 17181687900)) (node (lf 15638143177) (lf 17248952545) (lf 9150593965840568942644) (lf 15638143177)))) (node (node (node (lf 1351813) (lf 1761491) (lf 3211553) (lf 1144046255204073562)) (node (lf 10182836929063844724740) (lf 17047478486) (lf 3359103) (lf 140752387686414)) (node (lf 15637749927) (lf 8389501029) (lf 1026938371845161046) (lf 140752387883046)) (node (lf 17181311136) (lf 66527500640313) (lf 1026943867054456876) (lf 17181311136))) (node (node (lf 598057) (lf 1761367) (lf 3260741) (lf 78071969857550)) (node (lf 5972959257) (lf 1153045214564843680) (lf 123154228576300) (lf 140747420958740)) (node (lf 34637770711055) (lf 141303419314385) (lf 1080987064931844192) (lf 122058139222072)) (node (lf 56630151028807) (lf 2072701) (lf 1026919677798285358) (lf 56630151028807))) (node (node (lf 1646761) (lf 8191327264458147414166) (lf 3408225) (lf 1153002877996924942)) (node (lf 4228128791) (lf 57731273252903) (lf 131950455947310) (lf 1153040261929697302)) (node (lf 134152768102564) (lf 2007157) (lf 1080990363466727526) (lf 7969930297422576746566)) (node (lf 5973352521) (lf 140754603131102) (lf 1144039658134208558) (lf 5973352521))) (node (node (lf 3288473613) (lf 16711950553) (lf 3482023) (lf 8560081961807954444302)) (node (lf 125356406513796) (lf 66527500738633) (lf 1135006071204577332) (lf 140752387833888)) (node (lf 1515701) (lf 8523817079) (lf 6040174636) (lf 1515701)) (node (lf 1704076) (lf 3383707) (lf 8855473082258443518004) (lf 1704076))))) (node (node (node (node (lf 548871) (lf 12322920480632667160590) (lf 3326217) (lf 1080981565829988430)) (node (lf 9731956877) (lf 12765696388745191374922) (lf 3424633) (lf 122055320649742)) (node (lf 1384489) (lf 136905372803241) (lf 123154362794062) (lf 1153018272636338212)) (node (lf 16711622837) (lf 7986798679) (lf 138546786975788) (lf 16711622837))) (node (node (lf 319495) (lf 14161584277) (lf 3457325) (lf 9298276029010826690656)) (node (lf 5838675991) (lf 53332287299617) (lf 3506559) (lf 738671706910261268)) (node (lf 15637881001) (lf 7584211023) (lf 1135024762902249558) (lf 122057602351152)) (node (lf 115462010077379) (lf 136905775325369) (lf 1135032458745249836) (lf 115462010077379))) (node (node (lf 1384583) (lf 119311441748119) (lf 3342673) (lf 999880490532110348)) (node (lf 14563877015) (lf 57731139018789) (lf 136348368306220) (lf 1153009475603660822)) (node (lf 11215841098488869093392) (lf 140753663295664) (lf 1144037459580928096) (lf 140751447654460)) (node (lf 127008023044291) (lf 17181942004) (lf 131948912164910) (lf 127008023044291))) (node (node (lf 1206988890464952324) (lf 1777753) (lf 3408231) (lf 7674566188674247294990)) (node (lf 1319057) (lf 135805189808295) (lf 139647037456430) (lf 999895885037305888)) (node (lf 16577257623) (lf 8389566517) (lf 1117024658043895920) (lf 122059078991942)) (node (lf 14564270279) (lf 17249067249) (lf 1144050653250650158) (lf 14564270279)))) (node (node (node (lf 13020217476) (lf 62127843434513) (lf 3260685) (lf 1135039055815114830)) (node (lf 11879456909) (lf 68725987057755) (lf 3375485) (lf 1153030365788028942)) (node (lf 7046766631) (lf 909421) (lf 136348368306254) (lf 140748494700580)) (node (lf 8523341871) (lf 17114783975) (lf 1144013269854748716) (lf 8523341871))) (node (node (lf 1368199) (lf 16443285653) (lf 3211577) (lf 9150666050922397696102)) (node (lf 2214797335) (lf 141302345490641) (lf 9060433925) (lf 999895884231999508)) (node (lf 59927477755949) (lf 8523735119) (lf 131950455947354) (lf 1153035865627951152)) (node (lf 13490495683) (lf 9445854497302812360888) (lf 1117024657037197356) (lf 13490495683))) (node (node (lf 1384581) (lf 119311441649815) (lf 3277145) (lf 1153018271025725452)) (node (lf 14564139161) (lf 134705812644037) (lf 8926117934) (lf 122055857504278)) (node (lf 1482805) (lf 974931) (lf 1080989263955099748) (lf 140753058463804)) (node (lf 1646665) (lf 2089087) (lf 131948912263214) (lf 1646665))) (node (node (lf 9664848006) (lf 12691900407449987383320) (lf 3342697) (lf 1153011674090078222)) (node (lf 3422871587) (lf 135255433986214) (lf 1008905281503756340) (lf 1044923081460006944)) (node (lf 135252279607446) (lf 2040053) (lf 1144046255808168048) (lf 140752388227152)) (node (lf 15638012101) (lf 17249050849) (lf 1080962874132348980) (lf 15638012101)))) (node (node (node (lf 565253) (lf 15101206673) (lf 3277077) (lf 1080990361923141722)) (node (lf 14027202705) (lf 139653010940118) (lf 3473789) (lf 1153040261392826382)) (node (lf 11342766245) (lf 7584194661) (lf 139647037456462) (lf 1153030367398641702)) (node (lf 12349472928) (lf 2023655) (lf 125351037190188) (lf 12349472928))) (node (node (lf 598023) (lf 1098997070428668052) (lf 3350935) (lf 9372063014101892137072)) (node (lf 3825410069) (lf 141302345441441) (lf 8926117932) (lf 81368021696532)) (node (lf 34637904994343) (lf 13577312605488510992464) (lf 139646903238746) (lf 101159230996536)) (node (lf 1876165) (lf 1024123) (lf 1144050653250650156) (lf 1876165))) (node (node (lf 1646737) (lf 122609976533143) (lf 3490139) (lf 6124985643284297842702)) (node (lf 10805747853) (lf 1099005867796758692) (lf 123154362794030) (lf 999907978994302998)) (node (lf 33538661720085) (lf 2007251) (lf 1135032459349426276) (lf 1044953867785797694)) (node (lf 7047028807) (lf 1720444884832075838) (lf 1135030259721961518) (lf 7047028807))) (node (node (lf 3288473615) (lf 14564384921) (lf 3375473) (lf 792711603769704462)) (node (lf 98967322140804) (lf 66528037642343) (lf 1116991672560844852) (lf 999913477223612448)) (node (lf 1405154423310975000) (lf 2007269) (lf 1144050653854679160) (lf 1405154423310975000)) (node (lf 6107553867) (lf 9482770506747171700960) (lf 8855464075059188760628) (lf 6107553867)))) (node (node (node (lf 1613957) (lf 1728707) (lf 3244321) (lf 9150612004428334268512)) (node (lf 1243022086067363844) (lf 1843297) (lf 3383707) (lf 1153049057485979662)) (node (lf 11879653541) (lf 7315693613) (lf 1035945571099918422) (lf 999900284157624368)) (node (lf 4765294659) (lf 13872496543863466164312) (lf 1080987063388209196) (lf 4765294659))) (node (node (lf 79791760605869320014184452) (lf 48934106488855) (lf 3342661) (lf 122055320952846)) (node (lf 5973155865) (lf 1153045214162190496) (lf 125353251864620) (lf 122055723302932)) (node (lf 11142328842871013425166) (lf 141303419117745) (lf 1117015861816655968) (lf 14898675772)) (node (lf 56630687899719) (lf 14020088513050675347548) (lf 1080962874132037678) (lf 56630687899719))) (node (node (lf 7379454317793767374980) (lf 9076798002144061571222) (lf 3375461) (lf 999881590177972238)) (node (lf 4228128783) (lf 108203214782563847118798918) (lf 136348502523950) (lf 122055857766422)) (node (lf 134152768102548) (lf 8389599349) (lf 1117019160485757030) (lf 8560226107782356140102)) (node (lf 7047094345) (lf 17114775774) (lf 1080990361923141678) (lf 7047094345))) (node (node (lf 5435957261) (lf 15101272217) (lf 3424627) (lf 1153018271159943182)) (node (lf 1368103) (lf 108807751456828358694338600) (lf 1144013270325116980) (lf 6789194542823244169252)) (node (lf 1515689) (lf 8121147495) (lf 123151745138732) (lf 1515689)) (node (lf 1605772) (lf 3211529) (lf 9150666023434607001652) (lf 1605772))))) (node (node (node (node (lf 155659) (lf 1712209) (lf 3178765) (lf 1117015860944044110)) (node (lf 10805715087) (lf 1558312547454246994) (lf 3449251) (lf 140747018321934)) (node (lf 2751782949) (lf 9150634525732254580904) (lf 125353386082382) (lf 828752495550857252)) (node (lf 16711622825) (lf 16712130791) (lf 139646432821292) (lf 16711622825))) (node (node (lf 581639) (lf 16443449541) (lf 3522861) (lf 9372063005305799114848)) (node (lf 14429659287) (lf 1585320401323098192) (lf 9060073477) (lf 6494001592850987663380)) (node (lf 33538393350181) (lf 7584210991) (lf 1144031962157006934) (lf 140749300023344)) (node (lf 1613893) (lf 141303956283625) (lf 1144039658134208556) (lf 1613893))) (node (node (lf 1646727) (lf 122610110881991) (lf 3424599) (lf 738667308863750156)) (node (lf 14563877013) (lf 107598678076773038304280644) (lf 138547391594540) (lf 1153012774138593302)) (node (lf 16174686377) (lf 974965) (lf 1144037459715145824) (lf 140751984590908)) (node (lf 963880284776317062) (lf 17181942004) (lf 136347495546926) (lf 963880284776317062))) (node (node (lf 1187981) (lf 66526963769431) (lf 3424615) (lf 999887087736193038)) (node (lf 1843361) (lf 135255501365446) (lf 98964972617780) (lf 1153018272367902752)) (node (lf 12349390998) (lf 7852564533) (lf 1135039056419192944) (lf 140752388145222)) (node (lf 15638012103) (lf 17249067233) (lf 1144052852273938478) (lf 15638012103)))) (node (node (node (lf 106501) (lf 12396644407632502259728) (lf 3326221) (lf 1135043453861691470)) (node (lf 14026940557) (lf 140202833862871) (lf 3391869) (lf 999913476015652878)) (node (lf 3825606697) (lf 893003) (lf 136348502523982) (lf 122056797044772)) (node (lf 12416589985) (lf 17114783959) (lf 125351037091884) (lf 12416589985))) (node (node (lf 1630343) (lf 134154915823812) (lf 3277113) (lf 9298240003512342544486)) (node (lf 3825410071) (lf 141302345490593) (lf 136348502523909) (lf 1153018271562596372)) (node (lf 33538124849165) (lf 8523735087) (lf 136348368306266) (lf 1153040263674527792)) (node (lf 1614019) (lf 9445854497302812229816) (lf 1135039055815114796) (lf 1614019))) (node (node (lf 1646725) (lf 135804250415255) (lf 3359067) (lf 999900281741705228)) (node (lf 1319061) (lf 128108474179749) (lf 9060335662) (lf 140747555176470)) (node (lf 33538930286629) (lf 811091) (lf 1117018060839911524) (lf 122059078811710)) (node (lf 4899528773) (lf 1720444884832141422) (lf 136347495645230) (lf 4899528773))) (node (node (lf 1171590) (lf 15101272279) (lf 3391851) (lf 999890386271125518)) (node (lf 29140078370853) (lf 1908841) (lf 1026919680013271092) (lf 140748226281504)) (node (lf 16510140566) (lf 16980549861) (lf 1135043454465704056) (lf 140752388292696)) (node (lf 14564335817) (lf 17249018097) (lf 1116991671688183860) (lf 14564335817)))) (node (node (node (lf 1155205) (lf 1080987069898621072) (lf 3293461) (lf 1117024657037197402)) (node (lf 1543675923) (lf 17047486687) (lf 3506557) (lf 122055320895502)) (node (lf 11879653543) (lf 8389533805) (lf 117656804606038) (lf 8560226090190170095654)) (node (lf 17181376688) (lf 2023639) (lf 131948912263212) (lf 17181376688))) (node (node (lf 335889) (lf 134154513055892) (lf 3547567) (lf 9372081028500401651824)) (node (lf 5972893717) (lf 1013431976446263456) (lf 9060335660) (lf 972858889278554132)) (node (lf 26941189316623) (lf 13577312605488510992432) (lf 139647037456474) (lf 122058139205688)) (node (lf 1630279) (lf 1040507) (lf 98962086723630) (lf 1630279))) (node (node (lf 1384601) (lf 135804116066455) (lf 3318163) (lf 6493920524759159963662)) (node (lf 10738630796) (lf 134155788124324) (lf 125353386082350) (lf 999913476552523798)) (node (lf 101716973625493) (lf 2023635) (lf 1144039658604183652) (lf 14898921534)) (node (lf 5436416069) (lf 141304358953183) (lf 1144037459110920238) (lf 5436416069))) (node (node (lf 5435957263) (lf 136903762043081) (lf 3441009) (lf 7674638246268285353998)) (node (lf 125355601207428) (lf 62129454243881) (lf 1116991671687872519) (lf 8560262115688654241824)) (node (lf 1405189058262794264) (lf 16443547829) (lf 1144052852743716988) (lf 1405189058262794264)) (node (lf 14027366541) (lf 3416479) (lf 9150611980239078457396) (lf 14027366541)))) (node (node (node (lf 1105927) (lf 14430134467) (lf 3227941) (lf 8855473106447699329120)) (node (lf 1253525) (lf 53332555800657) (lf 3408255) (lf 675621311992741908)) (node (lf 12416524453) (lf 8389500973) (lf 1080981567239487574) (lf 1153022671488221232)) (node (lf 13356277955) (lf 13872496543863466164280) (lf 1117015860944044076) (lf 13356277955))) (node (node (lf 1106053) (lf 47834326425623) (lf 3440975) (lf 1152999579327774732)) (node (lf 10268893333) (lf 827491) (lf 125353386082348) (lf 7969714098252183502870)) (node (lf 11142328850567662002190) (lf 140753663492304) (lf 1117015861950873696) (lf 17180377148)) (node (lf 56630687948871) (lf 14020088513050675347516) (lf 1116991671687872558) (lf 56630687948871))) (node (node (lf 1006739467) (lf 9076770979996205891734) (lf 3424613) (lf 1153003977508569102)) (node (lf 4228046863) (lf 108203214782563847118798886) (lf 138547391594542) (lf 140752387751958)) (node (lf 134152566636692) (lf 8121131109) (lf 1135033558995271782) (lf 999917877820325958)) (node (lf 7047159881) (lf 141304359002337) (lf 1117024657037197358) (lf 7047159881))) (node (node (lf 3288604689) (lf 16711885001) (lf 3252619) (lf 1153022669206519822)) (node (lf 10847144904496058220550) (lf 136905372803303) (lf 1144013270459334708) (lf 792723698397610020)) (node (lf 1515673) (lf 8121147479) (lf 125351036829740) (lf 1515673)) (node (lf 13960249484) (lf 3227913) (lf 9372026952319524274228) (lf 13960249484))))))
set_option maxRecDepth 524288 in
private def p12416 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1e4a3e8c1af03491e563e884a0892706d42498231046e07cc10d8282858f0be4163461f814608da178c2f1058d0ea63ca8334830b061430f43a587520e940b082e88897025c04d441982ea105e21884168077073c0ce8099083206a201cc00100c500de01d8039006e10d6225826a881f06a421a840e8fc70c243f0c05705051f7e02882828fbb023c10b4419886a10623edc0cb0505014e02d8053042d1f66110822706b11f5e04b809887470e8c18583070726084c141441f883e102c03247d582c60d623e7c7cf0131071e12a81c6810b021403647d386f2028c0ae815f023e03da3cec01d0f391f4621e839e8dc701d403986e288f7020403b866281e7078423d40eb81d603ca043c08700d91f3e2068414868f0dec1db4285869a0c44142430d87aa0edc186834707790d9e078836705911f360c683b68f83063419783d4874f0e9c17343c587c21f041e247cb82f61f1a3e4c39107b11f1e0518786840b07d4198820483570b0c0d5437786ee0b4a1e1c365063e0f0a3bec31f07790a1e3be82868787062c1e147c586f2028c11a47c380d20cc409f47c186a60f62187c77d050a0c3c18883bd0f160f3a3dfc78b077d1ef60cf81c68eab0e3417682e702360c2a37cc21b045d1bde0d4843500791206239839d087710ec24046f38df21bcc11e86c48907039c15e43af86da09fc1d7446587ee120a228c1f50432114423244238846100a36cc6f70db2036c3aa410b8226042c23647b3836a086c1378375045d1ea614687728117022c0364247848e0a0a3d1c66b01b6197a3cfc1f5050912761ba8493836a0b4a243c1b5090b0dd416b443f887e0906223824088ff0224036447b833e072223cc00f0f5111ce1c2879e88db0b043d944638582124a1e9c3b90f450b1e15f82c685bb0b0416e40f3802603ca0d4c015035106ae00a81aa80c7003c0314065801e019204dc011013501ae010806a81ff009407f409d8022027204cc01101310ede1db83d285bf0b0416f443b893a118a21cc473087510862398420881b11cc206443788fe10e2213c437084d0c4e23d831288af11ec23c443d890e121221ac4350879111621a846c885710d4222442388ae10aa202c457084500f6202803c8807100c01e43fd87fa00f2248c49f08a31244228828a8c2b0edc30a43bd876a0ef21e1c3b507850f061da83c085130ee4144428b87720a2a142c3b905090b2615f82c88f1300ac3c447bb865a1e5a081c02d0205072601781c8838f00bc0e341cb805e072a07bc01b01ed01be014806e815300ac054406d805201b207ac01b01e903e600d80f881f7006c07d45a9876a16a2324c12b024e19223dcc1c903460d623dbc3590f6b087c00647b386520b7a3d8c31d01e204c21d9c02f04b50e261c4836d04e60eba1d8c3b106a60eca3a8c1e503d606923a7c6850ea208043a7445d8bf61172217c0b5085d1ebe1b1831b077f0ed41df442588f610922eec70d0d76054c39c4441802e007410981fe85ff11ec220403f83020e2c026803f0bba0bfc08181688f5b06040cc45dd86da17723d4c03d0f5201923d5c18102d117760c0838b0759119e2338487087d118623d846089270ca416e43ff88fe0ffc01e445f88be121c249448b851a1772209c48b08251ea620483fc8897112c23f847d883a03821a8c48708fa0d42244c47f0895104624484108813122c204444d84da100601e84010899110e225847f0885107e23f841e8f4f033402e42398292051c02e423184620d5411c47a5871a0f62223c487088d11a623d84688f47086414242e185820b823d0c38106520f3a3cfc1bf05b90a1e23782868f3b07b402e448f880200f2218c45708610fee19183fa88e30c8c1e7431388e20c4a1fbc3f7091d113e0da81f887f70ee42378287089e0f3c1fd8347091a0ef23ccc49d089d0a1e1dc8289050e0c443cc43d5876e0f5230ac32d07a9126e034868488df0ed424d849f07f60fdc246845105120a1c187834b0779098610e800c84b709841ab825a87a30edc1c0832907a1115623783ce87f30fe422a45dd876e18541de848d07f6113c24d85dc8c2b07d419683b7068e0d2c1e7861505091e6e24884508c2b185422847918f2212823ccc34d079d1e5e1c183ce8f2b17ec23a4793876e0f423c5c78b09351e46243846685c306fc17043cf876e0f3a3c7c37107891e36227878b893a1232214c47b085110be0bb803d085e10062398400822b006c08a80f88f130e5c054478786f205723c2c1e103c607e23c1c10f02e91dee0f182168c5f0e341ac462d831e064c3934211842201720c4c1870312017222cc459054d18561fb849e85970afc1b3831d059518261cb83588bbb0edc19681f5079e0d3414244598bf611620c2c6090c5a18c40c2862f078f0da41f483c6830b1dec0c245a986ca0c7c30a4185876e17742d4832f07aa126c1fd848d030918560c583be830b18540c2477b831a1772304c6090ef51e061a9816a859703c416546098c12185614686148c1318c41bd83b70f0212341fd849b0c111e061ae8631076e0ef418f85a88eff07b4184477d876e113c22883fb07ee123424f83bd061a0f3a3bdc7770c5d1de63bb83f488df0c4c24f849108dd17ee24e849a830b0c7c1de835b06ca0d742fd862d030a028c0ae477786e20f2a304c3cf065a18223bac39107b9) (ReplayFast.packedGroup 6 0x14fe1f387c884c70a3c131453d831a177a202c7cb0bf90eae30a860a84c70f9c131437387a21e44202415d870a05720d8c7a5020505ee18b83be82b70de40ad413d82f6189c1e286250a7e14f4006853f0a7a09840d7813d046e028c0d8413d86f20dd409e42e1836608da0d8c1b1027905ee29f853d001a05ec13083750366187c23d417b82f60b84312413d8c3a04f42cf85f301f6062c078870885c3174c2cf84770fa617ca0bdc3cd0a7e14f400683730be6053414b817b06de06c20bdc14d027a167c30e80fb0e1d057619582e0827b14fc29e813d0be60de42e9818d0c4e0e440bd86e30756108c0ae413d901e04f430346218fd21d5416681a4827b2044312859f031601bc2e9833100d20e443d587c90c42050c2d48495085204f407e8169032219d2408c3c5101f189c0c685d28ef7023c3bd480d87e61f92405c32307a920260f781148f2b0dec3ca87be8b970c9419385ca900f0d94144409f813e08c2402c23b0535200e042868290030dd40da81ff0fe60842161c1f105851ffe34d80d90dbd1ff61bd83ce8e1f03c438747b7863a1eda3fdc3830f250d9e18e83668fd30e3417344838426120a0d1c3230669026e04d84a1087a068c14f835f0fd10b261af82c88ff307ac11b47f785ea106a3c9c32d0f250c0619783008fcb084c15e45c981ce066a180c32d0b91070e180839303860b9a15dc21305751f8e0a187c288070bd4201420580d20812164c2f905910bb624982ec8fbf01440a547d785ea0b723dfc37b08e11ef619187968c5307d43144241848212821d2c32f07491ee619683ce8f6f0bcc1b347b18122045c0a547ab87220b6a1cdc7470e9a0e6c39c47a7871e0d623c5c01b0032057a16bc01d00360b5a160c2c1065607d41894783872a05a2371c3970f6d18a619883128aa300b401782ec89330c8424c44f785ea0df41cf41b1836211ea228c451083513c60fa828a89330bd419b442b864e0cda01ec03d0856083a240c2f90901124e01781c50019046608c810289030bd431442df86fa0c8417a82df08760e7a23dc2d70fe603d2164c46108ae0b2409383368423085410844778b521e2c3e0447388ee0cda236c18b028616a43d88427884e1262231c7bf0f25000e059800281ff043407f4449870a1202222c37509250e8e0f583a2874b0dec1d24437865a1f92219c1f30fc510c61f683c882b705ec0ad41c9820e072212bc0cb04ad108e05f80a881d7041c07542c7862a0b1a20dc32b08e5071e0f181c6823b047407b407780ee1b8a207c08308f5042e1c0810a880b0e0423644038702118a018c38b0f550086010803088030fac3c743db872a0bb21ecc1230f4d08b61ba82d4844b0894116835886ef03d41bb80f6835300b40064005802a10dc1ff800503510ebe1c783d8875b01543ef437386e60f2a178c31505e10eae0bd816a875306040b543a586ba1fb21c4c0ab0fad0b963c481e706b10b8e12a80a885b70f941ec42d380be01c403142c583ca0172161c12500b90ace20d80e084c70e441ed425783de0acc141415982b20d6204cc0b502a21e0c005c4170139001e0058007081e018a001c01101c2106c20e841307fe000c04c4253818a02a2128c21b04c508d60628249015105d6201843102e903fe01281d505b6100c20280fe83cf094405441e1843609cc1b68234839707843de41c982aa03aa0d1c31507510516211814482cb045c0814115812a085a079c36f0795026e191837b0f2500c601180310cbd00d6200826a8063009c012868d0ce603cc17182e5034600c41d583a5075900c60128673004e1a3407982e503460b8c04d80310d2a1f64169403181360b0c012867302c219fc013868d01e60b8c34e82d9006200d4019839b05fa111421981768137026c012867302c219fc013868d01e60b8c34e81150cda059434a839b09ee053c3414165804a19cc04d81150cda009c34680f305ca068c171869d06b21f6411181648347009c34680250ce603cc171869d05ca026c1ba8161022a19fc33681cb0d2a1f6411581658d12094c32d40f38136009433980270d1a00ac0b281610cfe03cc12681c907121a541ba811504ae19b40e5869c81e719fc0128673004e1a34079868903ce0db41ba81150cda095c34e81cb058a1a54278822b0345095e08d844883cf009c34680f30cfe1ee402d81e503ce0ebc34a80f50d3a1a2433682d504ad11260f3830683970dd41b6825707361a2427b822d0347054c32d409b804e1a341bc81c906f2009433980270d1a026c05480c3018a068c33f869505c60e6c34e409b86f205340018031015202840e5865b0892104c04d41cb806200d406080c50cd61a540e5826c84af0e6c162855084a7054c16284f08393094c12b8358834701640e481a302ca0d620e5c0250ce6009c34682a50d261a6c0f181c704aa072c0d182e506b11fd61ca816a8fe70b5c09082d2858f0d7c16343a7870e0e9c1ac47f1812602540cd47ef83320cf40ca47ed8f7e0f3a187c28d061d11ce16084728f1b030405443bd877a1e343cf4465877a11941ce428983ea0c5c14683bd091a1e641444481864a0b0417a848088fb0ffc23e47eb87160d623f4c2f907391f9e250843d073911de1cf843d08ed1f960df87bb09460bfc10143c1851a1e7c1fc8497078105060a0833687530c8c1bd82f90752)) (q (ReplayFast.packedGroup 6 0xa2e1468594821f043c23e4263851607d42c74203872e086c1ac82630b4e0c341aa84bf0602128c17f8595001a06942c781b703ea0cb4101820703f10c360d784bf00190c063e0857e84671fe4119427384e609bc09e4285801e01ec2474185830a0edc1ea83f90509061625283b7094a0f541c184a5068e202c186830102be0a741e883cd030a0cb41c3860d0c0a0da41f4c21b06b10c362528497051a0c32180c401094a0c041ea4175817a05d21ecc14308550e1613087ea802f039407180168657106c3c887ba811b02340a541c9839205542108415066d0c0e1c281bf065607d410c843f0405005e00b8302858b005c16243cb802e2002176c01705d90f1e00b84928423005c10841a9802e06a21e1c01707b10dfe00b87b48473005c11c4261802e0982006c0170019017600b805c86f302c42a843718a66149428984510abd0dbe32981290e190dae3d180df01ba1b12164c31d05910b5e01382d6866f02ac22543258646172a16ec18d093500fe1dc86288003001420580630002002401f42d78102110a163c6fb0eb2037434d42c38f7e11741634189812e02ac01d415b86a60d5412f40f1872e097a04dc29702b6062404d80f10a090a8e36a82010dad08de06e80db0cb903c601780290e9e063426a409b813600b401580f1005200ac2818513051a1a5c36e80df0ead026e1f583e9046e0a8c079850f06f6142c02280470a0e0c2c04d82f90ee10a8e0c684ce846f00b401580f181e208dc0f0819302cd08de014802b05461a3c06c86d683c300bc01486f50cce08043784189852e151c29b851501e20a343bb857882b70a5c017802902b60f0c3b98503051a0f24289415b852e00bc01483c30a0903c601780290795030e06181e70fa9013e00b8188809b005c161404b872e0a5c12c404986fe0c940df82f505ba119c101403f802a075c37b401786f2005a00ec66302761b8200dc6570d4e04ec3554017802e012402785ab046d00661c88168802f005c00c87ab09f900663d580170996005c00c8577031612142ab80f10032005c2bb801b08821514385828d0a6900661e483e106de005c2ab83c907d215cc1f5856b05f2138c026804f06160de427e84cb0092006c026814301e2052c3814017803a012c00b83c70989005e0ad81e106f2005c00c801d009600fc0a180f102be0fa425c401989e6050c259401783c200741bc804b009201340a580170036006427a84b307d208b6382836b0c99006602481e1009a052c025801d0032006c11684c507d21c1435781550e4508b60ad81e1003a0de4025803f009201340a5801b01e208b201fc049009a052c1b7801b0a9612f42a784ef02860fa4382803f0e45012e00e8399009500fe00c8017025e0554320401d86f200fc27c82d7003a07841e680490036013419b814b0e0a16ac1fa433780920784026814b05ae007400c801b0d461bfc0a881810df90b5e01f81e10ace0b5c0ad401d807e07842b3815b05ae007401f8017066e1934263836b825e1c8a19bc1e1009201340a5401d807e07842b3815b003a0b5e0a184c6803b00fc0ad82d70ade0dec00e836b08e900761b8803f03c2159c0ad832f066e00742974371807e07842b38319098d007619b82ef00390b5e01f81e10ace056c19783f1096a11d41b882d70aa912d60ad85fb0f810dc618a85410672082c28841e1896a00fc1bc84f903c20dc407884850aa90dc60ad837100360634384437186e207840ad81270256005c00d818d0c8d12d61b881e1002e0fac25a84bb0252194a25dc1e106e20fac25cc4b500361c3225ac017003619221b8c40102b600fc0c6832f07aa128c21487c30a2108b60c6870083c300fc20084c682b700fc3bb84de803b006c00e822c807f16ac01f833306e100fe01f81e1096a121422085ad02b5078601f84c282b712e424584ba807f0de401f81e109b2056c0af848d06f60dae2fd87cc83c3078422085a9091a17ec28683ab06f616a424685fb0f9a13320f0c31f09ce1104276848b09d500fe00c801d007e13640ad81e1065e123428f85fb0f2d056e00d85a902b613ca01fc3ef007d0b5e1b582d68ba70c8c19b45ab8032005c2d5452f8aaa0be42b3450d809615bc00d84870a9e0c6c09e850d091614ba1b8c04f009208de00b801d0ba5012e0258019002e00740278371079208c411b81ff04360ac414144858036007424245df86a60d5c11b45d3842e07fa2d6c31b063e12f22d5c0e701ad0dbe1b782d686f30de43c54565822e059a111c2230ac708ac1ac444383a2123a159c1d5091d09ae04e84130565083e0ed820f088609aa2a8c23d006914f6015802f04bd031e063848983de0a0a075c12f01d511de31585ff01e216c20b2c16502d110ce0f78216880b050c2d5430584360dd4304430386060c1402e43cb8ed61a5c100876487871db43b382010d350f061bd87e707570cb43fe438d871a15421bbc23d0dbd0b1601782c482bf057c30b4183818602a20afc15f06e20f2c0afc5ad02be17f431985df080a0a341e1849503160c7c30583b907820d3c314415f880a18cc14e85650ac60eac006837901461f1c3e9826102be060c0d983590c5e0ddc3e2838f08650eae202828d0c6a14f423783aa880b10142e985df0eee18cc23b85ac84db122413645d3827a14fc31a41238246052a2cfc18b0fd9) (q (ReplayFast.packedGroup 6 0x34c32d800f082a07dc16b8692806b0274344802d0ce6041c009802b0cbe02b4017868d004218fc063812f0392196c02f82290d321a5411e82a1006902760168673020e00ac32f80ad005e1a3401081cf013a18fc063812f08f1027603e80d30cb501f6015865f005e0624346406b805e1a34015865f00d6196c03e80c7069607dc0c4868880fb0534015865f00d6196c19b84150872104c00880ad005e1a34016867300420acc34e807d0cda02741fe8109000e02fc344819d0356011407b40bf859e047204ec02f0d1a010c02281cf03a2074c34486930d2a0b3c1d187d880fb0534015865f00d6196c19b841508420044056802f0d1a00b43398021020e03ac16b848f0c7e1a4c0e781f70d1101ae0a680230cfe00b433981570cda01ac069863f025e107c075406b81a6031a02fc1cf03a61a24114869480a303d43364023805600b40b88166801f055419b4007801e1b9c028800f0dce008c00786e7010e19f406786af001e1b9c00386c9015600da028c0070d92025c028400780be1cb404980cf0d5e030406880870c9a19f4038806b039a07bc0f481e30e5e1ca439580b7000d01ae391802b00ba0f64082809d0e3d017e02f80bf0e3d017e043867d0182034432682d3080e104402f807d02c201ac31640bf82e2065a035c711027601ac39982e303ad02ce20e817304d9014606786ae806f1f3c169402381a21932007c14b0e6602fc397800f054a08aa007c0bf0e5e014411d82550e56003c3578011006e074c01380b3004611f201bc07900e61934042867c804702fc028823b006e1cba007c0270166034c3268731001e01e41508037004508ae396808b0cfa037439340518152014439380dd00da19f205fc2350e6502ce05d80b9015a02cc397871f0d921abc2118163045609141ac402383a6008c01a80bf0d910976053839704ea0972151c2a30cb909063e5858a82630c7c1208427026109e601583b2841b01bc3404209841a0824226427787de09dc13c8400877f06440c7834e84830c7c1df415987061e5c10c8240807b005401e403b8b52117c0ac401d8076007220dc35d08c90ffe1ff837d06421f5a0d4c1c50351008e0e98022883301040238216878702540f783c286f30aa41bc40bd817202bc05e86be823304640b5431382ce1fd4081429f8e921d1c14f874482df05f41c8816e836307740ed831282df06c40b7416d872e05b2159c10d0565103e2cc81430b9d04fe197813e816b02f405a86b685ab02d4057869e829f0b54352814f0d61100611c8196870b09ec15b42f1834e0bc21b6c36d070904ce18c814302650ffe21d84f685c306d41ba847a823304640b7415985f20d9a07cc2e102b203e20a2c011001e190a02cc0590801046e0f6811a826b04d4084814485170a2c06983fe88171a1436880d90dd50a2e145823082830d7c17c83230f7e1e54251817108ae05040ca43a987160ea2200c051042d045619e811487ff00341fdc1af03f90fe60ea875a87bb07a40f181a4871f0c7c1c743d982fe05f402e43d186c61fb21dec1f509221e4a1dbc66701be1b02180c3010d5204dc32c43938cbe04dc36342b583d60ad21c7c31b04050e1e18b83fa86f31ffc37d400180fa0002160c3b90581095e18c83d8843b05f42b2407f843a095a00ac07f002903261ba80c885db0e4c17642fd83ba0bf2040c08100e61a3a1b7c011085d0dae18a831904050b863c380f8856b07bc0ff4151846a0d3a0a5c6c901b61c9a063c07300f218fa031c0c7029500e6031803882730a2c127405b80b61f8201dc13502721982003c0070075015e02b819302a1095e1ba82e082a3095c0a8838f02d5095e1f18057056a1f6c0f5825702a20dac06a81fe86d71f6c0f585df02d5091e10585ea82a308d402b82470f1902760a8809c849f003413081a4848f093c1ee42218442050c10182f90b1508862dd82f90b7d05ee1b2817a80af015c1f1877505560f5c12380cd044207bc141821b0ac6035a1a4c43303fd091e1f38333044220240ca422180ae035c0a5c22903fd047e08f80f480ef19a40a586c280af0ccc1f3805700ee07e20f2c1e5048d052e06f86ec81070e440b5407783de1f72031c07f00ed015e1f3822704421e9c03381eb07c60ccc1418057019a052c0ca403980ee00560418348800b001401c8009802a0ffc205806300121bda01cc40b0071002e0a8800a86d300b408b805c869f0dac34386ef01b21b4a1a5c08100e61a4a03bc077081e19da0bcc3c70349002e05a800b02f10d2603a866486630c241c6805c862707443b0406582560192011c02306f10c360ef87628567009c159426b816609aa180c1350272195204ec0b508320272062c1e5049a031414140bf817e08ec05442d582a20554383425f8726097a0ebc67d04021caa000c1d7000108b6116864906dd0a2e0d7800c83670c7c1da81f5066206cc1898453092a1e7c1a5877c83670d3c1a483bc819306cc16a404d8192024c026428980ae1f7a131c02b005a059a08dc02d02360172044c0890335015602a805b0295054e384873502a61ad2101c2890b4e0a2c2ca80e70afe0c042d1837b04061f342c9849f04321e6c131430187e21eb2145c7770b4a0a242d3859b05161654237830085131f2414483e70b350a262ca87c907c216941f185a306ba0f942d082890b1d) (ReplayFast.packedGroup 6 0xfc1c1809b00860204298830f06c60d942a9801301461112022c267007e0e0c00a820700ae0a9c022845b06220cbc3cd83d309a5015e02b82670136010c00a84890082011c10b809b007e0f3400a802f05221dbc3af809d00ed015e133803f0136010c00a8489079a081c146877700ae144c14883030ede02742af409b805e00ac04d839704a1026e04d803f079a0a5a04dc0150552027a035c21b0c110126017802b0ede0ddc3b3404588b20f3a01fc0450a6e011404d80150426145401f82b1055a081c024839901490126017802b04b6149c0fa856d005a15d4024806a813700fc04d83ef00ad026e022803f002a0104023809b0ac2085c04ec02f005a0cec175409b808a15d42a3803f01360fac2bc8015007e0cec022849d0ab2027413282670a4e027e10d83970a790276179831b06fa106c1468536813701143bc803e808b00fc02283e500ad01161f3803f808a00fa040c5310432148a035c3db0ac100fe035803e80ef14ac0df850280d7005402080470f56085a02bc419002900fe28a8029001e01a42724015807e026c00a8045805200ac073834e807f0054015816f04c500f60148069001d005603b8015007e0204022803d07c604f4298850f0f96201c009404582be0f8c04d403f80ee0054035808107760e641fa83d7052600fc29d8057013900fe0218041008a011c1cc83bb07ea0cc41c6809f04ca015c2ad852d093a0df4146803f0a99027e149839907760fd41eb809d843614f2040c015013d01de00a8081013a027c2a18399008601040168029008a011c2b483f5071a0cc42af807705ea1a4438b87530276138204fc3e501350206040809d802a0f8404d40818ae20f8c01e40778416144a01ec09b002b005401e83ed07e615a201ec015010201dc1f8809d0f960fb417a87a1094611a4016802b0a2613ec3fb83610a4a1e540b8816c802b01ac0408077017e00541f8809f062e1e84250843d0946115c23482af05560a7400f8029005602c41ae87f7080613dc17a8499095206f405e810b007a068a058c3f10a61027e3d084a1088e128c234832907020a7400f8219013e07d419581bf0fee10dc17b8159048612bc0588208802b01ac040807707e202fc15782ab018e011404082d900d601dc1f88047017e0ccc18483170f42128421e84a308ae11a415782ab053a00a4015853106ba100c27b82f5093202f40d18015003e00a425685030376043c1008668818f1e842518461053a031c3e5801306ca148c017802b02b6086c3d9822f05e2154a063c7a1062e128421e84a308ae0e04014802b06ba13dc17a8499017a0e740d180150582083a05fc06b00ee0f34402806b055600bc01583f3018e148203bc3f100d602041f98077017e0b641ef828f0ae215a417a837080ef0f9c03582ab005e00ac03b8527018f086c078407780d602041f9857506ba15b417a837d062e0c84258804505b2011c18482af05560a7400f80290056098c0b8819105be0ffc23986d900ee00e408481bd04d211f205fc3ed0af102961f8857481030fcc1f8806b010202fc15580c701b200bc0158561014a149a06cc0c7053600bc015815b04361be412f81a70aba0b0c3d98548818f0e34147851c817f0aac017802b0a42156c052c21b04bd02761f68570810301ac1f3880480d71dd404d8777014a031c04e80bf00d60a74017801f005200ac29384ab0546039c0f082b7070a020405682650a460d741bd83ab094210f41d0839d02260bbc24e851b05f611f205fc777014a027405f83f30eee0294063809d005e15b43e584ff06ca00b4022804701ce0fc415b857504ca11242b082eb05c20c2a063c09d0af2026c0358525017f07d43dd8219092102963bb8533014a09e4137809a814b026c3bb809d076a00bc0168029005614dc25685170f760e0c25082a3014a039c15b81e104ca09ec04080d90a6218f4337868b06ba0f0411f80ff01da0d4204ec513013a141428a83f30a16027c0358500813f1ef424f87cb07ee13a42d484b6813b0a7404d407d862a0502035c26f04f1017e1b0835f0f9617e201fc31b05e6106a01ac06f05b9004e01a803f053a039c009827304a60146037834e802700d401f878f0c020144301801300d6057c19180e70b160c7c2518457057a081c02f833880d7039c14e87e5057609cc14d4051806a1f2201fc5bf0bde04f401a803f0f92180a01fc32f00a201ac01f860080d700d41e4403f87aa0a3423740358b1600d40af85ef07d60fcc1f28601027a180c18f848b0bd500d62f78035007e04f4035860300fa128c028818480fb0ccc01f806b07ea04f430180f30632115c1238323067208840d1406b8b7e17bc01a83c50c0206cc2f5403f87ce00d430185ef07da0e1c30040358bde00fc1468034807f00fc02fc1430b7d00fe09e83e70c0617bc18c80130946115c2e982ef093a17dc15f85bf007e17aa028c18d0b7d00d63bb8600804709f404f40138f8216fa007c683001e19ac068800f0cd6033c31f802d0ce600ac32f80450cb6004c336803501ea00ac32f802d0ce6196c009866d008a03dc32d802b0cbe053419b8415005a19cc009866d004619fc055800f0cd600bc3468021059e1a7408681d5050a063c003403580fa1a22009c12f0391003e022806b00a200ac32f80ad005e1a3401686730026041c04e8689006a)))) (q (q (ReplayFast.packedGroup 6 0x1f6c06580e5003e04141cc8009004a002c35986ad0d42020c0bb842d0812019406886448017039c04d87db0196039400f810507320024012800b0d961c741c48415081a0194068864e80cb01ec032409b83d607bc0fc40978136039c01280970fb5026e06882b4812f0f8c0104083815e02ac359405b8eb21a6c06f86de804b039c04180250196016c1d682c5007d00960c380e50049020e0728271008501e61f9815f00ba16d2033c21500ce07ea030c05d0b060c9c20780610b6a06341ea84a305fe164410281b7007d0186063853f027a0904403859080bb025c02e832702860c6404180bd0f96004c0c5817b092a109422b81330672018410380790019020e041818d0f82128c21487e30185020e0c687cb0026062c1938143063216a41b2846d092a118c09884250852115c1c080ef026604fc12b809b0671017604b85e500ba020c246405d817e16a402e409b85a6027417e409786660062041c5fb0f32171c3dc834d09e2173a029c39105b6006200bc1b1012e005c3b4401981361f243ba800d00a6064414480550106006417281e705c6045c310810280ef0f1c01f40538a7e00343ba839100a61dd40bf80d5013605fc29f800d0eea0e4408c802900ee03c43a8837503ca1d52078c391023200343ba802901e1014e0418019032a030406880e503ce0b8c0d2811b05ce040c029807881e303ac14940d585c600fa031c0210fe2048a00ac0e501ce018c06a80f100420ad400a40f180c6035411483ef0691018e06a806281db0fcc15e40eb838a097a070c1f3019a007a01bc777006d00463bb801080bf1ddc02f40db8eee174206cc7770b81031e3bb85b281871ddc30740bf8eee178a05ec7770c7102ee3bb85d481731ddc2f340b78eee184205ac7770c1902ce3bb85e081631ddc31b40ad8eee1862052c7770b09028e3bb85ae813f1ddc2ec409783ba077c1fc40938126025c32581270c8d025e097812b0e01024e384872102521942048c41702ed0216006802d02f101e60d781fe80e719e406e86e480e309d4138802a806f0fd40004033893a06d422781fd03e21f72017c31d07a1005e0e98016804f086c12e40218042065a012c27f0502007a010c1990013063c0108781043a0244071801f0012033c1194021818202440c7878d0f1205a408b83690f62070c08140118b86179c0c5858680130d5c10d878d02d5001e0a78152800b06d422787f30069000600086cf000e1aec04b80ab000a021c0688683006e194a003c0cf000b000436786e901b61cfa000c74b000a1ce400080c10f1a08d4067823b04aa1d1c05a86bb0e86004401381d301a2194c043868300e2001c049802106de05d4004839b0bba00bc3a04021820a044c00f81f10e99001e3a38745053e028c107400580421a0c00080c30182079c3c68235019e034412a81610e8e1aec3a18713016e074c3298071028a0d4c0c7817d004a001c084800501f20b443a04021810e00063748001046a02943a3400180f2060c058874300f21ba40398739017202cc3a3809f0042072c045808508461d043a28653015a00cc000402181621d0c0598747013e1ba403c80730042108c05640b380f2094a058c23500f2108c3a381d30dd2009c03c8073030602b635d87470dd2004405d847d0e721ba405d80e1016609aa03cc2490e8e09543a186e900e602943a381d30dd202ec11d843480e701e403988030ca502961508748813f076c04f81c70e89028e10080870d05027e0e981d90e86067c3a04025804a063c003822d026a1cfa04ec40908d5026e1f1800e805f0484017408182ce1e240b44077872a00a41ac407586ca0d7402ec7cb0025015e1aa835303820962027c3db060d01261a280490681005e0ed81df0eb9003e00783a90f5a0304018818101ca065c02a8368801f1eb41d481810f1a003c00b83b0801f003c13b404d801e0f0a024c00f0099011e007836c808b003c1454043801e0f62020c00f049d00fe0078138802f003c00b403d801e0f2a01ac00f042100be007879c805b003c1bf402b801e08e2014c00f04c10036007800c803f003c02e4015809e003e0238043007e003c28984e1031a1fec2518429008a15a43f184c8801f010400a8213007e010400a800f09b6142c00f82ad0069007e007850b007a136a007c03f008e0e0c02080e7002a081c014802b06460c5c23884a308ae0ce419a81110092003c03a802d099e129c1bc80470082039c14e802f003e00ac379805708fa06e41864057815a02ec36d402d8052003c0238041002a00bc016802b072604dc38d8715055208f438c4049807e0c5c1918015040e011c1c184710946115c19a804107e2012428782f500ae1422024c041002a0ab401f83170646081c023838308e2128c22b833908d201240a180570982011c0178029037e057409b868a80af005401f83170646081c023838308e2128c22b833505de00bc01682ea809301041f88015007e0c5c1918207008e0e0c23884a308ae0cd417784dd05f2127426b40478082026c01f8015008e0ab4280803509a1011e04d84d1007a1402022c01504260102021c4310083010401583a8808300fc04d80410a460dec3bb852506ba146428b828d050d010601f80450a520f3404d8043002a12241038041008e085c282829103ea012421b809d0a71011602287770ae2) (q (ReplayFast.packedGroup 5 0x88c06b400180220002015c3330055009e0138000806b0ccc091403386860002017c333051100a6199805480470ccc3bf401987e60002008c0270069002e023800d005200440d78023001601fc069803c8017011c01480190002002c0198325005e00dc05c807d013d00de1b5803700fa161c01d85c2806f16ec2ed820306f6167a014c00b008e0114013819b07e6065400681af019a00a400687510506010404280c504960462005c04701ce0044067800d001606bc118400b806e002c03582270f02093402040378012064c024403587e61722008c01100320a5a008c019006a1f2c0088036806b000401987bf093e0fdc3e580350af6036c2d485b6806b00643bc8001064600d43e587a9017e0364052837b0f7e0d8401084a3094200dc0b8811f059210f41cf800d013e0bbc0644035800202ec09e85d70afa0c5c03a87cb06f60c8c2cf85b8806701742c1401b8602006a017c35d00bd005610f80ea800b06a405440018f96001400c802f0066000423b80fb0e150006019802f0032012c24a8461009a0054146862300b200142d8800107e2057c3e985ff05961edc1b381a70c620bbc011839505d207e408080348067006401780150f9617fc0c585b0805f00543e5804702be0dec01f85bd0b02062c019802e807f0054026804700ea057c1bd8287051a018c0c687c1074a128c17f800d0f960134002803f00d206bc03380fb036e1e140fe82050086034c00385e880d300542f8818b0b39012e00a87af00b100be00a831f0fda00bc1b2804a80c70054002838e80b30014315404d8f9600542f685970316006430d804d091a17ec3e085cc809b00543d780050c25012e00285f480670cb42e24005890e127409080f5090e127409081b5000a08c40f9844f03fa023c00f827d00b100161ba80a1000a00ca015c77902a20b1a00ac015005601ac1aa800d035e1f440fc877b03f9005602583e701620fc40af837b015a0ee40268015094610a405180b3065e02d403781f500d21f0c31d8455025a0832026c04b07ce02c40c680b2809700ac13780e7057a018c2e4402b8166006405880b7070606340568219077a02d2013c04b00e201340468297001a0704013802a80e3013403880091019012e026808d00e2012c19e8483009a086c0388009011a012c3f7829704b6058c12c408d87ca0eba025c009009a01c4076821b009501360228147009a094c189404d828e05240c880e1009a0cfa041c333011901ee199877880cb0454010401590160d1c0af400b81ce025c14c80e70196026c3ed802501ca007c0828399002a094c00586b90e6e1b3416a80910711002e07380150136) (ReplayFast.packedGroup 4 0xe2c0c08019002e029c0168005074d0006008800100a601bc0058297006d002e00e800d033e002a00ec01100320004016800d034a031402240198076060c00e400b80de002c00680110002014c0d0801900420d4c01180270066065409282cd03da058402740238056096401d4021802201ac3ea803b003b009c0ca4019801a0684008800107ba07dc00c87d500ca065200cc353044a035a008c00d01a20fea005c0010079000e029829700420094072808700b6058c021878d07d2015c006400181ce0004008800300a6006415b82b901160fc401b803b0f9601ac1cb802d002e0d6c12c8171032206dc039806107fe002c0c6840480330064001801b80de00da00cc26f04a5004600880030032064c03780370306058417640198006006403680e90111006607382c68023039c3c1802100320654014802f000604041b483950106025400882b6800700fc03b803f072e039c001801782ca0652001c03505560ab401f800d002a029c171802d034a00641f8817d0046005c03780e70f96064401c8161072e0894035829d00a6002c1ba818d0036007403c80dd0006120433881090cf500561cb8015023100fe029829a8077060c054802f032900d600080e70b9211fc010803b012a00d201ec053052d00ee0a882bc806f102c11b83b68023))) (q (ReplayFast.packedGroup 2 0xc4a002c047000a03043c680078f96033c068800900020394006830501f6024c101800704e206b411840078f9600040298043003e0204003810101fa004c2c6858905e60dca002c00d000a06bc0fc400580320e5c00280d7044a07f2002c02d001a0f741cb808f00ee010c00b40018022000400783a90062) (q (ReplayFast.packedGroup 1 0xa6a000c00507520004029800300f6009c00580cf01c6001c0c982950e7a1af439280990e75002e0298005052e006a001c00500060142004c167022e) (ReplayFast.packedGroup 0 0x2800108fe0efc0044001800a0004073800d00a6066c00d82ab002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12416 : (runProg 6 (evenMask 217) (s12416,get4 s12416 0) p12416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h47 h64 h78 h91 h93 h94 h96 h102 h103 h106
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u93 (R u91 Z1580 91) 93) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u106 (R u102 (R u78 Z2392 78) 102) 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u93 Z3149 93) 117) 121)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u85 := (R (R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95) u125 125)
  have u77 := (R (R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95) u125 125)
  have u118 := (R u117 (R u85 Z2741 85) 117)
  have u119 := (R u117 (R u85 Z2745 85) 117)
  have u113 := (R u117 (R u85 Z2748 85) 117)
  have u101 := (R u117 (R u85 Z2751 85) 117)
  have u69 := (R u85 (R u77 (R u65 Z218 65) 77) 85)
  have u13 := (R u77 Z599 77)
  have u73 := (R u93 (R u78 (R u77 Z631 77) 78) 93)
  have u109 := (R u93 (R u78 (R u77 Z635 77) 78) 93)
  have u21 := (R u85 Z1023 85)
  have u86 := (R u117 (R u93 (R u85 Z1058 85) 93) 117)
  have u87 := (R u117 (R u93 (R u85 Z1064 85) 93) 117)
  have u81 := (R u117 (R u93 (R u85 Z1067 85) 93) 117)
  have good : Claims4 f s12416 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1984,Z3355,Z5415⟩,⟨(R u4 Z352 4),(R u106 Z2284 106),Z3858,(R (R Z6992 u94 94) u95 95)⟩,⟨(R u91 Z952 91),Z2698,(R Z4520 u103 103),(R Z7503 u95 95)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R u57 Z3010 57),(R (R Z5069 u86 86) u87 87),(R u96 (R u91 Z1427 91) 96)⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),(R u106 Z2164 106),Z3493,Z5847⟩,⟨(R u106 Z482 106),Z2467,Z3883,(R Z7050 u47 47)⟩,⟨(R u68 Z1012 68),(R u53 Z2807 53),Z4608,(R (R Z7643 u94 94) u95 95)⟩,⟨(R u65 Z1694 65),(R Z3075 u64 64),(R Z5179 u86 86),(R u65 Z1694 65)⟩⟩,⟨⟨(R u68 Z160 68),(R Z2210 u47 47),Z3684,Z6736⟩,⟨(R u68 Z577 68),(R u57 (R u53 Z2518 53) 57),(R Z4172 u86 86),(R Z7199 u47 47)⟩,⟨Z1182,(R (R Z2907 u118 118) u119 119),Z4666,(R (R Z7747 u64 64) u94 94)⟩,⟨Z1793,(R Z3182 u64 64),(R Z5206 u87 87),Z1793⟩⟩,⟨⟨Z228,Z2240,Z3780,Z6933⟩,⟨(R (R Z784 u14 14) u32 32),Z2639,(R Z4248 u87 87),Z7411⟩,⟨(R u91 Z1375 91),(R u57 Z2950 57),Z4708,Z7825⟩,⟨(R u68 Z1848 68),(R u96 Z3294 96),(R Z5308 u87 87),(R u68 Z1848 68)⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),Z2036,Z3373,(R Z5743 u103 103)⟩,⟨(R u68 Z366 68),(R (R Z2319 u13 13) u47 47),Z3866,(R Z7015 u64 64)⟩,⟨(R u4 Z976 4),Z2717,(R Z4536 u103 103),(R (R Z7522 u94 94) u95 95)⟩,⟨(R u96 Z1439 96),(R u121 Z3028 121),(R Z5083 u86 86),(R u96 Z1439 96)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R u106 Z2177 106),Z3540,Z5856⟩,⟨(R (R Z541 u73 73) u79 79),Z2485,(R Z3930 u103 103),(R Z7098 u95 95)⟩,⟨Z1088,(R u53 Z2817 53),(R Z4624 u109 109),(R Z7666 u64 64)⟩,⟨(R (R Z1734 u38 38) u42 42),Z3098,(R Z5183 u86 86),(R (R Z1734 u38 38) u42 42)⟩⟩,⟨⟨(R u68 Z164 68),Z2222,Z3726,(R Z6805 u64 64)⟩,⟨(R u68 Z589 68),Z2582,(R Z4184 u86 86),(R Z7237 u64 64)⟩,⟨(R u96 Z1228 96),(R u57 Z2916 57),Z4676,(R (R (R Z7765 u64 64) u94 94) u110 110)⟩,⟨Z1815,(R (R (R (R Z3208 u94 94) u110 110) u118 118) u125 125),(R (R Z5266 u87 87) u103 103),Z1815⟩⟩,⟨⟨(R u15 Z301 15),Z2252,Z3789,Z6944⟩,⟨(R u96 Z804 96),(R (R Z2661 u113 113) u119 119),(R Z4272 u103 103),(R (R Z7452 u64 64) u94 94)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u95 95),(R u121 Z2973 121),Z4716,Z7835⟩,⟨(R u68 Z1857 68),(R u96 Z3303 96),(R Z5369 u103 103),(R u68 Z1857 68)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u102 Z2067 102),Z3382,Z5812⟩,⟨(R u68 Z377 68),(R (R Z2448 u103 103) u109 109),Z3875,Z7025⟩,⟨(R u4 Z989 4),(R u53 Z2728 53),(R Z4546 u103 103),(R Z7577 u64 64)⟩,⟨(R u96 Z1650 96),(R u121 (R u91 Z3038 91) 121),(R (R Z5145 u86 86) u103 103),(R u96 Z1650 96)⟩⟩,⟨⟨(R u4 Z145 4),(R (R u106 Z2184 106) u110 110),Z3586,Z5865⟩,⟨(R u4 Z555 4),Z2497,Z3970,(R Z7119 u95 95)⟩,⟨(R Z1098 u21 21),(R u53 Z2822 53),(R Z4640 u109 109),(R (R Z7684 u64 64) u110 110)⟩,⟨(R u102 Z1744 102),Z3103,(R Z5189 u86 86),(R u102 Z1744 102)⟩⟩,⟨⟨(R u68 Z168 68),Z2228,Z3735,(R (R Z6839 u94 94) u95 95)⟩,⟨(R u78 (R u77 Z680 77) 78),Z2606,(R Z4220 u87 87),(R (R Z7262 u47 47) u95 95)⟩,⟨Z1300,(R u57 Z2929 57),Z4683,(R (R Z7784 u47 47) u95 95)⟩,⟨(R u4 Z1825 4),(R Z3233 u64 64),(R (R Z5290 u87 87) u109 109),(R u4 Z1825 4)⟩⟩,⟨⟨(R u4 Z335 4),(R u106 Z2270 106),Z3806,Z6969⟩,⟨Z882,Z2667,Z4291,(R Z7471 u47 47)⟩,⟨Z1394,(R u121 (R u106 Z2978 106) 121),Z4724,(R (R Z7849 u47 47) u110 110)⟩,⟨(R u68 Z1863 68),(R u96 Z3309 96),Z5399,(R u68 Z1863 68)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u57 Z2095 57),Z3420,(R Z5833 u109 109)⟩,⟨(R (R Z462 u14 14) u42 42),(R (R Z2452 u79 79) u103 103),Z3879,(R (R Z7033 u64 64) u110 110)⟩,⟨(R u68 Z1004 68),(R u53 Z2757 53),Z4596,(R Z7626 u64 64)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z3052,(R (R Z5169 u86 86) u109 109),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩⟩,⟨⟨(R u4 Z155 4),(R (R u106 Z2188 106) u110 110),Z3635,Z5872⟩,⟨(R u4 Z563 4),(R Z2503 u110 110),(R (R Z4158 u86 86) u109 109),(R (R Z7134 u47 47) u94 94)⟩,⟨Z1137,(R Z2883 u64 64),Z4656,(R (R Z7696 u64 64) u94 94)⟩,⟨Z1770,(R u57 (R u53 Z3122 53) 57),(R Z5201 u87 87),Z1770⟩⟩,⟨⟨(R u68 Z172 68),Z2236,Z3758,(R Z6892 u95 95)⟩,⟨(R u15 Z710 15),Z2613,(R Z4238 u87 87),Z7285⟩,⟨Z1329,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u125 125),Z4692,(R (R (R Z7795 u47 47) u64 64) u95 95)⟩,⟨(R u4 Z1833 4),(R (R (R Z3259 u95 95) u119 119) u125 125),(R Z5301 u87 87),(R u4 Z1833 4)⟩⟩,⟨⟨(R u4 Z345 4),Z2278,Z3829,(R Z6979 u47 47)⟩,⟨(R Z914 u81 81),Z2677,Z4306,(R Z7482 u64 64)⟩,⟨(R Z1420 u32 32),(R u121 (R u106 Z2982 106) 121),Z4732,(R Z1420 u32 32)⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u110 110) u118 118),Z3337,Z5406,(R (R (R u102 (R Z1971 u101 101) 102) u110 110) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1998 u47 47),Z3357,Z5416⟩,⟨(R u4 Z353 4),Z2293,Z3859,(R (R Z7000 u64 64) u94 94)⟩,⟨(R (R Z966 u81 81) u87 87),Z2709,(R (R Z4524 u103 103) u109 109),Z7510⟩,⟨(R u96 Z1431 96),(R u57 Z3011 57),(R (R Z5070 u86 86) u87 87),(R u96 Z1431 96)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),(R u106 Z2166 106),Z3505,Z5849⟩,⟨(R u106 (R u78 Z485 78) 106),Z2469,Z3884,Z7083⟩,⟨(R u68 Z1013 68),(R u53 Z2808 53),Z4612,(R (R Z7651 u64 64) u94 94)⟩,⟨(R u65 Z1700 65),Z3086,(R Z5180 u86 86),(R u65 Z1700 65)⟩⟩,⟨⟨(R u68 Z161 68),(R Z2215 u47 47),Z3691,(R Z6738 u94 94)⟩,⟨(R u68 Z580 68),Z2560,(R Z4174 u86 86),Z7200⟩,⟨Z1186,(R (R Z2908 u118 118) u119 119),Z4668,(R (R Z7753 u64 64) u94 94)⟩,⟨Z1799,Z3183,(R Z5207 u87 87),Z1799⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z2241,Z3784,Z6934⟩,⟨(R u96 (R u78 Z796 78) 96),Z2649,(R Z4250 u87 87),Z7428⟩,⟨(R u91 Z1377 91),(R u57 Z2951 57),Z4710,(R Z7826 u64 64)⟩,⟨(R u68 Z1851 68),(R u96 Z3297 96),(R Z5310 u87 87),(R u68 Z1851 68)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z2038,Z3375,(R Z5747 u103 103)⟩,⟨(R u68 Z367 68),(R (R Z2321 u13 13) u47 47),Z3868,(R Z7019 u47 47)⟩,⟨(R u4 Z978 4),Z2718,(R Z4540 u103 103),(R (R Z7527 u94 94) u110 110)⟩,⟨Z1518,(R u121 (R u91 Z3029 91) 121),(R Z5085 u86 86),Z1518⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R u106 Z2178 106),Z3550,Z5859⟩,⟨(R u4 Z548 4),Z2486,Z3938,(R Z7109 u95 95)⟩,⟨Z1090,(R u53 Z2818 53),(R Z4632 u109 109),(R Z7672 u64 64)⟩,⟨(R Z1736 u42 42),Z3099,(R Z5186 u86 86),(R Z1736 u42 42)⟩⟩,⟨⟨(R u68 Z165 68),Z2223,Z3727,(R Z6820 u95 95)⟩,⟨(R u68 Z590 68),Z2585,(R Z4186 u86 86),(R Z7245 u47 47)⟩,⟨(R (R Z1231 u86 86) u87 87),(R u57 Z2917 57),Z4678,(R (R (R Z7767 u47 47) u64 64) u94 94)⟩,⟨(R Z1816 u103 103),(R (R (R (R Z3209 u94 94) u110 110) u118 118) u125 125),(R (R Z5267 u87 87) u103 103),(R Z1816 u103 103)⟩⟩,⟨⟨Z304,(R Z2264 u42 42),Z3794,(R Z6945 u64 64)⟩,⟨(R u1 Z814 1),(R (R Z2662 u113 113) u119 119),(R Z4282 u109 109),(R (R Z7458 u47 47) u95 95)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u95 95),(R u121 Z2974 121),Z4718,(R (R Z7837 u47 47) u110 110)⟩,⟨(R u68 Z1859 68),(R u96 Z3305 96),(R Z5370 u103 103),(R u68 Z1859 68)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u102 Z2070 102),Z3413,(R Z5824 u109 109)⟩,⟨(R u68 Z378 68),(R (R (R Z2449 u79 79) u103 103) u109 109),Z3876,(R Z7026 u64 64)⟩,⟨(R u4 Z990 4),(R u53 (R Z2736 u21 21) 53),(R Z4548 u103 103),(R (R Z7596 u64 64) u94 94)⟩,⟨(R u96 Z1651 96),(R u121 Z3039 121),(R Z5159 u86 86),(R u96 Z1651 96)⟩⟩,⟨⟨(R u4 Z146 4),(R (R u106 Z2185 106) u110 110),Z3587,Z5869⟩,⟨(R u4 Z557 4),Z2498,(R Z4126 u86 86),(R Z7125 u47 47)⟩,⟨(R Z1100 u21 21),Z2859,(R Z4644 u109 109),(R (R Z7686 u47 47) u64 64)⟩,⟨(R u106 Z1746 106),Z3104,(R Z5190 u86 86),(R u106 Z1746 106)⟩⟩,⟨⟨(R u68 Z169 68),Z2230,Z3738,(R (R Z6847 u64 64) u94 94)⟩,⟨(R u78 (R u77 Z683 77) 78),(R (R Z2607 u113 113) u118 118),(R (R Z4224 u87 87) u109 109),(R (R Z7264 u64 64) u95 95)⟩,⟨Z1302,(R u121 Z2930 121),Z4684,(R Z7785 u95 95)⟩,⟨(R u4 Z1827 4),(R (R Z3234 u47 47) u64 64),(R Z5295 u87 87),(R u4 Z1827 4)⟩⟩,⟨⟨(R u4 Z339 4),(R u106 Z2271 106),Z3823,(R Z6970 u64 64)⟩,⟨Z885,Z2668,Z4298,(R Z7473 u64 64)⟩,⟨Z1409,(R u121 Z2979 121),Z4726,(R (R (R Z7850 u47 47) u64 64) u110 110)⟩,⟨(R u68 Z1864 68),(R u96 Z3310 96),Z5400,(R u68 Z1864 68)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u121 (R u106 Z2112 106) 121),Z3470,(R Z5834 u109 109)⟩,⟨(R Z464 u42 42),(R (R (R Z2453 u79 79) u103 103) u109 109),Z3880,(R (R Z7035 u47 47) u64 64)⟩,⟨(R u68 Z1006 68),(R u53 Z2758 53),Z4600,(R (R Z7631 u47 47) u64 64)⟩,⟨(R u96 (R (R Z1656 u94 94) u95 95) 96),Z3072,(R Z5172 u86 86),(R u96 (R (R Z1656 u94 94) u95 95) 96)⟩⟩,⟨⟨(R u4 Z157 4),Z2189,Z3637,(R Z6065 u95 95)⟩,⟨(R u4 Z564 4),(R Z2504 u110 110),(R Z4162 u86 86),(R (R Z7136 u64 64) u94 94)⟩,⟨Z1146,Z2902,Z4660,(R (R Z7702 u47 47) u95 95)⟩,⟨Z1771,Z3158,(R Z5202 u87 87),Z1771⟩⟩,⟨⟨(R u68 Z173 68),Z2237,Z3759,(R Z6900 u64 64)⟩,⟨(R u15 Z711 15),Z2623,(R Z4240 u87 87),(R Z7286 u64 64)⟩,⟨(R (R Z1336 u89 89) u94 94),Z2946,Z4696,Z7818⟩,⟨(R u4 Z1836 4),(R (R Z3260 u95 95) u125 125),(R Z5302 u87 87),(R u4 Z1836 4)⟩⟩,⟨⟨(R u4 Z346 4),(R u106 Z2280 106),Z3830,Z6980⟩,⟨(R (R Z915 u81 81) u86 86),Z2680,Z4308,(R (R Z7487 u47 47) u64 64)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R u57 Z3000 57),(R (R (R Z5065 u86 86) u87 87) u109 109),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u110 110) u118 118),Z3341,Z5408,(R (R (R u102 (R Z1974 u101 101) 102) u110 110) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z2003 u47 47),Z3359,(R Z5721 u103 103)⟩,⟨(R u68 Z361 68),(R Z2316 u47 47),Z3860,(R (R Z7006 u47 47) u95 95)⟩,⟨Z970,Z2710,(R Z4528 u103 103),(R Z7511 u64 64)⟩,⟨(R u96 Z1433 96),(R u57 Z3013 57),(R (R Z5071 u86 86) u87 87),(R u96 Z1433 96)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R u106 Z2171 106),Z3531,Z5850⟩,⟨(R u15 Z500 15),Z2472,Z3885,(R Z7086 u95 95)⟩,⟨(R u68 Z1016 68),(R u53 Z2809 53),Z4616,(R (R Z7657 u47 47) u95 95)⟩,⟨(R (R Z1706 u101 101) u113 113),Z3088,(R Z5181 u86 86),(R (R Z1706 u101 101) u113 113)⟩⟩,⟨⟨(R u68 Z162 68),Z2219,Z3696,(R Z6745 u47 47)⟩,⟨(R u68 Z581 68),Z2576,(R Z4178 u86 86),(R Z7201 u64 64)⟩,⟨(R Z1203 u32 32),(R (R Z2909 u118 118) u119 119),Z4670,(R (R Z7758 u64 64) u94 94)⟩,⟨Z1805,(R (R (R Z3205 u110 110) u118 118) u125 125),(R (R Z5264 u87 87) u103 103),Z1805⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z2242,Z3786,Z6940⟩,⟨(R u96 (R u78 Z798 78) 96),Z2659,(R Z4252 u87 87),(R Z7431 u47 47)⟩,⟨(R u91 Z1387 91),(R u57 Z2953 57),Z4712,(R (R Z7827 u47 47) u110 110)⟩,⟨(R u68 Z1853 68),(R u96 Z3299 96),(R Z5311 u87 87),(R u68 Z1853 68)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z2040,Z3376,(R Z5748 u103 103)⟩,⟨(R u68 Z372 68),Z2351,Z3873,(R Z7021 u64 64)⟩,⟨(R u4 Z980 4),(R u53 Z2721 53),(R Z4542 u103 103),(R (R Z7530 u64 64) u94 94)⟩,⟨(R u15 Z1573 15),(R u121 Z3036 121),(R Z5087 u86 86),(R u15 Z1573 15)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R u106 Z2182 106),Z3582,Z5863⟩,⟨(R u4 Z551 4),Z2488,(R Z3942 u109 109),(R Z7115 u47 47)⟩,⟨Z1091,(R u53 Z2820 53),(R Z4636 u109 109),(R Z7677 u64 64)⟩,⟨(R u106 Z1740 106),Z3100,(R Z5187 u86 86),(R u106 Z1740 106)⟩⟩,⟨⟨(R u68 Z166 68),Z2224,Z3729,(R Z6828 u64 64)⟩,⟨(R u68 Z592 68),Z2600,(R (R Z4210 u87 87) u103 103),(R (R Z7254 u47 47) u94 94)⟩,⟨Z1288,(R u57 Z2921 57),Z4680,(R (R Z7768 u64 64) u94 94)⟩,⟨Z1818,Z3211,(R (R Z5288 u87 87) u109 109),Z1818⟩⟩,⟨⟨(R (R (R Z329 u69 69) u79 79) u103 103),(R Z2268 u42 42),Z3800,(R Z6958 u64 64)⟩,⟨(R u1 Z825 1),(R (R Z2665 u113 113) u119 119),Z4286,(R Z7459 u95 95)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R u121 (R u106 Z2975 106) 121),Z4720,(R (R Z7841 u47 47) u64 64)⟩,⟨(R u68 Z1860 68),(R u96 Z3306 96),(R Z5393 u109 109),(R u68 Z1860 68)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u102 Z2071 102),Z3417,(R Z5828 u109 109)⟩,⟨(R u68 Z379 68),(R (R Z2450 u79 79) u109 109),Z3877,(R Z7030 u64 64)⟩,⟨(R u68 Z999 68),(R u53 Z2754 53),(R Z4552 u103 103),(R Z7617 u64 64)⟩,⟨(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u121 (R u91 Z3040 91) 121),(R (R Z5166 u86 86) u109 109),(R u96 (R (R Z1653 u94 94) u95 95) 96)⟩⟩,⟨⟨(R u4 Z147 4),(R u106 Z2186 106),Z3613,Z5870⟩,⟨(R u4 Z560 4),Z2499,(R (R Z4146 u86 86) u103 103),(R (R Z7128 u94 94) u95 95)⟩,⟨Z1134,(R Z2880 u64 64),(R Z4646 u109 109),(R (R Z7688 u94 94) u95 95)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R u57 (R u53 Z3110 53) 57),(R Z5191 u86 86),(R u106 (R u102 Z1755 102) 106)⟩⟩,⟨⟨(R u68 Z170 68),Z2233,Z3739,Z6888⟩,⟨(R u78 Z689 78),(R Z2610 u113 113),(R Z4228 u87 87),(R Z7275 u47 47)⟩,⟨Z1305,(R u121 Z2933 121),Z4686,(R Z7789 u95 95)⟩,⟨(R u4 Z1828 4),(R (R Z3235 u47 47) u64 64),(R Z5296 u87 87),(R u4 Z1828 4)⟩⟩,⟨⟨(R u4 Z340 4),(R u106 Z2272 106),Z3826,(R Z6972 u94 94)⟩,⟨(R (R Z911 u81 81) u86 86),Z2671,Z4302,(R Z7476 u47 47)⟩,⟨(R (R Z1415 u27 27) u32 32),(R u121 (R u106 Z2980 106) 121),Z4728,(R (R Z1415 u27 27) u32 32)⟩,⟨(R u53 Z1885 53),Z3311,Z5404,(R u53 Z1885 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u121 (R u106 Z2117 106) 121),Z3471,Z5840⟩,⟨(R (R Z466 u14 14) u42 42),Z2454,Z3881,(R Z7036 u64 64)⟩,⟨(R u68 Z1008 68),(R u53 Z2760 53),Z4604,(R Z7640 u47 47)⟩,⟨(R u1 Z1663 1),(R Z3073 u64 64),(R Z5174 u86 86),(R u1 Z1663 1)⟩⟩,⟨⟨(R u4 Z158 4),Z2198,Z3641,(R Z6089 u47 47)⟩,⟨(R u4 Z566 4),(R Z2506 u110 110),(R Z4166 u86 86),(R (R Z7142 u47 47) u95 95)⟩,⟨(R Z1152 u21 21),Z2905,Z4662,(R (R (R Z7738 u47 47) u94 94) u95 95)⟩,⟨Z1773,(R Z3179 u64 64),(R Z5204 u87 87),Z1773⟩⟩,⟨⟨(R u68 Z174 68),Z2238,Z3775,(R Z6914 u47 47)⟩,⟨(R u15 Z713 15),Z2634,(R Z4244 u87 87),(R (R Z7287 u47 47) u110 110)⟩,⟨(R (R Z1337 u89 89) u94 94),(R u57 Z2947 57),Z4700,Z7821⟩,⟨(R u4 Z1837 4),(R (R (R Z3263 u95 95) u119 119) u125 125),(R Z5303 u87 87),(R u4 Z1837 4)⟩⟩,⟨⟨(R u4 Z347 4),(R u106 Z2281 106),Z3837,(R Z6981 u64 64)⟩,⟨Z917,Z2690,Z4310,Z7501⟩,⟨(R u96 (R u91 Z1425 91) 96),(R u57 Z3001 57),(R (R Z5066 u86 86) u87 87),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R (R u102 (R Z1975 u101 101) 102) u110 110) u118 118),Z3352,Z5412,(R (R (R u102 (R Z1975 u101 101) 102) u110 110) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2030,Z3372,(R Z5735 u103 103)⟩,⟨(R u68 Z365 68),(R (R Z2318 u13 13) u47 47),Z3861,(R (R Z7008 u64 64) u95 95)⟩,⟨(R u4 Z973 4),Z2716,(R Z4532 u103 103),(R Z7513 u95 95)⟩,⟨(R u96 Z1438 96),(R u121 Z3027 121),(R (R Z5072 u86 86) u87 87),(R u96 Z1438 96)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R u106 Z2176 106),Z3534,Z5851⟩,⟨(R u91 Z529 91),(R (R Z2475 u47 47) u64 64),(R Z3906 u87 87),Z7095⟩,⟨Z1087,(R u53 Z2810 53),Z4620,(R (R Z7659 u64 64) u95 95)⟩,⟨Z1712,Z3089,(R Z5182 u86 86),Z1712⟩⟩,⟨⟨(R u68 Z163 68),Z2220,Z3719,(R Z6797 u95 95)⟩,⟨(R u68 Z587 68),Z2581,(R Z4182 u86 86),(R Z7226 u64 64)⟩,⟨(R u96 Z1226 96),(R u57 Z2914 57),Z4672,(R (R Z7762 u64 64) u94 94)⟩,⟨(R Z1813 u103 103),(R (R (R Z3207 u94 94) u110 110) u125 125),(R (R Z5265 u87 87) u103 103),(R Z1813 u103 103)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z2248,Z3787,(R Z6943 u47 47)⟩,⟨(R u96 (R u78 Z800 78) 96),(R (R Z2660 u113 113) u119 119),(R Z4270 u103 103),(R Z7433 u64 64)⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u95 95),(R u57 Z2955 57),Z4714,(R (R Z7831 u47 47) u64 64)⟩,⟨(R u68 Z1854 68),(R u96 Z3300 96),(R Z5312 u87 87),(R u68 Z1854 68)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z2052 u38 38),Z3380,(R Z5750 u103 103)⟩,⟨(R u68 Z373 68),Z2433,Z3874,(R Z7024 u47 47)⟩,⟨(R u4 Z987 4),(R u53 Z2724 53),(R Z4544 u103 103),(R (R Z7536 u47 47) u95 95)⟩,⟨(R u96 Z1649 96),(R u121 Z3037 121),(R (R Z5142 u86 86) u103 103),(R u96 Z1649 96)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R (R u106 Z2183 106) u110 110),Z3585,Z5864⟩,⟨(R u4 Z554 4),Z2490,Z3962,(R Z7117 u64 64)⟩,⟨Z1093,(R u53 Z2821 53),(R Z4638 u109 109),(R Z7681 u64 64)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z3101,(R Z5188 u86 86),(R u106 (R u102 Z1743 102) 106)⟩⟩,⟨⟨(R u68 Z167 68),Z2225,Z3733,(R Z6836 u47 47)⟩,⟨(R u78 (R u77 Z679 77) 78),Z2602,(R (R Z4212 u87 87) u103 103),(R (R Z7256 u64 64) u94 94)⟩,⟨Z1299,(R u57 Z2926 57),Z4682,(R (R Z7779 u47 47) u95 95)⟩,⟨(R u4 Z1822 4),(R (R Z3232 u47 47) u64 64),(R (R Z5289 u87 87) u109 109),(R u4 Z1822 4)⟩⟩,⟨⟨(R (R (R (R Z333 u69 69) u79 79) u87 87) u103 103),(R u106 Z2269 106),Z3803,(R Z6968 u47 47)⟩,⟨Z875,Z2666,Z4290,(R (R Z7460 u64 64) u95 95)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u95 95),(R u121 Z2977 121),Z4722,(R (R Z7847 u47 47) u64 64)⟩,⟨(R u68 Z1862 68),(R u96 Z3308 96),(R Z5394 u109 109),(R u68 Z1862 68)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z2081 u103 103),Z3418,(R Z5832 u109 109)⟩,⟨(R u1 Z389 1),(R (R (R Z2451 u79 79) u103 103) u109 109),Z3878,(R (R Z7031 u47 47) u110 110)⟩,⟨(R u68 Z1002 68),(R u53 Z2755 53),(R Z4592 u109 109),Z7621⟩,⟨(R u96 (R (R Z1654 u94 94) u95 95) 96),(R u121 (R u91 Z3041 91) 121),(R (R Z5168 u86 86) u109 109),(R u96 (R (R Z1654 u94 94) u95 95) 96)⟩⟩,⟨⟨(R u4 Z153 4),(R (R u106 Z2187 106) u110 110),Z3620,Z5871⟩,⟨(R u4 Z561 4),(R Z2502 u110 110),(R (R Z4148 u86 86) u103 103),(R Z7132 u94 94)⟩,⟨Z1135,(R Z2881 u64 64),(R Z4648 u109 109),(R (R Z7694 u47 47) u94 94)⟩,⟨Z1765,(R u57 (R u53 Z3116 53) 57),(R (R Z5200 u87 87) u109 109),Z1765⟩⟩,⟨⟨(R u68 Z171 68),Z2235,Z3756,Z6889⟩,⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R (R Z2611 u113 113) u118 118),(R Z4232 u87 87),(R Z7280 u47 47)⟩,⟨Z1328,(R u121 Z2937 121),Z4690,(R (R (R Z7791 u47 47) u95 95) u110 110)⟩,⟨(R u4 Z1831 4),Z3243,(R Z5297 u87 87),(R u4 Z1831 4)⟩⟩,⟨⟨(R u4 Z341 4),Z2276,Z3828,Z6976⟩,⟨(R (R Z913 u81 81) u86 86),Z2673,Z4303,Z7481⟩,⟨(R (R Z1419 u27 27) u32 32),(R u121 Z2981 121),Z4730,(R (R Z1419 u27 27) u32 32)⟩,⟨(R u102 Z1963 102),Z3331,Z5405,(R u102 Z1963 102)⟩⟩⟩,⟨⟨⟨Z88,(R u121 Z2123 121),Z3491,Z5843⟩,⟨(R u106 (R u78 Z479 78) 106),Z2465,Z3882,(R Z7043 u94 94)⟩,⟨(R u68 Z1010 68),(R u53 Z2762 53),Z4606,(R Z7642 u64 64)⟩,⟨(R u65 Z1689 65),(R Z3074 u64 64),(R Z5175 u86 86),(R u65 Z1689 65)⟩⟩,⟨⟨(R u68 Z159 68),Z2204,Z3683,(R Z6730 u64 64)⟩,⟨(R u68 Z574 68),(R u57 (R u53 Z2512 53) 57),(R Z4168 u86 86),Z7197⟩,⟨(R Z1153 u21 21),(R (R Z2906 u118 118) u119 119),Z4664,(R (R (R Z7740 u64 64) u94 94) u95 95)⟩,⟨Z1782,(R Z3180 u64 64),(R Z5205 u87 87),Z1782⟩⟩,⟨⟨(R u1 Z176 1),Z2239,Z3778,(R Z6916 u64 64)⟩,⟨(R u15 Z722 15),Z2635,(R Z4246 u87 87),(R (R Z7291 u47 47) u64 64)⟩,⟨(R (R Z1339 u89 89) u94 94),(R u57 Z2948 57),Z4704,(R Z7824 u47 47)⟩,⟨(R u4 Z1838 4),Z3293,(R Z5307 u87 87),(R u4 Z1838 4)⟩⟩,⟨⟨(R u4 Z351 4),(R u106 Z2282 106),Z3854,(R Z6991 u64 64)⟩,⟨(R Z941 u27 27),Z2697,Z4312,(R Z7502 u94 94)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R u57 Z3002 57),(R (R Z5067 u86 86) u87 87),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z3353,Z5414,(R (R (R u102 Z1976 102) u110 110) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12416 ok12416)
