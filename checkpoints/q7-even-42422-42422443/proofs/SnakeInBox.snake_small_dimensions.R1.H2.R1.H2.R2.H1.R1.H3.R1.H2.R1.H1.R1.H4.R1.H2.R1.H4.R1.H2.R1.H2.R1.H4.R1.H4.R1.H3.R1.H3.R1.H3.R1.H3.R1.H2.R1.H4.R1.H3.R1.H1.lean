import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s34635 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8389533793) (lf 8191201126827155750932) (lf 155653)) (node (lf 10847144912192706764806) (lf 1135030260326170720) (lf 8560226106682844512324) (lf 10847144912192706764806)) (node (lf 1646665) (lf 8486466157483194499150) (lf 1646665) (lf 1646665)) (node (lf 123710025162959) (lf 1022424879364341808) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1646745) (lf 3350935) (lf 8191210135125922136086) (lf 1646745)) (node (lf 8707709974640019669132) (lf 8412679162496524402732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 8486511197877514797142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1892455) (lf 7010429357724455305228) (lf 1892455) (lf 1892455))) (node (node (lf 1220629) (lf 3441003) (lf 8560226083593100328986) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 9298167919530025418806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133264076821) (lf 9372081023002843512934) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389501005) (lf 8117459182130410602508) (lf 8389501005) (lf 8389501005))) (node (node (lf 6241394701) (lf 981886982408585274) (lf 7674692308155511570480) (lf 6241394701)) (node (lf 8523341883) (lf 9371972912422530613306) (lf 8523341883) (lf 8523341883)) (node (lf 122610379350219) (lf 1022424877619511318) (lf 122610379350219) (lf 122610379350219)) (node (lf 8523817079) (lf 8117396132835138928654) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597575) (lf 3326217) (lf 6125012669280108625942) (lf 1597575)) (node (lf 7046832169) (lf 138547525812336) (lf 8560262142076933308496) (lf 7046832169)) (node (lf 14564270277) (lf 1035941171509903438) (lf 14564270277) (lf 14564270277)) (node (lf 6510338129) (lf 1022425979681292348) (lf 6510338129) (lf 6510338129))) (node (node (lf 5167751181) (lf 3457357) (lf 6493974574551758274586) (lf 5167751181)) (node (lf 1071961176731336846) (lf 94566053969964) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 122609573945487) (lf 1144031961552978006) (lf 122609573945487) (lf 122609573945487)) (node (lf 1908841) (lf 8191029985643268849676) (lf 1908841) (lf 1908841))) (node (node (lf 1253401) (lf 3449251) (lf 8191147090228696973344) (lf 1253401)) (node (lf 9076653869361651826838) (lf 918836584202731578) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110882003) (lf 1022421578413490188) (lf 122610110882003) (lf 122610110882003)) (node (lf 16040911055) (lf 8117234003248553295886) (lf 16040911055) (lf 16040911055))) (node (node (lf 4228128783) (lf 112159112495180) (lf 7010609525898806263864) (lf 4228128783)) (node (lf 12819243169) (lf 981896874993287244) (lf 12819243169) (lf 12819243169)) (node (lf 51133398294605) (lf 1022421579353014298) (lf 51133398294605) (lf 51133398294605)) (node (lf 1144050110474928310) (lf 8117540248023215046670) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1105927) (lf 3260709) (lf 7010483406417541988374) (lf 1105927)) (node (lf 1417387) (lf 1144052852877934716) (lf 1417387) (lf 1417387)) (node (lf 13758980291) (lf 1008926169741606996) (lf 13758980291) (lf 13758980291)) (node (lf 123710025179345) (lf 1022438074846249028) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1140973581) (lf 3490135) (lf 7674638252865355120666) (lf 1140973581)) (node (lf 1532083) (lf 8412634131997808754742) (lf 1532083) (lf 1532083)) (node (lf 62128917192781) (lf 1135026961187274842) (lf 62128917192781) (lf 62128917192781)) (node (lf 893027) (lf 7010483400919983849484) (lf 893027) (lf 893027))) (node (node (lf 12416393365) (lf 3539327) (lf 8117423164328507850784) (lf 12416393365)) (node (lf 34638710399003) (lf 9371873833230728282170) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798001593970114710) (lf 1022418280012775438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958515) (lf 5903651735997144842254) (lf 958515) (lf 958515))) (node (node (lf 10551960982613441822734) (lf 123154362794068) (lf 8117540271112959230008) (lf 10551960982613441822734)) (node (lf 14161600707) (lf 8412697194487219961932) (lf 14161600707) (lf 14161600707)) (node (lf 105181121531399715726983244) (lf 1022421579755667488) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056379) (lf 6493947549655459119124) (lf 2056379) (lf 2056379)))) (node (node (node (lf 335897) (lf 3408183) (lf 8117360108436166410262) (lf 335897)) (node (lf 90671650296583557193433100) (lf 918828887621337132) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939107644646129676) (lf 126451354222676) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1892579) (lf 1044959922884509788) (lf 1892579) (lf 1892579))) (node (node (lf 14026940557) (lf 3318163) (lf 8191201130125690634266) (lf 14026940557)) (node (lf 846777896962130068) (lf 8265105215404137693238) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1728595) (lf 1144037459111116896) (lf 1728595) (lf 1728595)) (node (lf 1958091) (lf 7969822179145682452492) (lf 1958091) (lf 1958091))) (node (node (lf 119859250946186) (lf 981884783251111990) (lf 8560262115688654241824) (lf 119859250946186)) (node (lf 68723570860077) (lf 8265123232001670463546) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709622509721) (lf 1022420479438716948) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056403) (lf 7010483402019495477262) (lf 2056403) (lf 2056403))) (node (node (lf 12013854883) (lf 117656804851798) (lf 8191291220809935880252) (lf 12013854883)) (node (lf 1630279) (lf 112158240014412) (lf 1630279) (lf 1630279)) (node (lf 6510338135) (lf 1022431475628900388) (lf 6510338135) (lf 6510338135)) (node (lf 140204310388959) (lf 8117288049742616723476) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 548871) (lf 3195139) (lf 8191237155624174780436) (lf 548871)) (node (lf 127005875298467) (lf 1035953267681312868) (lf 8560289157077627813956) (lf 127005875298467)) (node (lf 7047028807) (lf 9371909873022863589454) (lf 7047028807) (lf 7047028807)) (node (lf 140202699612375) (lf 1022438073504071728) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 10403029131) (lf 3260741) (lf 8117459187627968741398) (lf 10403029131)) (node (lf 11879637135) (lf 981879284283686956) (lf 11879637135) (lf 11879637135)) (node (lf 44535523106831) (lf 9371954913417183887446) (lf 44535523106831) (lf 44535523106831)) (node (lf 108202919607636519910162470) (lf 8117234002149041668108) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 1237015) (lf 3285391) (lf 8191345245313766752282) (lf 1237015)) (node (lf 105015777091735) (lf 1026920778652483638) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632852) (lf 1144052852273938552) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 15906676941) (lf 8117540246923703418892) (lf 15906676941) (lf 15906676941))) (node (node (lf 6241624085) (lf 1035930175722176519) (lf 8191210149419573297200) (lf 6241624085)) (node (lf 17114325179) (lf 9371981919621785370682) (lf 17114325179) (lf 17114325179)) (node (lf 122610245066907) (lf 990874388038123542) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523800679) (lf 8191201123528620867598) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1335443) (lf 3277079) (lf 7010456384819777716246) (lf 1335443)) (node (lf 12416524455) (lf 139647037456496) (lf 8560280160873489334360) (lf 12416524455)) (node (lf 15638143177) (lf 1144027563506401358) (lf 15638143177) (lf 15638143177)) (node (lf 6510321753) (lf 1130524465366270012) (lf 6510321753) (lf 6510321753))) (node (node (lf 774698310208405636) (lf 3457359) (lf 7231844337501482516506) (lf 774698310208405636)) (node (lf 1369121227708629008) (lf 1144008871808794668) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 131405532684431) (lf 1008926170815397978) (lf 131405532684431) (lf 131405532684431)) (node (lf 57731273498665) (lf 6789095450437302304780) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5972893719) (lf 3391869) (lf 7305739403486046912544) (lf 5972893719)) (node (lf 1405189058262908952) (lf 8412634134196832010298) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 122610110881943) (lf 1022435872064864268) (lf 122610110881943) (lf 122610110881943)) (node (lf 1958095) (lf 6124994650483552600078) (lf 1958095) (lf 1958095))) (node (node (lf 4228079639) (lf 963883579015348302) (lf 7969849224932702535736) (lf 4228079639)) (node (lf 12416589985) (lf 112157702914124) (lf 12416589985) (lf 12416589985)) (node (lf 6241869901) (lf 1022431474957811738) (lf 6241869901) (lf 6241869901)) (node (lf 8121032793) (lf 8560289127390813863950) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 581639) (lf 3260711) (lf 7969714098252183502870) (lf 581639)) (node (lf 1400995) (lf 8264961094718503436332) (lf 1400995) (lf 1400995)) (node (lf 14698537163) (lf 1135026961187029076) (lf 14698537163) (lf 14698537163)) (node (lf 123709890961569) (lf 1022435875957178438) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 2214731789) (lf 3227993) (lf 8560081968405024210970) (lf 2214731789)) (node (lf 12282388643) (lf 9371864823832450269238) (lf 12282388643) (lf 12282388643)) (node (lf 101553901350691461164236816) (lf 1026943867859796064) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 909387) (lf 8191075021639542636556) (lf 909387) (lf 909387))) (node (node (lf 14564139161) (lf 963864887317676076) (lf 8191237162221244547104) (lf 14564139161)) (node (lf 94905178124558541550600218) (lf 102262098264122) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882133) (lf 1022431474152505358) (lf 66526426882133) (lf 66526426882133)) (node (lf 811059) (lf 6936669404126758780942) (lf 811059) (lf 811059))) (node (node (lf 794657) (lf 9060679764) (lf 8560289150480558047288) (lf 794657)) (node (lf 55531042054213) (lf 9371927886321861476428) (lf 55531042054213) (lf 55531042054213)) (node (lf 139103322218701) (lf 1022435873407041568) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389369917) (lf 7674539170375017906196) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1187975) (lf 3178809) (lf 7305739397988488773654) (lf 1187975)) (node (lf 90673421238059478307602444) (lf 918828890037256236) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510062301381) (lf 138546787516500) (lf 121510062301381) (lf 121510062301381)) (node (lf 57731139018789) (lf 5903597691702104670220) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1543675923) (lf 3424613) (lf 8117423161029972967450) (lf 1543675923)) (node (lf 1098981675118133396) (lf 9298122883533751631926) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 5704933395) (lf 9371981942711529554020) (lf 5704933395) (lf 5704933395)) (node (lf 2056395) (lf 7231970430594467725324) (lf 2056395) (lf 2056395))) (node (node (lf 4093911067) (lf 100064484524086) (lf 8117423166527531106340) (lf 4093911067)) (node (lf 12685107373) (lf 981886981401952314) (lf 12685107373) (lf 12685107373)) (node (lf 119311374549144) (lf 1022431474555158548) (lf 119311374549144) (lf 119311374549144)) (node (lf 9224480056518695862450) (lf 7969714093854136991758) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 55528357437477) (lf 119854284357637) (lf 8560262131081817030716) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 1144026463994839116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69825364451415) (lf 1022413883576811558) (lf 69825364451415) (lf 69825364451415)) (node (lf 1148555360443678910) (lf 7674638249566820237332) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 8191291198819703324692) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 125353386246244) (lf 8117540278809540624454) (lf 2751782949)) (node (lf 5973352521) (lf 981897976518230094) (lf 5973352521) (lf 5973352521)) (node (lf 1144037465621479638) (lf 1022421581366280248) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 11476787339) (lf 3211591) (lf 8560226081394077073430) (lf 11476787339)) (node (lf 12819193999) (lf 8412724198492798189612) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929465358) (lf 9298185951520720978006) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131407277777095) (lf 5903633720499123699724) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 118207768879251) (lf 3359091) (lf 6493992592248802672672) (lf 118207768879251)) (node (lf 105015642841239) (lf 1035927977907241014) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232775721031) (lf 1022401787203895308) (lf 52232775721031) (lf 52232775721031)) (node (lf 15906480301) (lf 8560280119092047478796) (lf 15906480301) (lf 15906480301))) (node (node (lf 10478164998019837231116) (lf 1135009369605242938) (lf 8117459201921619902512) (lf 10478164998019837231116)) (node (lf 140200551866551) (lf 1135009369001230394) (lf 140200551866551) (lf 140200551866551)) (node (lf 9224371956933029609626) (lf 1044959918186889238) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7986798647) (lf 8191210130727875624974) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 106501) (lf 3490077) (lf 7969687076654419230742) (lf 106501)) (node (lf 15637749925) (lf 138547525812344) (lf 15637749925) (lf 15637749925)) (node (lf 6107537483) (lf 981902372551442516) (lf 6107537483) (lf 6107537483)) (node (lf 6510321697) (lf 972881979761164350) (lf 6510321697) (lf 6510321697))) (node (node (lf 918828891648401540) (lf 3342673) (lf 8117288053041151606810) (lf 918828891648401540)) (node (lf 1450153) (lf 8412553067204515938358) (lf 1450153) (lf 1450153)) (node (lf 8781650092566125297806) (lf 1026940569324912730) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66527500738601) (lf 7969687071156861091852) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3825475609) (lf 3506557) (lf 7010609512704666730528) (lf 3825475609)) (node (lf 1515703) (lf 9371864826031473524794) (lf 1515703) (lf 1515703)) (node (lf 122609976631447) (lf 1044959917515800588) (lf 122609976631447) (lf 122609976631447)) (node (lf 7584194641) (lf 7010438366023221690382) (lf 7584194641) (lf 7584194641))) (node (node (lf 6375858203) (lf 113258758275150) (lf 8117450199120411656248) (lf 6375858203)) (node (lf 104466222547104) (lf 8043744298613848326220) (lf 104466222547104) (lf 104466222547104)) (node (lf 6510321749) (lf 1130524463084568602) (lf 6510321749) (lf 6510321749)) (node (lf 113643491687329514818043960) (lf 6936651393026784149524) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1630343) (lf 3440941) (lf 8191093041535610290198) (lf 1630343)) (node (lf 12550758539) (lf 9371765739143089799212) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 123152819290196) (lf 1679437) (lf 1679437)) (node (lf 8302034753247350751392) (lf 1022435876628267088) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 5436088337) (lf 3359067) (lf 8117396139432208695322) (lf 5436088337)) (node (lf 12685041813) (lf 927841586850152502) (lf 12685041813) (lf 12685041813)) (node (lf 123709085556937) (lf 1035951067114553440) (lf 123709085556937) (lf 123709085556937)) (node (lf 614443) (lf 7010510422517748121612) (lf 614443) (lf 614443))) (node (node (lf 745499) (lf 94566053412871) (lf 8117459193125526880288) (lf 745499)) (node (lf 105016045559963) (lf 8043744288718243676218) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426865737) (lf 1044959917650018318) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056437) (lf 7674539167076483022862) (lf 2056437) (lf 2056437))) (node (node (lf 123156108083344) (lf 981902375571374166) (lf 8191210156016643063868) (lf 123156108083344)) (node (lf 97926681115941660810297348) (lf 9298167931624653324364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 138553297944780) (lf 1044959918857977888) (lf 138553297944780) (lf 138553297944780)) (node (lf 1139548161054572732) (lf 8559982885914686996500) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1187973) (lf 3309881) (lf 7010609507207108591638) (lf 1187973)) (node (lf 103915728511141) (lf 963864884029325356) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301325) (lf 1144052852273938516) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307766132933) (lf 8190993956846249820172) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 12013707411) (lf 3359079) (lf 8117450182627737239578) (lf 12013707411)) (node (lf 34638441930775) (lf 981884781841825846) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698602707) (lf 1135032458745413732) (lf 14698602707) (lf 14698602707)) (node (lf 1941613) (lf 8191201122429109239820) (lf 1941613) (lf 1941613))) (node (node (lf 6241345557) (lf 1135007170581987382) (lf 7674674288259443916838) (lf 6241345557)) (node (lf 139100906021037) (lf 1008908578629353530) (lf 139100906021037) (lf 139100906021037)) (node (lf 52233044189211) (lf 1044959918052671508) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121131093) (lf 7305658328797149446158) (lf 8121131093) (lf 8121131093))) (node (node (lf 15369314469) (lf 119855828107354) (lf 7969885257028256448574) (lf 15369314469)) (node (lf 118211393151171) (lf 1008919572671791182) (lf 118211393151171) (lf 118211393151171)) (node (lf 8523604059) (lf 1022424878693253158) (lf 8523604059) (lf 8523604059)) (node (lf 8523849849) (lf 7231952420594004721684) (lf 8523849849) (lf 8523849849))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 8560262109091584475156) (lf 1597573)) (node (lf 3288670245) (lf 1135033558995271782) (lf 8560280150977884684358) (lf 3288670245)) (node (lf 14027399367) (lf 9298167932724164952142) (lf 14027399367) (lf 14027399367)) (node (lf 1843297) (lf 1022435875017654328) (lf 1843297) (lf 1843297))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 8191345243114743496726) (lf 7453250302387237781643)) (node (lf 855780697633505422) (lf 8486529189186280128556) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 114912858300559) (lf 117655798153302) (lf 114912858300559) (lf 114912858300559)) (node (lf 135805189808295) (lf 7231799293808627335180) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 963853893275631750) (lf 3506547) (lf 8117315077937450762272) (lf 963853893275631750)) (node (lf 7010591510958326464662) (lf 1144014369366868022) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 1022413881831981068) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523735143) (lf 6493920524759159963662) (lf 8523735143) (lf 8523735143))) (node (node (lf 6375612443) (lf 112159246417996) (lf 8560262124484747264048) (lf 6375612443)) (node (lf 12819341489) (lf 927853680941187148) (lf 12819341489) (lf 12819341489)) (node (lf 53332555817045) (lf 1022413882771505178) (lf 53332555817045) (lf 53332555817045)) (node (lf 17114783927) (lf 8191246159524894654478) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1155205) (lf 3490079) (lf 6125039690877872898070) (lf 1155205)) (node (lf 1400875) (lf 139647037456504) (lf 1400875) (lf 1400875)) (node (lf 5302214667) (lf 117655261069396) (lf 5302214667) (lf 5302214667)) (node (lf 6510223393) (lf 1044959920871243838) (lf 6510223393) (lf 6510223393))) (node (node (lf 13892722831) (lf 3490133) (lf 8191093043734633545754) (lf 13892722831)) (node (lf 3959873587) (lf 918834385179476022) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412365) (lf 1035947769116541018) (lf 53331750412365) (lf 53331750412365)) (node (lf 1049465172316979368) (lf 6125039685380314759180) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10805780631) (lf 3408255) (lf 8191201133424225517600) (lf 10805780631)) (node (lf 1515673) (lf 8486430117691059191866) (lf 1515673) (lf 1515673)) (node (lf 8191327264458147414166) (lf 1022405085873045518) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7583965233) (lf 7969669057857863204878) (lf 7583965233) (lf 7583965233))) (node (node (lf 6375858191) (lf 117656804573268) (lf 8191246182614638837816) (lf 6375858191)) (node (lf 13356277955) (lf 963882478497087564) (lf 13356277955) (lf 13356277955)) (node (lf 68725718556749) (lf 1022408385615937568) (lf 68725718556749) (lf 68725718556749)) (node (lf 1007675) (lf 8117243013746342936596) (lf 1007675) (lf 1007675)))) (node (node (node (lf 598023) (lf 3211569) (lf 8117315072439892623382) (lf 598023)) (node (lf 33538393350181) (lf 8043618180232095678508) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458639373) (lf 1035953265466703956) (lf 51132458639373) (lf 51132458639373)) (node (lf 1013430876934635680) (lf 1022438076188426328) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 11879456911) (lf 3490139) (lf 7305757414586021543962) (lf 11879456911)) (node (lf 12416491669) (lf 100063075008566) (lf 12416491669) (lf 12416491669)) (node (lf 941365585509941392) (lf 123153356292192) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056429) (lf 8117360102938608271372) (lf 2056429) (lf 2056429))) (node (node (lf 120409073868939) (lf 927841587722567734) (lf 8191291205416773091360) (lf 120409073868939)) (node (lf 9224218816401005428890) (lf 963872582355566650) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103972048137830297584173080) (lf 1022407285298987028) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 2023651) (lf 6125039686479826386958) (lf 2023651) (lf 2023651))) (node (node (lf 3422871587) (lf 1035945571099918422) (lf 7969885255928744820796) (lf 3422871587)) (node (lf 8412634141899923931268) (lf 1026932873280389196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332690034767) (lf 1022420480512458788) (lf 53332690034767) (lf 53332690034767)) (node (lf 8523735135) (lf 6936696429023057936404) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 1253521) (lf 3440955) (lf 8191201127926667378710) (lf 1253521)) (node (lf 130304812884109) (lf 94566053740588) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132676) (lf 981902374564741206) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9003074085041039229124) (lf 6124985642184786214924) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14161207443) (lf 3506535) (lf 8191246166121964421146) (lf 14161207443)) (node (lf 30239992635415) (lf 8412724203990356328502) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569875) (lf 1135033558256975974) (lf 14698569875) (lf 14698569875)) (node (lf 7584194605) (lf 8191210129628363997196) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214764557) (lf 102263641767994) (lf 7969885243834116915238) (lf 2214764557)) (node (lf 16980091053) (lf 8486529196882861523002) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357895706) (lf 1022408384944848918) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980549861) (lf 8191147080333092323342) (lf 16980549861) (lf 16980549861))) (node (node (lf 56628540153895) (lf 1035951068658057312) (lf 8560262132181328658494) (lf 56628540153895)) (node (lf 8486430125394151096454) (lf 1144027563506171982) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523604047) (lf 1022438072832983078) (lf 8523604047) (lf 8523604047)) (node (lf 8523817057) (lf 7010609506107596963860) (lf 8523817057) (lf 8523817057)))))) (node (node (node (node (node (lf 286725) (lf 8121098337) (lf 8560136008302017871892) (lf 286725)) (node (lf 12282306727) (lf 1135030260460388448) (lf 8560262135479863541828) (lf 12282306727)) (node (lf 4899528773) (lf 963883577471844430) (lf 4899528773) (lf 4899528773)) (node (lf 140202833862871) (lf 1022425978875985968) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1646761) (lf 3547567) (lf 8560145016600784257046) (lf 1646761)) (node (lf 8707709976289488437388) (lf 963864885774172204) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 1008923971792142422) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 57731273252903) (lf 7231790286609372577804) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5704458261) (lf 3457387) (lf 8117540254620284813338) (lf 5704458261)) (node (lf 105015777091763) (lf 9371954895824997842998) (lf 105015777091763) (lf 105015777091763)) (node (lf 48933972254741) (lf 138546787582064) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389500973) (lf 8117504218126684389388) (lf 8389500973) (lf 8389500973))) (node (node (lf 6241624097) (lf 1026922978548154426) (lf 8191201142220318539824) (lf 6241624097)) (node (lf 8523341879) (lf 1035930176393625658) (lf 8523341879) (lf 8523341879)) (node (lf 122610379350171) (lf 1022425977131155478) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121147495) (lf 8191183109130111352846) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1204363) (lf 3195149) (lf 6493947550754970746902) (lf 1204363)) (node (lf 7046897705) (lf 139646433361925) (lf 8191345275000580702288) (lf 7046897705)) (node (lf 15638012101) (lf 1035941172046774350) (lf 15638012101) (lf 15638012101)) (node (lf 53332689952801) (lf 1022431477239513148) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81000834017446539126980612) (lf 3490125) (lf 6789122479731647971354) (lf 81000834017446539126980612)) (node (lf 1071961176328683662) (lf 1135001672419770412) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 113813078204559) (lf 9372081014206750490710) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129454243941) (lf 5903651734897633214476) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1677910037) (lf 3187075) (lf 8560081971703559094304) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 7896125300132025040954) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 1022424876948422668) (lf 119311441748167) (lf 119311441748167)) (node (lf 1958119) (lf 8191020979543525720078) (lf 1958119) (lf 1958119))) (node (node (lf 6375612431) (lf 112159246712908) (lf 7969840217733447778360) (lf 6375612431)) (node (lf 12685090993) (lf 1008918473160163404) (lf 12685090993) (lf 12685090993)) (node (lf 68725718605909) (lf 1022424877887946778) (lf 68725718605909) (lf 68725718605909)) (node (lf 8121147481) (lf 8191327224318187470862) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 122887) (lf 3309861) (lf 7231844335302459260950) (lf 122887)) (node (lf 11611234467) (lf 7527091331768779194412) (lf 11611234467) (lf 11611234467)) (node (lf 14698520779) (lf 1026940568519524436) (lf 14698520779) (lf 14698520779)) (node (lf 123710025179297) (lf 1022439174357893188) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 2214731791) (lf 3539287) (lf 7969786158045244817434) (lf 2214731791)) (node (lf 1466531) (lf 8486421108292781178934) (lf 1466531) (lf 1466531)) (node (lf 101553310987325458780586000) (lf 1144034160576233562) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 893003) (lf 7674566187574735667212) (lf 893003) (lf 893003))) (node (node (lf 14563877013) (lf 3309953) (lf 8191210140623480274976) (lf 14563877013)) (node (lf 33539064422427) (lf 963872580610719802) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777753) (lf 1022421578547707918) (lf 1777753) (lf 1777753)) (node (lf 974947) (lf 6125012664882062114830) (lf 974947) (lf 974947))) (node (node (lf 1318945) (lf 8926396500) (lf 8191327247407931654200) (lf 1318945)) (node (lf 8338874188302428700867) (lf 981896876469731404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890977997) (lf 1022424878290599968) (lf 123709890977997) (lf 123709890977997)) (node (lf 2072701) (lf 6789095454835348815892) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598041) (lf 3424567) (lf 8191147084731138834454) (lf 598041)) (node (lf 90673421238059478307651620) (lf 7896125292435443646508) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114897932) (lf 126451891093588) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859779) (lf 1044959923018727518) (lf 1859779) (lf 1859779))) (node (node (lf 11879587985) (lf 3514795) (lf 8560136011600552755226) (lf 11879587985)) (node (lf 1098981675520901284) (lf 8412679167994082541622) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 5839167571) (lf 9372081019704308629600) (lf 5839167571) (lf 5839167571)) (node (lf 1958059) (lf 8117396131735627300876) (lf 1958059) (lf 1958059))) (node (node (lf 981886983751221386) (lf 1026920779524898870) (lf 8191345248612301635616) (lf 981886983751221386)) (node (lf 8389107771) (lf 8412697184591615311930) (lf 8389107771) (lf 8389107771)) (node (lf 123159866687688) (lf 1022421578950361108) (lf 123159866687688) (lf 123159866687688)) (node (lf 1859795) (lf 7231844330904412749838) (lf 1859795) (lf 1859795))) (node (node (lf 8338730055520019054755) (lf 1135024762163740677) (lf 8560226102284798001212) (lf 8338730055520019054755)) (node (lf 47834058006599) (lf 1135019264605814860) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510338127) (lf 1022438072698765348) (lf 6510338127) (lf 6510338127)) (node (lf 140204310257855) (lf 8191075026037589147668) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 286739) (lf 3260675) (lf 8117459186528457113620) (lf 286739)) (node (lf 15503646887) (lf 125351842578439) (lf 7969930297422576746566) (lf 15503646887)) (node (lf 5436416069) (lf 8412697195586731589710) (lf 5436416069) (lf 5436416069)) (node (lf 140202699612367) (lf 1022439173015715888) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 11476770955) (lf 3293509) (lf 8191246163922941165590) (lf 11476770955)) (node (lf 12819243151) (lf 981879284820557868) (lf 12819243151) (lf 12819243151)) (node (lf 52232238784527) (lf 8486529212276024311894) (lf 52232238784527) (lf 52232238784527)) (node (lf 108203214755541699262988326) (lf 8191020978444014092300) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5838921751) (lf 3441009) (lf 8560280126788628873242) (lf 5838921751)) (node (lf 135802505339063) (lf 9298185933928534933558) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726246480931749908) (lf 1022395190134030348) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 15906676909) (lf 8191327223218675843084) (lf 15906676909) (lf 15906676909))) (node (node (lf 6241624077) (lf 102263507779642) (lf 7674728336952530599984) (lf 6241624077)) (node (lf 1564855) (lf 102262635364410) (lf 1564855) (lf 1564855)) (node (lf 122610245001371) (lf 1022438071759241238) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523800663) (lf 7674701296663068655630) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597587) (lf 3293463) (lf 7231817313704694988822) (lf 1597587)) (node (lf 15637749927) (lf 138546787581957) (lf 8560289168072744091736) (lf 15637749927)) (node (lf 1663051) (lf 1135020364117508174) (lf 1663051) (lf 1663051)) (node (lf 53332555800609) (lf 1044959920737026108) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 918813498284261508) (lf 3490127) (lf 7305631313796454940698) (lf 918813498284261508)) (node (lf 1369155862660448272) (lf 9372080991117006307372) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 8781650092566125297862) (lf 1008926171352268890) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528037642343) (lf 6936669403027247153164) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214797333) (lf 3416479) (lf 7969822190140798730272) (lf 2214797333)) (node (lf 11511308765289750265880) (lf 8486421110491804434490) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 135804250415303) (lf 1022438071088152588) (lf 135804250415303) (lf 135804250415303)) (node (lf 7584211025) (lf 6493929531958414721038) (lf 7584211025) (lf 7584211025))) (node (node (lf 6375563287) (lf 981897977524863054) (lf 8117423177522647384120) (lf 6375563287)) (node (lf 855787295642878112) (lf 112158239785036) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 8389369947) (lf 1022435873004388378) (lf 8389369947) (lf 8389369947)) (node (lf 8121032761) (lf 5682272796012252938260) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1171591) (lf 3309863) (lf 8117288050842128351254) (lf 1171591)) (node (lf 1532075) (lf 8412535047308448284716) (lf 1532075) (lf 1532075)) (node (lf 13893197963) (lf 1144034160575987796) (lf 13893197963) (lf 13893197963)) (node (lf 123709890896033) (lf 1022438074980466758) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 3288473613) (lf 3277145) (lf 6936804518712649908250) (lf 3288473613)) (node (lf 12282388627) (lf 8265069186607118663734) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573325) (lf 1026943868396666976) (lf 123709085573325) (lf 123709085573325)) (node (lf 909355) (lf 8560009903114404757516) (lf 909355) (lf 909355))) (node (node (lf 7969822190145161576596) (lf 1035922479140667399) (lf 8560172043696106668064) (lf 7969822190145161576596)) (node (lf 94905178115550791936065562) (lf 102262635135034) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 48934106603545) (lf 1022435872199081998) (lf 48934106603545) (lf 48934106603545)) (node (lf 679987) (lf 7010456380421731205134) (lf 679987) (lf 679987))) (node (node (lf 6509830161) (lf 139646903238740) (lf 7231979464182001549372) (lf 6509830161)) (node (lf 55531042086981) (lf 8486511192379956658252) (lf 55531042086981) (lf 55531042086981)) (node (lf 123160135155916) (lf 1022438072430329888) (lf 123160135155916) (lf 123160135155916)) (node (lf 114852565098911132447113276) (lf 7969687075554907602964) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1253511) (lf 3211577) (lf 7674674279463350894614) (lf 1253511)) (node (lf 97318390292621) (lf 9371864818334892130348) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 139646433362004) (lf 130306155323589) (lf 130306155323589)) (node (lf 107598678076773038304280644) (lf 6493893502061884063756) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1812127763) (lf 3457381) (lf 8191210137324945391642) (lf 1812127763)) (node (lf 1098981675520786580) (lf 9371909859828724056118) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 6107619411) (lf 125352379547748) (lf 6107619411) (lf 6107619411)) (node (lf 2056363) (lf 7674692288364302270476) (lf 2056363) (lf 2056363))) (node (node (lf 6241394715) (lf 100063074762759) (lf 6789194543922755797030) (lf 6241394715)) (node (lf 16980091067) (lf 9298140900131284402234) (lf 16980091067) (lf 16980091067)) (node (lf 1008925627905540248) (lf 1022435872601735188) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2007157) (lf 8117288046444081840142) (lf 2007157) (lf 2007157))) (node (node (lf 10773096719422698307588) (lf 119854284357639) (lf 8191345264005464424508) (lf 10773096719422698307588)) (node (lf 98531217821732469624815622) (lf 9372081008709192351820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6376087639) (lf 1022418281623388198) (lf 6376087639) (lf 6376087639)) (node (lf 1148555360443547838) (lf 8117360107336654782484) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 8560226080294565445652) (lf 1138821)) (node (lf 3288670247) (lf 126452897808486) (lf 8191327255104513048646) (lf 3288670247)) (node (lf 7047094345) (lf 9298140911126400680014) (lf 7047094345) (lf 7047094345)) (node (lf 1144037465621479630) (lf 1022424879901212728) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 13624270987) (lf 3227975) (lf 8117540252421261557782) (lf 13624270987)) (node (lf 12819161231) (lf 1008900882047959084) (lf 12819161231) (lf 12819161231)) (node (lf 100949364644900102929432590) (lf 1035945569556414550) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 135805324288199) (lf 6124994649384040972300) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 118209782161559) (lf 3391859) (lf 8117306070738196004896) (lf 118209782161559)) (node (lf 135802505322663) (lf 9298194941127789690934) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232775720983) (lf 1022405085738827788) (lf 52232775720983) (lf 52232775720983)) (node (lf 7584211047) (lf 5534689832924518449166) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214813719) (lf 1144016568860000314) (lf 8191246178216592326704) (lf 2214813719)) (node (lf 17114325179) (lf 1144016568390189114) (lf 17114325179) (lf 17114325179)) (node (lf 9224362949183415074970) (lf 1022405086678351898) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 7986667575) (lf 8560145012202737745934) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 172037) (lf 3408159) (lf 8117261029244364079126) (lf 172037)) (node (lf 12416589993) (lf 139646433427461) (lf 12416589993) (lf 12416589993)) (node (lf 5167996939) (lf 1008923970718318676) (lf 5167996939) (lf 5167996939)) (node (lf 6510288977) (lf 1022435875420307518) (lf 6510288977) (lf 6510288977))) (node (node (lf 1171471) (lf 3375445) (lf 8191075029336124031002) (lf 1171471)) (node (lf 1450129) (lf 837769593765707830) (lf 1450129) (lf 1450129)) (node (lf 8781650092566125265038) (lf 1026940569861783642) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 108807751488355205487591464) (lf 8117261023746805940236) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5972959257) (lf 3539325) (lf 7674692299359418548256) (lf 5972959257)) (node (lf 12416639145) (lf 927843783457488954) (lf 12416639145) (lf 12416639145)) (node (lf 122609976533143) (lf 1022398488803180558) (lf 122609976533143) (lf 122609976533143)) (node (lf 7584161873) (lf 7231799294908138962958) (lf 7584161873) (lf 7584161873))) (node (node (lf 4228046863) (lf 113258624122958) (lf 7674737348549831868472) (lf 4228046863)) (node (lf 104465954111648) (lf 8265105227498765598796) (lf 104465954111648) (lf 104465954111648)) (node (lf 68725987057741) (lf 1022439171539320858) (lf 68725987057741) (lf 68725987057741)) (node (lf 1024123) (lf 7010438369321756573716) (lf 1024123) (lf 1024123)))) (node (node (node (lf 139271) (lf 3457325) (lf 6936723451720333836310) (lf 139271)) (node (lf 1417261) (lf 7527109346167288709164) (lf 1417261) (lf 1417261)) (node (lf 51132727140421) (lf 123153356161108) (lf 51132727140421) (lf 51132727140421)) (node (lf 1013431976714764448) (lf 1022438075651555408) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 5436219409) (lf 3391835) (lf 8191183115727181119514) (lf 5436219409)) (node (lf 12685090981) (lf 9298086854736732602422) (lf 12685090981) (lf 12685090981)) (node (lf 123709085556881) (lf 1035951067651424352) (lf 123709085556881) (lf 123709085556881)) (node (lf 109412288176133264657432618) (lf 8117315066942334484492) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 6107389979) (lf 1144008871808172039) (lf 8191246169420499304480) (lf 6107389979)) (node (lf 103916399648923) (lf 8265105217603160948794) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426865689) (lf 1022399588717477908) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007267) (lf 7969687072256372719630) (lf 2007267) (lf 2007267))) (node (node (lf 2617548835) (lf 1008923970718318597) (lf 8560145037491505184828) (lf 2617548835)) (node (lf 125907840311491) (lf 9371954907919625748556) (lf 125907840311491) (lf 125907840311491)) (node (lf 138553499295948) (lf 1022408385884373028) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139548160517701820) (lf 6125039689778361270292) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1253509) (lf 3326265) (lf 7305757412386998288406) (lf 1253509)) (node (lf 97318390243469) (lf 981879282807242796) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 8265123247394833252438) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307766132901) (lf 5534689831825006821388) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14161191059) (lf 3408231) (lf 8191237158922709663770) (lf 14161191059)) (node (lf 31339772698647) (lf 981884782378696758) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134467) (lf 1144039658134372452) (lf 14430134467) (lf 14430134467)) (node (lf 7584194661) (lf 8560136003903971360780) (lf 7584194661) (lf 7584194661))) (node (node (lf 4093861901) (lf 1144014369836744758) (lf 8117396146029278461990) (lf 4093861901)) (node (lf 1548461) (lf 1008908579166224442) (lf 1548461) (lf 1548461)) (node (lf 52232909840411) (lf 1022401787874983958) (lf 52232909840411) (lf 52232909840411)) (node (lf 8389566565) (lf 7010555459613533536270) (lf 8389566565) (lf 8389566565))) (node (node (lf 15369347237) (lf 1135026961925505114) (lf 8191246185913173721150) (lf 15369347237)) (node (lf 127008023044291) (lf 113257214541902) (lf 127008023044291) (lf 127008023044291)) (node (lf 69825364418639) (lf 1022425978204897318) (lf 69825364418639) (lf 69825364418639)) (node (lf 8523849841) (lf 7969822183543728963604) (lf 8523849841) (lf 8523849841))))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 8191345242015231868948) (lf 1138823)) (node (lf 3825541157) (lf 138546787516421) (lf 8560289158177139441734) (lf 3825541157)) (node (lf 14564270279) (lf 9371954909019137376334) (lf 14564270279) (lf 14564270279)) (node (lf 53332690018385) (lf 1022438074040942648) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1155085) (lf 3375437) (lf 8560289131788860375062) (lf 1155085)) (node (lf 1071961176731369638) (lf 1026915280557473836) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 122609573945543) (lf 1135024762163953750) (lf 122609573945543) (lf 122609573945543)) (node (lf 9076870068535266394310) (lf 7674521151578461880332) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7896026202252887867526) (lf 3539315) (lf 7010555469509138186272) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 1135007169977974838) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 1022418279878557708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7449927759) (lf 6936642382528994508814) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214780943) (lf 963882479503720524) (lf 8191345257408394657840) (lf 2214780943)) (node (lf 12819341473) (lf 927853681478058060) (lf 12819341473) (lf 12819341473)) (node (lf 53332555817037) (lf 1022418280818081818) (lf 53332555817037) (lf 53332555817037)) (node (lf 16577781975) (lf 8117504219226196017166) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1220741) (lf 3522847) (lf 6493974572352735019030) (lf 1220741)) (node (lf 3959791659) (lf 1144052852273938437) (lf 3959791659) (lf 3959791659)) (node (lf 6107521091) (lf 117655797940308) (lf 6107521091) (lf 6107521091)) (node (lf 123710025212121) (lf 1022425980218163268) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 13892706443) (lf 3408215) (lf 7010510430214329516058) (lf 13892706443)) (node (lf 3959840803) (lf 7896125297933001785398) (lf 3959840803) (lf 3959840803)) (node (lf 62127843434573) (lf 119854821408858) (lf 62127843434573) (lf 62127843434573)) (node (lf 1049465172316979368) (lf 6493974566855176880140) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12416393367) (lf 3441023) (lf 8560136014899087638560) (lf 12416393367)) (node (lf 1531963) (lf 927843785336537146) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 1022407284896333838) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 111225344864161882050265136) (lf 8117243010447808053262) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10551960982613844508694) (lf 119855693643860) (lf 8560181064089500958776) (lf 10551960982613844508694)) (node (lf 13624713411) (lf 9298122895628379537484) (lf 13624713411) (lf 13624713411)) (node (lf 6241820749) (lf 1022413883174158368) (lf 6241820749) (lf 6241820749)) (node (lf 2072827) (lf 8191029990041315360788) (lf 2072827) (lf 2072827)))) (node (node (node (lf 204817) (lf 3244337) (lf 8191102048734865047574) (lf 204817)) (node (lf 26941055082509) (lf 837764096207568940) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 125351842578516) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 827491) (lf 1022439175700070488) (lf 827491) (lf 827491))) (node (node (lf 14026940559) (lf 3539291) (lf 7674692296060883664922) (lf 14026940559)) (node (lf 16443187349) (lf 100063611879478) (lf 16443187349) (lf 16443187349)) (node (lf 1008921229322190992) (lf 1135030259722092640) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1941707) (lf 8560081960708442816524) (lf 1941707) (lf 1941707))) (node (node (lf 102264984453258) (lf 100064484294710) (lf 8560226086891635212320) (lf 102264984453258)) (node (lf 9224227823600260169882) (lf 963872582892437562) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103972048137830297584074776) (lf 1022408384810631188) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023635) (lf 6493974567954688507918) (lf 2023635) (lf 2023635))) (node (node (lf 11208532131) (lf 117656804786262) (lf 8117459208518689669180) (lf 11208532131)) (node (lf 1026930679425286276) (lf 9371972922318135263308) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69825498701915) (lf 1022421580024102948) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523735103) (lf 7010483405318030360596) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1384593) (lf 3473723) (lf 7674701301061115166742) (lf 1384593)) (node (lf 6936768500368374268044) (lf 1144008871808499756) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117504253868195217548) (lf 9298140915524447191126) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9003074085041039229092) (lf 6493920523659648335884) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 12013756563) (lf 3309929) (lf 7969930273233320935450) (lf 12013756563)) (node (lf 34638307581975) (lf 8486511180285328752694) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972369429) (lf 1144040757645934694) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389501029) (lf 7969876222341210996748) (lf 8389501029) (lf 8389501029))) (node (node (lf 4093911061) (lf 963872583764852794) (lf 8117396151526836600880) (lf 4093911061)) (node (lf 1564735) (lf 1026922977138868282) (lf 1564735) (lf 1564735)) (node (lf 104576584816600607743361050) (lf 1022413882503069718) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2072821) (lf 8560081961807954444302) (lf 2072821) (lf 2072821))) (node (node (lf 10846928731713944436742) (lf 123152819290117) (lf 8191345265104976052286) (lf 10846928731713944436742)) (node (lf 8486466154191170060422) (lf 8043744299713359953998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025195735) (lf 1044959919260631078) (lf 123710025195735) (lf 123710025195735)) (node (lf 8523751521) (lf 7674692292762348781588) (lf 8523751521) (lf 8523751521)))))) (node (node (node (node (node (lf 548869) (lf 1729450434685173856) (lf 8117423157731438084116) (lf 548869)) (node (lf 12282290339) (lf 1144037459715145824) (lf 8191345268403510935620) (lf 12282290339)) (node (lf 5436416071) (lf 963883578008715342) (lf 5436416071) (lf 5436416071)) (node (lf 140202833862863) (lf 1022431476434206768) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 7379454317793767374980) (lf 3178821) (lf 8191237156723686408214) (lf 7379454317793767374980)) (node (lf 11879669903) (lf 963864886311043116) (lf 11879669903) (lf 11879669903)) (node (lf 1695823) (lf 1008923972329013334) (lf 1695823) (lf 1695823)) (node (lf 108203214782563847118798918) (lf 7674512144379207122956) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10268876947) (lf 3506539) (lf 8191327230915257237530) (lf 10268876947)) (node (lf 101717107957911) (lf 8486529194683838267446) (lf 101717107957911) (lf 101717107957911)) (node (lf 51132995510293) (lf 139646433427568) (lf 51132995510293) (lf 51132995510293)) (node (lf 7315497005) (lf 8191291194421656813580) (lf 7315497005) (lf 7315497005))) (node (node (lf 4093812749) (lf 1035930175722176517) (lf 8560136023695180660784) (lf 4093812749)) (node (lf 12819325111) (lf 1035930176930496570) (lf 12819325111) (lf 12819325111)) (node (lf 121510733439131) (lf 1022431474689376278) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121147479) (lf 7010609502809062080526) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1335435) (lf 3162391) (lf 6789095455934860443670) (lf 1335435)) (node (lf 11342766245) (lf 139646903238768) (lf 8560280156475442823248) (lf 11342766245)) (node (lf 14564335817) (lf 113257751642190) (lf 14564335817) (lf 14564335817)) (node (lf 6510338081) (lf 1022435875286089788) (lf 6510338081) (lf 6510338081))) (node (node (lf 112711552835723) (lf 3408207) (lf 6936696432321592819738) (lf 112711552835723)) (node (lf 1450033) (lf 1144008871808729132) (lf 1450033) (lf 1450033)) (node (lf 122609439694991) (lf 8412724223781565628506) (lf 122609439694991) (lf 122609439694991)) (node (lf 66527500755045) (lf 6125012663782550487052) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214797335) (lf 3219847) (lf 6936804522011184791584) (lf 2214797335)) (node (lf 1515577) (lf 8043699252721969889338) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 1022425976460066828) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114718415) (lf 5682272792713718054926) (lf 17114718415) (lf 17114718415))) (node (node (lf 6375858209) (lf 1135019265344110668) (lf 8117414170323392626744) (lf 6375858209)) (node (lf 12685090977) (lf 1026932871938080844) (lf 12685090977) (lf 12685090977)) (node (lf 6241869909) (lf 1022425977399590938) (lf 6241869909) (lf 6241869909)) (node (lf 8121131097) (lf 8191345238716696985614) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 188423) (lf 3162407) (lf 7305631311597431685142) (lf 188423)) (node (lf 12550774955) (lf 819749695819005996) (lf 12550774955) (lf 12550774955)) (node (lf 13758980235) (lf 119854284357716) (lf 13758980235) (lf 13758980235)) (node (lf 123710025113761) (lf 1044959921273897028) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 3288473615) (lf 3178841) (lf 8117360110635189665818) (lf 3288473615)) (node (lf 1466515) (lf 918834387058524214) (lf 1466515) (lf 1466515)) (node (lf 101553901283135817486237712) (lf 9372081016405773746266) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 892971) (lf 7969714092754625363980) (lf 892971) (lf 892971))) (node (node (lf 12416458905) (lf 819749693805658119) (lf 8560145022098342395936) (lf 12416458905)) (node (lf 94905178124558541550665770) (lf 1008908577555513402) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287348821) (lf 1022424877082640398) (lf 53332287348821) (lf 53332287348821)) (node (lf 974899) (lf 6493947546356924235790) (lf 974899) (lf 974899))) (node (node (lf 270361) (lf 9060614228) (lf 8560262128882793775160) (lf 270361)) (node (lf 1613893) (lf 981896877006602316) (lf 1613893) (lf 1613893)) (node (lf 139103322218715) (lf 1022425977802244128) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389566557) (lf 6936669407425293664276) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 598057) (lf 3473719) (lf 8560081966206000955414) (lf 598057)) (node (lf 90673421238059478307651596) (lf 8043699245025388494892) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082829) (lf 1135033558256894036) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859747) (lf 5460875833932270125068) (lf 1859747) (lf 1859747))) (node (node (lf 14027071633) (lf 3375461) (lf 7674701303260138422298) (lf 14027071633)) (node (lf 1098981675520901268) (lf 963870383332311094) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 6107603027) (lf 1035953266674679908) (lf 6107603027) (lf 6107603027)) (node (lf 1859787) (lf 8560117989505461846028) (lf 1859787) (lf 1859787))) (node (node (lf 2214813717) (lf 1035927978779656246) (lf 8560289137286418513952) (lf 2214813717)) (node (lf 8389107757) (lf 8486484160886587736122) (lf 8389107757) (lf 8389107757)) (node (lf 1008925627905540248) (lf 1022424877485293588) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1859763) (lf 7305631307199385174030) (lf 1859763) (lf 1859763))) (node (node (lf 1351717) (lf 1135024762902249558) (lf 8117540273311982485564) (lf 1351717)) (node (lf 56630687948871) (lf 1144026463994773580) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523620447) (lf 1022439172210409508) (lf 8523620447) (lf 8523620447)) (node (lf 140203773386943) (lf 8560009907512451268628) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 548883) (lf 3293443) (lf 8191246162823429537812) (lf 548883)) (node (lf 8486322021408760414342) (lf 125353386180708) (lf 8117504250012521594950) (lf 8486322021408760414342)) (node (lf 5973286981) (lf 8486484171881704013902) (lf 5973286981) (lf 5973286981)) (node (lf 140202699579599) (lf 1044959919931719728) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 13624254603) (lf 3342661) (lf 8117504223624242528278) (lf 13624254603)) (node (lf 16040468623) (lf 9298140892434703007788) (lf 16040468623) (lf 16040468623)) (node (lf 52232104501263) (lf 1026938370301657174) (lf 52232104501263) (lf 52232104501263)) (node (lf 108203214782563297027211302) (lf 8559955859918876213260) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 84023517546404981246148614) (lf 3457393) (lf 8560289133987883630618) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 9371972910223507357750) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400518164) (lf 1022398488668962828) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980484301) (lf 8560262104693537964044) (lf 16980484301) (lf 16980484301))) (node (node (lf 10478164998020239933460) (lf 102263641997370) (lf 8117450194722365145136) (lf 10478164998020239933460)) (node (lf 17114325175) (lf 1135009369001164858) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675210) (lf 1022439171270885398) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523800631) (lf 7969849201842958352398) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1597603) (lf 3326231) (lf 7305604289999667413014) (lf 1597603)) (node (lf 11879653541) (lf 138547391594616) (lf 8560289170271767347292) (lf 11879653541)) (node (lf 5302231115) (lf 1144027563506466894) (lf 5302231115) (lf 5302231115)) (node (lf 6510321745) (lf 1022424880303865918) (lf 6510321745) (lf 6510321745))) (node (node (lf 7527046280383705464964) (lf 3178833) (lf 7674566195271317061658) (lf 7527046280383705464964)) (node (lf 11216124826914660876304) (lf 7527109351664846848054) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8191291231262545068174) (lf 9298167939321234718810) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528037642341) (lf 7010456379322219577356) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3825410069) (lf 3441021) (lf 8117396142730743578656) (lf 3825410069)) (node (lf 11511308765289750265880) (lf 918836586081779770) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 119311441649815) (lf 1130524462145044492) (lf 119311441649815) (lf 119311441649815)) (node (lf 7584210993) (lf 6789077437138304417806) (lf 7584210993) (lf 7584210993))) (node (node (lf 4228079631) (lf 1008919575289135182) (lf 8560145035292481929272) (lf 4228079631)) (node (lf 104466222612656) (lf 1135019264605585484) (lf 104466222612656) (lf 104466222612656)) (node (lf 53332555767885) (lf 990876587061379098) (lf 53332555767885) (lf 53332555767885)) (node (lf 8120901689) (lf 5903633724897170210836) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1237127) (lf 3375405) (lf 8191075027137100775446) (lf 1237127)) (node (lf 1400971) (lf 819749697698054188) (lf 1400971) (lf 1400971)) (node (lf 14698504387) (lf 1026943867054456916) (lf 14698504387) (lf 14698504387)) (node (lf 123709622460577) (lf 1022439174492110918) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 5435957261) (lf 3293529) (lf 7010591495007622332442) (lf 5435957261)) (node (lf 12550824099) (lf 8412643139197063512118) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573321) (lf 9298185957018279116896) (lf 123709085573321) (lf 123709085573321)) (node (lf 811083) (lf 7231862344203410636812) (lf 811083) (lf 811083))) (node (node (lf 1269787) (lf 94565516541959) (lf 7674737335355692335136) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 1135009369000935482) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526963769431) (lf 1022438071222370318) (lf 66526963769431) (lf 66526963769431)) (node (lf 111830139851395718072385586) (lf 7231817309306648477710) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 15100813465) (lf 139647037456468) (lf 7969849227131725791292) (lf 15100813465)) (node (lf 97926090784102505085681668) (lf 1008918474234003532) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 138553499295962) (lf 1130524463487221792) (lf 138553499295962) (lf 138553499295962)) (node (lf 1139548161054703836) (lf 8117261028144852451348) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1384583) (lf 3227961) (lf 8117396137233185439766) (lf 1384583)) (node (lf 95119232770189) (lf 7896134299634698403884) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 138546787582036) (lf 114912724033677) (lf 114912724033677)) (node (lf 107598678076773038304280612) (lf 7674485122781442850828) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10134659219) (lf 3506533) (lf 8560145018799807512602) (lf 10134659219)) (node (lf 1499191) (lf 8265123229802647207990) (lf 1499191) (lf 1499191)) (node (lf 6107586627) (lf 1135032458745348196) (lf 6107586627) (lf 6107586627)) (node (lf 1663147) (lf 7969840193544191967244) (lf 1663147) (lf 1663147))) (node (node (lf 1812111373) (lf 100064618741814) (lf 8560081975002093977638) (lf 1812111373)) (node (lf 12685107373) (lf 9371927876426256826426) (lf 12685107373) (lf 12685107373)) (node (lf 123159866572952) (lf 1022438071625023508) (lf 123159866572952) (lf 123159866572952)) (node (lf 8389599349) (lf 8191075022739054264334) (lf 8389599349) (lf 8389599349))) (node (node (lf 10773348921001831055364) (lf 119855828041818) (lf 8560280145480326545468) (lf 10773348921001831055364)) (node (lf 118210990497987) (lf 963883575726997582) (lf 118210990497987) (lf 118210990497987)) (node (lf 69825364451407) (lf 1022420480646676518) (lf 69825364451407) (lf 69825364451407)) (node (lf 1148555359906676926) (lf 8560081965106489327636) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 8117540251321749930004) (lf 1204357)) (node (lf 3825541159) (lf 126452763656294) (lf 8560262136579375169606) (lf 3825541159)) (node (lf 7047159881) (lf 9371927887421373104206) (lf 7047159881) (lf 7047159881)) (node (lf 1144037465621446862) (lf 1022425979412856888) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 11476885643) (lf 3260743) (lf 8191327228716233981974) (lf 11476885643)) (node (lf 16040386703) (lf 1008900882584829996) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644899552838074382) (lf 1035945570093285462) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 135805324288167) (lf 6936651388628737638412) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 118209782145171) (lf 3424627) (lf 6494001599448057430048) (lf 118209782145171)) (node (lf 135802505322647) (lf 100063612108854) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106488855) (lf 1022407284762116108) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523751535) (lf 5682263785514463297550) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214813711) (lf 927853682484691020) (lf 8117504237917893689392) (lf 2214813711)) (node (lf 17114325175) (lf 9372080998813587701818) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956382669815962) (lf 1022407285701640218) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114783975) (lf 8560172033800502018062) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 303109) (lf 3440927) (lf 8191048005539336503318) (lf 303109)) (node (lf 15637815465) (lf 139646903238776) (lf 15637815465) (lf 15637815465)) (node (lf 5302214723) (lf 1026938369496236116) (lf 5302214723) (lf 5302214723)) (node (lf 53332287299617) (lf 990896378270679102) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 5301739535) (lf 3391829) (lf 8560009910810986151962) (lf 5301739535)) (node (lf 11879686289) (lf 837769594302578742) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092016033906830) (lf 9298185953719744233562) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 128108541542600) (lf 8191048000041778364428) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5973155865) (lf 3359103) (lf 7969840204539308245024) (lf 5973155865)) (node (lf 12416639129) (lf 7896134307331279798330) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068439) (lf 1022399588314824718) (lf 135804653068439) (lf 135804653068439)) (node (lf 7584161841) (lf 7305586271203111387150) (lf 7584161841) (lf 7584161841))) (node (node (lf 6375530511) (lf 1144027564110495822) (lf 7969885253729721565240) (lf 6375530511)) (node (lf 103366442483872) (lf 8486466156383682871372) (lf 103366442483872) (lf 103366442483872)) (node (lf 6510321741) (lf 1044959918455324698) (lf 6510321741) (lf 6510321741)) (node (lf 1040507) (lf 7674521155976508391444) (lf 1040507) (lf 1040507)))) (node (node (node (lf 204807) (lf 3506477) (lf 7674593214670058078230) (lf 204807)) (node (lf 26941055131685) (lf 837764094328520748) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 1135030259721961556) (lf 44535388872717) (lf 44535388872717)) (node (lf 1013431976714698912) (lf 1022439175163199568) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 9731956877) (lf 3440987) (lf 7010609509406131847194) (lf 9731956877)) (node (lf 12685090965) (lf 9371873831031705026614) (lf 12685090965) (lf 12685090965)) (node (lf 1008921229322191048) (lf 9298194964217533874272) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1958125) (lf 7231916387398939181068) (lf 1958125) (lf 1958125))) (node (node (lf 6107389979) (lf 837769595174993974) (lf 7969930276531855818784) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 8412679170193105797178) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103972048137830297584173128) (lf 1022401787740766228) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2007251) (lf 8117261024846317568014) (lf 2007251) (lf 2007251))) (node (node (lf 2885984291) (lf 1008923973335646294) (lf 8117450201319434911804) (lf 2885984291)) (node (lf 125907840344261) (lf 8486529206778466173004) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826911) (lf 1022413883442593828) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 6493974571253223391252) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1384581) (lf 3359035) (lf 7969840199041750106134) (lf 1384581)) (node (lf 103915728511117) (lf 1008900880974118956) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793800333) (lf 8412697199984778100822) (lf 121509793800333) (lf 121509793800333)) (node (lf 134705812644037) (lf 5682263784414951669772) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10403111059) (lf 3424615) (lf 7969885237237047148570) (lf 10403111059)) (node (lf 65424767508503) (lf 9298140897932261146678) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134419) (lf 9372081021903331885156) (lf 14430134419) (lf 14430134419)) (node (lf 8389533805) (lf 7969849200743446724620) (lf 8389533805) (lf 8389533805))) (node (node (lf 6241345549) (lf 927843786745823290) (lf 8560118003799113007142) (lf 6241345549)) (node (lf 2072765) (lf 9298167921729048674362) (lf 2072765) (lf 2072765)) (node (lf 104576584825608357357961290) (lf 1022405086409916438) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389566549) (lf 7674638246268285353998) (lf 8389566549) (lf 8389566549))) (node (node (lf 8412490009117514285188) (lf 1144034161180262490) (lf 8191291221909447508030) (lf 8412490009117514285188)) (node (lf 127008023109831) (lf 113257751412814) (lf 127008023109831) (lf 127008023109831)) (node (lf 6376054863) (lf 1022431475763118118) (lf 6376054863) (lf 6376054863)) (node (lf 8523849825) (lf 8117396136133673811988) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1204359) (lf 3260681) (lf 8560280123490093989908) (lf 1204359)) (node (lf 7046766629) (lf 138547391594608) (lf 8117540284307098763344) (lf 7046766629)) (node (lf 15638012103) (lf 1026933972255146062) (lf 15638012103) (lf 15638012103)) (node (lf 6510338137) (lf 1044959920468590648) (lf 6510338137) (lf 6510338137))) (node (node (lf 3020038157) (lf 3391821) (lf 6051252716781923729434) (lf 3020038157)) (node (lf 1071953479747289230) (lf 1026915281094344748) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131405666967751) (lf 1144031961552912470) (lf 131405666967751) (lf 131405666967751)) (node (lf 9076870068535266394278) (lf 7969669056758351577100) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 963870386017198214) (lf 3252619) (lf 7674638256163890004000) (lf 963870386017198214)) (node (lf 9076653869361651925142) (lf 1144014369366933558) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 846753702403866636) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523735119) (lf 7010429358823966933006) (lf 8523735119) (lf 8523735119))) (node (node (lf 4228128791) (lf 981896878013235276) (lf 8560280138883256778800) (lf 4228128791)) (node (lf 12819308721) (lf 9371873843126332932172) (lf 12819308721) (lf 12819308721)) (node (lf 68725987057755) (lf 846761398985261082) (lf 68725987057755) (lf 68725987057755)) (node (lf 16577781943) (lf 8191291195521168441358) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1351813) (lf 3178789) (lf 6789122477532624715798) (lf 1351813)) (node (lf 3959775267) (lf 1144052852743716988) (lf 3959775267) (lf 3959775267)) (node (lf 6107521035) (lf 1135024762163740756) (lf 6107521035) (lf 6107521035)) (node (lf 123710025212113) (lf 1022431477776384068) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 927820697673220230) (lf 3424599) (lf 8117315074638915878938) (lf 927820697673220230)) (node (lf 3959840787) (lf 8043699250522946633782) (lf 3959840787) (lf 3959840787)) (node (lf 62127843434513) (lf 1135026961187209306) (lf 62127843434513) (lf 62127843434513)) (node (lf 128108541313192) (lf 6789122472035066576908) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 14563877015) (lf 3473791) (lf 7674701306558673305632) (lf 14563877015)) (node (lf 34638710399027) (lf 927843785873408058) (lf 34638710399027) (lf 34638710399027)) (node (lf 9076770979996205891734) (lf 1022408384407977998) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958563) (lf 8191029986742780477454) (lf 958563) (lf 958563))) (node (node (lf 10551960982613844508686) (lf 119855827861588) (lf 8117504242315940200504) (lf 10551960982613844508686)) (node (lf 14161584323) (lf 9371909871923351961676) (lf 14161584323) (lf 14161584323)) (node (lf 8389369941) (lf 1022418281220735008) (lf 8389369941) (lf 8389369941)) (node (lf 2089211) (lf 5903651739295679725588) (lf 2089211) (lf 2089211)))) (node (node (node (lf 335889) (lf 3260721) (lf 7010555464011580047382) (lf 335889)) (node (lf 33538393350157) (lf 837764096744439852) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344237589254090412032012) (lf 125352379449428) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 843875) (lf 1044959922616074328) (lf 843875) (lf 843875))) (node (node (lf 10805715085) (lf 3277149) (lf 7969840201240773361690) (lf 10805715085)) (node (lf 12684927125) (lf 1135007169977679926) (lf 12684927125) (lf 12684927125)) (node (lf 1008921229322158224) (lf 1144037459111051360) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1941675) (lf 6936804511016068513804) (lf 1941675) (lf 1941675))) (node (node (lf 119857170497674) (lf 963870384741597238) (lf 8117540257918819696672) (lf 119857170497674)) (node (lf 1548349) (lf 9298122885732774887482) (lf 1548349) (lf 1548349)) (node (lf 103972048137830297449857048) (lf 1022413882368851988) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2023603) (lf 6789122473134578204686) (lf 2023603) (lf 2023603))) (node (node (lf 12013838499) (lf 117655797940229) (lf 8191246184813662093372) (lf 12013838499)) (node (lf 1026932878448541828) (lf 1035940071998275660) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6510338139) (lf 1022424878559035428) (lf 6510338139) (lf 6510338139)) (node (lf 8523604031) (lf 7674566191972782178324) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1646737) (lf 3506491) (lf 7969849206241004863510) (lf 1646737)) (node (lf 8707709976289488486564) (lf 8043744281021662281772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 9371927891819419615318) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9003056068993060733092) (lf 6789068428839538032652) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14161240211) (lf 3359083) (lf 8117504225823265783834) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 1008906379606097974) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 46734814781461) (lf 1135033558257041510) (lf 46734814781461) (lf 46734814781461)) (node (lf 7315693645) (lf 8117450174931155845132) (lf 7315693645) (lf 7315693645))) (node (node (lf 6241394709) (lf 963872583899070522) (lf 8560118009296671146032) (lf 6241394709)) (node (lf 4228341815) (lf 1026922977675739194) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825607806998102042) (lf 1022418280549646358) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2007269) (lf 7305739393590442262542) (lf 2007269) (lf 2007269))) (node (node (lf 10847144904496058220550) (lf 123152819290119) (lf 7969930296323065118788) (lf 10847144904496058220550)) (node (lf 8486466157489772093574) (lf 8265105228598277226574) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123710025195727) (lf 1022418282294476848) (lf 123710025195727) (lf 123710025195727)) (node (lf 8389599345) (lf 7969840197942238478356) (lf 8389599345) (lf 8389599345)))))) (node (node (node (node (node (lf 90119) (lf 3162371) (lf 8117450179329202356244) (lf 90119)) (node (lf 15503515811) (lf 1035953267547095140) (lf 8560280149878373056580) (lf 15503515811)) (node (lf 5973286983) (lf 9298122896727891165262) (lf 5973286983) (lf 5973286983)) (node (lf 122610245099727) (lf 1022435874480783408) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 9597722763) (lf 3195205) (lf 7969885235038023893014) (lf 9597722763)) (node (lf 12819243175) (lf 8412697176895033917484) (lf 12819243175) (lf 12819243175)) (node (lf 52232238784583) (lf 9298167937122211463254) (lf 52232238784583) (lf 52232238784583)) (node (lf 108203214782563847118798886) (lf 7969660049559096819724) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 83572884127876) (lf 3539307) (lf 8560262112390119358490) (lf 83572884127876)) (node (lf 105015777091751) (lf 1026920778115612726) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632900) (lf 1144052852273938544) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980484325) (lf 8560226075896518934540) (lf 16980484325) (lf 16980484325))) (node (node (lf 6241296397) (lf 1035930177802911802) (lf 8117423173124600873008) (lf 6241296397)) (node (lf 1564859) (lf 9298194943326812946490) (lf 1564859) (lf 1564859)) (node (lf 121510733373595) (lf 1022435872735952918) (lf 121510733373595) (lf 121510733373595)) (node (lf 8121147447) (lf 8117414147233648443406) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597579) (lf 3211543) (lf 6936669408524805292054) (lf 1597579)) (node (lf 11879653543) (lf 139646433361927) (lf 8560289163674697580624) (lf 11879653543)) (node (lf 15638077641) (lf 1135020364117442638) (lf 15638077641) (lf 15638077641)) (node (lf 53332555800657) (lf 1022438074309378108) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 112711552868493) (lf 3440975) (lf 7010483408616565243930) (lf 112711552868493)) (node (lf 62125695672337) (lf 1135001672419835948) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609439662223) (lf 8486511200076538052698) (lf 122609439662223) (lf 122609439662223)) (node (lf 57731273498697) (lf 6493947545257412608012) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3825410071) (lf 3375485) (lf 7010591498306157215776) (lf 3825410071)) (node (lf 1405154423445192728) (lf 8265060181606887161914) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 135804653084887) (lf 1022431474018287628) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089199) (lf 5903633721598635327502) (lf 2089199) (lf 2089199))) (node (node (lf 1812127759) (lf 1144026464598868044) (lf 8560136028093227171896) (lf 1812127759)) (node (lf 12685025441) (lf 1035940071327039564) (lf 12685025441) (lf 12685025441)) (node (lf 68725718605901) (lf 936833391532834842) (lf 68725718605901) (lf 68725718605901)) (node (lf 66528305946681) (lf 8560280120191559106574) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 319495) (lf 3211559) (lf 7674566193072293806102) (lf 319495)) (node (lf 11611234443) (lf 8043600165833586163756) (lf 11611234443) (lf 11611234443)) (node (lf 13893198019) (lf 119854821228628) (lf 13893198019) (lf 13893198019)) (node (lf 123709890961617) (lf 1022431477910601798) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5435957263) (lf 3211609) (lf 8191147086930162090010) (lf 5435957263)) (node (lf 12550856883) (lf 918834387595395126) (lf 12550856883) (lf 12550856883)) (node (lf 101553901350691461298454544) (lf 8486529217773582450784) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 909411) (lf 8117288045344570212364) (lf 909411) (lf 909411))) (node (node (lf 14563942553) (lf 927836090298646572) (lf 8117450185926272122912) (lf 14563942553)) (node (lf 94905178124558541550665754) (lf 1035930175722389562) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106603593) (lf 1022425976594284558) (lf 48934106603593) (lf 48934106603593)) (node (lf 811091) (lf 6789095451536813932558) (lf 811091) (lf 811091))) (node (node (lf 270353) (lf 8926462036) (lf 8560280143281303289912) (lf 270353)) (node (lf 55530505150531) (lf 9298140910026889052236) (lf 55530505150531) (lf 55530505150531)) (node (lf 139103053766861) (lf 1022431475360464928) (lf 139103053766861) (lf 139103053766861)) (node (lf 8389566525) (lf 7010456383720266088468) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 79791760605869320014184452) (lf 3506487) (lf 6936804516513626652694) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 918828889500385324) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793849485) (lf 8053981268) (lf 121509793849485) (lf 121509793849485)) (node (lf 1876069) (lf 5682236762817187397644) (lf 1876069) (lf 1876069))) (node (node (lf 14027202705) (lf 3391845) (lf 7969849208440028119066) (lf 14027202705)) (node (lf 1098979476094877844) (lf 963870383869182006) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 5704933443) (lf 9298194966416557129828) (lf 5704933443) (lf 5704933443)) (node (lf 1859755) (lf 7010609501709550452748) (lf 1859755) (lf 1859755))) (node (node (lf 2214813709) (lf 100063074762757) (lf 7231970443788607258660) (lf 2214813709)) (node (lf 1548475) (lf 981886980865081402) (lf 1548475) (lf 1548475)) (node (lf 123159866687640) (lf 1022425976996937748) (lf 123159866687640) (lf 123159866687640)) (node (lf 1728691) (lf 7674566188674247294990) (lf 1728691) (lf 1728691))) (node (node (lf 55528357404707) (lf 1144031962157006934) (lf 8191327249606954909756) (lf 55528357404707)) (node (lf 98530627489893313900199942) (lf 1135019264605880396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 52232909938767) (lf 1044959919126413348) (lf 52232909938767) (lf 52232909938767)) (node (lf 1148555360443678942) (lf 8117315071340380995604) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 548899) (lf 3416479) (lf 8117504222524730900500) (lf 548899)) (node (lf 1384489) (lf 125353252028516) (lf 8560226107782356140102) (lf 1384489)) (node (lf 7047028805) (lf 981897975981359182) (lf 7047028805) (lf 7047028805)) (node (lf 1008928926708973774) (lf 1022420481854636088) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 10403045515) (lf 3162439) (lf 8191291199919214952470) (lf 10403045515)) (node (lf 11476983951) (lf 9371927868729675431980) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929465414) (lf 1026938370838528086) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 135805726957799) (lf 5682272791614206427148) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 100615582834835) (lf 3482023) (lf 6125057710773940551712) (lf 100615582834835)) (node (lf 135802102669463) (lf 1035927977370370102) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 1022399588180606988) (lf 1761367) (lf 1761367)) (node (lf 16980484269) (lf 8191345237617185357836) (lf 16980484269) (lf 16980484269))) (node (node (lf 10478164998020239933452) (lf 102263507845178) (lf 8560172052492199690288) (lf 10478164998020239933452)) (node (lf 2089151) (lf 1144016568390123578) (lf 2089151) (lf 2089151)) (node (lf 9224371956933029675162) (lf 1130525562327777302) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7986798679) (lf 8117423154432903200782) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 7158066364012550996100) (lf 3375389) (lf 7674539171474529533974) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 138546787581959) (lf 12416524453) (lf 12416524453)) (node (lf 5167996995) (lf 9372081009808703979598) (lf 5167996995) (lf 5167996995)) (node (lf 53332555735073) (lf 1022431477373730878) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 918828891447050372) (lf 3244369) (lf 7969714100451206758426) (lf 918828891447050372)) (node (lf 1450157) (lf 8264979114614571089974) (lf 1450157) (lf 1450157)) (node (lf 8781587041621250719886) (lf 9371954915616207143002) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 66527500738633) (lf 7674539165976971395084) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5972893717) (lf 3473789) (lf 8191183119025716002848) (lf 5972893717)) (node (lf 1405189058262794264) (lf 918836586618650682) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 135804250415255) (lf 1022439170599796748) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129856716849) (lf 6936651389728249266190) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6375563279) (lf 113258624057422) (lf 7969876246530466807864) (lf 6375563279)) (node (lf 104466222612640) (lf 1144026463994544204) (lf 104466222612640) (lf 104466222612640)) (node (lf 68725987057749) (lf 1022438072027676698) (lf 68725987057749) (lf 68725987057749)) (node (lf 66527500640313) (lf 6789077440436839301140) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1368199) (lf 3391789) (lf 8560009908611962896406) (lf 1368199)) (node (lf 12550758563) (lf 819749698234925100) (lf 12550758563) (lf 12550758563)) (node (lf 14698504331) (lf 1035951066443415636) (lf 14698504331) (lf 14698504331)) (node (lf 1013431976714764496) (lf 1044959921408114758) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3288604689) (lf 3342681) (lf 7969822186842263846938) (lf 3288604689)) (node (lf 12550824083) (lf 927841586313281590) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573265) (lf 9371972933313251541088) (lf 123709085573265) (lf 123709085573265)) (node (lf 811051) (lf 8117306059743079727116) (lf 811051) (lf 811051))) (node (node (lf 483355) (lf 94566926450732) (lf 7969885240535582031904) (lf 483355)) (node (lf 105016045559979) (lf 1144016568389894202) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526963769429) (lf 1022439170734014478) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023669) (lf 7305604285601620901902) (lf 2023669) (lf 2023669))) (node (node (lf 15100813457) (lf 981902372551442437) (lf 8117423179721670639676) (lf 15100813457)) (node (lf 97926681079912863791333380) (lf 1008918474770874444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1135030266232520908) (lf 1022439171941974048) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1139548161054703804) (lf 8191048004439824875540) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1646727) (lf 3277113) (lf 8191183113528157863958) (lf 1646727)) (node (lf 103915460059277) (lf 8412643133699505373228) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960662733) (lf 139646433427540) (lf 130306960662733) (lf 130306960662733)) (node (lf 107598678076771388835266596) (lf 8117206980551277395980) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403094675) (lf 3539301) (lf 7969876230037792391194) (lf 10403094675)) (node (lf 34638441930791) (lf 8412697182392592056374) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107586579) (lf 1144039658134306916) (lf 6107586579) (lf 6107586579)) (node (lf 9224444023323630321834) (lf 8117414146134136815628) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 4093861909) (lf 100064484589622) (lf 6936804525309719674918) (lf 4093861909)) (node (lf 16980091067) (lf 8486511182484352008250) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 1022439171136667668) (lf 1794139) (lf 1794139)) (node (lf 8121131109) (lf 8560009904213916385294) (lf 8121131109) (lf 8121131109))) (node (node (lf 11611218085) (lf 119855693889626) (lf 8191237178713918963774) (lf 11611218085)) (node (lf 118211393167559) (lf 981897974504915022) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087631) (lf 1022421580158320678) (lf 6376087631) (lf 6376087631)) (node (lf 9408965512754617893054) (lf 6936804515414115024916) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 8191327227616722354196) (lf 1335429)) (node (lf 7046766631) (lf 126452897874022) (lf 8191345269503022563398) (lf 7046766631)) (node (lf 13490512069) (lf 1008919574282502222) (lf 13490512069) (lf 13490512069)) (node (lf 1144036915530088654) (lf 1022431476971077688) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 13624369291) (lf 3293511) (lf 8560262110191096102934) (lf 13624369291)) (node (lf 16040583311) (lf 9371954890327439704108) (lf 16040583311) (lf 16040583311)) (node (lf 114912858300615) (lf 9298194958719975735382) (lf 114912858300615) (lf 114912858300615)) (node (lf 128108608413863) (lf 7010438364923710062604) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 819738705199775878) (lf 3473779) (lf 7010510433512864399392) (lf 819738705199775878)) (node (lf 135801968320663) (lf 1135007169977909302) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641372183) (lf 1022408384273760268) (lf 52232641372183) (lf 52232641372183)) (node (lf 7584211023) (lf 5903624714399380570126) (lf 7584211023) (lf 7584211023))) (node (node (lf 4228128795) (lf 112159112200268) (lf 8191291214212866113584) (lf 4228128795)) (node (lf 12819341497) (lf 927853679062138956) (lf 12819341497) (lf 12819341497)) (node (lf 1810525) (lf 1022408385213284378) (lf 1810525) (lf 1810525)) (node (lf 17114783959) (lf 8117459183229922230286) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 565253) (lf 3473695) (lf 8559982887014198624278) (lf 565253)) (node (lf 15637881001) (lf 139646433427463) (lf 15637881001) (lf 15637881001)) (node (lf 6107553867) (lf 1035945568885194836) (lf 6107553867) (lf 6107553867)) (node (lf 6510288929) (lf 1022439173955239998) (lf 6510288929) (lf 6510288929))) (node (node (lf 9731956875) (lf 3424597) (lf 8117306067439661121562) (lf 9731956875)) (node (lf 1466419) (lf 9297996782744185028662) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 9371972930014716657754) (lf 1712209) (lf 1712209)) (node (lf 128108541542568) (lf 8559982881516640485388) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10268893333) (lf 3383707) (lf 8117414157129253093408) (lf 10268893333)) (node (lf 1515689) (lf 8265069188806141919290) (lf 1515689) (lf 1515689)) (node (lf 9076798002144061571270) (lf 1022401787338113038) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 62129454063665) (lf 7674521152677973508110) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6375858199) (lf 117656670355540) (lf 8117459206319666413624) (lf 6375858199)) (node (lf 4765294659) (lf 963882477960216652) (lf 4765294659) (lf 4765294659)) (node (lf 8389402717) (lf 1022407286104293408) (lf 8389402717) (lf 8389402717)) (node (lf 1007707) (lf 7969669061156398088212) (lf 1007707) (lf 1007707)))) (node (node (node (lf 335879) (lf 3522861) (lf 7969741119849947774998) (lf 335879)) (node (lf 24741897609229) (lf 7896044227642150830124) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132727140365) (lf 1144037459110920276) (lf 51132727140365) (lf 51132727140365)) (node (lf 1013431976446263456) (lf 1044959922079203408) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 10805715087) (lf 3473755) (lf 7231970438291049119770) (lf 10805715087)) (node (lf 16443220153) (lf 1008906378532257846) (lf 16443220153) (lf 16443220153)) (node (lf 8265082710607389065360) (lf 9371981940512506298464) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1941731) (lf 7674638245168773726220) (lf 1941731) (lf 1941731))) (node (node (lf 120409073868947) (lf 918834388467810358) (lf 8117504229121800667168) (lf 120409073868947)) (node (lf 9224227824150619963546) (lf 8486466146488078221370) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103971162662587912732344344) (lf 1022405086275698708) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2007219) (lf 8191048001141289992206) (lf 2007219) (lf 2007219))) (node (node (lf 3422855203) (lf 1026938371845161046) (lf 8191237177614407335996) (lf 3422855203)) (node (lf 918844288368394372) (lf 1026932872743518284) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332690034775) (lf 1022418281489170468) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089087) (lf 6789122476433113088020) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1646725) (lf 3391803) (lf 8117414151631694954518) (lf 1646725)) (node (lf 103915460010125) (lf 94565516869676) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629901) (lf 981902374027870294) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307497435301) (lf 5903624713299868942348) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 12013723795) (lf 3457383) (lf 8117459189826991996954) (lf 12013723795)) (node (lf 34638307680295) (lf 9371927874227233570870) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698569923) (lf 126451891175526) (lf 14698569923) (lf 14698569923)) (node (lf 7584194637) (lf 8117423153333391573004) (lf 7584194637) (lf 7584194637))) (node (node (lf 6241624091) (lf 102263507550266) (lf 7010609516003201613862) (lf 6241624091)) (node (lf 16980091053) (lf 9371954898024021098554) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357961242) (lf 1022407285433204758) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7852564565) (lf 8117360104038119899150) (lf 7852564565) (lf 7852564565))) (node (node (lf 1368103) (lf 1026943869403299936) (lf 8191327250706466537534) (lf 1368103)) (node (lf 7896134315035445444742) (lf 1135020364117213262) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523604055) (lf 1022435873809694758) (lf 8523604055) (lf 8523604055)) (node (lf 8523817073) (lf 8560117993903508357140) (lf 8523817073) (lf 8523817073))))) (node (node (node (node (lf 1335431) (lf 3293449) (lf 5903651740395191353366) (lf 1335431)) (node (lf 3825606697) (lf 138546787516423) (lf 8191327260602071187536) (lf 3825606697)) (node (lf 14027399365) (lf 1026933972792016974) (lf 14027399365) (lf 14027399365)) (node (lf 53332690018337) (lf 1022424880169648188) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 5167521805) (lf 3440973) (lf 6125039693076896153626) (lf 5167521805)) (node (lf 1071961176731369614) (lf 9371972904725949218860) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 114912858267791) (lf 1135024762164019286) (lf 114912858267791) (lf 114912858267791)) (node (lf 9076870067985174806694) (lf 8117243009348296425484) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 963870385950048390) (lf 3408249) (lf 8117360113933724549152) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 9372080996614564446262) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 1022420478901846028) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114718439) (lf 7674512145478718750734) (lf 17114718439) (lf 17114718439))) (node (node (lf 6375612439) (lf 112159246647372) (lf 8560289146082511536176) (lf 6375612439)) (node (lf 12819308705) (lf 963882476215369804) (lf 12819308705) (lf 12819308705)) (node (lf 6510321755) (lf 1022420479841370138) (lf 6510321755) (lf 6510321755)) (node (lf 16577650871) (lf 8560226076996030562318) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1613957) (lf 3195173) (lf 6936696430122569564182) (lf 1613957)) (node (lf 3959775243) (lf 1144052852273938439) (lf 3959775243) (lf 3959775243)) (node (lf 13893214411) (lf 1144031961552699476) (lf 13893214411) (lf 13893214411)) (node (lf 123710025212065) (lf 1022435875822960708) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1187857) (lf 3473751) (lf 8191102050933888303130) (lf 1187857)) (node (lf 1499315) (lf 8265060179407863906358) (lf 1499315) (lf 1499315)) (node (lf 62127843418185) (lf 1144034160576168026) (lf 62127843418185) (lf 62127843418185)) (node (lf 128108407095464) (lf 6936696424625011425292) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10805780629) (lf 3506559) (lf 7969849211738563002400) (lf 10805780629)) (node (lf 34638710399019) (lf 9298086856935755857978) (lf 34638710399019) (lf 34638710399019)) (node (lf 9076798002144061472918) (lf 1022413881966198798) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958547) (lf 8559964868217642598414) (lf 958547) (lf 958547))) (node (node (lf 10551960982613844475918) (lf 123154228576340) (lf 8191291218610912624696) (lf 10551960982613844475918)) (node (lf 13624729795) (lf 8265123241897275113548) (lf 13624729795) (lf 13624729795)) (node (lf 8389369933) (lf 1022420480244023328) (lf 8389369933) (lf 8389369933)) (node (lf 2056411) (lf 6125012668180596998164) (lf 2056411) (lf 2056411)))) (node (node (node (lf 598033) (lf 3309873) (lf 7674638250666331865110) (lf 598033)) (node (lf 33538124849165) (lf 9371783753541599313964) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 1135032458745249876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1876195) (lf 1022439175968505948) (lf 1876195) (lf 1876195))) (node (node (lf 11879456909) (lf 3342685) (lf 8117414153830718210074) (lf 11879456909)) (node (lf 16443220117) (lf 8043744286519220420662) (lf 16443220117) (lf 16443220117)) (node (lf 1008921229187940496) (lf 1135030259722158176) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1958115) (lf 7010591487311040937996) (lf 1958115) (lf 1958115))) (node (node (lf 119859250946194) (lf 963870384875814966) (lf 8191327234213792120864) (lf 119859250946194)) (node (lf 4094124077) (lf 9371909862027747311674) (lf 4094124077) (lf 4094124077)) (node (lf 123709622509769) (lf 1022418280415428628) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056419) (lf 6936696425724523053070) (lf 2056419) (lf 2056419))) (node (node (lf 11476983971) (lf 117656670634070) (lf 8117504244514963456060) (lf 11476983971)) (node (lf 1026932878649892996) (lf 1035940072535146572) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332690001999) (lf 1022425978070679588) (lf 53332690001999) (lf 53332690001999)) (node (lf 115457101795695841518534718) (lf 7969714097152671875092) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1384601) (lf 3522875) (lf 8117423158830949711894) (lf 1384601)) (node (lf 8707709976289488486540) (lf 8265105209906579554348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 8412724221582542372950) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9003074083391570215076) (lf 6936642381429482881036) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7748434236364146507923) (lf 3391851) (lf 8191291202118238208026) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 1008906380142968886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133264076869) (lf 1144040757646000230) (lf 51133264076869) (lf 51133264076869)) (node (lf 7315693613) (lf 8191237151226128269324) (lf 7315693613) (lf 7315693613))) (node (node (lf 4093911053) (lf 981886982274367546) (lf 7231970450385677025328) (lf 4093911053)) (node (lf 69823216705591) (lf 9298185936127558189114) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610379350227) (lf 1022420479572934678) (lf 122610379350227) (lf 122610379350227)) (node (lf 2023543) (lf 7674674275065304383502) (lf 2023543) (lf 2023543))) (node (node (lf 88859811120682653817520134) (lf 123154362925152) (lf 8191291225207982391364) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 8412679181188222074958) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140202833862875) (lf 1022420481317765168) (lf 140202833862875) (lf 140202833862875)) (node (lf 8389599329) (lf 8117414150532183326740) (lf 8389599329) (lf 8389599329)))))))
set_option maxRecDepth 524288 in
private def p34635 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42a29adc5bb07963bf29acd0b12096069c7b55357803600740ae53558b7616a46244efda00e43c40b68efc90eb04b49574815902a21d2429c90f10a54d4e21b923c9fab05b46c94fd3a1423f540b68eba9d73427c75c816d1fa54d4627585e90aed22a648788a8a69f4d3475f816d21494d360b281791d55148e2918768a697358c69081791b812146474892110a149b6936874ca69308446fd48f591ea248445348eb921e23aa9a3c7190d09206e48e881b00cd4d162639329a652019a998c067266207aa9a1c8e9124224b2412c9231049244e49589130e994d0628a89a88b3b16749a04bbf988216e45df53418b4e168c5d145ad8b5a4d045e885a118a94d062cc859b175916b66568bc70b5a312299fc2ab065a4cf6436885aa6770fec25a53398096013c14e48639242218a48ac921122a1d32464c91d11914c8e99c932318f54ce62f485f318254b563c48719096212bc2ea83e10fbe4b5434252c38f1e1464961868490472494411533781ca021299ac14305c94cce4598508a66320fc40c532fa48e2182996c4070aba2076033881d11954ca6994881aa6572324994c91d115d4c9e06d8084a64b052404241618f7e1f040afc1610046057a991c5ed180d4c8611d836106914c7e09381350a354b8e10c81eaa577112495d42478f7e1c9422487ef0eb61632121d3050b261bbc27c84f7048e090c01748bd8f7a1c9c97148358f6e0ae40aa92530aee21fc44188da837f4c7c24986330c7214740df88bd124220d298fc8a71152248448788bd106e147431b81bea63b1ef43ca871f0fd14c0e3c99302a63708ec11e81eaa5e74bcc3f4531991aa147c98bc921117923fe38b84bb0da623fc247531591c622aa93ac7b902a616a493a5313910621fa988c2af05354c3e157829e91ef243c47b52bf8f720dfc95f530d8f720ae41be8344a61749a4493530989d6175c2ba52c58cba4b12983c0d901794c1637287630b254c0e0858300a6030f9434252678b6a1c140509266a5ff02841e58460a5fb10fc23c52fb8846021297cc81d00cd21b648e886c91ff23fc49588a4a5ef2334438c8e110e14bd6275851a902b205442652f38eba0d5292ac36b24a9240e48186d2a4ab1f043e987d10dba1d5c92a52dd8b8a1f443aa858c92531f043b382cd059e4b742ca480f901e24a2975d2eb1179234649b88d0a5e301f4977c08103a14ab603392ad065d4bb607a811e8acf151428d45638ac602042b3453f8f820e243f645398a7e1d6c29c52eb924224ea974c44b088e00ba346c65d0d194b9e330872107ea1e6c34f52e58f2e1f9a971c3930fd123f640a88fd0da5236646c923724e1204e40988d8a5c324ac46952df889e4b76226802ea5b71114220802e89b7136c46952d98056057296bc6a30d0d4b56963893aa5a7198c332802ea5a324bc450c90f114149662e49258a59f1be425d92cd885a028422f52cb89ca16842ba52c984960a7a94ac65f0e164a52963c92111e9490692086d2a58b0f9434652c391ee243c45f52c18da6235c4878902a57f0ae41a252bd827a045a95dc4f10b194ae62ba92b788be4adc4684935926a4ade49b889aa33f1ce4399919ea56b234449b8926a5671c8c10652b18e4649ea957c32d00ce4ab6437881d92122072175c3b907f10b86170875705d502a601c827501514aae278858e81e303cc0788768a5530b041aa52a7822e1e7c08c52a5811a093437752a3857e0c72918c79d2461127620c849d09b14a863ae87670a6d148629085270ed14536203841122994a7e01d814101094a2e34b841d2515076e0ed81f50efa0b9294ec1db03e94a6e02883bf087e0fda94cc227044a09f294bc417083211e294ac7c1048a1bba949c43f0ddd4a261209288a21f084c10c910ea517013c9455291843e0c9a947c58b0ddd4a36120871108861bba945c20d005a0fea944c72305394a1e028841d0109456e39a873922b54a1633087bd0f2a1da2941c27724f94a0693e80ab0e2209f293fc35102b549f601c80a8907f249441f4017809e005a93dc225009e076c1064017841a005c042488f9246223a93cc4d1010921de1a681c110ee24ac419473f8f6621d443e88151026249c46c85770af21cfc36187caa4ef1c9c1c787e8a4eb0d2c3a5857aa4e71eec38387790f9d49c63da878d07061f7a937c42701091b0636087cb124e205443a8911068a1b3c3a646c18d821b143a6834524db24544908878a49b1efc2fe924ca4931ed41c0925724921f7a408c5bb07961ddc050865b0cde23a44088851113e49143688460920b228c3698813120949ae39484b4a48713c43df92430b2a11341fc5269926e21d226dc80f1271135626a807d09b5499e25c842d08bd48ce9198594a48b1c1492252658e1e0ddc13f52638e1a172a930c2c105d1497e46884e50796205445985068cf3197c33c525d8f7e110c2c9525b8f7e490a92cc70d0fa5495e3da8381029e0d7c11d8348a4ab0e1c1aa525382aa0d32928c10b0375493e3df84f10c0e4936224858ca4971efc278860708921652924c939248f24ac43b52458142099a921c44909e21652920c92b11fd48fe15c834aa47b1edc27285a30ae948ee3db8155069148e649b8934a46f204c49f52358142063a919c4f709f200ba918c6610e46082c34f522f877e0ffa35bc7990fdd1ad635a80830d6d) (ReplayFast.packedGroup 6 0x4edc572860b15e213ac58a87ff0a9a2c5c93b874f27532bc457e93a915b216643b893bb158a240c46a88b70a0e0f2c9decb070e0e172c3e653bb8e1a4ee61ba87cea76f18349da538195fa4e049dacb1927671fe458a53b18e1a171c3e65381961e2b3c38d8afd27524ebc57283fd07ca2c542b5854d236a1eac9c09252a75f1e5c93b53ad962e4eae3f88b14a75317542f285e10bc62c64572939f159d4e9e57893a5889217142c653a392724b84453c90315b1124e3c1865d0c0617fc5728af107ca13ac24988a7262e4b1c28c87a9246d4e8638687cea73f1c94972522b8f5648aa9cec70d0fa54e6e27585a7086215d29ccc5c30b194e5e39286050fcd4e5610f92aea72713949c8c4370ae94e3e283938d916e23529c5c4f10b2a1da42a080fb25794dfe07a8116a6c3206442f82aca6a3035c042534d8a7214dc27a8116a68f17ec278858ca68b0f2c335533b8df61f2a990c0e303a146ee5728b0f0c0a17fc1fe8acf15e20f9427591bb0f5a494a98fc2350d794c6e39287e6a613054448c44ad8dc212b2980c3b907f5466657285f7161e1e3c32e92e323321de491b92f38d4a2c1a8e2c131255d466657285f7161e1e3c4b392e30ef22b6435a8b07162a15a427186a50a921fe48e2919924a6488410f931f25714b8e3e792dd86d60ddc96acab324922932965c5c90b8a2b1456c8af1120710c448141bf8bc606fa961c7b525a94ae6024937ea50301249a242438f7e090a47fc42d11fd49fe3db92b890ef1ee443b46c18f661b0293ac01b2675494e32e92c2a48710c493a483586fa20d2919c7bf2465076e01e81daa47f00e494052378f1e4c024a1c7bf25b924de3de92f29257014492148118e0a2042492c7b924a5248e32e9236924305f49b0491d82f64d3248dc65d268d24663da9350922f00d498d490f8f724c82486c7b72611242601a92e292071edc96548f1811249fa345c65d0d151a2632e868886931ee41a4466b8cb619aa342c65d0d0907b601a81ec83d700d40f543cf806e0f3a1e6c03707990f4601b83d0814700c4051410d808a04320fec04703f907fe02381fe83f7011c0fd4201808e0802473c7b9247d0fa602483e887d701241f543e780920f9a343c65d0d0d213e495884e913b24ac44e48b5925622d2471c92b11cd208649b8820912b24dc478401192120042444c90911112126484884890832424420485d92122172449c9091129220e48e889290af220c42b483b910620ea460c8e3118122e647188b89147238c451483991c620e2418c8e3106123ee487890291d3243c48648b7924222da46fc92111d1220644088de911b220444648cf9102233a458c88111612266440889891c3238447d485f91c2217a425c8e11095210e4708842922323844a14809924a2022443c925110d201e4918806908b248c422474d92361d32483c9190e99240648b874c904324443a646d3920e1b4a40fc9010da5019e41080669033207c03348179032019a405c81700cd00464058010901b20340084809901200429c4c3cb0dfa1ddc230809b05020794337487f90fe220c4a087dea5af1c4c32e92d691a717c41c08155068e1d2c3da83490da21d1436587df127224ac469857c868b1ee41a2434d8f720d321a3c7b9068d0d2e3dc834a8f971ecc3e547df8f6a1f7a2bcc7b70af115f63db857c8aeb1edc2ba45778f6e15da2bdc7b70af519b632d866c8cdf196c33743bf80a20efa9b7c04b26dd4af602692bca60f012c98352bb8f7e4aea123c60b048d14fe393853ea5cb1ef497252a7809a4a9a959c04f256502a606f80a885d7014417552ed809a4bb292cc7bb24b14aae3df92aaa5531f04954529d844a4a72945c22b25154e1e0449282a4ef1ef493b420d809e08321fdc05107f50ffe02883fe87f301441fc43f780a20fda1fec05107f948be028922e8fd71ef43f547e98f7a1fa23f6c7bd0fd91f9e3de87e68fdf1ef43f746b78f7a1ada0fac03d03e916463df85908b1f1efc2c7435b8f820d6a2cac7bf0b2916363df858c8b271efc2c947d18f761f42057c039015d02ae01c80aa83c719940f143c38cc60f0a083c03b020d1a7e330869e8233013408c411b809a046a08fc04d023d0476026811c817b012c05e40ad807202b2058c0390161045e02681168cf7197c33d467d8cbe19f234ec6610d391a6e330869a87b300fc1ec43d7807e0f5a1eec03f07b90f6e01f83da87bf00fc1ef43558f820d521abc7c106ad0d663e083588cff197c33f47d58f761f523e9c7bb0fa51f3e3dd87ce8f9b1eec3e64499809612629b6c7b326d94da63d99368a60b1efc98253858ad2195a9c1c38902bd4e062718ad8900f201c008537f81a64d162029344a6fb024c377537b8bfe057a9bcc58302bd0f061fd866307821da29bbc76901fe4dc29bac6e704a2093c3b4937389e613d401753718dce1b9404c92d2a46f1c6434348ab8f6a1c7424887df246e22aa24cc0db09324dba1dfc3bf07f14dbe04980bca6db1edc3dc8b6aa6d717e42fb8c06a6d31edc3da8cc4a6cf014429c5365885a12e4248533b804e112c99d53639dee40140bc9140a6ab4d545d685a5178d4d860b281791d654d7e9af817d03023a2a9afd01b02f23c3a808cec11fb6061c8a0500da0223c8c244900ca6bb3e448fa848923e5410e026804f06453d8e7b19043034e)) (q (ReplayFast.packedGroup 6 0x23dc98b8915092a123c91b868d0a3202d4209821703b2152c40c9069909607ea249cb0f114e41a49d98ae50baa2c542498b190fe22c5c9f885fd15e24f4c19c896912da2c3c984833701094c260e784cf278a196449c859725c24c229f8cb190e322b943c785d5159e0f949f7cad90a92138c28c925311761a9497092cb160d124e58a88a720d24ecc5728b0f0bfe18145788acf07fa13ac1f293d327e24fbc0a2813b09260e3c9f9854915b14fce84381b323e14fc603d823304520e3c393829b0542093405e53ef961e25b44b48085039e124c059838f0e4e0acc2bac29f0542092410644938c0a2b3c38d85ff15e210dc2ea8493092a12dc452865925c2165c2ba53ed89d6152491e93eb8a324fa698b88d4a7a705242b453c58e321e3c4b689690fbe0dec1c08ab30e520acc05c92c8a5ab4b8c3e8870f06d64b5242fc85f10314ece2ea8b0f0cba180430185fb159e2c64578871b0f122c543f88b17241f2b64905c7b50ee24f5c27288d511b6204c48a9313127e0adc89487df06f60e04559914f84960d5284bc6a524e62c1a43fc38110fe234a834c8a7161e2bf48a7807f028a04ec0a49069162a1af43ff87f9162e2c64306860b15ca2bc42a6838f212e1a94583927306d6057c0e48151215d425e8b09097033a47e2834c8a7229e05240a2807915fa2c3c56784dd162a4ecc57283fd07ca1534834920aa29f2bf48a78b150ffe1fe458b8b190c1a182c90792bb8e9e49da907cae515e213ac57e854d2751453e57e8b0f159e4ecc57283fd0c1e0f9458a856b0ffe153458b914f27621de458386b50d4a48528a7cacf15fa135456284b9241541a631c8633229d243640c885f0555229e83488a7241e243495d93a795ca4e8e2fb93c4a5774e7c58a8b190fe217c48ddcb1715e2171495d490da0d2229c907890d00fe2c3c8dd8ae50f1e2c5435e91c92386051c56c84e30ee24fa458b93a3158a4e9c98d8b190e324f4c3ef893d127223ac97092cb160e4f8635293458dfa4d129d3c74f0eb64f849d353e9962a229c83493e78fe22c64915c725071e1fb28e4c7ad0f5247228e1d22b23854f862a1814727462b649edcac50ee24fa49c7c5a1271e240a9d1c4cb0b921952979c1f305c546ee5878561273e2c5458c87830e321fc458b81cd0cae194c9e984cb0b8a1f7c56293a315e146d649c92e1120541a6453920f121a41a456780790bde17d42fc8af115ca2c6427885610f2e4b9429d86e10272163432b85c309b141a6486807f241e229c35e8b15159e2c3c8348ae507fa0f948dc87ab243541a603c856127962c643f88b17039a195c32985c909b1229e2ea920f121a01fc5878b150d7a1e0c83486050bfa2c6457887190fe22c5c0e693d30fbe24e4970924722524964453512986ba0dac9f05069961e1e0c2ea865d159e1c6c9ed8ae507fa41a458c87f1162e07349e987df127a24e447b92e1246e4b2c9795069961e2b941f2871b0f0617542ff91bb15e21ea43d584eb086e14648da88bf028e04f4454912920d2066c24a53db8f06175430185fb16322bc43f88b17039a4f4c3ef893925c24f6a9e9c37b07024f4c1d752b5a56a1f2a9e3c7030f95483e57e93c727662bf4486807f162a1af43fc8b1924ee1d3c907860b15ca2bc42758afd162a1ffc58b854d15b2158c3b8859927ce2b142cd88d5116e141c9f4c3c507962c1c3838678a7cf2bc438687cf06d6057c0a890cfa19e1eac883520f95fa2c543fc8b19121a4ecc93b874f0ffe2c5c03f86bd15ca01e45878acf0c1e0ff426e83e527622b1425c91b30f56483a1a7c35d06f608e41a7923b15654f9608693e3904a202a9d9cafd27664ebc58c53e191a62aca965c7790e0e4b2c3e653df82a213ac2be89190862165c56293d98e1a1f329eac08f260d466604780bc921b24344b6896923322c549ec93df15ca4f0c58c87f1162e0acc9ea85f7162a1fc458b85c5161e1c6457287830fbe24f447b93e10892250c56c85690a92194c1cd91f6a7c32b94587865d159e0ff41f292370f5646e29efd3cb09e22c643f88b170b8a4aec955858d0db60efc22787cd0fa61d3c1b5854127bb03d40ad53d9a3322bc49ec85f10bd62c649e58ae4a7b32bc45878b150f064664486896d12d24f0c58c87190fe22c5c15993d50fbe24e497093d927a2229e4538ac4a7a31ca426585c9087e496438684b106ee11fc05d80b924f94f3e04380bca79b132c21f84aaa3332434587865d12da25a42ea8b150f064f3c58b91990bf617fc2fe8ae516322b3c1fe871907ca0acc9ea87df127a23dc91b87a90f5615a48da5199921a2c549e78b17161e1e0c2ea896d12d22bc49e88b190e320acc9ea87df127a24ec49c88f7262e4b849ed8ae50c2e13ac9e68b0f0e32132c3869198a7b7175430093d9959e2b649ebc5a527254f561bd8381075a4f4e1b58ab2a7a3175458786050c062b3c1fe8ae50e360f942758ae5162a2b642b4854924a61eac8da53cf961e25b44b487f11632181430185ff071e0acc56783fd15ca2bc41d983e50c8618fc2d591b70f5a48429e6cac5270310c42d4857485670acc1588084921b4e049e4459b8b3610c448653cb8e4e4b929e4cafd278f2c543fc93c596324f0e1c793c18e4e1fb29dfc7270fcd48d60e49234a7032bf49c093b4a77719ac9dbc507117223b29c0cafd2702) (q (ReplayFast.packedGroup 6 0x147aa0ac137022d504e46d8813262624fc49286cb24e123660aa88350aee1b2c46c541183e619eaa07c65d0f222452a06c7f50ffe3412a05c37d171d5026a0487ff0fe23372a04cd05280f1fd466c540584964e8a986c23b06c24c32a01c193032e41f2a00c76d0eea319a9ffc2b926054ff6041807f0ad94fbe9f78b70a71f4e3c28d456782161e4c2718566a7f7042c97a53f982161e4c2a292f4a7ef042c3c992f4a7eb0ae41a353f38e7e0d1a9f8c13d02394fbe3ff8b8aa7cf037423e53df887e183a9edc07b00fe07429ecc6d50dba24da9ebc74f0eae1fa43718354a7a701f41ec53d180f2137a9e2c14f068d4ece16082e4a7330d440af5095a12a066c7d1538b8272045a28cc4e30a314ca60f9870b0cfd4bae38483daa37708ec1a44b078e521bba572c24506a92b3e1608768898b4ca4262496b848a4e8a249c08b24f90d3e29b8647095507669c581d9069e184c58c84930bee2b948dd8b148927124c3aa938b03b20d3c3098b19160e2bc49e28b170b8a4e9458a858d159e1e0436d871d12d5482e2219398960f1dac3aa874f0c262c649d98b170ef22c5456c8b0724162b3c97585430a922b941fa8536a5d7139445393d11589124e0ec834f0c262c6424985f10bf217dc5788acf15ca1efc9754493a71607641a7861316324f1458b8b1509262bc42e2920986ea1f42249d309158a124c56c51298b5215e2249c4e51206235c46d88eb262644a493987cf24122c1c3d48492a7930f2c2dd9204a78b07641a793b38c264eca9dac4cb0b8619529d5c3f509554bae3cd92eaa7470d9c954538b95fa07641a7861327694bae224866109e20fd49c58536877b0ef41eb46138f2a1c7c3f3434f8c260d3c9d18afd0c0a2c649d592eaa77b0e1c8a753a3a7464bae3bd8b16a5ab4bac28d4883910622ba915c8eb0cd50d3e30992d5162e0d3c30285fd0c022c645788ae515b217549ef88db26262c5427587710a9244a4915434f95fa076430993b515b22bf496a8b170e421754330931d0c1a182c5728af109d615142cc9209069e4ef43b88b14a77b2b1456c8af1114e4ef21a7c7bb087e1c34377834f10fa05444098576a5ab4b5430293b3a7562c6296ec1510aed4b569d18afc92d74b743e94613959e25ac58c871d0c26175458a87810ff21fc457e8b170b8a1dec96a53ad86ea49ca9d4c7cb117224c29d3c3b907ed4e8e3ff8b148c27076430989670c2d4e3e4608906a69b1dbc2758549114d4c262e493d8a5c71c7c3ca869f0d364a9e11586be8c27184c3018b1915e22b3c2ea8b1524171c743c087f1162e2b649eb920b11b6196c9898b07225249ca92dc38706a9486e10c890c816f093405b829e8c2707644b386129567221c1e7496b83b2259e1c7931c89271ddc90d41d989262acc9d181d912ce25ac9d383ef810213c492d83ef0abe14dc29c8b0f81ea4a9a4b5cb15161e25ac572878f03b2259c22493a315664b8c58c87190fe22c5c96e8942a5c72acc9e152cb8892483e39484aa92d7259c0ec93a3156613c49cf93a5275a2c624b3c1d927462acc2498081159e259c2fa85f915ca2c64278855f25ca1e5c370938e92cf2c3c567871b27462acc4b38ae50f1e0f9458a93c316321fc49f78b1692cf2c3c567871b03b24e8c5598493010213c42af8b150f064ecc58c87f1162e17142c6864f0db61064971874f269907665788ab303b2259c2f585f115ca4e7c58c496795e207649d18b0f162a1e0c4b38ae509d625ac58b920f16321c6456c87712611483e275849327461334559872526361fb43a7920f0cae2b642a4839b2411483e2668543083610a42558ad9087e4f6a4b5c1d915664f9a4b3cb0f0f06124c9d181d9099a2acc040939f07de157c58c934d0e321fc43a78b1725c61b5436d84aa83b34e8c587896712d62b3c2f78b15241e2b9496581d9162d483e5878acf162a1e0c2f7871b0cba4ea458b93b3241e2c629d9cab327954ea658a8ab30fe24f2c58c53a395664f229c7c53b26fe1652446c3cd111a019a965c3e50e361e3c32e84eb0a9648dc3528b072596235498b8ad90a33152428c53158e0e1de43e6521b8de21c3433583cb15892ace2ea8b0f15662c6438c8789162a1fe43f88afd162e2b643b8921b0bfa18045788ae509d64c262a492dd245749649398ac5114e2c1a90dc5d516321e2438c8ad90cba2b3c9f8920b0bf62bc284bc70907aa19e2559c5d5161e425c30185ff0c0a2b945788acf0f1e13ac21b871b07ca2c542a586850d1a1ea40fb8519117e22ec45492e1092a15f4059815515660e3c393824b0545425e57e93af162a1ffc58b90970c162b9457884eb15fa2c542a6877b2751425e57e8b150ffe2c5c572854d0baa2c3c567871b07ca2b64271925306ea425a904d2730f9e2c1c3868777158a229e1e5938e8927229c91e930909262c3c98a8ae527462c3c58a8783114e48f498484932412124c9158b0f114e124c984923d262a2b9458a8acf07fa0f9490d87a927a6484a98acb15262a46ee9e58b190bf217c43f891bb159d4c5658a87832796482658c87190fe22c5c96e8ad924b249cc5628b0707be1a941e59208a613124c9e446b9846e1ae291ec2370d7907660ec8ad88a9710dc27588f311f24b8498a88c10afa12540d3851e83b30f9438d843709d61edc3c7865d0eea48f446b88d51152) (ReplayFast.packedGroup 6 0xcc01b8d64ab17562c68f81791ac1562e0bd958aab27006c03480aa9ab71b7c37284ab1ab635baac8c2d904f9563eab58106ab1b011c0218d3cab1705fc6864de99bd238341098dfa9bd3088410b8de88a4b106c2925589ab1237246e7861b1b8d5626ac48e510c3e3952ac4c6350c46396aac3cd6b0c6a35a26adc6611ae235a46ae8d5b0e6e359c2438683184156160b28db2ab07370c0b28da297e7371c0b28da8973330745cc83cb17e556066b385151aa5325647d887b0695324e32f8661191632543568c92aaff140c6b7557d8c961f326b1cd630a0638b2abdcc4702a62d2aabcc83110f955de32f866118ce317662e86a318c555d65d58ba70d4a2e92940c487250155ce70d87af1cb155c6ab78cc70d5a3342ab7c6a50d563322ab6ce171c26115468d556b804602aaab4c49f07f1559e3348dc2a6c3033c9b04c37809201146c14c358cbe198461b86a5186955963ac87630cc2198c29e853b09360fe2ab1d5630f521eac70c55639c3a1eb472e5557aaae18d43178e58aaaf394c3158e50aaab5554aab55618da215ea9ddc6fd07964eeaaafcdc30a063722aaec4a12961556e2eb84eb0aed556632f866307b5555e6e386331b91238647088188a4b1984331852507f5555631b86391ca1554e234841f07b155461798d74aa7f00eca9f554f9272491c1a3554daa9a34ac0bc8d6caa9b05f40c08d0caa97375c3348e12aa8339840b59540aa93083414d485f90be0aa2aa3ce570e723832aa2ce4d1cb614546c655438dfa0f1c2178460a573122495c55419b6a39840be81811ae234c4a9fc0ef01124b4aa9ec7530f9954ee46d9313068d54e621b8578a8231df4a08481d903a155aa9bc883098554d636a86dd053d54ce44988caaa6304f4296841b0ad154be1dc83daaa5b155c1e888899112232aa95c449096108a6114820caa53037c93e5527859a093c1aa55258cfe08c433c55238e220a02a74c76f29d14f9e07293e6aa43037423f551f9eda41340d99142aa3b110c2e1859092531d9c494551b8dda093c1289232a8374e6c2d3941aa46f197491b55198e66123aa8bc3890fd154563cb87eaaa2704ec08e49298b2a113c494551189e214daa87c3f50f3614daa86c77d03e6542e1b982e2aa1317ec95555078bf6482aa82c2bf0f3e0c72a81c79b0d3554061638354a9ff1ea428354fd8c0a184aa7dc8eb11ad53e645188eca9ef17fc3f354f588460f7aa79c7bd0f3253c615f8768a9df079433f52fd89964bf2928c38324a153b6160926105c6050408354eb83e61c2c13e54e98d5a19aaa73c6a30cd553960a18564a8231c2ca0853758f824dd2088c029004604449b9548981e2536294dc3fb07ee4a6ca4454e381f203dc3b454e1810e035493e80ab2962537e21f8729298d5376391829aa9b750140ad448389061b6c23d447788ee119c37754d9827e041a0fec68303f919ee385867aa5270f6c1eb87092525535e42281fa88d719c423583d8a9ab1b74376847ea9a7226441644b382020b9a256c4ad0965534602480452115533e38f87eea99b002c0fd54cb8daa1b8423f54c9a992153c2a68a70a99329e42a28a84a98f1c44a2254c58d463252a61c79d0e46082c34e44658e1e1f4a190c46508e61bba18cc3210eba0c62a60c12f01d2145408654bf88da038401380aaa97b03ec3b4430f81de041a182c30f060a1da2a5dc089015552e661d8c3f0fee30e2a5bc2f303a607fa136c70b0dde09b433d54b587720f5aa59c67507b552c604380d5017952be3b28759063d52b604580e1015552ae11781f4a5f700fc97d400da5f2019c4148899021a00341f354a989e214eaa53c4eb09c63122a52c2b90d81528e06280c32239528606880c71eb5527e2088e56a93b39246fb86831cb9526e184811ca933144c72a5373a6e614eaa4bc7830d8152563ae87670a754c0620b9300a927074c0f5549184e607d2a47c1470aca01f40e85351a6a20a7aa46c0dd0161522e09c811ca9131c84377548781120572a42c1e52489520e06a80b0a9031deca338a88a8ff498c3e7547d834e3d821b7c77b06de0b043e786dd06b150963ba9424917b0e4c12588bd0eba0d6a9e3c365278d51ee271851aa78f1dd49e3543d8dfa50f2a3cc24b06b551de2188460905f234441754758a9a1514633547384160c8aa38c0f5023151be3cc83910fd151b6371835aa8d71c3c3e7546980f2041aa33c70f28cb0ddc3e7525ba7720dac36e82c124b5518e163838506a9518638693b8a8bf1c843cd83f50d3551761638385229d516e21486bea8b3498c9dc54578da20d32a2ac7450fbd514e1c2833106ce0ebaa28c331075d4f661b48ae4a7af0e241b593d727b21f3aa27c79924ed51363c18914a7731dec9dc544b8d8a1f2aa24c24104fd511e120829ea88b0904377544382a251062728576a87f1c9c1c987eea87b0f2c337543b83e60ba29bac2c126ea4aa2a09c2b906fa504a979c77d25e550e645a8938a80f1fc4a0353f382aa0d8c9f954378f361da2a1ac4cb087e4eae39093aaa8671df433c543186f61faaa17c087005d1e463c8878719ed50b6a028b8ca85715246355429870e0abc1d85405870e5012a13c71d24e1509638087ca8a37042c2a4851aa847152428354218f261e1c64c541f87125012a0ec70306ca098aa0dc70125695066085941787ca)))) (q (q (ReplayFast.packedGroup 6 0x528606994a0a93704eca4d53a58bfa4e92a13c5f9284d248e3c4892292371e2448d45b3810e16cab26c13f061d54be20b952eac971084aac54cf8f2a533a994c77d26514e9e20b93a685d7105c175529d807a4a72b24c23b06fe0d12b23c19b033e3e0aa80c3912a0158461629610ac8b17b42bc564389b61f7ab20c2bf066254329c3c79d0d3d4c96214856c8c4f08cc9924559846a1afa2aac627270d018e2aa80630ab158fe07080b0ac7b10942b455338a2a03ac086400d8e5252c2002c5110c360014a998556800b144424383e68003012428a800d000a0004414810ca86750cc0fa537d849a0a549be563b81b612848cc56398db612c2b1bc0df2c3158ce37186ed096958c607281d0ac5f038423894baac53051c0e852e3a5c61ad2b02c1432c0a041ab0ec1a31e5d0eee1dd83d6a4df08d49375613812e025437755dd81c25772b08c2c3005d4e7e919933782ae00ba997c139266d0c0615c8301265e0d129c3c40b09fe114c444c88907992b3e3e08acea5df1b4436588a911ee123c3998684a42b10b422d4fa3857e542a604c6630cc21d8c3ac853717a310641fc42a1854230242f78c7c854317d42f58c1485330a84371829894032c749188cfe88f72b4c3028b00811758740458c552c16310423d961318ad24de1c5831c88f75844221859708f6182c33a85932c561c9c1c7847b0c162fc422196252c5230cc97893db126e2d14b0f836307ee4c74a278c4f15ae15d41f2810b074e41ca49bc727071e092c14f83a7126d19d63ad927688f7110c2c6875b277d090e7d185151f31022eb0e960b0b2e58bc2de8cad011616343ad84f1190e090c2fb85f519c64c6c60c4243ac3a58bc9cf85bd0b2e582c65680f3011616442c687550ece1d6c50185bb17a213dc23d8079028a090c2788c87202e152466f42438b7a061c28082e505ce0e6c1b393870fd62dd477a838119c5022e2cb961d2c5e582c2de8cad0b762f449cf808b0b7a338c66f81df8fee336a045ccdf1406280497893db2c4a182c643854925de485404593a707ee58cc23c80272c61022e38f87950cc21efc34f92e30d361c2423c847f0dde0f4c33a80dd011649f40ef824320d200ba90accdb1832321c66f8cd507fa1af41f286ab242958d615783aca4a3494441d894124e1583e3df847301124c1495253d9ac1e11e22d7c2c7070a4f6223dd2f127b607442d780e508f558a609c9629023213e42c6447b88f64bae975847eac6711ec23f87092a5d58c638895e6ac5f582c2de85bb195a110c5e8539f828e4e7c0e8561d8b625872a73c6f329cd58b6331865f01020f6ab15c0d7233158a609c9627ab9651c42c9561d8b6e5872b12c4f10c121632b11c74f0eba0b92b10c331254503ce09f8107061e03cc2c9561f804e00ac27b815b0b255876634880318d9586e06e9619811249f2977c0e525de1372b05c59f2c15585e62096158b7a32b2b09c7f118a558462df85bd1745484e7d1921f0912484ab07c71124fa120ab06c3e50d4a494ab05c5ab0b4a3152b04d2f91196156aa5ec3d707720eec255506981fa52f2415d0691055581e0e981faac0b007400a8143084a0212b01c41b0109580632281d0abff106424f83f6abfb18640e855a181c25682afdc64903a10a0e24f80bc84f709ec36e8282abf318ec2b154d3821a534c1f5552d8b061732032c6950419018603280612a5922264448556abef108c1ed55f5883a0feaaf9c733099157c606e95ef88ea02aaaf6c1492bd710a42b455e981ba02aaaf3c0dd24f90ee61dc841707ad18363cb860d0b39579620283e6abc708dc042431186220c543b455e188360fdaaefc08701aa02aaaeec46d01550c2e076811886070c2c1818768abb703bcae355d9802a007404255d78026006c04240f181e2041aaeac079273f01f42b653558a522efa97bd2f7065d0fa61db868307d12efe09e94708b67035493e45af8072037404245ad88060edc1f383cd110e22422cec7250fdd1196306939e86f30de423244a9895216b45df85af0b662e82254c59d0b59128e9aa85bd0b5616fc5d0428d894612a43774285850a0a3437755d380f2020426e426980fe020434b86bc84c309843628268aba3107434b83beab9f18fc0e855cd827a14a408c4871903221c419341ff909607faae5c53101f20462252c4a526dd572607a92bcab8f050c08355c5894e0fda0f6c21103a607b2449c4a72331001644992f9000a0f9a937c0e724dd247648e8e7502d239faa32c70f0ea65192ad8d5b102fe05a468855c38a2a3642ae0c8e311e54a6694c8287063a083230fce5d0c3e398aadfc08f25a556f66d586351b5156ee71581691b6956e6026804f295d56de0618d48ab3f355c0978dc898b31aac62c55778cc2567cabb83cb17c22f7e3518bdeab3f1ab43528bdd07963182aced59d1c8a102c72b5349ab3e4d246f355b5826604ac6b555b38dce56bc3b187650cc219943a9804f2532083496982e5061a03faad8cd9f02ce347aad7c03d00720a02ad6c6e70eca1d4c13f953f05c956ae97c87af10de0cbaad4c1430ad9569e06980c51a91569621083daa98b197c3308c99298a323aad1c13701da041aad0c4710155567e10e82171ba55676209840f1c794cc60e99330ab37566c0bd81691aa9566e6b081651b3d566606480d11a4d565e23a83dcab2b) (ReplayFast.packedGroup 6 0x5d363bd9466ae8f1b84ba3574b8f2e1da2ba4d30b121d5c4e15c91c909c65c4c45d574789e218242ca5625ac4a1b84b9957438f7e13c43cf9742ae8b00f401d82e8ae871deca78511b829a492a82ec5f123693dce88d905d03363dcaba0c7f715251f562e387d4ae7f0f8491857138f72491cb8944db89b64e42b9ec7f7195d5856b059614ae771d542a057398f2e18243f557378f7a1c9c946531b8c164c6a9d8c77b27615cd63a987ceae6718249725713ae26244ab98cf8f20fe066c8a0572f883e0f7ab96c1851d45453e1c9914e8d371c7c34d54458e1e5194a2251cda3964734b95c42107bd0cfe19f88fa8a4314842b1567989ca59e233fc03f007a19fa9dbc77107964edcb7c48a789ca229ab6fc4e32dbd5ca608a84f501fd513632e944cae4f09cc1705725a54a02bab73c92711a25a94272892d116e24bc45096e72dfd5b5e23f96d709015c8e3728768aceb0ae43ba9674ae431054b0456d5adaa0d2a96fc2c325bd5c7e0a9857aadc71dd43d984e32dc55c4e3678749068916462248590aceb138cb8943cf8cd20f3a1abc24b06b60d5c16682cf2cea1b84227844d2ce6013c017571d8b465102b3dc5a32cf55c6e0b68ec6ae330f2c90a4e338e5212c26b1cd631c655c5e2069608ae2b069c7d257138f261b02b88c1532a355bee93488d109ca054cb7d570f809e014434f4849909220a2a52c78729494e4e2f79392aa371394a8d570d8e261aac3c18686ad6f0554b5b56e38cba5b8ab85c0792ad5078e16481e2ae1311242fe8590ae0f12ec90a56f188865bc2b82c50322b95c0e37f866a920f141c45c890683b7076c170570189e21da2b7fc5a128ed052e2b0814aadfb0b2c01756fb8af61b441a4542389c6508ab70c7712dc15be61e594e8adef082c18d56f582a65a92b79c023020d5bc626585fd241d5bbe040807f0d7d20beb52882f03215bb60b290d0add75b6cb74c8792cfb15ec3668914acf35b6cb5252b1848259f4b3c92b104f95b9e0b6850aadcb152464d56e38f1e2452b70c65d0f0659aa406c84310195b7e2a48508adbb17fc1ca56db8f72235446d891526265b0e367834cad4b1684b52568187ca152c91b4ff1ad863fc4b40551b886e15ea8b2d1651ede06d482746b7887e546a1cac727072a1adab6cc0270056056ab6bc4d107b55046994941108460f5aa1dc77d28755b563a488faada71e1c3c18b1f29863402b4cc5a12d315b46050870504c95b3e7ff8eef02f244dab66c54919455b2e38288faad9341240da8f68ad8f3d7c81f81b522715b160c28187226d5b0eb4085010a0a46bab23cf6b209606d48b1561dac8e587483c5647833e066c7c4512fac8e44bab60c1ef05c13fc67f884ff1fe544be897903d036a3d72b23d64720de068c79656bf9f5a3f8c0da8f16ad7b3b2473481b51d215aee0a0830ead730914160836d06b15ade27285ef2d6b10dc2be56b383463caaa8dc4cb096124a6a8d892906b15ac668196af99da1a9467c56ad8d5a33f2b55c75b0b293fae7f590c502da3b62b54c39328f15a9e43082fead331ddc1e596992d4b1394b4f56a3a1a244b40b38ee2a71323ac4509388ad431bcc356866cad3f10c42bd569daa0e0572b48c5a12d215a6e41088e4ad3353ec3375697897630bab4ac0df01615a4e36a86e108f15a463bb86f30d5a13941e584310cd653ec2bd52d9804e4b62b47c0671162130a9b1c193223d40469b1901102fa0604740568d9fea43440b68ee2ad1701441f9802ead134b042bd5687827a0462b42c20b29b951ce3ce947299d31aac6745683a0d20572b40d1c11fea140c8d8567f8b7616945e4567d84fe577c14c567b89ca15eab3cc27f2bbe511ab3bc2e52b464a8a33cc3b90cf21074a9256758ece0d4c2c9567385364c1c15152bda5424af42a05671804e02f2b37c2cd2b5a0d6aa92d5250d7a19e2b36c6f904c959ae3db84e5122553b6a8d892906b51a3647b868c9a3b3474a558d9c8da710c436988fb2626235c92152618ef6519c1b795ad24c152ae04480aea4c30b04a7680ef24c252ac17254ed858253b40fa807f045e041c17256698e461e6c34e869f046e107435f56678fe21fcc633566582760462b31c24b2551598615c815509d649b49fa53cb8c064f2a0f1c249040a078ab2fc6fb0ee619b296fc767058a4b7c2ca44f789ee11342c6527989a649e2b2ec76f0ee631b264ac7b91929596e11b86beacb32d240a98c44acaf1c3c53b5655a462530cad9c41d07ed541e2789506ab5b0094014815c8fa71f4c3e886d50e9e1fa24a1c7d30db6250a62cc6ad18b14b0e32e92c28003101c0004889881a2222a3dc6d72b594fce36b95b284db197c136454b8bde152a9f6c78527d9146e3c9851aa46b16d491a43c180a20f0247fc6f711fd49fe218927ea4a317dc928411180e604428e4c79328f5470e2d593f291b317c446c487f8be221fa453c777114d08968e491c283b708940ed564985725922a99c1292a654cbe026932e9f470cc47d1560f88e2583a1f4c40f07d1587e226961e83fb085c0fe5653843607aab28c4290d79504e2f89412a76b17f49da542986d250a21f7c5fd07dd5036400940ca80f1fcca03564f884215a2235c42708d50c2e09b830aa9270844a4954e98de653a291bc71b246d52ce21194b2a78f16f49e35491845a5242a51c0c72945)) (q (ReplayFast.packedGroup 6 0x5be491b8abf1596171c1234c83867a0dd48f44c1b855e2bb25e5ca49275a2abc15c8787239a1dc46418c890ac62f2c6678cc918fe4c742a486b5198e55bcb7091f911e6247c8b0970c9797322464184e5155e0ae43c391cd0f7229243b8865b2cd62084479891f11ca306c98e94610d6a158c3c387712ec61ab4b7c8bb317961524b86916123f1306e27282b90ee21ee43c3865b122a235443c8c1a9913320c3c391cd155e1dc46448ccf0f2e1fac652c5d52e79322664184e5155e0ae43c391cd0f7229243b8865b122a21e446a93af183713943dd85a502a65c442bd8c1b0da210ac39488e7288a0d7c54b4c83955e0ae43c391cd0f721dc4641911b0ac632246578ca52c2a31cc98e865b0d5a244c2a486b511e6247c8fc8ca722c30bbc3d84c8994920dd4524939d0b8e165c88d8563155e0ae43c391cd0f7232246678c7f263a152435a8cc70cba55bc99991e902f606140b791611e1a5dac8834c8994924e742e385972236320c55791cd0d5a322498e837d0d6a158c5578a4923a647e42a4835f2e9a29fa644cc8917a6138c2a493b6a73b29241ba911b19062abc15c8787239a1ee452487710fa6333c644865b09c64e7288dcc83239a2abc88d8caf194a4c7435686b502be0df40a790eca237320c55782b9239a29241849739199e0dd4bae85970b8e2f4cb7c88e511da49a44519773152e08ec1af92cf0696446c60d57738e1e4ac2baed7611491334611d8bd306be5be4bae8344990747345578cdd19524c74b9c86b519a2158c641956f0a920df48fc569bad365be28e6c3092ee21fdc8e657658136117a8e6ca4906ea29249398aaf239a32a45248cc92eca139415c87710f721e0432d891510f25d7a8e6c309239a5dc63fb8afca86f13c4a1b576f8eaa16328e6ca49275a29241ba87f714924734bb2d74d15254736557837f0fee332452487712ebe0d7c43d93b111d62f349a283cb0f524732bb1ccc9179a4f84668575f86be5922958c2af2561585627284e318e55026014815a966f0ddc1d84aafa8124c745b78b71275e2d4cb0a93c30a92138c38986ab0cba0c2455787870ee2175492983e5166e182c28d8b61117e22ec47b966b05ee5c32b0aca4928124c745b78b710d564ebc5a985490ac647e49d686b4a92f0e0c5575409a4ca2dda9f6c13d26494db62fb91c899c717c43ef4c8189e2181cbaf924a94930c245248c8099ab10dc9f64a4994920df4bb24c879c62338a60cd4e3023d1a3634688be94930c24524976503be3064640cb010ffa2bf260cd739263a32043dc87710f0e0ae49b68c8719aa138c48988f319b64f0c355860b246e30629b6d7390ffa16f41b196751905077e71881de9c6b16f41b196749c631ff4a044cad8c164f0a576c24129d529269b68a492eca58542e68e3506121dc45768b01195a1e1c2728153122a5b6c43c956095db585418487710fe22bb45818e31195d2bb6b0a87fd0ee24c745768ca91c6313941b194a495db0c243b88aed15f613941b194968d8f1b1c3ef4c818ac6197471885491901292618497630b9a585452482b92ecb2dd43fe8b7094932c0455783632df6473c4938373278e2922ab0d56106995d8e5b082b915d94fa608585eb02a24bd49f48576ad971ee411d842d2d954f863b893e0aebf1e6c1fa950f2b921502ba1c5f12e7b0df415c87b909ca0554a8d857d2cef1b44366926d12490d0e1a188faaa370df415c81552db50c261c58308a4cb1fdc5b84cd78be215da3eac91510261b342bd43ab8a9217ac8824309aa360dd415f877b06620b94ad182e30faa15bc18c83090cce4a741bc8241055e172c93283ab014e22d609f81d086130c2445a951b06ea1fdcbb248b5aa360dd415f877b06620b94ad196210f3204043ea84e50ee2322466e8cd70a92169445a4309aa361dec15f879f2e7a199c198837505c659dc184831f2e9a4a72184c2bf2b460c24172573daa365cf41ba87f724e63322b9ec79f0ef60afc19883752cee0e34bb156d586be08ec37c96d48fab1f543fb973d0faa5d7c35686f32a361dc415f877b06620dd417282e30202568c0f2866d11ca23b444a88b919ae0e3464484e30a9214242cb87d099af0cc4b1083190f32335ab9ed75f0cce5cf4a8d879f057e1dec19883752e860b9417194652b464a7418f575faa365d34baf576b811257a2bafc7d52a360afc3bd833106ea0b9417195a32ebe4a7418c838d0fee333a45ac509116a23cabafd3ad2a355cf63ea944f2e791f56bb58ca92ebe1f54ba6951a8fab546c549835f057e1dec198837505c607944088bcd0e1a1f52aa7c71d029e0e042fc954f0fbd5db69349256aed7546c1ba9764aed3053c92b957903215d96bb28cc8aecf584c0ad53338ee2138c2a48821266553fe1e594ff26895d96939951aaec749cc66757618ef61f429cec82111ca5be49ce8bd2aebb49a44725759857e0cc418d4cd783ee082cb868cd6aa375d74a2781df83be338a960d2c12a3548ee0aa85a3247621f4989881312665d62bafd40516e15d763fe944f28115d6e3cc87e90fd61c9430757598f961b0cb3d5757840a0c6a491c6a51245511e157827f2962511abaac5af058e0d9c19881dbac420c6cad181daaea72344a2053ed87ca4fb2b42c241055e5a12ba8c0d701795d3e3a9865f253a0b8a653cca92e1a329ab7ec2c92df9) (q (ReplayFast.packedGroup 6 0x175444243d383ce3bec3b8837d05721e1c1e68cc52a0e328c271810b0b86053c3dc833b05da547490592ed09f2056c044808f1b120f4c1a392a110f217d4a268c2f1a02132c390952a87a7170ca83844306ba062c0c483d301e639ca6c4c10b09c61dc43c382b90f72362474f874d26664c4c0c289eaa6db235446d891526261b3c1a547d591ce21e43ea887ca5430df43b887872e254a3611882e0a46b17fc90551c98b4a31ea442d1c91176491c44252098b4a331250dc081143546d62ff93c29df71dec984451b8bc2146a671c77b2411331e1be834c996313942718c7c990f0dcc60d467f8e0e19fa640c14f13d655e491a4bcd8bf613c4224924f2a1e191c9d54a8984760d7ca424a1b80f213624f5c2b906fa4f124f4c7bd0f2e1da42a092a1027a538c08b494186fa331a489caa5153e334453548adae9a2a3a442d6c312251f663cd8efa805700ac083466fa48e4b8433746b18f7e1984391928c8d5f05ec7dc466fa8ae15f2277c4490bfa1652274c7b904761be447d43cd82a60f3226dc7bb190d0f363dc877109ca2f3217ed1b50fbd08fe64085ed09b508f611b965083cf079c3f887f9047a27ec62a423d83ce1fc43fb84e906fe1e1c15c8a1b143e0bf465e81530d622f8c3ec975f069a2a8c11c86c50d961b4411f823d055e1c44a75827d19da07943b797430be2504c3ef857d127a13bc27688eb100e19b433788850d5e0f323ecc7f10fee1e1c98986c91282326c6408c27263633e438c8ce28d63054c21885a90d610bf63fb81e70fe21fe4274856f05fa31a2358c5f1282615e20f3d3b903ce1fdc358835f2cad1ac69dc870d09d21fe43fb877b2a9e519c0f3837f0f0e0ae43b8835f14ce2a24a22967883cf13a4ab7877b2772519c3e885970e1a1bc427492730fee0dfc3c382b903ce2a6c5448a67288a595c3b7967883cf1fdcb24887d1026079c62287d91751079e3b8964910fa204c43c878705721ee49b687712c9221e445b887b114223ac3fb87f9178627a465889eb0796204435880a1268a446c0f3954308c2118c35788acaadf13a43fb87f90ef6553e3e885c513f631424a1c5c51285540e2fb8c7a8d934c4c4a0887d102613ac2f487df0d9215f2274c37509d21fdc3f88c68a9ff1aac91b544582a62a223ecc5a902a610c43ec87470af51f660a9823b0f7210c438286d30fb215e2a1bc153286b16a4b4f522b92021ea4915536d89ca054cb3e4efb87ea1502274c4e90ff227ea274c35d0ee21fc41bf878705721ee4274837506e64b0c2728efb02a61694b7552c38fee32f277dc37f27ea59240a98a8c99031c742f687de89d31fc41ba8c8109d13a6638e85f30fbd1ac611d86b12ebd3206a83877106ba0dfc3c382b90f720cec17683730fee2f8c55185bb2ebe028443c887d262620c44a0814f284e5da40c78c27249632041f794ab2db233e41eb8719281e1f7c27e84fb033e3becae48e98a24b040c28442fd8fe20bf276ecedd224a059c8654aed89ce0524329480d8f361c8c34e42fd85fa13a2363c7f719351ac640a96d087a7170c90584e70ca61d543b383d289d31fdc1bf82b90f6a1e1c3b88c9b0bee138c9b688bb262e1b1a273c6532c7a195217ed335048e1fdc3c3877105fa0abca1a8aa285fb50dca83837f05721ed43c38aa31436287c5108a1d17c62bb40a78ced05fa0ed40e681cf09ce509c613924b07de5934b60808489cf196c3b8893d127624e44758915248e4d14a1e84e909ce0d3435881d503d608fc40642fd99da541c5f18a1d14420dfc15c82ed06720cdc17e9427184e112464083ef0e5233e404286a50172133c96142fd864a33b43c3893d127623ac43193e105fa33e40fb9668a86f1e1c3b8943584a6541c2fd82b90f6a2f8c38280a12ebe16ec1af814f1a3a5da443d88792a9e245427e88a1184e118c92583ef0e5212dca5594bd1dd14e76b6c83dca66b1fdc3f88cbc920f196c1e5890697970c945e5531b8c0250d2184c70925b60c24017530f87c21504ae48536a4cb1e6c29d52638e164ac21e9c33926690c261e98478848f0c244fd824724c60e3c5815263861227ecbb85161ae8e5cca66ec1512d4933463b8865b2d35333e2d284e50f0e15249f44caf86ea1dec9dc92630fa12f362d296db195d27ee4fd93ad17992a5e08082e093f7091c1c39161179a1c343878247071e27ec123837b16ee333c66e8a97057233428b0d3b91799321e3949444979b091c1c78c8713f7091c1c389fa959705442f8944093fb1984a1b49fba2c249944fd930e83e707cc994847504f527ee15c87b50f0e1dc4378870f0e0e1c34ba0835f2ebe08ec43d931311d6228442987f713f627f45e68cc9159616ec92296d10cb64d1435783cb2a86079c3a6846308c222b627480d3085a10cc40388ad098d4c3e9dc9160a3a71c8ca8151cdaede1f328b0c7d703bd446e3b894fe998f0ae43db81552a3632beb749560994f182c22496ab26351b1e49d86c71225322698587ca990717acb9e4bcb83ee0bf257ec5a3278e0544ba9892695f71dc4b6f4ae18e4e4c3a565c0a115252abe1f883c2949305140e84247a80a0c2452491cd17962c0c12383752772498c3e9424794924eb45e5830914924734581973915c21524271856315fa4c7457d86ab0f06197455787b90ee22be435a91f91906208448988e511e6) (ReplayFast.packedGroup 6 0xf2c54197070d4230b4a61945f163a59d46504b6597121df45b2874f19d61fcc918480fa48e203ca258348a46349dc679511ba78e053cba44ced883a08c435f4c61a8e654c49184c5d87161d3c1059758870b0e14baa4c5986620eca5c4cb8916ca1df43a787fd24ee33ba5c4c7f116c92e1e2e1925c96cb1dec3be8b6519ea2de65bc8cf0970b0e2c5c1c33116ff0dccb1a4b798fee33b25b7c5e92c8624625b2c77b0efa2d94a028b7e96cb1dec3be8c5f19e20f34a278b0a968f17f49054b39a63633f2595c3831569262662d8c670d4a31824c2cc5918b9238635586a319e1178e2f18b8717061ff45c246b3810204622f1c5e319c5095e12b84608bc72e142f18b6f10062e0a2f1c5970bc62d1c4c489850b9217145958b6509ca240c21888d711aa23ac45088b7275a2de43bb83cb0dfa229c59c911b15065bfc285845b043a105404f81030e6623843594b5790a6099a59cc90329f6306a2f1c5e316de4cc45c485f70bf217c45ab8b39251a2d92998c5e316de1f549af8b648bc7178c2f085e516724cc45ab53dd811e4f729fac41b07f54f16047815aa74b109caf1535f8bd617bc5ab846516714d162d48705014249fa999c4bb0bde43fa998c46517114a863508a82a51b13c49d2526384224cc28c7c2752c6d3a6621887050142117c2058d8884a302bca55825106b100162038004960f092c5834e7389d6179c9c84dad82a6167c2ec95389b1316a4a3b4d1d8eca5d3a1e7c40f079d33460bc96c4994b093cb37411180d60442644c78b1d3127f63df89fc98eb0e2cb424c1b8eee50f2541c7772689299e3bb965c93f74a1c042804b095912ce19284b291df0cdc946451b80f61afa25cc6a519dd0f3628d83cd09721ffc47746cf99124fd228dc4b903ce0f4c2de87fd0ee2146c5f244b98d9e06441e683d314ce2a0c2ff860b13f6174c2b184d51006153c2d8921d17c612e46134a6794ce0642541d3c3032123be8da82468d9f4eb41e681910faa27ec36788ef14cf1e5c53348ef86be320440183d311de2eda367c3cd03221f544fd880307a616c43c382b90f721b3a533d27703211b3eba693b914ce2a6c36a8e732e66138c5414191832227ec40181e70d9e341a5e3c8031a0d1b3e4fd880307a6079c5f286cf2e9a320455246cf86be13f6ba68aa48323079c5e383d317d616ec3b8878705721ee46838c1b0322328c271854919a233d44f58879116e245428386cf078a13f49948aaa89fb028437b887b10f2228442989152da21b3439c845e8323306c0f383d3178e2fac68386f70b760f343b882b90f72053c4f5887b10f221f447588a110a620c4b7c8cf5190e2aac11d80a1259e5b440c88c2f0e722f342318d0109fa503a60dcbc703ce341c1e98beb0f0e0ae43dc835d06be2aac63a8ca309c6334460d8cf498eb2f1c0f3835f1556321c0f38bc7029e0df41af8aab07a62fac68386f70b760f3415c8cf507961ab4b7c88e511da49a4451834d2e0e1b44617845b055e0fbc5e6873907be1ad48c74bc7879a29f62e28ce292274d7c8b18fe3030e3b22477c5e125411f562ff85c50faa1f348e6874f0dc253da3eac5ff0daa1b6ca7b875b0b190f361e98771079a1f0c3fe84a30faa2f0c28dc70106c61f2c28d89268fab36241e6c7d5079a23bc65e8803048e244c27193cb18f5244e47783d30ba2128c48987710f0e0ae43dc833b02be053c4f58dad24d923be65788ef09c6244c3ea83cd07a632945e38375277229f493986d50476215c5328c74978f2f1c63b4ca597622f1e30193b9151b1b5497248ef92262a343dc82b90f0e244c3ea83d30ee25d341ba88ef014227ac0a78d1d24d92a363ea83d30ee21e1c1ba82b90f7249cc5e0865b24da27aa489c7d5079a0f4c3c382b90f720d741af891309c62a349d78c7a951b5204401824714fb5d349dc8a7d0daa299630192e4922723bc2518a8d178e39cc60d8cb491df49cca4088ef19a25d3454348efae9a29923eac3cd0ee21e1c65293c2879b0f3448983d303ce1f5465f8bc9151e331411d8857115b4eb465b48578b76028437b83cb2df223b447788a310ae118c39c96d08fab0f3448987710f0e13943ea85a112811f5627283d30ee2079c3c382b90f7229ac11d967f02a61f521e6c1e704a622b41e981e726660dcc1e6491387a6079c3c382b924c6244c1af8a8e92270d743dc84e506be2aac9398912a4c70d741e981e704a64ccc1e688ad915a33121e6c3d303ce1e1c15c87b905da13942d08e73079a0dec931977319e94cceba68beaa46b168c2dc8bc29ce71dc4739522b884a135a739c65b120e0f2c37e922a91871fac3f6874f0daa1f3a34dc7950d35146e93489ea89c3110c38685c723990f4e1e989fb10061ffc2709461275e0df40e4814f0a36326a270c3d328c2138228dc4e30a36042c2f088c3107606ea270c9fb10061ffc0f38d0687a70f4c3fe8e731b1216f41b193cb09c20df4b3a8c7689c31dc42ff920b09c21d6ca1894a49ce70f4c3fe81e71b1232fca8385bd06c632741be96749b131dc43c3888589ca168c4a043d39df60f4c6c493cb110a1384271923518f5221677d83d31b124f2c3b8878705721ee473985d50bfe31ec1be814f110939ce9e183d29b131dc43c384e50b4a25021e9cefb0ee2079c3c382b90f720df40a783cd198a541c65184e307a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1dec3ef871918ba33e2641c1150fe21dec08a8b7f8fee31a2485c7f10229240612d917e91fb17bc21748c78bf21f7a44ac5950c7e164a420c5d10c9d095e36882569013037ca5d46cf87961bec6c496e70f9605cc0c296a5271a0d0a2b9c23b07020d2225fd61900fa01e40e785690cb110ce2de85bf175510be9a985a325690d1e3c98c82867f138c19f434389ca0f2c2d0850a867f1514283433d8f6a1c7421688fb10f624f4a2a8344847f50141c08b90822b1dec3a7833f067a0e141988b91022a08ec5bf8aa6822b0d0c46f890b11ca48e41a38115067e1dec3a78d03047e330419e838517222d943fd8cdf07021c5437986cf0e7610bc61584bb191215ca217c77b067e340c5b286f3022a1c541a3834311be242c367873b11ca1ed432d88fd085623b445c926924721d3c11f8cc1067a0e145c8875526861fec66f8381145e28ac3b585fd249a482c2ca859717ce05341e58433085e12fc1a6874b0e8a0af415d850b0a0e1f7c40481030bee231c2ad46cf8686239408a877b067e340c38a8b650de61ed432d88fd085649a491c83470e9e08fc660833d070a2e443aa93430ff6337c1c083310efa0a9439c814f069a0d243a2835d0fbe0ed42ea920b0b2a16345f396d90c9631741e583dd0d6a48021a1c347022a0cfc3bd874f1a0608fc660833d070a2e443aa8b6526861fec66f838115062f9c90595070bfa327c6158c89127a23dc91b8342868f0cfc3bd8d03067a2d94351834398ba33f219ec77b022a4d0c5b2833f1a061fec66f823f19820d1c64f950717ce0f2c2fd8b1b0de61dac3aa874f0d9e0d0c615833d179a19ac67e88e5112a4c3c48d43438e2a12ec21685f9284e24f447588a91506123c35086a307c20d0a367d50717ce492ca848c2b0b2e509c49a9706868f045419f877b16361e349a187b516ca196c3b584e3068e30aca13893b122a0ae49af43478ef604549a1833f1a061fec66f8715047e33045b2877d0eaa11242fe859524162f9c1e5814d0a1e2c6c97685f70216494484281c307be107c2108656867f045411f8b650ed61d5437d94070fe632ec19f84490bfa49342ca8597029a0d1c58a86cf271d2086420886e8d9f0d8c1bf86ce868f1dec08a934316ca1fcc11f8cbb280e1d5419f85fd24162f841e5924d089216540a685970df61dac3a7838506622e2c1b187cb125e249c4759269183624043a58821068d24060f283630f96249c934892d116e142c08082e106e61a3692b8aa0867f0cfc08a87f3047e32eca03877b26862d9432d876b0e9e309438e94051716240464c84e30be6474c550823b06c249b458a8c5d071633dcb10975907ca04240fb868d0a3d49b63da82b924da4afa0edc7570e9e0cc41c581daa3a750145c587b506e60abc1c087df1276245415c8b1520bb0cc41c583ac920350145c586fb2a0e2f842dc8901125e4e8a480c42d079650145c5865b11d62284b658c1b08c22a840f2809b06e60abc13d433f822a1fcc3c68789067e2c52410c821162a0dfc9c7482187020e145c546c186620eb22b9cbe72a0e327a11fc115047e501c11f81150ef6340c3fd8cde8687474c67e433d8d421a8ca2f8cfc847f04542b98b650ed61dec11f833d06861fcc9c745738ed61dec5b28115047e0cf49af83438f6a196c1a1857318da340c58d84e50e2a1e341bf82b9122a208449d88e50fbe17a464f931b28be4a845f345738fe6319c58a84e50b461e341bf82b906c61b021a1c65b20ba1bec3f987b518ce2c5467b84e50b461e341bf82b90e32245448086c110f2235449d95610fbe15cc1a1505d98da2c6c3c69742867b04543bd905d067a31b4a028b9118ba33f43c485f102aa0e043ef893925c24e6e2d29440867b04543f9905d067a4e3ea028b8aa0bb045438c8715067f317467b433d96ca1bec11f81150cb61dac9c784e50b461fcc19f8be120ba32643c585e9067a054cb8e433d8f6a23544098915126224fc3e5833d0fbd417698d8cf70f1217c40aa83812c865c7219fcb650df6045432d876b067e326482e93f8867f10c43da878b0bd24e6ca0d82fd067e235a9fcc23f022a2d943aa86010be20e0445387df0a861e24a878cf6a71f599c08a423f822a1dec11f9343acce31b211fc11516ca1dac9a186fb0b4608fc9c785ed26a6204c49893a386c61f2a9c7d38f022908fe9a18b650df6045432d823f271f1fcc612423f8b4613943da85ed0e3a10dc9a988d70fe623ec5c5823906ce4e8ca31837b03b21e3411f5343822a1dec6818c2b26864d7ea028b90a68710dc38b8b650cb61decb5b88d7282613a458d8b85154d2dfe1c58b7e8bbb17749fc533189c615143dc82b902161e4c9c752db8f1e5a025c4c0e709b11a2639394f6822b4aec08a81e3a80a2e4a08ac77b1a120d8c682877b1a1231bc2de876b16ca31bc3bd8d090de62e2467f86a324622fa43898a39146a1d543a787cb125e249c47588f724d219acb2f83c503ca27ac58e838b2c425d640f181f725ae1a243a2878f07c2328408a92db078600bc126928d04762aa41b980a52a454a360a7834aa46316e454193430f952e265b286f30ef63424637876b18ba2c741be923117d216e43e5892f11d622845c4523198ba2c7415c837d0ef634243a9875124622aa435894df198630b42f791c2a4630df43bd8d09223631ba5c4c6f30b72) (ReplayFast.packedGroup 6 0xd2a3b5c78b0bee1f7a3a8d40507a62dca3a2c24109f51b3e11881f48d174a94054459d9dbe059c89345538e364b12285c4372c8913ee393931089d316ac0a884e90af215dc21b84eb182e183464244e98baa17bc2ce8c1686db0db4b5c82c128765aec97944bf811200ba248c7bf2e0111ce0f28c1a887b0e04463443b8e360f9432e881f24824b1c4529519246d0f4e1be944f15fd0f2608a803d00760b9a1a7c38d2c410d2638d960c85af0b5c57442df962e0f345c642d7879a2d72132c04724c5076e3a5857683af13ac0aa857c83231d2c2be4115a57604520c7c7fd188904561a7877b031e31c408a87fd18d5063e285834f022a2d943b58755031e1ff43ff82470322075c54185b905ae23b44518c29249a1b3a0ebc115031e1ff41a781d7032204540c787ff048e1ff45b286fb0a160d3c3be876b0e9e2f942de87cb125e249c47b926903b60dcc1b38aa5171e146488d823b029e0dec94697590e8a31740fb8cfb0d6a1a1c345910b0e360f840af96f11851076e08a818f0ffa0d3ca0281da832306441a78115031e09943fe8be484cb142c5b2876b031e1bec918835d280a04543fe834f03b7076c28c4255879a0d8452841db86620e2cb1a81da832304540c787ff048e1ff45b286fb069e1dac2e18191197e30a447e81d786c613ea0eac41d07f1064608a818f0ffe091c265843f0b861ff41a787530ea232fc0c88729298e12ac55285d515f9064639483e1069e04540c787fd087e142c3a987510e9e531ca028aa5171e4f1c1e9911b125e2c641bd88f72eb246c40fb87830d15063e1a781150ef60644662818f03aa170c13241d58ef60d3c0ea8c2f0322331408a8755249a09920c7c34f0ef62fac0eb850b16ca2a0c476883111ca49a41e581d5185e064466281150efa1d5416f924d0bfa165ca02939d029a2faca028255172a2aac11d835f01424c3c1a481a5031d0b7e3bd834f022a09965e3824683af142c5b28a8311da22e41e5877b069e07546178191198a112408a876b0eaa13bc9258593048e328c2cb833e83230d3c3bd850b16ca06445f58a8311ca234466e419196ca1dec1a787510ea6075461794df15561bfc3db856f147628fc28581150cb61df43b5874f280a2e540c8815504762c7c1c58c5d2eb21ad46808d0703ee5b4c389880325ae091c47984cb03b6238c42796e124820d7416f815f2e0619b40eb82bd087610f47e89101079207a4403810304ca202a0eac77b069e341c3bd834f022a075412ac373280a0abc5ca819120ba2c7a0eac1d5022a200c123877b069e1c5c2428b650eaa2aaca028b9503220d7c11d8b1f10ae31745f595072416175480341d583aa235c3bd834f1f4d07563bd825526d2075212acb650de6142c3b588eb0cd60f141a7877b022a5be45f5866d11d2200c1238717090a1d54a83920b123617542a490070d621dec1a78aab0eaa2e1c90595070b862d94379850b03d6124425b86410c8a11cc12a873b05be096c7438f0902fa3b12248c4bf0905095625b864108e61cec12d82591dd907ae2e1844319061204269961883ab1dac5b2850b0de623ac33681e50cd60f241a7877b022a5be45f588e90e2e196c66281eb086e23ec11c8fa711aa22dc0ea849109d22aac388837304fa154c1528255097a1cea274c71709d20b6a2a9ccc509ca48248924491869e1dec66284e50ed62d9428586f30cda079408a821b03d21ec4555878706e62c7c9048331152d07563bd834f0e2e2d9432d86f3198a10dc47d82390bde1dac28588eb0cda079433583c9022a5be45f588e9115228ec51f855303aa1cec25e825503d245fc5554255947628fc40b883f122e0b6a0eac7170e7208640ea8491107e031440b41eb923e4b847d341d5843209540ea81eaa3630d3c67d8c5d16312a5e54b8508a00f30bc68092a119453e9e66292092725320e22185c308f11b3e3678cbe9237328c3fe8c9c8a1704541a786a116ca1ab463586a50a1633ea485c4372581142ea61850a8a332c64286c3cd171d142e58c83cd09f750145c744618f0a14621efcb9503222c7a16dd40517290b5e3b58b65022a0f2c37e8a8311da228cb8c842d08c222e4228877d07be53d497f84fb0f5a0b6c8d882d70a1513ee3b58b65150623b445c83cb0dfa0d3c3bd850d030a48c48ea837315550b6e08a87ad09f646c416d900687bf1214903952f07ba0f7c90c802700fa122405e8fa685af0b5c0c291d4869f04543f8877b022a242c2fc891b266a11241a7491b8fee309a1a7c90b0baa1d5499a858d27f2045464185e5048e1d3c394834f0eaa242c2ea933527da17e42fb8c83022a2d943bd83e112361fdc9d1491ba7c2570448d53f9921604542fb877b0d8d4fb648585d5266a1d5408a8c830bca091c905877b0fee2f8a9d1cc9b184e2f3467c491b8d4a246a5e6d45f2a1e2f349f687d8a66b242c2f881150ef64cd29c6cb4503ce2b5a9a9c5f10bee30c2131c2670196098a132c0d3019a0992569cb3f03ce2b4a98dcb1703ce2e32491c54f048d242e08a877b1246242c3fb942ca61f094c05094ab1dfd4afe48188a711ae1ea44758a82a5431524271960ca3a70fc4255517f855e1c44644c37304f9248e3bd8b65022a242c1c081e70e9e1fdc0ec8c89127a23dc8bf8cf9124607dc1c59758a2ff04543fb81e718ba0762644c1150f02)) (q (ReplayFast.packedGroup 6 0x2e3c24e85f716b1127624e85c50d0e2e3c92785f9167512763438b8f0bca2dc224bc419093a136424b86ee8bb303b4a0a45c780a2580a24ac2c128f108e69c784e1047234142f284950bb232ec2e393b117c1171e24a85c70bb232ec22885db0c0e492c3448aa129560d7c05083751de11a26ba684948bb7125448b8c2509c208e468292672eda226a24ac2390929171e11c8d0509c223b463385c70eee176a2e3c5c70bb74eb467545c78bb232ec2ed85c717c2165c64c8c6709c61384a3a82391a0a0f2c28388b324d25d3434645db89c23264a3a86190ac6319c2d8837523ca0d7c34444959a0a23b4270434d843e4cfa11cc5d9197632b42ec8cbb0e4e5ccc64c944f162a0ae41be8c25047207dc981886511ee154c4b38cf68473309424a80b3029e13842ec8cbb0e4e5ccc64c85e1289e2c54085942105720df41c7931d054633dc11c83e5069a21e443e93171072147431b81ba892b309427085d919761c9cb998c990bc2513c58a810b06fa176c36586d104762a840a781c1106e22a49b2849517c20f943588cf68bb713842ec8cbb0e4e5ccc64c85e1289e2c5408582b906fa053c43b45d98bb61d449eb8b8b02a61bfc2ec877b11b64c4c3c1891a8ea3340c2ed8751283e2e2a3a8c751102624c446d931309c2167c0a983630e822a8440786c50df6239c6759641162917662ed85d909c11d462ed84e10fb62e2c1c488c70bb317642eb8750918f176c3ed8b8b071205443bdc5db09c2167c3bd47db8bb613842cf81531b5a309437f860d2ab6326237fc38f0bb723ec5c5815309c234142ed940d1a06231c46d931312361f6c1ba87b724e633ac32d974d15420d7c11d86ff0da651845f0491b82a623f448bd74d154123f61af91ba91f71384a06925b1a0523b63fa8d02918f13842cf944118cd22f609d94708f070df4a278b1489c315f4a028b8b0f060adc2708cbb18ce13942f885a50aee236c98988d324ae0d8c550974d1a0522962189128914710fc26584ae8afb0adc682857d184a219e30293c28afb34142be93af193115f615b84e1197617bc21b886717163414a278b1505720df40aa84eb0afa235446d88632626215449281f704760e3c3a28aa090cf341415b8389289e4f0c98e8b150baa180c3c88c9902160e4c2708cbb09d614fc45e931d0c0a053467b8c25086e0f9498c857c8f070adc2708782901f50043e5458f8e060d943e544e189c2171468185c317c21c04a008c670b2e50145c583630f9624bc49388eb24d227ac58a858f2dba34122c7c36313d62c5492b886715411386270880f1a06163c68285d50bf632643c585fd184a1c7445192551715228e9248688901f319c2de858f1a0a13842fe8c250bf64e3c64c871d0f1610f449c8363101d219e08a96411f4611cc675480f870250040a7880e89c31384681858f1a0a219c633938f0b7a0e041b1911b23d60dcc55044e18b1e341443384f7262a138463383dd19d64f245f048678bee17e464c924f18491a261bc8aa08b1f1a242248c250dc217fca7b96250c261d6c3cc8c9919ee48bc2c78b1507ca4bb42fa810b21151a262ff858d0eb61a2242bc6030fd521561be93fe8a174b84285485182f23b9a427c1951f21207e39284b4900f1fd415b46c98bd213ac364866f069a24e436587de8f07054465d477b8aee15e427584370ea332643068c2488c713acb5a43d3887e38ca15bc46319be0f4c65593b119b22f3c2318cdf056e228ca028b730ea22a5411d835f01420dd467192730b2e332c62983cb08ba1ce439996d110a22a0a3a8c4632e9a337a361c41907f51b061b986c088c7118c4038afe88c750145b9836313d64c4c4998463152a0f4c655940719c21b0cb9b875924ed1b0ea028b7306c62f3c38085bf0f961dcc6438cca88c750145b984632236314a2a9c78f0aa519ee3df97230b2913a63c487de88c750145b983810ef50826104938687a7314c1e98ce1056e204ca028b7302aa17c49cd43d389d2337ca028b73056e204c33d870d179e0f4c35d8c8487a7118c2748cdf0cf61c345e784310e0e332c32d940516e61c3c54a823b19b20adc40987172d9621ec0aa85ef0afa1d2c1e9834c8d7713aca1b46a18bde15e233dc4e92772337a274c67b152a1e0c15b88130d422bfc3cc838d09d11a862d5940516e6054c3c183610476239c39f86878baa4f0a33dc5ab280a2dcc0a9836306e61f0c2b7815f0b9a437a231c465182d117623186c308b913ee330865f0d750adea028b730ea2337ca038ce107a619ec1b08a9506ba0adc43382af048249dca27838f075a13ec3bf8bcb15fd19ee3a88cdf280e33844278a9504820e3c27d81f7103e0adc66c88f910fa50145b983d324ee4c741a2874f0efe334c93d86cb0d0e4b5c350867b1995213e43e82b7280a2dcc11d8345103e2bfcb24877a903f1d4466f8807a89e1e0ea038ce08ea31d44670885510fa50145b9974d0f062a54baf8afe8f0750145b9811506ea0afc198974d28c20b8c54a8a89179d1d4615b887d280a2dccba68a9504760d7c3a883448efb0e34ba68799022a0dd4198975905c649cc94e42b7a80a2dcc15c8aff056e513c67042b7a80a2dcc08a82b915fe0adc476940719be4ee4a30837506621c1c5e782e31996079460d8c528ef70f4c670474186c21c0c11d887d126216ac0a987cb0e82) (q (ReplayFast.packedGroup 6 0x1994331808f01de00ba64cc6f50df633ba576c6df0dce0a6c3d88e38923f1ad471c48e382f234523d8c6610cca1e46115820c84cb1e4412a82b50eca1d4c132479184aa1d943a982e30f221d4c36b87b111c60d8c1af87cf1555238e3a987650dae4ef452f87cf1a09233e6bc8d910d06360a3d8c2b50cc21d4c12a876505c649ec17286e728ca0abca3d83590bb221cc3d8814f172921ce6cb8d7305e6366a3d8c363171e1ff45c94791856a198493d86df0dce197c332806d009607d4157829c8afb55446dc42659c1e15f41728d1d0bb209922bec66104aa383c3b282b50dce1b5c3a982af04fa49ec6f682f31afe176417242659afe0bcc6f642559b5a2e2c25c8e2b04aa09941d48c991ba10f7e1ef8c7084cb36b45c584b91c561d4c36b87cf04aa150c19282b50dce197c3308e0d066e26bc132827d03ca15f46778d0704721dccb2f88e3123e2c643c887b08afb1b5c373827d02921d643b19547119e1094323864119561bfc57642658cbe19940fa8de704b22a9455487fd1555095612a8dad04c914360bc8d3084cb1d949de4255971612e472e82b5200e37ec36b82551c8a5564200841f1cae4ee431988731bce00d46d68e2b0a1a551c1d48dd10266034468282648a1b2c642be850d18d521ce25c8b8b05b20b4c6b88e2b10e605ec0c281891b6a37446988e61011257c212acb8b0972397436b825505b24ee46b885031f4f31c4642cc8518d509565c584b90dce1b5c6d68fa70282095413e83a9061e56ec6e8425584aa36b615a90070dbe1b9c1d18dac84ab1d4c5c584b9056a1b5c3e78e2b1a0a095455551258cbe198c3a9930907b933ee8938e4698bb44946e244b998ba197c3308239097233ea8bfd17f082a104c728517fa93e3972894c65f0cc6554a893ce570d0637d2892cdb90d06374282ec40f082a38fa803c6610cca08a26efce3b0cd2377a7eacd231a52140c6864fa78eca1d4c1744edfaabe355a718c5031ae1374e1948dd098cf319c7034dad872e0a6a12acaa914be095453d4ac995922ebc5f483cd166134161af83651729340eaeb927c99ef10a46704cbb997633ae0bc81671aa933a611b8b6499c308d427d4cdf8cbe199462b4cdd9a3e387c22a8e2299b3344c6dd825b1b6d334e0fa82d304fd332e6b98d370336364a65dcfd51aad32b621484fa8d4310dc3504cab807a1b9c36b827f03de03840424c5388da0f625e3c6610cc614b41fd4a3d9ba619a46f84a258eb21d9418e8287295d0ca6ab38db6856b289462e8b8b056a0dd419443418b660a7a194c2b506521b7c373865f06e62aac1a08e0d07160a6c14f929d0b66379c12d8d3086830cc43ac87650ea60e64138831d2b460b9a15ac3312b720ca43b28753195628f417282e3178e07bc1a08c53056a04dc042830b1a1226bc2af956286830ca43739463172a38ac19895b928f636d41a0838b1c712f1e19887650eb234745e34cab8dae5cd264cc35d02f656ecaed8d7086530cc4adc83290f86289417686e50ec6197c33086b518ba26bc70e8e5d0ffa32646e886490c8639842c685ab1985326651b8a33146a197c6798c5d0dca1b5c33281312a82592c63786471c8a56741e58e572a8e2fa4068847d255e524410d8de6919f0ea4326954686530cc4194487382de059471583a51ba10ca619487650cbe19943a98cab2b46556417382e5010615761b981f4865328943fe8cad066232643e182ed1716391470e89af081a04d4194861910e6233c2ae85bd079650147308be91726170c0a7815f1b6932b6512865f0ffa33ca655c7590eca24da64ccc5d144932163fe8c6e98cf35742818e0083ab198433181d498bb198462e86ad0d4633fa62ec65f0cc233a46794c538eb21b9c3b286d70cc2199462942718cbe19941388c57845a07d2629d299295d30966f186691c812f86372865f0dae198c20f8b8788fe0f72512c6610cbe1ad4198838b170e197c6778a29144a198467d87590eca0c7411c86a51ba22f8471c4c17aac608e25f0c1a1032e35446da8bcf81ea56fa5e3c38b06352e1e32f8cef145228943308cfb0eb21d941988b8707360e9c18e831b02722e2c11c86a52ac638745e382030dbe1b9c9a84bcb81ae0a7a5e3c3a70cc233ec32f8cef0d4a383410f8a23144e10042128e5701a624340968d710616157c9784b8b8cbe198435a4b8784721b9ca318b8f0cbe33bc3308cfb0dae1d4c35286b51c561f3c1b18d0696ff0e2c1d94b73abaa2dc621284dc9287250c15b4b65884e13ea57fcaff0c7218dc90e4b15962a08e440088e119f92c563ff88032d5d2bfe8ae863322ad2a8608a974526e92a5e35e823d084e195a54ac7f10fe608e2528cb7f18d9077e0ef89af94a226bc15b41df83be0adc544c7fb0471077e3fc81de94a3250c7188bc6935f50346844943848e315a485c65d0e36242a48dc425264d142e2858938922f106404248fb8b6e582c2d88c4891db091c15b48c78daa58e2459c74f0eaa1bfa43bd2231f4a122490b48378f2e13c437f481f8892207a392c725087e12d238fc71f0f2a5c3a407c06b00de15a23edc39d0fd11e0e20d842509551dee30293c08ea30dac4a143858f3e0e1237fc04d00a21502365c9b1135e00ba24ed40509391a362fb85f918051a1e3ae92bc893b12745c68687171e1a263f882388bb71c4497e449d8d0e) (ReplayFast.packedGroup 6 0x245e0c38e4102f2370c1978e01001e384c35cc64b0c9238f471f87390f5a08e2353c7590eca074409c8936865f0cbc6918179030a37b46e1432f801e384c330866501be245c1978df1050e089c10686a71c5a289435c81391c7a15940e849179b86560c0bd918f1c3d1a9e353800f1c26245c09680330cc21994113820d05da28948dd92f910de383a353c04700861a9a48bc00f1c26040410f821b1c0246c46ee44bf8cca198c01c84be8d73003c70980d3018e1ae2353c6a71a89211e39b8238907f577c69146b99c02351419786a7851237c2204ce43033e3602007c00f0812370a007c00f01ca0e7c7168a490acb1d6436f86451ae6390a204c409001e05e40be8d232c5e3902204cda3081205b469144099b4610240b786b88813370c6d18409032a3512204cdc31b46003caae83078332390a007c00f107e00cc1838df1008e15943538e010426211c6e1812b1c7a1ce4204890c908f1a9c183839f104f1b7c373829a903705c40c38da32976348a35cc3a51c3d1a9e35c86a6902f18fc5bc46b98d7235140d092308d730ea46e186b91afa481a35cc3071be2003c41f88171bba348c35c83a31c3d205e32f866529220b4c48b46b984be524a2b2ce3d0cbe199406980c7019a38046a28d23292236846ee825329250c1e2048e3d060e034c0638e0105123512204c40124310c1e1839007061a3604091891b0066206c42d8dad245e3802183d007060e38b41868d81081238041448d7e8813197c33082210d6a3912007c0330dbe1b9c413800f200e0c341838dad05da246c6c084091c5a380414f812301d206dc0ce81a9021a390c6e18da30a1e035cb1d88931c7a38ec06994c1102e38fc11095ed1c89003e6f886b91b02048c8ea8033008e102440b8565001e38f22b2c0d301a21a9c700400f8d7210246c08df1108e22442b284250832109c71f8e3b1c8a14540fe8683001e0faa2b2cdf10d72360409191d50066011c4138409102e1d643b2875f0cc21d4c2b28e3f2aca0f0471d905d298115966f886b91b02048c8ea8033008e209c20488170292490428791271c8619042b2524181d2048c086905d85f638b41ce905d1c0110266c086610cc6100490c8ce91c8a102471d83f90936127c72181b51a89336620087590eca1d7c33087531c7e101cab28cd8a433197c33092408d73486471686b9073a380235cd2191c5a1ae482ec0cf24a91ae66f88213243238b402380330d72498c40b46b98cbe1984200905d0d723912931c12b24ab0e7c6e152418d725672918c39d1c5948be06987390555486690c86df0dce0dec14d521987520e8c6e1920782f6387a5bcce431c5a1d6436f8b78a3ab197c33282110426377470082712922245e48b8d22a24f143c33086630a26145c71f93f51c7536b611986610cca0834143830d051238b46c08d7f8366351248dc047008a37c41868d80922f061470f46a78752370a197c215008e197c332832f00761a9c8938d7f23aa481c6e180e3027e245c6d6832b1b0221a44378825108a07ec00181d325f2377411694911a4603046a2804b1956246c0428da31c7e1064a998e3aa40f0cbc89391d51afe1a9c10a80470cbe1994196886910de21140fd800303a64be46ee80c92922348a48bc32f026e013489391d51afe00ec10a80e31b5a0cac93788691c8a21140fd820103a61a0c6ee8e3b045a245a8eac131024e370c6c080ed29b1449e19782ed05e617646c04dad9c7a0c943b2865f0cca1d4c6d680cd018e348c6a294911afa0b8a353c32503ee197c3308d7f23763604a5782f3224e391458486a71621449e2008ce0865f0c948d8912705e6360419791bb880241746708e44865f0c948d8912705de38b48dd8dc323aa35940969595042a011c97c886f1afe0cba8eac0c30516351282ec40120ba10245e38e3aa3770c948d8912705de0e8471651b18eca1d4c13882e4a24f359409682151bba074c0fd884510d20c9a707cd7f065537b61d38e1e9aff35fc67084290f5a38fa6d6ce3d042a011c195886910de21140fd800303a64be46ee959d080a00f411692871c75368604395289aff1eac7224d7d810e02a26b9c37b16f133661e08e3a96f31fbc58cc7dd04a91ec606180cf1a7d143654a8b7889731a943518238856b35fc0c981951a690996025804f05450956132837b04aa0ad436f86e70eca19843a98b19053649ec17382b50dbe09941bd86e705361ec42868255097238741788cd8963309941bd8255056a1b7c37387650ea62bb415782a31632337c02583a705ce16cc25c8b8b1ba232ac6da81671a61347617d8d7c96331b7c37387650ea634741718cdf05351436286891f8dae4ee2286c2b5123d099615a82650dae1d4c58c82b504ca14341ba8b1e96331f3c48fcb1f0a1b0ad458e87fd1631099632f866104ca14341cc84b9123d33662ec8d9095db19843328227041915f62be8dbc8a1b1b9c36f933904ca0ad433086650a1a0a7c14e8387073612e410687b11aa201d46e88195034636d473193792a81143615a8aed04ca14341c3839b1b421b9c36f933904aa0ad43b287530b660b9c2ec8d73029e297c66c819302ce343a6d0c37304c9143615a86df0dce198493d829b073612e41b9865f0cca1b3c16e8dd10b6614346b84d7f9aea069c69c4aed89722bb26b9ccab1b420a4c4394cab8076)))) (q (q (ReplayFast.packedGroup 6 0x1b7c05984af1b5e1d8c372859302a2398432f8661181630343528c1097fb003c5f0c65f0cc6565a423c65f0cc6211c1ee84e1915e36a423a8e5302ee05c47118d692c9604fc2708b8b1cad138672887a91afe18642708735074e3812423c661090a0bac2448da514da11d4725817702e238846b3813f2ab2592c72484231c9e041c16a80231c2a02a43d788471c0529b632f866307b922be32f8663083e314a262c0b3001e1b7c3728661098a22bc53680892bba12c4175809d0eb229b466c87630cc2003c36f86e501660224aee84b105d61504691961b28ca2f84330800f05d6592c37d4be18dbe1b9405984b10ec616345fd8c070b56397c0da8d8a94db003c5368a7f97c25562536c0b3001e1b7c3728661225212c41758a6d013b027472a84891c9929b6007964b0cc20bac3b187590a6e1a8c37d866b0eb21b7c3f382550ff23012335c00f0b2e2ff4892866a8df71becaa2466b8dce1d9436b8c070cd60d8c1b2835d166a29b41aa83a104fd1bee37d85110a26360a37dce490a2e361a351c13928e119ae32f866117fe300460386fb0ee61f2c49788eb0cd61a8c35284e0915f131453f80b3001e1d6436f86e50ec619846e78d57115e12c46e382eb09163714b258dc92b1214dc288865717f9348e32f8663011211d49e995ee99b3013407a84be915f197c331841f22520f646e5846d115d131600784c51957107caac4c219aae372c457c1871a25131653f800f0cbe3084a9788af098a23269789558898b1b9436f80b3095e010c32f86630c7e190caac83dd2bee01bc2008be108a212fc07a8d531b22360c6c28d87006604bc3998489018e1312457c6e50dbe02cc25787590ec6197c33181092ab20f74afb964b00fa020420092f108a214f4ae78619224a32aca7b825519b222bc6b48e511ca6140428a94b8915f010c0638489098622bc4648d231ad6397401981230e661312691c1090252145441f85570b7a301a66ccd671c92393c72585010f524d0a655c7590dbe185ca8b815e9843003cb258c209847197c33195f69843003c60eccab2ab1131632f8661183a13146104c1f8cbe19846118c1f0d46131635484c49957108c6e88dc91b8e555466c4a7f801e274e0778306907f39846c587a90a2a5312204c5d90a790c1eaac8081020d0276245848d1c8d003e4e9809d1b46003caed8d64813b0c1c6a289d3013a102432181951b851026204830794fe1b5c372830708f2012c0078d651956368c7208175107d0c1e025800f1aca32ac6d189d3013a193432083071b85274e53f8e41001e35946d089d3004603bc6d1816b02ea05dc6e18d231c3e03946b949d3801e3594ad18d8129b2274c6e14da194fe368432c809c9b4329fc36b86e508f239040078d650ea603cc3e684a294ff003c6b295a31b42368c04e8a7f1b8618fc72181ab1b01368653f8dc3001e59346b24cd98f521ccc27046b98eb21d8c02680510a790cbe025942e813b003c6b28a7f1b8604fc04e832f19b2160c6d181d101ba035c35c8d45034e36026bfc0dd03a135ce1b9927c99b3003c6b28a7f1b860cbc37280f294ff003c6b295a314fd31ce0a18bcb884a15aa5bcc5e316b60f9459e4a7f9b02274e0078d650326066c6d186c31a890cbe36b93b9065d24de09f963092471094ad4491b8cbe1984ab848f181da4b4a197c8f1065e165c2b2960a922f5bcc93e48f18b9a390240bc4712c7d0cbe19788171c81209e06e927d1037008ca6c432f865e585c19788fa8acb1b5ca9e432f8dae165ca9e409d813a39041978da30aca05d469145659c860274720832f1b4615c437287630b1a003c6b2803b0eb21b5c33086650cc6159402580870b66577c017946508f203b46c091271036150420c9568903731cc2db8c7a8acb0cbc6d184099c8606bc6a2432f8dca1d8c04e858d001e35941978d2326ae54fa197c09d1c82003c6b2964d0302370a04ece43001e359404e84092bb60cba204c7650ea61d643b1881a865f187471f409d9c860cbc4138e3f0aca003c6b287590ec61d943a9809d0cf61b0c6a28409119701fc18746c3809632aa2b2c50f0a2207a471d44099c861984331840918122ff41ff848d1c7510260598e43001e359401d86df0dca12d420c81e92aca4cbc0d18dc283d3198433186c2813b209c71f832f1c86003c6b287590ec6197c33295a30b9a15946c08cd90a7651946918045224e04a420489d318fe29fc465809d25f2083c0f481f51bb9209e0078d650eb21d8c3b287532bb6206e33d8817a8b217322b2c4710b950cbe0078d65065e370c2b2964d1b4515960078d650eb21d8c3b28753029a19ec2b246b9827e00ec02680ed26e2035c0e845658dca1b5ca6c85cd0b96008ca32847d27ce49f2197ce43065e06646d144098aae248c2ad432f801e359401d819f034636046a2804d179d003e2b2800f065e0ecc2b28dc302f6387c0be8e412b06209c691835111e24de407a84088acb245c1978e01001e384c35c8565122e209c69180dd0dca1d8c36b8e41031205c440d8e1f1b4611e41a886450b1a057a2b2c917104e348c06e86e50dae38b440b85651c8211e440d4917865e003c36f86e7122e4f6c353829a922f003c08087650ea60e6c172482782f206146e18e1f0736003c19781791b86245c41393db0d4f1b7c37386610cca0834353838b1795) (ReplayFast.packedGroup 6 0x197c331959704390c9632f86651bd252449a4421d87b211d419288af043a18d410782210986562c13888e31ab1130e373865f0dae19946698dd488eb0c9431a83d905b205049a4830f200e0c346c182d92692401c186821d1aee064c6ca43258c6a003c18383d90cbe198c19284752b2e0504694830f02ce36aa23ac325001e0c1c32f86631ad60f7423a8b871a510c96007830722520f640e19555001e197c33186a7001e0c1c89483d913a60c1c007912922fe18d445789e3098627741ec8133064a30dc5fe86a917c2019c45881671846359cb5d8da4984744a464b81412be6308a64bc4851ad2355426484890e6e34cc9ea8d5c97c327741ec8133064a1aa403388b117c130de183800f225245fc31a88af13c627741ec81330cbe198c019806711622e1cacb8be1801e44a4af98d26898727741ec8133064a003c894865f0cc655641ee808108ea566435480671162130c693816702f2308a354c033006a00c43548d0c93bb377453f8c3693a702fc6cd9599010e57ba457c8af13a634c2457c00f17c20c1a31ac00f060e197c3318cab115e18d4acb8d308c6b003c1838cab115e0f646d6912922fe197c33183dd2a5e114423a8d251a52349c68d80490f5e18d406889dd2b4634340198c9693bb34940248d290eb21d8c29e8d0f0a2a2774b044cab8eb21b9c3b2865f0dae1984332820f19560884111821d042e37f46eb8deb03ea09c48d895a3253132ae10786610cca387410f8215043638346fd8de7041a46c4ad18a24915f22bc4e9c3d9001e05e40b38d7113a636d2457c8af07b236b40078307225245fc5c383d9019200c4007865f02ce54bc894865f0cc655641ee808108a2308c64b8049186e568c6b34c9780ce22c4af94c239ad20c3c6d44b8782f20f62457c3d9001e0c1c89488af02f2561a4f1cd23001d22be1ec800f060e44a4aac8081061e059cade4307801e32ac18346a99a2a0b6468d4307801e197c33186d7060e1b945c3430787b2003c457830701a2033c6cd8e531c0a021c05481831c450c1e00783072ab201f4037865f2a5e308c45783d9007e550435489e3192336bc0b28d6c93c705ac0be8d548d53383cada876322fe555c3ac865f0cc23364b0c853d186e51947088c351b4216f46488c9713c61aa435296089c23383cac0817d0f91383e72c817d1ad530d661a8c3a860f383c18783069b3f197c33086ad0d562822183c30707b20b54649ce1102d605a471348f1809a23c2183c3d9001e22bc611830702d63682183c3d91846003c4578db51b5236bc64981830472367c39b8d990152008c1834e119b5e060c6cf4e0fac5a003a611cc23001d380620884c32656155a6f8c0cf019234626f6c5151039377602480471be51f263e48e4a9b8731443fe8c549b5b04cc0988e189b370344adb4d839b6a064c6c84d658eb21d943308665041a0a4c18e4d539cba570c7274d1d9bd634747084c939b5636d43d78d9a90e731e45738b5b02a621ca646d4c519261aac3528c8c981716f48e446a788a20f72262c7630eca1d4c07f918f05d10f66262800f07b232ac35348c99ba2197c33281f519be08bc6dd8dbd0e6a1382423c237253d13863d5823887b3003c464800f1aca0f64b2587590dbe1b943b1865f0cc6449431f87e704aa308c1ee952f241614dc2558d6087b3197c33184e125e2302c6c183d889c3592c32f866309c257dc6a944e18c9e1d9442395df1846021ca5885b30bfa13840af83692779138615786df0dce1b5c2708da30472558c1cf83a5053609f416c93f29b471cccaa348478dae1b944234da19ca639846a28e589b071b9436b80e52a4136061cf87e89aff18cc15b491b92360ada6b9c13903a13596655800e9ac3197c330850d152a4c8c72d8e630f5212e467e4d539aa2352c6a48d458e66307e3d48238983b1d6436f83a10fd1303672b84891c9d24de322893694ff0c348034a6d8c060742423c47f14d91f2672c85151b1519ae37387650dae1d4c13f83a905c9186e3e48dbe898b003c262861b0cd622bc353d64b183919ae6c9804301661b7c372865f0cc6344c0188cbb02ea03040b9964b1b9636fc6e491291a460b548a68dc7095e37141ee95f71b7a12242288dd1026a1ebc60f461b898a02cc00786df0dca211c53f964b2252348c2578d610c365564ad192f10c3218fc37d809d0cd5186e00780b314fe348c6068d610dca44a436f84af007e1d643b187650ebe1d4c6a2861b0c7e1a9c9bb806f2ab1186e00791292c96354c0b68d291a4e186c6974d53801e44a4b258d691ade35ac30dc4890c351a9e6a98a7f1ac20e9c09c87590eca4f6c08e83a507361a9c18d4d619a46592c3ac87630a6e18fc4644c5398a6354e6a9816f02da347a6a9cd0d02e63582629c7590dbe314a6a2cd2502da359a691c65f2a5d30360078a7f225236a40598da509123034aac4c5387361fa230dc5110c3619aa606cda50dca003c89486df095e592c6d587590ec601f404095fd2b9e14dc6d985110cd520fe3b187590a7a392c41f8e5892bf0bcc4af48478166003c36f86e50cc20374457884705d64c042588601181758b40e84847898a003c32f86632b2e592c3b186e50b26211c60586e5115e1b7c05984af0dce1b5c3a98c230f9a3034ab183a9073e0a7a606cc2b0b563042605c65f0cc657dc42386e5115e)) (q (ReplayFast.packedGroup 6 0xfa210ec1fd0196030409b800f043a0a1c2aa8557096635d4322864b0df60f9c6c54557801e19846e48d4b1c0e1914325847505121bec72c949d08b22ed22aac00f078a1d6436f86e50dae120426585c90c9618f42e18dbb0fce11d4292cd6104a912ce30c80cb018204dc02d805f001e197c33084b31a7236ec6e2847505120edc28a8c5d07d62ed4645888f079623142ab44b3801e1d6436f86e50ec6191432586fb0fce163412a83e71cbe353400793530966140c3618d6c8967003c0d5935309fe36ba143c21d03fa03040668137001e0f1436f86e50dae11f46e38d851c8e35247288515096618fc72a84ab050d12ce728800f1ca60f9e22c84ff173d0a1e05f81ab233236a210ec1fd0182033400786610cc607a4afa83ff1b0a35247288e57094e395428981ab1b521b0c6b48503186907f609b8d1303fa349410e83d91a4e031c1438d0a87b319341ec42879a1e07f4692821d050e04dc689800f078a1d6436f86e50cbe1b5c3a986c908fa349c0698d1907ce106c32487e70f9a09546708d3107d355dc28643e7801e0f146978d0f0eb21d8c33086631a5214ec28995f51a6206ac68886c31faa30d2143c1371a2602fc3228d27018e342c44982871a210f660f483d18832559210ec1fd1a4a1984331821d1a5e0f640f483d107fd0f660fe8d25043a34bc29281371a26198433192f107f255941e8c4a71a4e031c68542878352069c6908d0b0d92349c069828b1a3108760fe8d25026e344c05f87590ec6175410e96290a7508763ac87650ebe19843a992f1078107f668781fd1a1a03a410e828707a206d468543d18a2e003c1db81371a26016c02f80bf233212141f381b7113234844168293021a345c179839f1a350a1e0d58d10843b07f400783b71a1e04dc689805b078a34bc10e8d2701a6346414383d10c3218fc3218d2b1faa34a4229851511110f4609b8d13017e074210ecd2f026e344c10e8d0b03fa02fc322963b09423444b1483e10eb21d8c29e8c530c29087669781fd1a1a003c09b8d13078a1b9436b80c7018a349c68c864508ea34c4143821d090234ac1e886691a2a0ea48d843d1801e141432f8c4d0b6a2e92143c7650ea605148d882e6843b04dc68980bf2b9d07f668781371a2604fc0fe850f0a2e14546978d290c86087468580c71796349a10ec50f026e344c05f86e50ec61b0c1438d27043a034c2c98d19183a18420fec00f076e343c1e286e50dae07f423e8d27018e342c3618d1107a206ac69743d1818e342c0698d190512345c09b8d131a1e016c05f800f043a34ac2aa84531a52190c1d48d1b144a18b41798abe843b04fcae741fd826e344c10e8d0b018a34640fe84751a62342c1f087590dbe1b943b1865f0cc217542468541096a2ffc60086a51809087609b8d13043a343a1e7c13f2c0108763618d11035607f649b8d2e826f032406181372b32342c0fe8d0f043a064c68842878d92349428785170a2a34bc694864118e50876b1d819f1a5d07f60648137043a566423a8d310186342c1448d170d923494341828700962f3c0fe4287801e197c330803d140e19a468a41fd819204dc10e80c31a1634440cb828b1a4104de10e80d1026e366c1448df503fa0a1c6d4828b032e38ba143c6650cbe52446f0949304a658da0fec0d1026e199410e865f292237846cd82891bea074c0438d7d00ba20f40fe8d8529ae07b41798e2f073a385a0fec03919b223c4acd41ed80ba0beca6b4137843a030c1ec8137050e350c0f68cd9032e34da0f6cd43033a34d209bc0c307b204dc6a587b11a8e003c10e84751aa2199432f94911a7619a43308d3d0d06339423a87a91aa1072e3d78ce4826f030c1ec87b11a8e003c10e84751aa2199432f94911a7619a401c80bf0cc2109409b8d35115e34f43418a090c4e28946a082f3160904de2128137001e030c1ec87b11a8e0edc10e84751aa2199432f94911a7619a401c80bf009a04f404282271a7a072c44583cf08a213620e5c84303d904de01c83d90cca087432f9491018634ec3d883d1009a12146a384751aa202fc3b28753039607f469e822714fe02146a08137096634ca0fec1fd001d072e26680c307b2087423a8d510396246a1e8c4850186351c007821d08ea354433487590ec6197c69a83d1084a13346a5853d0a2a072c63f43d1818634d400783b7043a11d46a8866900be02fc32f866107d2352cab2851507ce322c4eb88910d06221c69e83d115da089c2818a25010a050469943e9818634d40078669043a017405f865f0cc222bc69e83e90d06225c504884b0c4e52dc6a048af809e2bb43138a248f63030c1ec84c309361ec4061821d07b2003c23a8d510cca197ca488d3b0cd210645e38d4b1aa2003c45785032b4634ca457c65f0cc2261462d47b19a9e067c69a46c9893e130a1ecc3d9043a1aa615796368d4f003c1e28ddf0d0628f231ac78d05721b221ecc087043a0f6498344c38cc2198c5e843d9843a11d43ac86df09420f64261828b0fde2c6471c44c38cca087432f9491090a128424f83d903320a240078d971b2a36940fec3e903a6225c42581fc87b308741ec8db288eb109c67043d9832e0a2c71b4307876e0f9a10ec0cf0f6237c40688e05043a067ca5884a11c1508766bd8cd92aba36640cc8e0a801f003cb25800f0cbe198cafb800f060e) (q (ReplayFast.packedGroup 6 0x8cc93c80aa83fb1d6402e805f013e07b432287630c9a0f6437d853d0eb21b7c32287e704aa1934a32839f02222a5461e41ed817e292204fc05f001658fc23885650016017cb1f84710b66017404f83a90116075670480c51a99027e005805f2c7e02fc93e86df2c1e01743ac876307b2191432684cb0a7a1f9c5c5852480bf017400580bf00be07b404f81d5001e0f143b186e70eca1b5c02d95df01fe29241cf83a5190607be1aa815e83db02fc00783c50dca1d8c36b8479291a577ca5d94650b26128c72980c71a99027e02e800b017e1b943b1809f291a52eca3285d3112a174204fc05f00161d9432f86650ea6027ca4882e682231d6436f87e704aa003c1e28d630fba55fc72d409f80be017400580bf0eb21b7c37287630eca1d7c3308753013e012c02d85b301fe5194a5881ed0b9a07449788583028e04441e084aa83db003c1e286d71906057c1b4947a80bf017400580bf0eca1d4c02f81ed004649f4a85800b00ba017c0f680ef017e008c93e96b90dae1b9400783c5015611e409f87590ec61d9432f86610cca52440f7809f1aca0c7c0e888950c9218fc29d86b52ac608e44398da3293239420f6c7650cbe19943a9805b013e52441d382e280bf0174005805f00b607561d4809fab4e34fc0638e0480bf0b6402e800b017e1b9c01183a5075248fa02ec00b026e197c332805f026e07b404f800b017e1d8c3b281fd003a008c07f927d043a07fc2138847026e002c04f81ed03fa1d8c3b280ff017e008c93e81d51b76031469c821d1b6e00740ff82871b72074c129805d0afa535c41e949283ff04dc00783c51ba607fa143c42704564a7c6b2421d804656846e582770c3507fe09b800b0ec61b9401195a10b26372c32f85bd0b56310a0eac0232b42372c6c980a903a907f609b8d930016016c15a41ed801604dc00783c50cbe198433281ed1b8e07f425f805b009e014469c80c51b76524423a8dd318ba28220fec13703da371c00580ef03fe34e406281fd1b7507fe0078137001607b46e3962f1b9603bc6ab85050ec6027c3ac86e50d9258ec6e28dcf0b1a150428b85ab186107f6b178dcb1aae463c0c48dbe83db002c09b865f0cca07f204fc00b026e197c332809f03da371c0fec0c701a634e46dd805b0d86524426241ed801602fc04f961928ca04dc00783c50eca197c3a9962f1b9607b40778d570a0a317c0c48dbf04ee374c67482e683db04dc33084bf00b601bc0278051143234e462e80c519c236ea04fc00b026e027c02d82b51b25072e24d84c2813f027c09b8d93001602fc00783c50dca1d8c37386d7004649f4ad094651b96164c0f681fd084a072c6e98ce1191107f60078dc907a213fc0f48c3d0a2a37120f6c137004656846e580bf24fa09dc0eac1771b7d072e32f8cb50b3e15c466686411b9d027e09b800b0cbe199402fcdc7018e034c69c8dbb0b6652446be8253026e36dc1448db903a61d943a982e3292620f40f6839d1b81016e01c86650cc60cba005c1fd0196075410e83e707a207a40058e031af6032c7038515026e36ec05f88b50196030469f80bf001e0f146ae8c6702da027c6cc85ad090a4662005c1fd018204dc0e5800b05da2bb41d48d751a7236e417d828b1b81002e0e581fd018204dc0058289075234e2005c1cb07ce11d410e83d103d204dc02d805f00ba003c14383a91b9236e462e8dc5076e14541f594d3112e002c0ff4287839604dc1d48d7483970f9c23a821d07a207a40ea8137017e289457681cb050e0f3c6de4287944a2bb423a83d103d20a1cab1865f0cc22c245888ae70d4e354a1e7c6611b92374462e87af16210a1e8d88a2508ea0f440f4956315ce0f3c37d41cb944a2bb423a83d103d215f42aa81cb19be558c15b828705e60bc41d08dee850f519432f8661162a36420e5c65f0cc2106c6c38d91119e0a1c0e5441b8966106a2aaca2515da0e8468e44b3801e0f1432f82f31be637ec51e85150f5e323a1e8c7590ec60f4429e441b9c320bcc6fb43e98eca1d4c17343e7843a07540fe80cb0182033409b8dc71b0a352470282891bea0ea470b8a2505e6385c72886d70ea60e9c60e87cf04aa1eb44038b1a843b07f406580cd026e08746e38e0507520fa420d81fd019a08740658e05018235241448df51b0a197c70b8a2505e6338472b83e70f5612e458443e983fa033410e81371b8e032c70283a919ee07f406580cd1c0a03046a4828919f60f9e0fe80cd019638140608d49051237d46c2800f078a1b9436b847d0cc2385c51282f3013e2b0a10ec1d5017e58a410e4287801e0f143348a3d2a960bcc6bb421d884a07f406580c1026e02fc00783c50cbe198469c8dbb00961b2423a82891b72317410e8627007a374c503421d9ba235d43308dbd144a0bcc3d58b1083ab07f406580c1019a04dc00783c50dca1b5c33081d5043a0a1c32681e90c8e19046ba8d391b7637146e58dcf08ea0a2428b845918ba12045da42878196033409b87590dbe371c70286431caa1f9c12a87dd074238ba10ec00f078a1b9436b828708fa0872143c7590ec619343208d390d92150210ec55f001e1d6436f865f0dae1d4c6e38e050c86192467087e70f9a395c1f4825483ab07f40668137001e0f143ac86e50ec6197c36b8753043a14f429d86030c02095426181d508fa371c72b863f0f9a) (ReplayFast.packedGroup 6 0x33440c43c180fa01ec35e43bf8f0a1c5c1f286ab0d0a23d4247409f8286027a1a4c42d0e2e123a1a3c08f24e9019618b8064849b0224b4e94ba8133093405d8098865f16ac5e2431f8eea168c95a967a83bb07740fa42f7806e1154205888c84f33a3c0cd8e6684d720040fec7ff047101660d081b320750156275857a80a705e40b28ea6807f1edc369403d88ae462a01cc70525fd004e01c8a95002500e6009803904d500ee3c6926c807300e4009803b06ea00f43fb940500aa25a41e6898a807b51844cb403ba8c2268201cc013007600f413c82f7063e01641e5805303fa253c4b7940506ea263c170837f06be00e401e803f22ce472c774839d120107f617b801303fa1fdc4b441fd863e004c1e694050fee262a02cc279063e0bdc02c8a0f280a07f218fc9c700261fdc4e142f786ea015214ac7ad0f5648a2135c26b145909e6516801304d71fdc3f88a1c843b01149f2420b81423c32102cfdf1d8a05b4857411b835e069c82640d59eda06ac79340778c761f9a03ad0a728fa4102039d53b0aed01c67f0971b2161015e8a397051fc1004ea02801300ae035200cce7f1fb2059c7e2401782623fca009d4050026005a00ac7972951004e00a801302b5005ea02801712ee00644df807300ee15b4a27895b06fa01c49d789b680e3513c0398015022e256c4e3854d02160e3c83e4019a89e256c15c89c70f0e01cc00a80772796046c2b489b706fa042c8da89bb09d605542f590310cde1eb4b534017a89e005c00c898f12de0adc9e589df0f2601c45168775110a46d44f7407180b21f5450789ef0eee0d1a00cc017289e01cc01d803f00ee091c9e5856900320f344ae854900e207f44b887d512c205542f588a721de3f2c4ab85050b92440a038d44f0ffa25a200cc073002a046c01d803912aa25ec2a4810b1f6e3a740b69030802f513c03980770c3215b400c801700e208141e6895900ea259c4b240758bbe138c2a78074840b138c2a7944f12ea177c1c7931d130e01d61a487ff03f901c603893af12f501c6a2783cd275e257200bc019289e119400b895d079a25ea00bcca70032153c102897f0bae513c4aa878500e60054232811b00e201d403b838f263a005c4c393fb021622ec83e905705ee5b82102d44f079a200c4b440198032263a0ffd0af0a063ef200cd44f12de01cc0388015003201d403b838f278649dc98e8797002e28541fd811b13be1d142718545129e08ec0ff89b307ca45e484382fb23e107fe2ea8ca713de166441a41fd83fa0f344c18059132107f64b1805912e103564b989cb146a0f344c940ad8eee4eea051c3f90a81021e3cf8115057e124202cc7790cfd015e15f83310791014e1bb805280ab045415f974480a7090438795ae808317dc2fc89a8801317c42fc89aa800f010c79e80071d4203540204007800e094c10e81ff05da010c79e804720b60a2483181fd0012015402c825b20a24a7416986670cee41bc842929110d602845594041800e094c0218f3d010e49f2003c21d03fa010c79e80071d420354043827904d602b2003c21d03fe0bb40218f3d008e416c1449063000e014c02a80570552216c42c886d1046028c0208fbb02f241341d2929120dd0106a68829508a2011c82d81ff0406082c10280431e7a010401d831f211e036c24f808509ae0fe41fe8561004e1e7c9b9431f852a114422a94b521090a5620c8417211e1154842421d83fe010c79e907928ba0874750818502e63eec81a828781de4f1210ec04720b6010c79e828920c60874aef826b808e416c0218f3d0512418c0fe86dd0daa363c6c683210e22423c39c894c843b07f40218f3d008e416c129825904ba4144750929d0e12520a0ffc0431e7a011c82d828903fa1b740ff927b043a09ac13d80d5010e48fa135c373043b011c82d81ff24f641440218f3d0512418c10e825b0b663a8210ec1ff00863cf4023905b052642040fe86d529a2252c4a2894d0706254c3f7879712a24a2c355909a83ff5344023905b0d2e426c0218f3d0526533c840828920c61cd410e41fd80863cf4023905b29a2363c6c681ff00fa036c847828f05260a5405c90810dde57441df909b2986533c0fe821d83b20e0c51341fd83fa1cdc83141ff80863cf4023905b29a2363c6c6828f26fa0a3405e41fd80863cf4023828920b5075639b84131219027e08a80f080bf09ac249405d871a215a005cb8b00be0174005809f1b0a031c69a85b328ca364405fc65f0cc22c5448d409f80be04dc02e8d750016027c238948d28ca174a04fc05d1b16017c09b8d7501171b5c3a9808a80bf04dc02e8d75001602fc372876300be2e2c6c8809f07b21914325864d07a21bec2c68d8b181630d204fc05d001604dc6ba8b8b1b22003c1e286e50dae36140638d352bbe11e43248d451b0d017e00783c50dca1b5c3a994652afa02c42e4847880bb1b943b186d70ea6017402f809f03aa0f64322957d0c9619342c686fb17161d8c3ac853d2ac630ec605883e81171f3404541d58016017c0fe963f08e216cc0ff81d5017e49f436f960f03db1b5c3a987cd03d907fe00581fd017e49f4011809f00ba197c332949129b20fa20fec05d06e6027c05f87650ea622d417241ed91f6582cb0b409f813e01740a2805f001600e405f86e70dae07b40fe82d9020e0b5413e801d0046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0c16288a7119e0f0a36cc6d90dd211fa5fec7232e1d2f8678a8fbd03363eaa5e7c0c51ecd2f3635e871f01092f2e7a88bc7833640ba4c9c25b13252236022888c976b068c0cd909a970f068c0cd8fba96df066c7504b19833606847d94b15833606848414b07882a56aa582c19d1e392c0e39c8f0695c30adc1358b1a935f26bc55f849a959f1ce4809427387520b8ca488273004a579a23ec6d70dca11f2561cec502e642ba10bcac3042e08841099174842f2b0c8b5821722f92b0e10a8223043e45b255fc6190ff626ba559c7fb056d24063c589008d0f0b3c34348ed91da314248ec01902fe247229ec79b0a792abe0b781731ced00669a78018954340a4853819b1e952a7e54f81ad032e06a47934a9f80ea06540c98f308237035408d819303323cf206aca9f0236035254fcf41203e06d485942eb8d6a10741759524953b1c9c3f44a9b89d64fac7394a99822a19843ce94f086e30dc492c463582aa18d22bbc4eb0bd615da548c2410cbe1c2c3774a87825e04cc09a8fd695071b9436f84ae9503035cae284a72ce1046e0ca811a94df138c0564a519e8a42840cd90229497153c53b4a359f6a3f740cd8f1e945b12ec9a24a1d8f1617dc92440ad8b7602b250bc4e30f26506250acfc7214e05e4756426189d617a49c088d71142214c1304a0fa5de10ea130c0a10df217a493f8d890e720f14a77826084af0f2c472884d11362a0c22e82570e6e59b20f0c1e10419281e08493590326066c7aa4a0382d6059480d49fb8cba1c4c38249f182da059c7ed49ef835241324f1c9e31e1e3a2c0b88eb493c7278c88481871f9d278e0b681752035277e39084ae93bb0134027831893a7028437c823b08625bd40a9872f91ae236c45088532626117cb68872f0bad236627288d89397013c1158084938f1ddc92f96a4938713ac2728a70937f06140bf8fe29377133c266808492d31b6c36a804b00a212d238dc71b1d8244c40c28fda8e371c6c0bd89688c7318e431b921e936f0ae411d8924902b205447349b39de240040bc913893070e044c149a1a3ae400428191e6932f0f2c46b88d5114222dcb7f81850685097e12f89938cd2152a4c8c15114b1263e0db90269317262c39c87352201262e86087332191261e39a91968e0b0d7c382498396060df45bb42658dba1b541324035806e00d40188ecc92ff1d749de497b825a04d480b4977a06a066c7ab4975a28642040c990ea8e0b08ec382803e8b3302842cc485185221264377477386c61dca2a5c54b153e2a743fb8a9a8e3721447fc454ba75e4f0c540854b150e17fc4bb8a908a97513c525879327861f5c4bb8a910c0a25d45378a990e360f942a58a9d29fe2a6a4bbca9d10062a6a4b9c2b910aa05544b9497592ce2a7a4b9c66f10c125c61c4877c8fa317143e8496f934e28a42608a0492d33f6c0bf8e8092cb1edcb4449638b5e0e1c9584961a9f211724aec08127a1256e118823705cd2566b878a1692af1e7c3ce930088db11b41eb49558062032c97c4953808a54cc20393e291ff19741f288fe92a313c43038bcc90d70d9c435494f91ae236c98985d6929b0afc17141d5844207524a5c7f9151113a638c84e8928b0dac92c4937826a21c2494c0af0162008ca34491b81c21362483c08902b5194650d8650920317dc08592d50b8d093603c824c85f34c5c27196e305f2147a2e3c5f724e1004e00985c691f7004ca7648f5802627ea184c013061123c6009892891c7004cb7e435780260d5a467c0132d15231600992de915f004c99748a78026584244cc013273d225e00995408567004c159489580264ba2449c01325a522460099232911f004c943402f802600ba042c013010922360948dec807b223401e919508aa463201ec4590079223676c8ed708a63b523b9c7732675222e3de974a910f04a428a84891c0122162f093308b5b4eb42d64873848e370a435c2c11541216654a8a508d0f1d9c34346c58dfa5c6212bc6c504ad215e123938c90871e2c5b7442f8eea10ba41bc5bd241115f63ba8884849f1e4c2be4095812a093a417c761013d0d2625d8348905b1f04583405d8f2e0172411c4b71b4510f638e843c903f1dc4a1143438eee0d0a40cc71b25b5201e2f593f68fdf16a474c444b8dfa5a62141c0db05050c1e201830680cb08ac0324099889602623d8c2112c0d005630480148efb1e5c42b434f8f320d3a3a2c2bf0ef913ce2798aae8da7182c40f46c9871e1d12262c38f09890b2e16597288d4f04549d94685822a2b3a33fc1151f4519de08a94f285c7045417142e9822a0ba2172c11505c9001e02280068ccf182441b46278f72598230dc777120d177e12094468baf1ee4b6a45ad86ea49822ccc35f2ed115f627593e88ae31dd491d45578b5220ba2aad5592525153e1af8c808a8b1694b7d400182520002292d577001d135e37b9706898b0904570432386c627aa07cc323063603e4b3244c38fe6280a259c1951e75126e3fb82b6891f20045204475834206cc823441b8e9e1d5429e441788aa451a1fed08b0912423a182c051009645647b6848922a5003626593cd095a0034a65424f8026093c99b42e7822a0b9a09dc13b2b960c1408b811d0a6a538a1f5c01327490f9e1978cc10b522f9a197c5bf065d0f664f885ab14610f3e096832684330864b0343c98062) (ReplayFast.packedGroup 6 0x17fc6ca807126aa56b46668b0496334c74214931f16312c161c48c8f160a4042666d31d23324f5403d944f0e4e092caa44ccb8e661ce48c24c8f991e1ccc61a4893859a00ba1a9c08906a6056a038c38f00e10b060c48d7702e24292038c0710ac6181432186410c760b046a08d3d2962224c03a4bf3a63a513c6664893ab9a04f49f895d90f3210845f942c18ac618ec32086430c0a01c42418421058235042b480bd027a11061c7807484df120c386931508fe11041ed40a5814a224c1374bf3ad261fa2388c44327bd09be388826f0ddd014e0298fd28e6f2ffc4c58d8902ca1cda15ac2b519952486490891d02d6060473a4bcf82da05c40b78eee953f2a7c5e74bc79b1a2fcc0ca8bc697e73d440c98f3696032dd44018b9095c3233c5708b0080e301c42b1863b17e60e3c3e94bf38ac618ec32085ff17e6128c1c7931d1a7e36a462687331b492fce321948e83173b0c0c59132940f281c5f94d239a4a348c89b4d698162006231ccbff1316064c31c82338e7208ca31ccbff0c721cd46b44c5382d20594801407180e2050c62985630c0a190c185810700464c1c6cb4c4d9a32451482781a91899314e03881431b2a158c321863b2bd62ffc4c5816b1a8d2c0e62987351605359e39a909080e357e40384ae190062b82672c06f00d615aa038cd951b1e158c69e864304ea01c498a945b19c901c62b186430c0a17fc6c78d9504ea128c6cc93070516008c98e96871a7e01c468c87331acd36662b186431b5212ca6cbc39900e9339648e8a070e6633926c7cd950ac617fc3218d8f1a7a365498a945b1a8e365469e945b1316158c321816b17fd363e6a08d3d0946351c2148bcd027a363a6cac4250c8225742b54b19a63a48f41d94acf96321cd45674b9797422e5c5cf8819174d351e6cd8d9899133d8c644819503263cca5e5ca511b4636546cb8bca940f281c6a38fdc84eb09d4b4a4da9a89e4fc26cdc7391b35363e6c78da59ace455a6b4cd691315281e5038bf29b471ce45284da19eea1cd47cf4d9b8e6646726ccd1950e6a48926cbc19503261ce479b4d958e723632528ca511b2a06540c98f2a9b2b3d6c0d3903a9b1f1ce48309363218936368238f67034e42b26b4c19321211cde58c8737159d247648e807097e743f4807816522ad2abe5f98d68940f05f40b58fc889672abc50384b326b136264c58bff1b12059439a90129047551c41187351c0936268608fe902ca44726c3d00f1e0605b487e4bffa2b62ffa6bdd109032642626bbc17d030605ac7e24d75a09606cc7b54d67a1fa064c8464d199a3243b40c990829a8744f482381a9215934d6788817323d92ed65da8d431e7d111627b92d88583120c013844525d5094616082509a4b349469a8eef02ce437a6b2c17703163a8a692c169030634920f0d27b03c20b9a69dc18303023baa675cceb1aca3f42029cd3b00a6059c73d4d6582f23ada6b1c16502f23aba670cce11e41357636b86e508f1120636b86e50901077617281dd05c135668ab91df02fe3c0a6aac5830b9d35363de968291271d943b188929a9705bc8584d4782e242b26a2c8a705c90eee21083ba9a87067c7d44d3d810634f26a0c07d00f215a269fc4290d7a34f603f8568955f281c819491d92423f340b38e888033247400c8aaf2e5a3ef269dc0531f81343675481791f8533ae0b281671d1932ee65d8d1319d634340b28d109a6b06040b58eaa9a4b05fc7594d239d8e05cc8584d219d3e05e47dc4d1da09645040d490b09a37372c6df81771b2534660cb819d206d2c1658281a119c1345e8cb8f75036a417a68ac13125590a0636b86e70501343e36b86e704fd342e9ec80aa99a33fec0b290da9817342c6058cd11cee062c7f04d0b9a1605fc0bd81831d11342eb67817d030239fa668c18919a23b1a605cebf19a23f625eac6ad0d562f52091cc0b024533ee3de90692ecd33966728ce99fca3b2c0b690b499cf05b47614ce5924240740be81811d1933860bc817d1cdd334e01280912a9133363938574996b419c8d082fb22dd238647096ad19cd32ae024804700863dc2653c033006e00c47414c97833a066c7c5412382463eb40938fd684f7003c13d8d191bfe383412f8dd4991f3dbc82781b32289322e645906b05de4152645c2f105f645c2550c2f105f645ca03acaa100e930de61b8f66912703fc4494c5f808a317a644cf4d033640aa641c1a31e4911d679b847520f5300624691b2953f033c600407580ea2a7c7a081b3203d2f3e5e78c009903064c0ce819f21d5302e0958c0a979f034c5e74c7f84b2152a62fc04700863ca24a0c4eb128118e688e90c10326417a312c6250c712f8662f8be0960f088c5834017950e005a639d031033a439a261c7fb0985048e096812b024640f262fcc5f032a064c7894c5f9f5a069c78b4aa1953e2a840d0819d1e4908ce3999064845b08b411982e098b73dd43998f7a98a73b6c3998ed681a3034462d8c52986b30d47b34c5b819a031c7344c539d8603047b340d1819203440618e6c989b42d439990ac986f411c0da9158986b11d489e4c238336067c7bc4c0b826204947d74c01a94652847ba4bffa23a1ccc8914b199fda1ccc7f44b0596322c147894a399eb640ec0da91208c4f1e4c31346e98dd228c43fb8a40919f1ff440082b68dd32a543fe8a388587)) (q (ReplayFast.packedGroup 6 0x2c1c60c4269883a09a44e5447d801e0f1423e4df78eca337c1744d439bee350a6decdbd1f1e41fc0d390e89b7b36f47aa81a91e7531ce63990af227e06a482446219c0a188483e81a71f1918860d481ad1e71187630e86208c4b380c70081a91e791876312861c8c4318948af862122a9377e6ef913f1bbe42bc0d68f689c0b3d4c87381b32061380e0d68e009beb37d406280c11d4d37d67a280cb1ccd27be6fa89ee9c033e4487581a7210136968849099035236926ffc4231395213e15f82e485070a0c01395fe832f37fc0cb884e9bff43ac0d08f569beb37d46409035034a40a230ec6330c3a45626fec1ab036241026fbcdf7032e064c83d4df7a1ca06748174df5832e064c8404df39d62437412e90c298e7500c6394ddf9bbe439c0ca8f8c9bbf065c0d08f52970f2e1c7914b6f9d922dbc73848c5918a0b926dccddf23c935d66dc8d752e6137c675f81752149260e4c1949716ed0c8607083212c7d37b662287f7188d0c86249832093df27bc85945198a3208e26f5cdeb1bd92a463948a909bdf0384a5d451b80fa146a6f6d40b03b137ae1c181d8960f0454a78441f826a2c1a20cc1f710a90f0e20f8419078537a61c08383156d0f7e1ef8d089bcf0cd419980849bc334145554aff8c6e396230dc4e30c3518b63168afe9bbf476c28a90768c5b18b4318862922a9375e07797668a33146463542c3822a13c41614a0383ce0f346354913922658645014dcd9b9a059c6964d219a42412a670cce11ed5375680290e902da3bda6e2c5b70b3e32f2693cd271fc63b240b690b29a4f349c7e781671d15349e0bc81651d691166007845908a6349a6e1c0db09b9370684c9715221136f60d681b3206536d68128f470336428a68ecdb51a3936e66dc819d03363e3a6dcd07f03423cea6dacdb5033a064c8744db5a066065c83f40cf819e447c0658ec6819f033c0648ed88d37108434d4403801e103c2018e4e8407080c18c4db3803a006c025804d02ba0ad26c1c04b00a212b24ffc02528111fd64ff8a290fea28825e9cd831ba12a364018bd28f9b2a343e64dada6de0a1234ec69d01453686b238da12132066c7d24dab850a01d26d4c1af1ec1339e6738db49b13016c15a42c3858627f2641c2b7048e2e8a4bbc895241d046e08d8f65208a069c855411b82363d3c0cd902c823706540c98f3481ab046c06a8977033e320a68bc43f26dd09e60b2827898b705b44c54c238466261c6118d170e66316a611c7391845323e0d18f94846708cc647476781ea521a18ec8e3063903e63b380f8807316ec01c4635ac3a5b1a00bc12b002d046e0a6811a86ff0dfc31a4687858e1a1a4e3c5a1138d26de1be89b6879f086c1e7482f81ba36221a9c0fb06a511b620f846c89e71d6c4174447888e13ca54bc237152d0bde06682f683ab034c0ea490b8f6e242a6d2d07f21d206ac8fd4da386a20eca400c801172901667b980591e5606747ad4da1833e068c79d4d9982d6059c6954d9783463d524a1c085114e256a24dc49b1285012602480431f2d0ef680590f702da3c021dcc3bd077215026cac74f2e752dceaea8b731a15215e15b8857128535de37286df0961358e74881871f59356673481871e2d130e17882ef20b1123e261848f1409261e8cf8987244d352e6a58d4697df358c2de85ab17dd352e56781871605115e22b92231e1e11549024bdf84ee4a0c03d81f497ab2f545ef44dba962577c2d9843f09b5176eaef85db0b65115e22b8eff08a63c1222bc45708b247fa69dc6d50dba0a6a490c9211a7605ac0c08eb49a7742cc0ba8ec8858334ec1608d4b1fc205a47e64d4b9aee05dc7de42c19a760b040bd8d4a9a7734ec7ec8d771ffd34ee160913702ca437a501cd3b140642cc0b88fe29407280c0be8fce9a77442480d816522c52486787910902ce458a0c5cd591a76062a20bc4171d8d225e44b8dd0923b24744908d951d46061c7de4d9582ea05c473b4875806621d26c7cf211cde05b47aa4d7b9b1e35ec0cc819f2065363e858904b0356458a6c6c14f02a22daa5efcbdf17b13626ab594d89a7f549435a4b71884a34fa246c48d24190396072864d16e1359e214931e9ac72fdc2d28c1298b71ce48cf8c5b036a41926a6cacf1a8e05c44c54c23836a3682038c07127852ed65da91648fd7308c3f54d3f81b61362611c7ed0eba51b213cc17904f128e66118a38863f10c418f4c2398465acc8314d0d92263434b23819f1a41343668681a3033e05f47894d0dad7a061cb5f4ce7833206547d4448d891a3e6a666cd0d02ce059473e4c3797fe1ce40294bff97fe3f246b190ac97ff2ffc6b181671d092ffe6738fdc946b28d461b817917fd1a6e212848280e31a6caed807095cb1f843b4469b8d3601c45728d412c312b962b186430bfe01c434d808902be057407d8ccd231e0e245724ccd87120da41d8469b80e21a6c2b185ff27051a6e038869b0ac617fc302815f2b5a33325ffce9b033639b2582d44f04191a6e58280710f7a158c2ff86050c8218ec96c94cb090657841e28421001e1a6c69f92e3296619c45ff469b8ac6181403885ff25b2578434d8641160a18eca65815f28de5354ad68d3d041a0e241514bff8f2a584c6a64b1996322ffa647cd6720bd2c16582807126f6158a58ccb0302f22b3a582c5630c860e2458c86050c76) (q (ReplayFast.packedGroup 6 0xac4731461586ce0dd430a93791d4a077c3938ea88c2b3a94808891d06ce057c2c4837503be19dc5804575a4f60b9a29ecadd1699124e67d86eb0dba1b8c34581151d260e3c2ba8cfb09260dcc29e8e928aeb04ec1d9453d871e12be2d9807489270dcc67d849300f61b8c37586dd2e4a0c842d9868b254a1bb41b3811526f2056c0af858908f203d483495d5095e0e3c5f944af8dda1b8c42b8299095e15d434c853c895f1bb4371879f12ae12bc30a48578716215a67dc6ed0dd61b741b38cfb2b463a946eb8dab19f63aee75282d50765375e37186eb0dba375a75cc1671da533ee1b383751d2633ec9bc8ea50dc63aa64f887e90f322c02752c38f1d252b8657081d899f71b8c36e8115123a33ec3f1879916024042155c21f05564cf41934db5826236d274dc4a11b853a4e1ba81de8be73c242f9910295cb1ef4572815f20d21f847494e998afe1732572c7bd02be5d9c2c48ae49d271efc9474e779cee0bc41778e932042059c81c4e779ac60bcc768911702ce42ea732ce771db936d609381352091358e8208e9702ce40a22cec59d219935666da8d591eba069c81e4d59832a064c7964ce1ab16344c6df81851aad308604b858b02b9220eaa68c20852b0a548bd91c1183e471a0d0cce1202206840d98d631ae9131e44184c699c333847328d58983f1cd460f4e919d1a1eb48d34e8d8f561ea48d14b159602154c7c98b1522893a2e00c8583181539367268f5e9d0f04ac9b04e8583363d2242bc62d10ad39ee3d487ad2359277e73d915c8a7b14f44ef86149aff1eb46bf4e8381de241a731cb0505452b0e7318ac302fe05a47584e7f8f5a432a580ce7f15c2233c1be8b009cff07641be93ef171939b694b83f89c9304ec03a4e1982a2053c5b34295852a351c11c418983121eb473f4dc58b56437a665cccb23c61cd48c04d6597c62a545f24af795ee2db265ac7a919d106267f987a91fed05de6b28e4902ee06247e1455b8f5a156a559c7a91cd90916122849295431fdc55947f5954232d483882f322ed123e24787f49953371466d85ab1951081670c820499d71ff43fb83de99d333ac6744e818472146454a82de8e8f0d7c3a34e7f8f56406273ed169230e096c77b4e7b82ce3c22550ccb505e20bbc82944c39542130c8364e65830205f47324e79a34a43440b98ee2925713c429c853b0f3624aa73bce791cee3af273cc16902fe3aa273bc173214539d609a812d1ff92436021890c9cdf3bfc0bc90088423443c88a8211222133466688eb88d6f1d5429b45db89065a4c2ed86b69be31d3c3aa853a98073bbc60190de9acb46947fa816f21a13496b468d2502ea05c473e4d259d52061c7e14d239a4634946b28df08b3f39bc2d8859f188939be62885a519511b66208840524211abe36c84a28a4714ac291448d9cde12320c1c6af030605f47d846af8d5e41da737c48709163e5a34bc48917dd10563d797208827104c20a9221081e47f2134c2690d2e0f0270cce191d0e059c7e54e1982f205947584cd199a239e40b38fbe99a305e40b28ea4950f386466844138822104a00bc017150e39ba731d1351cc6437256acad5168139be895812d02623f7a209c40b0826480a20ac40d082a4802736c2212e41334666891329ccf56c46df4e6382ce3bb272dceeb21b6059c8994e5582d205fc7574e199c3205a40bd8fc89c3342b40b78fdc98a7386462942df85be31a2726cf1b02ca3d22724d1a5219605c47f74c0fa3ce145483c40dfa1c240040b68ef080bf037c02f8476980705b47ff45f382da40522f6c5110a2e41d22f4c5f30bda17a460145f3981e17cc63b416b9c9239340c0816b1d4d393686281671db13926850911f02ea3aea722d6a31c8a06040b58ea89c8b39148514e479c8e39240be816b1f853926b768ff49c8f428c89681711fad39160ba8ebc9c8752ec6f78d410cad39060508b02938f31ac5f289c719dd38fe48e8351202138f63c7878519fd38ee5f187f717cd283e1f28a0e98631fdc58d4adf8fee2cba426cadf18620f3463c472f84765b4442688d124d2490a35dc6f90476054c35d85a908620284397470588621c141af857a93a716944e94af799860f3457b4ccd8fee2da2539c5bb259d274e1af89d28e7b5d34539457b8e7a15ea17ec78b0bd20bf216bcc9f05ae30f255dc8e12d6120569618cc08e932e7c1e68aba8e8f08ec40a96d08af71d1c3a18749199a15ea71cc7f118212b7663681e715b92b4e5698c2a95ab30b45fc83cd15a930163f88c049c6f47748ec851320e538be3fe8ca09c5b1fdc64f4e23984e1fdc6154e2198521ff46164e1f997e1ff46614e1d8a2614448444a9b89d61e142f383e527222a6c46b88f70f5248da666c7b926d9154e3d487ab235107de0fb8552937f33344df46c983ee1b2270cce1902d205bc7f24e199fa205ec85a4c53a1c6314c89d469b8d36539270bc7930572245270ad15721fa059c7814c919922372a709d59b1b7d38460a196f29a5f0d8c37a87750f9528566e78d6f02f234ba4f8ca1513e23b040b28e80937f3f5c75e816d214526ce4df89b29c1b5c9c00c49bf937e3b240bd8e8a816f4acc05b4e07a3ea1ce48c44e05a1aa3fe40b68ee698b72b3c62d8b0293df42940d5903e92eb27bc4ba4e038a26144482249dd9bfa429c0db901e863b277418e4c19822a) (ReplayFast.packedGroup 6 0x245c6bb807d01463502052c76504e21d9432f8665014a04ac0448bdf05cd04ae02d863b0eb21b7c03b82551716208c05283730b6635dc3248619001e197c09585c904b22e62095c7650ea61d8c3ac867b06e616cc00783c52b3a197c2e8845102564a7446483252b1a0a04264412b801e0f1432f8661152a143455d8ce71ba5029636f86e7072e0d041b480a5072e1b7c373829f2bbe170c0af40a58eca1d4c3b1805b0c761d6433d836928ca05245c58823001e0f14ace86df00ee095432486190dca1d7c74085d10666114405280a70026021453f84ab1bba157c1928d5b099217a40958dce84b32abc388848b0dc5044654a850d10b20f2c71d40ff8cbe19844c28988813b1fc412a405b923e0a8c31f805b01fe02743b2811104b2337c1d482e284b31b7c3ac87e704aa197c330888b0d6a0b641cf827b10461f8433b8a9504b22a8a088c09d055e343a07fc05b054618fc04e866b1bee1b7c3ac87e704aa222c1cf811080b70a8c3b2865f01fe016c413827305a5016e07f805b054618fc373876519b20d6436f87590fce095448383a10223044442c49078cbe198444586b5104607be1988e8080b703fc15186e70eca016cbb585c303de0e7c1d0888a80b70a8c31f80ff00b6209c15782d38dce1b5cac8888a81ff0a8c04ec3a5074e222a02dc7630eb214ec36f87e704aa1d94330866301fe016c6bb83ff0df602746028c0685470a8c23e8657120e0b4a3f0c47d001e0f1432f866119ba19a47158bd517ad1856330865f0d6a18540bf8c1f1a610b4e16982a385461f8432f866513fe1764505949109f5282e198888a93ff1f84a9f82a30eca197c33289ff29220b8c15187e12a7e27fc5c5865f0cca524400783c50eb21b7c330839d0fd2095454a850d157634646e949ff8dce1b5c44582d904fa16cc15a47e185461d9432f86650fc222c6a4882e88fc3003c1e2865f0cc21ad441188b113121f846338c1f1c4a05ec6b549898cbe19844c448b18cc2197c35a8e2b1ba205ec6b842a38cae0a8c23e88b1120f160c2e848b185460b4e32b82d308fa1744330865f0d6a11f42ff82552b462f4c292850c85a711f432b85d10b0632ea151c6df0dce0b4c16a95a3111635f45128aed07320a8a445c65f0cc21ad44118c1685a7195c5f982d3280a4de2169c76505a609c613883a305cd0b4e228888b120e186400783c50cbe198435a88230472558c1698c7f14fe0c942648047141628f46fd44c98cc2197c35a882313fe003c01b8067116213245574c7f8ec61d9407f8d8897e7195c36f86e70cbe198413a95df0ba2160c35a88230472558c15a8a7f05392f8e035806903a12d3637d89f6962b13fc4464b019602003a334c00f1bb219a47154aff8dce1b5c13e800f078a197c7138e091cc2378c6128c7e93272ea491a8be284ef09dc40b428182560a022aec65f0cca1572140c1311abd097e140800f0cbe097a318c00f0cbe347c6ec89931c5518a63188dc90c52372a318c63115fd2c0627f85051ad52b962b284a895bb38c472e4a07801e0f1436b8665045e50ca4ffc1371b8e034c6dd49f7801e197c4cd89b90796275a4abc5c32b1d241e007840b081a3942445d5b52b3d215e648930509451f8600783c51dbd1e466248bf718ca206461e472f9926346a311ce5f1ca6188c6e547119b9e56146b746eb84620b8a12fcdb71b7e344c12f8dd08c2b18546e446e39a6e34e40b28d328d37568caef80d48d0751942e846779bca1f746ed409d813a17e46a746759c1e3722316c047008a35e230acd2902fe38922e7ce132b36364c0b78d5688ef56c47338d1302e6364a0bac4771a26372c0ba8d928b3b0d7c397458980de01a426f44d589aa438a29ad571056d11be00e846e8a633c5c0c28e688a431a0c4ec414182820cdcaec810689f70cc44a6416982d205fc75b44d59d6e05fc85a44af856e27dc35289f8892701bc03684fa88ef36646d781811a21017e02f83750eb21b7c0ef838f0fd111be035810680bf0dd402f93af03bd0a563cf8b070a624a8a02fc05f074a0e9c1cd836706ea0dcc749931d08de035c97893db291e35cc45a834f1d361af414a97510e4e334a14ac5b30c16057c62d8ca90b9a0a52237c05f07363a4c1d393db17e50a1e34986b482c314d4298868480bf017c1ba84d480bf045402f82d106ea12bc74c87690a423a94143816105aa124c1b395a31d2619dc44587e10e2211dc377846f0b3912be02f82d51d4a0ecc0b0837506e6568c0ef834f095e39145708075051239da143c375050e13563de81de850f0dd41b3805f05aa0b440b08287073209d408a95a30b12173c29081df069e182c26a859d960231cc6a18d7f0b391626ad18589095234722c4d5a303be182c2c4844f260e01d22c4c6750b250a1e75d805e82c3017c1b3828705a20b542498375022a3a0c9bc89ff02be05842c495a30ed23a4c304860b0cee4a143f187e10dc61a6c30a862d2ba60c3a371d5a313fe1354aed86150c5b2c5431682b68c2b1e441514353806621c202fc6151d261ef4371835304ea1c9c02f46e39d261ef41b986150b660d4c1d18399231e02a4723802300ea57346ef8d7f140e1c9c19043539d261ef430a83730b660d4c75286e286a73a4c3de861506e616cc2498367022a241c1a9906915ca1f8ca9a46e3822a1a6672483b28d17)))) (q (q (ReplayFast.packedGroup 6 0x203a052c6190262004c2498051009e013400783c50eb21b7c11480a509020c9411780ff1b3e13fca4e8958845f100c005800f006e39746c88b151c9d04c635c849300a2013c02680130cc239846fc8e4b0f921482051c91f00ee004c00783c51aba0134025827b014609642298dc71b0a066c6a440a3809601445418013001e0f146ae84931cae35442298c0d132901de0098565171608bc03b827d0026003c1e286e50dae1984331828125fa39b432086df0eb21f9c12a800f0ec6216428281310286028cb1e41318cbe19840988d7085031b7c3ac86410fce0954007865f022109f636f8077045e1d6432087e7013b027412a42598cc2197c5ea8bd709722f72117c0130caa2e2c03b827b0026003c1e28d5d04b208bc72b84531326029c12a860300e1096603b8013001e0f146ae86e5260a4d1c6a095db04b109ee3ac809d24ee0952138c65f0cc255d212fc01319220966a5d8882845f197c3308abb01fe14942dc85a3178107be0098e5f0cc2197c35a8e611cb21d643b185371c96144464641cb8cc2197c35a8013001e39647308d6d0a0603fa0bac6610cbe1ad4007809d10b213fc0988e5c813b198432f86b5002604c47304077813a004c329865903961b9432f86d70cc601dc0ba96d72a7e1cba03bc0130ca6196403b87590dbe1fa49cb94f70c06198432f86b5013a072c373825902be5404976883f160203fc44b40778396095403b95a307a207bc0bac6610cbe1ad400995a3107e128c11796bb2609027600986530eb21b7c04e860329ee4e5c3f4939904b20b54ad180130ca619640e5822f056a05d426993ce84b3004c372865f0dae198433186b504b25b5ca5882b52936558c6488b0117de311c07f8c3b1032318a12cc01310ad027600986530cb2072c04e82d52b460f440f7822f8026197c33086b5107e558c09541ef8026003c1e286e50cbe1b5c33196d725fa54fc9828616825710cc5f385bb18d9027603b82548027004c034806b013a57ec0f7812b00261ae404e8051009a18fc2e48b4c8453013402884930d7227dc6a9865f04520292095c12b03df02745f180128257027400987590dbe18fc3f386e901490276009812b013a07bc117412b80260274095822f89260144027804d0eb21d8c32f86610dfe339437d89e113aa275c4ec86a50c3e3172095c013003604acad0809d0026017c23b858326ad04ae04e801300de017c11795a904b204aa117c49300a2013432f86610d7255544ea84af1aa50276009809d0b8a36ca114cd9f0a4a284204ec01300a201343ac86df0ec608a437f822f0c8e1bec3f389e1013a2792117c01304521d8c3ac86ff00d601bc9c24229802618ec052804b009a1d6436f86e929ee4d5c15a40a58d72124c028804d0cbe19844ed8a0d142612e46a940a3ab46150202dd3db16c9004e009805b123e1b7c3ac87e703bd016e051805b00261b5c60e93b903bd016e11780a304be004c02d86e70eca197c332827105c6524423b80a506aa4de2052c0a5045109c602d86d70ea61f3c051801304e108be02d86d70ea61f3c009825f00b6028c3b2865f0cca08bc23b949105c609c63ac86df0fb6077a12fc0a300b609663b2865f0cca22c467040a38146004c0f7c6d70ea607ba114c1cb12461d643b186e70b064de430894630811028e0518229027e004cb188b8b014608a4009825925e256a212cc6df104608e43ac95631b02077a117c0132a7e11f46aa422980b6028c00986df0452158c2e6973303bd08a6373865f0dae2e2c1da82d904fa08a440b825f04f6185431842298dce1b5c13e865f104655546648cdb15260d9433441ef80be1f3a095c5cf0762077c052c38926f1028e02d86d70ea61f3c009800f078a1b943b285d32a5a173c17293e71491016e02f80138026016c36b93b90c8e1b7c3ac863d0fce198432f86b504aa028c2e184cb18123582051c6470c7a1b7c37287632b4617441e8859503d21b0c18784b51435016e00986470dbe1d6431e87e704aa192c36b875300b601dc2e287cf06d6057c65d4077952a198432f86b5001e216455d8adc80b71d643b187650ea611c4070962f0cf61a0c058401380b6004c05187650ea61d8c31d87592bb619ec23e86df00ee095432f86d70cc21ad409583750ba1028e00987590dbe016c03b82550cbe1b5c3308753014a33dc051812b8f9e04ac098ca95157504ae23e800f1cae34c422a80a7952a38ea051c6df0eb201dc31d864904aa0e6405140a580261d6436f805b00ee18ec3248ce1014a198432f86b510460fa42ae820f06ea095454a86610cbe1ad423e800f078a14346b28abb143e55b41e583c71ba2395c698813105ed029612a8397014728543ee934a8027016c05180130286576c0838023014a0abca9440a58dce1d941ac86d70ea61f3c3ac86df00ee192432f86610d6a208c0f783b48027016c05180130c921aa42e740138146016c32483b50cc2197c35a87650026281c174401380b6028c32486d7076a0524330865f0d6a18ec373866504fa08bc19882290b9e336425f862d014a198432f86df0d6a0c941298823001e0f14ace875900ee095431d8649006e1b942e180a72bb2004c2af87831ab617a46e78e871c15029666c87590dbe1d8c33195df2976390c6bb807d0d39028e02d863b0eb21d8c3308663014a050cad183730b66) (ReplayFast.packedGroup 6 0xad218bcb9106be2a9a189ce7b0aa647e2188ce8d1d2247a217ccbe10a06322217bcac503ce2cb2174ccbf15e2079c5b342d98702079c92b84e903b22a8c63a8cf885a70bb408592ed20990b462ea81510aee1a842bc8431173a18045de42b5a15242b422a8ea285472f2425d8c14853f1ff43f98cc28503283c49742758f1e283a06ccb872d7d011e00580d91b5900d62f89502802f005c01a804704ea08e4ad185d10cae160c2ff85fb18d63274a0285490a3209f61c58c7284eb09d432b427b95b2280c5a44275847217442c185fb280a2a5463482df171a09ec198814f219d011e00b8035008e195a10bc2172d92068c0cf8f38842f42548af40af811e536a023d5a30ba2160c2ff85fd015e18e4023825f0ffa5a5c5f540afab461fcc0538e230c7212ec023cbc70516350a00bc0350826011c2e880af0472195c2c1857f002e0626a028e80802f002c13e95df022a17443df82ed04460cc45838275002e0ecc54f83110626317c10b818906a6356213eccb50409011e01a80470ba102de05b89b281630dcc111402581625a5403d802484e3112471940478cae160c023426183da349a023c737008e314c13a8ce8808f1ccc39b8a8704ea2ffa01ac035008d0666ad184f10a7614e43cd841d0d7a232c49540f193de06640cf902681a3002c35a96ef0f2a03c201ad4050ba2195c2fe85fb0bfe15fc2c185d52b461efc1308271006a2b0c0f780d1047250ac64e40d18ffa2fa46168b9309760d8c72d40358016045416a82dd05a200d43b480d105022a6413e8e8085031e841c5831905120eca13eca990d2a33ac56a8ac9163a0f7c6508c6f172612ec6458e3481a3034403a8bc7191235641cc840b1b6a29445e5821f1d02289c176887084e32a5442c80a71c461c741388ac304f61fdc25d8b911cb639540a790ac84f75b9411c427180162a5408a82d106e61da43bf82710fee327c139caa7143a2e42138caa324922e32130c9292652146cb77895684bf2fa425d8c2c825725d409589dd190240a212cc97513ba32040d28d6284ab40d47508167209909463f98de8845f14ec29c875d12b6223a023c5d1008e17ec32b4229972627ac58e40b7834a06e411440af8bfe195a012d5df015e02c414c8025016d08a62988f5e841b2ebc5fc92cf14f507d65a084bb166107a60d289dc832f07a40cb81b1034a06e47a0419783d2065c85981ad1ed907a60f481f51b52429a0fac19903463d2a0f4c1972285011e2e886570b0615fc2ff85fd0b02011c74595df041a088c74081e903ea01d4b4a839d1c19088e198884e841b5ae412840478ba21efc1b3820d1d0233ac1118ca7040a2ffc208873900a60e641d189f1002e26fc114828919a2011c10a82ef255e12f45684229801627c45ff841101a201d460c87a10d2a1a4c6688cab042a0bbc49b422384ea07d2106c00b06e60bb419882bf160e2a64173895b0d6a0f0435e86730162100420e8ca7040a2ffc4df87ad04721ce40298399050a01d4068831719a232ac10a893683eb577c0f48bca83df3424b668c7083db577c06a81e9823a5c2c08f41cb8996176a0bac35f0d7505260a68624826f360c4bb41318b7a34ba095c1991bf9041615c8cc681ff17842b340f98eb603e2076c101003102fe2d48260814b1e4c17c40a38252254a04ec0c7110d022e203888c80ef0df4313405b8dfa265a009c5f5142d003e1b489628017004c005809d011601da005c0130016398404e8565017d002e04e80a50026396404e8077001e00dc1e286e50eca197c36b80a309024f9c02d8e610396536408295a3122e002c6c58373008a107c1398aff05b2386a02dc00f078a004c6ae805b00ed028e0098077001e2e2c73081cb2b4620bc69580ff08aa394c1e881e9107d027604e80770026003c1e287590dbe1b5c3a98d5d0c9a1914abe87e702ea095204ec09d00ee004c00787590dbe1b943b1865f0cc2028c321864d171616343f3856507ce095405384531cae1fc455d40a380261594009809d00ee1d6436f86e50ec604ac251930529ee1634079976b04aa191458084590fe22eb204ec0770026003c1e286e50dae19843318b8b1cc202740518d5d25fa191473681ee813b01dc00987590dbe190c3f385650139028e00780770026028c69581cb29b259340768daf1b1603fc22a8e530c8a06ac72f40ff802601dcb268daf001e0f1432f81731c4e0b5416e9573184a2f62051c077105e072a03bc013001e0f1432f86610cca01dc051806d009e014424980ff1b9631746e889f914120ca40fa94650b6e286207fc0a308de028c035806f00ee004c2b68131160219d431589c0814b4ff465640a38146004c052807701fe07b40098563001e0f146ae84810dbe1b943b1858d2c1e181c5b940a580ee03fc09b865f0cc214d42da80a4826f03fc05180770026158caea93fd195a374409b8e572456493c5724137801e114c3178c8281ff004c6e58137014601dc00783c50ac657549fe850f029202142128d5d01fd05260078013195a398420780370cc219940908143029204f46b68e1b1b1603a4111821d05da0bcc1068df881ff01dc330865f00264ff46568e610a6a57546e5825f2c0a576c311801300be324a052c5b104e1028e00980770cc2197c05186290a69028e5c58013112d01de3ac876300ee028c05286410dfe)) (q (ReplayFast.packedGroup 6 0x1eb4897410f8bf20ca2073c2970a61016601b80e7152a01642e8810f010e0622087c7fd00b217440438b1d021e249c934832303c5043e11f8c6e80b300dc02c80e78b8602de54a8e1e80b32a5402c407d8b2a126406a4059802e18f408785d100fa50141c58059032e1264aef80db0b2a096426c84f90d6501662cb838b2c5e5b64b2a805901ea046445e808117120eca02cc7b300b213648cc8081084e085c1878bb5016e1ea41ae8c6f17d230b411c8ca119fe5094380842d0bea38f4140405981ce036c1e08059042e307c5da415981b6466203ec3410ba20b64b1785870b0a4bb40ac839900fa020421383c323320c3c5da80951132085c60f82cd14720d54207439986762e2426c826101b65aec10b8a3906ce143460f89b30c6a1e845da849d06ca596c34787fd252a2aa21bfce6f22910d561ce83a306a9043e00b863d0ba2112426784cd06fe379ca02810f0b2a03e61c583b3032e0a2407c410f88921efc2c296d915320fec6f3838b24d60ecc14480af021e0aca1bfd405068314640f68ceb067331bc5c982f588062c7216cc38711f509866d183b483db30fc64e8aeb16be04c49858322828307b4130830b04a900de00b863d0b2e0b6419c84690996134c2688471280a15bc0af8151068205041768de705ea17c469390b3220a43cc75a816121a6568c0998037081a03240bf80072a0a4e548708399218d0bd661785ef1a4e0e2cad19504828305442b7815f07be17c469395a3028209540b090d315a62e4458d82f507cd0d060a8856f02be0dfc1768de706824c8c69390b3220a43cc75a816121a6568c01b840d019205fc00390e1085e47121a0c56f0682349cad1838b04b10dfe1bf83de82c344143d690d28017002c0b0429580160a52291c00b0a450c8600583208a63002c428413b801604ea292c00b105913ce00584f2810f002c043409f8016027a142c00b0509125e00584968923002c2484521801627a2286c00b0d090a36005828c8607002c181450b80165382282c00b291113fe005929a89af002ca6344c980161bba25fc00b0ed112f638a87f724e22c6a16cca95002e0ce431e8597280a134c265856f02be054416c85ef1c410b6613e8c6f05b208e2217c2dd043642e21f5c1510d410ce62b785d084fb44143d487ad221a434c19c83ea81630cdc19c89ba802f501413e80b1002e170c2178c4916d633041e6944f15e910be32b842f289e180c2e184bf097a2bcc3fe81d8897b170c25e44bf909a2d4225ec40316d212be3fe8b66885f170c0c7c18f188d09f605880170b86165c32b827d280a513c2ea860502a212f446a931711ae23dc301861905ae10bca53838f24ee4c743bf84af16362c4ca7f8b16895f042c28f83e50bc633f41e68c64885f30ac6038bf7199e11ea13ec0b10cae5014a2786030c0a17542cb81510f6e0e3c93b931d0efe09f421b86a111ae10bc0ec86f50ffa2b9c5078b10885f054435088db2626235c21b87b70646178c21782391692333c5ac442f8dea1ff45078b5a84fb09f40ec87fd15a109f60a8842f0afa09f2217cbed17ea2ccc27585770f261db4a8d427d967a333c59a40b1885e005c2e184af102a10bc25780b1280a195c2f881510b2e180425e8813127e236c98985f11c4609f4a1387f716362e441c088d309d20c5c63a8cfc897b1a84a208bf689730ba411c44af952a10ba240c15119ad10be00b842f18e234243b885c3198a02c42cb86570c0230bc0a884372726235c46d9313280a0f7c5ca8d0711d61c5c2eb8aab2c8219fc67a81e52d4110be00b85c31c3e195c0588601190a165c2ea8afd05b230a4a028aa5171e0d8c2178c8719310b660a89441102624c43fe823f8262078a058c0170b8602c454a88150cae02c454a8597047e326c0a88597123209f6409893f11b64c4c2ea8239280a0b645c6423f82a238b438a88430fee08fa058c6570baa170c2cb80b103de34246628ca3049e1e140a88b1f0aee235498b92f5021250140af827c8163170c70f86570baa165c25784b90baa165c24088d5102622dc498858f0b2e08e4a028c6b193a2a947408afb020202c2257c481102624c425744b98eda1dd463744af8ffa31bc57e8131155250a45c9448182a25c742bb8c3e86ff120438a8c9b171a0dfc0ec44938e2a1c6467c448182a237a44218c3d16ba2364574440386fa38d200bc403002d11f667e83e5193d11de34592c888b3054c382444d86c60d9452e402d804e00b42268890816f02dc38d410f821e0c6200bc0170cad097e16f8238802f005c12f85d10bfa17eca0293790baa0f142cb845908ee08e46348b8d1936309c3c08381103e1c74a1c87de88ef17442fe85fb078a165c38a87f7014e388c5c88c9f09ae0e0449a876a88b3341c5ca8beb03de30bc0a784bb21f500d601a834088a732fc2f58c9c84bf097c32b443381ea2c3ca88811884bf501400b83c50b2e17442fd85fd08660f142cb86f50fe61ff4637825f185a2e4c5f4921525a204c2219c23928022a546358be5171e327438083632752207a209c37d2385103e1b386a688131ff45f444038cae17fc2e843e98032577c72643e7829e142c21e43d197225d7c55343c783ca20421d8c2050f5a26fa1b5c2d70a9214f21accb9117ce166455343538016577cb4a86988683328c2f58cc4865317dc5fd432582a2) (q (ReplayFast.packedGroup 6 0x290c1e68a68817f1d140a880bf01c20544b5288d5116e5d3408a87bb27860dd49d6838f0a960d4c0768342817f5d349e580f1017e2912078c15101c30284ba681150f764f0c1ba838f075e0d4c09d8ea31d5a067474740bfae9a29544e18a71275a50dc3c98a790a961dbca8d40b180b24f5c02a40afa16643840bf817b1d6a1a6c7e7405580b217242e280bf0c7a02c40af859700aa038405787f7165a2f0c2f881511406058419881d8815f2cbc5e285f12e9a02ba070c15f17d22b245e48baf02a20eac5de879f020a1eec070963f295a1c3ca3384970d6d01560af805501e22d9c0a78375047203e4b1f8253290103c61ba815102be08e407c974d2c7d01560af85970dee015438a87f701e22da40a7811106ea311c939972f19660f2c86b411186be03ba078c431096e054408880f106ba0ddc08e96a511ae236c450931308be02844698a5c823b2d2c22c8a7881e349cc0784111886212dc3dd809b01c258fca56845f0e1e519c44d84970e9e1d5446885372d4a246461d40f182a2057c07680f108625a9446b88d511b6228445b931308be0d0c5be85f111a605fc85940f182be55ec2f890b321c205fc75a405582be165c02a8c4b16da053c1ba8cc3096e49cc07c8cb701365be41e5896080ab1bdc0af84b702a203c402a810586ea03e693980f880ab10c425b87bb01360384b1f94ad08be1c3ca33889b092e1d3c3aa88d10a6e5a9402a8c3e81f32b0c3d487ad09aa3994213965a81e310c437b8c6f17265bd44e988d71552228438782af06ee5d94a2440bf8cae17242e2859701624de407c80bf01e208e459681e7023a0762078c5d515be5d343fb80af815e29a446d931324ad02fe07c8657017e03c411c82e916ce0e2c1c0814f21ce1eb419890cc81e333343fb87150dee17541c080f12e9a31e4545860124920d7c11d8c110e860cf205fc5d5017e08e408888db262605040f381d9071604140a588db2626234c92b92bf06ba49cc2a5414ba4ae29da0a0c5d5169208e495f93ad16f502fe21885d50f761c543fb80bf02a61164ba6857914f2504c1c08a4f05fa0e2c5428331052902fe21885d516961394481974d11ae29744508a2d00722cf45be860124e61c1c3bc8b5b06ba02fa07cc0f9159204761c5837528a103e632b85d501f214646358cbf171e289c511838b05a2054427288d71142214c0828aa506be08ec3f780a10b3a4d142ab924501a6040c90d4105855e2cda07cc6570baa047437b80f918962db43dc814f020a5d343008a8f0546305411d8da7259a1c5c216890481f3175408e8151086215e446b88a12e9a0504b4880f913a64eb42a540f989ca175407c8b5f14be18040fa934482832d3c1068a7b0c0205d461f411d8472330c6378b930862240c4e988d715521c3ca33824106ee4e243bc8cf2822310c448196590af1041663e8cb10a924edc45640f9a69a4eb45c040f1943a03beba68a8a816317142d640af9756510c5e240ad9c6e17b4607407f87121faa03ec0f121c1016600b863d2786001a01bc01709961742003c059006e02b403e8059015a001c03f80b1002e18f42e88087015e17e471140af9436174405782d906ce58bc18789b28163005c5f38c2b0ba212dc2cb8239010e17e463684bd127a228453986c5154e321c678407f800e016405685d100fe001c0568059010e5014057c7f705bd01fe00b85d10c7a165c07c808716362f9c11c86f712a2492c27884cd0162501401683d701de04149bf80f500fe02bc35e811d02222aec647914a823b2e4408a8be7282219f418b83d1154e079443d80a104762d5a082c4cf0a7214ec0a5849f0eba08bc4dd82e7176a07c447040ef84720404ad1819901de0d645da941111c103e600b85d10c7a165c0438239163612f449e89391142491c5f382390dee492c0a684b7280a00b45c883d1020a5044368811108b5001e0568059006e001c03ec5c31029001e00380ad00b2005c31e811d0ba24dac50d9453066200b407c8225084e136448d83f701b601f42198188823b001c0568059002e18f426684cf034a379c2e887bf28a60afc07c8225023a088c173895b04ee1af4693858515310476ad1818901de09f43fb814f171903be07780ae81f331b411c8be7193e2e4438a8381143a1dac553893d2c8219fc475847319e1001e0568059006e005c00385c309964c8c07c4007802e18f402c80ad000e4dac50d811d0ba20504b178159061e26cc10b8e2306ce0dcc38e82d706d609ca003c0ad00b2001c0d2c5f70d8e327a003c017099a174405680590c7a165c05881412c5e001c4d98859081e0dcc16b802d1d02138c1eb87150fee0dfc58d83590a0624020a0c14105b20b5c740810b1861001e00b863d2b46001c05880ad00b212dc07780a710b202bc0c4912f042e28ac11c8c9f1636151c38a86f7097a0b4c49e81c711d2107c68a821f0e7503e663d863d15ea042c1c180f9028211c469395a304a903e6085962f25da0b4c750908102fe4e6483c40ad80b200dc66280ad010e016407c40ad80b200dc6628c711946138c0f78d090b862fac00b863d01f20cc40d2972f19ea0f2c05687ab235d06963df811528a6590415f8b95102e2aac0a780a11d623c2c7628585033e069425f8e9d062a3bd207cd40507bd00b6b6c802c80fb01f4ad183b080fb03e403e4189842e) (ReplayFast.packedGroup 6 0x1a40e8864900de0d04168834b8cce15a21a0c06b00de54242b442d183fe01ac03481d10c9a19241a1801b003a056c3a88341058f2a543748a2083ff0144025804d01aa4d5c16386d303fd0b1e00e801b009a012c06a815b06764d5c034805100de13640ff82c70cce01c44ed89b1093a0b444b641ff80d6007408381ff003a006c026804b01aa056c19d935700d202ac68681790b8a1ba424e41ff809a012c06a935700d601a4028806f03fd0d0e035806900a2012c026806f13460d0c06a9357069607fe26f856b095a199c0ff434b809a012c4d1834301aa4d5c4cf83530b8a0d2a1a9c04d0096268c1a1801d003601a4055806b020e34321a5c7fd13490d0e4cf806b00d2074432487f70ffa269c4d2807111661f320ffc06f00d21364026804b01aa006c055801d2b8e28d40bc81ff12dd0d060258051095a29044da85bf05d1010602089b50bea279a19ec051009a440c87b851520650c16028804d22a641348af830526810c7e083817883ff17942fc89ac82f3007400d815b009601345b780d9136605e41a8951e8337041c00c411b809e012c026811b2042066c7a1411b809e012c026831e813b1864025804d01aa046c5f08c89029e18f431d827917fe0ad485781ff1e82027480f43398ff20832194c7f313c90c7e81c8f59034e427a18bc051009a47cc840851523ed0876093821c82c7263438f8a1300a2007400d86030bfe276c4f6816307ca20640aa87a921e90c56398843a858f1e641c882c6860f18146c14303904a2114a66810c858f0b1c82142fd822a0c0c4a642df85be464a08dc0510096013408d40fb81f6224c0ad42e9891a21da115c5f9152a388a103c5f90bde33120f8ce23185d044e08981f10fb204f4992945e83e3517c99284f525ce1e6c390970f03e212ac103889483e31d84a2f92e70e425bbc4ae843f0e1212d414784c88227517c21492e704561e6c390970f0ac226ec04280b9095903c6a2f92e7045607c408989bb01e10b7e7bc8489232d0b6608a88a7097d096602580511b061c942c4407382aa13ac15c837d04b21f1c03941698c7e05a216bc1b1035641c2169cc35192e11d2168c10b04ed05ee85990e102f605fc7e78eb52b460b3628580d4854701f485290e12b46068c1f442a18b52116214bc701063d0a5607a938a850304e42ec8117058a0b9210ec21505e6087213ec427139505660af96d902b2578211bc237111d09ee13d8f83237e12248dc427b84f63df42438f7e84f7122c600427787fa3cf2139c1cf039a021200bc0170cb109663c98940848f1194302824684ab200c0ec424780e208fe02a8652845f233c9f7420d856e091c0f44209880a1154a9b830683eb18fc31d805883e301349b341e983d250145a241e998a2126c0f48ad7056e1e1c1be82b918a21ee40f8823b275e49dc9e18c330f2a17540858c4f0d5607d43058c4102aa13ac492866f10f2218445d940f05fe1e9c97a41f58baa30cc11d81e915ae31443dc8bf10c1e48dc47f88f31746491c9d8930d18a907c615b811514ea519c43941e983d207b61ca87bd071a0cc41a782950616017c42741e9893631420f3d27328d6152a08fd40503d22ef459181e7177607b408f88db2626495cba68a6283db079c6718bba823f07a45de81e71776047c2cb85c517622b2c5cf41e983ce07a45dd41e7976e1ff45dc41db86c61cfc11d87410696204c0ed411f83ce2eec5d987ff1771047608f80f70239079e5d98bb903ce07a65dc93d716461d143a441e78ff22ef20f1c6ab103101de31d863f00ed0696226831683330d8c0a98dc4831317bc2f88c2c82eb053c0a88b6c82d318ec02a40ed816e2a54076814082b354ac256872127e904ae39493cc823350140ac805502d2170c69e8d410c8e18ec01681192bb62efc721812b146a09c4b2a817508522ed439982390f560cc489741759bce1af48978bb50e661382095cd41011e4664471838b18c24fd4965411982b201540b48d410c7604ac09e81190052008c27c889109de4dbc0ba4169a8a61f0c2e88d410c76057c095813d023215a40b481758716065a0b4c0231a2e02f4394878282570e2c0954159a80a015454a863b278614640f687fd067105060a0845282970acc5bf41418be217dc63b412b92ea07a4095410f8542043c2f882a0823b1764a8982e4805f22548e9802e82230e045954105988a2d9c11c83cd15e103e63fe8c4681e31c849d5950f07ea082427a889481db17ac71740e197d610245f240d184f608e2058d74d14b9015602c8055016201de03b85c50b9203445928ba1178a0f343a28abc81a3513c2e285c900ee03b40af80f102be053c3dd81152e9a0dd49d680d101c20f345788a4701f22bba070d74d029e038454540f1829e311c62287bb022a5d341ba93ad0e7a310c06880f881db057c5b48b670f760454ba68375275a29645b180d101421ab462989291de605a476540bf92ce178a03bc5970b9217140af87452e9a02fc076861900ee5d3408a87bb27720dd49d686d501a205440788aad03b22b0456380f986be1ab487140d181a2146c6b440f181e22cbc66793cb164503c6272823b079a20d42ea85eb25ca2ee203bc7b716422ea455c815306be0dd49d689b7057242946ce90dd17562e9443d93130f4607143d288eb0e9a01dca7484ed111103b65298a610e8a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc007804f26ae30842c185fd262a0144320846f07b6342c0a44051a62a01a4010806f0cb20f6c26c870d01b1013e007836f0081003e020800f0a1e007c0358069003a006c0ad880f00fe196402884cb0156013a03fc01f001e143c020801d0036056c40780690042012c026806f0b9202ac1eb846f191202741028be10a0625e2027c107003a006c48e814902b5010602082c6801f01041638009001e012c00f804d009e12cc31d863d00d2006c010806f0b8a172405583d708de08145f082f904f226f41928998809f003c00f800900d2007400d804b009a01bc0ad93570b0617ec2fe8d7506a2013c4f2812b24b21362027c00926ae17ec4ed80410fe6279a007c00f003e01ac00e81070096013403a859700d601a4027801b00da01bc5f0891d058205c40be8d0301524a0c1cb811b203e427410882530246391c17981d32ca60c0c41e400f80fe010400493570bf6003a0a4c04b009a24746058351034101fe2cb807f0256007c035806900da01bc237891d05820ddc681412b803e0024034801d0036012c026815b26ae17ec2fe89a913b604ac055899b09760b4c1a8818a8257007400d894502b501fe2cb800900d2007400d802100de4c5403f84d900a21c340ad935707b603661b881ea80ff17f430084cb13a216a44cd405180121904020806900a2013403784d926121d5420d925d0c2d010600485ff003e006c00e815d00960134220401f801201ac034801d0036190c31f864508de058c0ae80d914da0c1c03f801f008201ac034806d00de2f346a6401f93b6052400f4041803600740ae804b009a0e3c1d383a91b7a1884020817680ff002431f864502c6036400d801d02ba01a4035806d00de4f5c5e682e900fe262c1c783a70fa501fe004863f0c8a058c06c93d7060e01fc11c40d988de006c00e815d00d20084025804d00da01bc163931506f204ac1ed86bf24fa09bc06c85bb26b636f46c38a0d0742366a0b1c0090c7e17fc67182c6829327142de8a20825727144e687f7139103664cf89a70fee268a03fc0090c86058c4d840418f5a0f6200fc50f0012007400d804b009a057430b833d1b7a0e24174400f93b60ca44f340098012007c0078d8300d601a4025804d03a2035423780d92c5e05e2004c01d00360024020807f02b61d44163407f801e360c025804d01aa192c2c84041803601a4028800f025602ac00f8d8300d60074025804d02ba0354325810713c50026028801b001e01a4095801f12d2360c004806b003a012c026806d00de1b4c0ae8bcd01aa192c9cb877b1b821d3c1cf839b044a1f3c1978a30803f003c4b48d8300a2012cb19804d001214e4034801d0036007c09580ab00821c7c369815d01aa192c9cb877b00fe1d3c1d0839b05d21f3c13f81490bd60cf44ce85bf13e505264ed899b13b227444be89fb1291010600d806900a2003c00f812b015625a46c1804b009a002429c804113b6279c2f889d1089211bc0a48d0d0b8a0ca20a4c051009a14e44ed864b239a0ca2020c051001e007c0958d83001201342fb89a7139a16ec020864b1c3a484428b909280830024028804b009a085c70185110a26068c79a401f801e014402680090a72096400f85f70bc2281200fc9d50bca279a007c051009a002429c806b00d201bc00781d109ba007c020861d13a901062fa85e11359007e034806f001e137403581d100a201340048539060a07244ea82771359003e0358069003a006c025804d03fe02ac020800f063e0352007c1ff00de01a426c8041068209dc4ca801b0156002400e804b009a007c0a48317034e40d4750815b0142251c132800e834f0024028804b0366090a00fc0690682010400d81ff01560024028804b009a0e6c056801f02e63a840d38e70803f0d0402080690742008400f801b003a01bc0ff84d904ee1b2c1c3815b21fe1ce486342778012014400e801b0096013490982770a2a3e640d381b321f20b4418b4341808201bc03481ff09b2014402680090a72007400d804b133626a44ed827709763e740d381b321fe4d74168c38702b50106028804d001214e49e1804083ff014402680090a7207fc16883410bd617d44d54341935217bc4e842d1809a012c00d801d03fe057406a8051001214e402782d105d2441481a90f9217e3d5c28a81b31c020e7c1c5895f21a50ba60a8814f13010b4600d801d03fe05744a2807f058f1ba41638a2883ff482c3ad951d003a006c0ad85c30ea250fc028804d001214e45fe86e905d103662378051009a002429c804b1b42085c06c817d0a0226e48a985152099002602881ff05a204ac00442d180d601bc2b6400985a207fc0049507008207fc00485c300de01ac00e801b2a3a056c2218069004201b41a093d907b61c2423f836d1a050d060ff80090b86007400d951d02b611bc034864d2852244a174c0511452276c4e2868d1362284c51083e50b7a485a168c00900d601bc1a54009a786014400d81ff00d201ac026804b003a057406a81d10256192432682d1001226d42f789f485a311bc034806b009a012c00d801d02ba0144036806f1b82278c1688d0321f243fc7ab83790d2d0b46028804b02a205c480689aa83ff01ac034801b01560d0c0ff81d10c9a192416893c3003600740ae804b00a212b423789e3001227344da89f50b420ba2168c1ff00d6) (ReplayFast.packedGroup 6 0x51a0c7cd2d02e638a20b6c4c320fe0bcc8d540c18182020477b8167228205cc8e782dd092a03cc1d383731cfa053c4c841359d724462060c0c1026a02020a3d11302ce3b3a0a2ce9f02ce412a09ad5a31a3904b6784817323c904860908e9e81d310a44e540c18102030407481a920da3a7c1d2812182e641da08bc3a7075239e2074c0f3092a035c45a80e902ea1dec40d80bc81e7035c45a970926de03ca074c7dd035205440a78da516d2190c3d690928183568c040c91d01ae020409083a5073634946ea81a9018204e40e8812d05da0bbc08b948b01d2008c07b95090efa5d44147860106b6278c3ee8174825b247404080d702420e9c7f583a51a4a0e6c6ea81a9018204e40e8821f028a17cc3d68135065a21bc42e922f1b0e19140964145923a020406b8121073637540d480c102720744321812d8362278a090cc03179e05cc74440e99da605b47f340c19f7205b474f408181023f3475981851806010c48e80d7074e0e947f58d25018203a488584290846109c2f98efd0906361c281845502c503a648e8eb31f9a010c0c28c03074e3fac1d28d25025a032c07440c1825a087c065801b024242dc1e7825b10d221bc422885d04320ab485e873501810486118910b01d31cd43d5834c81033f3475981851806010c48e8121027205148198d25008a03a40fd810d105202041d3818f1fd502060ff891d028e17cc0408411080e43f41de849f1b8507fe0e6891c83f724740a385f3027240cc040850f0a2614548848a81077903064e5910a8087026c08081fb1b1e030402141fb8202026c0c28c03123a05b406b83a5073607ec6928dd503a20bc409c903283f7040404d82ed123a07ec2f9816d03fe061460183a7074a0e6c7f58d251baa032c3d682f107060844819948b0efa28da0fdc6190202026c0c28c03123a05b4019864d0c86361c4f183a7074a0e6c0668feb1a4a375439c812d043e06dc819948b0a5a4a0487b404385da05b4080809b030a300c48e8d8f040a010c2f9864313c606e40fd40438202026c0b6818518060bb41028d8f008624740ff8211825e1864080809b030a300c48e816d00660e9c1d2839b039e07347f58d251baa087c3d6841505de5c5c88590bd1bfe3bf2102cd8f123a4f6c978839b1baa36f40dc948b115e442410685291b0e18cc2f941ff8a1e0bb4085948b206507ee1cd8dd483eb08540e9890910420c9a0f5c1152a5a160ca3f41db858a0b8a0ebd4bf08d906ce3cd8568834f08d400f41a1a3a241c40da8f848337087cb04418f843e25520c5c123278505f6325805482f313942d2971e82ef17ac0eb415d83f6212c1e440bf999e047a017c0bb005d01de03b817d031e062c9e185ff02ed01de671815d19c6063c0bc8451017e0e3c93b93c300be4c743a7937924e651ac35a8076817f4f0c0c7805f24e6066c05f40778a1e513c39387ed004a01dc106805f0a9a158c8f48f0d02e6441a0cdc6a50d562dea0c7c179289e2ad40c78b3d2786181430582b716d2166c46a93170bba2d2a0c7c19b031e0adc0c58b91113a499c058419b831e0adca278ab502f222ec07f8b4a831f05e4a278ab50f26062c5c887d516d2042c05f84eb0bd60f9428f88bf11520d2411c418b8f8605f48da822e82fb062c0be84af16d505de0bb8b7482fb05e4275818b0f0a05f4a2785eb031e2adc59f810b0b524b7446a93170a3e0f9405f418f82f2062c0be87fd0b4e49dc3ca85e315362cea0c5c17d02f2143ca278ab517222da459e87930b4e13ac2f38e7311aa4c5c085851f12ce2de20bec17d031e2e420bec15f02fa062c4338b60831705e4a27818b031f219c117418b8a1e2adc5ba810b0b5205442f5824f0c0a40d42a1948b023505f60bc944f08a218642a684a90ffe2dac1278ab682f34ebc5ad817916a6200c5ac417982f24f2c5ae8b4327961f545a8872702fa1c3c1c7886706ee177a0bec4e502a250d446b88a10862295c01c93ad16a905e60bc93cb16b61ff45ac417982f24ebc5ad41798ffe4ebc5a9417790062e320b8c1510b5615da0b1c163175e2ea41c78bab02e21ff4401931d175a07a45d387d510ce1aac5cb417182c64ebc5d7416986625d6418c879f0615058e5d487f7175503e6622816301f231220b1c3750291052e02f93c28293058cbb08c470292052c0b1c18f1891052e6f68c4b0296057603b93c2829737b4a0f8c4a8293311440181e881e30fd4300811301e214e2089c60101f5019e440806681f70fd40894009801203ea095c00905b1048e00481688237002411f4119801209ca06cc009048d02a6004886a813b00240fa402f801200ba04ac009029500b6004802c800f0024003405580120152042c00902310166004805880ff0024462407580120b0a037c0091bcd01b6004894280d700246a24069801226ea028c0090129013e0048846809b002447d404b80120c22020c00911e1008600488e2803f002497d401d80120aca00dc0090109003e0a981da8013501400e801b02b6012c0358069001e0744026801f00ea0024036806f00be045401087bd0e3e1f945e6846f041a0064629826b2b26340c233826d27422aea010c009001e045402f801d0036056c035806903a2123c9d080ab0335007e0358069001e074400e801b02b60024237805f0581003e020801f001201a400e801b0042)) (q (ReplayFast.packedGroup 6 0x13ac4b94097808e0352049d0c50e7243f2048ccbd011b16f407c408b8f72385a040ce3f1815003e2d5800e80ff1b342bd406b81f6543a022c64702f900f61d683af000b00141d380e3075200f445a884e807b00f40028ae101c600141d483a7116a08b4035403d807a04fc022406ba4e65d340ee403d807a0ea4207403d800a0e84978803d00d64c7c98e81de80d70e9c9398558807b038c0029629055e0ac403583a707520e8418981dd24e606941d382ed07520e84140803c80d70ea420783a9074e01acb11927680d70ea41d382af05620bb400289831bd607749d6837d0ff6200201ec03d0fe901160029320807b089c00283a707520e8417081e1055e4a7498e93ad03bd00d646181230fa500ae0768034804f05440a78b68800b01141d083a72cc60abc15881cd003a0ea4015800500fe009c01e803100d616f42dd80a717d501ae8e7808102be5b64187884f00d63a0414a809704a233ac83b93471942042c58e40818002437c0d68f86807b598c0404027855e073400e82b107520e9c0158005008a0e8403f9663004e00f4040c77d2786513c2ff948b02be128c0008dbc80ff134438483d508f2120c04695e6800b0abc1d380450742598c09193c1000a009c01ec1a50fee1ff46f040058742048c9e08649055e0ac41d483a7039a00ac0229663022a007415280050622425c2e8802d007a213c03f806b029a0a5404781a102222fa45c98aa90e8e2c72002c3a70742048c9e086490c960abc15883a9039a038c0d3888f000a00f6ad1830f0079011615782b1039a0e9c1d49273005500c642c8fa6800b048c0188045000a06c40d78e050b663e12002d0cb21b63f1486e90d721b239d428183b70009011687091d101be06b42d98f88807b00f483c90e10352474201ec2d7131e4352018c123039a00f40af8433259614e40568030807b549ca2e93bd052a0b3c34380ad026e00c6a5c962b134206840db81b91e5d00ae0ee81070052315c0ed4027804e0d8c1af8aa2804f296c1b28b8c80471e4c18040039b621eec01140018006000428584db00471f043de87bf02ea36343f98e18800700046d8850a8003000c75980310102568c81980450002035c45a803d217a008c86280cb0426009c1cf839b21a2437c09382f304ba07d485b885f0552100442d811910da08c419687ab2215009e0018081000200f401180d7116a03ccad190e9092a00ac013809102d2026414d94dd0e4e37ac04590fd0c8a19345e891090a72043a045c739218900ae0018023218a0204000803d217a43a4ad1903305f612541098eb30196035c45a97510ef600ac87e81690e7237aa015c4850c9a127c01591028047000c0408001007a42f406b813f116a568c81980451d6600c41d083a9022e05b4093821529b2008cba8801d0802133443880cd21f900f614480d7027e22d4ad19033008a3acc01890c5019600f404991030c8603a4884808b024e43441cf81b721d1024e01895a32066035c09f88b5218a032c01e90fd0c320114094808b139637fc20e90f121ee145410484850241022e87e90c503aa442a01ec619008a1914326827d2212440c88581290a262aca000c0010006020485895a32066067414990e88003000c0408d2305aa434416e90b71d6642c46d895a32066049402290bd05e60004881809f007a022c0c790fc8117022c202840b21ee43c4295812c8117086c064803110e100f60e9903305e6086c8588125008a00f487e815d080a102c87b90f10a564e9a01ec4251b8619046bd4001a06642f4179821b1d6642c40648125008a00c4000808b21fa036c3d8884510d2202c19584010aa202f40138093012200f2045c1d3043610440ae40019d6642c40649033090a000487b84a71af500f60228db11b86186404590f72bfe0fe4287880d0d222074264840d08d643c2015c00121ed000e060803d1a460e5c001803d1a46017c01e80812b4635ea001c03d1c8a3734060808101ce1b6cad1802b000605cc32c84f3013e164c05185271af5028e08786171241000e01e80c1051605ac10f80cf0102568c0a2812701d6036c05e8293004e04d4179814713be000c0b3828317a2143c340810d10920802001c0a32a66000c41541478102036c70880bc805700f404095a3005618046bd402b807a074401584a70ca900ae01e80e71c8a02046e695a3028a049c0e88e152e121214022861902ce10140fd851513be00ac0c98e451a463b1c01880cd082e051cb47402b82861b7436a8421005615520fdc405007a0204ad1814501d603040c981511d8e273c066821d052604d20e8c081007a568c0c7c4a11af5059e8a881671e0105ce32a87e3013e1962073c03d1b9a0304073803d1c8a00f470a80c1051605ac04095a3028a1ce4149813505e60e2c0ec412d8286593a01ec081007a048640d9750807b035c060839f010204fc1cd8e792b46048409383a1116a1864079818f03a204b40ff84a50c8a18042538173080e1454171812d03f608c405d801f27b2047c01e821f0ab61eb497b41ff8182035c040813f073604b4ad18121073e39e445a80f30c9e01a424f853902e6145437581fb825a34d43d7815118f107460c780d7027e0e841cd88b5073e190c32682e3070e07446a38e1883a310a411888f4831f0e6c0c787570eba14120b9d1db02e63c020a3c21b05ba) (q (ReplayFast.packedGroup 6 0x1ac02c9507008e5dac01485fb0c9219349a3924f2c4a0eecb1580970076029a04bcce308ae035425d908d036a3e6a035d5070052165c9278065008e03942b080592c9a58ac9a386e10dda5dac00281cf1a9603a414e40658bf613dc92784f124ca14e45e8864e808f016401485fb2a0e046caed8047008a37bc9278b711a19011e02c85fb023615842af80292a0e19542c380472bbe2024a5580890156308c03283c1265206cc1dc4065ae5601d435a40478bf6016408d95db005213c4023806b00ca28d43998739176a359c51c40658caa161c3df92cb051a0a1458c8a9705220eca023c0590bf619542e2811b0ac2157c014950709e2011c3cb86130a820fe4a1f802c808f576c27887bf01aa029c25d8a35008e023c8cc8b19078206cc0754059805217eca8384f10f7e13bc9558595008a1b6c02c80550abe0eec03280970c71019603282cd012e30da032c09f022a1e6c69f40598bf613c42ca86db255613bc014864924ca37c429c82eb008a00144c382330356262a014c0ef09e217ec07384ef2a0e01642ca844f2bd21764022800518b64e2c07b80292ea21b8437680f300ca0a72079c1150921016607785c509e217ec0738595089e1efc02c852f01d503be2fd9507249e542414a95c90ca24dfa073c2952b92046a066c6030a4102fe15c837d09d659dc0bb84eb2a3502c6096848281034bb4ad180f526fe093404040af80023daa041c0011b2e42c203fc30b0446047201cc077007200940384039807233aa03bc23914ee296c1e68a4c80e32aa43f98aa680b70e2c01e4053804a0ce4013403b804a00e63fb8027806a009c228925b007600e402d8ce3008a171402a80712e9a0dd49d6972b08a205d40af82a3015e01dcb4a892900a501de00c82b52b4605fc0cf8e8e80a7057c0ba80530e7243fc5ff90ad0346577c7a8405380a6431c85095df03463d12038c071006a496c5c740718076016c0138ce300aa150c2e2803508a232fc0a993ad138d00e601c8083041900ee92d8ce300b617140af863f0075016e01c820c8077496c01a802719c617140ba8649039a073c022803b000a00941ba93ad27725d3436a86db00b60cc428c80cd13164ccc11b84ab15a9016e02d81070052076c367898b01ce0284552405b84460774477898b0a3100ee01384512e9a523201cc035007200ec27e4039804a200c013803524b62e3c1af851918d60dd49d68331129a0f1c6774035807200d410687450076076201cc039004e338c228818b0b9500ee40180248073009c67185c524b60094ba6820d00ee0f344018a4a804f496c0138039004a4eb4a30874515822ca41e681628073518401393ad17b5009e92d802700722cc477d8b8f24b600944018b7680730094a308b2d0072200c5934039a7721b543a28aad004a1f545328163017e2c92013c02728c200d43a2802502c6320c1e68254806b0dd41c78034804f51845f28025004e2f2453e8a8c804f0dd4a308be50de60094356876f24b65d34564816314d60cc44a6835f007a07941bd866d0a8a2392012d46124b600ec0128b2f19c617145b484311696009cb5288d711424eb4058803916f900eeba6803b056e00941ba93ad2772338c65782390daa165c92d8b4b165e2df405084c10eee0f2c22e889f1136237c45b92391836539c19f81e50bc62d6c27d89512e662ad459e9427172500ee012925b14b9009601d802519c601c415b93ad00b501c62e280ee80b7009402d8a89004a1ee42da974d0a9629e45548745149e0ae49d794c9150a1e4c30d405bae9a29a2012d3ad00b6338c01d8375047200940a485c5056e2a8463787450a9e2b6a012c23900b6338c01d80251966171415b8aa10a9e33cc3a28070804b053c9dc86d504720dd402d8ce30b2e02841af823b04a600ec19d881103ca095c27d92690ae623f4473822906f62bcc3ea80250fda07ac755405b80762f140b193ad17b2196c3bb93b914fa08e436a82b715422fa43a29733158e221408f403ba75a016c079803b02a60454ba6837503ce29a422596f503ca236c27d931313d6293a01dc0f30b4a054c11d84e500b615bc19d83752772338c6578239008a1b5436d86f10246274c5ec87770076057c86d403b847201fc2b7833b0e561ccc4b28437173612ac01d8ac706622534676815f21c500ee3dc803b0572239c5f48879272e1dfc48a40f382c65d3453c82a10b3a1cb411c405b81e6016c1af974d14f103ce1af974d0a95016e1af974d14d2016cb7a40838246338a038c07116161ff4584407181062c34584880315f21f5457780f3159a119406c94fd0c0a1dec57180710bd60e7c35a822481e72c244018af901e63bec56040f39612200c57c925b01062c343ea8aef1562054c671815f008a048c99940838fee2c22027c5ab07d5006e041807b12b6006c02786ea81d71434016812a809711243df85c30e12547490592fd001a132c23f84f7011203f41ea84ff0492012a073c0e70f5a1ea477240e79dc21eac78640e385925d5a070ce6b1eee061c78c40df959e2c0c0c28cca81b7057cb15808f249a03f40ad40d781ae0e7c4b540d7870e00f206ac1f1019f2a5471040cd95ee0522065c22b03e217d465140a7814e0382064c01b066e103a060c39f255102f6099932c815b2fac6388ca314de33d2051c0550cb101be037831c8133) (ReplayFast.packedGroup 6 0xa6470380e9139609a41be840105be09ec18782a712f64e52035d1e10e72460a02cc48500220094684940517260d8c4d7801d02be5b6403280050246190c2fd8d4719421a8cad9805906e636e202cc011004a26bc00e94052db212140af85fb000a01940918d472b6632842c581cf23322e4c0a681c31a121ecc038961900b208ec037847f06fa029c47f8a0080cb0044012806b1a110166a02953517260dec0374051a62624cc0988030803b004402c8ca1004a26bc00e81230baa3424028829f0bfa0354a028b932c3e053c032837300e201b4037837d163a595467f83e507fe01ac8a8406f99420094684890f10f621f447b883900de06ea036c011004a34244d7801d02460164028829f0bfa50145c9806506e601c4b0f85d500da00c2037c10902162c74198838b2caa0c640fb8cfe80db004401280d51942342427181310806446c4968b1d033a4c5cb2a8cff1c7a505a035c5bd006101965c9814f004a34241b187bf194201fc0328d23204e42942858e8480cb00946848b9306c6016c58e810b207e41dc0c081831d063a5202dc33100b5014600e94050ade004401289af024617540288d0880b3004401289af003a048c2ea8d090bf6330ca0280519726057c007819906e601c200ed405002200944d7811b1a122e4c0288ca1003a2c742018030803b004401289af02363424028808517260afc19884e7002200944d7811b00f2050c09e803105ca16f41b98da100e216cc489801d2235014600880251a122e4c1b189af18de157c2b08131124e49a41148331012901361c3804d02460d5a023c0d7023500463fb802700a21ff416d801105da1fdc0138051067633aa008c0510ffa1fdc0138b1f00223404015c331057e1e741c596f6802301443fe87f7004e0b6c02887fd0fee009c58f804706760e2c0088cc502aa00ac3cf805900ca0abc55586f90476057c0188837121630bcbac86010512065a032c0590716316202cc7f700a2009c3fe838b000a01643608aaa80b30cec02887f7004e057c02381cd039e001401587fd198a05541c587130cba1be411d8d0505422fac01080d5086e081c64a894f032100863cf87290c02132c1e993cd131602ec1f88269046e008418d402b8fee014401387fd198a055419d8713008e00ac65181e3185e057c032800500d62aac1508beb099600c441b809300b202741d5406b87161b02032c7f7004e01443fe80471946078c617872907161c4c355868100ca2aac157824107660a6c1998335061a01a4626823d0145019665184eb04a60a845f584cb0146150c92983e1279a228c09185b301622472008c0510ffa1fdc0138b1f06761aac34080470022019439484490bfa00b4035924d2e1213e40ad80bb068e1334258406b83de11242fe87bf0b86011405380ad259609c454893f52bea142c1058aaa80cb17f41c5924f24961e7c1f780452db209c49ee808f017201ba008c0510ffa1fdc0138b1f01aa004443d88f729fe021c65140118fee009c02887fd163e0e2c008823b17062aaa008c7f7004e014402380d50ade0e2c3dc833b0e261aac34087fd147e28ec4018331010e00f465180cb06ba48dc1f288ff251a23e45f580650e960af415d88c10b8610d421c925300221184b0f87ad11ba0ffc2e091b680cb0c541df4059800a19240494051808e4f2c02380510fee009c3fe8059079a01941c7931d18c901969e1804700a201641e686050bfe1fdc01387fd0d021aac3c840598fee009c3fe880327864ebc1c7944f0bfe11ec574931d1626078c57a4051808e1fdc01387fd27864ebc1c788670bfe4c74a0285e3167e2d740f18b6a808f200c1064041886e13ac37a87b307ca09d445f851e807717ac01cc7930f6601cc3e280be802b4c6c6834007807617ec020800701ce005402380092a0e046c1cd8deb0071011e2fd803b0082039c6f887d10bf6011ca8a800700123a02023c041007617ec08d80e72c9a0e7ca4a82e48083001c00485fb255617148b08e80800f00ec2fd897124b6011c955804d00820e6c0034047807617ec08d804702ae00ec9c58064808f055c2fd925b12e200ec00394d901ce073c0e68539081e03241b383ed00a2030201dc03b06ce00ec4bf803b09e2143201dc55f0bf613c4016803b0f2e4e5c309916107f257246ca80cc807700240ec85190472280c54a8a7d171900e60ec80d10a3208e450182f7093a16ec8fd85c51d0100a626395e4803b06dc690400980b200a42fd95070f7e00e436a86db268e011401d855f008e007446394bd0956023c2238009022a148a023d5df1012011c611401d80721b6c9a385c50daa5ccc06a80590076576c32485610abe0114035801d163101ae2fd802900b200e436d93470b8a011436a973300761924aed9507014e12ec04485610abe01ac33880751ace01b2044c08f146901b601c86db268e01642fd803b2bb619242b0855f00ea08f41e08261005a01b2035c1150d6a4a9c4fe81b30d3e0fcc0044047a9560224055870b0a3500ee02c85fb00721b6c9a380552c9a541cbb580290a7252542789265008a00ec20e895b0d7900ee00280df07360e942ba8d3a8073016401485fb2a0e13c43df80472ed600ec00a92651be214ec29c80650b8a01142c38679050e029c04b806b000a0a3458185250482028401c4097ac5601ae0028c228077)))) (q (q (ReplayFast.packedGroup 6 0x2472001c00d013a17ec3228011003a045409d86af0005007600680110c8a14cc294809d0a1e054469280050c3200742d585a500423f2c0c38eb080431eb403188cd12220024402401d8002361c02485f31fd63acc7e68df50db21eb410f804310e900462fd800b8016057a006c053001a0042009c79902090046ba68efb19c6007402a948d008a048c009856f004a496c013800506ea057c0a885f10022431c0b090ff21c21ce4198825d00ed00766718123002615bc3dd8649004e16b41ba856f02be05442f8817a80330edc014401394fa496c009802714fa007401287f700460064010835f2901006692d815f06ea0062011c025003a009c3fb802306ba00b2011d74d24b224a4011402d94fa0084011ca7d24b612e41ba82228043496c0af95a319c6048c1ba8e1900f9007600e864919c500760128027003a29f4011839f0041008e92d87f716cd008653e801d2e9a0cec0a7815f000a0e6c92c948d00421fdca40402186be39fc6f9401d803a0dd4198803c803b496c53e80090971004e0048b66802305442f88eb4801b1f5c01a40098026003446780090f7a00449e1838f289e1c9c43385d50bfe4c74a02801d18222da45798cb907ca0df408580210da210ac2168bc509ae2a2c1b0930d004621e405280f88043004400688cf00124f0c2ff838f263a007465c944f15e650145b488671822175400986f50f6610ec13a823b10ca2a2c3648854803b5014004838f263a4f0c2ea800d119e219ca2780130022008400e8b3d00722b42010cb110072178a00ec437280a002493b877f27861754a278013001a1bd43d98011008209d408588d702ee2ad2009c00d119e002400893c3275e513c2ff940518f22b9c2ea8b5b0572104a006c011004a4d7c0108011004a28ac5178009005a33f49e193af24ee513c2ea8c9f0efe2c6c15c800d0216004c66085ff0c160adc615847d037e02cc05a84c5154e08ec00e835f0689007643d887911ee218c98b923705fe107c28e401380220094004944f16364ebc64f810b001a0ae493b877f278617540168cfd145628bc0aa84eb003a19bc41988bb0376004c07f81c31856036415b402d92ce0022010c00900220094389896719f900760858155013213ac33781f9106622ec0e081bb100e147c0618637017900361be944f1635002600e80090fe6004401289af005a30ac265800d2a0e170cb8485fd088a012c32795a50395003600880090fe600944d78715003a00b4615800d00e233042f8935f249228743c48b39193d00360088025135e007400487f3005a30ac01085af001a330463a8046801b132ca8385c32e124ed42fe80db001a0564327404780221fcc0128cfd0f1216bc5c88715007f21fc1ae805a805b00845c280210056004401280090fe633f4008802500121fcc2fc80710e2a1e24924935e80430044012801d00121fcc4d78021029a05440a78cc11722170cb84804c8043002400880250e2a1fcc58d8021193e171c49c92e112764c5c2fb801d135e49440e1802d01aa00fc2318cc0807f004401289af157e002438a87f3003a008458d8c9f0b8e24fc41c8383021617dc0e09251038607140e3893b262e00b406a803f008a02cc49c92470f1a1efc023851f08fa1c8c358832100e2495c5c88387009a02046ba81811d2d011e0048011004a138c42c403f9636327c2e3893b262e218c08585f707061e342288a2b145e028c2a193f1100e240428e8cc10e96138c1f184890b864c0c17f908d042a019c2e0402d96364ed42658cc10146150c40340218012004401287f316360e0c3c6801d0e2a26bca838cc102a217c43ef893925c24e6c42c401d8022009400487f300422e440538715135e007403882a1143a33040038c9e803b0dcc00e402186ce00760088025014e1bdc00487f3135e00746608021193e00b42fe80d5097610b49af80090bee1e2c3f987150f6a00440128381249210f44558071127a24ec059827510c633f402d82af16361064944402d8012004401287f30042327c2fb878b014e00746608715280a2e44016814f070249243b58071127a24ec47588590f7e16ec271941119e20f7432d8a670796306c045920521e647bc0f28b1b0b0a0bf2010c011004a00243f980a7003a33044d78007810e001a00ec0090fe61c540088025135e16a40a885f1114a235c40988a9127e12f400e884309d2327c67e80f101aa5cfc1a4401d870251745c8400f86d2011a004c011004a34240048b1d280a2e4c0288322801301640328011004a26bc00e81cd000a50145c9814f00b600ac1c5837319fe01c432e8713001e002401080a7291a02847538eb30e72011475740218b86547422180012c4e36f2007c23b0716004401289af003a053c6848363039a073c00286f5198600fc00780a701da00840c44059802200944d7801d039a073c0028d09280a2e4c0af800919421a8c02c80cf00620bd43948449002200944d785fd0662016c1c582032c420c641b9875b00e258640348b470956029c1348e4080b3004401289af280a057c0048ca10bea0162004c087001101660088025135e00740e7848523323424a028b9306c601940e6800500b20114322919b23d61cd41cd922d04fa0a6202cc011004a26bc00e81cf090a4664684940517260d8c0e68005146628dc02c898700d60dcc1cd83a500e2) (ReplayFast.packedGroup 5 0xf41b99257002100fe00c803f09010126a02801f05da0cec01c4047848a4aa201fc03f0b4a16ac00540438726004a020c15f033100761c78013953a00749e085ff0baa513c98e877d0ef6002411c81d90072004c02085e316762d6466a8b4880830f3401d8c38803b00743bd87950eba1c9c12596a90a7e17fc020808f233259cc03d8ca51609010600e853f0bfe329412587270f2a11da00ec75d0296453a00dc01b111d0056004801c801b003400a4031801a00c201fc00d012100e6006825e806f003401b4035801a4c6a019c00d092500b600688408053003466d4027801a326a012c00d162d008e0068c2680430034683401f801a2e3200bc00d19f100460068aa2801700346344003801a3a02000c00d0016180404e85fb0022000c00b80008007002c30185fb016e00340088005003e1914005809d0b56000c0a880928007003400f809d0016000c00886030b562a546de839b070e06645c7401f8bf650140af4001ac560002008c00d0016000c3018601013a17ec00840178b560232008c00d0012035411c80b7152a013c3b685ab102624c42c78aa52852057c00084b28017003430186010bf6002406a8239197a50140068d070e3a1e045c6803f0029000ead18003001617ec00680090121002e00685330a520274287861900160534000804900223e5c7908fa1006605940b7812f080e02bc7c386451f3600147bb83a501a600847c04011801a002c0a68003002e14cc294809d0bf6143c0088645123a03e40eb819500ad00460a680010092186432c800500224844805920d232200cc0b7812f0db2031c39c91db074a46dc10f890c80231224011921c80170034299809d0bf6004400590f68023003404e85fb003e004400590fc802300342fd8529000602743228011123a440c7e680f903ae140c878401f801a000c00b85290c0202742fd84b709121964002801f01261ce43b3962b01c1007e00186030bf6007605b8019801a32f200bc00d0c0618042fd8c131c723052001c00d0a6614a4300809d0bf6186400194b10ece007400b864502720374002801902a2440c7aa90f71f9a43f48628093006604bc95c820f0442007c8854023a01e465420380c5006605bc09791df074a46f4010c7ad033500660068017000a191400e85fb00061d9c30094b10a6614a404e850f0c3205448818f5521ee43f404990f1080e031c2448018802f003404e8601000652c4299801d009217ec3b3809b0a5217542878619002e12dc0a890b1220643dc7e681c5038e101c01981d721e2140c1db881d1112018421888a50dfa4ada00ec00d0b4a180c0184003801a17ec04e80030016)) (q (ReplayFast.packedGroup 4 0xa5c5f2801510265adc0bc801118521b4408084cb0ae20b2c1bd83d301c61ca401740119062002c1b181510b4600440e1818c802b002c1b189310e821f2c552950d193100460a884e50016168c2b7820d0eea204c45c96b72e3a142461480830a8600da003c00f041a001c00a4003801e5014001400fa7960832006ca950017002c006800f004200440f680248023009c306802300221e5c1be80a9003d004601a80190016167c1f588db262620ec01481c902a200f40de80b3098a0044a0288fd003d003e005894b00510036005802912960e3c010400b804e002c1c2800b047200d400c8027003e0174010878100b600ac1ae803310fd002e012803d006a006401382390072008400680490c020e0c005811b001e073c0e6801102a2005c1128161052a14e4a4a83670035005e0e78005073e0e948c4804723a2097477c400b804e00f401a80190226002c00b84e509d224e4970803e8093008c01c8021004a509c49c92e1006a006400584e5007d00e60138971007100f601a8019004e17bc2f8803d004100d602480210096501401a404b810e009a01ac0350471012601387970c124efa01ec4650045009e02480250716009c010834f072a004c02f807e804f009c02480250056005c3c79405003e0cc41c585f7070200cc3ef8939248e) (q (ReplayFast.packedGroup 3 0xe00188ec800308e400087ff0015000e0fe800a8003000c00680008007007410640018016000c65f80010282001457e8aa506e6501465f800b00822e3a002c00b000632fc2d18001028232741068123008a0214324802d15fa05c4552881312620014005837303e6035c6778773171d000ea028239000232742a4800b171e100c0ec8331057e0d8c2de84e3041a1dd45c28aa50e064f1c88d823b125e24b41bd8853116e2bec283810102060f1417381e5248a098c133941d17ca026c15282ab0b86120c1d9864d1fe1000600586890016001c2d1856f00061e7c007820d0eea00040a882bf066250145c7815f06c6) (ReplayFast.packedGroup 2 0x12001400093af000d000600280030ade002c000850f001a076401d80110086003a006c38d00265d6a002c00d000900460008b48800b00046354003800a0bb400080f9000600448da80d08023000400180430061003e13581e8800f000461c4005800a000407c40058002076400196dd0061)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34635 : (runProg 6 (evenMask 217) (s34635,get4 s34635 0) p34635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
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
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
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
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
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
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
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
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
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
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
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
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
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
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h87 h90 h96 h106 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34635 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3278 64),Z7134,(R u1 Z5 1)⟩,⟨(R Z942 u23 23),Z4666,Z7806,(R Z942 u23 23)⟩,⟨Z1818,Z5720,Z1818,Z1818⟩,⟨Z2432,Z6462,Z2432,Z2432⟩⟩,⟨⟨(R u68 Z172 68),Z3613,Z7262,(R u68 Z172 68)⟩,⟨Z1127,Z5159,Z1127,Z1127⟩,⟨Z1975,Z5797,Z1975,Z1975⟩,⟨Z2613,Z6739,Z2613,Z2613⟩⟩,⟨⟨Z440,Z3805,Z7386,Z440⟩,⟨Z1367,Z5492,Z1367,Z1367⟩,⟨Z2149,Z5868,Z2149,Z2149⟩,⟨(R u53 Z2761 53),Z6865,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u14 Z667 14),Z4392,Z7646,(R u14 Z667 14)⟩,⟨(R u15 Z1569 15),Z5576,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2323,Z6202,Z2323,Z2323⟩,⟨(R u57 Z3000 57),Z6988,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3359,Z7175,(R u65 Z27 65)⟩,⟨(R u4 Z989 4),(R Z4716 u120 120),Z7835,(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),(R Z5743 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u64 Z2462 64),Z6542,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u14 Z248 14),Z3675,Z7295,(R u14 Z248 14)⟩,⟨(R u87 Z1180 87),(R (R Z5187 u120 120) u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2012,(R Z5815 u124 124),Z2012,Z2012⟩,⟨Z2666,Z6761,Z2666,Z2666⟩⟩,⟨⟨Z546,Z3861,Z7431,Z546⟩,⟨Z1392,(R Z5522 u106 106),Z1392,Z1392⟩,⟨Z2216,Z5994,Z2216,Z2216⟩,⟨(R u117 Z2844 117),Z6897,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4502 u124 124),Z7688,(R u15 Z713 15)⟩,⟨(R u96 Z1640 96),(R Z5664 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2353,Z6258,Z2353,Z2353⟩,⟨(R Z3050 u124 124),Z7027,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3493,Z7193,Z88⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4732,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u117 Z1903 117),(R Z5761 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2485,Z6614,Z2485,Z2485⟩⟩,⟨⟨(R u4 Z335 4),Z3722,Z7337,(R u4 Z335 4)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5448,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2044,(R Z5835 u124 124),Z2044,Z2044⟩,⟨(R u53 Z2722 53),Z6784,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3886,Z7457,(R u68 Z586 68)⟩,⟨Z1450,Z5541,Z1450,Z1450⟩,⟨Z2241,Z6058,Z2241,Z2241⟩,⟨(R u57 Z2918 57),Z6917,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4564 u106 106),Z7723,(R u15 Z731 15)⟩,⟨(R u65 Z1700 65),Z5681,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2369,Z6314,Z2369,Z2369⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7056,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3574,Z7234,(R u4 Z155 4)⟩,⟨Z1097,(R Z5128 u106 106),Z1097,Z1097⟩,⟨Z1949,(R (R Z5779 u106 106) u120 120),Z1949,Z1949⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6694,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z373 68),Z3756,Z7359,(R u68 Z373 68)⟩,⟨(R u90 Z1335 90),Z5474,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2083,(R Z5851 u124 124),Z2083,Z2083⟩,⟨(R u117 Z2744 117),Z6834,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4338,Z7481,(R (R Z649 u78 78) u79 79)⟩,⟨Z1509,Z5559,Z1509,Z1509⟩,⟨Z2275,Z6130,Z2275,Z2275⟩,⟨(R u121 Z2940 121),Z6937,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4612 u124 124),Z7756,(R u65 Z851 65)⟩,⟨Z1765,(R (R Z5702 u120 120) u124 124),Z1765,Z1765⟩,⟨(R u15 Z2408 15),Z6378,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3254,Z7078,Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3319,Z7149,(R u1 Z11 1)⟩,⟨Z958,Z4676,Z7815,Z958⟩,⟨(R u4 Z1828 4),Z5724,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2439,Z6478,Z2439,Z2439⟩⟩,⟨⟨(R u65 Z206 65),Z3637,Z7274,(R u65 Z206 65)⟩,⟨(R u87 Z1161 87),(R Z5168 u120 120),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1984,Z5801,Z1984,Z1984⟩,⟨Z2636,Z6744,Z2636,Z2636⟩⟩,⟨⟨Z493,Z3823,Z7392,Z493⟩,⟨Z1373,(R Z5496 u124 124),Z1373,Z1373⟩,⟨Z2159,(R Z5872 u124 124),Z2159,Z2159⟩,⟨(R u117 Z2785 117),Z6874,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u14 Z671 14),Z4403,Z7657,(R u14 Z671 14)⟩,⟨(R u96 Z1583 96),Z5580,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2334,Z6217,Z2334,Z2334⟩,⟨(R u57 Z3010 57),Z6998,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,Z7179,(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R Z4720 u120 120),Z7844,(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),(R Z5749 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u64 Z2466 64),Z6556,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R Z275 u78 78),Z3684,Z7299,(R Z275 u78 78)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5191 u124 124),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2022,(R Z5819 u120 120),Z2022,Z2022⟩,⟨Z2670,Z6768,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z555 4),Z3874,Z7437,(R u4 Z555 4)⟩,⟨(R (R Z1417 u26 26) u32 32),Z5526,(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,⟨Z2222,Z6010,Z2222,Z2222⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6904,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u15 Z717 15),Z4520,Z7700,(R u15 Z717 15)⟩,⟨(R u96 Z1649 96),(R (R Z5668 u106 106) u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u14 Z2357 14),Z6270,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R u64 Z3069 64),Z7034,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3503,Z7197,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5095,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u117 Z1911 117),(R Z5766 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2493,Z6634,Z2493,Z2493⟩⟩,⟨⟨(R u4 Z345 4),Z3727,Z7341,(R u4 Z345 4)⟩,⟨(R u121 Z1276 121),Z5453,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2056,(R Z5839 u120 120),Z2056,Z2056⟩,⟨(R u53 Z2728 53),Z6790,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4156,Z7465,(R u68 Z592 68)⟩,⟨Z1471,(R (R Z5547 u106 106) u120 120),Z1471,Z1471⟩,⟨Z2245,Z6078,Z2245,Z2245⟩,⟨(R u57 Z2927 57),Z6922,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R (R Z4580 u106 106) u124 124),Z7730,(R u15 (R u14 Z762 14) 15)⟩,⟨Z1726,Z5686,Z1726,Z1726⟩,⟨Z2388,Z6330,Z2388,Z2388⟩,⟨(R u64 Z3174 64),Z7062,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3581,Z7241,(R u68 Z160 68)⟩,⟨Z1102,(R Z5135 u124 124),Z1102,Z1102⟩,⟨Z1961,(R (R Z5784 u106 106) u120 120),Z1961,Z1961⟩,⟨Z2576,Z6716,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z389 1),Z3778,Z7366,(R u1 Z389 1)⟩,⟨(R u90 Z1339 90),Z5479,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u57 Z2093 57),Z5856,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2749 117),Z6840,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4354 u120 120),Z7535,(R u14 Z655 14)⟩,⟨(R u96 Z1528 96),(R Z5563 u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6146,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 Z2945 121),Z6941,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z877,(R Z4633 u120 120),Z7761,Z877⟩,⟨Z1788,(R Z5706 u124 124),Z1788,Z1788⟩,⟨Z2413,Z6402,Z2413,Z2413⟩,⟨(R Z3259 u128 128),Z7112,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3333,Z7160,(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R Z4684 u124 124),Z7823,(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),(R Z5729 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2450 u79 79),Z6498,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u65 Z213 65),Z3644,Z7281,(R u65 Z213 65)⟩,⟨(R u87 Z1169 87),Z5172,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2001,Z5805,Z2001,Z2001⟩,⟨Z2645,Z6749,Z2645,Z2645⟩⟩,⟨⟨Z523,Z3833,Z7399,Z523⟩,⟨Z1379,(R Z5500 u124 124),Z1379,Z1379⟩,⟨Z2194,Z5966,Z2194,Z2194⟩,⟨(R u117 Z2789 117),Z6879,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u14 Z677 14),Z4414,Z7669,(R u14 Z677 14)⟩,⟨Z1592,(R Z5584 u124 124),Z1592,Z1592⟩,⟨Z2345,Z6226,Z2345,Z2345⟩,⟨(R u57 Z3014 57),Z7006,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3456,Z7183,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4724 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),(R Z5753 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u64 Z2470 64),Z6581,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R Z280 u78 78),Z3696,Z7303,(R Z280 u78 78)⟩,⟨(R u96 (R u87 Z1213 87) 96),Z5425,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2027,(R Z5824 u120 120),Z2027,Z2027⟩,⟨Z2681,Z6774,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z563 4),Z3878,Z7444,(R u4 Z563 4)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5531,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2228,Z6022,Z2228,Z2228⟩,⟨(R u64 Z2873 64),Z6908,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4540 u120 120),Z7708,(R u15 Z721 15)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5672,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u14 Z2361 14),Z6280,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3076,Z7043,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3530,Z7212,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),Z5101,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1924,(R (R Z5770 u106 106) u120 120),Z1924,Z1924⟩,⟨Z2502,Z6654,Z2502,Z2502⟩⟩,⟨⟨(R u4 Z352 4),Z3733,Z7349,(R u4 Z352 4)⟩,⟨(R u90 Z1320 90),(R Z5461 u124 124),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2067,(R Z5843 u120 120),Z2067,Z2067⟩,⟨(R u53 Z2735 53),Z6809,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R Z4179 u124 124),Z7470,(R u15 (R u14 Z603 14) 15)⟩,⟨Z1476,Z5551,Z1476,Z1476⟩,⟨Z2256,Z6094,Z2256,Z2256⟩,⟨(R u121 Z2931 121),Z6926,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4592,Z7738,(R (R Z806 u78 78) u79 79)⟩,⟨Z1736,Z5691,Z1736,Z1736⟩,⟨(R (R Z2399 u78 78) u106 106),Z6342,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R Z3207 u128 128),Z7066,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3586,Z7248,(R u68 Z164 68)⟩,⟨Z1113,(R Z5148 u106 106),Z1113,Z1113⟩,⟨Z1965,(R Z5788 u106 106),Z1965,Z1965⟩,⟨Z2598,Z6728,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z421 65),Z3784,Z7373,(R u65 Z421 65)⟩,⟨Z1347,(R Z5484 u120 120),Z1347,Z1347⟩,⟨(R u121 Z2121 121),(R Z5860 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2753,Z6845,Z2753,Z2753⟩⟩,⟨⟨(R u14 Z659 14),Z4362,Z7582,(R u14 Z659 14)⟩,⟨Z1535,(R Z5568 u120 120),Z1535,Z1535⟩,⟨Z2299,Z6162,Z2299,Z2299⟩,⟨(R u57 Z2949 57),Z6964,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u90 Z905 90),(R Z4640 u124 124),Z7777,(R u90 Z905 90)⟩,⟨Z1802,(R Z5710 u106 106),Z1802,Z1802⟩,⟨(R u15 Z2417 15),Z6418,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u64 Z3265 64),Z7120,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,Z7165,(R u65 Z23 65)⟩,⟨(R u4 Z982 4),Z4704,Z7828,(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),Z5736,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2454,Z6514,Z2454,Z2454⟩⟩,⟨⟨Z225,Z3651,Z7287,Z225⟩,⟨(R u87 Z1176 87),Z5178,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2007,(R (R Z5811 u120 120) u124 124),Z2007,Z2007⟩,⟨Z2659,Z6756,Z2659,Z2659⟩⟩,⟨⟨(R Z541 u79 79),Z3840,Z7419,(R Z541 u79 79)⟩,⟨Z1388,(R Z5505 u120 120),Z1388,Z1388⟩,⟨Z2210,Z5982,Z2210,Z2210⟩,⟨(R u53 Z2817 53),Z6889,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4476 u106 106),Z7680,(R u15 Z709 15)⟩,⟨(R u96 Z1634 96),(R Z5659 u120 120),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2349,Z6246,Z2349,Z2349⟩,⟨(R u121 Z3038 121),Z7019,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3465,Z7189,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R Z4728 u124 124),Z1023,Z1023⟩,⟨(R u53 Z1887 53),(R (R Z5757 u106 106) u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u64 Z2474 64),Z6594,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u87 Z317 87),Z3713,Z7317,(R u87 Z317 87)⟩,⟨(R u57 Z1248 57),(R Z5444 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2032,(R Z5829 u124 124),Z2032,Z2032⟩,⟨(R Z2715 u120 120),Z6780,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z577 68),Z3882,Z7450,(R u68 Z577 68)⟩,⟨(R u96 (R u90 Z1432 90) 96),Z5537,(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2237,Z6042,Z2237,Z2237⟩,⟨(R u64 Z2879 64),Z6912,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4556 u106 106),Z7715,(R u15 Z725 15)⟩,⟨(R u65 Z1689 65),(R Z5677 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2365,Z6298,Z2365,Z2365⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7049,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3546,Z7223,(R u4 Z147 4)⟩,⟨Z1087,Z5107,Z1087,Z1087⟩,⟨Z1942,(R Z5774 u106 106),Z1942,Z1942⟩,⟨(R Z2506 u128 128),Z6674,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u68 Z366 68),Z3739,Z7355,(R u68 Z366 68)⟩,⟨(R u90 Z1328 90),(R (R Z5469 u106 106) u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2079 u120 120),(R (R Z5847 u120 120) u124 124),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u117 Z2739 117),Z6825,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z645,Z4326,Z7476,Z645⟩,⟨Z1498,(R Z5555 u120 120),Z1498,Z1498⟩,⟨Z2265,Z6114,Z2265,Z2265⟩,⟨(R u121 Z2936 121),Z6933,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z825 1),Z4604,Z7749,(R u1 Z825 1)⟩,⟨Z1761,(R Z5695 u124 124),Z1761,Z1761⟩,⟨Z2403,Z6362,Z2403,Z2403⟩,⟨(R u64 Z3219 64),Z7072,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3593,Z7254,(R u68 Z168 68)⟩,⟨Z1122,(R (R Z5154 u106 106) u124 124),Z1122,Z1122⟩,⟨Z1971,(R Z5793 u124 124),Z1971,Z1971⟩,⟨Z2607,Z6735,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z428 65),Z3791,Z7380,(R u65 Z428 65)⟩,⟨Z1355,Z5488,Z1355,Z1355⟩,⟨(R u121 Z2128 121),(R Z5864 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2757 53),Z6853,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4384 u106 106),Z7613,(R u14 Z663 14)⟩,⟨(R u90 Z1544 90),Z5572,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2319,Z6182,Z2319,Z2319⟩,⟨(R u121 Z2977 121),Z6979,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z926,Z4656,Z7789,Z926⟩,⟨Z1814,(R Z5716 u106 106),Z1814,Z1814⟩,⟨(R u15 Z2421 15),Z6434,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u64 Z3270 64),Z7128,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3281 64),Z7135,(R u1 Z6 1)⟩,⟨(R u87 Z948 87),Z4668,Z7810,(R u87 Z948 87)⟩,⟨(R u4 Z1822 4),(R Z5721 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2433,Z6466,Z2433,Z2433⟩⟩,⟨⟨(R u68 Z173 68),Z3620,Z7263,(R u68 Z173 68)⟩,⟨Z1128,(R Z5161 u120 120),Z1128,Z1128⟩,⟨Z1976,(R Z5798 u120 120),Z1976,Z1976⟩,⟨Z2623,Z6740,Z2623,Z2623⟩⟩,⟨⟨(R u14 Z453 14),Z3806,Z7388,(R u14 Z453 14)⟩,⟨Z1368,Z5493,Z1368,Z1368⟩,⟨Z2151,(R (R Z5869 u120 120) u124 124),Z2151,Z2151⟩,⟨(R u53 Z2762 53),Z6870,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u14 Z668 14),Z4398,Z7649,(R u14 Z668 14)⟩,⟨(R u15 Z1572 15),(R Z5577 u120 120),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2325,Z6206,Z2325,Z2325⟩,⟨(R u57 Z3001 57),Z6989,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3373,Z7176,(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R Z4717 u120 120),Z7837,(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),(R Z5744 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2463,Z6546,Z2463,Z2463⟩⟩,⟨⟨Z251,Z3677,Z7296,Z251⟩,⟨(R u87 Z1181 87),(R Z5188 u120 120),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2016,Z5816,Z2016,Z2016⟩,⟨Z2667,Z6764,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z548 4),Z3866,Z7432,(R u4 Z548 4)⟩,⟨Z1393,Z5523,Z1393,Z1393⟩,⟨Z2217,Z5998,Z2217,Z2217⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6898,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4504 u124 124),Z7692,(R u15 Z714 15)⟩,⟨(R u96 Z1643 96),(R Z5665 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2354,Z6262,Z2354,Z2354⟩,⟨(R u64 Z3058 64),Z7028,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3495,Z7194,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),Z5090,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1905 117),(R Z5762 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2487,Z6618,Z2487,Z2487⟩⟩,⟨⟨(R u4 Z339 4),Z3724,Z7338,(R u4 Z339 4)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5449,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2052,(R Z5836 u124 124),Z2052,Z2052⟩,⟨(R u53 Z2724 53),Z6787,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3891,Z7458,(R u68 Z587 68)⟩,⟨Z1455,(R Z5542 u106 106),Z1455,Z1455⟩,⟨Z2242,Z6066,Z2242,Z2242⟩,⟨(R u57 Z2920 57),Z6919,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z758,(R (R Z4574 u106 106) u120 120),Z7724,Z758⟩,⟨Z1706,(R Z5683 u120 120),Z1706,Z1706⟩,⟨Z2376,Z6318,Z2376,Z2376⟩,⟨Z3158,Z7057,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3575,Z7235,(R u4 Z156 4)⟩,⟨Z1098,Z5129,Z1098,Z1098⟩,⟨Z1950,(R (R Z5780 u106 106) u124 124),Z1950,Z1950⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6702,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z377 68),Z3763,Z7360,(R u68 Z377 68)⟩,⟨(R u90 Z1336 90),Z5475,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u57 Z2086 57),Z5852,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2745 117),Z6835,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z651 u79 79),Z4346,Z7483,(R Z651 u79 79)⟩,⟨(R u14 Z1510 14),Z5560,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6134,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 Z2942 121),Z6938,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z859,Z4613,Z7757,Z859⟩,⟨Z1770,(R Z5703 u120 120),Z1770,Z1770⟩,⟨(R u15 Z2410 15),Z6386,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3256,Z7079,Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3323,Z7154,(R u1 Z15 1)⟩,⟨(R u87 Z961 87),(R Z4679 u120 120),Z7818,(R u87 Z961 87)⟩,⟨(R u4 Z1831 4),Z5726,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2441,Z6482,Z2441,Z2441⟩⟩,⟨⟨(R u65 Z207 65),Z3639,Z7275,(R u65 Z207 65)⟩,⟨(R u87 Z1163 87),(R Z5169 u124 124),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1986,Z5802,Z1986,Z1986⟩,⟨Z2637,Z6745,Z2637,Z2637⟩⟩,⟨⟨(R u15 Z512 15),Z3828,Z7393,(R u15 Z512 15)⟩,⟨Z1374,Z5497,Z1374,Z1374⟩,⟨Z2161,Z5954,Z2161,Z2161⟩,⟨(R u117 Z2786 117),Z6875,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4406 u120 120),Z7661,(R u14 Z672 14)⟩,⟨(R u96 (R u87 Z1584 87) 96),(R (R Z5581 u120 120) u124 124),(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨Z2336,Z6218,Z2336,Z2336⟩,⟨(R u57 Z3011 57),Z7003,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3428,Z7180,(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R Z4721 u124 124),Z7846,(R u68 Z1006 68)⟩,⟨Z1871,(R Z5750 u124 124),Z1871,Z1871⟩,⟨Z2467,Z6562,Z2467,Z2467⟩⟩,⟨⟨(R Z276 u78 78),Z3686,Z7300,(R Z276 u78 78)⟩,⟨(R (R Z1207 u23 23) u32 32),Z5192,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2024,(R Z5820 u124 124),Z2024,Z2024⟩,⟨Z2671,Z6769,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z557 4),Z3875,Z7439,(R u4 Z557 4)⟩,⟨(R Z1418 u26 26),Z5527,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2223,Z6014,Z2223,Z2223⟩,⟨(R u64 Z2867 64),Z6905,(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨(R u15 Z718 15),Z4524,Z7701,(R u15 Z718 15)⟩,⟨(R u96 Z1653 96),(R (R Z5669 u106 106) u124 124),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u14 Z2358 14),Z6274,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨(R u64 Z3070 64),Z7037,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3505,Z7198,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5096,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u117 Z1913 117),(R Z5767 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2495,Z6638,Z2495,Z2495⟩⟩,⟨⟨(R u4 Z346 4),Z3729,Z7343,(R u4 Z346 4)⟩,⟨(R u121 Z1277 121),Z5457,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2058,(R Z5840 u124 124),Z2058,Z2058⟩,⟨(R u53 Z2729 53),Z6791,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z595,Z4171,Z7466,Z595⟩,⟨Z1472,(R (R Z5548 u106 106) u124 124),Z1472,Z1472⟩,⟨Z2246,Z6082,Z2246,Z2246⟩,⟨(R u57 Z2928 57),Z6923,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u14 Z773 14),(R Z4586 u106 106),Z7733,(R u14 Z773 14)⟩,⟨Z1729,Z5688,Z1729,Z1729⟩,⟨(R (R Z2396 u78 78) u106 106),Z6334,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3183,Z7063,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3582,Z7242,(R u68 Z161 68)⟩,⟨Z1105,Z5137,Z1105,Z1105⟩,⟨Z1962,(R (R Z5785 u106 106) u120 120),Z1962,Z1962⟩,⟨Z2581,Z6719,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z398 1),Z3780,Z7367,(R u1 Z398 1)⟩,⟨(R u90 Z1340 90),Z5480,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u57 Z2095 57),(R (R Z5857 u120 120) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2750 117),Z6842,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4355 u120 120),Z7567,(R u14 Z656 14)⟩,⟨(R u96 Z1530 96),Z5564,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2293 u124 124),Z6150,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z2946,Z6942,Z2946,Z2946⟩⟩,⟨⟨(R Z885 u26 26),(R Z4635 u120 120),Z7763,(R Z885 u26 26)⟩,⟨Z1789,Z5707,Z1789,Z1789⟩,⟨(R u15 Z2414 15),Z6406,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3260 u128 128),Z7114,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,Z7161,(R u65 Z20 65)⟩,⟨(R u4 Z976 4),(R Z4696 u120 120),Z7824,(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),Z5730,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2451 u79 79),Z6502,(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R u65 Z214 65),Z3645,Z7283,(R u65 Z214 65)⟩,⟨(R u87 Z1172 87),(R Z5174 u120 120),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2002,(R Z5807 u120 120),Z2002,Z2002⟩,⟨Z2647,Z6751,Z2647,Z2647⟩⟩,⟨⟨Z529,Z3835,Z7407,Z529⟩,⟨Z1385,Z5501,Z1385,Z1385⟩,⟨Z2196,Z5970,Z2196,Z2196⟩,⟨(R u53 Z2807 53),Z6884,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z706 15),Z4418,Z7670,(R u15 Z706 15)⟩,⟨(R u87 Z1594 87),(R Z5585 u124 124),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2346,Z6234,Z2346,Z2346⟩,⟨(R u57 Z3015 57),Z7007,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3462,Z7184,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4725 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1881 53),(R Z5754 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u64 Z2471 64),Z6582,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z281,Z3707,Z7304,Z281⟩,⟨(R u96 (R u87 Z1216 87) 96),(R Z5427 u120 120),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2028,(R Z5825 u124 124),Z2028,Z2028⟩,⟨Z2691,Z6775,Z2691,Z2691⟩⟩,⟨⟨(R u4 Z564 4),Z3879,Z7447,(R u4 Z564 4)⟩,⟨(R u96 Z1425 96),(R Z5532 u106 106),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2233,Z6030,Z2233,Z2233⟩,⟨(R u64 Z2876 64),Z6909,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4542 u124 124),Z7712,(R u15 Z722 15)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5673,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2362,Z6282,Z2362,Z2362⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7044,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3531,Z7217,(R u4 Z144 4)⟩,⟨Z1076,Z5103,Z1076,Z1076⟩,⟨Z1935,(R (R Z5771 u106 106) u124 124),Z1935,Z1935⟩,⟨(R Z2503 u128 128),Z6658,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u4 Z353 4),Z3735,Z7350,(R u4 Z353 4)⟩,⟨(R u90 Z1325 90),Z5462,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2071,(R Z5844 u124 124),Z2071,Z2071⟩,⟨(R u53 Z2736 53),Z6814,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u14 Z609 14),Z4187,Z7471,(R u14 Z609 14)⟩,⟨Z1479,Z5552,Z1479,Z1479⟩,⟨Z2258,Z6102,Z2258,Z2258⟩,⟨(R u121 Z2932 121),Z6927,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4593,Z7739,(R u1 Z814 1)⟩,⟨Z1744,Z5692,Z1744,Z1744⟩,⟨(R (R Z2400 u78 78) u106 106),Z6350,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3208 u128 128),Z7069,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3587,Z7250,(R u68 Z165 68)⟩,⟨Z1114,(R Z5149 u106 106),Z1114,Z1114⟩,⟨Z1966,Z5789,Z1966,Z1966⟩,⟨Z2599,Z6731,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z422 65),Z3786,Z7374,(R u65 Z422 65)⟩,⟨Z1349,(R Z5485 u124 124),Z1349,Z1349⟩,⟨(R u121 Z2123 121),(R Z5861 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2754 53),Z6846,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u14 Z660 14),Z4366,Z7584,(R u14 Z660 14)⟩,⟨(R u96 (R u90 Z1537 90) 96),(R Z5569 u124 124),(R u96 (R u90 Z1537 90) 96),(R u96 (R u90 Z1537 90) 96)⟩,⟨Z2310,Z6170,Z2310,Z2310⟩,⟨(R u57 Z2951 57),Z6973,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u90 Z908 90),Z4644,Z7779,(R u90 Z908 90)⟩,⟨Z1805,(R (R Z5713 u106 106) u120 120),Z1805,Z1805⟩,⟨Z2418,Z6422,Z2418,Z2418⟩,⟨(R u64 Z3266 64),Z7123,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,Z7167,(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R Z4713 u120 120),Z7830,(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),Z5737,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2459,Z6518,Z2459,Z2459⟩⟩,⟨⟨Z228,Z3671,Z7290,Z228⟩,⟨(R u87 Z1177 87),(R Z5179 u120 120),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2008,(R Z5812 u120 120),Z2008,Z2008⟩,⟨Z2660,Z6758,Z2660,Z2660⟩⟩,⟨⟨Z543,Z3841,Z7425,Z543⟩,⟨Z1389,(R Z5506 u124 124),Z1389,Z1389⟩,⟨Z2212,Z5986,Z2212,Z2212⟩,⟨(R u53 Z2818 53),Z6891,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z710 15),Z4480,Z7682,(R u15 Z710 15)⟩,⟨(R u96 Z1635 96),(R Z5660 u124 124),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2350,Z6250,Z2350,Z2350⟩,⟨(R u121 Z3039 121),Z7023,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3467,Z7190,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),Z4729,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1888 53),(R (R Z5758 u106 106) u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2481,Z6602,Z2481,Z2481⟩⟩,⟨⟨(R u87 Z323 87),Z3718,Z7323,(R u87 Z323 87)⟩,⟨(R u57 Z1253 57),Z5445,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2033,(R (R Z5832 u120 120) u124 124),Z2033,Z2033⟩,⟨(R Z2716 u124 124),Z6781,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z580 68),Z3883,Z7451,(R u68 Z580 68)⟩,⟨Z1447,(R Z5538 u120 120),Z1447,Z1447⟩,⟨Z2238,Z6046,Z2238,Z2238⟩,⟨Z2882,Z6913,Z2882,Z2882⟩⟩,⟨⟨(R u15 Z728 15),(R Z4558 u106 106),Z7716,(R u15 Z728 15)⟩,⟨(R u65 Z1692 65),Z5678,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u14 Z2366 14),Z6302,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7050,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3547,Z7224,(R u4 Z152 4)⟩,⟨Z1088,(R Z5111 u120 120),Z1088,Z1088⟩,⟨Z1945,(R (R Z5775 u106 106) u120 120),Z1945,Z1945⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6678,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z367 68),Z3741,Z7356,(R u68 Z367 68)⟩,⟨(R u90 Z1330 90),(R (R Z5470 u106 106) u124 124),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2080 u120 120),(R Z5848 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u117 Z2740 117),Z6827,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4330 u106 106),Z7477,(R (R Z646 u78 78) u79 79)⟩,⟨Z1499,(R Z5556 u124 124),Z1499,Z1499⟩,⟨Z2267,Z6118,Z2267,Z2267⟩,⟨(R u121 Z2937 121),Z6934,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4608 u120 120),Z7750,(R u65 Z840 65)⟩,⟨(R Z1762 u106 106),Z5697,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2404,Z6366,Z2404,Z2404⟩,⟨(R u64 Z3220 64),Z7073,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3594,Z7259,(R u68 Z169 68)⟩,⟨Z1123,(R Z5156 u106 106),Z1123,Z1123⟩,⟨Z1972,Z5794,Z1972,Z1972⟩,⟨Z2608,Z6736,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z430 65),Z3799,Z7383,(R u65 Z430 65)⟩,⟨Z1358,Z5489,Z1358,Z1358⟩,⟨Z2140,(R Z5865 u120 120),Z2140,Z2140⟩,⟨(R u53 Z2758 53),Z6858,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u14 Z664 14),Z4386,Z7639,(R u14 Z664 14)⟩,⟨Z1553,(R Z5573 u120 120),Z1553,Z1553⟩,⟨Z2320,Z6186,Z2320,Z2320⟩,⟨(R u121 (R u90 Z2979 90) 121),Z6980,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R Z938 u23 23),(R Z4657 u120 120),Z7791,(R Z938 u23 23)⟩,⟨Z1815,Z5717,Z1815,Z1815⟩,⟨Z2428,Z6442,Z2428,Z2428⟩,⟨(R u64 Z3272 64),Z7131,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 (R Z3290 u32 32) 64),Z7141,(R u1 Z7 1)⟩,⟨(R u87 Z954 87),Z4672,Z7812,(R u87 Z954 87)⟩,⟨(R u4 Z1825 4),(R Z5722 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2435,Z6470,Z2435,Z2435⟩⟩,⟨⟨(R u68 Z174 68),Z3632,Z7269,(R u68 Z174 68)⟩,⟨(R u87 Z1158 87),(R Z5162 u124 124),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1977,(R Z5799 u124 124),Z1977,Z1977⟩,⟨Z2634,Z6742,Z2634,Z2634⟩⟩,⟨⟨(R u90 Z469 90),Z3808,Z7389,(R u90 Z469 90)⟩,⟨Z1370,Z5494,Z1370,Z1370⟩,⟨Z2154,(R (R Z5870 u120 120) u124 124),Z2154,Z2154⟩,⟨(R u53 Z2763 53),Z6871,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u14 Z669 14),Z4401,Z7650,(R u14 Z669 14)⟩,⟨(R u96 Z1580 96),(R Z5578 u124 124),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2328,Z6210,Z2328,Z2328⟩,⟨(R u57 Z3002 57),Z6992,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3422,Z7177,(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R Z4718 u120 120),Z7838,(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),(R (R Z5747 u120 120) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u64 Z2464 64),Z6550,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z264,Z3682,Z7297,Z264⟩,⟨Z1182,(R Z5189 u120 120),Z1182,Z1182⟩,⟨Z2018,Z5817,Z2018,Z2018⟩,⟨Z2668,Z6766,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z551 4),Z3868,Z7434,(R u4 Z551 4)⟩,⟨Z1394,Z5524,Z1394,Z1394⟩,⟨Z2220,Z6002,Z2220,Z2220⟩,⟨(R u117 Z2846 117),Z6901,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u15 Z715 15),Z4508,Z7693,(R u15 Z715 15)⟩,⟨(R u96 Z1644 96),(R Z5666 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u14 Z2355 14),Z6266,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u64 Z3064 64),Z7031,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3498,Z7195,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5092 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1907 117),(R (R Z5764 u106 106) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2489,Z6622,Z2489,Z2489⟩⟩,⟨⟨(R u4 Z340 4),Z3725,Z7339,(R u4 Z340 4)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5450 u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2053,Z5837,Z2053,Z2053⟩,⟨(R u53 Z2725 53),Z6788,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4131,Z7459,(R u68 Z589 68)⟩,⟨Z1469,(R Z5544 u106 106),Z1469,Z1469⟩,⟨Z2243,Z6070,Z2243,Z2243⟩,⟨(R u57 Z2922 57),Z6920,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R (R Z4576 u106 106) u120 120),Z7725,(R u15 (R u14 Z759 14) 15)⟩,⟨Z1712,(R Z5684 u124 124),Z1712,Z1712⟩,⟨Z2377,Z6322,Z2377,Z2377⟩,⟨(R u64 Z3170 64),Z7058,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3577,Z7236,(R u4 Z157 4)⟩,⟨Z1100,Z5130,Z1100,Z1100⟩,⟨Z1954,(R Z5781 u106 106),Z1954,Z1954⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6713,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z378 68),Z3775,Z7364,(R u68 Z378 68)⟩,⟨(R u90 Z1337 90),(R Z5477 u120 120),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u57 Z2089 57),(R Z5854 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2747 117),Z6837,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u14 Z653 14),Z4350,Z7486,(R u14 Z653 14)⟩,⟨(R u14 Z1520 14),Z5561,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R Z2290 u106 106),Z6138,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2943 121),Z6939,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z864,Z4616,Z7759,Z864⟩,⟨Z1782,(R Z5704 u120 120),Z1782,Z1782⟩,⟨(R u15 Z2411 15),Z6390,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3257,Z7080,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3325,Z7155,(R u1 Z16 1)⟩,⟨Z967,(R Z4680 u120 120),Z7819,Z967⟩,⟨(R u4 Z1833 4),Z5727,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2444,Z6486,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z208 65),Z3641,Z7279,(R u65 Z208 65)⟩,⟨(R u87 Z1165 87),Z5170,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1995,(R Z5803 u120 120),Z1995,Z1995⟩,⟨Z2639,Z6746,Z2639,Z2639⟩⟩,⟨⟨Z517,Z3829,Z7395,Z517⟩,⟨Z1375,Z5498,Z1375,Z1375⟩,⟨Z2162,Z5958,Z2162,Z2162⟩,⟨(R u117 Z2787 117),Z6876,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u14 Z675 14),(R Z4408 u120 120),Z7663,(R u14 Z675 14)⟩,⟨(R u96 Z1586 96),(R Z5582 u120 120),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2342,Z6222,Z2342,Z2342⟩,⟨(R u57 Z3012 57),Z7004,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3430,Z7181,(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R Z4722 u124 124),Z7849,(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),(R Z5751 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u64 Z2468 64),Z6570,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨Z277,Z3689,Z7301,Z277⟩,⟨(R Z1208 u32 32),Z5419,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2025,Z5821,Z2025,Z2025⟩,⟨Z2677,Z6770,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z560 4),Z3876,Z7440,(R u4 Z560 4)⟩,⟨(R Z1419 u32 32),(R Z5528 u120 120),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2224,Z6016,Z2224,Z2224⟩,⟨(R u64 Z2868 64),Z6906,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4528,Z7703,(R u15 Z719 15)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5670 u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2359,Z6277,Z2359,Z2359⟩,⟨(R u64 Z3071 64),Z7038,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3527,Z7199,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5098 u120 120),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u117 Z1914 117),(R Z5768 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2498,Z6642,Z2498,Z2498⟩⟩,⟨⟨(R u4 Z347 4),Z3730,Z7344,(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),Z5458,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2061,Z5841,Z2061,Z2061⟩,⟨(R u53 Z2731 53),Z6798,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z599,(R Z4175 u120 120),Z7468,Z599⟩,⟨Z1473,(R Z5549 u106 106),Z1473,Z1473⟩,⟨Z2248,Z6086,Z2248,Z2248⟩,⟨(R u57 Z2929 57),Z6924,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4588 u106 106),Z7736,(R u96 Z803 96)⟩,⟨Z1734,(R Z5689 u120 120),Z1734,Z1734⟩,⟨(R (R Z2397 u78 78) u106 106),Z6336,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3205 u128 128),Z7064,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3583,Z7244,(R u68 Z162 68)⟩,⟨Z1108,Z5139,Z1108,Z1108⟩,⟨Z1963,(R (R Z5786 u106 106) u124 124),Z1963,Z1963⟩,⟨Z2582,Z6725,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z415 65),Z3782,Z7368,(R u65 Z415 65)⟩,⟨Z1341,Z5481,Z1341,Z1341⟩,⟨(R u57 Z2100 57),(R Z5858 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2751 117),Z6843,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4356 u120 120),Z7576,(R u14 Z657 14)⟩,⟨(R u90 Z1531 90),Z5565,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6154,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z2947 57),Z6943,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z888 u26 26),(R Z4636 u120 120),Z7764,(R Z888 u26 26)⟩,⟨Z1793,(R Z5708 u106 106),Z1793,Z1793⟩,⟨Z2415,Z6410,Z2415,Z2415⟩,⟨(R Z3261 u128 128),Z7116,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,Z7163,(R u65 Z21 65)⟩,⟨(R u4 Z978 4),(R Z4698 u124 124),Z7825,(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),Z5731,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2452 u79 79),Z6506,(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u65 Z218 65),Z3647,Z7284,(R u65 Z218 65)⟩,⟨(R u87 Z1174 87),(R Z5175 u124 124),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2003,(R Z5808 u124 124),Z2003,Z2003⟩,⟨Z2648,Z6754,Z2648,Z2648⟩⟩,⟨⟨Z535,Z3837,Z7411,Z535⟩,⟨Z1386,(R (R Z5503 u120 120) u124 124),Z1386,Z1386⟩,⟨Z2198,Z5974,Z2198,Z2198⟩,⟨(R u53 Z2808 53),Z6885,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z707 15),Z4472,Z7674,(R u15 Z707 15)⟩,⟨(R u87 Z1597 87),Z5586,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2347,Z6238,Z2347,Z2347⟩,⟨(R u121 Z3036 121),Z7014,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3463,Z7185,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4726 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1883 53),(R Z5755 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2472,Z6585,Z2472,Z2472⟩⟩,⟨⟨(R u15 Z290 15),Z3708,Z7305,(R u15 Z290 15)⟩,⟨(R u96 Z1222 96),(R Z5428 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2029,Z5826,Z2029,Z2029⟩,⟨(R (R Z2713 u120 120) u124 124),Z6776,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z566 4),Z3880,Z7448,(R u4 Z566 4)⟩,⟨(R u96 Z1426 96),Z5533,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2234,Z6034,Z2234,Z2234⟩,⟨(R u64 Z2877 64),Z6910,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u15 Z723 15),Z4552,Z7713,(R u15 Z723 15)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5675,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u14 Z2363 14),Z6286,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7047,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3533,Z7221,(R u4 Z145 4)⟩,⟨Z1077,(R Z5105 u106 106),Z1077,Z1077⟩,⟨Z1937,(R Z5772 u106 106),Z1937,Z1937⟩,⟨(R Z2504 u128 128),Z6662,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u68 Z361 68),Z3737,Z7353,(R u68 Z361 68)⟩,⟨(R u90 Z1326 90),Z5463,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2077 u120 120),Z5845,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u117 Z2737 117),Z6821,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u15 Z615 15),Z4314,Z7474,(R u15 Z615 15)⟩,⟨Z1495,Z5553,Z1495,Z1495⟩,⟨Z2263,Z6106,Z2263,Z2263⟩,⟨(R u121 Z2933 121),Z6928,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4596,Z7744,(R u1 Z817 1)⟩,⟨Z1750,Z5693,Z1750,Z1750⟩,⟨Z2401,Z6354,Z2401,Z2401⟩,⟨Z3209,Z7070,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3589,Z7252,(R u68 Z166 68)⟩,⟨Z1116,(R Z5150 u106 106),Z1116,Z1116⟩,⟨Z1968,Z5790,Z1968,Z1968⟩,⟨Z2600,Z6732,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z424 65),Z3787,Z7378,(R u65 Z424 65)⟩,⟨Z1351,Z5486,Z1351,Z1351⟩,⟨(R u121 Z2125 121),Z5862,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2755 53),Z6851,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u14 Z661 14),Z4378,Z7586,(R u14 Z661 14)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z5570,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2316,Z6174,Z2316,Z2316⟩,⟨(R u57 Z2952 57),Z6976,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z913,Z4648,Z7784,Z913⟩,⟨Z1808,(R (R Z5714 u106 106) u124 124),Z1808,Z1808⟩,⟨(R u15 Z2419 15),Z6426,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u64 Z3267 64),Z7124,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3355,Z7168,(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R Z4714 u120 120),Z7833,(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),(R Z5739 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u64 Z2460 64),Z6526,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u14 Z242 14),Z3672,Z7293,(R u14 Z242 14)⟩,⟨(R u87 Z1178 87),(R Z5180 u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2009,(R Z5813 u120 120),Z2009,Z2009⟩,⟨Z2661,Z6759,Z2661,Z2661⟩⟩,⟨⟨(R Z544 u79 79),Z3854,Z7428,(R Z544 u79 79)⟩,⟨Z1390,(R Z5507 u124 124),Z1390,Z1390⟩,⟨Z2214,Z5989,Z2214,Z2214⟩,⟨(R u53 Z2820 53),Z6892,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z711 15),Z4484,Z7683,(R u15 Z711 15)⟩,⟨(R u96 Z1637 96),Z5662,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2351,Z6253,Z2351,Z2351⟩,⟨(R u121 Z3040 121),Z7024,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3488,Z7191,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1041 53),Z4730,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1891 53),(R Z5759 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2482,Z6606,Z2482,Z2482⟩⟩,⟨⟨(R Z329 u79 79),Z3719,Z7328,(R Z329 u79 79)⟩,⟨(R u57 Z1254 57),Z5446,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2040,(R Z5833 u120 120),Z2040,Z2040⟩,⟨(R (R Z2717 u120 120) u124 124),Z6782,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z581 68),Z3884,Z7455,(R u68 Z581 68)⟩,⟨Z1448,(R Z5539 u124 124),Z1448,Z1448⟩,⟨Z2239,Z6050,Z2239,Z2239⟩,⟨(R u57 Z2916 57),Z6914,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4560 u106 106),Z7719,(R u15 Z729 15)⟩,⟨(R u65 Z1694 65),Z5679,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u14 Z2367 14),Z6306,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7053,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3548,Z7229,(R u4 Z153 4)⟩,⟨Z1090,(R Z5112 u124 124),Z1090,Z1090⟩,⟨Z1946,(R (R Z5776 u106 106) u124 124),Z1946,Z1946⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6682,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),Z3746,Z7357,(R u68 Z371 68)⟩,⟨(R u90 Z1331 90),(R Z5471 u106 106),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2081 u120 120),(R Z5849 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u117 Z2741 117),Z6829,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4334,Z7479,(R (R Z647 u78 78) u79 79)⟩,⟨Z1500,Z5557,Z1500,Z1500⟩,⟨Z2268,Z6122,Z2268,Z2268⟩,⟨(R u121 Z2938 121),Z6935,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4609 u124 124),Z7751,(R u65 Z845 65)⟩,⟨(R Z1763 u106 106),(R Z5698 u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u15 Z2405 15),Z6370,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u64 Z3221 64),Z7076,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3595,Z7260,(R u68 Z170 68)⟩,⟨Z1124,Z5157,Z1124,Z1124⟩,⟨Z1973,Z5795,Z1973,Z1973⟩,⟨Z2610,Z6737,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z431 65),Z3801,Z7384,(R u65 Z431 65)⟩,⟨Z1363,(R Z5490 u120 120),Z1363,Z1363⟩,⟨Z2145,(R Z5866 u124 124),Z2145,Z2145⟩,⟨(R u53 Z2759 53),Z6859,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u14 Z665 14),Z4388,Z7641,(R u14 Z665 14)⟩,⟨(R u15 Z1565 15),(R Z5574 u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2321,Z6190,Z2321,Z2321⟩,⟨(R u121 (R u90 Z2981 90) 121),Z6985,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R Z940 u23 23),(R Z4659 u120 120),Z7803,(R Z940 u23 23)⟩,⟨Z1816,Z5718,Z1816,Z1816⟩,⟨Z2429,Z6450,Z2429,Z2429⟩,⟨(R u64 Z3275 64),Z7132,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3317,Z7148,(R u1 Z8 1)⟩,⟨(R u87 Z956 87),Z4674,Z7813,(R u87 Z956 87)⟩,⟨(R u4 Z1827 4),Z5723,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2438,Z6474,Z2438,Z2438⟩⟩,⟨⟨(R u65 Z202 65),Z3633,Z7273,(R u65 Z202 65)⟩,⟨(R u87 Z1160 87),Z5166,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1982,Z5800,Z1982,Z1982⟩,⟨Z2635,Z6743,Z2635,Z2635⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3809,Z7390,(R (R Z488 u78 78) u106 106)⟩,⟨Z1372,(R Z5495 u120 120),Z1372,Z1372⟩,⟨Z2157,(R Z5871 u120 120),Z2157,Z2157⟩,⟨(R u117 Z2784 117),Z6872,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u14 Z670 14),Z4402,Z7656,(R u14 Z670 14)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z5579,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2330,Z6214,Z2330,Z2330⟩,⟨(R u57 Z3003 57),Z6997,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3424,Z7178,(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R Z4719 u120 120),Z7840,(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),(R Z5748 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2465,Z6554,Z2465,Z2465⟩⟩,⟨⟨Z270,Z3683,Z7298,Z270⟩,⟨Z1198,(R Z5190 u124 124),Z1198,Z1198⟩,⟨Z2021,Z5818,Z2021,Z2021⟩,⟨Z2669,Z6767,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z554 4),Z3873,Z7435,(R u4 Z554 4)⟩,⟨(R (R Z1415 u26 26) u32 32),Z5525,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2221,Z6006,Z2221,Z2221⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6902,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u15 Z716 15),Z4512,Z7695,(R u15 Z716 15)⟩,⟨(R u96 Z1646 96),(R Z5667 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2356,Z6269,Z2356,Z2356⟩,⟨Z3068,Z7032,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3500,Z7196,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),Z5094,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1909 117),(R (R Z5765 u106 106) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2491,Z6630,Z2491,Z2491⟩⟩,⟨⟨(R u4 Z341 4),Z3726,Z7340,(R u4 Z341 4)⟩,⟨(R u121 Z1274 121),(R Z5451 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2055,Z5838,Z2055,Z2055⟩,⟨(R u53 Z2726 53),Z6789,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4148,Z7464,(R u68 Z590 68)⟩,⟨Z1470,(R Z5546 u106 106),Z1470,Z1470⟩,⟨Z2244,Z6074,Z2244,Z2244⟩,⟨(R u57 Z2926 57),Z6921,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R (R Z4578 u106 106) u124 124),Z7728,(R u15 (R u14 Z760 14) 15)⟩,⟨Z1718,Z5685,Z1718,Z1718⟩,⟨Z2382,Z6326,Z2382,Z2382⟩,⟨(R u64 Z3171 64),Z7059,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3578,Z7238,(R u4 Z158 4)⟩,⟨Z1101,(R Z5134 u120 120),Z1101,Z1101⟩,⟨Z1959,(R (R (R Z5783 u106 106) u120 120) u124 124),Z1959,Z1959⟩,⟨Z2560,Z6715,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z379 68),Z3776,Z7365,(R u68 Z379 68)⟩,⟨(R u90 Z1338 90),(R Z5478 u124 124),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u57 Z2091 57),Z5855,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2748 117),Z6839,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4353 u120 120),Z7523,(R u14 Z654 14)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R Z5562 u120 120),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6142,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 Z2944 121),Z6940,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z871,Z4620,Z7760,Z871⟩,⟨Z1787,(R Z5705 u124 124),Z1787,Z1787⟩,⟨Z2412,Z6394,Z2412,Z2412⟩,⟨(R Z3258 u128 128),Z7103,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3331,Z7159,(R u1 Z17 1)⟩,⟨Z970,(R Z4682 u124 124),Z7821,Z970⟩,⟨(R u4 Z1834 4),(R Z5728 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2449 u79 79),Z6494,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u65 Z212 65),Z3642,Z7280,(R u65 Z212 65)⟩,⟨(R u87 Z1167 87),Z5171,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1998,(R Z5804 u124 124),Z1998,Z1998⟩,⟨Z2644,Z6748,Z2644,Z2644⟩⟩,⟨⟨Z522,Z3830,Z7398,Z522⟩,⟨Z1377,(R Z5499 u120 120),Z1377,Z1377⟩,⟨Z2189,Z5962,Z2189,Z2189⟩,⟨(R u117 Z2788 117),Z6878,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u14 Z676 14),(R Z4410 u124 124),Z7665,(R u14 Z676 14)⟩,⟨(R u96 (R u87 Z1588 87) 96),(R Z5583 u120 120),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2344,Z6224,Z2344,Z2344⟩,⟨(R u57 Z3013 57),Z7005,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3451,Z7182,(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R Z4723 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1877 53),Z5752,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2469,Z6578,Z2469,Z2469⟩⟩,⟨⟨(R Z279 u78 78),Z3691,Z7302,(R Z279 u78 78)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z5424,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2026,Z5822,Z2026,Z2026⟩,⟨Z2680,Z6773,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z561 4),Z3877,Z7441,(R u4 Z561 4)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5529 u124 124),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2225,Z6018,Z2225,Z2225⟩,⟨Z2869,Z6907,Z2869,Z2869⟩⟩,⟨⟨(R u15 Z720 15),(R Z4538 u120 120),Z7707,(R u15 Z720 15)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5671 u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2360,Z6278,Z2360,Z2360⟩,⟨Z3072,Z7042,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3528,Z7200,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5099 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1917 117),(R Z5769 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2501 u128 128),Z6646,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),Z3732,Z7348,(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),(R Z5460 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2065,Z5842,Z2065,Z2065⟩,⟨(R u53 Z2732 53),Z6802,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4178 u124 124),Z7469,(R u15 (R u14 Z602 14) 15)⟩,⟨Z1475,(R Z5550 u106 106),Z1475,Z1475⟩,⟨Z2254,Z6090,Z2254,Z2254⟩,⟨(R u121 Z2930 121),Z6925,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4589,Z7737,(R u96 Z804 96)⟩,⟨Z1735,(R Z5690 u124 124),Z1735,Z1735⟩,⟨(R Z2398 u78 78),Z6338,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R Z3206 u128 128),Z7065,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3585,Z7245,(R u68 Z163 68)⟩,⟨Z1110,Z5142,Z1110,Z1110⟩,⟨Z1964,(R (R Z5787 u106 106) u124 124),Z1964,Z1964⟩,⟨Z2585,Z6727,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z418 65),Z3783,Z7372,(R u65 Z418 65)⟩,⟨Z1346,Z5482,Z1346,Z1346⟩,⟨(R u57 Z2102 57),(R Z5859 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2752 117),Z6844,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4358 u124 124),Z7578,(R u14 Z658 14)⟩,⟨(R u90 Z1533 90),Z5567,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2295,Z6158,Z2295,Z2295⟩,⟨(R u57 Z2948 57),Z6944,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u90 Z901 90),(R Z4638 u124 124),Z7773,(R u90 Z901 90)⟩,⟨Z1796,(R Z5709 u106 106),Z1796,Z1796⟩,⟨(R u15 Z2416 15),Z6414,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3263,Z7118,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,Z7164,(R u65 Z22 65)⟩,⟨(R u4 Z980 4),(R Z4700 u124 124),Z7827,(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),(R Z5735 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2453 u79 79),Z6510,(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u65 Z219 65),Z3649,Z7285,(R u65 Z219 65)⟩,⟨(R u87 Z1175 87),Z5177,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2004,Z5809,Z2004,Z2004⟩,⟨Z2649,Z6755,Z2649,Z2649⟩⟩,⟨⟨(R Z540 u79 79),Z3839,Z7414,(R Z540 u79 79)⟩,⟨Z1387,(R Z5504 u120 120),Z1387,Z1387⟩,⟨Z2207,Z5978,Z2207,Z2207⟩,⟨(R u53 Z2809 53),Z6886,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4474 u106 106),Z7675,(R u15 Z708 15)⟩,⟨(R u96 Z1633 96),(R Z5653 u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2348,Z6242,Z2348,Z2348⟩,⟨(R u121 Z3037 121),Z7018,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3464,Z7186,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4727 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1885 53),(R Z5756 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u64 Z2473 64),Z6590,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u87 Z310 87),Z3710,Z7316,(R u87 Z310 87)⟩,⟨Z1235,Z5429,Z1235,Z1235⟩,⟨Z2030,Z5827,Z2030,Z2030⟩,⟨(R (R Z2714 u120 120) u124 124),Z6777,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z574 68),Z3881,Z7449,(R u68 Z574 68)⟩,⟨(R u96 (R u90 Z1431 90) 96),Z5535,(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2236,Z6038,Z2236,Z2236⟩,⟨Z2878,Z6911,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z724 15),(R Z4554 u106 106),Z7714,(R u15 Z724 15)⟩,⟨(R u1 Z1663 1),(R Z5676 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u14 Z2364 14),Z6294,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7048,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3534,Z7222,(R u4 Z146 4)⟩,⟨Z1082,Z5106,Z1082,Z1082⟩,⟨Z1939,(R Z5773 u106 106),Z1939,Z1939⟩,⟨(R Z2505 u128 128),Z6666,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u68 Z365 68),Z3738,Z7354,(R u68 Z365 68)⟩,⟨(R u90 Z1327 90),(R Z5466 u106 106),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2078,Z5846,Z2078,Z2078⟩,⟨(R u117 Z2738 117),Z6823,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z644,Z4322,Z7475,Z644⟩,⟨Z1497,Z5554,Z1497,Z1497⟩,⟨Z2264,Z6110,Z2264,Z2264⟩,⟨(R u121 Z2934 121),Z6929,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4600,Z7745,(R u1 Z819 1)⟩,⟨(R Z1760 u106 106),(R Z5694 u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2402,Z6358,Z2402,Z2402⟩,⟨Z3211,Z7071,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3591,Z7253,(R u68 Z167 68)⟩,⟨Z1119,(R (R Z5153 u106 106) u120 120),Z1119,Z1119⟩,⟨Z1970,(R Z5792 u120 120),Z1970,Z1970⟩,⟨Z2605,Z6733,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z427 65),Z3789,Z7379,(R u65 Z427 65)⟩,⟨Z1352,Z5487,Z1352,Z1352⟩,⟨(R u121 Z2126 121),(R (R Z5863 u120 120) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2756 53),Z6852,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u14 Z662 14),(R Z4382 u106 106),Z7588,(R u14 Z662 14)⟩,⟨(R u96 Z1541 96),Z5571,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2318,Z6178,Z2318,Z2318⟩,⟨(R u57 Z2954 57),Z6978,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z917,Z4652,Z7788,Z917⟩,⟨Z1813,(R Z5715 u106 106),Z1813,Z1813⟩,⟨(R u15 Z2420 15),Z6430,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u64 Z3269 64),Z7126,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3357,Z7173,(R u65 Z26 65)⟩,⟨(R u4 Z987 4),(R Z4715 u120 120),Z7834,(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),(R Z5740 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2461,Z6538,Z2461,Z2461⟩⟩,⟨⟨(R u14 Z243 14),Z3674,Z7294,(R u14 Z243 14)⟩,⟨(R u87 Z1179 87),Z5182,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2010,(R Z5814 u124 124),Z2010,Z2010⟩,⟨Z2665,Z6760,Z2665,Z2665⟩⟩,⟨⟨(R Z545 u79 79),Z3859,Z7430,(R Z545 u79 79)⟩,⟨Z1391,Z5508,Z1391,Z1391⟩,⟨Z2215,Z5990,Z2215,Z2215⟩,⟨(R u117 Z2843 117),Z6895,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4500 u120 120),Z7685,(R u15 Z712 15)⟩,⟨(R u96 Z1638 96),(R Z5663 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u14 Z2352 14),Z6254,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u121 Z3041 121),Z7025,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3489,Z7192,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1043 53),Z4731,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1900 117),(R Z5760 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2484,Z6610,Z2484,Z2484⟩⟩,⟨⟨Z334,Z3721,Z7329,Z334⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5447,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2042,(R Z5834 u120 120),Z2042,Z2042⟩,⟨(R (R Z2718 u120 120) u124 124),Z6783,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z583 68),Z3885,Z7456,(R u68 Z583 68)⟩,⟨Z1449,Z5540,Z1449,Z1449⟩,⟨Z2240,Z6054,Z2240,Z2240⟩,⟨(R u57 Z2917 57),Z6915,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4562 u106 106),Z7720,(R u15 Z730 15)⟩,⟨(R u65 Z1698 65),Z5680,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u14 Z2368 14),Z6310,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7055,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3550,Z7232,(R u4 Z154 4)⟩,⟨Z1093,Z5114,Z1093,Z1093⟩,⟨Z1948,(R Z5777 u106 106),Z1948,Z1948⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6690,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z372 68),Z3749,Z7358,(R u68 Z372 68)⟩,⟨(R u90 Z1333 90),Z5473,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2082 u120 120),(R Z5850 u124 124),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u117 Z2742 117),Z6830,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4336,Z7480,(R (R Z648 u78 78) u79 79)⟩,⟨(R u14 Z1508 14),Z5558,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2273,Z6126,Z2273,Z2273⟩,⟨(R u121 Z2939 121),Z6936,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4610 u124 124),Z7755,(R u65 Z849 65)⟩,⟨(R Z1764 u106 106),(R Z5699 u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2406,Z6374,Z2406,Z2406⟩,⟨Z3237,Z7077,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3596,Z7261,(R u68 Z171 68)⟩,⟨Z1126,Z5158,Z1126,Z1126⟩,⟨Z1974,Z5796,Z1974,Z1974⟩,⟨Z2611,Z6738,Z2611,Z2611⟩⟩,⟨⟨Z436,Z3803,Z7385,Z436⟩,⟨Z1364,(R Z5491 u124 124),Z1364,Z1364⟩,⟨Z2147,(R Z5867 u124 124),Z2147,Z2147⟩,⟨(R u53 Z2760 53),Z6860,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u14 Z666 14),Z4390,Z7644,(R u14 Z666 14)⟩,⟨Z1566,Z5575,Z1566,Z1566⟩,⟨Z2322,Z6194,Z2322,Z2322⟩,⟨Z2999,Z6986,Z2999,Z2999⟩⟩,⟨⟨Z941,(R Z4660 u120 120),Z7805,Z941⟩,⟨Z1817,Z5719,Z1817,Z1817⟩,⟨Z2430,Z6454,Z2430,Z2430⟩,⟨(R u64 Z3276 64),Z7133,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34635 ok34635)
