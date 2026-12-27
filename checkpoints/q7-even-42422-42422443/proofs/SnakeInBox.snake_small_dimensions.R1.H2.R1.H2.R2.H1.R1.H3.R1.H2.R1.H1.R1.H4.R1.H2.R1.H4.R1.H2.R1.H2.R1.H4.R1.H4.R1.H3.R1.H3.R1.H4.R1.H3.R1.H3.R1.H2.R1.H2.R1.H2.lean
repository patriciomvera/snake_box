import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s38535 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227913) (lf 6493947546356924235790) (lf 90117)) (node (lf 125906229436579) (lf 1144016568860000314) (lf 7969840213335401267248) (lf 125906229436579)) (node (lf 8523341871) (lf 8855401024664405458996) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 1022405086275698708) (lf 6376087631) (lf 6376087631))) (node (node (lf 7379454317793767374980) (lf 3440961) (lf 5682272796012252938260) (lf 7379454317793767374980)) (node (lf 103915460059301) (lf 1135032459349426276) (lf 936857580318883910) (lf 103915460059301)) (node (lf 4899528773) (lf 9371864826031473524794) (lf 4899528773) (lf 4899528773)) (node (lf 1974473) (lf 846764697520144416) (lf 1974473) (lf 1974473))) (node (node (lf 12013707411) (lf 3391851) (lf 7231916392896497319958) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 8855355984270085161004) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843418129) (lf 9298239989218691383372) (lf 62127843418129) (lf 62127843418129)) (node (lf 139654084813030) (lf 846777891659677752) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 120409073868947) (lf 8926117934) (lf 6789149504627947126816) (lf 120409073868947)) (node (lf 833265998702641304) (lf 981896874993221678) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610110881991) (lf 9372081021903331885156) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023655) (lf 6493893502061884063756) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1204363) (lf 3326229) (lf 8191075022739054264334) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 1135019265344110668) (lf 972874282710007856) (lf 88859811120685952352403462)) (node (lf 4094107681) (lf 8043618185729653817398) (lf 4094107681) (lf 4094107681)) (node (lf 122060287901856) (lf 124804502618132) (lf 122060287901856) (lf 122060287901856))) (node (node (lf 9887652990688889487364) (lf 3359055) (lf 6936714443421567451156) (lf 9887652990688889487364)) (node (lf 8707709976289488437388) (lf 1144052852273938437) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663051) (lf 9298122885732774887482) (lf 1663051) (lf 1663051)) (node (lf 2056429) (lf 1130525562998865952) (lf 2056429) (lf 2056429))) (node (node (lf 12147957909) (lf 3252619) (lf 7674701301061115166742) (lf 12147957909)) (node (lf 6936804533563976614036) (lf 8043744281021662281772) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6107586579) (lf 1135032458745249870) (lf 6107586579) (lf 6107586579)) (node (lf 974947) (lf 1022424880169648188) (lf 974947) (lf 974947))) (node (node (lf 103364831690892) (lf 819754097153851444) (lf 846764697050382368) (lf 103364831690892)) (node (lf 105015911211163) (lf 1080983764853276718) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777753) (lf 1022418279878557708) (lf 1777753) (lf 1777753)) (node (lf 135256306548920) (lf 6936696424625011425292) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 1105927) (lf 3309863) (lf 792711605917188110) (lf 1105927)) (node (lf 12416524455) (lf 981901276059746388) (lf 7231979464182001549372) (lf 12416524455)) (node (lf 14161633475) (lf 1135007169977630774) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418382426148) (lf 1130507970141470742) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 79174434898054) (lf 3539287) (lf 846758099980615700) (lf 79174434898054)) (node (lf 62125695672361) (lf 810742496161595436) (lf 62125695672361) (lf 62125695672361)) (node (lf 51132727140421) (lf 9372080998813587701818) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194637) (lf 1022420480646676518) (lf 7584194637) (lf 7584194637))) (node (node (lf 1253401) (lf 3506559) (lf 7010483408616565243930) (lf 1253401)) (node (lf 105015777091763) (lf 9298239971626505338924) (lf 105015777091763) (lf 105015777091763)) (node (lf 48933972254741) (lf 8855464092651374805076) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056419) (lf 1022425979815510078) (lf 2056419) (lf 2056419))) (node (node (lf 4228079631) (lf 1144013269854748677) (lf 972865486616985632) (lf 4228079631)) (node (lf 68723570810925) (lf 7527109350565335220276) (lf 68723570810925) (lf 68723570810925)) (node (lf 14564368585) (lf 1022401787338113038) (lf 14564368585) (lf 14564368585)) (node (lf 114852565098911132447113276) (lf 7010609501709550452748) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 79791760605869320014184452) (lf 3522869) (lf 7969849201842958352398) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 1080981567373705302) (lf 7674737351848366751806) (lf 11611234467)) (node (lf 8412670170696942895236) (lf 8486529194683838267446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 1022421579353014298) (lf 16577781927) (lf 16577781927))) (node (node (lf 10805715087) (lf 3342685) (lf 6493974572352735019030) (lf 10805715087)) (node (lf 12148170915) (lf 9371765739143089799212) (lf 12148170915) (lf 12148170915)) (node (lf 8707800064226900869260) (lf 8412679180088710447180) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 1022421580829409328) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416393365) (lf 981879285827190828) (lf 7305757414586021543962) (lf 12416393365)) (node (lf 9076653869361651925158) (lf 1080963973643681838) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098997070630109332) (lf 9298239994716249522262) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007253) (lf 1022435875957178438) (lf 2007253) (lf 2007253))) (node (node (lf 11208532131) (lf 1144014369970962486) (lf 6936804525309719674918) (lf 11208532131)) (node (lf 8523341883) (lf 9298077846437966217268) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967331868826) (lf 1130507969604599822) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9408965512754617893054) (lf 7305577264003856629774) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 548875) (lf 3178765) (lf 7305604285601620901902) (lf 548875)) (node (lf 6641602578041397330052) (lf 954875280114745420) (lf 7674701315354766327856) (lf 6641602578041397330052)) (node (lf 139650796044470) (lf 8855419039062914973748) (lf 139650796044470) (lf 139650796044470)) (node (lf 8523604055) (lf 1022413882368851988) (lf 8523604055) (lf 8523604055))) (node (node (lf 1812062219) (lf 3195205) (lf 7674521155976508391444) (lf 1812062219)) (node (lf 97318390243469) (lf 1080990363332509798) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973286981) (lf 1080966172667134010) (lf 5973286981) (lf 5973286981)) (node (lf 893027) (lf 1130507970812559392) (lf 893027) (lf 893027))) (node (node (lf 14161207443) (lf 3539307) (lf 6936804516513626652694) (lf 14161207443)) (node (lf 101716973740197) (lf 963864884029276204) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396716465226405969936) (lf 1080980466318344270) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175194321) (lf 1130507972423172152) (lf 16175194321) (lf 16175194321))) (node (node (lf 10805797005) (lf 117656804573230) (lf 7010555469509138186272) (lf 10805797005)) (node (lf 94905178124558541550665770) (lf 1144026463994478638) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804250415255) (lf 9372081028500401651824) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 7969633027961332547596) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597587) (lf 3326231) (lf 7010510423617259749390) (lf 1597587)) (node (lf 8486322021408760414342) (lf 117656804573262) (lf 7674701319752812838968) (lf 8486322021408760414342)) (node (lf 499745) (lf 9371783759039157452854) (lf 499745) (lf 499745)) (node (lf 14497218720) (lf 1130491477466808342) (lf 14497218720) (lf 14497218720))) (node (node (lf 9887797121270329483268) (lf 3490127) (lf 7305703368091958116372) (lf 9887797121270329483268)) (node (lf 34637770711055) (lf 837764092583591980) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107521091) (lf 8855419042361449857082) (lf 6107521091) (lf 6107521091)) (node (lf 2056431) (lf 1022420480512458788) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 3375485) (lf 7674728322658879438870) (lf 1237015)) (node (lf 9002857884217955877012) (lf 9371909854331165917228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 1135039055815114830) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 936852083230507068) (lf 811059) (lf 811059))) (node (node (lf 2214813711) (lf 98965106835508) (lf 7674701306558673305632) (lf 2214813711)) (node (lf 9224218816401005428890) (lf 1144039658134208558) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12691760790363645214744) (lf 1022424876948422668) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1007707) (lf 720652912367501324) (lf 1007707) (lf 1007707)))) (node (node (node (lf 581639) (lf 3440941) (lf 7305739393590442262542) (lf 581639)) (node (lf 1384613) (lf 1080980466318344197) (lf 7969876248729490063420) (lf 1384613)) (node (lf 55531042086981) (lf 8855392018564662329398) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 1022431474689376278) (lf 16443547845) (lf 16443547845))) (node (node (lf 1187857) (lf 3277145) (lf 8191210134026410508308) (lf 1187857)) (node (lf 97318323159184) (lf 8412526040109193527340) (lf 97318323159184) (lf 97318323159184)) (node (lf 51132458639373) (lf 1026932871938031692) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693613) (lf 1022424878693253158) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972893719) (lf 139647037456389) (lf 720660608948895770) (lf 5972893719)) (node (lf 105015777091735) (lf 918833285130780718) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632852) (lf 9298194957620464107604) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859763) (lf 1022435875420307518) (lf 1859763) (lf 1859763))) (node (node (lf 6375530511) (lf 918834388467810358) (lf 7010555471708161441828) (lf 6375530511)) (node (lf 12685107373) (lf 8412553066105004310580) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 1022407284896333838) (lf 1794139) (lf 1794139)) (node (lf 139105000063164) (lf 8191237151226128269324) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1384583) (lf 3506487) (lf 7674728318260832927758) (lf 1384583)) (node (lf 12550758539) (lf 1026940570734198874) (lf 8191291221909447508030) (lf 12550758539)) (node (lf 56630687899719) (lf 8855473083357955145782) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892581) (lf 1022431474957811738) (lf 1892581) (lf 1892581))) (node (node (lf 11879456909) (lf 3391845) (lf 7231844335302459260950) (lf 11879456909)) (node (lf 12282388627) (lf 8043618180232095678508) (lf 12282388627) (lf 12282388627)) (node (lf 44535523139655) (lf 9371909871923351961676) (lf 44535523139655) (lf 44535523139655)) (node (lf 8523751535) (lf 1130511270421233712) (lf 8523751535) (lf 8523751535))) (node (node (lf 14564139161) (lf 1080958477495304236) (lf 8191210137324945391642) (lf 14564139161)) (node (lf 9076653868811560468630) (lf 102259816349742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 9298185953719744233562) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 1022439174492110918) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013854883) (lf 954865384510095418) (lf 7674701309857208188966) (lf 12013854883)) (node (lf 516143) (lf 1035926877187457076) (lf 516143) (lf 516143)) (node (lf 51133398294605) (lf 891790799799894030) (lf 51133398294605) (lf 51133398294605)) (node (lf 211114689265776) (lf 5682272792713718054926) (lf 211114689265776) (lf 211114689265776))))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 6493974567954688507918) (lf 1138821)) (node (lf 8412526040113757855876) (lf 981896877879017548) (lf 7674728336952530599984) (lf 8412526040113757855876)) (node (lf 516157) (lf 9298185932829023305780) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 1022420479438716948) (lf 17114587351) (lf 17114587351))) (node (node (lf 13624254603) (lf 3342661) (lf 6493974571253223391252) (lf 13624254603)) (node (lf 103915460010125) (lf 1144040758115811430) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564270279) (lf 8043735281518988918842) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 1130512368859136032) (lf 909387) (lf 909387))) (node (node (lf 1220629) (lf 3441009) (lf 7010609507207108591638) (lf 1220629)) (node (lf 99517816152213) (lf 1144008871808450604) (lf 99517816152213) (lf 99517816152213)) (node (lf 16174948553) (lf 1026938369496236110) (lf 16174948553) (lf 16174948553)) (node (lf 16175177905) (lf 1130517868027969592) (lf 16175177905) (lf 16175177905))) (node (node (lf 12684845197) (lf 125353386082350) (lf 8191147090228696973344) (lf 12684845197)) (node (lf 94905178124557991190806554) (lf 981901273039798318) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 135804653068439) (lf 1130481581190922252) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577650871) (lf 7674512144379207122956) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 106501) (lf 3178789) (lf 8191102044336818536462) (lf 106501)) (node (lf 2751782949) (lf 126452897726542) (lf 7674728341350577111096) (lf 2751782949)) (node (lf 401441) (lf 8043699250522946633782) (lf 401441) (lf 401441)) (node (lf 811075) (lf 792716004433461270) (lf 811075) (lf 811075))) (node (node (lf 11611021453) (lf 3260753) (lf 7231952420594004721684) (lf 11611021453)) (node (lf 91277957943850287122137102) (lf 981879282806931500) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698504387) (lf 8855464078357723643962) (lf 14698504387) (lf 14698504387)) (node (lf 1859755) (lf 1130511269615927332) (lf 1859755) (lf 1859755))) (node (node (lf 118207768879251) (lf 3473789) (lf 891795195766030358) (lf 118207768879251)) (node (lf 34638441930775) (lf 9371927868729675431980) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698569923) (lf 8855401042256591503444) (lf 14698569923) (lf 14698569923)) (node (lf 2056437) (lf 1022435875286089788) (lf 2056437) (lf 2056437))) (node (node (lf 4228128791) (lf 981883683739484212) (lf 7305793446681575456800) (lf 4228128791)) (node (lf 4094124077) (lf 1144046255204073518) (lf 4094124077) (lf 4094124077)) (node (lf 14564384981) (lf 1022431474018287628) (lf 14564384981) (lf 14564384981)) (node (lf 2056411) (lf 7010555458514021908492) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1630343) (lf 3408175) (lf 7231970431693979353102) (lf 1630343)) (node (lf 1400875) (lf 1144030862645379156) (lf 936852082760745020) (lf 1400875)) (node (lf 97926681115943860034904068) (lf 8412679167994082541622) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892455) (lf 1022439171270885398) (lf 1892455) (lf 1892455))) (node (node (lf 5435957263) (lf 3391835) (lf 6493947550754970746902) (lf 5435957263)) (node (lf 131953274978448) (lf 9371756731943835041836) (lf 131953274978448) (lf 131953274978448)) (node (lf 114912724082885) (lf 7896161338824648720460) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980517101) (lf 1130517866820010022) (lf 16980517101) (lf 16980517101))) (node (node (lf 3825475609) (lf 810742499986800684) (lf 6789194537325686030362) (lf 3825475609)) (node (lf 135802102669463) (lf 1026919677798285358) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307530389) (lf 9372081013107238862932) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566565) (lf 1130525565012131902) (lf 8389566565) (lf 8389566565))) (node (node (lf 10551960982613844508686) (lf 963870384875814966) (lf 7010609514903689986084) (lf 10551960982613844508686)) (node (lf 139100905971885) (lf 9371783757939645825076) (lf 139100905971885) (lf 139100905971885)) (node (lf 104576584825608357357961242) (lf 1022413881966198798) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8523604031) (lf 8191291194421656813580) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1384581) (lf 3391803) (lf 7674737325460087685134) (lf 1384581)) (node (lf 26941055082509) (lf 1080983766396960858) (lf 7674737355146901635140) (lf 26941055082509)) (node (lf 98531217821732469624815622) (lf 918836583800078394) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175128745) (lf 1022407286104293408) (lf 16175128745) (lf 16175128745))) (node (node (lf 14027202705) (lf 3539301) (lf 8191075027137100775446) (lf 14027202705)) (node (lf 1482805) (lf 9297996777246626889772) (lf 1482805) (lf 1482805)) (node (lf 52232104534087) (lf 9298140910026889052236) (lf 52232104534087) (lf 52232104534087)) (node (lf 7449927759) (lf 1022435874480783408) (lf 7449927759) (lf 7449927759))) (node (node (lf 6107127827) (lf 1144008872278605868) (lf 8191246166121964421146) (lf 6107127827)) (node (lf 11511025036863824265240) (lf 1026922976333217838) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 52232775720983) (lf 9371981937213971415130) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 1130525566220091472) (lf 2023543) (lf 2023543))) (node (node (lf 55528357437477) (lf 1026922978548154426) (lf 7010591507102250238000) (lf 55528357437477)) (node (lf 4228341815) (lf 7896161325630509187124) (lf 4228341815) (lf 4228341815)) (node (lf 1567303803656110156) (lf 1022435872199081998) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3260675) (lf 6936651389728249266190) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138823) (lf 3195157) (lf 7231844330904412749838) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 1035940073407561804) (lf 891809489417191472) (lf 88858040197222780681601030)) (node (lf 4228259873) (lf 9371981916323250487348) (lf 4228259873) (lf 4228259873)) (node (lf 14967054497) (lf 1130511268542185492) (lf 14967054497) (lf 14967054497))) (node (node (lf 11476885643) (lf 3293511) (lf 7674566191972782178324) (lf 11476885643)) (node (lf 8707709976289488486564) (lf 1144046255204073477) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1646789) (lf 9371900854828492554298) (lf 1646789) (lf 1646789)) (node (lf 614443) (lf 1130522264463933472) (lf 614443) (lf 614443))) (node (node (lf 10182981059645083369476) (lf 3391859) (lf 846759199492243478) (lf 10182981059645083369476)) (node (lf 134702591025317) (lf 8486457131592242069548) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 1080983764853276750) (lf 5839167571) (lf 5839167571)) (node (lf 974965) (lf 855787289937690684) (lf 974965) (lf 974965))) (node (node (lf 12684796045) (lf 138547391594542) (lf 828750298540867616) (lf 12684796045)) (node (lf 103916399648939) (lf 981902372551442478) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798002144061571222) (lf 1022405085738827788) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007257) (lf 7674521151578461880332) (lf 2007257) (lf 2007257)))) (node (node (node (lf 1155205) (lf 3309861) (lf 7231916388498450808846) (lf 1155205)) (node (lf 3825541157) (lf 138547525812302) (lf 936849883737489464) (lf 3825541157)) (node (lf 13624713411) (lf 9371864823832450269238) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 1022420479572934678) (lf 1859779) (lf 1859779))) (node (node (lf 1171471) (lf 3408215) (lf 7010609506107596963860) (lf 1171471)) (node (lf 62125695688749) (lf 1144008871808188460) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535388921925) (lf 9298194943326812946490) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023323630321834) (lf 124805576359972) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 963853893275631750) (lf 3383707) (lf 8191327228716233981974) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 9371972904725949218860) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972369429) (lf 8486484175180238897236) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056439) (lf 999902478013808700) (lf 2056439) (lf 2056439))) (node (node (lf 6375858209) (lf 1080962875541815348) (lf 7674737335355692335136) (lf 6375858209)) (node (lf 68723570860077) (lf 8412535051706494795828) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564384921) (lf 1022398488803180558) (lf 14564384921) (lf 14564384921)) (node (lf 8389566525) (lf 792710506405560332) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 598033) (lf 3522863) (lf 8191201123528620867598) (lf 598033)) (node (lf 3959808043) (lf 1035945571099918422) (lf 7305793463174249873470) (lf 3959808043)) (node (lf 117111747322053) (lf 8486484158687564480566) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563297027211302) (lf 1022407285701640218) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288604689) (lf 3539291) (lf 7674539171474529533974) (lf 3288604689)) (node (lf 3959857203) (lf 8043600165833586163756) (lf 3959857203) (lf 3959857203)) (node (lf 114912724033677) (lf 8855392030659290234956) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 1022418282294476848) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805780631) (lf 94567060324396) (lf 7674638252865355120666) (lf 10805780631)) (node (lf 105015642742935) (lf 1144013269854748718) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771093) (lf 9371927891819419615318) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852564533) (lf 124807723843652) (lf 7852564533) (lf 7852564533))) (node (node (lf 270353) (lf 1080963975187660854) (lf 972867685640241188) (lf 270353)) (node (lf 1564735) (lf 8043699249423435006004) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 1022420479036063758) (lf 122610245066955) (lf 122610245066955)) (node (lf 1148555360443678942) (lf 5682263785514463297550) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1646737) (lf 3522875) (lf 936826793993306126) (lf 1646737)) (node (lf 90673421238059478307651596) (lf 1144034161180262490) (lf 936856480807256132) (lf 90673421238059478307651596)) (node (lf 8486466154191170060422) (lf 8412634134196832010298) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175112393) (lf 1022413883174158368) (lf 16175112393) (lf 16175112393))) (node (node (lf 1812111379) (lf 3457383) (lf 8191102048734865047574) (lf 1812111379)) (node (lf 33538930286613) (lf 7896125292435443646508) (lf 33538930286613) (lf 33538930286613)) (node (lf 100949364644900102929432590) (lf 9371972922318135263308) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449731119) (lf 138000521199664) (lf 7449731119) (lf 7449731119))) (node (node (lf 14698111123) (lf 102263507337262) (lf 6493992592248802672672) (lf 14698111123)) (node (lf 12416639145) (lf 1144016568389681198) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215151126) (lf 9298194966416557129828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 5460875833932270125068) (lf 7986798679) (lf 7986798679))) (node (node (lf 88255274378863047984037892) (lf 1080966174076698682) (lf 7010609521500759752752) (lf 88255274378863047984037892)) (node (lf 8523341883) (lf 9298113875234985246772) (lf 8523341883) (lf 8523341883)) (node (lf 52232909938767) (lf 1022439170734014478) (lf 52232909938767) (lf 52232909938767)) (node (lf 3547567) (lf 7674521152677973508110) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3260681) (lf 6936669404126758780942) (lf 155655)) (node (lf 99517413531813) (lf 1144016568994218042) (lf 846773493143404592) (lf 99517413531813)) (node (lf 140200551866551) (lf 9298122882434240004148) (lf 140200551866551) (lf 140200551866551)) (node (lf 8523604059) (lf 1130491477332590612) (lf 8523604059) (lf 8523604059))) (node (node (lf 1138699) (lf 3473729) (lf 5903633724897170210836) (lf 1138699)) (node (lf 95119232770189) (lf 1135032459483644004) (lf 999907975236386886) (lf 95119232770189)) (node (lf 5436416071) (lf 954865381221711930) (lf 5436416071) (lf 5436416071)) (node (lf 1974441) (lf 1022420480244023328) (lf 1974441) (lf 1974441))) (node (node (lf 14161191059) (lf 3441003) (lf 7674638250666331865110) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 9298077842039919706156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396576851988690042896) (lf 9372026965513663807564) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1974385) (lf 1022420481854636088) (lf 1974385) (lf 1974385))) (node (node (lf 120409073868939) (lf 9060335662) (lf 7010510433512864399392) (lf 120409073868939)) (node (lf 1531963) (lf 1035940071326973998) (lf 1531963) (lf 1531963)) (node (lf 122610110881943) (lf 9298240003512342544486) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023639) (lf 7231763265011608305676) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1335435) (lf 3162391) (lf 7674584203072756809742) (lf 1335435)) (node (lf 127005875298467) (lf 1144026464464650316) (lf 999895880608481328) (lf 127005875298467)) (node (lf 499769) (lf 8412553067204515938358) (lf 499769) (lf 499769)) (node (lf 14899937440) (lf 1022401787874983958) (lf 14899937440) (lf 14899937440))) (node (node (lf 9887797105876965343236) (lf 3408207) (lf 7674584206371291693076) (lf 9887797105876965343236)) (node (lf 34637904994343) (lf 1144052852743716988) (lf 34637904994343) (lf 34637904994343)) (node (lf 5302231115) (lf 9371909862027747311674) (lf 5302231115) (lf 5302231115)) (node (lf 1941707) (lf 1022413883442593828) (lf 1941707) (lf 1941707))) (node (node (lf 14295441557) (lf 3449251) (lf 7969849206241004863510) (lf 14295441557)) (node (lf 9002857885867424759972) (lf 8412679162496524402732) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 1144039658134208590) (lf 14430150867) (lf 14430150867)) (node (lf 974931) (lf 891816086956720188) (lf 974931) (lf 974931))) (node (node (lf 103364428988556) (lf 837768495663366196) (lf 8191201133424225517600) (lf 103364428988556)) (node (lf 9224227824150620029098) (lf 1135026961187029038) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1549287205854937160) (lf 846753702403866636) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2056315) (lf 7010483400919983849484) (lf 2056315) (lf 2056315)))) (node (node (node (lf 122887) (lf 3326247) (lf 8191147080333092323342) (lf 122887)) (node (lf 1384615) (lf 1026937272199315540) (lf 7674701321951836094524) (lf 1384615)) (node (lf 8338874188302428700867) (lf 7896161326730020814902) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 1022424877619511318) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 79174434898054) (lf 3178841) (lf 7231979442191768993812) (lf 79174434898054)) (node (lf 7583703085) (lf 7822230229749414133804) (lf 7583703085) (lf 7583703085)) (node (lf 44535388872717) (lf 954875276826361932) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 1130506871703568422) (lf 7584194605) (lf 7584194605))) (node (node (lf 1677910037) (lf 3539327) (lf 7231844337501482516506) (lf 1677910037)) (node (lf 101717107957927) (lf 9372026947921477763116) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995510293) (lf 9298185950421209350228) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056403) (lf 936853182742134846) (lf 2056403) (lf 2056403))) (node (node (lf 6375563279) (lf 1144013270325116980) (lf 999887084515459104) (lf 6375563279)) (node (lf 103916399665325) (lf 837768491972378676) (lf 103916399665325) (lf 103916399665325)) (node (lf 14564368537) (lf 1130488178395004942) (lf 14564368537) (lf 14564368537)) (node (lf 139105000128748) (lf 8191210129628363997196) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1106053) (lf 3408183) (lf 855762000700489742) (lf 1106053)) (node (lf 12550774955) (lf 1135024762163740677) (lf 891817185998585918) (lf 12550774955)) (node (lf 8412670172895966150788) (lf 8855464076158700388406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 1130507970409906202) (lf 15503777959) (lf 15503777959))) (node (node (lf 11879456911) (lf 3318163) (lf 6789122477532624715798) (lf 11879456911)) (node (lf 12148170899) (lf 7527109346167288709164) (lf 12148170899) (lf 12148170899)) (node (lf 1062963875027697804) (lf 8486466156383682871372) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9298240007367613317292) (lf 1130507971886301232) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14563877013) (lf 1026915281966759980) (lf 7305766421785276301338) (lf 14563877013)) (node (lf 9076653869361651925142) (lf 1135007169977434158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9002984002601856041108) (lf 9372026971011221946454) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007221) (lf 1130522267014070342) (lf 2007221) (lf 2007221))) (node (node (lf 11476967587) (lf 918836587491065914) (lf 7010591501604692099110) (lf 11476967587)) (node (lf 4228309039) (lf 9371864822732938641460) (lf 4228309039) (lf 4228309039)) (node (lf 1126021967331803290) (lf 882783598934523918) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1040509) (lf 7674512145478718750734) (lf 1040509) (lf 1040509))))) (node (node (node (node (lf 286739) (lf 3195149) (lf 7674539167076483022862) (lf 286739)) (node (lf 8412490009117514285188) (lf 954875280248963148) (lf 855780692398161968) (lf 8412490009117514285188)) (node (lf 17047216314) (lf 9298140896832749518900) (lf 17047216314) (lf 17047216314)) (node (lf 8523604047) (lf 1130500273425743892) (lf 8523604047) (lf 8523604047))) (node (node (lf 9597722763) (lf 3227973) (lf 5903651739295679725588) (lf 9597722763)) (node (lf 130304007577765) (lf 1080990363466727526) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973352521) (lf 1135009369000886330) (lf 5973352521) (lf 5973352521)) (node (lf 1007725) (lf 1022424878290599968) (lf 1007725) (lf 1007725))) (node (node (lf 12013756563) (lf 3285391) (lf 7010591492808599076886) (lf 12013756563)) (node (lf 101716973740181) (lf 1026915279751987244) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027432137) (lf 1135023662652096590) (lf 14027432137) (lf 14027432137)) (node (lf 16175194289) (lf 1022424879901212728) (lf 16175194289) (lf 16175194289))) (node (node (lf 12684894363) (lf 119855693643822) (lf 7231916398394055458848) (lf 12684894363)) (node (lf 94905178124558541550665754) (lf 116553870327854) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122609976631447) (lf 138001326563388) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783927) (lf 8190993956846249820172) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1597603) (lf 3408159) (lf 7305658328797149446158) (lf 1597603)) (node (lf 1035927981128999046) (lf 119855827861582) (lf 855785090444673080) (lf 1035927981128999046)) (node (lf 3825606689) (lf 918834384776822838) (lf 3825606689) (lf 3825606689)) (node (lf 1859683) (lf 1022407285433204758) (lf 1859683) (lf 1859683))) (node (node (lf 11610988683) (lf 3539279) (lf 7674638249566820237332) (lf 11610988683)) (node (lf 91276186993368266130636814) (lf 918828887084220460) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980291) (lf 9298140900131284402234) (lf 13758980291) (lf 13758980291)) (node (lf 1958091) (lf 1130506871569350692) (lf 1958091) (lf 1958091))) (node (node (lf 5838921751) (lf 3391869) (lf 882787996511272982) (lf 5838921751)) (node (lf 9002857885867424645268) (lf 8412697176895033917484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698602707) (lf 1144046255204073550) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 1022431477239513148) (lf 679987) (lf 679987))) (node (node (lf 4228128795) (lf 954862086109429812) (lf 7969849211738563002400) (lf 4228128795)) (node (lf 9224227823600260169882) (lf 1080990361923141678) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1549287205854838808) (lf 1130511268005314572) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1007675) (lf 7010501415318493364236) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1171591) (lf 3457325) (lf 7674674275065304383502) (lf 1171591)) (node (lf 12416589993) (lf 1135023663256404052) (lf 882808887232200764) (lf 12416589993)) (node (lf 97926090784102505085681668) (lf 9298113876334496874550) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 1130517865746268182) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140973581) (lf 3293529) (lf 7674728321559367811092) (lf 1140973581)) (node (lf 131953275011240) (lf 8486313016404165951532) (lf 131953275011240) (lf 131953275011240)) (node (lf 59928551661581) (lf 1080976068271784012) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501005) (lf 1022425978204897318) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214797333) (lf 94566925844524) (lf 8191075029336124031002) (lf 2214797333)) (node (lf 135802505339063) (lf 98961281417262) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726246480931749908) (lf 9371981933915436531796) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1728691) (lf 1130522266477199422) (lf 1728691) (lf 1728691))) (node (node (lf 6375858199) (lf 918834388602028086) (lf 7231916400593078714404) (lf 6375858199)) (node (lf 139100906021037) (lf 8486340042399976734772) (lf 139100906021037) (lf 139100906021037)) (node (lf 52233044189211) (lf 1022408384407977998) (lf 52233044189211) (lf 52233044189211)) (node (lf 1139548161054703804) (lf 7674737324360576057356) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1646727) (lf 3522871) (lf 7969876223440722624526) (lf 1646727)) (node (lf 837764100167843978) (lf 1026940570868416602) (lf 972881979291402302) (lf 837764100167843978)) (node (lf 47834057990211) (lf 9298239977124063477814) (lf 47834057990211) (lf 47834057990211)) (node (lf 15504023721) (lf 1130517866014703642) (lf 15504023721) (lf 15504023721))) (node (node (lf 14026940557) (lf 3424613) (lf 7305631311597431685142) (lf 14026940557)) (node (lf 12550824099) (lf 8412553061706957799468) (lf 12550824099) (lf 12550824099)) (node (lf 52232238784583) (lf 8412697194487219961932) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584211023) (lf 1022425978875985968) (lf 7584211023) (lf 7584211023))) (node (node (lf 7969822190145161576596) (lf 1080958477629521964) (lf 7674728324857902694426) (lf 7969822190145161576596)) (node (lf 1515577) (lf 954865381221548078) (lf 1515577) (lf 1515577)) (node (lf 48934106587207) (lf 9371972930014716657754) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443547861) (lf 1022435876628267088) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013887651) (lf 963872583899070522) (lf 855775194840023078) (lf 12013887651)) (node (lf 8523341871) (lf 1080962874132250676) (lf 8523341871) (lf 8523341871)) (node (lf 68725718605909) (lf 1130512367651176462) (lf 68725718605909) (lf 68725718605909)) (node (lf 3162371) (lf 5903633721598635327502) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 6789122473134578204686) (lf 1204357)) (node (lf 1368103) (lf 981896878013235276) (lf 7969876242132420296752) (lf 1368103)) (node (lf 4228325425) (lf 9371972909123995729972) (lf 4228325425) (lf 4228325425)) (node (lf 140202699612375) (lf 1022421578950361108) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 10403045515) (lf 3162439) (lf 6789122476433113088020) (lf 10403045515)) (node (lf 130304812884133) (lf 1144040758250029158) (lf 130304812884133) (lf 130304812884133)) (node (lf 1646791) (lf 8486457139288823463994) (lf 1646791) (lf 1646791)) (node (lf 909355) (lf 1022431475360464928) (lf 909355) (lf 909355))) (node (node (lf 10182836929063844724740) (lf 3457393) (lf 7305757412386998288406) (lf 10182836929063844724740)) (node (lf 103916265447589) (lf 7896161321232462676012) (lf 103916265447589) (lf 103916265447589)) (node (lf 16174948497) (lf 1080981565829988430) (lf 16174948497) (lf 16174948497)) (node (lf 132507057660081) (lf 124806918537272) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805747853) (lf 126452897726510) (lf 6936804522011184791584) (lf 10805747853)) (node (lf 105016045559987) (lf 1080980466318344238) (lf 105016045559987) (lf 105016045559987)) (node (lf 135804116066455) (lf 1022398488668962828) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023641) (lf 6493929530858903093260) (lf 2023641) (lf 2023641)))) (node (node (node (lf 172037) (lf 3195173) (lf 6789194530728616263694) (lf 172037)) (node (lf 3288670247) (lf 131950321729614) (lf 7969876246530466807864) (lf 3288670247)) (node (lf 11806195463340117327904) (lf 8412634131997808754742) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 811043) (lf 1022413882503069718) (lf 811043) (lf 811043))) (node (node (lf 13758505101) (lf 3342673) (lf 7674674278363839266836) (lf 13758505101)) (node (lf 91277957943849737030778894) (lf 1026915279751725100) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698504331) (lf 9298185936127558189114) (lf 14698504331) (lf 14698504331)) (node (lf 2056395) (lf 1022425978070679588) (lf 2056395) (lf 2056395))) (node (node (lf 118209782161559) (lf 3506557) (lf 8191246163922941165590) (lf 118209782161559)) (node (lf 31339772698647) (lf 8486529189186280128556) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569875) (lf 9298122900026426048596) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 1130522266342981692) (lf 2007267) (lf 2007267))) (node (node (lf 6375612439) (lf 981883683873701940) (lf 7674728328156437577760) (lf 6375612439)) (node (lf 8389107771) (lf 1144052852273938478) (lf 8389107771) (lf 8389107771)) (node (lf 14564384969) (lf 1022435872064864268) (lf 14564384969) (lf 14564384969)) (node (lf 2056379) (lf 7231916387398939181068) (lf 2056379) (lf 2056379)))) (node (node (node (lf 204807) (lf 3440943) (lf 7305757407988951777294) (lf 204807)) (node (lf 3154485291) (lf 981902375571374166) (lf 972880879779774524) (lf 3154485291)) (node (lf 117111747289283) (lf 8855401025763917086774) (lf 117111747289283) (lf 117111747289283)) (node (lf 65427854647335) (lf 1130525562327777302) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 2214731789) (lf 3440987) (lf 7010456384819777716246) (lf 2214731789)) (node (lf 1080961228892078224) (lf 6863008545114027376684) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 114912724082829) (lf 8043735291414593568844) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177933) (lf 1022435873809694758) (lf 16175177933) (lf 16175177933))) (node (node (lf 5972959257) (lf 837764097616855084) (lf 6936768489915630878746) (lf 5972959257)) (node (lf 105015642841255) (lf 1035926877187244078) (lf 105015642841255) (lf 105015642841255)) (node (lf 117112149942421) (lf 8486484176279750525014) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566549) (lf 1022425980218163268) (lf 8389566549) (lf 8389566549))) (node (node (lf 10551960982613844475918) (lf 981884783385329718) (lf 7674692301558441803812) (lf 10551960982613844475918)) (node (lf 16980091061) (lf 918833285265195060) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357895706) (lf 1022418280012775438) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457101795695841518534718) (lf 972854491500707852) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1646725) (lf 3440955) (lf 891790797719519246) (lf 1646725)) (node (lf 33538393350157) (lf 1135026961791287386) (lf 891820484533469252) (lf 33538393350157)) (node (lf 98531217821735768159698950) (lf 7822338323837052616762) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892553) (lf 1130493677161185312) (lf 1892553) (lf 1892553))) (node (node (lf 7674638256168252850316) (lf 3359079) (lf 738672808435154966) (lf 7674638256168252850316)) (node (lf 33538661834789) (lf 9371783753541599313964) (lf 33538661834789) (lf 33538661834789)) (node (lf 52232104501263) (lf 9371927886321861476428) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927727) (lf 1130522265537675312) (lf 7449927727) (lf 7449927727))) (node (node (lf 3959644171) (lf 1144008872412823596) (lf 7969930273233320935450) (lf 3959644171)) (node (lf 101717107974313) (lf 1035930175722176558) (lf 101717107974313) (lf 101717107974313)) (node (lf 48934106488855) (lf 9298239996915272777818) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 124809066020952) (lf 8523800679) (lf 8523800679))) (node (node (lf 55528894308389) (lf 1026922978682372154) (lf 7674674293757002055728) (lf 55528894308389)) (node (lf 69823216705591) (lf 8043735278220454035508) (lf 69823216705591) (lf 69823216705591)) (node (lf 1567320846287716428) (lf 1130522263255973902) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3293443) (lf 7010438366023221690382) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3227925) (lf 7305631307199385174030) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 1035940073541779532) (lf 8191246178216592326704) (lf 88859811084653856798556166)) (node (lf 516145) (lf 9298239976024551850036) (lf 516145) (lf 516145)) (node (lf 14966988961) (lf 1022425976996937748) (lf 14966988961) (lf 14966988961))) (node (node (lf 13624369291) (lf 3342663) (lf 7969714097152671875092) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 1144046255673950320) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564335817) (lf 8043744288718243676218) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 124805307924512) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10182981059645284720644) (lf 3424627) (lf 8191201127926667378710) (lf 10182981059645284720644)) (node (lf 134702591025301) (lf 8855392013067104190508) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107603027) (lf 1135026961187029070) (lf 6107603027) (lf 6107603027)) (node (lf 958563) (lf 1022421581634715708) (lf 958563) (lf 958563))) (node (node (lf 846764701211852940) (lf 138547525812270) (lf 7010609512704666730528) (lf 846764701211852940)) (node (lf 103916399648923) (lf 1080981565829988398) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076770979996205891734) (lf 1022407284762116108) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007225) (lf 675616916093714444) (lf 2007225) (lf 2007225)))) (node (node (node (lf 1220741) (lf 3162407) (lf 7305703364793423233038) (lf 1220741)) (node (lf 3825606697) (lf 139647037456462) (lf 8191291218610912624696) (lf 3825606697)) (node (lf 14161584323) (lf 981884780365332534) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 1130506870629826582) (lf 1859747) (lf 1859747))) (node (node (lf 5301739535) (lf 3424599) (lf 7231970434992514236436) (lf 5301739535)) (node (lf 3288719401) (lf 6715425585324827770924) (lf 3288719401) (lf 3288719401)) (node (lf 51132458688581) (lf 9371981919621785370682) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 1022413883576811558) (lf 1941613) (lf 1941613))) (node (node (lf 7896026202252887867526) (lf 3408255) (lf 999881586957320214) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 8855473077860397006892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995625029) (lf 8855419056655101018196) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023651) (lf 1022439173821022268) (lf 2023651) (lf 2023651))) (node (node (lf 1812127759) (lf 1080962875676033076) (lf 891800693324169248) (lf 1812127759)) (node (lf 4094074925) (lf 8855256909476329340980) (lf 4094074925) (lf 4094074925)) (node (lf 14564368585) (lf 675618016075104270) (lf 14564368585) (lf 14564368585)) (node (lf 8389501021) (lf 7231952416195958210572) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 335897) (lf 3375413) (lf 7231979438893234110478) (lf 335897)) (node (lf 3154468875) (lf 1080981565829988357) (lf 7969876249829001691198) (lf 3154468875)) (node (lf 125908377247941) (lf 8855419040162426601526) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 1022408385213284378) (lf 16040911047) (lf 16040911047))) (node (node (lf 5436088337) (lf 3195229) (lf 693636812161368086) (lf 5436088337)) (node (lf 3959873587) (lf 8412535047308448284716) (lf 3959873587) (lf 3959873587)) (node (lf 130306155323533) (lf 9298113888429124780108) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 846773493613166640) (lf 15906676909) (lf 15906676909))) (node (node (lf 12416393367) (lf 954857687928700972) (lf 792718202986954778) (lf 12416393367)) (node (lf 135802505322647) (lf 918834384642424878) (lf 135802505322647) (lf 135802505322647)) (node (lf 134704470204565) (lf 8855464093750886432854) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 1022439174357893188) (lf 7852433461) (lf 7852433461))) (node (node (lf 1319065) (lf 1135007170581987382) (lf 6789194543922755797030) (lf 1319065)) (node (lf 4228341815) (lf 8412634130898297126964) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066907) (lf 1130506870092955662) (lf 122610245066907) (lf 122610245066907)) (node (lf 1148555360443678910) (lf 5903624714399380570126) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1384601) (lf 3350935) (lf 972855591012335630) (lf 1384601)) (node (lf 90673421238057828838834188) (lf 1035953267681312868) (lf 8191291225207982391364) (lf 90673421238057828838834188)) (node (lf 1035945575462789254) (lf 8486421110491804434490) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175112361) (lf 1130500274231050272) (lf 16175112361) (lf 16175112361))) (node (node (lf 1812127763) (lf 3506535) (lf 6789194535126662774806) (lf 1812127763)) (node (lf 31339638464533) (lf 8043699245025388494892) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644899552838074382) (lf 8855473095452583051340) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194343) (lf 999895880944042032) (lf 16175194343) (lf 16175194343))) (node (node (lf 12550627467) (lf 102263641554990) (lf 6936714450018637217824) (lf 12550627467)) (node (lf 12416639129) (lf 112155421147182) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038389123694614) (lf 9371981942711529554020) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798647) (lf 5534662810227242549260) (lf 7986798647) (lf 7986798647))) (node (node (lf 88255274414891845003001860) (lf 1080966174210916410) (lf 7231970450385677025328) (lf 88255274414891845003001860)) (node (lf 4228309039) (lf 9371900851529957670964) (lf 4228309039) (lf 4228309039)) (node (lf 69825364451415) (lf 1130525561790906382) (lf 69825364451415) (lf 69825364451415)) (node (lf 3383707) (lf 675618015605342222) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155659) (lf 3293449) (lf 7010456380421731205134) (lf 155659)) (node (lf 125905692598437) (lf 112159112151116) (lf 8191201142220318539824) (lf 125905692598437)) (node (lf 12819316918) (lf 9371909858729212428340) (lf 12819316918) (lf 12819316918)) (node (lf 69825364418639) (lf 1022407285298987028) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1006739467) (lf 3547567) (lf 6789077440436839301140) (lf 1006739467)) (node (lf 103915460059277) (lf 1144039658604183652) (lf 972891874896052304) (lf 103915460059277)) (node (lf 5973286983) (lf 981886979388588090) (lf 5973286983) (lf 5973286983)) (node (lf 1080990369708572840) (lf 1130506871300915232) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 10403111059) (lf 3457387) (lf 792716003963699222) (lf 10403111059)) (node (lf 93091568025196665124454420) (lf 9371864818334892130348) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 101553901283135817486237712) (lf 9372081008709192351820) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7583965233) (lf 1130506872911527992) (lf 7583965233) (lf 7583965233))) (node (node (lf 981886983751221386) (lf 116557158711342) (lf 6789194540624220913696) (lf 981886983751221386)) (node (lf 34638576115755) (lf 1080976068271767598) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804250415303) (lf 9372026979807314968678) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023607) (lf 7305550241306580729868) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1597579) (lf 3211543) (lf 6494001589552452780046) (lf 1597579)) (node (lf 819747502366670982) (lf 1144026464598868044) (lf 7674692312553558081592) (lf 819747502366670982)) (node (lf 4094042145) (lf 8855274924974350483510) (lf 4094042145) (lf 4094042145)) (node (lf 14899871904) (lf 1130488178931875862) (lf 14899871904) (lf 14899871904))) (node (node (lf 81000834017446539126980612) (lf 3440975) (lf 6789194534027151147028) (lf 81000834017446539126980612)) (node (lf 26941189316623) (lf 1144052852273938439) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107537483) (lf 8412697184591615311930) (lf 6107537483) (lf 6107537483)) (node (lf 1941675) (lf 1022418281489170468) (lf 1941675) (lf 1941675))) (node (node (lf 14295670933) (lf 3187075) (lf 855766398747000854) (lf 14295670933)) (node (lf 9002857885867424759956) (lf 8855401020266358947884) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698586323) (lf 1080990361923141710) (lf 14698586323) (lf 14698586323)) (node (lf 974899) (lf 1022425979681292348) (lf 974899) (lf 974899))) (node (node (lf 103364831641740) (lf 837768495797583924) (lf 7231979448788838760480) (lf 103364831641740)) (node (lf 9224227824150620029082) (lf 1144034160575987758) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691760790363645214744) (lf 1022420478901846028) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1024123) (lf 7231844329804901122060) (lf 1024123) (lf 1024123)))) (node (node (node (lf 188423) (lf 3375405) (lf 6936804512115580141582) (lf 188423)) (node (lf 11879653541) (lf 1035944471454072916) (lf 7969849227131725791292) (lf 11879653541)) (node (lf 1613893) (lf 8043735279319965663286) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1022425977131155478) (lf 15906676933) (lf 15906676933))) (node (node (lf 9664848006) (lf 3211609) (lf 7969849205141493235732) (lf 9664848006)) (node (lf 132503030833321) (lf 7896017206044386557996) (lf 132503030833321) (lf 132503030833321)) (node (lf 59929625501773) (lf 963882476215320652) (lf 59929625501773) (lf 59929625501773)) (node (lf 8389501029) (lf 1022421580158320678) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214797335) (lf 3244417) (lf 7305631313796454940698) (lf 2214797335)) (node (lf 101717107957911) (lf 9372080991117006307372) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632900) (lf 9371972926716181774420) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056371) (lf 1130517868430622782) (lf 2056371) (lf 2056371))) (node (node (lf 6375858203) (lf 1144013269854748679) (lf 6789194542823244169252) (lf 6375858203)) (node (lf 12685107381) (lf 7822257255745224917044) (lf 12685107381) (lf 12685107381)) (node (lf 1777865) (lf 1022405085873045518) (lf 1777865) (lf 1777865)) (node (lf 1139548161054703804) (lf 7305793435686459179020) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1187975) (lf 3424567) (lf 8191210130727875624974) (lf 1187975)) (node (lf 11611234443) (lf 1135024762902249558) (lf 8191246185913173721150) (lf 11611234443)) (node (lf 8412670172896167501956) (lf 9298185933928534933558) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9076870067985174806694) (lf 1022424877887946778) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14026940559) (lf 3514795) (lf 6936696430122569564182) (lf 14026940559)) (node (lf 12550856883) (lf 837764093925867564) (lf 12550856883) (lf 12550856883)) (node (lf 1062962225558880396) (lf 8855401037858544992332) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 1022424879364341808) (lf 1957999) (lf 1957999))) (node (node (lf 12416458905) (lf 1035922481221517356) (lf 7674701303260138422298) (lf 12416458905)) (node (lf 9076626847213796245654) (lf 1144014369366392878) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098995421161226388) (lf 9372081014206750490710) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549861) (lf 124807858061382) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013838499) (lf 918836587625283642) (lf 7010609516003201613862) (lf 12013838499)) (node (lf 516151) (lf 963869282075787316) (lf 516151) (lf 516151)) (node (lf 1126020317460381850) (lf 1022424877082640398) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1040497) (lf 7969660050658608447502) (lf 1040497) (lf 1040497))))) (node (node (node (node (lf 548883) (lf 3244301) (lf 693632414114856974) (lf 548883)) (node (lf 8412526037914533249156) (lf 963882476215304197) (lf 8191210149419573297200) (lf 8412526037914533249156)) (node (lf 17047216310) (lf 9371927873127721943092) (lf 17047216310) (lf 17047216310)) (node (lf 14967070935) (lf 1022418280415428628) (lf 14967070935) (lf 14967070935))) (node (node (lf 10403029131) (lf 3260741) (lf 6493947549655459119124) (lf 10403029131)) (node (lf 103915728511117) (lf 1135033558861054054) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512069) (lf 1144016568389845050) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 1130511269347491872) (lf 893003) (lf 893003))) (node (node (lf 14161240211) (lf 3375473) (lf 7674674279463350894614) (lf 14161240211)) (node (lf 103915996995749) (lf 1080958476085739564) (lf 103915996995749) (lf 103915996995749)) (node (lf 16174948557) (lf 1144030862041055310) (lf 16174948557) (lf 16174948557)) (node (lf 132507191877809) (lf 1022425979412856888) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094669) (lf 119855827861550) (lf 7674638256163890004000) (lf 10403094669)) (node (lf 94905178124558541550600218) (lf 131948912164910) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 118211661586583) (lf 124807858315334) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 6936642381429482881036) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 7674593210272011567118) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 125353251864654) (lf 8191210153817619808312) (lf 1035927981061849222)) (node (lf 466993) (lf 7822338321638029361206) (lf 466993) (lf 466993)) (node (lf 827491) (lf 1022408384944848918) (lf 827491) (lf 827491))) (node (node (lf 13758472331) (lf 3211601) (lf 792714904452071444) (lf 13758472331)) (node (lf 91277957943850287122169894) (lf 954857684640055340) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698520779) (lf 9371927876426256826426) (lf 14698520779) (lf 14698520779)) (node (lf 1958059) (lf 1130507971080994852) (lf 1958059) (lf 1958059))) (node (node (lf 84023517546404981246148614) (lf 3416479) (lf 8191237156723686408214) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 8855419034664868462636) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 1144052852273938510) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 1130517868296405052) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6375612443) (lf 963869285229969460) (lf 855771896305139744) (lf 6375612443)) (node (lf 1548349) (lf 1135033558256893998) (lf 1548349) (lf 1548349)) (node (lf 1549287205720621080) (lf 1022425976460066828) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 2072827) (lf 7231862344203410636812) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1237127) (lf 3522861) (lf 828740402936217614) (lf 1237127)) (node (lf 1450153) (lf 1135023663390621780) (lf 7969885255928744820796) (lf 1450153)) (node (lf 97926681079912863791333380) (lf 9371900852629469298742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 1022435872735952918) (lf 15369543845) (lf 15369543845))) (node (node (lf 2214731791) (lf 3342681) (lf 936830092528189460) (lf 2214731791)) (node (lf 1080961228892078224) (lf 8855247897879028072492) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 100344827939109294114947140) (lf 1135019264605536332) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389500973) (lf 1130512369261789222) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825410069) (lf 94567060062252) (lf 6494001596149522546714) (lf 3825410069)) (node (lf 101717107859607) (lf 963869282075574318) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400518164) (lf 9298239993616737894484) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9224480056518695862450) (lf 138001460723774) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6375858191) (lf 100064618463286) (lf 792723700545093668) (lf 6375858191)) (node (lf 16980091067) (lf 8855274923874838855732) (lf 16980091067) (lf 16980091067)) (node (lf 51133398212635) (lf 1130494775464869902) (lf 51133398212635) (lf 51133398212635)) (node (lf 2089087) (lf 891789698207891468) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1187973) (lf 3309881) (lf 882783598464761870) (lf 1187973)) (node (lf 1417261) (lf 1035947770123173978) (lf 8191327250706466537534) (lf 1417261)) (node (lf 56630687948871) (lf 9372026953419035902006) (lf 56630687948871) (lf 56630687948871)) (node (lf 1974503) (lf 124804905271322) (lf 1974503) (lf 1974503))) (node (node (lf 11879587985) (lf 3457381) (lf 7674566193072293806102) (lf 11879587985)) (node (lf 12550824083) (lf 8486340038001930223660) (lf 12550824083) (lf 12550824083)) (node (lf 44535523106831) (lf 8486484170782192386124) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584210991) (lf 1130512369932877872) (lf 7584210991) (lf 7584210991))) (node (node (lf 1269787) (lf 1135001673023848492) (lf 882790195534528538) (lf 1269787)) (node (lf 3825655861) (lf 963872580610506798) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587159) (lf 8855473103149164445786) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443547829) (lf 124808529150032) (lf 16443547829) (lf 16443547829))) (node (node (lf 8338730055520019054755) (lf 981886982274367546) (lf 8191210143922015158310) (lf 8338730055520019054755)) (node (lf 1040447) (lf 1135006070466002996) (lf 1040447) (lf 1040447)) (node (lf 68725718605901) (lf 1022431474152505358) (lf 68725718605901) (lf 68725718605901)) (node (lf 3195139) (lf 6124994650483552600078) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 6936696425724523053070) (lf 1335429)) (node (lf 56628540153895) (lf 1026932874152804428) (lf 882802290162434096) (lf 56628540153895)) (node (lf 4228325409) (lf 8855473082258443518004) (lf 4228325409) (lf 4228325409)) (node (lf 139652943790294) (lf 1130507970007253012) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 11476787339) (lf 3211591) (lf 7010483405318030360596) (lf 11476787339)) (node (lf 130304812884109) (lf 1135039056419192944) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027399365) (lf 8855392020763685584954) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 1130517866417356832) (lf 811083) (lf 811083))) (node (node (lf 10182981044251920580612) (lf 3482023) (lf 7674692293861860409366) (lf 10182981044251920580612)) (node (lf 103916265447573) (lf 8043735273822407524396) (lf 103916265447573) (lf 103916265447573)) (node (lf 1080978823225868432) (lf 1135024762163740750) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16174948529) (lf 138001058070584) (lf 16174948529) (lf 16174948529))) (node (node (lf 12684894357) (lf 131950321729582) (lf 7010591498306157215776) (lf 12684894357)) (node (lf 105016045559979) (lf 1135023662652096558) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076798002144061571270) (lf 1022399588180606988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023609) (lf 7010438364923710062604) (lf 2023609) (lf 2023609)))) (node (node (node (lf 303109) (lf 3227941) (lf 6936768483318561112078) (lf 303109)) (node (lf 3825541159) (lf 131950455947342) (lf 882806688208945208) (lf 3825541159)) (node (lf 4765294659) (lf 8855355989767643299894) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 1130500273559961622) (lf 1876195) (lf 1876195))) (node (node (lf 13758734477) (lf 3424597) (lf 7969822183543728963604) (lf 13758734477)) (node (lf 1450033) (lf 1080958476085477420) (lf 1450033) (lf 1450033)) (node (lf 981896882577490058) (lf 9371972912422530613306) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056363) (lf 1022431475628900388) (lf 2056363) (lf 2056363))) (node (node (lf 118209782145171) (lf 3539325) (lf 7969930271034297679894) (lf 118209782145171)) (node (lf 30239992635415) (lf 8855464070661142249516) (lf 30239992635415) (lf 30239992635415)) (node (lf 8043744303020015894674) (lf 9371909876321398472788) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007251) (lf 103360737542204) (lf 2007251) (lf 2007251))) (node (node (lf 4228128783) (lf 1035926879268028468) (lf 7969876233336327274528) (lf 4228128783)) (node (lf 33539064504365) (lf 7527091336166825705524) (lf 33539064504365) (lf 33539064504365)) (node (lf 1777879) (lf 124803965747212) (lf 1777879) (lf 1777879)) (node (lf 2072701) (lf 7305703363693911605260) (lf 2072701) (lf 2072701)))) (node (node (node (lf 204805) (lf 3457327) (lf 7674692289463813898254) (lf 204805)) (node (lf 3959791659) (lf 1026938371710943318) (lf 8191327249606954909756) (lf 3959791659)) (node (lf 125907840311491) (lf 9298122883533751631926) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012121219142) (lf 1022405086678351898) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 3288473613) (lf 3473755) (lf 7231817313704694988822) (lf 3288473613)) (node (lf 1466419) (lf 7527091331768779194412) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 8412670172889455689804) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177901) (lf 137999850111014) (lf 16175177901) (lf 16175177901))) (node (node (lf 5973155865) (lf 918828890909671468) (lf 7010555466210603302938) (lf 5973155865)) (node (lf 105015642841239) (lf 1080962874132037678) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704738771141) (lf 8855419057754612645974) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566517) (lf 1022431477776384068) (lf 8389566517) (lf 8389566517))) (node (node (lf 10551960982613441822734) (lf 1035927978913873974) (lf 8191210142822503530532) (lf 10551960982613441822734)) (node (lf 16980091053) (lf 7822338320538517733428) (lf 16980091053) (lf 16980091053)) (node (lf 104576584816600607743361050) (lf 1130504671069667342) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204310257855) (lf 999876089399181324) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1253521) (lf 3473723) (lf 8191246159524894654478) (lf 1253521)) (node (lf 33538124849165) (lf 1135026961925505114) (lf 8191246189211708604484) (lf 33538124849165)) (node (lf 963880284776317062) (lf 7896125300132025040954) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892521) (lf 1022408385615937568) (lf 1892521) (lf 1892521))) (node (node (lf 1204243) (lf 3408231) (lf 7305658333195195957270) (lf 1204243)) (node (lf 29140480991253) (lf 918828887218683948) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644900102929465414) (lf 8855464088253328293964) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735119) (lf 96763667775536) (lf 8523735119) (lf 8523735119))) (node (node (lf 6107389979) (lf 98964972404782) (lf 8191327230915257237530) (lf 6107389979)) (node (lf 101717107974297) (lf 1080966172666970158) (lf 101717107974297) (lf 101717107974297)) (node (lf 52232641372183) (lf 9372026973210245202010) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800663) (lf 1022439175700070488) (lf 8523800663) (lf 8523800663))) (node (node (lf 55528894341157) (lf 1035930177802911802) (lf 828759094633889840) (lf 55528894341157)) (node (lf 4228341807) (lf 8412670159695316156468) (lf 4228341807) (lf 4228341807)) (node (lf 1567320846287667276) (lf 124804099964942) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 3416479) (lf 7231799294908138962958) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335431) (lf 3277077) (lf 7674566188674247294990) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 1080976069681348684) (lf 936845485690978352) (lf 88859811120682653817520134)) (node (lf 516129) (lf 9372026952319524274228) (lf 516129) (lf 516129)) (node (lf 14564335777) (lf 1022431474555158548) (lf 14564335777) (lf 14564335777))) (node (node (lf 7453250302387237781643) (lf 3457357) (lf 720657310414012436) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 1144046255204073479) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712329) (lf 8486466146488078221370) (lf 1712329) (lf 1712329)) (node (lf 1958125) (lf 137999447457824) (lf 1958125) (lf 1958125))) (node (node (lf 12147925139) (lf 3473779) (lf 7231979443291280621590) (lf 12147925139)) (node (lf 103915996881045) (lf 9298113870836938735660) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107619411) (lf 1144034160575987790) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 1130507972691607612) (lf 958547) (lf 958547))) (node (node (lf 87971266199692) (lf 139646903238702) (lf 7231970441589584003104) (lf 87971266199692)) (node (lf 103916399583387) (lf 1135024762163740718) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798002144061472918) (lf 1022408384273760268) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443449529) (lf 6493974566855176880140) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1351813) (lf 3211559) (lf 7674638246268285353998) (lf 1351813)) (node (lf 11342766245) (lf 963886877550231636) (lf 972878680756518968) (lf 11342766245)) (node (lf 13624729795) (lf 1026920777310126134) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 855766399216762902) (lf 1876069) (lf 1876069))) (node (node (lf 5301985295) (lf 3473751) (lf 7674692292762348781588) (lf 5301985295)) (node (lf 3288719377) (lf 6862999537914772619308) (lf 3288719377) (lf 3288719377)) (node (lf 42336231399437) (lf 9298239979323086733370) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194661) (lf 1022418281623388198) (lf 7584194661) (lf 7584194661))) (node (node (lf 963870386017198214) (lf 3441023) (lf 6493974574551758274586) (lf 963870386017198214)) (node (lf 93696104730989123407757334) (lf 9298194935630231552044) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133264076869) (lf 9298140914424935563348) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023635) (lf 1022424880303865918) (lf 2023635) (lf 2023635))) (node (node (lf 4228079639) (lf 1135006071070359604) (lf 8191246169420499304480) (lf 4228079639)) (node (lf 8389107765) (lf 9297978767246163886132) (lf 8389107765) (lf 8389107765)) (node (lf 1777877) (lf 1022399588314824718) (lf 1777877) (lf 1777877)) (node (lf 8389500989) (lf 7674674273965792755724) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 598041) (lf 3424565) (lf 7305766415188206534670) (lf 598041)) (node (lf 3959775267) (lf 1080981567239487574) (lf 882809986743828542) (lf 3959775267)) (node (lf 7822338331541218279556) (lf 9298140897932261146678) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 846761398985261082) (lf 16040911015) (lf 16040911015))) (node (node (lf 5436219409) (lf 3244381) (lf 8191048005539336503318) (lf 5436219409)) (node (lf 12282405043) (lf 8855256905078282829868) (lf 12282405043) (lf 12282405043)) (node (lf 1062963875027697860) (lf 9371900864724097204300) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16980484301) (lf 1022420481317765168) (lf 16980484301) (lf 16980484301))) (node (node (lf 14563877015) (lf 963864887317676076) (lf 828747000005984282) (lf 14563877015)) (node (lf 135801968320663) (lf 981884780365135918) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098997070630109380) (lf 8855473100950141190230) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2072821) (lf 1022431477910601798) (lf 2072821) (lf 2072821))) (node (node (lf 1319057) (lf 1135007170716205110) (lf 6936768496512700645414) (lf 1319057)) (node (lf 4228341807) (lf 8486421107193269551156) (lf 4228341807) (lf 4228341807)) (node (lf 122610245001371) (lf 855762001170251790) (lf 122610245001371) (lf 122610245001371)) (node (lf 1148555360443547838) (lf 6493920524759159963662) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1646745) (lf 3375425) (lf 8191327224318187470862) (lf 1646745)) (node (lf 97318390292645) (lf 1080989263820882020) (lf 972885277826285636) (lf 97318390292645)) (node (lf 1035945575395639430) (lf 8855355991966666555450) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876169) (lf 1022418281220735008) (lf 1876169) (lf 1876169))) (node (node (lf 10134659219) (lf 3539303) (lf 6936768487716607623190) (lf 10134659219)) (node (lf 33538661720085) (lf 8412634126500250615852) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712209) (lf 9298194953222417596492) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 1022439173015715888) (lf 17114734831) (lf 17114734831))) (node (node (lf 14698111115) (lf 112159112134702) (lf 7010501426313609642016) (lf 14698111115)) (node (lf 12416622761) (lf 954875276826345518) (lf 12416622761) (lf 12416622761)) (node (lf 122610110882003) (lf 9298240002412830916708) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986667575) (lf 5682236762817187397644) (lf 7986667575) (lf 7986667575))) (node (node (lf 99517413499043) (lf 1135009369605242938) (lf 7305757426680649449520) (lf 99517413499043)) (node (lf 69823216672815) (lf 8043744285419708792884) (lf 69823216672815) (lf 69823216672815)) (node (lf 6376087639) (lf 1022399588717477908) (lf 6376087639) (lf 6376087639)) (node (lf 3178761) (lf 8191029986742780477454) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 286731) (lf 3326217) (lf 7231817309306648477710) (lf 286731)) (node (lf 125906229502117) (lf 112159246368844) (lf 7231979457584931782704) (lf 125906229502117)) (node (lf 139650796044470) (lf 8486484157588052852788) (lf 139650796044470) (lf 139650796044470)) (node (lf 6376054863) (lf 1022408384810631188) (lf 6376054863) (lf 6376054863))) (node (node (lf 1812045835) (lf 3178821) (lf 7010438369321756573716) (lf 1812045835)) (node (lf 103915728511141) (lf 1144039658738401380) (lf 999913472794525776) (lf 103915728511141)) (node (lf 5436416069) (lf 1035930175722340410) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 1022421579755667488) (lf 909421) (lf 909421))) (node (node (lf 12013723795) (lf 3506539) (lf 8191147084731138834454) (lf 12013723795)) (node (lf 103916265447603) (lf 954857684640317484) (lf 103916265447603) (lf 103916265447603)) (node (lf 12396716465226540187664) (lf 981901273039798350) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13577312605488510795824) (lf 1022421581366280248) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805797013) (lf 116557292929070) (lf 6936768493214165762080) (lf 10805797013)) (node (lf 32439015923739) (lf 1135019264605519918) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311441649815) (lf 9372081023002843512934) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 7674485122781442850828) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335443) (lf 3277079) (lf 6789149494732342476814) (lf 1335443)) (node (lf 1035920284480454790) (lf 116557292929102) (lf 846777891189915704) (lf 1035920284480454790)) (node (lf 499761) (lf 9297996782744185028662) (lf 499761) (lf 499761)) (node (lf 122060287901856) (lf 1022405086409916438) (lf 122060287901856) (lf 122060287901856))) (node (node (lf 9887797121270128132100) (lf 3457359) (lf 6936768486617095995412) (lf 9887797121270128132100)) (node (lf 34637904994319) (lf 1144052852877934716) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107553867) (lf 8486484160886587736122) (lf 6107553867) (lf 6107553867)) (node (lf 1958115) (lf 846766896543399972) (lf 1958115) (lf 1958115))) (node (node (lf 7822230218758660702340) (lf 3219847) (lf 8191210135125922136086) (lf 7822230218758660702340)) (node (lf 9002839869819446395028) (lf 9298122878036193493036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916739) (lf 1135033558256894030) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 1130512370738184252) (lf 811091) (lf 811091))) (node (node (lf 2214813719) (lf 98964972617780) (lf 7305766425083811184672) (lf 2214813719)) (node (lf 9224227824150619963546) (lf 1135032458745249838) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1549287205854937112) (lf 1130507969470382092) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 1040507) (lf 7674566187574735667212) (lf 1040507) (lf 1040507)))) (node (node (node (lf 319495) (lf 3391789) (lf 7010591488410552565774) (lf 319495)) (node (lf 12416524453) (lf 1035944471588290644) (lf 8191210156016643063868) (lf 12416524453)) (node (lf 55530505183301) (lf 8412670160794827784246) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676901) (lf 1130512368188047382) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597698182) (lf 3227993) (lf 855765299235373076) (lf 9597698182)) (node (lf 132503030833297) (lf 8043591158634331406380) (lf 132503030833297) (lf 132503030833297)) (node (lf 51132727140365) (lf 981896874993238092) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315693645) (lf 1130507971215212582) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825410071) (lf 3277185) (lf 7674566195271317061658) (lf 3825410071)) (node (lf 105015777091751) (lf 837768490630152238) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762089264516544363790356) (lf 8855473099850629562452) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1859795) (lf 972881979761164350) (lf 1859795) (lf 1859795))) (node (node (lf 4228046863) (lf 1144013270459334708) (lf 6936768495413189017636) (lf 4228046863)) (node (lf 139100906021045) (lf 8043618184630142189620) (lf 139100906021045) (lf 139100906021045)) (node (lf 1777817) (lf 1130491476929937422) (lf 1777817) (lf 1777817)) (node (lf 139105000128700) (lf 7969876222341210996748) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 1253511) (lf 3473719) (lf 7305793436785970806798) (lf 1253511)) (node (lf 12550758563) (lf 1144031962157006934) (lf 936853182272372798) (lf 12550758563)) (node (lf 1630279) (lf 9371972910223507357750) (lf 1630279) (lf 1630279)) (node (lf 16175128805) (lf 1022425977399590938) (lf 16175128805) (lf 16175128805))) (node (node (lf 10805715085) (lf 3375461) (lf 7010483406417541988374) (lf 10805715085)) (node (lf 12282388643) (lf 7822257251347178405932) (lf 12282388643) (lf 12282388643)) (node (lf 1062963875027648652) (lf 9298122895628379537484) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584211047) (lf 882802292242808880) (lf 7584211047) (lf 7584211047))) (node (node (lf 14563942553) (lf 1035922481355735084) (lf 855768597770256410) (lf 14563942553)) (node (lf 9076653869361651826838) (lf 918836583665713198) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098997070629994644) (lf 8855464095949909688410) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16980549845) (lf 138001997594694) (lf 16980549845) (lf 16980549845))) (node (node (lf 11476983971) (lf 102263641718842) (lf 7305766428382346068006) (lf 11476983971)) (node (lf 8523341879) (lf 981883680853704756) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956382669815962) (lf 1022425976594284558) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1024113) (lf 666610816350584846) (lf 1024113) (lf 1024113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260685) (lf 8191048001141289992206) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 963882479503720524) (lf 7305793455477668479024) (lf 8412526040113556504708)) (node (lf 139650796044470) (lf 8855464075059188760628) (lf 139650796044470) (lf 139650796044470)) (node (lf 17114587355) (lf 846758100450377748) (lf 17114587355) (lf 17114587355))) (node (node (lf 11476770955) (lf 3293509) (lf 7674539170375017906196) (lf 11476770955)) (node (lf 130304812916909) (lf 1135033558995271782) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399367) (lf 7896161328929044070458) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 1022425977802244128) (lf 892971) (lf 892971))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 828744800982728726) (lf 7748434236364146507923)) (node (lf 103915996995733) (lf 1135001672419491884) (lf 103915996995733) (lf 103915996995733)) (node (lf 14027432081) (lf 981902372551442510) (lf 14027432081) (lf 14027432081)) (node (lf 16175177937) (lf 1130512370469748792) (lf 16175177937) (lf 16175177937))) (node (node (lf 12684845205) (lf 125353251864622) (lf 792721501521838112) (lf 12684845205)) (node (lf 94905178115550791936065562) (lf 138546787237934) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122609976533143) (lf 1022395190134030348) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781943) (lf 7231790286609372577804) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1089541) (lf 3522847) (lf 747675609643401230) (lf 1089541)) (node (lf 1384489) (lf 125353386082382) (lf 7305793459875714990136) (lf 1384489)) (node (lf 466977) (lf 7896125297933001785398) (lf 466977) (lf 466977)) (node (lf 843875) (lf 1130494776001740822) (lf 843875) (lf 843875))) (node (node (lf 112711552835723) (lf 3244369) (lf 8191147083631627206676) (lf 112711552835723)) (node (lf 91277957943850287122169870) (lf 963864884029014060) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 8486529196882861523002) (lf 13758980235) (lf 13758980235)) (node (lf 1859787) (lf 1022424878559035428) (lf 1859787) (lf 1859787))) (node (node (lf 100615582834835) (lf 3441021) (lf 7674737329858134196246) (lf 100615582834835)) (node (lf 34638441930791) (lf 9298140892434703007788) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134419) (lf 8043744303011894837332) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 972880880249536572) (lf 2023669) (lf 2023669))) (node (node (lf 2214780943) (lf 963869285364187188) (lf 8191210140623480274976) (lf 2214780943)) (node (lf 4094124085) (lf 1135039055815114798) (lf 4094124085) (lf 4094124085)) (node (lf 14564384981) (lf 1130512367516958732) (lf 14564384981) (lf 14564384981)) (node (lf 2089211) (lf 6936768482219049484300) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1368199) (lf 3359023) (lf 7010609502809062080526) (lf 1368199)) (node (lf 1515689) (lf 1144030862511161428) (lf 8191246184813662093372) (lf 1515689)) (node (lf 97926681115941660810297348) (lf 8043744286519220420662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074083391570215076) (lf 124804636835862) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288473615) (lf 3359067) (lf 5903651740395191353366) (lf 3288473615)) (node (lf 131953275011216) (lf 9297969755648862617644) (lf 131953275011216) (lf 131953275011216)) (node (lf 100344827939107644646129676) (lf 1144026463994495052) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315497005) (lf 1022431475763118118) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972893717) (lf 810742499852582956) (lf 6936723453919357091866) (lf 5972893717)) (node (lf 135802102669479) (lf 981883680853491758) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530437) (lf 9372026969911710318676) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 1022439173955239998) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613844508694) (lf 954863185486839862) (lf 7674674287159932289060) (lf 10551960982613844508694)) (node (lf 12685058221) (lf 9297996781644673400884) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357961290) (lf 792711606386950158) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523800639) (lf 7969930265536739541004) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 1253509) (lf 3359035) (lf 8191237152325639897102) (lf 1253509)) (node (lf 33538393350181) (lf 1080983766262743130) (lf 999903577189875774) (lf 33538393350181)) (node (lf 98530627489893313900199942) (lf 9372080996614564446262) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175128777) (lf 1130525562596212762) (lf 16175128777) (lf 16175128777))) (node (node (lf 14027071633) (lf 3506533) (lf 720658409925640214) (lf 14027071633)) (node (lf 6863008549520194945170) (lf 8855274919476792344620) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232238784527) (lf 8855419052257054507084) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735143) (lf 1022431476434206768) (lf 8523735143) (lf 8523735143))) (node (node (lf 3959644179) (lf 1135001673158066220) (lf 8191237158922709663770) (lf 3959644179)) (node (lf 3825639465) (lf 981886979388424238) (lf 3825639465) (lf 3825639465)) (node (lf 52232775721031) (lf 9298194960918998990938) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443416757) (lf 1022439175163199568) (lf 16443416757) (lf 16443416757))) (node (node (lf 1351717) (lf 981886982408585274) (lf 6936804530807277813808) (lf 1351717)) (node (lf 34638576148527) (lf 1144013269854961716) (lf 34638576148527) (lf 34638576148527)) (node (lf 68725718556749) (lf 1130517865209397262) (lf 68725718556749) (lf 68725718556749)) (node (lf 3227907) (lf 6493929531958414721038) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 7010483402019495477262) (lf 1597573)) (node (lf 56628540203047) (lf 1026932874287022156) (lf 7969885249331675054128) (lf 56628540203047)) (node (lf 516153) (lf 9298194940028278063156) (lf 516153) (lf 516153)) (node (lf 14967054545) (lf 1022424877485293588) (lf 14967054545) (lf 14967054545))) (node (node (lf 13624270987) (lf 3260743) (lf 7231844334202947633172) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 1135039056553410672) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564270277) (lf 9298113878533520130106) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 1022435873407041568) (lf 811051) (lf 811051))) (node (node (lf 83418980840614172431630340) (lf 3359091) (lf 7969840199041750106134) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 8412670155297269645356) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 1144031961552699470) (lf 1728595) (lf 1728595)) (node (lf 1085498367919390896) (lf 1130525564609478712) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12684894349) (lf 131950455947310) (lf 7674674284960909033504) (lf 12684894349)) (node (lf 105016045559963) (lf 1144030862041055278) (lf 105016045559963) (lf 105016045559963)) (node (lf 8191327264458147414166) (lf 1022401787203895308) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577667257) (lf 7231799293808627335180) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 565253) (lf 3260709) (lf 7010555459613533536270) (lf 565253)) (node (lf 3288670245) (lf 138547391594574) (lf 891813887463702584) (lf 3288670245)) (node (lf 13356277955) (lf 9298077847537477845046) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 846759199962005526) (lf 1892579) (lf 1892579))) (node (node (lf 7527046280383705464964) (lf 3490133) (lf 828743701471100948) (lf 7527046280383705464964)) (node (lf 3288719405) (lf 1135001672419229740) (lf 3288719405) (lf 3288719405)) (node (lf 1679437) (lf 8855473085556978401338) (lf 1679437) (lf 1679437)) (node (lf 1663147) (lf 1022435873675477028) (lf 1663147) (lf 1663147))) (node (node (lf 819738705199775878) (lf 3359103) (lf 936831192039817238) (lf 819738705199775878)) (node (lf 34638307581975) (lf 9298185928430976794668) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 8412697198885266473044) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 124807186972732) (lf 2007219) (lf 2007219))) (node (node (lf 6375612431) (lf 1035926879402246196) (lf 882793494069411872) (lf 6375612431)) (node (lf 68723570860085) (lf 8043600170231632674868) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564384969) (lf 1022439170599796748) (lf 14564384969) (lf 14564384969)) (node (lf 8389566557) (lf 7674638245168773726220) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 204817) (lf 3506479) (lf 846754801445732366) (lf 204817)) (node (lf 3154468899) (lf 1026938371845161046) (lf 999902477678247996) (lf 3154468899)) (node (lf 125908377182403) (lf 8412697182392592056374) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219110) (lf 1130491477735243802) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5435957261) (lf 3490139) (lf 7305604289999667413014) (lf 5435957261)) (node (lf 3691421747) (lf 7896026213243641315372) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 8486457149184428113996) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484325) (lf 1130525563401519142) (lf 16980484325) (lf 16980484325))) (node (node (lf 10268893333) (lf 918828891043889196) (lf 7231916395095520575514) (lf 10268893333)) (node (lf 100617327796375) (lf 1135006070465789998) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307415701) (lf 9298140915524447191126) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852564565) (lf 1022435875822960708) (lf 7852564565) (lf 7852564565))) (node (node (lf 1318945) (lf 1080963975053443126) (lf 891802892347424804) (lf 1318945)) (node (lf 1135011022429913260) (lf 7896125296833490157620) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 104576584825607806998102042) (lf 846754801915494414) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140203773386943) (lf 5534689832924518449166) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1384593) (lf 3506491) (lf 7969930266636251168782) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 1144034161046044762) (lf 7969930296323065118788) (lf 90673421238059478307651620)) (node (lf 1035937878814244998) (lf 8043699252721969889338) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1974501) (lf 1130494776672829472) (lf 1974501) (lf 1974501))) (node (node (lf 1543675923) (lf 3424615) (lf 747680007689912342) (lf 1543675923)) (node (lf 33538930286629) (lf 7822338316140471222316) (lf 33538930286629) (lf 33538930286629)) (node (lf 100949364644900102929465358) (lf 9298185946023162839116) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735087) (lf 124806381666352) (lf 8523735087) (lf 8523735087))) (node (node (lf 12550627475) (lf 100064618266670) (lf 999883785980575770) (lf 12550627475)) (node (lf 12416639157) (lf 1135009369000722478) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215151174) (lf 9372081016405773746266) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800631) (lf 124809468690524) (lf 8523800631) (lf 8523800631))) (node (node (lf 88253503491431971867082756) (lf 1035930177937129530) (lf 8191183127821809025072) (lf 88253503491431971867082756)) (node (lf 69823216705583) (lf 8855392017465150701620) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826911) (lf 137998239498254) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 7305586271203111387150) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3293461) (lf 720654011879129102) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 1135019265209892940) (lf 8191291214212866113584) (lf 88859811120685952419553286)) (node (lf 4094107697) (lf 9372080995515052818484) (lf 4094107697) (lf 4094107697)) (node (lf 14899937488) (lf 1022435872601735188) (lf 14899937488) (lf 14899937488))) (node (node (lf 1155085) (lf 3490125) (lf 6493992585651732906004) (lf 1155085)) (node (lf 8707709974640019669132) (lf 1144046255808168048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1777865) (lf 8855401027962940342330) (lf 1777865) (lf 1777865)) (node (lf 1941731) (lf 1022439171941974048) (lf 1941731) (lf 1941731))) (node (node (lf 14295408787) (lf 3539315) (lf 7305766419586253045782) (lf 14295408787)) (node (lf 134702322458773) (lf 9371900847131911159852) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107586627) (lf 1080989262411497550) (lf 6107586627) (lf 6107586627)) (node (lf 958515) (lf 882808887701962812) (lf 958515) (lf 958515))) (node (node (lf 103364831690900) (lf 139647037456430) (lf 7674692299359418548256) (lf 103364831690900)) (node (lf 105015911276699) (lf 1035947767908483118) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798001593970114710) (lf 1022413881831981068) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1777849) (lf 6789122472035066576908) (lf 1777849) (lf 1777849)))) (node (node (node (lf 1613957) (lf 3227943) (lf 7969786151448175050766) (lf 1613957)) (node (lf 11879653543) (lf 981901275925528660) (lf 999900278654992440) (lf 11879653543)) (node (lf 14161600707) (lf 1080963973643878454) (lf 14161600707) (lf 14161600707)) (node (lf 13134604257418382426180) (lf 1022421579084578838) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 81605370723237347941498886) (lf 3490135) (lf 7969840197942238478356) (lf 81605370723237347941498886)) (node (lf 7583703087) (lf 7527082324569524437036) (lf 7583703087) (lf 7583703087)) (node (lf 51132458688525) (lf 9372026955618059157562) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389533805) (lf 846767996055027750) (lf 8389533805) (lf 8389533805))) (node (node (lf 963870385950048390) (lf 3473791) (lf 6789122479731647971354) (lf 963870385950048390)) (node (lf 93696104730988573316399126) (lf 9371981911925203976236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133264076821) (lf 9371927890719907987540) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023603) (lf 1130511271360757822) (lf 2023603) (lf 2023603))) (node (node (lf 6375563287) (lf 1135006071204577332) (lf 936836689597956128) (lf 6375563287)) (node (lf 8389107757) (lf 9371765743541136310324) (lf 8389107757) (lf 8389107757)) (node (lf 14564368537) (lf 1130485979371716622) (lf 14564368537) (lf 14564368537)) (node (lf 8389369917) (lf 828739303424589836) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 598057) (lf 3473717) (lf 7674701296663068655630) (lf 598057)) (node (lf 3959775243) (lf 1080981565829988359) (lf 8191237178713918963774) (lf 3959775243)) (node (lf 8412634141899923931268) (lf 9371927874227233570870) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 1022420479841370138) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956877) (lf 3277149) (lf 6125039690877872898070) (lf 9731956877)) (node (lf 12550840499) (lf 9297978762848117375020) (lf 12550840499) (lf 12550840499)) (node (lf 936861435992506508) (lf 8043744298613848326220) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16980484269) (lf 1130506872374657072) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805780629) (lf 981879285692973100) (lf 7010609509406131847194) (lf 10805780629)) (node (lf 7010591510958326464662) (lf 1026920777309929518) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 972894631594852500) (lf 9298194958719975735382) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2007269) (lf 1130517868967493702) (lf 2007269) (lf 2007269))) (node (node (lf 2617548835) (lf 1144014369836744758) (lf 792724800056721446) (lf 2617548835)) (node (lf 516155) (lf 8855355988668131672116) (lf 516155) (lf 516155)) (node (lf 1126021967331868874) (lf 1022421578547707918) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1148555359906676926) (lf 7010429358823966933006) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1646761) (lf 3408193) (lf 999877188910809102) (lf 1646761)) (node (lf 103915728511147) (lf 1080989263955099748) (lf 999906875724759108) (lf 103915728511147)) (node (lf 1646665) (lf 9298077849736501100602) (lf 1646665) (lf 1646665)) (node (lf 1876137) (lf 1130504672277626912) (lf 1876137) (lf 1876137))) (node (node (lf 10403094675) (lf 3359083) (lf 7010555464011580047382) (lf 10403094675)) (node (lf 64324987297813) (lf 8486421102795223040044) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843434573) (lf 9371981929517390020684) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718439) (lf 1130525564072607792) (lf 17114718439) (lf 17114718439))) (node (node (lf 14698373275) (lf 112159246352430) (lf 7674584212968361459744) (lf 14698373275)) (node (lf 12416622745) (lf 963882476215304238) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748119) (lf 9372026978707803340900) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089207) (lf 5903597691702104670220) (lf 2089207) (lf 2089207))) (node (node (lf 125905692565667) (lf 1135009369739460666) (lf 7674692308155511570480) (lf 125905692565667)) (node (lf 8523341879) (lf 8486466143189543338036) (lf 8523341879) (lf 8523341879)) (node (lf 69825364451407) (lf 1022401787740766228) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211529) (lf 5903651735997144842254) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p38535 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f5c76353e18f5e1ecc3f18cb507ba2ea29ebc0471e8a369c756848b0062035c0ef806103f239de41987fe9ce71ecc1bd81650f5e39ec7394cd58d02093c33b8f4d0f5e1aa43d993d70e2e4f7c0b2837b1cf633541198e73880e3b8a66ac24f0d024f7c0b0816506fe1e7c66a8237086239cc9868e7699ab1ec43a187311c163bcc2b08ef90a7e335273dc41b083a39ea9efc7af27b54f761158ec6a7b71f8c28993baa7af19b4340824f06d60eb43d787a30f664f5c1eb83770fc632d459c8c671af609541ed82db0ef6085419c838927b34a9443153d78f5e0b1c9ea93bf0f5e1ecc1bd84070fc632d46338d7b07b6085476353d5809e4b4c113837b002a4ba29e9c5ad1007018440188c899ab34dc2f6850d19a94f3e9e78800a7a3122c0a985ad0a12231c9e7c921115d4f261638080a77f1f8c9dd4835924220d29ddca85150e02027a6d3c90322062c3d78d810f6632cc9df8a8315024f347448da71e9a10c477193bb0e2a33dc2638f44a79b1ebc3d9840aa797039404053c98f5e36043d98cb3277e1ec46b481750816398a9e3c51301014f162f48d42a78724fc47c9392a78305a404053bf87ee2e9a9dec5ff1a294eee35986a90a1a1c5c271824d0d0203a40cb80810b8e18a29dcc25507720e323e5c7ad0f954ede1c693b10bad159e1b48361020a056c09c455f8abe1cd42b353b5887e10dc2ae529f87924a7a9d9c2ed05d64d429d8c879110a23629d7c7af0f0e1bfc3ed53958efa4e52992c7b126494eb63d693249177248c45d53ab8a4a177a480c6eb09fe1a6c48084f4a753239445453a781e202029d2c88510f14e8e32b93a190ce23e648a88f8a65f1a6c9978874a73f1be405e82b7055d4e7695b8928a65b1eac1ed932ca5871eac1ef817527360e2c34c92c2a7370f7c94b48a19272228299cc62f26714e6607180c2a72f1abc3a385e4a72b04ac19f539388da19529c8c3cd0f661f229c7c6d10f894e3649c887ca7170b942065389893202029aac4ad0a4a1792949c7b325220ea494982eb05da4d529c3c80300c14a463d986b704ce09a49484901920224b4451486d91c621b29c2c51d0af11fee3fd8844a707241434d53818dfa1f629bfc7c70e6a177a9bec46d20e94d4e3d9874b05d60bb49a985e6a6f71ecc2f0874b07551fd63fa892aa6f3116c26e5369a6d222ea9bac6e126e94dde13183c926eb02d414e53739272233a9b8c7670f8d4dbe1e687b325591f7e37e87dea6db041409f536b8ece158298ec5270a5200b22ced31d109d0b3e12682c885970b3c03b82ca8b2f167439e8596a6d3248c49e46598c5e19629b3c7890fb14d9631b863b044d4d8e46788ff0b9e1c9c34d53618ff623fc34d535f8d360ab4480892d10a14d763e0935b8d3624a449c88fe91af08fc16447f78fee235a9acc0b5053d4d5e49688d0a6ab12cc9a9c4b100594d4625784ab00594ad695a88d0a69f026c220810d00594d3699f893ca69718e431d802c913b245444e5349825615ea9a3c51b0bd2173a42cc6350db64baa3fcc7f910b14cce3d3825326654d1620f8338a687195c9a0c853267f248c47b533d84b20ab299dc25305720ab294ed29d0d354ce62368658a66f23e448a88bca66b03a4168533387d60adc3e9931705594cc634d88d5265f2454482532d85b60e22995c25905b60e42994c15d026d4c9e28c8576a64b1d9c3e1532384b20afc15653218a3a129c2eb531f919e4c7649c8928a637245442a53198f4e09641fb82b30fa64c5e42a8915127d4c5606380c5004201d409c531381fa049a988c04f0449200e4858802a61f10dc23b465d809e1974113530d807a08f40f0820c86570d241c0432186421cdc195530b8a561782984c10302021d32983c2df07454c1609b879102714c0e16e8362a603123c28a52ff8c361c5a97ec6190c3645ca2a7c10d0a9e176c29a52fb8076058404052e58cc6124c97252f98eda0c9297bc1e104154bd63b18324a5e70c943b7864908c14bb602892eca5e318d431c845ea37308fc11e8298a36346c42418481236546c68dc848723614bbe74784831d254bb621e8474a51b4a3423d848d091e1372975c7b304c61ae2000c0090002150c22552e5809e4b92974c04f04820202973c5dd0d714b96114802b08f14b8e028849301014b86334820ca5bf0a3416952dd8c6e1ebc3c3874ca5b70e0496cc76306514b5e0c3818b06514b560c98197065120ce4938832a5a7013c11f822a9127249444952d18c46187c0ed81dd259f142c04052cd90e224b441552cb8f4a4b1c2e9838b119e1c7c964c7fb12521f02963c7a510de21dc3fd87f71252235c2e885d30e3a1a343e052c587ea02f40e852c38e561752960c7a70eee0ffc3e952bf893a020295ed2bb0f8224a43fd886f122e0e2434b872ca5771a24347872d07124ae648d892310e54ade49c886ea56b1fd449d528fa51e179a950c62d0eb21b2495052b385be0ca2958c7910e994abe3d884ad0bc94ab636e87c8a55705d41c852a98256073a953c63508b6193a952c92d10e14a8e16c8388a54307d4321529f84c60e9a94ec92d12014a6e3d4851b0bd6173a94cc437091a1d7c3b08460a52f1ea40ba838c926f24e449b47cb8ece1f2a94ac7f712814a4e2f2874b07514a462f2928f8a6214cc016528d887a11f2945c78b0fc14a2603a807b05a5) (ReplayFast.packedGroup 6 0x1440278f0f06663b32701c5a113c2274c4ea89cd0dde17fc2da89d10a3a11b474e497780960144027804d0e8a1ce44bb83651c063cb47828ddb1d863c9c71d83331c1713b44e64e0387661ebc3d98e0292ef1ebc3d9879f12ee0ecc701c7e3140525de3a1804d00a21ce42cd804b1e5a3ccc6ed8f271c7613b42b98a28901727cc1fb86830c7a1a04405851312ee380c3a1801f0e62143422f855c9c071ce439887a10e864bec2b0497790161c543418e0b0f621ebc701804b009e1f8c53c8a51133e17ac4bb4e038e721cc43d0863d01024bec0a0816502b6380c28684649c07380c71480f700663a647718e8c9c171ce4398880b0f421c54341863d0a1a119476a808125f605040ad84311de638d47748e0b01ee3bb601b8ee38a8238bc08a8ed7918a206649388189dab1ebc3f18431144a29442248ee89d8f2b441db8af29c5f12242d64deba7d21ffa405c5130f3e1c5434185c70c2e16d474492e3009a012c717880b1c6a394c6df8e47054a13cc4c1480b8096202c6f58ec71bf5202e717804d0e721d1402783651daa3b1c78b880b1dfd3b1e2ba8ec69dab013439c8745009e0d94776880b1e1d3b1e3d887af1452299c2ff8a529c5f013c025804d1b9a38bc7668ed70aea13cc51449779df237dc1528ed490170ccc152897687ef1a0c4f986810f621ebc39c86a90e620fdc38b880b0f423b1c744c5c7278d202e40587af0f663a1466083eb16ed3a161f083dd17652196491886490170fdc336868313e61a04744880b1d093a2635483f727ad3a163cf862d0f621ebc3d187430e721ecc04092e325d2013453a8aa713fe2a3c2cd86ef0ee6299474285fb0a3a0ddc3e989bf127a0b646d3c7591237248c48d872c901705941bd880a967b24844634813924a204a405c7af0f66101c77184311d110fde336868313e61a043d787390f661cc438a83f70f424ccc59e806700ea05040b2816102b60dec9ea82c9080e4f747a58f451d12390470a848b01b603dc40582871e99202e70a8033008e09b431e8ead277e08c414680611b4e1ffc493880b103202a479f8114a7ab0f841f38c269cf71dcc377859b0b3217dc23387d3269a195259ec6830cda1ce439887a126661c543d98b3d06ee4b4c74293d519722ddc61383eb1cf54f569698e850102038c07680e901921ebc3d9840705e218f41f093dd1e963d147448da71bc2011c245842902a600c40428f1d06260c547568e15046201843ff892710162064051811b1e7f12dc224853708ca3cfa742c7af0f66101c547899b13ba0fac7424b3d8e2a18b43d187430e721ecc59e808125c601344ff8a8f133626fc2cd86ef0ee60fac12c83af05b2299451c838927264f0e47c8874967b18f43d982c701da0f5c1088b3d15e22f3c0fa83bb1d552cf63d983d70f460f849e18b3d156e2b3c377877304b20ebc16c838910f2221431389430bee1f4a9e1c3e10f5e1ecc9f053338c7a1ebc3d98cc1154e4f0c04082c7168a0ec49ea837726654f563d787b319822ecc1ee8d87154e39ec63753c38f5e2ecc6c387b3198201d41bd93d518de101c1ee8e84a6670f5c1088c1f03ea3aaa74ec7790aee4cdc32a43f78d021a0c3d783f7154e4f7c3cf87150b8e16f40408d5101d21ebc3d88d770d66138c74e8f158bd234121fbc79f0cda1a0c4f9862d0d021ec42e385b5277a4ccc78a87750f461ecc02789ff151e0fdc37787d3278628e278ad3df1e294fae45693e9924e202a78ac7af0f663c5473f841727cf102c7444f158f5e1ecc217841d1e13102c7844e9d9e2a10bc74e53338f5e1d1439c87b314ca357c04086ef0ee60b1c5938b9d2666085c1098c5527cb102c1b053bda7ca17ec9de53e59aae181468d53e381c602029efc16727b703b404043f78e8a1ce41ec83f307ee0d845b14ec794ea2a9c00f863d0a1a185c2de8a2108be28e452684490bfe17a493f4e85842e3b1a4f9c67713e534463f18a9293e71a043418d110d5227cc38b93df15022a0c9e34cd581de02024f9cd1119aa1ecc9f18e85077e0ecc57589f313e24f22742c7af0f661f8c9dd80ed1d0a10749ed53e39a2233543d787b31b0232cc5408a8307c202041638b3727c30ec49edc40b1e3939ce058829c9a2319dc6884bc9877a0ecc5e44d1199aa3444739837b02ca1ebc3d9840727c24efe7448f4d88523c72688c7390e6234443d98cb30f5e360466a837f06f630441d783e108123c72739c7390e6234462e387a099ab1ce43988cd50f42171c73987310e72335434086830f4219dc7a687af0d52344438b93bf01da1f8c3d887af1ad616f46a285eb1d39344639887390d021a0c3d085130f621ebc9dd8a6b0b6a187430b8d111d414f5e289871694d729ac53480809a2317ec2ff8d109ce71cc439c8cd50f4219dc7a687e30f621ebc6b5842f0b7a35142f58f1499ab19dc7a687af0d521ecc12786810cda335473993db0e2e1f8c54393bb1af610741638ba907ae0ddc6338e7b842e4f72739ce7319aa1a0412786771e9a1ebc35487b327b60f5c38b83770fc632d49dd8c6701da0f6c9f14e7399aa1a0412786771e9a1ebc35493df0e2e0b1c9df4cd599aa1e7c336824f0cee3d343d787b300ce05041bf816506f60f5c9eb8e7b1ce610c49f1c4071d114f763d787b3080e4f729ebc26d0f5e1ecc38a828d050e101c11593e11e96)) (q (ReplayFast.packedGroup 6 0x23d447b892d124621c44298a1890ab4e846f54739807e19dc54089bd03ea25b43ac83871332233c3368a8d0de618b401d8039007a27cc4fe87ab04b20b641d7838910de21d449c891511ce241439c829b0d6e139450f86c70c7e1a6c22484a5149629cc3b085250ac91ce61c38999119e27f43d58259137a0ebc16c838910ea245442a866d151a1bcc15a8739055d27ce01c803d13e5389616f83c50651386618088ed91da245442f4e15a4b649642b9911c9bf709541d8932c9be71d6431686c9056e094c1dd864104ee37be4758923109128666f78a1912da1aa615b86a89bdf26640368039007a01c415a82c9055a094412c829f078627f26f5c2d706da0ce26f0c6ad0e2d36ae98d8874948b4ae43964a11807600f416e8a10947f1bcc3bd821726860ac2467c3eb119e1dfc5514a19807600e401e829b0542094413183ad13fa1eac996838913b60b5416c89bd14230ddc1934a0983ea3aa2502cdeb00c127ce13188ff87920a7a467c3d907d62a8c3d1c6fd0fb51ce605e8a368d6b4adc43e46a984a60ab21fbc8f7124622921c3c6b50f5e27cc33683f7007a00e439c8aa3151a1dcc37786a90f6627f43d88a73007600e401f862d0f461d0c359873109c2287c36384a50c4e292c3ab851b089217a431f88e71272233c47f89170baa1a6c1c3872c8e730fdc01d8039007e27cc3d887af0f461d0c35987b30e621ce427086270fc61d44362862d14ee28045118a4f0bda0ecc22487c11b2218fa39cc9f307ee00e401e86b50d531c5414d850d007600fc336862d0f621ebc3d187430f661cc439c86c70d5229cc55189fd151a25b425282550dde1a6c482891511aa189c51b8a4b0bfe4d1a405c5b10b291aa6363803b007e18b43d887af0f461d0c3d987310ea21aa44054977922a23b239cc03b007e18b45118a1913c6287c4aa8a110dde095436287510772189c50287390bfe129c2f592c926c5202e313873993d2256c5048a4f148a28fc1dc82550dde12942f6935c8d531d44362803b007200f401f862d0f461d1439884490bde18fc6d58e191d6223ac491892f0f820eb413a82fd0652253a313c5bd0ac50fde31387310e721a0434186a910161c5c4f983f712ee36bc3d787b327ce1cc439c86831b5e105c73f8dc38f3e18a2313c68113e60fdc40586a90e2e25dc313842f1b85376e30a86248c4f189c39887390d021a0c354880b0e2e27cc1fb89770cda18f43d08429083a1ebc3d987031bb6038c04092fb059205041bd840727ba3d2c78e8f451c2a011c245828701b600cc2838ead115e08c4400c921100201826edc7af0f66376c040815b06f6101c6f081af1c81376e3d787b3058e376c6f78f451be63cb26f7c043058e01d43d98def035e06a478e8e411cc60f5c0828377026d376e16387af0f66376c6f08df387ae0ddc2034def858e03243d787b30e06101c1bb834704220f5c7618f331d5608c42458153006a37562838dc7a79e01826e1c6830f3e171c04080e31baa1ebc3d981b51e1136fe0308e7703ed36464758923125d231e0ad80808c4f1cc439c86810d061aa4405871713e60fdc4bb8daf0cda1ec43d9862708ee009401488c71d2a06149cc8e6b035237ba463c6810cda27cc1fb880b12ee189c23b80250d521c5c9cc86810d060fdc40586a90e2e27cc4bb86270cda11ec23b80250052231c3d887b3030a364427781ad1b8536466c88dfb1b86163c0d38dbe9b2306bc0d48e250b1e39ba463c7310e7236bc3d887b3118e06149cc8d909b5f4f7c6e687a09b233a8472b8dc70b1e06ec71448c78e861ce439885f709de36443d085991b9a056c4634d91a7be16e4463d3e31b8d189e4f983f7101625dc35487170d061a043d887af0e721cc43138daf0f4237344638d9109d637cc30a8ea09bef230c411c925104537ce39c87310f42364427584ed0f621ebc6f980e30c2a37ea6f9c7390e621e84040815b06f61ec43d787b30c2a102472981b11ea136466e687b10f5e1ecc74a8d910102056c1bd8e4b036206cc30a84091ea136463d887af1c8d231e34086830d52202c38b89f307ee25dc39c87310c4e36bc3d08dcd0e861c0c2b4859b02b6020406480e901c6231c40586810d061aa438b89f307ee25dc6e68e95083a4f347a248c7890613b46f98dc71b22054c2d588c7124222bc28484c71bed36be341879f0b6a36bc3d887af0b8e0204723c0e31bde13cc30a8f709b5f4f7c2768daf1b8e038c71dc5c7010136be2e3808101c610bc71d462793e60fdc40589770d521c5c34186810c4e1e7c9ef8f0f085e3a42313c80b1ebe27cc1fb89770d521c5c34186810e861ce439887030f423d8c2458dcd1d22036c0a986270ad2166c2d5815b118e020449080e9115e36bc28484c71ecd189e34086830d52202c38b89f307ee25dc39c87310f4237343d887af0c2a189a6e6c16527b525de3a886c50cda18b43d787a30e861ce43598731009a01444bb83ad1b9a1e7c2cd8e8d1a221bc4701846d1ebe3d8c3bc939311e624e447389290c7e1f0422284c10a7a13742ae8a0a9c6b1bc43bd939311ea0cd448cc92d12321cb2701c7e314cd37360258051009e01343d887af0e8a1ce439887a106ca380c6e68e4b1b7e391c2768e349b9b3734746c7af1c6b1f8c51d4dcd9c6a013c0258e3b06663b442768dcc9c773c442768dd49c6b) (q (ReplayFast.packedGroup 6 0x49924bcd1a7202e13b48d44965809a013c1b4492ba03243a40dd914291ff452487781bb203d21fe236928290df18bc379877b10dd21c630e87a090df085c32b485f807600fc03147fb8ff621ba425c7350afe1e82182c7510d8a18b43d288e710b624a432183050a861f0239cc77f0f4509ae42f8225922a212a031c5bd0abd00be39c8677070e0894017806304d512ee432892e84d71cec31b826b080a1e8c3f18a5484d728443f189c304d64e02031c02f044a18dc39c8677070e018c3f18a7280c71ce401782250e761d1c3998677070e0ef4031898f12f21b143f1899d27021e8c1ec85f7007600fc313860f130a262c4c08175094e17ac96540638e720ef401782250e7618dc33b838700c61e8c3f18a9114020f7425d8a8480c71ce43f182250d6200f401c802f05e21ce41de88ff07ae0a6c15a873b0d5e1d1c31586370e6600fc33b803b070e018c0c5939709ca159443886cb0d8a2852438c1d707b20ef43aa87a512ca4e0430c87a106d610cc43f892d125621c43e089f313da17ac4f44965952229dc51184a5143123fe3a386b10e6601b401d8039007a00fc0388f211c220a7c72b82c91dba1e7c15b85631e6215044ad40638e7200bc112873b0cee0e1c03189651509018e1de83d90e76391c031484f894e4a6a031c63709762a42017c2250e761a9c3588739070e213c73787e31c524e043d1806311fe00bc725897491ff00e401e83ad077e37cc4f8406380da00e401e807125fe23fc164402f802601bc031813700e24d9431b803b005e00fc4d08e77072e396c10b83c51369396e7038ec91cea38b472d8145085e03ec7718ebd0f3e3b4a73bc6371d8237cc10b89b49cdf284473187e3138527c614f894e909f089439c8387109e1f8c399873b00de0bc403883810f4219dc31b89f127021e8c30c83bd1cae0e5c01d80390339395e01d803d1c223aa417d8f02909f1ce4112873b0cee0e1c73187e3077a2a1442783c9133a01b401e8071059225c40fa82b71d45213e3588039007a3aa414f81f512e1089639c8387044a213a725c3c51be700ec01e89a38ec64aca427c7e3109e268c336867714e737cc52ac9df133a2a145488a010c5a1bcc3bd82170766096499693c30cad213e03889a30cda01b401c8011002e00fc52a81d7109e1dfc9c086fd25fe186c30782c909ce12d4975484f807600f44ef899d13862a441f1876305be1bcc10b8329064e0eb41e1836b12e2094c15b82ad08664e344274a5594aa38a24d0c03b007a29cc4d04e29807600f44e18a738ec638924d1c7851422270c9c08e630cda09ae008806d00c603044ba89b51346004c0088063002e01cc30786111362061423c89ad134e05d405e846d2011089639c87e300e209ac336803f0cee01b401c8011002e0e1c11289f10efe4e0437e87a325fe183c30d82c909ce12d4975840493e3277c4ce8a8515220f8c16b836d0c5a1bcc3bd821727460ce2112c06300e2005413582250cda01bc1788381070e27c46f989df080e267454883e314e537ce3bf84050f4527ce12c92a293e31ce433b838713e627c452ac77f0f4600ec01c8e6b1c5127c67378a8492a7438c80981bb227d09ae13587e30e7109ae1c3878512a627c433b826b150927c6036807127021bf47318df305924bfa135c9530f0a0bc439c806d007a01c41c3862d0d8a27c452a82c907ae19b413583c103ea471c0fa83c10836392c9c086fd25fd29561c3895313e21e1452a8df3807600e40098011002e00fc9c086fd0c1e186c97f818509ce068c25a827f0d71295639c838713e2395c3368a9093e31e14731899d13e612f44b849538f0a1ce433b838712a6263c4b287e3150925961de87a527021e8c73183d913e2096416c838910f2221446c85f700de01b403880730c1e18445358a55145a05d499049538f0a1ce417883871be619b473b83d70fc601b403882c90d8a18b401e826b078207d48bd8431238d09ae00a801104d61e944b889531296259437e83b304b20b641ee86f30d720e24250932e9cef398c3f18e6f80da01c4164803b007200f44ce8971077a0adc0fa9179238e10748e48e6b872e0672731c4030f45391e9c0803b0072391a725c6c50c5a1d543d2899d1402096416c838910de24e447386409be71ce41c38df31c95394e28e85fb0ba1392e3c287a31c9619b43f18a90914f24544534e4b877a1e143d18e4b0fc6394a72bc3bd1ca7267450083dd0975392e172826307920e8a6f9c7390f0a00ec01c801300220e1c3368e4b13e61f8c54893810c1e37ca725c3d90e721e1401d8039070e0ef43f189f309764e04723c19d00260044307818489771b1431687550f4a00e401f8a011432267412c82d907121284437893911ce24a431f87c1097613945114e29807600e40d24df3830a067250cca01133a096416c8389120b1bcc99744bd83ea37ca25cc6c70eb218b43d5825905b20e2443788751272245447389050c7e1a6c25e84b91b6128463b18a10919f1eac12c83ef07111ce639c803f0cee2a044cc862d0cda2a341c388cf143226f46f9896d0eb200e401e89f313fa1eac12c82d9075e0e24437893911ce19043638a1f1c52390614d86b709c938a601f80390e2a139a539c21706da478a39cc677150218b43368a8d070e266446787391433266437987631422276c3bd82170cae) (ReplayFast.packedGroup 6 0x4a7447a457d894a15f271ac62f1c6939ee3d38e7aa51f1eac9db490189462402946c03f25e53c5e12392e09d3b1e9495e40c180960302744c62f1d39398e2888e888acf25942b34e578f624a3a345c68b257528fe3178a3e9ca7036c9e84dcd8ef24e4a4f9c7b126fd27b637b931892730144946492d8f564aaa493c7a71e2d24963d38e5690971cf442549238f6227b2490c7af1cc5247e3d589f2923b092c6e649178f4e394a48ac7ab27710cae0ad832a92271bb499d490b809a4c52484c6e126b1240e1f7932a8afb1ea49a3454f8afa153a479c0e925bd0e363d5838c8c7f18b431f41138066044a32ac62f0ca907e601a81f883f700d40fd41f7806a07da226c0370899112e01b844a889f00dc22740a580620292053c031014d028601880a0814700c405140a9806202a2096c0450259045e0198116817f010c05f421b808e086a10ec0470439086602382188443011c110411b8066046a228c03708a1087e023821e823300cc08c411580660452238c04908e111be024846e88e701242394847925a211a474c92d11d1239649c8902916324e4479400f9216003a446c90b111920de4858836901f242c4074897921622c2445c90b112d1fbe49087ee910b2484445483f924220fa40dc921103521ae442886a90c32214430484d910a2132417c885105d22fe47288be916f239445b489f91ca227a416c8e5105923ae48a938291c72454489485d9246217245ac9231169238649188ea90f721ec470489190f62242466c87b119922ce43d88b2913721ec44d484191c6210241cc8e310711fb649387ec91b7249c46d4889924e22223f5c9250fd520ee492883a8e5b247c3964907923a1cb2481c9170e591a6e484869a900f241c34d480592061a6a030c80700c11ffe40280608ffb1ffc03047f18ffa0182007c7f1001d1fce3f9800e8fdf1fbc00747ed8fda003a964c4490d8e1d5c267809f053e4ae60f7864290f321e444292ad92861f4a951c6e70caf18bc32b529f8c060fe40ba838b0e561e9c1c686990e4a1a4c3e992999276234649688d10bad0e263d5838887231eac1c8438b8f560e2a1c7c7ab071d1f063d287c08fa71e9c3e945d38f52174a2ebc7a90bad173e3d485ce8ba31ea42e845d58f521752320c62d0c81190e31686429d2b014474a5295809a4ca239cc7af0e711e8e3d787a2a517012c9cc51e38dc24dda1c3c7ad070d464e3d9929e8fbf1ebc3ef517b8f5a4e3a8a1c7af270144fe3d79366a1d30134982465d847e1972824c23d262140663d69370a02700ec9894f7180a24c3a7b3c04d26d93d8e3d692ac9ebf1ec49854f4d8f664c1a7a5c23d25ed3d1612192e4844f013c1134229809e08a2116c04f045911e6028847888fb014423e447780a211da23ac05108e911ee028847a8fbb1ebc3ee47db8f5e1f6a3ecc7af0fb11f863d787e09e7f1ebc945422b809e08aa105c03d0415178e3d885e28bc31ec42f043ab8f660eaa2f3c7b10bcd177e3d885de8bcb1ec42f24f338f624eaa3e3c7ad0f8d07b631d81ec888718e422140c78096031a332c6370cc904e602681388277013409d413f809a04fa09ec04d0279031602580c48187012c06140b7807202da093c03b024d04de0268136841300f41044211807a0842106c03d0419083e01e820e88bf00fc22f445d807e1172231c03f08c5118601f846088cb00fc23243a38f660e8a1d2c7b307490e9e3d983a687531ecc1d4464f8c6a193a3e4c7ad0f911f163d687c48f871eb43e14e918f4a3a42737c7a51cdd3cb63d89354931700f44c54f278f624e5a788c04f26c93c3e01f92f09de700fc94c48f798d63bcc47b4eff82ea4b1c94b4ef39e1231a46298b610ef21bcc3178ef30d761a7431788f31272239c787874f0ebe1d843b18c6318922eec320863f03ea112456e86e1186923de78887010d5631a4629877916c21bcc317877f187e02f4303846d272623dc49188a509f6128c61a8f1d0d0a01dc77f4f1d8c5e1d7c3d085a11d3a14649bc8c489e233c446354f0f8de63c3a78bc4010c12395a788ceff00ee2d8463486f318a61a143af8f091e1f18bc3d7877f0fb21e842fb85a1187e11b474e85190b7a3122784c7e318d93bfe784842d1dfd3c265b08c5318d211ec61f80c51e0b02f4236903a8fd71fac0074eff96c2314c634847b187e031405e846d20913be66d582b29de74e4c61f40c18182025404b86b89ddb3bb415f82c3156d3bb65d782b716813ba623c8639087e1d32771c74d021e3b0a76ac6b104d2099c3a68ed18a5a14bc0164ec38d623b0a766c14f1dd93b0e357809d26953ac68ee91ef066643f2756cead232610b48c34ead885e10c48f74eab8052008425a4ea1888212d401085349d3306940cf808d016d22a63d386f509ee1f4c94a88a89d2b10f423b4e918f521eac6554e8d8c16182468a4e7f87421ae273bc6c903ea09da737c7a90f4e35da53bca771cb701442cb4e578de61dcc3e94d798c5a18bc6bc4e47885e463a71dc7610b861e826afc7730eea357a4d0c37b134138a63c185990e6a1e826f9c7830ec216c43d04a8584c60f240c4829c94ef1e0c2cb8599087e11da4f8c43d096227c430a46278ec2189a539c62914ab171471d4a1982ba056c3d049f18b72166a4f6c7610a4a1d324d0c3790101262e034801d04192606832926909da)))) (q (q (ReplayFast.packedGroup 6 0x1f0c35186d71e66318c2328c4908920f3420483ed24bd30fe33988a5187e31a462485bd26cd31a64528c351ec623544bb8c689e1313e436e93691e1131a63348c690d8e318a9dbc43b08b94da63c386ff0fb14d7637080b509c54c4e3ad891aa5e34da42bc4c698cd24bc46314c538a4a15725ddc17f25251b7661f8bbb18da1bd43d386dd0bee31a4635875d114a30d4251860d18a61f1c3e187750d761b5c36f8c6315ba18b41f687d3127e23ac12a935c98d32eec7844c25895a05fc2f24bbb8c1e1b723c6c43708e91b7661f85f709f2316c3c686150dba1d3c3b0875d0ebe31246358c630d8a31a236ec4f90f1a185462d86730db92d860ee86288dbb4ebc1ec878718a6147461f84a70bee19a46318b6118d61b7462485bd275a1e8435d86df0f8e2b745dd85d702ea4d725ddc3ad11aa23644bb93a526261c7c3ac8bbb078e30940ba838aa627190431f81f5088a2eec18a855e8dbb17dc36e4b618cd2318c3c38c3f0d8a1d446348c490b7a1e8433a86ff0f0e314c28e8c3f094e2d8498985d702da05d461293e30e96149c23a86652622079c1d483c507924edc5dd53e3a5ba158416f812307014c4e05e86f90ea21b1425389d911aa25dc453863f09ee111427e855f0c52077497d4c69a75e129c94d85eb11aa1fdc49987c116c2229c98d83d90dfe1e1c37c80bd09f6119c3328213084e0ac23e7c5230ab91e3627c8673187e184463686f509f21e3462d84a70f5217dc2da8c690e6a1cdc3a787610ec61d743af8c49177631ac631929b0bd61b1431688d511b21fdc4759313114e20bc49982510f9e1f041d683b7184a0ea40b68b61017a13ec0ea84670252166a634c4f90b6a1e343348c630f42316c61f85f70c6e4f8c63587ad0dba312429188a518d24ed49fac45f0ab91b767b188d512ee1b743e153e38c223c229dcc24326214ede25e8adc8dbb1d5c36e4c698e9a166c08393aa8b67041487444f9a7ea4edc27c807d187e31a4303860b18a631b429585b3227e1e2435593b898d331a461f93b709f24f8c629846d187e01e45b080c5017a124c83a53f598b630fc63493e318a64f5630093d4a7c713e42e293b700fa1e0c249930ea773166498a85e68dbb1aec36e863f089230d29dbcc6927c64edc9dc93e31e114fbe1d687c0a76f13e49f18c6918da1bbc3b98c3f0bee275c3068c5b27de31249898c6b276e3d8a9f7c7830b8a01fc03e80790a464b8c24c859b27de189a989c5f7276e4c4a9f1c5f718d2184430793e318a54ca62249328a7e71d749f8c49f0f414fbe07e8136a2e302f483a4f1d878e101227cd17109f23c729f6c1052757056c09b517189f2314c9d58c69187e11ec5b0846d017a41d448580c501c24e4c89991bd034e45c227cd3ab09f216d43c18a7702b604dc98793e7805211da9f1cc5b27aa30fa9f0c24f0d094f7613183a8a7a30f141d453ab89f231a49d58c5327a231b43f193b998d61d743e186dd186a31b42fb8c530ef21bbc1f687d3127e229c61f846d09464ee427d53db84960e029e8c7790bee18bc3078c5b187e1bc49e853d58de218bc3bc93d188da37349e7c4a70a3a23d447d9357275222fc2eb84fb037615ea9e6d35725354efe397873d0ac14ee605e8b608aef15dc45d88d2a75718449d58c6ca76f1fdc4a087d308022d829d5c7e318d6093c9d1d2bd0d094e6697b85d2a72f0fe443c929ea727024c06352e58d8e4b92994c5e9265215f29c7c20706454e3649d93570af94c7e35585dea5ef4c7c3e049278d9a1f0227ccc6909f2171c03d86850ebe1e843bf8c6d0dde4bdc629862f187e373499f893d124e2d829c1c3cd08094e06096937f90461fc297bc78300f616e497b87a09ec7129c28d857d0bae30d40ba935d1ec54de6049928aa6ef024c06153718bbe4db635187c2a6cf187c9b2c62301de14529b1c77f0fb14d761e68c24a6b30b641c853078c7e151445b88ee89f313e461f85f70c02181c3058c5b18a631b489f86ab260d4d5636b93aca68f0394062533b894e4cec94d48f7914e2352452c6dd0f8513e647b84fd18d22d844528c6d09f230fa714c51d0bda249625285ce89f31004492893f114e1dcc37980bd115213e425084a708da316c9858c52914b23dc5b08c691c5230fc629877909fa1bcc05e846d09f2229499f8654a6871aac3ec533b91aa229c27b5333849a1a1295ec6d725794cbe28d932b894e173a994c54525e722d446948f791ee4bcc714c7890c2216d49878e2908ee4c860148136a5e731b497993198c1630fa98ac105026d4bce97988f6a627183461f884f18b54c3e2cb85950a5e04da985c60d260f14ac2ef52f396c231b42008c69124a24fc4bb8df318924bcc7848c6aa60b093497bc75f0d094bce3ae87c30d761b5c36e8c63186a4bc63ab92e5889218fa955c6c50f813c769558c529bd309641c848f798a64aac47b8de9049a1a1436d82ca9bd323dc5b08de9187e31a437980bd1e394b8645288bb0aed3c766348c5308da1dfc3178dcd11f64ea427d84a1094630d41268f1d0d094b7e07180c49bd32d84636840118d2249449f88f918a61bcc3178dcd187d23de4ec8de911ed4af63b287c2a57710dc23c4de98eba37a2955c607187d37a66298c6916c21bcc31787c30d761b5c36e86df0d0a30d456e807704a611ec61f80c508da02f46e684a31bd2) (q (ReplayFast.packedGroup 6 0xa7aacac0e901e21382389c0e126ed1c36389870d0d71564e25685e2a6a71d2c9a94e578d6e099c1348e56ab2314742eb556588925592ac7c24704215636013820ca86b38a42f694349b9b18bc6e6517b8eba45eaac5c159027156263a585db25220eaa8d4d18d2352104c8cb558782b604f2ac2c60f28894d4e2f384b326a5560e2958594a527176c94955818f0a5212abfc4450c7d52163d99484a54f1dac9534f5f8c1a3d7aabec245059155ee0959110aaf3183461a557785c64c24194557581e20b22ab9c2c304ed55c617283a2aadf1bf489f556d897e09e2ab5c8eb120d55a62da87a0aacf25dc46a55658c7e133444fc89f11dd558e30787d8aac30924108555f89321192aaec5272ab7126422f5559914e13d2aabc175293d555638f87190e3a1d3c43288bb067615e41b585a10f413a262368e88aaa71ebc3c5955185ba1d32aa7c255071155363c7874c987f1d2ca928c3f0751552e1248684aa930ffc95455478c9a158aaa2c2e3023a0c92aa1c6d909ba1394075867f0cfa0202aa0c2a1053a07f4132802caa7f1494a05553d824a157aa9dc78506ee4c0a95cc445257154e622d8564aa6f21bc10b88fd10d60cfaa9ad53102ba04e494a857f06aa54baa99c683005e0202a98c107021254be3cc87930e9954b61548218aa570424083874caa530384061552782ba161c09c543f8a8203dc08b44e7a87e1a1226fc4e70d46137aa92c2eb04ce0ea2a91c481086a0454a85844a8cbf00c406b87f08cb7196c23b45858cbe161423c54e7a9ce1ff2a90c6a50d6e138aa8fc70f0e121ae2a8ec317024d546e0f9844eaa33150421a844aaa2f1bfc3f054f987d60f741f18c28906353e4418551588962244408549d80f65272a89d50b0229544612682d0aa1f124c23d550d8d3a1aac271550b91222082a84c6ab0d3a065c27255078d561a747845505848a0a7aa81c07f05a1136e3c587dc89a71b7ca3d436789a6136c35c435f86ce1cfc1af5501829e03dc2b9812ca9ff007c04054fd88ca117400f867f14a953ee47c8906a9f320ec10d54c781be531aa7bc64d08c153d6085874ca9e7039406154f181ee04520f2c1e504190c7e124802726120c7ca77c64b041953b60898005014153ae1a883450e9953a607c81148b1f163c23a54e790320452a72c4770cce1452a71c1fb29c3087441d8830a9bf0ccc0ef821ca9bb021405f45558c92155423054db8116037c06154d98e921cec1b254d7848a0832a6ac76f024a534e192832929a3091c10554cf85ae0db418054cd8f0a0d829c4c03f2711532e24580db1ba92b3e5e783b1159d53261dd83af15e1531e04580b6a98b08cc10e50a18a5616627c6d0a7214209c47c654c38a3a146469e54c1948a247a909c48b090e484a10fc233043d14161188504a97f14fc08a54bd869204f2a5dced10b3152e612c82aea577123495d54b783be07daa5ac289041552ce07182c8a96303dc7664abd877e0ecc1de8abca95f0fd412c92c5259a0e32958c7b305ca4ac2a56c77d07ca04ac0e984ed0af552aea2e833aa953056409e54a781c20312a52c4010dee1f4aa51c1bb202d528642e8302a9370f94a4d54378ea650da493c753124d521e1728403290e5222a30c6c728c1527e16c83af0715527603a82d0899f12942674df79bee16a2a4dc12b0efa5252a4cc2d5075151ce3c29472a82b05d4a0a5497820a04e2a4ac36d05ae0ceaa49c3e92923094ca0f548f86ee51f2a46c26307920e8aa45c12b06754e6e12c939aa82b0ecc1ef9414a9131e2c20187daa90f1ab41d5548585ca1d32a39c76328e5520e0fa87590c81520639287d2a8ff0edc48f547d85ba4bd2a3dc7690f8951e63ae87a0a8ef0b9c113547587ea0964496547386ee1e82a38c68f0f8151be16e8377064551b63b6874ca8d7034c054546982ea0e3aa33c5230e9951960fa8300a8571b2ca1554638a361742a30c4490c85517e1038328874b10341d2545d86d61e82a2dc3c51e990e961e283a4a8070494a0154598fea1f02a2bc24505a1515625386f909f5514e37f8664a8a3085c9ca544f90d61cb2a26c0bd09460acca25c7f90d354e3e3b6938ea8933b541d454478d2a173aa14c7550d9a50a2a22c77f0fb9510e045802ca88302f451f543f8f021992a1ec2d70eaa509aa1dc6f5258150e61038320a86f1b2c3e054358d964bdaa19c12b08da15eaa18c77b0efa3572a17c157026d50b610b82aca8571b3458053a1a7420ce2a14c3c10f81509e317877b12350e9616f83a4a84b0fc465f54238ede04942b15421894e1294665541f817a1be4157541d85b64e52a0dc51d0a3634c29c2c12b0efa4e12a0cc4a7017a1be427b541785b60e2aa0ad2c70715504e0ae813ca8230fec1f88b74a81f20bc46c540d848208aaa05c76f024a1582a04c5610abe1dac22f54078d32175aa02c5230ac1500e3b7832488a7114c2ae540185be0c929eec3c927b90a4e14986b8a7ff056409b53fd840e4fee36d864ea7f31b6423053f787aa1f129f1c3b104aa0e329b3c39708114c6613183a29ec70b7c3a64dc78dc202d427345059b8e1412784c0b509c931a604a80c69893098c7a64c3f84d24c7236ec165010113e627c8f090db930d625685de8dbb1d7463544f989f21b749b48c6d26323c2463588a5186a13e436e936918da19cc61f8c5b0f8e) (ReplayFast.packedGroup 6 0x18f4178820c86130c248f78239238e08d48ee822f1dba3b7c1a58103063e1cbc18c434b861247bc11a91dd045e009c1a582269daf150421a95012b9e113a1a5c30923de08e48e38027045e0d2c334820c8ca3059cb0f434b86120b8c97a431b8c2e47fa18cc0272622089c174954c8613006c009802700420c6498e834b045e3b7476f811f214e0c6c8fe967323ba08c48e386510f2a0c22328c79f041a53bcaa3431bacce43f43cf92010ae61e7c90083190a6e017c02d80f52c190c66b3390fd00523c5c8fe865105e20b8c18d90a706320ca4a7b91fb1dae1e7c90046618366461a18cc651069608bc0138319238e08c4b37431b8ca20b8c1a5822f004e3b7476f8103063659043a691dd0cc208a276bc57300be016ca1f85411dad19463cd8f1723fa0d2cb3390fd00be08bc01380291dba3b7c3cf92010ae6194431e86690452477411891c729ee47ec21a951b214e150422788871126208c23882152a01546e3ca93088b27164c2d24651acce43f4117802700523b7476f820d238e08c48ee82290ca2198498490a72cda10d402f857308e2225440c88892a354f9e238961d089d3c5e1a5966721fa017c02d822f0026009c0148edd1dbe1e54249879b0f3e59cc984920123ba429c11891c729ee47ec2a093e71e2e0bc4a1f8821119a59942d456738cc608a2b38c1a722a55996014856908e9222e24784748c9359949bb9034869700a41a591c70462477432486631053124c23b46498f3e47f4196966721fa017c02d80f5240215cc0968829119a192429b85a48c9303d4b3390fd065a016c2b9812d104e222c1a591c7046247741a391f9069e0ba402f822f004e19248fd843508e21944113551b80be016ca1f85412a351926b3390fd00523b7476f849908c21924b38566da3f637de24c846086970cb4b3390fd00b603d40148df70f1e0d2c3c891f90f3e480423e91fd0ae604b44128819111259b41788317214e50fc08b91fb0a6e53dab36d66721fa017c1178027041a18f432691fb086a113c2a090a701fe59b26fbc3771bed59c63a6810d2cdb06f48a95669892611d26fbcedd1dbe0c7c85382e92cce43f41178027041a192c326874d23f614bc08691531bee05940d391869bef599c87e805f00b608bc07a80290cd21e7c33e920108f215048fe85731bed599e1178edd1dbe59c4b3491ef069a0d44b335669ace259a476e8edf046a08e48ee91c706ba59b2b38c22f2ce247bc0ad9669070159c61178027046a59be98891dcacdb5854a955667a3ba599c11891c6acd33b7476f96690ec654aab35c4c1240559a607e81070e5e1e5419256678212009ca95830929dd59960d781a921fa04148a9546d85ba51b2b31c0e1206a061c0dd9152acc3035c26180a2acbf021c051565d890611bab2dc24f0101596629285e4acaf131c90156558f161f6ab29c24107015946a95813886b70d541ad874cac9f124423a564d8aea11bab25c0fd02710d061a583410e99592612492e2ac8f14942f05645818640d2b21c47523f9590611a823123de0c5c8e3563f8026006c040563d80220064040430986320c243a6563b890613ac28154eda7d253b2b1cc00d000a1324a8a80a2ac6f1324051430780ea01dc1a08307070158d6a959612ac67246447a8658ac63126c2c0c58108e958be3c1878108f158b6093830b06361d32b15c14b29d1023e04780910d7158a62c19620ac4f193422f54f7893253dab12c7bf0be9569611e95a4a9cf00cca735623851e0b2a052c08509860292ae4c6d52b9158860ae9496ac3f00e40738080ac3b222444a44d3875e0f7448f43d187a2134ab0dc43b08c53c5678a8d76ac3303e42a19522ac2f03e417d8112ac2b192c986561382ba160c09c56118056009c230807d024d583e07c814f0a7e583608a8ed79dae1692b05c58b021204e2b04c1052529581e11881df03f51e36246878cac0b03c495f53f78dbe1ccc9fb560391d223d2b00c093269557de35895f6abff0ddcae955fd809a013ca6c55fbabd63a9478182fd1c1957e60668decabef0a7caf7829cabeb0bf4a5b55f3807a00e414f55f1810e0282af7c6350c76535aaf6c0dd019e37b2af5d5eb1c220bdc70255eb85f20bec75455e9806e00d47574dbf83be36faaf1d5e30ff9579e06980db1b61579640087fd101a53b640c94ecabc7206408d55e1806600dc70b55df81c60b42aeec3172ba5576e04580c2abb31c549f055d781f23b32aeace130a823cf2ae9c6350c7656faae8d2b710b5573e4468826ab9b1cec3a386370c7211dc2cd55cb8d321752979c6350c7656822a4d2f30a914c1e3638449260d572616387169e1f18d431c84612b463c3aae3c6350c6e4f8499995baab8b03ac38b48558ef60f8c437821710a9570e31a863700d601a434255c1844e0d92adfc247041956f673e8e7105f63802addcf751cfa10b473c4f75885e10c476c4e519ed23dd42b98e50ab7308fc11355b788da3d4aadac24f070156ce31a86372b6301f403d8684ab5f1ccc3e155ad91b24e941c555ab82fa05e40164df787020cb46fb812c9007200c2d255a982ba161c09d55a7886e11822c9c88d119116362c685930e99404e0ab9012ab4b078410455a38ece22925a8c7550ea22d42ad0c2490419567e1758267074556769dc8664ab37092432755998db2115432755978dc2))) (q (ReplayFast.packedGroup 6 0x2da18dc2830635163e14190fd01fa429c76e8edf029e053490091ef0f2e1e74a954555838640d2141c007005201fc141856908ea47f41418575240a163c2aa92010c323ab22c7c2830ad2001c03f8555240200a476e8edf0f2e1e7418f858508ea47f42ba92050c32067a2c2c10d29e915561418569000e01fc01485732c85111e042844685070a0c8f7824f000d11be36c92a6850715541419201029203d41508115102e208c1b5828324020524094800701ea04b41218eb0888f032c051428388de461c30e91ff088e001c0a190a701fe0a0c8a94447888e155685380ff0aaa454a223c00700ee111c06b80d11dad1606275965c888f0114003844704861602223c825104e206422345818252001c07a812d049e3ac2223c0330612111c9c391fb000e01fc07a8029090647f4124824f08ee471c8f7866b05f637dc29b81168aab001c141c077050511be0038077034e19248a9445183be0862223c037090e4e1a14bc4910101001e0038297230e03f487e80ff2ce10d2e23f848323fa3b7476f8487091647ec2239200852f001c0af8297069658fa223c5550b0a1d321a5c0fd2cc643f218fc7970f3a4c2214bc00701fa43f403c80ff22a60a0e01081bb2c890026082819a800f429c00d80070012052c0a79187052e4802004c007214e002418f801b05050026003801b00124804141c2970f3e3ab2004c0f5214e045441088cd000e00a400491fb093216b42d38485091615a48fe91ff08fa1364334845e8013429c07a8115104223347174007a14e03d40148faf000e00243cc9201029e045441088cd0ec21d7c6fb8e2f23f5002685385811f5e002406480cb206a02ee01080c280133ebc00380f5214e02ec18480210036004c013802929ce11fc00484b70506168424491fb08ba4c742b04283a14e3ebc0038009017603d418494e708fe4804b2b91ff08a20692085c4b708fe18f4223845f23f5002605d80f50612539c23f8115103a203c01080291dba3b7c0518009010e02148a99035020a043408590fd0e9a0a0c900858523fa120ca7991fe850703d418494e708fe04540198029050658bc8fe4007a14e001c18fd201054314fc90140bb808a11bc87e40078a6e02ec8e390a7061203d40148edd1dbe127c901854323f6118422e863d096e54c43cf90fd23de050c17d8113103a207c407883710da07ec1b880071e2e028a14bc49f0ca10a0e242834a825f0a5c35282a08177429c05d80290a6e53dca7791fa8177429c05d90fd0b0211bc097918702b20a0c18480f50036004c18f94e723f6032404092e3093a47f48ff966b2a4516060a7814d24021e7c8f7446f804e00a402480470c9647f48ee81350926198c23c431f817643f4097918702b20a0c853830901ea006c76e8edf251a4e248fe80c90092539a097c0bb21fa04240138029025e47eca7b864d063e11ba097d0a7017643f40a58283061203d4010801b0026009c2c7858123fe1274040815d025e48042a0864b29ce0334b22464b8092011c8fe967323b916062c78283214e192c2c092008c97036c0a5830901ea00842a094e7008659122c7d0a7017643f4082915302960a0c18480f5005201e4064858124021504a738049035a47f42c792048b0302ec18dd0fd1dba3b7ca984283817643f40148edd1dbe11fc18d91fd251a47ec24492010b0e11d205dcedd1dbe02ec8fe928d23f60a0c24492010052121c8ff9631240a124c330845182ce03bcb1f42839dbe3b7405d91fd251a47ec24990a70286011401983090036009c141858100ea0324400880d0f3e11448c3961f01de03847d791ff206a0294136820904160b8c97c458180264b8c0b3918708a3124c01481b30b024812141cedf1dba02ec8fe928d23f6429c094801324021504a8084510506192c97181db02d5192e2a08143008a0c2407a80c929cd0a0e01382090286011418480f529ce124c00980291dba3b7c06492e302ca461c06980db1f5e47fc141865b06ce5392228d5010c9618f48538edf1dba02ec8fe928d23f615040a1804500660c24010801305e20b8c103943f064a2074446938708a2032425b92e3016e05947d780d3230d540676f8edd017647f494691fb214e050c02280330612009c10682f105c650fc40e938725ea004c06492e3004e0dfc106528d8926008400d8013004e00a4a7b864d263a0834171876f251a0c663ca874c8177429c010801b0026009c014831b0632480405d91fb29ee193498e846f841a1dbc2b040bb8ae6050c02280330612008401384350a820d2ca1f82f1041a18f422788871112224c05d87fc869715cc02283090042205c40e8893270e02ee23780c90176591218cc31b06320cb409480270f3e0d2a78bc32d0252006c0098027019202040b4834ba6223ac218dc4850902480418f91fa8633429c0a1804500660c2418c9201093e0c7c8fd84351e2e15d4902831b00c222441a5863d089e53be2a192028697009c1a5820c8637006c00980c90102059c8c380db06353c5e24f8045061203d400d8013025a209c9c380c90102059c8c380d3019a3b5e7d795db20690d2e17190a7063248043cf92f4863f008400d8013004e00a476e8edf29ee193498e820d05c654ba18cc14301ea009c0149501104a206418c91fb29ee193429b820d05e2045a18cd501104a20640a18ed7287e) (q (ReplayFast.packedGroup 6 0x4a142618fd29f7b04442a54fbb9f7a13047dd45d590e61754b75c69512355ba63bc891aa6830ab49a08656adbb02d485b96dcacfb0b84b3e56e784a223aab72c0ff024d5b8e3d588d311b2246c9d2869707215b8624b845cad6f17a4b5b56df82ea4a3a919c46d279e373285bc3cf03b60484b5f50b1a46642c485b56dd8dc21ab4a8695972be6080c967567d84c259f2b6dc175094e4a3ab4cd69903095b6601e8039025d5b5e0c280ff034951b69fe946d2da710ecb6956d58a161182b69c49908b95b460148184ad9f16140c256cd87be0fa45bb545f8eda517a7dfd23909863efa321c5e90c855b2e07482c8ad93463c82081af22095b1e07480b6ad8b4d5c42856c384960b228d1c1fd053d439680a90e50392468ab60c105022d10e621c84b4a46742dc29f85432465480680f90ef0392470a85ad201036606bc82c50b1a16214f485a56bf816a0692624c3c318915af628d8601094e175ab5dc6010af9488e91181b3220943162a190c48b4f18bc3bd82170b4d190e3ab84490c865ade28d96b6ad7325dc44e92c8ad6f12942ea4643aace190ab5ac117026e048419256b38d3a1aac26e56b1892e1182b57c1a501d23a62b52d057234206bc88c569fad4a5a7c5a156ad98de0f8c5d956ab82c6049a184c3bb06115aa61208226ad4f057409c56a585860adc5d8523d8136023427150b7a47a42dc2a09234ad47146c2ea56a1888214d29bdd37b0d6e178ab4fc2bf15713cfeab886ad1e7d5a761f283e916c509e63618278ad37137c271803f26a11966378846d279e1962b4cc0250a694d4e3d4851b1231395e72b935307555a5e45f857a8413193cacd8208a44323e432c50ada44242b42a09214ad2b1b5438b569386720ab4b48d31b10cd5a3e0ad8138812b4e4c063809507515a3637c82b704a6512ab45c2db02ea14745229416ad131b143a88640ad0f5a14ad585e10bc614cc259802c8447088c0f656858a6212c42ef5683895a02d4b40c6e109c959fe015843f2c8959f60fe81ecacf718dc523934aacf30b7c9ee52b98a1a02d4a9084df25722422967c50f259d512e253944b283d59de36a8263053159d61d786bd2cd61fecaa756738da21b7c58d567187760adc1298e76acdf522435691feacdb1dfc3ed566b83ea0954ab9566784c61b548dc566584c655c2abcc52b2af1598e17283a8a9af1b84acb94d705394e6625285ed273127ce3e486a313e5590e73b884d12694f1e28893c6aa9f0b641da954ea95b181ca56544d8df25132aa6c2e52a9958ce3179632aa671a04a9954fd892e53f2a24c7b3289127c622089f09cf718bc73d46b38d66590aa78c03f29e1112e244844aac5b0584b1654cb82a6532a9e7c601279d3b563d98ed49dd3014477449018d822402accc3cf2b3119863048660aa6f1deca9b53978c064e5a994c7572651591637f9644acbb1b44b2055238292548aa72c14d29c94be624a92f899ab013466a5617829a585aa36c63528d9029606880a4abeb08c4afa565782960452a8cc4852a3150fe0a4943eaba303a4ae855cf82ba573aa7ac24929e951ee1e9947aac97055cb2556278932589ab26c2432ce557de34f95f6aa3b0584a8e4dcd8de23732a6ec0cb29b952d612294b4a97b056ca5e542b8d7e50aaa1dc60b2875240e3d589028a9f10ec2a748f3849623ca490c78b1241569e24695a6aa2f1e1ca8b53fd8eda4ff2350c48f1d290e1e3508386a09307848244f71891a3dc27a5c03d1e9559163c3959cac87161404d8184a3ff100cab842e385c647fa9d9d351276605dc1d4560d829e5832a0cc601283159061ea87c8ac631dfc8a155998eda081c484959904ca098401682e3023a0ca2b17d2b50fa558763c78664ac0b061c0c680f2a783092c9e055d1848a0a2416955cf8b1204ea2d3c91910c60ce22d1c5a300ba169a3f8c48b01ba1fc2aa6d3dd0591461e1d79186aa93123c23d55478aa6156c3a655238ae603ec0964801808a0524400551b83be07e2a80c0e526ed53fe2da8596a9eb193410654f18a1a144ca7f845ca97f03e40a794bea9df055440054e585f6046aa5bc01f08c14fe634e86ad05314f6608881a4a5f300fc07584d90102007c22f464981d61922953c24d2c094a3604d80990d71480e078824d0e2a0b32900d11b036e3fc28ffc2e1005947f607882cca3f700ac105518785b2134cae8830299ab056466a433f85b60cfc9ec83888b27121c29e84c10897164c2254f638f663d8a7d7c69311f2195278bd3dd25d63b7e0bd81772695133625184cc9daf1d744524eb18e6a1cf43d04e2f8b2e1e0c42585949a2f123c23b488d911a345c3008d58911b181c2fe8d1c904f1b449d642af8dda0aba335c75d0f8d1986aa4882f12864b0232dc0bd206d0d2e0ac834b027214cc2ef465183fe07b2325d3f909c5163e31c863508c10d2e0ac960b292e179218dc52b0c26177a184c1f5238d0a86243843509d65932141c14329e1045e0ad8349026d042e9c388c90b55001e76e8edf050643f400395312401001e14190fd01fa429c00382a1050643f42c780fd214e03d408a8821119a16b2003c029050643f40848107069647fc02c858f01fa429c0829153000e01dc18480f50042090c124824f23ba471c8f782fb063648041508117103a203c41b94b72c0e09b4085965f09123ebc8fd864989b2) (ReplayFast.packedGroup 6 0x1347a88f4f0e9a163429692a724ca53dc934848323aa08c4085580b9ea23d3c0b0818f062a45a41c08785034e449c1a2964b2026551cc04c5230ec216c42ae5807883a10bc916816903ae188a267d2e50892133ac02c1dd03b60202c01c40d07555e46a1483c103ea5e44497580182da4f423b7c3c5024a1dbca0057ff8a3a17e499557fd8bf250d2bf2c6d32fc95fee1e99018aff3157c293845eafef03dca7357f5894a23aa418c23110615bce36c96f2af631dd4bd854618eae5182850c60d21414b963ab92e484470b9c11154838d92520a70cc6c9290607d470c47cb87aa1b7c3e557f3973a2eb42368b8e86730b6c19c88ceab97183cbf887c32b961cbc3559562afe3183c34e86a32fdf558c39e85dea27f184489f57eda84e2012bf5c25928995fa62f585ef19dd23063fc88c0a6e31cbc39e9370ac831b7cb2054478a3617aca2387c10d121a3448d88d325355f9e28684e309be12ac6fb57e58a1a1c5abf1c85105655f8646988d912364e9434b838eafbf04ac71e96feafbb183c61a57db880a1f72be8c07d2fa15f6628d85191ab15f5e36b9746afab02f483157d38ff60e22be8c0750a29215e9d48856a0c346ac0d79060af9f1fe415945d587e21752467c2db119d55be308956eaf9b09641c457cb875e0c02a1cc12528715f2621b845eaf834a949ab97c08b7715842b285bb08bd5c8e3659722af8f1aac27257c58f561bdc12c88eaaf871eac12a86c311d55f062eb869912595efe24b8564a71b4e343e952b5af6617fc95a57bd82562c9abddc12b1aad5ee62228564af6f2adc1e78b56af6b148c2d7940a92874e944a188770fee14742fd87d30d22175a007c00f050520c60ef883103f55ece37a85ff0fa54db62f085e30e6a4db2bd8c6f50c0a1f4abd7c0dd0ff95eae37b97aaaf5b09f414586b8af571bd45c757a981fe5aaabd3c50d0c49524615c9490af4b02b425784e2af3f1b649a8979f00595e8e0ab813aaf4302f43059064af3f115426e579d817a5152bc6c2592f31247e95b891eab975e343e1476d85be1db22eac2db0f5205d4bc285d52b955e6e083813eaf330e249ced39d0f8129162fe8a44af2f1cd4bcac6a30bc9467609f8f6723395e4e13094f4af232174180578987f618bcbc4578f807e00e427254a1a94224babc6c7350bbd0ce610b887310ca0ce2bc5c0bd2971511e497892912364dcca2353c3aa5604fa910d2211179240e48193c310dd5de612c9778af13085ca2655cbab960e42bc3c243045529161f882db0f56146c0ba97850bae1a5634c8695148a24b2bc2c3f105b605d4b7157839e960d92bc0cdef1ced5d4e1e69752a57f093c07792beaeff234c2e7577da56e239a3b4c76907a61f1ab75c1750f5651d4b7188732dd6175abbdc8d5056a229c38b84fd28315de637c84a326c15d8e1dc9763124d5dde0ba85eb252e21dc9d287f7126a5dd2b8ec4a72e395dd63e0868d2d455dce356829caee31154221576f8daa0a72b7ac62f2de951a695b9468aedb067c0d2808d03095dae0bf93dcade30b9cb78576982fe59e2bb3c6b7096212ccaf9802caecb1b443e15763a73a24529a1c5e10bc61cf49a157618c5e1bc49ad430d861a1d32a16c253056e50b2ba9c7c70e6a1cdcbb05713a6365c4a18dc31b0d565d4a49bc93710895d860bf83a90d6e1792bafd2b72a9d5b9e8c490ff035e40daa49c2b729254d7e31786f3042e4d7a964c89d12ee18b436396e725915c0e1ef9702aea31eac9529750a56b4ad4995575d8926165abadc5990b2e14b423b550380f2540abacc7330f895d5e218941eaeab0954ba657538c2644fa1cec39d0d715d46b958918aaaf0f7caab574f87be0e22b62d6c5283d46b68319125035e46b2ba6c4a702ea0f7c300928eae970f3c16f82631e2e24240fe93b2a633125423243cb85ca100c1e593188af304a42bc51ff84c647fa1bac2dd02420dd41925749892e1192ba3c03f007a193aba2c7890b295d0e0df833aa653146c994519f80ca00b28cec533255d3e867d0919f09864672ba0c6d3095a138ab9fc161024d5cf6256935cae7704d4297810e801f003c40e57398f223b52b9bc40d29195cd658282b717115cce2f785eb19e55b5627196d509c95cc6357874c9d3b0b6c3a98e9cae5f1e0c3b182df1daa4f429c7c3cf271d5cb63a987a50a325ba2b95c6970e520e2274ec5191d3942862da878321415ca62fc884eae4f17aca3156a38bd65a8a104c75f04114f4616f93d0a34346848d641818302176c9a59484a3430e5c8d044cd88921332a45c77d29155756aea8f48ae4b02d41655723894623aab90c1bb20fd5c7e236905cae3b1be44754e9d8efa3a72b8dd2b726e60ecc2f592c2ae33013c0288664ae2f1adc14d57158bd64cbe300932eaccb0f24b3284f8ae270fa4a0f53eba7d6140ab88c3c917755c3e0f08364ae1b0784113570b878a2eeab84c17f1ebd5c1e07c81128edb1db4a244f3f88063cfab82c1752d795a5e3bc862f094e17e42369697100d5ba631796e88fe721043f9570382ea5adcb80d3b1293d5bfe3d582db1bf61df452256fd8eae25dc972546f8ec651bab7dc3dd04b20e328e0c8f91b99227e2a091c0899f227c26756f98a561d32b7bc60d2b055bd63789360899f17a426756f38056115410456f185d200b2b77c69907195bb623084de9fa7))))) (q (q (q (ReplayFast.packedGroup 6 0xdec25c430185b21d6412a81f51cee09ac18058778d5e1d1c31a869f0c721ccc24a849709c61584231573ba59e4d7225ccc1d05b218d46bf875911e6092c1b59873153e2a6c35787470d3e1ccc70c8b4327ee362436284b90102127424c849f09ba340c9f7855d1a9d12e631a8d7f0eb20b64c398e19168618dc6c286af01e22ec437983dd09724d746814a09941218d46bf83772bfe3074b9d987596865bbc5d8573b8c6a35fc60e875930e62a7c54d86af0e8e1ac43a4869f0c7618e49fb829b1b1202d40c880ab03321794681802d1aea5cec6b185fd286928261bb8a08b0e70ec41d99872941318d46bf86b10d3e574c60e8299075e28245a1587396864fdc6c458718f42127c9995601820a5802c37c16d02ea3c9c6ba586d8e7618d431b8733048661a2c35c49f0d0961a69f88684b0cf3c1c770842b1d0d619631b8639017a11b423e8de6b0c71e44201984ab0c31f9c6a7585f81da5b0a9e5c49b27955d36291974ca94352843e0585d862a0e02c2dc6810d060202c2cd28720fe13b49415857817a25eac27c7890a56613ac2ad2bd0f861a7436884e6b0a71bfc3c39718b01f1b34c075649807a5922c27c04d00a2167ac26ca35146600b2bc7d78f2e126132bc7d78f309a613cc28c6090c16344aab4c7832ad1613ec2797091ac5613e3038d2ab09b5e3c65f860b19115e3ebc78c890c0e0c6c64f578f8bee1dfc3ec86ab02fe178aba6c761256112a625485d6ae271e14491542f866608729a2c0fd285d0a5e0288296a67b1be416d83db0efa085c99c88f511fa4a943fc886b119e4d1499e56918d6e1a94bc75253a72a5a44159524b82b6525a860d24b2182150492956ef89a61fecb384693adde4b2a158c33d0856074a155c2b10d260aaa212c3df0c026094253825902ea5d342eb84252e262352c1bc6f3306d45c63039170b09718443ee541d87e250724a1c60f2d0d23de25397ff11ee13ea1c8c5fb0a3a250cbe0839112761a4c3e95849891e11e2c23c2d90eaa5e62c22c7750c121f4ab98c12b067d4ce63bc93388bcf1ec4b9885e6b0871dcc3e943398ef60ce2989c51b2625610630085d2b07f0964a0f8dab252d60f64988977290560ee9d78226b07318b436384a3100d10f6332843d2cd160de1f788cf042e36ac15658358492082a8cdc2eb04ce0eaa884d04f233606bc8885045a08a06bc884535f84a60adc9af53398de24ce2c19c24306bd60c6046802cadf31ec4b7c582f87f2182c3e9582d8de218bc402c805267e3732924c763007a00ec19351b98ec6551408e94d1256542fe85f8543249108ae8dc822a9b7f011c6df582b8f565c72b46c3e92d1960a628e81750bad608ec1185d6ae3b18040ba84a72e3a21d446a9827a8ea1cac2eb582582ea129c962882b26ae4a942eb872b1bd1608e46c882f03a932ee05e932f0c0232eabbcc7ab2ef1608625684dcb03f407c30c907ab03b18046bb581b81c6235aa26c3f52899606630887d8b02f180c3048d2e857b0af49c34e898a323a22c0ac16d07490b3e07482ceb0271bec5d758118c02213ac07c25325395c7612c971c909f213c2f592f6adc711247fa486dadc6175a1b8c86d06e160369d89704b01714343144a458efa2912c03c7770fa5601647392e4ae97146c22485e90a955ca636a93f90e2d52063d386f5094623ac43a893f29020e22910d2210af5327664e96baad8b540cb2bc0f10a2958be2fe8e28a7df17bc9728d910f814c7e8e088d4a5934a943fa9471071932e63708cb8a5731c4435c4efdad8a5c5265dc8d5114e515265cd6dd2e9532de05a86e12fcd32be37e9562994f1cd4397860f263e558a64ec8f72831245e2fd962f122d324e77e87051edd321e2de8c7b8ec21e825b9c6fd15db1dfcab149f593ea324cb2b8cb90ea61f8c3f38cbb196e1dfc37e956f2ac632746538c870bd65ca43fb89330cee32bc36293ef2cae32e43f18cbb0efe321c5b986f90fce32dc37e9563194e55bc64e89f519265ca446a8977094e17ac39c83d90ea61e9431686c52d1a2bb436a92c9257231eab2bd6571ea232dab2bd2bd195e595c4fa8c930fca32ecae58ed7194e31ecb67c57d2dfa2352ab3c57d2ace5182b2bd6571976182c6435657ab96595c65355758a1a5cf2a33c49108f139ce36a8e72a57f4a34b674bcb81da0b4a4fbc093030927d64fa89f728ce32e495f85f72aea32ec308860f193a329c3f38cb70b7a1d843bf86770d061a043d08caf0ea22f2cc028628979727d44fb850d278e31ec1bf9435077a2f2ab65c76b08b6137cacd92cea57f55d465d89f513ee16f43bf87610c46187c3d08165257d596e24e965aacaf18046435575a8ce1f8c65c5467aff62f2c9d686df15da4af465784bd16e549a62de8628a4bf0ad438b41eb83d60bba906c2d70eb624628eac1e72621432645384fa9b7f08c46df458db00e16327e1c13d026e1e0ca95458d883a10a4923842f245a10c4906858d079e092c0eb95750c491636125980b070216347e1828d2d953d463688f4f8eba1f0a2c6d0c923aa49bc2c69127035e4de483245a3892e00fc02580e3278116360698785029600cc7a88f4f068a0d342b391ed0ad249a4936853f0b4623149f488192cae0014b1b925f0b1a1d84a3352698f3a15fc3a651d5813e075c0ce458d8b1a1cd477985948b1b15a401f926d008e) (q (ReplayFast.packedGroup 6 0x1e7c8c3855d25f2623407494cb30b64b8c02589c7077a28ec7958f2509da37628c3c8d703e618ac8e0868106ee06341bc81610d621d2409381992c7e0ea40749186a7af14f479b51c1a382235c3a386350c721ccc6fb879f0ac14706315803911ae07cc35386b10e921a7c12791c130f655c41d4834906ee1a043cf988b0e2e03ac9eb89a1077a271ac45c79f03e61a041bd824f00721cec3a3863701d24de44d092e31526267c2cd8a3b30ca299ac3dc8d7049e18ac0f986a70d3e0eb4340879f27ae1c5ca65c0e9051a5b0a9ebc7470e66158c46b837b06ee18ac01c81f30c6a03ac4d093bb138e29443ac86c527de143451251c1a382235c127862b013e00e40f986af0e8e18d4399837706f61a043cf83d70ac6064405a80b10bca26849dd8a7914a2289436284cea38318ac0f98681230e03a48e0518791ae57fc315803903e61a9c358869f05321c5c9eb80eb1dba26848c382b7133d4f666d28f2109863caa9ebc3b3077e2bca8cfc6c527dd18ae0f988d7233e57fc1bc83770c56470646b837703e61cec3a3869f0c6e1e7cc0d804d00a2271c549899f1406166c2698a3b14ce470443a518791ae07cc34f988a8c570dac35386b10d3e18ac8c3829b07ae2d1455e8edd0e2e10c40778e82a30f18d407682c707ae2ae459c8b4515a22bcc3a893d9230d18ae06480790e061cec3a487410c6e1ccc13683d70c560efc7548da50f3e00d41388f311dba03b407180f11d0637647958f1102a6010c2458ec10462042ca65856909da3ba4792519f91ae07cc8cf987b03ae4f5c0788dc2a7af1a9c34f93d6b0f761ec46b81f306f6623c4ce899f30b5623e46b837b06f207cc31a988f0d024eeac4ac99d133e3b7ac47c8d706ee07cc34f84bd138e606ac3dc8d703e61a7cc3d988b92e6606ac3dc8d706ee0f24afb581b86f654caaa6cd991cf209c4738519faa9a09b446b86b10e92606c1d4817702f6467cc3d96c31b323a0c1398e78b0f705dc0bd919f11ae07cc3a48733311657fc96b519f8c7618e4036919eb037553446b81f30d621d241e2981b03160eac1a4988b00da0194c3d588b82ca18d434f824f0d0254cc9dd89c7097a267ac0dc8d7078a574c0f98d991ce209c43cf8e790e2a18a2aa6c8d703e61a9c35887490d3e606c1e4897312e255341d5834930f6389c72a81bb06f6616c6e280e501c61c5ac3dc73b0e8e1d243a08733032a529c771581b91ae1d2435883a90d3e5534aff829eaa9b25cc4b88ede91af553446b95ba9a3b373468e54d99c4637040d78e5491af553446b93e51cfa108c74153e58852622a46bc8d7079207cca6c88d7b0f657f439d87490e66235c1eb9249064e063c08e81991d86606c9f254b3847e3c4246bd5f319265534afe88d7049a0b24a5980e91d8603f40ce55f380e201b416448d7abfa1cec3a483971dbe0d8403688d6aa9b18dc31d988f2b725532315c635168a307c66083b10c563aa2aa6d88f01da57f439d86a70d5e1ac43a4869f06c20934aa6840b059257cc78b5893968a0ec4660554d81da062caa6840ab1233b7c1d4588fabfa07cc39d8733311e059c3d0588f8d4e1a7c38b80ef2a65368676c8ea504e23682c46c6a70d3e1c5ac20c4a73081622e2178f02b0f761ec0f9803d2bfa1cec35386350d3e18ec39986810d0660d4ae4871701022864649587bb0f607cc01e95fd0d06398ac42c4d908bd4f2631a863b007a09149e4820ab0e718dc31c858708f15d6676f83aaabd3155cc3754d98e761d241628f1127c9324e31b863b2b725362472c193030e3b0a430c69f2eb118ae6c081f5168914e624f84e6869718ec31c987283e70d2c3f3834b192618dc31a879f049e61fc1bb93e108fe127424c988d311601ccaff95c306d61abcad78d51183e07cc29c8f5726ba112468241f38d4e1abc3a4869f1aa2307c3ab85391e2e4d746608d05075e0b6422492e511e221847aa8303022207ca29cd885168907ce3ab86371b0e2a94af486a70d5e1d24315869f1e2e4d746608d050f560b6422492e50a023abc70b88e703e6053c29c88e50ef2042ac46c7470e661572c45c34b0c6a56bc3f38d80ab5f1a7cad758899c12150477258878d3e1ccc0cb87c4b10b0b4c16181f51d45324e1a598710e761ccc3d085b5310a1abc3a395bb0c32177c4468c92b10b1cec39987a1093e1874ae358838fce3412c40c2431e2161fe31a863730fb01e403b8684905318dc31c8828b0e318dc31a873b0e6661c2c3cc2c3163d61cead58f26b0df125c2c75697831e047c0cc8ec2850f18d431d82871413091410544b98a3a5a5a1a5ca0930e6282425c8c1d069632fc3a48733078a0c8a504c4b9141161b60fa8b4289732a6c1a58cbf153e1a9c35787490d3e3c5c31a8d7f168612f45d8434b8c6a35fc31b8d850e761abc3a487330f5612e4c3c875905b261b43d0836106ca127c1ec95c730de321c2da949f1a9e358c1a597d92dd221cabe9c25505b210ac20a97d31ced61e660e987909721d243999873064e61f424f81952b8d61f625c987b8e661cec3d058738c6e18d439d873330e561e625c86350c6e1cec3a48733064661ce1249868897312e4504c377183912e631a8d7f30e60dac50482b506022d0c9fb8d8905e212e4afb95d3153e2a6c358863b0c7224240558d03005a3cdc2f68d7502f23c9a25cca0906ee) (ReplayFast.packedGroup 6 0x42c39d86350c72321c38a8df71d4a38d45d44ea58d5e1a7c26e4e358e76042c6438bb3171236345cb4e2d821661c2114c6370c7608fc1144e079c4e06ec6e24e05807618ec31c809301fe00b26efc2552f3137562da813c9b4318d431d8dd5306a0ab46ea8ddf03e6042c3a48733064e3684216840d1dc1368655c899d133e042c76c8da12d3e56ec0af80e730b5377e55c86351752042c31d820f1c0a2d626eacdd5079216b26eac1f30216101c783842d1dc118ae31b863b045916b615685ad021607cc3a487331baa38e43159345064918ae3158b589bab042c78181f30c6e18ec1998dd48c5707cc31b863b0c5637561168ec08c57042c78182f103e618d431d83331c7218ac09b807b02ae0834af5462b85e2042c78180fd25e657aa2d6c5ad055a2184358874917662d641db8b79312a0ea22d6c2ad133e1d2415686b10b5a0ea431583b316f118ae399869f0f8a0ab45d945ad8e661a7c2d687c5176516b6085874924920ecc76f8b78855b07cc31b863b045a0ab42038ec5042e37542d68f1b07660ec46c393f7167d16b631b863b03e608b415684071d8a085c0858f0706da30641d685ad07a6361a2d6c63703e618ec11682ad080e3b1410b85ad1ba90ab635887491bbe18ac1d48287055a085c31b86351af61d2435883a902160f149ee8c19167e38161b681f51d490ab63a486b10c560ea46ef82b50c6e18ec0f9822d02163af41b683c527ba2b4460c82530de60ab4429933f10dd18ae31b863b03e608b4315840d1d8918ae0f986370c56085c5488ede9bbf042c0f98e051c0e1034c338ee10e260a946ef4e0783e61ac43a498029c0b18dc31d81f3045a3aec31b863b03e608b4085842d1d7916b631b86351af6042c39d87330f42096416d838303e61abc3a387510d8a5e642d685df1e4e58a42078e3f06663c1a2d6c10b03e61cec31b8d710bd6321c2d64dd593ea085c5bc4b6596ca0fc45bc4dbf80fa01fc1c04d9b84961abc3a3869f0e66138c2b080e925f533fe0b0985c953b18dc31c847691c311dc7a948b19b5236cc2a08d928c5727845498217133d140612591fc85770b2cb02410b83e618d431b824f0f3e0aecae195b327c261fc9c4849d0702042c280831711622384358869f0c560a7c1698cff153a14f42138ee499ff109c7784a9d8d621a7c14f82d3084e3bda470c24f0f3e0aecae1987f2b664e240f98381021622c479893d71e4122c6399869f0f8a1d1ca1189448c83620c68145018e661a7c08587c5049e07cc15d95b307020bc431a863727c2127423f80732b8661fc9c4879f0c761d1c3a492db0c4e082c4a286a70d5e1d2434f85010c821f9c1d98f17197d19067988f210a823842280c1ef0e661a7c3e281f30c6a18dc6c48d811b0e31bc35e87570ef6190447388e11162244495182150a0257444a487051539140631b8d870dce18d46c086bd154a09b4af086af0d621a7c14e84e1056a341438384490a023d5c70b8da9029e5792085c24f03e60aecad9838105e218d431b93e1093a11fcae1987f27121e7c31d82290d5e1d1c34f83ad062a0c4c313810b05a623cc13693f709c225146df8cff0fce366c6824dbf9afe36246818d8d8eae467a67fc6350fce360468284491eae3d54af086351b02341428084491d92385c0a78dbe928b61846a8410b8576570cc3f824f2b664e243a381f307020c5431383130c6a18dc9f0849d0f3e1a7c4a2810b153a1c144a4986128f6354254ecf6b1eaa3874777854130c261e49fb8d5082170aecae1987f049e56cc9c487470c4e18d431b93e1093a1e7c6a7894902163dac7aa85411c392526c448ef082170aecae1987f049e56cc9c4879f0e8e189c6a795e1046e03740858e1f1c2e14f4710410b857618d454e86371b0a4f84249847f2b8661fc12795b327121e7c0858f570a863dca085c14f0a823754adb810a928b3ad47518eb71d5e381438285411a9d20066bf986d183915b6358874931210aee3cf863703e618ec12782290e060aecaec8cff03e61cec3a386350c6e01340258051129227845438a930b3628ec533846d1b1a3d747658de71ec23914245821501a215b44008e35128a1d443f44cff857657643cf8cff01da18a267fc2bb2bb2093c34f82c927ee54cc017816514e516b66a5821718990aee340879f0c6e07cc31d824f04521a9c3a386350d3e18e438b97e50a26117c4148e2d25f6189c15d8e0719fe085c63389df189a16b461c4cff8c6a18e434086a72fca117c3a3824f0d3e1c5c289863703e618ec114879f105238b497d86271af62a446a585ad19fd381e31a86390d021a9cbf2845f0e8e093c34f87170a2618dc0f9863b04521e7c4148e2d25f6189c5d4899d17122e5c2d6d85b0892059477282bd88623a2a15dd5e11da63aec7648ecb1c0e1224024814f0a822e5c2d682bb057a2322716c1f30c6e01344f08a93133e573410b8a671da638b42b98ecaabb318d431b849d2bb1045e0ad963f022d57161f28b64aae3093c39d86350c6e1ccc9f08daf3119532ea41977d2a9d461e31a863b1411366e75a8d9b09863aba763cda9098e3d520f9d5af03e5235e76383c107722f42315c7490e664b5431441f3a30e2a9c31588d703e61a9c34f981b01d2571297cc3af198147061de83b317a1461e46b81f30c5647041bb837902c200e43a386350e66))) (q (ReplayFast.packedGroup 6 0x3a2c10f811702221ac431a869f0c7638d4192820f03160a72192c1170e9204443998325057b077c2db421f83be062474541df822e10bc7854117822e3a2c15e84311dc9045e15e8ee5043e077c08b93e901de062c0c48f211b5209cc06a80a1010602140618de48b771cec353861b0fa23d6a2dbc18b1d150af6aec81de843f077c08b93e91cca087c6d482bd2bb23b9215ec0d50b6e57c210fce65043e0af477285bb1b4203e408b881902260bc417e95d31d5d16ee0b281df01d600e408b8833029e050c7ab8e4309364ba466a8ec9048e3abc0cb8f2104de57d215ec1df007203e408b881904960af4089814f02863d5c721849b19a90af631d8635296a3abc17e8da0843f3a2c73294db0352379210cc1ad1eb5077e10f8ee5057a087c77281171066077c764846927d216ec6d48197043116ee04f85b711c202a22dbc6350c7609b413894d11d5d087e08b883303be3b2423493e9043e37943f08da9010a16ec74580a104da461c2db8eae8b77087c6f281b51e7a16ec0d48e432d8239923f0c24b01d21f8414682c88fc318ec31a94b51d5e077c76481171066206479082fd2bea09b43f0808d1cca03e4089814b30be3a2a3f0c6af0d3e1374b63421f822e20cc0ef8ec908d2206402587e11d5e087c745814b104a00e4045934b01ea313479082fd02253136357869f051a3132412c1df1d92045c41984690fc2087c74593e91b522094136946b11c33b1c7ac482581c65b0a3f0c04b0496045c9f486350c7600f4ae9820b296a0bc41368da929da57c40a18e652c02390a10fc1171066077c7648eaf043e36a42dbc5b71e4209d4afa45b79b52045c41981df1d9211a49f4818b1cca3d64763965e843f065c636821f1e4111a67aa86350c76037406880d701b63b946f28da91d16065ca5a8c6d1e423abc10fc26d2be9045e08b81df84823c4208bcec9022e390c0a18825008e00cc0ef80c90ffa087c07280ef2491087e3f08f5483bf3b2408b8e4302862094023803303be3b947708f5b037e06cc7328e8b031608662138f2083bf045c2dd8e42822f077c40a815b0432375477288e1022e36a410f8de50186008409b4117902a11a479e82191baa3b9408b807311c2092c0ad81df009a04443a486350c7652d496d985b11e5087e40a84691e7a08646ea8ee5022e11fc0ad81df1d92011c01980cb027a16dc7ab814f043d045e470824b022d238631b863900f2038c07880e91bca3d546d494dd09da23826eacdd5019203540678e069bab3b2411984691e7a056c0ef8047006638b478187fd029e37547ab4f0388fe093c08b4e2d80da01dc03c82b530fe623466a82bc8433056c0ef8ec9008e00cc10c8ee504660a946f281370042030c06480e101ca3a2c7aa814b0ffa1f86245879f1ead11a610c841b1dc90866125815b03be3b240238033070257647aa82190f3e3d5c0a7848b043f20943fe42198e9218d431d873301b6035c7458da9296a4b520efcec90e761a9c10f83491e7a1f840ef814b029e3a2c30c8f5683bf00cc412846906923cf40ad832d008e20f412795ff1d5e077ca9682191bca0a8c0618ee50022022cb1e8da908fe3c1c3fe48258c6a18ec11882331d5e3b9414394b51c5a36a2234c15b009a18d431b807908d208c41198eaf1dca4f249f0446981920d2479e832d008e20f43fe95ff0f3e3abc7ab81df091654b47aa80e51bc9087e1968ec9008e20f441280330e761d243a086370e66390c0a180f7025a15a42dd8ee504663c5c7ad8ee100f203247818ee90ffa37947a982a508d2087a770d19f1dc249266f281af1d153c0e39d87490e8218dc3998079019203947748f030ff9467e7708e8b034e4ddc7324f178ad218dc31c85710aea3d5ca338f529dc3186430d8f571eaa122cbd745bb9dc2044435787470c6a1a7c31c8733035e07240dd8e8b1eb639940c581892b5e186430d8f2109c23d642dd8f570a7e3b1c3df8cda9c5b04447908e2d0496027c34f87330f8a10a4745816501da0ddcae995f71d5e0b4c13a82fd12a254ca770d2df1bc938b612588c51e421d242148e8b02ca03b496d96491c5a1e7c7a98f570b5615a42b9813d1c8538b631d8635048e082c353863708fe57649f095c91eaa59247704e0b9c160cb4199832f1c5a390c79e801300360564202813d081a15b41e4956f0595382e126873b0e66382c03e806f00ce36ba705c36b0c6a18dc8cf93331e2e1c5402580512bfa3d546f28e0b1ea5467e1b5873b0e664fc278bc0ed0c6a1a7c31b873326661f0ca994f0781ae032c7aa8de500964a9a781cf551dc3120c7a94ecb811603240614ec5b0e63d4a71ac7490e660a1c19295ee9c5b0cb419993ff1c85381e6f295db1b5136860cb8f2098db1abc34f8c4d89ba531a3e8c3d90fa11f867ad87d18fc21f440854c298eb21d5459b48e5819a03646e84871807623922d6c1af1b810ab670381f3834e06a46de410b821607ccae283e902171a7c39987c303e60ab463781f3055a042c2d68c292b761cec353869f0e661f9c63688710e2d2786781842d1db916b60f982ad13be278434f8733075a1f142d68c6e98530ab40f98c292b5e31ba614c1f30c6a0ab463387510d8a277c4f0810b0e761abc34f86390e6609343d08c8714aa31346fb959527de30e22d6c3b30ada30a2156d5af1b4238b42d683ad055a) (q (ReplayFast.packedGroup 6 0x254639d86350c6e1ccc286861d27c21e82470c6350c72126422f8db10d5e1ac43a486350c761ccc9ae8189310e065c0c9983511c1253e31a86390932117c35786b10e9218ec39982190be24d740c49887032e064ca5a88e187520ca47958e1d102e3ad2430c6350c72126422f988110c23b3c1528eef049a1abc34f84e301ce4d741644861b10212643f0821910c200c46ce82a51b3d086631a86370431218643098810c7218d424c845f00863aec4708ebd0476236c30e8ed291c31a9c31a86372fca4f82430c81b0c6a18e424c845f054a143443048db890a53ba430c6390c6a37dc29b84990e7618dc399868527c24ccc1248ed91d46539470495e90f41204e31a86370c723a4c24a87e108be366425b80850196028c4048813017e620473a82a51cf2086638a933282e305c474d81710432002a412cf730ae6393a411c3b90f81086605c84fd0be21abc35887490c6a18ec3998189310e065c0c983a91e6e3884231935d29a618d431d820f102e3ae20b8c6af017213f4241800b0d621d2431a863b02e208642f88189310e065c0c983a91cbe37fc231935d0932163ca6a820f1cb2205e17e8bc317da0ee456044638e8e18d431c873308c6117c24b85608be31abc31a869f0c72138c231845f00d661dc2dfc11f10e1086672a821901a2366404284c727d6028a10cc4fd01a2010c01f86350d3e18e4399818d043206447008e270f8a050c07b85f1147218a424b986f08be14dc2df80b329ce08bc04045f183221efc7414171817205c43a386390c6a12dc231873308be125c2b0806b007e17c4b4b811f10e23a0a2f8c7470d5e05b42f286b10e921a7c39983ad07521f142f88c8b02ea346a2f8c5ed190a04941db8be682e31abc0b684fd0906034435887490d3e1ccc28188ad11b607040b883ad07521f142f883b318e24d741df8ae48be317cc0ba8c8a82e303440448503038622b49f480a30376236c457881b02da02e427e86b10e9205c42f883a91e7638e478d8f31081652fc308964b1c2117c635787470c6a1a7c31c87330be236642718463032a15822f8c1971d2e52fc0cc8e0082e31abc31a869f0c7257a424b986f08be14dc27185f102e2208c0cb82ad1d0e3a7c7008583022a52f440b48239d06186479d4817829a39f23fec7e327791f8631a8639092a6212315cf771eca15d472745bb825a11a67b784ed1ed1107e728841f0ade15c4722441f9ec215d4726432582b2525a10cc04d020a2382096c4ef09e63d72005c00b1c2e0864732812d030e3a2a096c3251eb604b40db8de4864b0864732812d1bca0c9430c96291d1606bc7214219825a379419282190c3206a47454219825a37940e18f5a825b04b4721804b0016385c702841e825b08647aa804b0016385c1928f59007603f4096934b1eb6020c0458da91d8e035c0518811116658ec7a9849130e50866025800b1c2e381473283250c3a185c10c8e8a883f399423481a71d150c962348e8b083e399419285ba883f11a4745800b1c2e063c20f45bb8c5211a67ac800b1c2e1abc3a386b10e921a7c0c98187032a17942728e651e4221841d484691d8e1efc2dbccf102ea31fa234c73b0d4e16ec30d8f3d0fb2102a20fc4291e4108a639d8747009a01442cd421f868e1f6a0fbc04b2885077e07e934a825b03f4b09411780963812089c6370c726122005c00b022e3c2c088823b04723b9471a8eae8017077c7aa81171e1605340058e4301ee07dc6d4821f02262074096883701ba11a47728ec9192608a210fc1171e1618d431d82f105f60be47578f210522083a0fbc00b1c8603dc0ef8f55022e3c2c0a6811101ae04b408982fb043e3aba096c0f7008a3d5408b8f0b029a00cc31b8639102e2074411938708fe120c7a984790ad204b419683330c563b22005c1df1eaa045c785814d0066013420f85b7103a1f840058de500861ff49f488251d5e0becb0b81131cca03d40fb88e18c7618e401c9830904b077c7aa87e10066107c08b8f0b029a002c6f280430ffa4fa42db881d009a18ec31c803d25e60bc408980f501f200b4732808d03ef36a44708446801716dc40e804d022e3c2c0a6800b1d5e00f4b008e6501f2044c17892f2801716dc40e88251dca077c7aa87e1083e013408b8f0b029a00cc17d961702263994001800b2c021ff401c88331b5209c40fb4825822e3c2c0888e351d5e585c9bc8e648fc3032406880d71c0d16de0ef8f55106e16dc06e84691dca52cc76445b783be3d5420f81171e1605340199387008e3b242db807f1e2116de01981df1eaa107c08b8f0b029a4e1c0248a9d1ea5107e23f848b09063b147ab421f9c6a10b477241df822e04443a4873303be0c9c71a85b71dc9077e0ef8e65043e3a2c192c1a9268e379210fc1171e1618dc31d821f1c1656e4764421f883e3abc0ef8e6501f2045c785814d043e044c40e880f1dca0c946d487d184e20af2192cee5022e3c2c0cb83248b6f10b4785441f83be399407c81171e16053410f8113103a203c08886350c7638d41078ee504da0af46d48291064b107c79042bd810e0354050421f822e3c2c17d92f31d5d077e08b8f0b03be3a2c10f82f903163c8210fc11702221abc3a387490d3e18ec31c8733043e36a41928eaf064e0af479095f704ea25444a795ab1eb215942728ac7158617a455f432583be) (ReplayFast.packedGroup 6 0x864231861d0b25118e06a80cb01ae37b496f8eee84331cec3a382191052166a10cc12d01aa010400584450e8e1ccc10c84790b4616b42708e270c36107c2318e4e8b5b02a477845a3801611142cfc6af0d3e1392270c0d5019601042708593815239e2270c00b088a1cec35386af0e8e1ccc30d841f0fb2177c2ae810b08963ddc6fa800b302e13842a081171c41138600581bf302e14f47364479843204b406b800b088a1abc34f84e11c923d747b585731ed6002c22287470e663db4231c55d0897132429e8cd0843318dc31c847c825b36540968dad043218dc31c844b092216d423c444b8e761d1c31b86390b3211f210cc0411b32032430d8db101a2363c9bb82191b2d10860898329891e573210cc0c9037603146c7412d9b2a04b406481bf0392365c9bb8d8e825b04b400584351b2a01046cc8057088a36dc10c8db10c3236d44588db3098215cc22542199b6e010430d8d98825b36540208d99025a15d42b982191b6d04b600584351b2a04b46d880d11b1e045c6cb8329037e36da194c0411b32015c0058db50b26086630c8db2825b04b46c780cf0152367a096c0411b32119c39d87470e921ccc08b8d970c3636dc2cf85e7001611143a387331b6a18742e58db30aba14f469740418082034c0668d8f268e579a020c0411d9604b2020c0a9008107ce3bb82db0721077e31b86391a2d02a624e821880832394a6d85be801702a400581d72b761e7c020400b80160104af48463092e1abc34f81df0432138a0efc329032203a400587e1008257a424b80a9007e1d1c3a481df025a012c045934b0b46043a0efc3290322002c02095e90152077c6ff94db035236e20efc0e92bb60ca40c880e90c7618d4a5a800b0fc2010424b80a9007e10849e081f303be06a4711800b008203a401f84970b470574282c24d0101077e054814b00160104c378537092e374c6e08ded1b9236f411c98731bce012424181de83e702a409481f2884302a4026842103e707cc2d64421815236f40d48e22865303a431d8635296a002c3f08041092e57a401f87490e660ca421085050b464f04026804f00a217c43fe8e451b7a38ac71c84ed05fa26a23fec0a900160104af48463096e61bc29b8283103a20840d7883710f637d46e48dcb1bb257d41df85f48be302a46f681af1c9116a624193868a0b4f94054442180160104af480e9092e02a401f8e110a0a01349e084208a0b02a400580412bd238446fe85050843108470645058152002c02095e90b4606bc6dc41df81f2539a0b8c24f271102fe02681de808302a4005803f0e8e18d431b86390e6612646fb845f0a6e1584a058123096e4bcc2f887e1031a02cc0b880bf0d0a4b8c026804b0082013c38185a9025a1ff47b58eb71ec237c47698483006a13b428247fd9ca639a40d38e488be3002c24c869f0c6a18e422f86af09c618dc2f8850d27c117c600584990d3e18d431c845f0d5e138c10c8f75015116fe06c80d31b3d16a60a981451c99163e2b9880288a3075c314420f904a3d920b8c07f00d202fa096c0db2bf102fe01f87470c6a1a7c31c87330b1e117c2b097a5023e4d2a054c0bf001604b46e281710fc2366401886350c72125422f84b70b1e14dc74d80e500961d1c31b8733043239e406a820f01523a5c2b081171caa57c4406881110f658947418f711d1e01242288e71046e236c73e8469849e4bea228c31d25e502a63f084950432083c6cc8e7901aa18d431c845f096e163c29b95e90f3e380473e814d0152203440d811b05e24bccade420f8c6a18ec13698352a9905c6025803f0d5e18d434f86370c7618e474984991bee05c422f8f0f0a6e16c42e1879f2bd24aec73e8e0109c63a3c977814d01be022c0249533010200b4999822f01ea39e406e94e682e318d431c849908be37dc025873b0d4e1a7c31b87330f424f846cd8716825b002c096861d092e3c3caf4846330de1abc34f84e30c3216bc79994db0e761a9c3ec810b0ffa37e2096c00b0c6a18e424c845f12a2126435787470c6a1a7c31c87330b1e117c2b0819309c502fe00586350c7202fc0b88df7001602e410788e10e8e1ccc2b086371ee204b430c8468841f002c31a8639092a254422f41718c6e3dc474784ed09e63a4c74f86350c72125422f84b70fc23664223880d1036163c29b87470e6605c47008561033a0a0cb148e2682e32cf43f084950b1e14dc01f95e91d2e12140b88e270ae605242d44171824a047c091883f017218d431d804d2d2e3b0cafb9315041e0cb47388219310239e473a8237054a114205fc00b0c6e02fc0b88f711d1d05c600586350c7217c424a87e10b1e117c25b81711b5a14dc05c87470e66204c722804d0b7e2052409c447101a206c0dd82831cce061c70d45f1801618dc7b8800b01721abc31a86390932117c35887490c761ccc470935d0be2386cc1a8189032e621c75992d51e4a0ea440b41718c6e3dc205fc00b02e202fc40948e1832617c2430c7470e66158240ac61d0ac104660a197f6817f126405f80cb019e23843f082191b3d02fe31a86390932117c25b80bf101a111c54e40bf903618e431a8df70a6e02e43a386b10d3e18ec399894f017e0014042808911c21f846cb8187031615846c9829d0f3e0464c1a95fa817f218431a86390932117c25b80bf102a4fa40518a9d91c2)))) (q (q (ReplayFast.packedGroup 6 0x1d541db978c8023168c0088a3300261f9c51b406f8fce2652008c01100b3168c4ca80130fce2662008c5a3002601bc00889690fce25b2008c2ff00da168c038806f059a01cc25b8515129600440618017007e094c9b4847700b2132c05e8039007a3e1c81182712079132e36784a310be168c00984ff09822a5454487a50eaa0f04bb087c085ff01bc17f894b10be168c00984ff152a25a43aa83c10c22183c52e97fd14dd0bfe2fb80bd00da168c038806f059a1be42518073096e145400880c310be004c01d8039007a00fc8348f8720463f8c4aa903d09ee132c13882fd05fe228ca2c896c80df1be4251806d00e6168c25b85150022030c42f8013007600e401e803f00e2256c05e90691f0e408c7f1895509960bf417d82ff209601bc2fb84f711461fd43e082d1207a0afc54a406f929601bc3c5895f0fb101be03780710701257e34e8b3c92b702f44af85a3002613fc54a86cb10be1d543d286f9002201b4061803f12b627e416c83b704b251fcbcc88750982378cb91495f89fe168c0098a950df2252c1ec80bd275e257c54485f70c22183c52e8a6f08da17b447b495f80da01cc2d184b70a2a252c00880c30072005c01f951708ee01642618f8b09d63e124adc06d0b4601c416883c92db1255601c803f20d213247c3494b8a96004c55185a30fce2a6a472c1b5038e438246dc2fb22f1217e2d189b900261f9c4de45a38a96217c4e189750dfa55bc576866d135a26c44da87790b46269a42fc0130a9619dc42f8aa313322a0439c8759005e1b544b696ef2ce207d41dd89fd1092100c42e94cf13b5217e009854b10be252c52788e50a9601c4037806d00e619dc9dd801311b625c436a802e92971d5433b80130e7200bc1ec86bb0daa25544a5898f1486258c1de85ef04a61f04498931b273e28b24a5c955002600bc36a895b130a236c4a5495b802600bc36a96310bee1ce437e83bd12fa256c4d58aed12bd25f61de87552dde59c40fa88db13d22124201885d299e273a4aac013005e1b4c39c87550cee25544be8a15077a5bbcb3881f513c62124201885d299e2722472c8e51445272600988e513912cf60368039007a01c435686fd167929f612c983694d31d64a3240139ea2004a3fec2172671016602c906920de13ac83345a38df248ca009c54b0026267454d86ed14d23b5c51186c710be31b43ae806d007200fc03887c30f8e1b7c1d68971059a094c15c92151f663b9c25f87fd0ed2270a009c85f0eba168c03880732b961dfc3428013002a005c03986ff26d24ebc308853508ea4b74ace83530cc929a676b885f0b46152c037806d00e201cc9dd898f14862854ae58a69145a3d4453e8c8589fe3272636c54b14461124527454b8a9659043b485a30fca19ac7a783cd0da2265453e89b913f25bbc4b44a4b8d921ff22a5c7e313321f9454a802f0daa25b415b95f30da6287c2a583eb0f9a00f401f885f149611248e5920703ea26f47258a11080d313626392109787150c8e64b3d85a20a6a572c7530bfe213a4aac6d30daa255254ec2d710f526ae2f587530d964bdc2be48db889217bc46d494f94fa1ad450e48e58da600ba470c75d075a1f1a46dd4291b224a82458c7512869152e540867715290466022811885eb0bd42a5489f808a4e0243dc62d1b4d20fe36593989053070c0dd90f0904b40840df8fea90374504a5190e6902f56b42e84815a36e227c84e48138dc20a6a408c46d264d200e3668dde8ffb18b49b088451ced1f863ab93068d6b1b6435a4765a9060ed4bc046b58ebe5d1a2dfc2d90eb617bc36585be8be31e443b182dd2df1179e2f797628b97112495045bf876e4e741c545adae365ddc49494708b471d94beb459388661ad4a4f45638c12182c51445518c06182c5154447888e13b49f544e18486124c3318684891b0594b294479891a5f22231c3ed07be2de2096d36908f5033e80985510ab21d32056c6c72ac9016602c927b09da49d202cc4f309de49c2020c0410e8e1d2409680591c4e064c0c4810f03ee36f402c80d1019e39240548e3280b304b402080c900b2064c0568e9301a2576c6e2442197b217ac5ea40ad815204b402c80410326108202cc12d008201640c480ad084339e406794db1b8902b6020842108c5016609680410e8e1d2408781f709c21d1c3a4810f00b204b405680d10c3a168a056c7490d62065c1d487470d5e179400584450e6615940fb86350c7636e405694b51ba21874af640ad801607dc6fa8543032e3764c4380390e9218ec31c873325aa02b46e44059825a00e400584450d5e1d1c35887490c6a18ec31c87330ac60164a5a842108f2043c2c98197310e4b542f283a90b5a37c46dc8df51bb237242a080ad85fa26ac5e28bf317f200b41dc85ed015602b457b45ad825a0164210847901a202a42d1c1bb1cd1164e02084e1855a395223cc0410312118e6e280d101523a4a210c12d01921d1c3a481f726ee043a02cc04100b239e474b8e0101ba03dc74981df1d1e15cc23c4059825a1d1c3a48189021e07dc02c84631be215cc21044638ad203440678eef1de2044c2b98eea884337446f384212bd9016602c8463019e36e407b84791be107de01c863b0c7207da23cc05900161504b064463801611147788e0912920ca607b960c84331cec3a383290b3504b609680d50082) (q (ReplayFast.packedGroup 6 0x1aac7994e4da6125aaa6c7c46d0c0e41d219ac8bb0a325cb419a857a87fb0ff46c74e4b8f065bda5e0c60925812816340824d1b5d0af61de83b3178101c60ad807081ab03541198a05057939163bc846d0de217e4253851d25c213d205fd28109863f32008c011017d390e00893ca9c6b004476f456d802215b2719c0112ae10d2e008834a9c5b0044c2d49438022250a14bc011052d38ae00896ca9c4f0044b854cb9802232e2712c0112f3d1db6008876c9c470044b784e1980225ce270bc0112e213836008972e830300440c04e0b80225aba704c011259d381e00896869c0b0044b3d4bbb80222eea700c011278d33560088cd49bff00449d94dfd80225662171c01105c537d600895aa9be30044ac44ded8022550261fc011187d379e00895429bcb00449494de3802253f26efc0112891375600894ba9ba700447684dd180223b526e5c0111d3137260088ee29b8300449a74a73802229ca4d0c011134129560088a549b5f00446d7491d802224726dec0111cc536e600892909b6f00449a84db380224c726d6c011269536a600892e29b4f0044968402d802200b2040c0110101163e0a4858e922f1bdc48b4a6b830e29aa626cda7189a48742619214989b13246264da79f723edc2608fb29b434f5457d4b8397062dec9ea8b809b3f130c7cd4d9d96fe0adc57c4a6b83ba062c008876314d6616c1bf816725ea2a1639f87a094d70074a47917b0cee19b4341868107b205b4202840d134605fcb18956f03de60d42fb86d5150a0ad46cd8a6b130627345178a3110de580cb444a6b94d629644e89441131129ae0338a6b13aa29b44c9812b094e147405e982294d737349ea88f514d623a4b444d9b94ea299451c93d5151d365e05e8a389b1f085c6c74d958dfa103204dc09b0969364e3a397b9001536463a892aa9b1f4ce49a697b0992716d430f4c6d8c5a1d6416b8918933b1d1c39e87430e6a4f0a3cbc011078615b416f87b30ec604944ce876f0ac21e5c3a64b3d8dfe089a551c01109364e9a2d4c7a5288d12e637884b8809301242d44a9b8f524c4a54ac3fb28a10bfe16c82fe952315a4c324a8d87625f4a47bc5f911ed2a261db984695031e94c0743918eea0e42537c3f5307d29761fa9824899b1b1c2664a4f8ea66042521c0272371245e3ba891693b71d54bc8484f8ea6213a364c6c913b51d9612a876486030ed418048238d9a208a4a8c49d12a110f6355843c946f1bd4c174a338eae5d2a267c6c7099d0fbe2fe938486730fbc19c46438d8e190a516d55d2c35288e3b192d68a8f0b7c2a34a1f8f12612a254c51f09510dd63b18374943b1d8ca004a158ec63d8a508c7632a8925c63b1955286471d8c19147318a4625c2309c613309d156639887330e6a1cbc2ac962c94031eacb4549fd8f52512a4fcc3f52dd527a63b196b493c71b4cbf349df8f525a324edc3af2cd5275e3b192d4939f0b64be549c98f4a5c8a4e1c4012f4126f6351976693731b0cab949b5879e5b72359c6af0d6526c628894f0935b1d8cabb49a78022127c12693de8cc7269c3318ee8934f1d8cb0a45a981b616a24cec0112cf20f0c3b1812502f64acc0fe931c815f004422d8529263a4d4405784e4933314742bd9455114e22f21b0c36906c20424b474995802205fcac48e56931f004435897588d2f1a6434b87a90a364c4cbbf498583523fea4bec5230b621ad24bacfa9237e130c8db496d80a20134295896c92e3014402685b112db1e0c2cd49699f2e131c8944963836a06c47fe495f8c52064c2af495b86aa1d32193c763064d25562c194128b23056cb0594eb026e04f42c8952a929f0044b2d421b808e1fcc10d494b886a120422748c7848e0c5cac6951c90170de4a6646558a461e0c40543f78caa0fdc27a46dd80223ac412786dc86bf0d7ca3b836290bf498c83184ed24cd1ad63b08560854f0a9c15291ea8547410481782a320c5196e3618253057209da2d1cd452dde2e5a2a6c759076a09543b28e190826532a2a5c25507625d3a2a3c76307860c8a282c6e104ca02bc14d407382b63f0c3b1838080e30d2419587631f8501be2a6871d0a8d01b69b992b725850166008973a807f0044282403d80224a9a01dd5b906c900be008804d118d005e3a985eb25ee5a8a009c69d0d5a0a7a008c011002600f40374011807a004450880130fce00bc3bf8017080a00ec4b487db12be00ba01dc02f002e004c00883bf056e1f9c01d803d1422275c53e8a89080a4eba01ec0111422005c2028739005d00ee00987e7005e005c00889f9142200e62028738805f152c4ce803912e20adc0174039802200bc15a83cf2db100be0088a110026005c2a58a01076626744ef8a7d0fce2a443368a9a802f392c008401587d2196a009c0110ec600ec01e8e25002627f40178039007a00541d683b1025e25b200ac017002627f401f89db133229f454686690cda005454a40178026266415f82b7152a005c4b6403f94220042017c013002200fcaf993fd002a2a5400bc6d5002600ba00ac013002228442a58aa30efe1c0c00a807100e61a1437f959d0026152c551877f002e01ccc0c84748023168c008885f00b21ad450e806d12d212f44a746b580b2004442f80130fce287c036896d097a1ad4540406d80da01c42d182d1007200f437096910535132e34e87da85ff) (ReplayFast.packedGroup 6 0x1844ae587db07b217dc3e392bd0f42093c0b2836b1eaa3d4c189803509fa075c62684e1078e13b490b81dd1b51138601a8f53242613f47aa8c4d0efe1d743e1869d0fb21844ae587db07b217dc3e392bd0f42093c0b2836b062603440eb83c709da06540ee8da9241e48647da90a90a7a58e476644bd86ee3c721e3c3ad199233146638b7b086612f428e887d17a63ccc1e38c708627077401a84fd0efe1d74bb287c3257a1a7436f82b10fb217dcae586190f423d4c7aa821f02ca093c7ab8da91d3e3d6c24c855f189a1c14b3996cf16590c1e82581c9247500d6038803481ab44bc886908922523e6486c9137029a1324b0c40718efe1d743e1869d0c321f6201ac77f0eba1eb43d08165049e3d4c7aa8f3f00a2124c6d480ef01c238ccbb287c3257a1f1c18984e127c21a8c3528479275e01c4183874d03da10fc772809d1eae00b407a8035211244d47669128806b3d840a18f63008a00d40dd9069207a40b48118f8720ee09c424480d49ec745cc766916a9ec33f8c0dd908e9e7f3d543bf875d0f423cfc189c7c3257a1f1c36f83132ac13d563ae81970f8d3cfe7a98f3f043f1d743bf87a1049e05943e187690d3a087c1c04f538eba1dfc3d0824f01da1d74bb287c30dbe0b4a79fc75d0efe1e843d687c30f8e3d6c34e869f0dbe065403c847f093a12643ec85910316031479f90cd219642ac8518f911fc613241388e9e9e7f3d4c7aa8ecd01ee3cfa7adc75d0efe1e8412798549eb31a742734f57832a1f1a7aad27924e244a429f83289ea7186c97e9077037644d279fc0f921b12e0e6ce8e9917062b8c52e8afa9dcb1d747724f3d8eae4d4a3fdc255076237ec3fd89b89d8f096476348ad842e181c23688ac9e7719f433f80808aef14742bb97fe9e6705d49b992b7280e4a5a790c2c315593c6e3b186370f1e55420f9c17503e53c5e311861f1e1f0594077894e9c8714742fe85d0861b1d8c18648af8d6e1ab430797ee915b02f437c939524a6219c34c90c88a07012c72140018982121c06b8503115e22b444293e9000258da785c7370e961572783c0f10e2a127428a4f03aa56562a194c573065120a60d488289cef400489e81af21a137be0fa8e771bde518277cc5190efa50ca778cfaf305930a60118c289ddf04a447f81a7035e4032775d1b309923e9a774d3250d465962773c0e30101394e3269560985300841774b39809e090c0404b378eae1d6c6094b35817a22a2496c2db04aa24b2476ca6911da4a82599c46d11ed168e5fd8b1f0b46326201ac037006a00c47d645518aa22232595d0dd035e403a037c44911de22dc0374b23888a145c2ae4b17b06a0c8a585c17f1b720eaa57ec4b1096600b2158c2b116721f8c3f28b371ea22cd2559c5bd16c2502c716837f1d610ac65598e5315fa0ac46148b3295b7084c77c42b185622b6c729877b042e2c5c5918b0b0cb22bf258bc6111ca52bae06380c5004601dc9884ac98a3a1092158c2b11666394c3078ac916550ac67298aeb166a3d4459b86110c1e2c8c1588b2a95fb183c5954aeb9566394c58b840315d61eac12c8afc9dcb062c3e34afd8bee1f9c59b8ed70c222bf4585890116452c5e559878b0fb61a7458587e7166e4eb476b95cb162e2bf46428b2a9db3100c26d4e53a6d22cccb189445166a2acc5858ed91dca2bac2018e529dcb0afc5378b2b2b961f9c59b4c2998522cdc37f82b1227e2c8a614d369275e2c2c2fb861107b2129c591851d15922b6c095877d156602f4c11899902da05d42338aeb2c8a0f34a924ac9a6d21844591851d16164ebc2018ab3084a2baa158cb0b156602f437c851d094e180456488d511a6236498d88a710ca20bc27d846708da2ccc3c386ff0cca084c6148adb07f604ac3be82b1055530a637f842529122baa564c51d1616129c30085d702da05d457594870a3a2c2c25386010bae05d4575816d156602f43da856915b604ac3be899908ce11b459996450046009c13380c7027e4f446dd8ac918523b3a771c7532ee93b8616c83af07113b6676c8aeb07660ebc59b876915913b661d68f3f15662b6c3f38b372b962cac9b48ed916662c8c3bd82170cb22c2a76fc51b08493b66308936916662c2c559956f166a618c729ce5315b53b563a6855d088a002a61fcc3f28153b4eaac88d49da301d41c04ecf87ca0b5c3d4851d0256246443194949d970b741bb83268a9b0b642a64ec99f2606bc7c04ec78dda4d82762c77f0f464ebcc344ec38492093c1934c3f878a30fa43dc2d910f53af6bdf85608ca309843284ebb893210ec2304eb7acb2179408181269d6b3a2c19182e126213ace22e845f0ed61582757c0452a4612149bf45098e0a037428449018c5e11b44804ea3acc2130ca8a4e9f955602f457a4e9b84aa5f0c43a838c9d330b0c15b8b849d2f18d43af874c9d170b741914e87848a0c8a73dc7770f0616c46f9852306d60cec0948e7a9d07483449d4e7d8dde610a73cc23d2e1939d604780b69ce31cf4a054a8d878659e413182df28be1b6c103818d053d216e3ac81f5151a0c044e784192ebe216a736c7a92fe9257e24c895f09bd39a63b085bd1ccf1dfc3d04e6581d61452731c4950a29397ebe886209cb3091c1c04b618a262d8272bc46d22e139561f392b49ca70f9415f94409783182409592f1178139463078aed1c9f))) (q (ReplayFast.packedGroup 6 0x185c7aa964b0b7a183c30c8fd91d463f7e2188fde9fb317143d7877f2c961c0c7f28763023a0c3c7ec95c70e993f667f38fd89fff334c6618cd127aa335a7f3c535004a031a7f2d64b02c6049c01080c71fb13f8e0b196e108ca4edc0148e97061e049a7f0c70518993d96382918e925724ac7b281a9034e3fd27efd18d0f3e10b48cb4f558c321c0c7ef8f5503393ea60658fa9303e46ec8db91b10986111a7efc6170c323f7cb0985c50c321ebc38195c72a613f7e0ce8fdba9b626767ec899c9f9b0afc157499d9dde3f344ce4fd98e0a39da7e6cfcd1f2d3f5e38290369f9b06a40d387051ff139de73b8f979f2e06a40d38fee9f2f40440dd90e09ddf43b480e81bb228d26164d08e2316720d9247fcf971dde261447f4fad837a417a153c67501010a8e15382a31f5a482a20ec41d085e47c27e2d177034e44ea7dcc74b06c93ede87781c7203d3ed62028faf1d960b7410095c09f67023405b4faf878a101476582dd2f05192ec378ea4895f137c01284af0c953a7e984831104161d340158534883346a420c8e9e86130c247c34fad8552477a6d6c7490e8e36b27d3c2e325e93e7607e97a2978b0ecc5e242fda9b60c4a17ccf8705fa0be48e24f979dde436a7c9d68506a52cf60f08b3c9af705746bd4f91849a3b9a7c7c22308090a9e15382a29f17487c81e81c922053ad611f8eb49f131a7c358829e9c8b1a7c358829c9af71ebc09c94130f1654aa664c69d2ee5112e664844a8527124423d428185020a4a20cc42b083248a2565c62d0c5e35ea563cac515962b1c7228ac095e358fcb1e818486132af41d78cb306122bc27c3d1c723de0bec85340d3a2b2034c81e4f8596a62d3c5a58e4516993e0e35197168aab48142aa9152923f1d6431f891f11cd3dfe8fb9151038640ca7a9cf7f1ea642f417d91d29f030674146819e9ef73dec84c48dba122236c8c24f7f9ea60be417b90a29ef7465c17d917e9ef32fb460b8c0b1c8a300a7bbcb8f173a2eb47228ba29eeb27d46508c8b1c8a32aa7a9d1cf21660bf49124f1180463dd26c9c033006e00c47c7434386863c443a6444b9ea6420c0a3909286a70094b6842ef873e1d320f4c1e906a60bba19bc7331b250cc6198833723010c4e22583129eeb009c0c24f698f160d7a6d6c10f1b593d9680381af21a9206e0db8fe88627206c1898fff038e433a7b1cabd159d0cbe19790de9993052c6644f61816202027add28d005930a661481849eaf05ec0164f55851a0b2a2eac51d0ba93a8e8c69159034e440a5adcb5b22aa071c8684b5b838206ec87f41199d462d6a021c1191eaa010c7f54f558066578a7a9c14d0296050c8714ec99d923e7279fc487089d3b9e0258ee69e3b58f405b4ea39d4606a40d38fd69d47420c0dd8fda88970c4c22581b503623fa274cd1050376456a069c1bb220503364b897da8197033406980ca9c333a6470c40d381ae03447bf40cb9f4e032c80e40cd81a6036c0668f869d3f47cc20a92089d3306bc0d990429c333fbc0db91069b531c0c1654cc982a205148424b7b8096037c0404947a11a3f740e190ae90fb251c43e8fd68c93125432445c3a02243840e4919089b323940d790fe86431c0c26c85bd079e049419081a528164efc3a58ec31b521596076951086430f3c0928763016a02c45bd879f093e170ca1c8321280609243a580810aca007caad4b7b824a502c2af874b0a4e589c96c44d996f6093c3cf84d9024a157c24c953f2ff625f46f68a0130a61f9c6cd4a018fce280226cc703059604944be8b7b06ee0dfc3cf940b0a5204ec2af84992a7e5fec1278cc90c52136432483c5033a27dc20287e72d9a5b9a500c7e5154d207e3be8a0086e3207c19983709bdb076c0ee808099931c0c15a8b7b049e1e543cf8cc91b530f3c092940b0abe1d2c293852909324b64a2f96270d0a02d49ba86e10d5a5c646f64ab185860afc5584cc9aff63322324c0eb0c9110de24c843708f219a423b4b7b8b7a2dea6cec2bf155533263818bc18fce3bb25c1c4271d592dee0928763277e1e82322c6450dc52d6e7ec908b035e42024ced00b12b706bc86c44758f1a11d421f85648b1f01142c74947835e06d484348a585860afc4a64649ac7a192226cc125034a067c046940b0abe1d2c293849509b21924a2f845e90fb06c47ef421f819e1d8c10f48298ec60c443a6458b8b162672412c2e51c311fa63ba8bc089c310041ff8b5a897b1294b6f444ba1a645040d7900486270c4c0e081ab037a3faa189c81b0352069c7f9421f8afe256a038c0351052069c0d68ffc806b00d44148824806b3ffc86781c9229500063ae88a5294e00d427e80710c3e18443ae87c30d3e1eb43bf87a10b2217dc36f869d0f8e4af4bb295cb049e05947aa8f530626075c0ee821f1b52139c3328f57079a11fc24c855f097a0f1c000906b2072419c7fa85731b3900060008fe71fc23f947eb857308950006006903f20f62e0c000400d9d9a1504002800d1d4512f67c18f791ef652c47c443c7898e130c836431380e24af4189849908f2087c7ad40bf89fa02fa189c7cd0f6a00d41e387050fd2251c44b877f0eba1f0c34e87db0f8e5d943d0824f02ca3d5418980d109fa12f474c8381068e07746d48f5b08fe141c27680bf89c202fc93944e1898e13047e243c78efe1d743e1869d0fb2) (q (ReplayFast.packedGroup 6 0x4d740788280840b349c2538d6e8213010c9b1810901a603540d2410980864d8c0698eef02124d1ca86410980864d8c2de80d301aa1aac356869d288a04247a785c7033a0e5c1eb829b1f265b541028059051e0afc104428f8fce266a084c77f0f5e057409c80290212041c14740d58c3a5432069c04301a603549b186ad0d3a1c0c18380ed05a20b2c0c59504860f540cb2b8624841338642e141e9a03a3ab206ac77f01a6010c9b180d5288a58843cf849f0b7a1aac356869d26d20f642d087031e9e06941cb83d70536092434281ff27265f6cae0874b0bbe189427e83070736488c2e140d58b7a127c3bf80d300864d8c30e800102ce5114b1086ab0d5a1a749b487030316077414e8de304121a1403481e901aa2f0462641e982fa05fc2ef853103d1082633f8209003a37b2069c79901a50e6e3f38f771ef23dd4269825910ea4c6ca0f8d1b1a1617a4666437189e641e2069c19d0f3e034a183c7e7057e3dda06ac7e70a71034e38180430b7a077414093630d56178c3538d7b294e18749b482931bc60dc406a8307085a034a1b8cfe10e0a251c74c901f0a863ffa15dc64f30f90a062e385c51fb1040e6d594b88087040c021818d0502040c02180ff02c616f4093877f0c1e185c2e284df095e192c2a78a1503090a060818043031a040c9c982810c76010c08180ff02c616f4093818f06e218d43a4879f162d0a061b8810300861dfc3d787030c1e185c14082bb063d0a0602181030b7a061c3d7877f0502185c30783710fae03fc0b181270ec6063c22581112c5205b42fb85a10e0613641918e8b05aa1d2c16f839b06a61914371964f0cd2152433a854701963baa33ad239084649422a4c60f02da17dc2a485468c8f131c2608fa48a93032c7d48fa1098e108c7cf45479ffe14e43a985472e4e146c2f585488a8f2e0466f8ced18620b346634539999a339c67893d519f913663b180ff062209243a68e9f2d4222b43238e7e86e3010c081818f0e060dc47c48e452bba61c21b8c1030502010c2de87030f3e1ebc3bf85c50c1e1f5c07f8163024e1d8c0c78371257e22b41a986db0e9a593c0f2812f1d6a1994999437186e22a34aa585468503010c08180ff02c616f4093818f030e1ebc3bf844b0bee168438193af0fb61ab43538f4d09b2183c30b85c506a622b4165845d2c5a0a0226cc77f0fb61ab434e876319920a7c1228317040e3b12225c18f0cd5106682a81af22290e6e3a6839f257d0be618b958e83cb0c4412481e485ef0bdc7c342e385c64b62177c7d505dd07a64c2840480871e7c081804303221864b1494db0b8e17143818fe503d10a3e74b96b083d33ab40658427200d032e21784292089010e3cf86190206183c02185bd0c2e07a4a8683532dc21bfc34e8f4f0fae17dc2d0870301960b2c140c4191fc20a3a065c5bd03d2040c30780430c3206943eb86a70efe58a43d783cf0f320be42c28c29115a54ba021c619034a040c1cd96290efe186430b81e92726032c37f82930d3a1f5c35386ad0b7a183c3d787030f3254bc2c2854f0a6a0f24a2d802b05960824c1a84191d8a08bc382804309b23f5c0d88fee84ff0b2c62641e98f3218640d286190e0607a4c3895ba83d3040c307966d072e0d4c2e2877f0f5e161438185c72c9e0a040f482cb04fd0a3e7ff87e7199a339c67e86eb1d1109fe2de81030c1e0d4c2e28617030a12bcb70861913ee032c00c964f2c5203cc52a822f0cea1acc14782c3008610bc87d81af2065010e225827f11b646c48c590910a86010a147caff15ea368457c41e98f5e1dfc08185bd2cda0e5c2c288ad2a5e183c1a985c50c2e061425796e12c9e4afc35d87030b8e0a0430c9641079e4fec14781e90cca1f9c6bc85390d673f847ef8c4c8a733a446668b8719e25c7463f42818d660924578987f257e0a043238f4b0a7122b62ed969886e31dfc3cc87af0b0a0e7c201952f061359fc29a42fd86123d8c85391ef1f0e43f48ee91c7047253940a6837085f34ebcc198f68859b0fec45641038206183c30c861705f20bf43ea87af0b7a192c16694db0f323f6c72642cd8b7a1ebc325964b0e0626743cc824d1c9a3f6c07482cc9fb74c2426f81a1061e1d343cec43b0a690c7e2de879d063e58b4726853506fa007c52a42fd85f2592c17e8102859b02d41664f7bac960c4a17ec6170c3259b417e950c91b7236c3828f7a85f3171c2e281031dae16f43bf86170c321ebc7ed96132826582c01481071d2e1184752897105f13f6e08190670e0602d416586190c2e3f6c833c619033916a63a985a885f3592ca09948720950bde17c90a505ee427a6e4c7330e921d1c6e442ad855a5362825c19f033a02d41eb503d8dc2098414d4eef8d3a5f1a4adceef207a06a44ad503da016069c7fc4fad9f5a436480581c722c93eb681e8fad1ff140f60e081bb2241040e38186190206068430b819f2c96536c4ce90358b8e17147f25023a06a454c0dd90fca03f40e48ab81bb220140762149007884646127f2c0e9266a01a401f4fd9807e01a41684f658fae1ae24fcc51d13f13a6674c90409eab03a401f427f9eca46fa081c7031fb2040c1e782ca82073d543d7877f02c63f642de85c52c9618643078127020604047558e971fca1f5c3819623059609fc35c863726653f960b185bd024e008494583129fb3) (ReplayFast.packedGroup 6 0x527401e4fe585ba0c9a7f1c7631fc53f3612c83dd1f993f8e56387a098430f9c6104fe1855251525a8cb512ff93f7e3d582d90eb653027edc9c910e915c6927924d0ae2444a7ecd2b707ba5cacbbc40af8dc202ba7ebc51910f53f5628e85f9263e4caa7e8c77d042e0f8c9d093389f6f3edc2eb4fc9894e4cc4bff44538a4e114a7e2d6a906d124de49b96709f77128c0c14fa98a323ea27dcc46d07ed0e4616c83909f6f1eacbf04fb5a69a373253ec339085a29f276ac73b1da93ece28c94fa9f5f129c94c4fa98eb63a7a7d2c36d05ae0f8c2d34fa18efa0b6c48d491787d6245a723c42d1c8d3e7e9169127066647b27c5d6312a213e1e3b18ec527853dfe0918125070137c66f885e4915b5fe49b5410d821a22b2722ce45105204ba76ac7330e921d1c76a4cc7998e418c89281bb22cd331e663900d037a3fea33dcf7f1eee06f47fe46798cf619e404041e383c628227c2c495276d3dfe0e08f769ef306d40e091489eef41948b481bb224d3dd62af8495281115568bb913b037a15527b4c7851d890c663cd83189ec7419489381af235d3d6e7ad90c0985330a47db91ac8db71e843af955e88971b6c2254f5ba17e14f429f90ba9ea7431492d4f3b8e7a1572775ceeb1e753d2e29286b49e77509427c4eeb87fe13e2765d7bd15bd0d7e3c2835e9d8b1d8caa84eb581d63eca5fac7530ea21d545fa43fd9a160ff45ca4a438d9a290a1fecd3318960ff46a44ead8482475274fc2d9075e5d4243dc7ab10f53a662048e8985ba0ddca3787852f0539fe0938dca9cab1d846294ac786fe2b1a725c261005939063b084529c3352749ed4dff81d639d26f1c4a725325eca4c7c681131d36c681081c721e12afe17d8271157d36ae00584c9098236c26d0c6fd2d2935ee89d972122ed331e0e081c721b532e67888353020a3d6a614cc29036206bc8314c29a24a06d47fd4bc18986111a281cf910a061c5a2c6c58d235d2e0e1eb82c5858a0b1c04049539cee10b4218895296b732a45d088cf18b52cf61f495c496571a8c35587168b5b1d4c2f583df0b592c5e3bb8e5495ff0f6c62f4afd87ba5f32563c37d01012abe362884e94bb0fd417f4a438d8a0ac24fecd8d0561267637a86cf04aa553ca4093a50e424ab24c7c677296e38b2255c4e309565bb22a3d2010a8e44ec0d7907e8a9f2d6c2a74435886a1204238481b80e2406c87581bb228901c60389009035e435a038c1a9034e3fda01ac071006a2cac0d9881a930b0afc53e43618e960d82223c483088d25d61e78cb8897342d487243f38f5212e2116d40d045908fe11f82d080e305b403841f387e607ca4a3c6012f3924b61f8892c8cb31de432c48e58462537a46dc60114b91b8e1e28a428d6f08c4a8d46b389565dc233ac5b51c95193e3a4898e847b08f459e46478df227f21fbc6f107ed111e06b84468b270ebc2c946458eaa52820c1c3e326bd06060c181808b871adc6ff4555a24a459c0df926e8a9f40dc7f781bd20011526b7388e51fde06c48084547836606dc7fd446387d2118a29cc3d5298d13663708e4089371daca9c431f863e4a1c7ea84c324fd10ee1f583e116cd0e6e18e897486e33eec26384c924610c7e18f8fc909823f4218fc4c7099249ea18ec6471dd50c1eb31840c85fb0afc1618aae845b412411682e106450aee57e965881a7034c7e281ad0366436a069d14921de06fc8e140438e06034c81a804285030dc494040438e06010c06982bb26c61aac34e830709c6143c14042bb81da0a02069c7af01a61dfc02193630d4e0aec0cc81930d56063421d85e3063e07a215dc0d305760bf40c7830d8f3e07a215dc2fd01a6592c02193630d4e1aac34e877f02c61ebc2f185bd03420aec271849b0a1e0c7c3cc8b391c9a0c3c1e283652fb50aee17e804326c61a9c06987af0efe16f40d0869d26d21c0c24f87991fc63934312831d0576145217ec0d3030e010c9b180d32c961a9c35586ad0efe058c3d785e30b7a17140ee831f0f322ce472693d1019a3ee4bed42f799160ebc5f640d381a6057402187af26c604e4353953081a71c0c17b80d32e4a0bf217bc2fd05ee010c381839b0c490bf617b80d30086536c17e849b04121c0c07585151dae02d45e042fd8086189417bc0d30e060bdc05a82cb0f3e034c0cb82f70312010cac980b50c3a4da42d0936329b65acc1868e5305fa3d4c5638f8505723e2a17ec7051efe108c2aa42f78f3e034c07387030502034c07381670312065c02193690e061dfca229363000216f42e2812d294e1aac2f182f7080a523c6f18b3906ca1d2c22187e71b362614b0f8f3b0156092477682fd128e3a642a1901e85ef034c0738167008606249b186ab0bc61ab4a5385c5025a16f4000819726d2168438183a927a254943a582ed1bc6110c3f38d9b2c3e00b412480ab1dda0bdc74c8be11ef2130480f444b83fe193a0f4cb8303d110ee07586248737126cb2b41098f161012069c79f0086034c084830da91e2874147c405288904263bf804326c61a9c0698763051e16f43d781091dde0e6c1868eca8737010ca2280d3078a1012186c30d087653da147c7af02ba5942084c0d300860f14a22810906ee1012084c5bd01a6010c24f83c5079e1d8c9b186a70d3a51143bf9369019a3ebc7da93b72b35034e069870300864d8c08482cb0d56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dac0038bcb00823e24aee800d1ee61efc0898dab19b5010600887490c6a18eca5a8193031202ac4eb832a800f0044054856d1c66124c127869f0f9205947b586b10c6a18ec143829d04160864003811d294e21c2003c7411daa002c01b8127157a404c0038f311e4a38e47548f37008208dc29e858e84331d2410c800c850f0044054856d0c3e38cc340824f0d3e1f2431a863b0326062414395ff04163d7405586112b0e36b2143c1930016111475287411daa059439d87470d621d2434f87330532275c96d94c7157a0d0c7958edd1d8237647ad82a51715086696c8abc81530044054861d0152004400584450d4e1d2434f879f134e1c5c0ef8ea51e9e06540cb834b064e0cdc10c8dab0c32101c9b187e5021502a600880a9021f1cec3998f0f0f4102a639d87330f4200440ca810f002203b439d81651c5a23cc1268bcb050e002c2228ea50e823b547b586a703160f3c1a58dc90fb602a2087c73b0e66043c3d042198d621a7c14d800b088a3a9477b8f131d723db46da8abf1c41044e089800a821f0044c468e330926043c178831528e608641a5869f1e9e0a3400584451d4a1a7c7a788611ed6004430f8f731b56101ca5487e50c22042a146c00b088a3a947b58f7310c2002c2228dab080e38743f387051292336a10cc1970021043e008988d02ca3dac00584450d5e1d1c358869f0e66574cada818b032a065c2ae84dd1e4e0a6c7a783d70c9e100c054c10b1ee636ac3f284068023004410c86350c760a343a4810f064652d4054850300a2012c6d28429088d043e281810f0036167c2de96aa8b3f0864af7828d002257ec281828d021e26a431b89b700a200442da89af08da3c342118f248a070864399828d049a02a4087849f30e2004434f87c50d4e1d2431b86390b6a171ca33850327920b147aa83231b4a15b455e42ad81d23c72146c79f021d077e35386350d3e18dc38b8e488023002c22281df0b3e077c087818f02c608642e28f910d620a34357809d00220ab20efc219021e0cdc0ef80a90c950a1e9fb8f5105a5077e0ef810f04320a340ce85c70b8a3e4434f8f4f0c6e18e42da94670f3e02a422382870e920c9c19b800b0c6e261c0fb8a0f1b56282c5038a1b0a8611b470d4a0f885e3c4a4c3ce3517050a362e285c7051a3d5400c96c68b3f06642cf440799b25fa46804219821e1e7cadd41df821e1714ae341179c223b3407b8e38822714f42a18e1e821f1cec39987a103be043c34f818f031a002c22286af0c52139408b863702c22b3c1bb87411daa4c5410c81130f920df407f8635093a188c9f085131c0258f40fb820f080e07dc31b8d9b130e17bc2f58a12880f05fc307840708c63d2471f85731e81077e358862901521a7c0ef81a5213a0a6c127849d0c6a18dc9f085130c4656bc3a3800b088a189c0878a9107ae0dfc1bb8ac7141e2bc2548d0932131077e314824f093a18d431b93e10a2600bc10c80a90d3e077c286810f0c465404ad787470016111431386b1011a3ad40c8829925e657fc1bf8ac72c7e07dc5078d9b041e261c3df8f5a930f38145138a91130d283ead7800b088a05fc30784070216118caea908e83ef002c31a8a0f147a112452b410f8e761ccc3d08629021e058431a8637093a093c9f085131c0200bc709410f8e761ccc3d0819d0c5203ac3a38749093a093c017810f03ee0ab2223c00b088a3a4c6cc839b1d1e111c6e24da5801611149ec8f2b1b4a37642238f24959f03fc3a08ed5024d2af655e94c9159d00367b5800b1e623cac6d2800d1c213d76aff8f5c9d9b002c7988ecd1c21384e02582ac8657093c3538dad1c260cacb36810a9c27093c6d6832b1c25427631a863b25e60f3cc1a4f6b8016121c2448f6aa1330f1471a806900ce0e02849c73b0e9238d41cb89649ee7002c7b98f6d1c4200346da4e1387da384a848c4870019423e3f18a4c9ebb10147ae4dc98e761d0419595df1b913d762318e129cc334f46858d4927aa34ca709c00b1e92384caeb8e609c930924c354df984920c8a2ddc5bb0c1637e270ec00b1c923d747b5908f1c390a26144957c887710ec5c483dd1901423ea1f950b2a311c2e38592b8a11b504427c508b9b661582844c7b125cd3d963d983a11ec93f16634831286c73f141b15087a32a0ccc8c1495b91fe24ac260895aa10b1c2c388928c9167568c45950838e5e1cf4bca87c2957f130c55f48b38ece4af49fa454f8a9e1c147d6412f825e5e4c14e45978f06165c2cc80512eba1b72284c8b30a1142063f18d3ca0f71e0c758859a9bc31a946f044d58b3611e42ae443989aa10e283cc5230b350e763d9839c852b0a1414a86b89bab165c0288dd4a0ef4a14866854124f10a0614084eb09de41ca835c2b716590a9e33982a6865f0cbc8714b8b96fa2e4c27f8b8aa06b14942b04ed1a4aa15cc88d4d1d80ee3b42408cd1d1ae117fe3bc88108aeb09543d596f485270a4c81a456f8ade15d488b45fba0d617fc2fd8d12a0d734643028d549f5f14747d75069916a28ca833c2b7164941965588ba0a0ab18bc3798e6ca08b1df454e5035a76a11f2778c46d1de140ce3f28d00a0430f8c379942ca03f0adc1298276a03b143436984e2a0371f9463e500984aa096455a4579a8e654ec2d085789f531dd41f097b11f5224ea803c7e519793ffe3f28d4c9fef) (q (ReplayFast.packedGroup 6 0x334428b90190b7a321c35a824f19fd30be42a87b5113d21563f18ce90fce339437e8921185e1dfc5b98677198a2dfc66f8ce10c5a1b144ef8af90daa1ae47478bd710aa19b46714e8facf2252404d85271d412d3609f8107169939d63b087c49c9b1dfc7a7866b0d3a4e0c3ed489f98ea2dfc673889f19c239341d987e30fce33a46728b73198a29bc66f4e4d96fe1b1431682bf19ca1f8c6748b73198a60ac66f489f99ce1f9c33b8ce487a30ebc5eb83b107662be41e88ce6812f31a404b80c68907180425386f9017a4e6c12c83f502ea29bc46d887510ee4a3c06c931b114e20b429082b3128e50640ea82330906051444f4e4b83fa381242bc85729211a2e236862f0f56147425389192c6655ac4518fe10d15392631787791f663732709c2590ef2085cb984deb8a3a17f4799499d85c226725b2d4f916c90c9e193842d082e106c8c2442d864e46542169188853b0b1436a8263079259dc14e82491ec12ffe3f28c1297d317f45cd4b6587da2d9226bc2651c95134626b84d10d6118de6a78cbf002e30722fdc5fb0c6d22e63f18d628d2317f43038d188ae314641f787e911721a449e643db87b615c25f2c7850ec62afc7444bdd8f0a1d8c55f953a911b2e245f18cf92ce22c12089c46d0225163e446858f1793180c4464bc596a60af4b678bc896a726ac5a9868f0d8a3bfc63c4bb5877a2f12493ce2b2e6a2c145f18b8919f20efc1299643124d2d4e3a989ab0f82384c4944b4da68a561c97a4b4b8daa1ae25a4c5fd0c023312327c3bd17690aae15585a917a62f5c5a4864f17b916a616b83bd0b510aae3be877b19c5074e45d8865077a074c5f28bff169a109c10b80bd0555074e3be812b03a6042c5a5821708460cf20e9cb5317d202f421481d2897712ec6f54c6d98da218a720c62d0eb20a1a71fd44f293538e636586c519d530861f08c20909f0efc4274e358d9a1b2c57d4e338fc634fa715c9ab077e5b3c1584e218c5e5fb24cec1fd06450ed61da899c9c3f31fc6668425170d38761e28a1c9c370ecc1de8bcc9c274dccb8a971b18e1345e987848f1a2e4c84bad42af817a4c6c45394190e0a0aba708c1771ead005e0ba875305b20edc3e0801712521a64a344e058f06374c4a44ab1956241ac8324097812e1ac26ffc2bf1e4137c60b694989bb30964a3a87291cd915c61d98e9c8adf15c42b78ed09bab03c47c54dc997460afc6b94dc59a520afc5c74db58a465d12006c00d17f11a7e3bc8fb88b3314ac28887912b06166423b81330d3d2cd62008b348b1f182c2c7416b86ca05ac59c4dad82ea4b2a003c007211136ae0038f649b4b001ca8f470b800e1c2a6ccc00721090e76003839c852b001c14a4319800e0c621adc00706b520a600388289a1f001c7b44cb9800e3e1a5c5c0071bfd2e0e0038ec4959f001c65c4abf800e594210fc007043d033600380cc9523001c7814a85800e39d250ac0071c9901ce00380728b23001c2c84a0f800e5eb2067c007019d17c600385f09417001cb8949e1800e5d324d6c0072df126660038fc2930f001c95f4971800e4a324a8c0072a8d25260038a14811f001c0474923800e58d22c2c0070b090d06003834091e7001cb16470d800e1c32438c0072a5521860039484903f001c4d64803800e25c23e2c0072b011d3600395308e93001ca9a4747800e54ba3a0c00725610d9e00383668183001c060473b800e248a399c00726111ae600392ea8d63001c35c46af800e1d32353c7831fc51a7e3388e008cf709649ac466382164cdc6e6465788da251a327c46d197504d609a8dd48c9701b464c46418dd21bbc6c1463b90ca526a31ccfc50755167e9de859e886f001c3c18df30b2210dc2cd46379aea17f46b146358e56083a315c51d30450cce823902906663fca177c0070f5e0bba2ddd0c912611676493859d2925167e6b285fd1aed163e3048d0e8aef0b741b2456d8ef23bc446a45518ef23bc210ac2150cad140e5db8217180d111e1f292a888733f0485c9241248a4244921441f8e6e2a1220ec7e31ffd0d86003879b0b210d2e32083438fc640ca19bc16d0cf50cd66f8937a86571c547fb43298a4e3902193c43108390046376801084fb1cf41b04091812210e20f1c27d03c50c561208342851b1df419a42878efa3b3a114c1491d5d08662fc8998841f1de491041f78926198a0efc6d91c55045e1f8881e822717e42bb410f8bd63b8a085c6071df102a6242832880230f74991400b80425b1a003c0a90022187400584451d4a001c02580a900a2013400886a70d5e1d1c2da85bd0c3207dc2ef93630c5615440858f6f0b76130450340ab8772200a054c0110e8e1ccc00584450aba001c1148051009a02ac30d8951015102ae008869f1e9e1d1c399800b088a1574003822900a2012c02686371d4a07dc10780ab021e061c0c98f271b4a1efc6cd410f801611147528007009a01443a387330aba08a40fb820f01561a7c7a7811702261efc52640ab80221d1c399800b088a15740038195032e044c6d58a0a8153107c0fb4007802202a430e80068153001c0878010800f02a434f87c90ada004400381670d621d242e281dd007e02ac0ef832305322af44f040ab8f3e001e39d8733000e1e82020cbf917c200362248c10800f00447198681049e002c2228ea501521a7c3e487411daa) (ReplayFast.packedGroup 6 0x4dcc17285d102da4f74493439d85320ef40478bc913550bd6047844505b20bd4b8183998bfa30ba17ac5eb28290a66047844505321dfc3d183d905ea0e641ce83cb17fa326c36582ff17310e761ce8bc717ce2f641d986cb286e24a47ec8b4e873b0f641de839d286e24bc21086771b1a3292210c6cb0a321d4c3d282d905fe5ba43368b9e873b31dc5c086771c720bfa1ccc5370bde10841de8c2f18ee146433b8ceb0c5a2e047ef87790cda33b21b0c77d1c7d0bd629b87a5011e111449082f50bde108442a8c310a3219dc3be949b18da33aa17ac9210efe1e8c1ec808f088a19b43a982f50796354c5fe8b99189e1b2c1de877b042e12ec3e042f5ac6217dc28c82f5169e140c5f38c07176e1be4236812b041d0bd6b1885f7077a0bd431d892f286e364433b8cea85eb30c461d8c5916ba50dc251846d0de202f42dd42998ea61e9404784451ab25cccbec8cf3181a1b2c1de87c1126224bc4bb88b50cda35c4b7486771ad6112417a946084cb0f7c65641338c9634fa098c7e319b5023e7a8868309561a046f68479086e55bc3c185b5088a0e1c32a8b610c5202047f18399011e0d8480981310266107c6e597372ed9023e38a86830d02023c6e592fb03d1023e384870f0e2a1a0c34080810f060e1c13282630d725dbc4f8808e84cb1a043c1866d053209941308c691ba6102c1ce42998e1e1c5433683871b4a0a643508eab19be547483d43998e121c3c34087831fc61a0c040866d070e0e6423b8da50d4218e44f88883011f023c25a46398e2a0e1c1b0813308120c9a23bc3d704ca098463482851ba6102c1ce9013159e06721cec59b08ee0d4c18943998e121c3c38a86810f063f8c34180810cda0e1c1e48a8511f636941ce8399072a0674809863891f71e0c7f186a111060d848098133033a4d9c19348838f0641ec4f8846901360672369cd511cfa352232ac5b50d021a0c3368c930c46335453b44798d0219b433a8e95261510de33b85b5088a0e1c3b08523301211e421b86548ae31dec67344ab888a55bc33b87310b6a25b457e85f709563d443f18a83149a29d4b678a20895728945288a792d9e2a1a222c4dd0956111439e87830f261434c0581890c3e4abc30a44458956111434086830cee15c436980b5301637b40ed804d003a014483d859b306a56d43a589d68da715c426e84ab0a1a1b4c314861f01ce076c0c48615095a6084b2c898e8ae312ac28686d30b8e16f42b898210166263a2b8c4ab0d0611143cc838719ca15c40598a548ae3137476b8e6f09561a0c34085c716f616f42da85a1088a19b41c3801f0036366c29a86150b1e1d1c16a88830ae2062447d45718b1e28ec4e68a2b144e15c451448fb9af61eec3df87b711f6299c5298ae5147923ee47d8a93148e29b42b889d491f74f547248a4091071854bd344dd8dfa5f94255868301d2323a255c4450d021a0c33b850d0cda3b5c25587610b7a602c80e97412a42187c59585f709ba1dfc3d1956f1cd236bc6cd816527b60494a058a6b0346145c9e883ad079e220c51789cd1456279c514862d0ea2045a441c8fb123e1bc43bc88831b9a11b49e789d2923f259c536975513e923ee52989eb2eaa2572441c77b1b9a11b447d88bf2691137628684ab0b7a187cba084dd0e62185226ec50d095616f430f97412a1a1b4cc058761140a1e0c30a44ab8cee278a222c44509ba1a0434186770a1a1b4c6f6980b0b7a12aa222c4dd0f0a1a0433b850d0cda1b4c76b801d00ca39340eb8df706d61e7c1bb95bf203a187c255974109be54845958731088a0ad46cd861512421e8cb6183d912120eb448f843311064c6c47c8e5b1b9a1bc44c4978b13d5396e72d8a6c923f28bc4c189e713521b1448f4e5b9462264c46d89f49c9b37dc3cf980a9bef13743c28677190e278a26ec7850cee14343698ed7070e37dc726804d003e006c02780b530165e9c2de879f0f325ac41b284dd05ca0b7450a83d719bd39366fb86830a1a02cc5394df78d021a0c6f68e4d2fca19dc286801f1cb616f46fb96b29cb7064c0338e4d2fca1bf4073850d2d66187c4c787311e961852726c0e70d06323e05a82c8990727d46478c9127aa320a144c0e90511367612983f299ff14fc2d24ce98c22188a673c6f3042e4d022eac77d0ba927e62fe89f899cb21c494a48d1a83e129c468885099c705d430084a7304d338609580bd0431337ebb685dd033d33162da8042940b281497f4a1994322afa57ec04d1cb529a6b7e893087bb21c409f410387ba040c57e426b877659c41358a6898eb4f749c5919297af1e0c4a4468b8ef21a2a5bfc25907ea4b149669358935b1e0c4d64b49875e1eac12a82c314950e9e1618d9c860f0c1c1d346b58d6a28361e6866a8d6b1ad43b48a0d15f31f947a88bde941b0fb41e887e5141a590457c88732a9e3d445804af98eea4af47a88cd91fae33d2506c7cb104e2c0495e94cb19e91ad63f28f5118f91a6e1e6917a87a330bc67383d11ea233921e8c3cb0fca33a21e5cc2f19ce39341e88c75185e339cae58cdf0f520f2c490840329122be467293af0dca2dfc66294930d86338c12984a70ff218bc34d43d1985e339cae58cdf141a1ad41968b7f198a0f4424146b5985e339c35a876917ad1ad61ef8c2f19ce572c66f8175293e21dc3fb877f198a2d2425397050bae))) (q (ReplayFast.packedGroup 6 0x6400f871704a209641298a0312e60f2433b8dcd150e23d447492e52d1229440f789e32e5212d43854717888a289436584a3011e299c3368a930de218bc3d2880488bf117c33682f307b23d445478aa7011e299426ecfb52f61117e37e867709ba117c54144dd8efe1bf433682f3009e012c02684dd08be2a3c2bb89dd1336085c05e8fed025655bc5324577809e01342bb44dd8dfa117c4df866d151e019c027804b00d21374490899b0702277405e836d042e409a22fc6d108be1c5a26ec4dd0da21b544ff854d12dd137637e866d0e2e0ad422f8a8f13fe1bc416c89a5133602f4081445f80ca01a4b2e82c885e719dc51782f314721b44a3d869b2cba26a44f3854d12b10bce51e8a41147619dc517801f00d613745038a2708be2dcc3988a290ea21e943368a31145638a428e943511aa234c4bb96e90b7a157cb44812505e626a2513c677145e289c5b996cf145529067a887e3147128f62fb96311476023c2b14a0593a64f544ea49c393862a3a4f8ca6d0bda286a4f1c01f00d616f472a89d78cee117a4b2c2e512c913b681491e709da47a24e6ca610c2629c242ac0510096215490d457786ee15da4e1c051009e1becb0e481b80a2012c026881a8c9f0d24ac393ab0c9e102223bc61f0c46061c23b496d8efe51e2140c28130b1249e0d097a90349182e305981c90ab410c276921e902f419c5cd40b781d602da262c91f02da183c9b49685063611f4006881716e62bb472894450d560f642ef84c50a2e21cc42a8a651ac2010c311861f1e1e3ac242ac7ab26d221540218c1b1b06353416c875b2dd1215642a8622923f183c9a14855864a062c2b74817902e2dcc65e481786363284645860f26d227d4236968508fa010c30f8dd516ee0afc303921a898b527cb7d8b56801b205c49383af1386300c48f885512da010c2628be10c1e5a144d28943157a0bdc3038ca70c46187c9b481dd1cc6305c23e8c53089611b4006927493870c6c48f48558fbe247a262c817124e269455e83ad2aea215426249a5875e26fa4c7c6f7308925b61d78c1a924f205c4ff8abd075a247c3ef8855191631fc2518cbd09fe183c18d9369194227d4303869e923f205c262c40b0989205e42783bd0fbe1f9c40b485590aa09844a148838dd6128c27f84f690ab02d4b9e850f26ea515cacb44c5923e2fb448f8b57137e227442a8e85017a220c30684c51806205cbd893171f99247e1d788549213186cb9e48839c0e008c4414855979e33044ff88551c0e008c5bb888305ed21561d783bd1916183c47d9007098b0eb426294db2726529c0d044c588c6131442a88fba3824be242acabd2aea18342fb86f5077a0ebc5bb8c7f194202f425197b1127e229c27d846d0cda27d2262c4630c1a2154262889da382307a441c0c7138513163f184c490b33dec0cf44c58c16128c5e78c0316ae5ec43ba80bd127e418c4548ddd098a5f1242acabd109e55d45f0484f8fc64702412c9bf076626923efc60f195e042608487de86830d043d048179c36306a345c2590d1517560ba851d05b60fc42ea87b9102d1db677a8e6c8e5f1d8c9e888252cf20f141ba87b317ca0ddc1e287b328de1e141ba876305ca1db455f83650d7319a473c46a187be527a344c255094a05d41ef83b1097a1c9c74d4655a31240dc0d491548997132c3e144d58a461352327c78910e1162667285892825192e2d880428c7311b410745c18ec2170475e855f02e23ac22e8c10527fd0c4632683111052254475d44ab81fa04ecae784aa8b871cbc79d45bb891605543ff45b3862e569210fc1632c1258842d98355043d15660b1964b268a03f480990e90afe2e0a281c30f0d5d13360b08e5889771e0c3d08ef31c5d12ae2bf88f288f3127459c44778a463dd222ad34501fa592c1a883450ab215fc3574245848a34dc2f78d68848b17b49e2405980b2098c1e4843723c624240ff80b5048a1154b5f81272c22137c286949c88ab0f24131890900b209140ff8cb703ba0f24131890928ae478a122c3c904c624248f18245016a11540ed8ded1c12116426f44558792098c48491e3048a02d4b5f81231c12137c2ab862880b30f2405a826300b2535a21bc2ed02ee4f7202cc3c90b862164131890923c6091405a805903b63bbc0d084551c210e7610b82b704a65a4a17ac6cd109d0aae873842f22150a662f79436839f023c22282990bd60bd40e7867705562f8c6028c13094a17f4b178e2b1356235436a83ad2382098cb5c42ab8f0a19dc22287a32c6224841ec85f70bd62f120e9c5132b91073e17a8299011e11140e7877f0f4658c433b85f703a626ac5e98aaf17b5074eb1885f70bd610140e9864f0cda0aaa0e9c51b0bd658c42fb892511b220bc46988bb11aa22741ec81d3077e10a456282b115762b04a5684cc83a7146c2f5892511b220bc46a931b11a612941d686d504c65ae433681d31771073e2f58be3180a2efc2fe962f07ca0f6c3be812b1356234c46c8bd1075a0efc211842910ca20bc56881cf0676098c6f842f585320bd4b1885f7073a0ef44d5439d8cee58c42fb877f0f460f642f58753011e111461783bd16a624841ce8a4f185610863be85a8873b1a24362828718650e6647f83972d490bd614c82f5011e11141ce8c81073219dc1de8c2f0a3617ac3a98cf90c5a364414389291872) (q (ReplayFast.packedGroup 6 0x365c812401f8212007421c873130a6007a128d1e30a29007e034806707020194168804f003e1f9c54589d91376265c3bd83fb077a0db416b86f3042e0e748f083c912d5007e0278a9713ba26fc1b6899b08be0afc8ed401d8e62042412883ad096a01c427e83cb0fce614c00d8019003a007c54589fb1376265cc2683df28fe02f443a88a728321a6c4e6860f12f112d61d683cf096a614c25c8a8f152e27744ff8985133512e6c2987e7151627644fd896b1bf621d498d9021132d094625c87310212094425a9853151e2a5c4ee8321149a259451c866314c912e60848251096a614c3f38a8b13b2265c4fd83b314f912d63c5857684a304243988071096a209412883af13fd12d61e5806500d20b4400d80190096013425c8185096a408c4fd82bf12f512e6028804b009a184c30784b90c3a15bc4b744b580ca01a4168801b0032012c0268185204612d40ba869a896b013c025914f20061f9c15289968797131454b8a7513fe266c51c82bf14dd09461de8824821309441e5860f195e05fc08443cb84a255bc37e80710a1a1cc400d8019003e12d40c28b4b12420f2a128d56f0dfa01c428687310032007c1288921123e12d45a583ca84a355bc038850d0e62614c025804d0cee2dccb1888f50bee186c6cd88ff10361eec3df87b713e209445298a29131260ac4f5425188da0944a1a8a068797614c43f83cb151e28e4532845f0cb10f2ec29889f143630bc4ab8a07079625fc3668d9c913f1b2c2f688b311b6227c4c18a2920aa2354b17489f8c5e17b436587a90de23f2444f978913a1236e3d4804b009a28c452c89d5132604ac37c80bd1b763f22459c8db1166259c129899291b7260c1298958916717b444f82531faa257244fc5ed1faa262243fca7514da25845158a131c6a274c4c688558f4a3eea398d8531ea201ac03493a287ab019c00d801f00d60f5452887310ed24af4b2089c7024e1184543898b12e607d47a8897300ca01a454f82d30586472c5e1909e8e6301c4398850d10a91cc60388aa707aa294400f806b08ba1cc451285ef144a0194028806b14761454336867715262a1c236844924e51cc61ea8a51144a01c439884fd14ce183453c8a3b193a267a398c3d514a21cc45538071009601345008a9f0a1a28942f785468e630f54528807100a2186c30e8afd14ce173c5538a01153e14343368a3b144a2a4c30385ef10fd173e032806b1ea23b5c28a43d580e2173c30e83d48b9f173c2de86228b9f01c430b83d580e21cc453383d514f21b5c55385cf10ab280454f47058c2a188a2e7c51d09fa14343368a3b144a2a4c2fc84a70bda11b43788ed30b9d1b5e028804f00d201ac7a7882726aa3d621eac071003e01ac2928e551166280454f850d13ad0f2e1e5812b13950946536846d145501c6128807107aa28043b49641257a1f944b982c3141a227a1eac705152e28343358f4f0ed227ec1ea86d7137625ac53f96ef132d1c163f18a9e88bf117c4cd46bf817a266a038c25100e1117e547821713b90bce9ea89f480e3006c00c801d003e2594038984d008625343f38a3880e32594179985310aa183c0388a6114b227ac529862f08be60ac35d86bf1e9e2992038c01905e6006c42a860f030a2594032805100960134034899108be11b405e8071103641c400082d10d3640ec46d870513f52646c2989f514da1474212899290ab2594c29806500d24d8c34e8f4f12de181c168885513222a2c15f8992932325949b1869d1e9e25bc22f80bd12f301440258d8e92df29843f38a6492cb0144026861129fd117e22f8988929b0004314469b94e21f9c53a445f932e010c9ea898d0c1e187a179c45f30a60bcc5458997042e614c5458051009e012c51a80bd205640b423684eb14c2184481842f385e61f9c506899a85e7117c1799853141a0afc3f38a8f288228e222fc43913b21f9c50689dc88731e2c201896485e70fa41ec944505e618444c442f387b20bcc4cb898330a6264c032804b009a4f544c6817f2a22153a179c3df07d225ea128c2f304a21ce45208a3a85e7094421c82f31ea2266a179c2f308be1a6c10b8f5111ef19b4547469b9ea227744e1869b11d3023c532469b85e6014402584ed88da02f482e445f80a2013c02584ec85e723a439c82f307d61a6c22f48e987d2266a44fca03138e25cc3b28a868e2f0f844ff445f933e0f844bd443984a21ce421c808f1c0510e6128873900a2007c025804d00d615a4303866d1a2211b422f8981223e417430a81af037611144f1897922c6217c22e8619030e062c0c487bf0871117e3f182f387d2267a128c25108be0bcc2228019003e2dcc25a808f0cee1c5c4c4889f13221d4447483bf131a5ff44bf48e98dfa25ec5a5894c913f19dc222808f16e61c5c4c4877f0766227c2bb897f16a2263244fc383080920162f68dac8e2f614c37e867711ea58c42fb877f0f6a0f6437c8717080615dc40288e9113e294c365982a91eb18b43178a7a91d323a450b8a130d8a60aa474c2590df2272443a88d528fe38a44d9480593ea2794c2b89eb13de11b42f688f68e2f006400f84b507b210145a58717140a274238bca430f4a1c5c53d8a171f760ac238bc62d0d8a02f438b82b713be28fc536471792ce25749ea896084a3117c3f1845f05e6267c0478a67088a28943368a93070e) (ReplayFast.packedGroup 6 0x10c3d7870304a2336c000896d0eba572c66180971e9e188c31486eb0bf2129c35d86df0b2213f4be89203074e1cc438380e5121e3e5c02743c384a2336c171c6110f120f543ec42518fce04c666c813116fa0b8c66b956f19a2094463983c3185a4cf466143c3aade33443c58cc3195e2b2404b425182623364ab78cd105c6335c5be86f3124230b410b83e304a22bdc3548853267e1ff4661425185c6335c5be8cd90262248461682172ade334437e8b4b07a62f543b183c3189259e4bb4822d1ece025cb3e85fd04a204ac17790f887a704c466c956f19a22df41718cd705ae0db47e88cc2826333740988cd919ba0f4c04783d087a715a435a42e38cda3362060c17505b20edcad69590812f025c69d83d30fce34f204bc097162a0f4c1718d3c812f025c2228cd31a0e0f3c33b8d370c5a0f4c69e80c119222fcc5c8825909a61be47ed43d39dae1d7404b80c11922334c68392bd1e9e5d942518d370dbe34ec58a86eb16920f4c5f946e3894602f437c82590f560adc36794930783040c42887292539025e04b866b1a79025e4b28097162a0b8e36680c1192209541d987ab1722341c15b86f9017a524c0818851088a1c7c39487f5108e4a74669956d1045025e4b286d5018232441d987ab0fc634fc22296310cee0e1c37e8d0719a6557c2fb8d371c72025c5c886f909463f643168751017a096440389290f8241449d484c109ed0306060896b0cd503064b58d3d078203043718c4481830f0419680c105be5cdcb3c817b086e098c69e896b0efe252442483092cfe2574171818d053e1b544b2484981820b7c1e0832d2e6e1dfc4a4843712d631244f4967902f62e4469c822d042e59f44b0802d1a5e10fc09590f508da341a060c3c117e6212462284371a7a25ac5c887b3077a1f9c3f18d3b1a7e1b5437e956f03a634bc09f80c102563fc405e8d0690930f0469e896b0dc747fc71943c1962a34f44b786e317e6259c1e087550d9a2e4412982b70fc609dc69f884912422174a678c448dc71114669808f162a1b345c882530f4a1f8c69f877f0cee24844a48d070dc6311418497891a71259e0fa896692df259469e496b92d634fc1e6908092d72e441e683c5079234f45f98b1512ca248462282d706da09ac4b3c6771a6d1a6e34d805892cb1f9c69d445788ae00b2397c7332e7d006600c872e8b8300642e040598032016226bc01909ad258600c8e04853b006414e4599803216624aec0191c951a9e00c86a692b300647f1495780323c3a4a7c01921150a9e00c82a6865700641954679803219e219ac0190669253600c8ac69287006456742c580320b1215dc0190575247600c969a91ef00647d348f580323d52171c01905c523a600c8dec91b7006478b48b380322c2a452c019187d227e00c8ab282e300640b840af803202ba36ec0190db91e5e00c879690ff00644ca482580322a8a40dc019134d00fe00c803e8e6300644a74469803211a238bc0191c591b5e00c894283bf00640ef46bf8032389a34dc01912e9198e00c8e248c27006471145cf803226f22bbc0191c2d15be00c8e0c830300640c045638032382226ec019136912e600c8e06896b00645dd445f8032380221cc0191bf910b600c8df4807b006401e43cb8032379a1cec0191bc90cc600c9388865f00646ef42d180323742128c0191b8106ce00c8a72821300644d040b780322952040c019123901c600c8dbc80d700646dc4069803236da033c0191b65014600c92fa809b00646d3402d803200b2025c0190101007e00f8331210d007e19790e6803b071c86e401b8366405a00cc019003a01c43f185cf11d201aa00cc01b003e01c4025861b103611b400e87e3003223dc035401980e2186c76b80188097007c025804d006a007400d860500e21874084801f00ce012c02680691af60144847806b136202dc29e913920fa06ec8ba40b7809601348b7906f037644b200dc01d00e21f8c2e78a388033042400f807100ce006c00c87692c82049c05b819c821301c4084850d0dae007427e87e3011e19b451c8a2111ee29946af84a308da18141fb41098dae01ae084801c80cb063c81a401f803e01462e78070803f007c028804d00ca0944a7f8a6480cb01ac0bf816d003a1f8c2b487cd0b1e29d451c83ed00c901ae00e8569003e01c4025804d0ac6094438b82d11ec6187403542d1803a1f34205406b80a2013493291270ae649b2032cfaf2f61013e9ab9590803f00741f6801f02fe183403587692c824af402789eb135e2574a658a56809f007403883ed003e05fc0b6860d00d61da4b2092bd079601a4033861b0f9a0194028804f2f620e7449d840b05924a9421682d1070258741eac69d1e9d0f2e4f389a912b2532c517439d89ba0072168c9f5293e26da035c0710bee007403582d10a1a0422168c01d0eea0fb403884fd04a228e451084a30d7e22a2128c7e3003901ae3f18a64803f00743e6806700ca01a40358af1003e1852084c7e50fc62a5a00fc0710c36042400e85690fca1f8c00f410980ce019400d83cd0ed259049b790191cfd007e532808f152d0076032804f00d20f54c2987310212007421c82d1003e0f14128839d152e2a2c4ec899712d6085c1df82b723b90946084801d00ca01a4168807100d609421cec06500d20b44c29804f009622943f3845f1336)))) (q (q (ReplayFast.packedGroup 6 0x874421889b0c6202242b485830b0e3ce479185810379022619686330c5e028c75f821d107a011c02a8e0f006618c41928e5d01f21fb404180892a52375a051c34d06b23c0420b8f1880bb53a472e405b8466206c76d40578c6218b479f81bc80ab015c02a8f0102ba362c117823b046a08e476d8ebf1d4e20941ab835d00b60c4424f88291e523c7c0258ee70afe03a46eb81f71b462f04791405781fa0cb46c586330c5e18b402b90130a6e155c78f805b1d7e087441e88891296549c791405b86ae0d7406740579b1604942ac40559b161152029cd8b0c6618bc02d80531d02052c0a98151028a383c7978f011c6e01541968345069a0d440678ebf29c2055202ac0531d02051471b814b1c1e03f40a88f0102a63cbc02e81411b1618c4317862d1f3a12acad485690a6e155c79193e71e3d014e07a80530ba238dc0a181871c1d014e07a80531e0205340a38e0f268a38da029ce5d00a6383c0a7879f1e5d014e07a805700aa014c319863103263cd46d18087268a38dc0a480fb1e5e1fac40480a3098e06f630e8f2882ab18cc316831681eb015c02d86330c5e0cb407a8f2f029e05240aa8e0f1c6e3c040c380fd068a0d341a88e5d1d7e087441e93e903790c5e17883170c6d06f66c581931e6a368c04380a32c6e12dc2638f1f1e5225447c288f281eb0cb402a805300b618cc318862f01ea38dc0a18e0f037a3afc10e883d030e1c6a0dec0f51c6e051c78081431c1e0d1c78c8187037a397238dce5d01f61fb404386e98326368a31ec1871cb918de0fd8ea681eb0cb402a805300b618cc318862f0c6e375c31e80f5020a03f472e8e0f011205343f68f01107a0d3410e8ebe8c7b0cb402e805b0282362c31986310c5e562ca9390e90ad215fc7918b8308e22264420821d0c7918de02e805b0282362c318862f01c202ecac5952721d215a42bf8f23170611c444c88410c6e18f675f834d06ae3c04067814d1c1d18de319862f043a0cb40618021252918d692391110392413a310c87d2129141e7bb81c38a0e070c0df8ff28a0f40140e490d2899f1ba43758d2c88ef1f94580441392922e0c20442cd859a04ac303846d0c690ed63e78f7120f10c061fc83b485830fd4253860102ea60ac393871b0e421ca443642778c1a3d7cb42847681af32d495e8cc0802f005c22280a0815723ec44e40178156005c05080d704ee016465f427780b208463f38cc081af5904055c0a11dae02ac10880d70f520b2cb4f82770bd636245d986ed04a60eec52584a71a5909de0fa863d2ac24732108c01715e62d0c050936f0fce2d12055c01717a202849b781f0802f005c06b80a10156084413b82c3058109de06b8017015609dc60f8ed7014109de05080d7002e02ac13b82c19dae2d1213bc017042259d420b8300842361d460e40ab870618f459b86c50bd6235c3e08931044a1f9c60e8b4310020b6412a89db0156104c13b4017ac820e0c06b801701ae362436285eb0c6d005eb20862d0d7a005c5d9982b1a59005e35e862d0bd6005c5ac982b17dd07c660e87e7183d035e31e80ad01ae3264362862d172e60ac68640d781ae2c7c5068d510d8a18b468689df172d035e02c80a0815b08446a840a1815a035c05081f111ce520c5829641310507c605680d703e2129c667429f8bd6005a0f8ccdd03e2320414f8a0d1a090a7e9b9929b0c02333a0f8c6bd0c5a1ea47638b88826717f4c1440ad815a035c31e82110e06251206bc0a10eb207c402786c7058235442f680d7077a1f0449889772d1207bc02785ed077a1f044948d4f163e1b5402785ed0b9204cc13183c92cee0a7c96f8b9718ea0fa40b68189107e46840db9056858307c431e8211941a59042d141f1815a340c05081f11a0a17240e741f19a061b44b2e9391160a153464040d7b07a50a2056c0a10bd2146c3ac96cf0fc2129405684fd0b4217dc30f40a18c7a2f8c4e289c117f6129422485e9166e146c48785f7099e4b943f080ad01ae239c47785a1091613f49b988b72d6e28cc4ae80872e0e207444b880f270e0284117826d03e2084416096bb0a0d0b06136822f0e060b043108bcb2abe472a4aec51b0bd21124519814f0a89243eb678bfa91db095416c84490b9637bc47688e708265d7a482c3dd28264d149df48ad8a2e2f5ca0d486b8c5e0a1a424c0bd2085201e6df88068f97322c65e86fd1092328457687cb19552126ab78cbc904703b48fe8628900f3474ada851502ca18a23fad76d0b0a067a2b0c561145a157a396c72d0e3e2de47a887f48e5b1c7c3968b788feb1f945ba472d8fc62dda38fcb690e5a2dbc38f956f16da1f2e33682f28e3f2dd43fa8b6b0e3e39a43b08b75198a1dfc76b82e300021f2c80c9355099618a41658aa9297a4d1c24e82c3115a063c73b47f596ea1fd45a387690e3d1fd65ba872d16de129c3ad87e716ee3b5c5b385e909fe4af40568b708e5b183cb188b752b961c7e3f38b768d2f01ec03e84e684c309848d14591868e3a2a1f1d4630ba6129402743d585ae1d6c28d84a50d821ea431786e70ef6509c710872d11a61a5c43597432d6d0f4eb6b81a087870b743b1964b157e0d4497a4373959632640278bfb1a8a2e5c6a586c709a60964482420386e6080c74543a78f222e0a098c733024d013e098804f0fca3372128d7d10c51013e1e18cd10262) (q (ReplayFast.packedGroup 6 0x375c9bc8f351db606346d18031098e142402b4037806e3c7c0018e370ad215cc3c68f22806f0124797862d0c6200dc0a1404980923ca4030804900b63ca2024c6310c5a00dc02a8e0f00923cfa02fc1a71cb901560b1805f1e5200f476d80551e0210ac030c61d1d01015602f8f290c6218b401b8055089a058c39880eb1e6a13246d1405f8c5a18c401b8055089a130479a405582c618cc316805f090e12047948f23007a3b6c02d8e8100aa03bc41e964910663a9c0fc82710dd1016e0018e37034e06bc023ce5d2a02375a01bc037000638dc44788871082011c740805b08fe017c24484871e5e3ca40398e0f00c20394041c1af1bad01ce0018e37008a18cc31880f70fd606bc04194f31bad01860018e370c6618bc0b1846916723c04a178ebe80b7011c7408891006e015e0018e37008a014c0d381af036239746eb8f1926f23b6c06c8061047608cc11b8f011d7e3a9c0f083472771011e4438037008e015c7978541000a383a02bc88f10820154442880d1122221c01b80031c6e011402986330c6218747948057019203b407080e700c23b6c6eb8da300b608ec11b80a5010a3afc7808ea704da1fac2d980f71c1d015e30e8f2902ce223c4208055110e224c01b80031c6e015c79182a10c323ce202bc891000638dc022805309220a5c117806101a203746eb8f911db501560018e370c5e122424384811e5e3ca4791816701de11e44ab96491d7e3c044728ea6808f224441080031c6e011c1418e0e808f221c01b8005800638dc02286330c62064c0c38da31cba021c07d87ea8007001402a8005008e174472e80f900063c7c029862f295215a402b8895086a3c8c2c38f2f0a82544c0534057808e000c78f8889014e3cbc02b80498a863cd2023ce81000a011c797960912aa39740d68f38808f00149a28e0f00063c7c02984890a8205044448891118a20842d2962b0ad201ca001c005268a000c76d804929524ffc0838047106e008401380291c1e362c0518f0111ee08ec0a594f51d4d011e002804927fe041c0108027005252a40238e5d268a383c6c5881d01463c0447b94f52c2e3a9a051c52f063101260018edb08623a02023c005268a383c01980031db6028c79480dd00a617449f696091ece3a047808f2f0ad208ec245805d1196232441c8049270e052c79180471d4e3afc0f0964c814712540018edb019e3a0405180db02b610ac78040db800a4d14025931501d6066a051c07b00ee000c76d8005014604da067c49500063b6c002815919aa03bc9ff80a3a68a028c0b88f008147383c010862f0c5a092423c8ea71d7e0bec41882a50186375a039cf671cb90176029800999fe3cd2001c32b00ba3c0403980a3001215a47408f291e5e122c06d8005268a3cbc0298e0f1e6a00cc29f8cff2c1a2314464800310324e1c1b7811a801301cc74080091bae033c08281a91cb9033e002813e801300246d1808b251500260028f9d00e604fc04f8008814701cc74080051b16057424b8f911bae028c3a6813a8147160c067407381da05640a4405d800a362c125807280ab4d14707400581463afc002815b06923c6402e8f1f00aa08bc1198edb066203b407181391d01015607e8e0f0066017478f800501463afc02380551e5e0cb402986330c5e087441d8841022a091c0a28edb028e3ca4245865f0ffe368c06880f4828f1254078802e828b001408a8247065a18cc31780a31d7e087441d80fd1c1e00cc02e8f1f06923c6402380551e5e014c3f88f29092a33540178e8101ca04e60da8dd6822b0cb4319862f01463afc10e883d1066017478f800502b60154797862d1d4e1adc136811509163ca401e824f1db619241388da2822b0cb4319862f01463afc10e800501fa2104707803300ba3c7c0ad804700a61ffc064817081fb017478f800506a20d140518ebf065a362c319862f0c5a03f44a890132a3a0bc4753823129c5017600283491e32056c0518ebf00aa3cbc19686330c6218bc316848900ba383c07e8145046208cc7538edb2a3a14dc227888f110e210444982210552375c7c884931e4611c42b4813880bb01547978489000a0d2478c80a31d7e0cb402986330c5e15040a0888f11222104410821d044208cc1548edb1bae038c9bb805c800b028c75f80551e5e0cb4319862f1e0208d410e883d1112051c70780051e3e029e2448140800b3c040518ebf046a0cb4319862f043a20f441981471c1e052c753947d10324fa402984991ca61934a7a826d00561184b138537096e02d408a8da3000a029a0a5c6330c5a0bec0fd41479e020cb4319862f01463afc11a821d107a4fa46c58157028a3c7c24c81472026154c2ad835b1e3210547408187032639746d18031029609341248edb0fa23a9a0a5c32d0c6618bc0518ebf046a0874420804700aa3cbc0258cd5019216ec7944149849a0cc20a3ce8b0f0a0c420a2c32d0c6618bc0518ebf043a20f444480551e5e18c431681438912113c29e8f34828318c43168541089d03d6a6d8dd68113283c2e796a080ab015404480f51d7e0d34780947d04723a9c35c930c81eb022411a879f1e01033e0db8f388113033c04480552c42067a067c089065a18cc31780a31d7e0874421889b00aa18c42b485830b0e3ce4791858108e63ca42798dd729b654040cd4089865a18cc31780a31d7e) (ReplayFast.packedGroup 6 0x442421187bf0852439c7d191951d9609d4463917c82330b141c3811909665b1c3cc879302a328540ce41199d6e23d40ce403ba5be01041c3808f00761d34b53403b8082171c2e2803b1ea20b141eb8159037a1e140d8839702a219dc22285372e920e1c30c892b0a8604643cc8a14837b01042e385c500763d4416283d702b210340d8c08f02a2186430a817f0625056633b84450a6e0104ba4808f2c622484a0981f8807701042e38677088a14dcba48387011e1d8c1e281590efe2dcc3d186fd157e101433682dd1a1e0ddc01d871106ca079c75086b082b30f142e3840b08c62f74a0980f90c32062c28340f9862608540c785430c41010602080f906f6057209dc537088a023c3e681cf027503e6222819b0c523c1c193819b0c52111427e866d02b217dc02094731ea2023c0d886150f9a073c0708cf11a3635bc07c8d568363066c31484451e0e1c3c384851300823ac4a3985371ea20e1c5b9934702b600cc205817f12a5056e0ad8b8b1b9639ac1eb415b8aee102a0acc61f0362188a018c5371af23c540ac85e9048a00c46ab8c5d165e1d5c37785192dfe1984c0a8caa82b30f446788c3719fa07cc3778c7f302a1982020c1ad0a22144c0fb894d037a188c2fb8677088a14dc98c808f2b0e4d1c0fc8615081a01040ac84e11679056610a853d02b101067a885ef081a14dc189815b03f65eac10a853d0a7601042248f4718ca1e9c3bb8e832581085688e905b035e46920fdcc6f1aca34b46c08bb3025602f4b7141f98cee14dc7a88445011e1f3430781cf03f217a41228c5d1746346c22497bb017a3fd20fcc3d1186e33dc5f08e4119e107de0d6808f088a3c1c38481bd070e4d1c0f0877f15da1e8c20281e9072e0e546d28eab027e254a0f0c40d064d06f60d681b18a2205c20d6c62903371a040b8c68311d105765b0871682b705fc5b24159a0c2448a0abc7e32e650556b70845d092a187a0a8c14b0c4a053e2e3814d83ba1c5a0a5c5c70293144c38b41478b8e17141628da10c2e58c209ac021004e1e4409a414387862d320a0c1410c0618245904141966217f45944139a356439c2b991a681c31e2c308860f0f5e17dc0a084a501c204e437e87a307b2050c5ce872d026605d446c93a5293e4f8c5ab8ab72f6e0b7410181d306ea117c33c804b1b4219bc0a3813a828b09641e094b88287050c3c581390f460f6438185f70c2203840a084a5028a1f2a0a3c763024a500c3fa92d930be0a2c14489870345051637e832d028a298c2418425075e145c4018c02828b0b0435d825902ea1474099977b11a1050e3c581390f460f6437e85f70c2203840a0860f1a2a2e3c645851d04b212f41d682f707620dd458781d30406012c22f866f2d2a19e40a4849f2a7a04ea09cc5f70c2203840a084a5028604e46948b8f19161b04376813311aa23649d28dd8827318440a085f701c2050c28e84a50f161ebc0a28baf0e5a1bac34496cd02ea04cc55b88d9274a527c5ab832128da2e54b678138828b18440a085f701c2050c28e8145084a32f20a2c0bd0df21b0427f88831142243415f87068287358468a8b9d19421b0416040e1828212943c5966f290e2484a44840305ca0f240b685670dfe084c0a188d50bae174cac885171cea03820a1d31b114e051c0a28d6102862e720a3cd29171e2c3c1f48912828b23e445393391b062eb40a1c0bd1105050666683d1170e02f428e83e91c3e59bca43892108060f249c982cb1dda40da09dce91027633c46ab8d1b174632ac6b78d69094602f423686f904b213ec9d49838827704ec685804f192e2e546a186c7058104ee28d81392d9e0f4409d8cfc827304e4659413ba7aa333209ccba7084a348209bd64b292e066a08dd4730cee018208ad6690cc904166d0861481fb3e647e785731f9503ee3f296731e9d03be077861d0db903e6251869e81ef1de47ef40f585b60964379821710de240ca9b88fd03765f3a075c5310885039e2c289f701e5038e068887281c30f442f48d3281b71b2c252880481b30cec1b58c8680df01bca3040d18f563e82067c3b10dc5033617e88168193572c262407980f21702053c3fb1c25029620e8944814731ec36d40058d4a0012045c77b0429021e1748027020a0d8a042c24d0e2e0b4a041c34f062901ce4a480cc80c3360400b8d7680bf309c1fa8b6280bb206c01e861e80b7350c64b8bf90eca2c7202bc1cb039a3fc202ac77d067d014e386823e809316d42cb4047893e2ce2022c08b095d00de87991d90ae6475a019d64b268a0e9c80940318062025c2f78d6e806317a42f68d4880131c0c73140058d5a0a145424003800a000c71b805b1d02186c79c81c9037e011a002c03100120014740937908623b6a018c0051d02000c0418e3680130014740800300be38da002c0051e5e002472e8619000638dc0df8f38801300240018e371e7207243898dd68013001430c8f2e800b000c71b80091d02001407b80fb0c7a383a002c0091d0200c4794848b000638dc02286330c6200dc0028e0f006639740298dd700ba230c3f580850091014e79480091d0200dc01987131cb900ce0028e0f0916583c79a40058062122c0298005118616aa018c03300621ba470740498312368a004cf2909160124707803300a6015c466803700110126794848b000638dc0d381af1cba))) (q (ReplayFast.packedGroup 6 0xd0207ac3fb01e90bf61fc817507210bbe2f8823e85a31e94251935b05310b169c99017072e4052157c16d1ebd00a609e813f00f600a4013931102290ab61fa84ec85130fd414442a989fa18a2152c73d2fb90a861ef9674853b154414bc8bd0af50a2e2fe877d0f4a17543db823285130a2443a88d519c50a2612c82ae850b0b6c1f2851d0bfa05d4be0882b088d004ea2b8012850700a408f8460848b205429e8543213508fe850808f0c1a55e47af85d12c12397c98a423b89a2157a11cc0b5102508ce16d83f10a3a1a54099851d2f0908c61e78203216e1b8405a8563045f098448e4227971a2eac0dac4a708da17e47699590803b0cdc283801d201d06ae0da81ab200108865c982b71635087e1658c4d063e2ac42fe80cc843b0d9c0d2409181220a5210ad64b033907ee2bf83a683f31d8c28141eb817a32220f1c1e318a207ac0478c6283c707ac63181e318ce07e463295cb18ae209c623851922f60eb43688c3d2c824e441589755184507e60f58c6303c6319c2228b73186630f462b962f11aa229c5af894708da19b463041f38766036a0f5c7e518ce1c0c3f38c650eba331476b8e670ed2201a0f1cf510fc631920e1c07f00ee3b0c09bc04b08d237e2090c149026e378416f83a90ec61ecc33b81212d2a07ac3c9879f0e8e16141919403306a05fc015808f0a6904860a481371bc23d3409094731b2904860a48de11e9a0b7c1d486fd0d021a0c33b87b30f3e28741918121053a087c0e1413783e6049416f8149026e0ea433b81e2826f07cc0fc814905be04840c6813703f61a0433b829d1d1210347a681e383c6370c19141fb83e607e40bf80ff0ec61ecc37e93630e720bbc1d0853508821c2a0fcc2df0ec61ecc3c189ad0d5e0b44197852d088a026c38541f784a615c20f9c2df25b20a240d241eb829218a20f0c1871446091c97a4149829207161bf81211439070e744820b081a567a0dec24f1bf106c61258e86830356c43c08e3a82e3001c734415d8a4650143a0934482b713bc275905c82b335d400b8d7e82af2ecc05e8d2c829b070c0e581cd038a3fa20a5c1cd03963fea09dc75d2eca4af4c3e4119823234a43f28d2c82331f9c3f18d2a81df34543f38d1281d749bc0e4906281d332fc3f18cbc81cf2d0c3f18b4081bf17ac2f6804e81531f9c2fd40a182c25b92038c3d10c0e333a020c0a119f100be9429077226e4a0405490cc800f001c0b2814c800f18a4289851100821a0c0178007033a00eca6d88fe800f18a4289851102121114020879b0cee1584384870f0f2a188c4a68387011e25c42c28071030a0434003831880e305fc30a87a31b563a84177404182c2057201dc19b006600142de8761088a18a428985110cee11a42b04033800a16f464393bf0d0600cc091845e80670014340817124d10016336800b1ea2023c00280331aa22dcc73040339ea2002c0028d490f9a00cc0478d330ef211140278d0b094611b430286772abe543c6e683f7267e130449e922f082e1b4a019cf51001600146a4808f1a6611140278033012e129401d84fd1a1617e434f403b801600cc04b8f51000a023c6998d490ef200ec6258d0b08da1bc49e787fd172900ee0058033012e11147a88005011e0de401d80b70c3e038430a403380660dec38b803b8f3e2d82019c00500163d445b98d51011e0ff2002c00b088a013c2f68097007601040a585110a260e1c01980ef0c4611a42ec85db1b4a067c002819c806700cc020800b088a013c2f6809716e600ec2888513129a052c1c386770e1e1c24234831912ae1e9431180070bca06742508b8b0aee1f8c1b9400782f205fc0f58006808300ec2228f07007614440b880330016111402785ed012e2dcc0f0403b8016111402785ed012e1a0c34088e90c521e7c0198b73081a0c9c0058445009e1a0c34088e9036618a43cf86772abe03a41b8842f063900ce01987850016111402785ed012e2dcc1c3808f0d021a0c47486290c4a171c3cf879914320d7c205886103021afc2ec81191d6e0674a6d89528067002c222804f0bda025c5b98f51070e144c28881090d063c1c387870900e223a420f8eb128e64d1c01888b302fe056c01989528063102c193400b808217140b8800b0082171c1c3808f0062052c3cc879f0f2619b43418717064e00ec06f8191072e039a06fc5370f3e0c9c3cc87931432254c06f819d142a1ccc1e2830f0d5e14d401595c1080900ee005808f008214dc018814b0f3e0c9c3cc83870f262864341866d0c4a2cac33b84452e922dcca8780eb007617943a5840d06ca089c01180c712a500ee2ed842d26ce0b9c357403180160c34020400b8082206c0d8803b0082171c2e282c50cee14dc1c38445011e382c2ac81f3027600c4493800b2d5500c67a88e89081a055c336969d006210a4884413b8276111402085c50b8e0b1401d81f30a6e06c4047877f0f4658c40ac894911ea3a840d087111b5504ee1c380410a6e111401d85c50b8e0b147058559036219dc7a8808f037a1dfc3d19631080a17dc744813b124e19c415641bd83e6102c23181bc83e7531c9bc81a0837b382c29b88592212055c78896e5031a10a45048e8921ce3e8c8be82751d9506c601d80410b8e171416286770a6e3d441c38445011e2dcc96f84b51036102c2318e0b10b21564b72818d1d12) (q (ReplayFast.packedGroup 6 0x165c1a48e2f0976212c3c487af06aa3a5cab79473026a076c093913f0c3e4c04a849507157a3d6c00081671dda016a0b3c7e71a822fdc64a854d1635058e2da861126d21e2476c81db02c503b616580ed0025058e68b861e82b7181c31c410f90ee24a43fb810e82770e6461440fda68e529c31440fb91aa2364453882f2832074427e845081cb5404389862881bb000406e8ae10fc62b7a06ec0dd000203945698adf076655bc56b8b732c622b642fb80fc81cb000406e80f915b2039456b85fd15be03ec07e83bd1576066c09040fd80022b7c222867715aa22c40f140fb8002037407c8ad901ca2b5c2fe8adf075a0f1455d8755286a111456a40f982fe247a072d56f01bb000456e87e715bd035e2d7827681a316d4306823f2d0a14ac3c895790b2a187c2cc848f26c9033e06780d11f6209bc7d540d184ea09cc8e440cfa3a247e41388fc0817f21c4b5340b9800204ac63740ad80022ecc63787fd1b0d027628c875701a102165a194cb1afd020e4c0815b20be13cc930407f98422bfc65640659be6093c7bf405d8f32248a01eca0b05d20b9c15d40178b62057426a4001802e0b8c03f804300fe005c3bf8f4f0d3a1f6430b8ed70eba4af402e955f09960f64506866b1ea200043b4964100ca020c0c8879f0079020eb208769002e4af43ae8ed70efe3d4450684cb07b201943d6805d00fe28547a7869d0fb2185caaf82e3143219ac000819d0a72256a03fcf4f0d3a005c3ae877f09963d4417180011dae4af43b487ad0c5225b424e880727c20c341a38115087e199202ecf4f0d4a1a8c34e866b1ea2005c3bf80011dae1d7495e87692c821eb42de856118f649a402e818f03320be4399807e80cb2f7c63e8cf529962c02020c5a1022500f61cd842f0079005e3b492bd0f5a1d7476b80170b7a406441393ad0ac21a7435186a50dbe0104314805d031e047c0cc80652b1e01fe24e87952b6a1cc49f080e5044602740168067276a020c3324065802e3b5c2de92bd0eba15840208629104e31ec3c0849d0276145202ec161030101060ca9018805f31ecabf85c2802f3b5c3b4802f257a005c020806500ba3d443f28cf480cb3b5c57c405d941a00bc76b8017257a1da40208ed72c823d4423b854d2035005e3b4802f257a1ed402e8065002e304c506970301ad019602e802f257a0fb4301857d11b21fdc9d289410fca39f4506806511c24a7a032c9f50cda5b3c658405d805e1da495e87b5015a23841f68ed700ca05d402e80050fca03ec5fb94cb1a8101963b492bd0f6a02b45068f510fca325202ec603253e4ec41f1402f9ea20c5c7a8802e806f189430f8b2b02ce0172018d199086247d2017c0cf006200dc306861b005d00de9b6818b13e500be7728ed70d6a07740ed80652ea64af4b20832b0ed2420c9b683370bee18641d68195032e03e43ae87c30d461794b0d86dd27e6558403f8493010a0e0462687e5065a0fb40b180b9005e34c46ad8c9f11da2c92017cd9301fa00bc01b80dd017e08dc10484c31fa615cc7cd4209a2da49f4114912a81fb1dd410480fd097e13244549277219614fc68442098982131c05f8fc70ae625a20b1c40b019a331c7d684c11c2903e63d6875d152100c60678065257a3b5c3d6816300623d7c841936d033a1ad4a6d80f90c525d244ad875d124503e60b1819d1dae12747324031a57a033c76b964106565d4c0328163006218343f280f880ef01fc03b851481f31ad42fb80f92632185c1f687691e9e08241228c951a82532cb394209886210bc1048c9515de32c422490b103ea563c28091ca84130824b398b251f522c32104c30110b6347a07cc6292e9219ac0c8839b086209fa01ec3711f7e48d2018d7532c82188c01e928902d200c201ec03d0c465d4c20583ed0b1a16d4c28403d8c4a188c76b968500ca05549b889f309725d4c95e96410ed21eb43ae8f4f0b6a00f455f86a30d4a177c3a5956103da54042a38209008e61f47c783ed01f237fa0b1c0650ed23b5c3d681632dca049c841875d0e65058e0b1825086575d4c3b48f51257a0cac5ff8c0e86571da47a8832b0fca2f32195c62d0ed259047a8866b075a3d3c35d86a326163b5c35a832b07da09543f28c010c1252045f5432b8fca2b3218ec3e110f2527a067cf4f065e0cdc1d690831ebe0c743b492bd2c825d4c03285a3166e1a7435186bb0da21794298832b0c5a0d040678ad115e62c4459482d907be1eac7248b3f022a2ae410997ea819f0b0c067833f17a10cae65a832b05610d065a18cbf11da307219bc7c72f2e1f22197c66b063a59043b49753257a01942d183ad065e05b419b8af317a2172c478884d2ce21cb219bd2bd0b46033c56883df066d033e4768bef019e2d6219fcdef04a61cb219bd49f2dfa21d2197c31d2c825d4c95e82b1257a32d4195cd23019e2ea218ed2bd063a3b5c67c431d8ed20c7476b8be280cb16f480c876700ca3ba218ed753063a3d4476b8d03087659d4640431dac823b5c5824215a92e0852122c245102a46d429f909686331e143278a1910960d6a18bd2bd0ed20c5c6ba8c091ace59041f68b2d141a532c6544317a57a1da43f2866b1e9e30346b583cd0dbe32b41508b30862b182c68d86031a590c4618887e50fce35da188cd750fc635ca108c7e50421044e3bc8112861f0a2c27c430d8f0a) (ReplayFast.packedGroup 6 0x12440d880fd03860a040c180ef086a115413282ec85030ff420a847301ba099605e86c303ef094c6e7864683070b2c24881b101fa070c3be812b04ca5e1c0fb83e307e20b8c1af82170d861ea48ef914d0b9a060a0fbc1c30c0e079405e846105f21ea428e84a70d8607da132c6ff005239dc10fc1dd03b60a9a0fbc45f09420a720f2c7af1fde410c2c5813d0fae3a5c03e807b00521a120e1c4f907220e9c1c08149025602f437f80291fdd06c62d08cc509f20e441d3838106b609fc1f788c1292506560c9815f01f20b7c1c98195198a13e41d3835b029210ac3348e410735065620f8d1d1b7e56d423481db033d064e0af877f275e1f6c50f81490d5a010c07e81930756464cbcd841f05960c4c4ab854e8327287c3bf815f275e052402180fd0fb61ab4a2d8f6702f605dc0c986292a920654a4682cb092215220cac74b05d6107c0168dbf27c21acc40341938efe1f6c356945b0fba1aac34e861b0316062427183a3100e107a0afc77f0f5e100c172966f290e618c9d7948d020206440c582cb0922152450c82150ebe56c20a4c149074d053e02d8ce8829313e41c0839101520d5a096c3c5024104066349393075503b636783a71736344c42a8d5c81ab0adc0fb406980d2139201cc03919021f8c19540a9842e1bcc166403981aa0f44195877f015231f433b8c790ea21b14657803b18e231dcbff87f712661f041df82bd15c600e40a3947281ab1844054963118f902a63f3832a80ff5e94331400580020d740678cad076602a460680d518be01fc44f8005011e025c74e8d5881ab02a460682dd00021d8c3c29473070e1abc2d08677113e001422285171ad6025c3f08cf2819f033c00040b9acf231241e280b8819f033c0548c0d078a51cc0a78120819f00040548c0d05be5cdc27683c50292378409081b103ba0b2205cca6b024102a6000835d01522cc417880b900b233cc36583bd0eaa023c01d8d590f8224c433688f9102102e665680b904b22e92061c46d246d02e6656835d077a099477093a5126a1f9c6ba835d0cee35ac01d8d90815302e4498822504da02a205cc35d0fce02e46ba40a980022cc40548ba481730d7436683bd0eaa00ec3e040a9ace219dc6b54083811e1c12039c0b90799011e89b8d9f225500fe0ee8193016e16f40af8195007e1cd43a1874b0e7a070c098403fac9606542de8187016e171430c815f0bc2020c39b87450e7e040401f813111e6011c33f81e500e6343c20989491c8a118c06781411f3e0372041c6190b7a061c2f081950b8a1874054800501061ebc021877f26c63a5c07680d51992119410f8406810716f400286190bc2171430e8001014a17a41a584df2a4212bc3c683a90186102c2318083023102a630c81870bc2592c2e2861d02be1c5c09694a71af602a4262412d808604b4a5382811a32344c2fe8d7a815b0f34056837e8a032fa45d044fb8c0e18046aa401b8392006a279c5ef012d05a624f8169009513be4ab87a089db1034a2d44eb86ce0b6c1d044e18e9614d48fd92d886171cec185903486231e94a1e400180020c42108c00104210c5600083148233000408c40e78002039a1a5c001069503be00080ee89ab000478a41578002055a08dc0010235038600080e0899f000426740618002018202fc00100bd07c600081f081570004055400d80020032268c0011b9113360008dc48997000474644c780021902262c0010b3d029600080a4880f000420344c3800239821a1c001068512fe00096ac897b000455e42058002081217bc00105ed12ee000904a89670004c4944b1800216da255c0013025128600097f2892f0004bdd449580025b32249c001298512460008eec891f00046bc448b8002357a244c0011d21121e0008e6e89030004552447f8002360223cc001154111de0008c2688e7000462e447180023152230c0011745117e0008bac88bb00045ab445580022e72227c001191511360008d14888700045f644418002328221fc001179d10ee0008caa886b00046ab442d800235ba215c001183510760008d50882f00045ca441580022d8a1fec00118810fde0008c6e87e3000469343e380022e3a1ebc00117650f360008d648787000466043c18002361a1d3c0011ac10e860008c6a873700046be4391800234a21c0c001175d0dfe0008d2c86e700046824371800236221b7c00116890d9e0008cbc86bf000468d435d800235da1adc0011ae50d5e0008d8286ab00041eb435180022ef21a7c001183d0d360008c02869300046054345800233321a0c0011a010cfe0008b86866f00046784335800230da197c00117c10cae0008c7e862f000467e430180022c0a17cc001156d0bb60008b2685c70004587427f80022d0213bc0011a4109d60008cf684e700046084271800232ca137c001189509460008d42846f00046a64229800234ca111c00117f108260008c9683330004685418180020f5c2929035031e06640b081810bca00f49ed8f8283a30744104925d0a7e430a104c5410a7a431a0e8cf5324d5066e035919b066a0eac25884b305da00b20c0c7b1099a1ccc01e951c81d3000410880e882cf1e3ca3e964b08164c0a0b1d4bd2c9651f209ac2e72e1d016e308956f227e4da434e86ab0b6a016c6da8f7103ba187c2af93010326139202dc0010c22058c2da840503ba))))) (q (q (q (ReplayFast.packedGroup 6 0xb04665407799520b64604402d805a32a45d08d191ada33bc12c83f52f9a18bc7ed402d8bda2e1401c8ccb19f61a2c1e84021803e1e2c9d78a1f0f5e536c4859393018e0314a5380fd0046008403a83630e9616f40ce81a103f2049a00fd66d0dca287c9d780510e7213e4ac280950292004c007908d003e00b43df8427241500b60a484f9005a357453e8c9e805b1474145812b13ea322410b815a803f1cb41458b9a801f014400740138e72159439c92df00ee0c4c028800f003e13e426d860f06a63c443c593af010e00b4046807706c60b7416a8a1f08fa05b42fb9655293a0b2c07780c1075a069400996e501e249a2060d2df056a30a407a872d171a2e845cd838116aa129c06040f581ea27d40f58c892e3e327a07ac259071a21d498d941f1a4a344c68c83910ef21edc4fc40ef87d20f7c3964077943e01dca4e949680ef287cb258f810595007e028800f275e287c19692d3211a052496f949d059604f461487bf22120f3c70c8333003e06bc155400f8efe1e8c00740518e060094b3686ad0d3a5614a22877f0e06287c02180fd0f5e01dc0ee81db0c36544402880ed0a9e52a4548958b020e582c65c875f004e03bc9fc8197053503be11e880b041903b60c4818b199101de3818a1f008618a403b80f12a21017e1f2805e80ef1c0c50f80430c5201dc076966d0d561a74ac293af00a203bc07a849d27c2081c3268f090e06287c02186290efe12749d793e1089603f43d797d1157e56d41b18f0b0262152420d82bf0fce074420b40f58ec61d843af88c7041a009c788976d05220672077c703143e010c314966d0d5a1a7414d823901625f44398407781da59b435695850e06091c125807704720142076d66d0d5a56143bf8a1f00861c0c9d787a101da12743af805130fa1a1428a8249047103b63d0849d2609014650f8043275e51142fb80fd00a103563bc89f880a301443f380ed01de113c1f883e305c60fd407a83b123f203541fe40ef81de1cb417c849504aa0ec423080fb8a3a5b6a077c0bd092a40da076c0ef032a10d206ad47306a901463f38490805319540d5913d0caa06ac0e09010804b057c007c00f002b03ec50f400f8efe03e4012800f065a100c172966f290e599408083ad0316159c109801500522e345d08659175500a61658029161a0c9c15b924b0a9100a605e83e9059640dc21882c4802b0b2c5cd8d13019a0052007c02501961e9407c84f9012a014429b80d51aba297c52d8b9b1a2618bc379821707f6129c05e814f164a10dc34d83c9027e0f4436585ed2f1203b412d82570e56148428f879700520ef41b68645001e44620a7c25315025f8a076c0f901aa344c27d8b9b004a357402884f9012a032c2f680ed124a2c944698797062200a206ac0f9004a13e404a80d5171a4f545d540d581f2009427c80950a3a01440a78d2509f20fec06587a501aa1e5c5f587551f49035669284f901aa2c320a7c4f901f2009404a812b00a2032c05e80a9029e58bc67d869b05962cec36689df056e38c44858dce829f02a446a88d326362194a49949b16761e5c60a405181f2009427c809500a234c46848b930152351a04acd55174234640548d6c80a313e401280cb01f2506c0288501171a2e6c5d597150cb211b414688d280a317ac27c80511a2634942fe812b042e06c41e28b4d045a43da028c5eb09f250c427d97150df202f446988d9267622ec41785a900520b7c1e28b4d045a02540288d5d042e40ba028c12b295a10a47f84029982a02a4600402581961dfc07c87af0dfe4ebc9b49489005217dc27c8183029e0144332811508ce009406381930ea61e940d98d5517423464604812b0a3202f416b8dbb06c106ce2f581b12e2a32ec4698b9b0c762d520d8cd1308422faa0c9cd31012e34245c9877d19c1014627c8aeb0326014434d81b101be5fa404b41b183622fac600812b1ff602f45aa41b1877a0db4b52848d244d0146165821f03d234746df8ead048201446e5821d0365064e1d6839707920b2c10f83991cee2ac42f58220829f060c37f94890efe064c0d88e691a3a090405b814e83631bfc33281150f1a59fc313419383061bfca4481232b6a39a20c1c6ff29121dfc07c87af078a2524b3f81152092207c4d181250611057e3f380ca829f1bfc3d78c870ec219cc68e95b5049e11a4403866908ea076c34b81b323aa08ea065c193019603ee2da814e8197064c1ec815f0efe03e40c1816d072e3d9c9c9826501960b2c24881b103860a040958fef21fa03ec30380bd08c210a42538447281e564207dd0fd02ee0b8c21484230776438487d844303ba061c1be89490642256433e84e0819709943bf819303064e4c0bb815f1ece0e5c1cf816d01f21a6c07d839107fa0d7c1a280430bfa147425285d711a62364432882f2936111c22181d70196252454683210c52127418493e081f7181c07d838108c2105419f851d094e04ac27f85d711b220bc2238429083210c4b6290fc81f7181c1ec80bd01f613e41ad812b284218aa07dc0bd0c0e0f6402180fb08e6125c268833703ca13fcb628ff881f702f4303851d094e03ec2eb42658efe060c9c9815f01f20e9c21a844d08aa010c0ca869b07a232141148c870642201a0cac455074e0afc05e82cb05da373c36189de8307064c1ec815f0efe03e40ca93dd0596) (q (ReplayFast.packedGroup 6 0x3c1ec84a701961ea4095877d06ce08cc099955511a5053e3ba84708283189475a8926826313e43f383f682431e14a9d947303f6286208bc6070799041e23f836f03ea0d3a075c75f00c1011e0758046820327d46448ca91faa327a038c60900e103d6265837e81df093c24f88e881db0dc41f5838081d725a426484c11f31039e3cf80068063391c01840dd8efa241a06ac2a52ac5033e0bf819a818716f43b18c8711b60c2c30a40c181d64492051c8db1ccd023633f88e88067002c019808d0fce1f8c0738445160a028c58f867713f9028e0478b290076111433687610b7a2c4459f82931caa3d2c003846d0146592c3c2913102560372019c03301821f8c00240c180661f8c0608b1f0016033c0a089ab160a111406140c18066030c01987e301aa2ca40a0800b088a2c14a1a8755113e2b42019c0c1006603b401287e716362bbc5868edf156903b6ab780c10066002c0768b0716121d4c2fe9435088a2bd2076c0330182003c1ec860101da03bc57381f3088a013a077c0330016293c33b8a4281db00cc30080c1001603b455689ab088a2aaa076c0330c021bf400783d9001602f437c80ef267613f407640ef801e100c06e956f01822c4c054866d163103b6527868f0d76497c77e40d58182033e04780c38fce039a060c07b004a39a42de88db0bee01ec060800f07b200cc00587e715de036c58040c18066002c3f3800f0b7a39a446d87d700f6016c194877f161a2c949ea8b3b0cd2045415883470c5a1d4406e8117004a2bba02dc00f0c2216bc02d8622813b248401240338066023607c86d70c1e1f7c48f802b26d20c6c9c9847d011a1f9c55a408d8fce021e5868b3b1cae2c92037c405001d00ce03787e7010e2cb4401837728e619dc019844500f6145c2d082b115f61f8404b406f80de021e3e687e7165a073c04b807b8b7a05c2037c0dd0f5e002c3b187e7165a023c01d877f0cee2c841ee82b10256364488c892f113e0f1404b801f15d10146175973680970b1c7394041943a0df4270400b8082002c1de83bf075a012c3e6877f004a450c03d8051000e1a0c34088e900dd01462de8051039e2b0a03dc00b0096009437e814703a6001c38b81db00dd012e020800b077a0efc1d687bf0fce1f8c21187b900f6012c0f8808f039e30145fd87610b7a19b40038c190526030c5f7404b8d36033c0259679151a340c0b68d7f0f2e029445696b70c86112446981ef116a3ef44d1407b95a22d0c025c04b0241019628780b31239012e16f81dd03b601941d284ed14460784133804b0cfa5cdc1054065a91e061c00c40518c320482020c00b075a12d2005c7e3001500a60b68de2801700a4005832100a20ecc44f8cbe80170194005805107661efc07487e30cda023c0038005191a328c02089f480df1efc21484232331019601483ad14221044005806500a20ecc037808700f6108c205922a810f1b5405a850d045d01ee01c80df09e5002e208806500a20ecc037807b0fc619dc65a9575001600e4224808708164972043d3192e9206b203dc05107661f8c64c406f80a20ecc074406580a20efc1d987e315e501461d980650072014400787e70f5e00a43b183ad080a1e2c16e837728e6523ca37831928064e3c09a85a1028e04440f78c9519621b5cbf4806e80cb014401483ad0dc202d426e82610dae1ebc3b1877f26c6261c0d081a30c36047448e4051877e0ecc3f38aef2ade003c3d780290ec60eb43bf867714323a24202402980521f9c70d4029909e1f3425e800d039e051c0b88bb4804301944be401f8c5a0272009c07d00ea16e4353400fa75e287c028801f0f16136c3d1860f001e0e441d3838106ae0d6c25380bd0ef211b432c86570432084c451812906d24d5c172813306cd003e00f84db0c1e1e2c3d18051275e287c0108029001e0d4c009847d0181004e00f878b275e00a404387a309b6183cb2a869d00a2287c3d78f11030a023400987b70f7601ec27e923d012901ee372816d01aa03d42f580951dde0b0403d8d0905aa0b642b3895117d639e4b548fe481ab27d464481b5193d01ee1608d2501aa344a009c029003e136c307878b275e021c0c2808d143e0d4c23e8f1102da00843d196550dca004c028802d01da03bc31484fd01ea0a8cc1d807b042a30a207ac227173503beb148c2881db1a7430d832501da48f41b180ef2856402416e885f15122faa014c021003e1e2c3d184db0c1e5954372869d002601449d78a1f290e00a430d80f5020200b40ba80ef22cd040650f93af00a2007cb2a84db0f161e8c3078021290e004c34e86e50052186c07a87bf0f76025449c950d02021cb44fa81eb1912327c236819720a5040604a950d02ea04045d58b8d1736065c2369160820305d41fa809522be065ca8640f58d3a32a45d08d1901820fd405e878d1272418c82f905b098233ba014c02901ea32a45d08d1907ea5f5207ac02d02ea459c7bc900c805b1cb44fa81eb19122ccc64f40298bee1edc3df87bb005a24e406080290e5a27d40f58c89193e0c4c236877902520862014c31302ea04a40148bab171a2e6c23684a70ef214741f99163070a3eda014c17500520fd42189140818332a46aa8ba11a320ab46b6402d862604a4016872b0e521c9404a8ca91aaa2e8468c8d6d19de096423689c9052d02562f68b850072) (ReplayFast.packedGroup 6 0x2c0248d63014e2ec2032c04d0ec61ec40248d63003e002c0328033079e1e0450c80d909f21024abd40d986ee059a032c04d0ec632fc3d880491ac6146400f87530f022864032808588160482032c4f908125f7a026ccbf183a0b6400f83b70092358c28c875307be0134681810f09f203b43b887791b0a036461a92af02da0e2c95b80650ebe35fc18288012e7a186c285850f08160424a88832680cb4abc0be8179186a30743d886af0ce60b9c30980652de60212032c6e12e7a019430b81090f4103b600f87530092358c28c8cbf021e13e416c83df009a340c695812901da3612094ccbf05b20f7c00f83b701b24abc0b6838b10e621ec3348d7e81b30364695410f87be526c3be8e9f10c503b600f87530f4a392206cccbf07be007c2058bb104fa0964a3f80bd0df22b6a026c01f0bde1b2c17f8bb08093007c00a800b016601241779579183a340c14c8929256e5c2465f83df055e527a024c0b3003e002c00a85371aea1e0c2da804928e605643af87a1009a340c4d585f711b5013602480150f0616d4059853728e605643af87a106f2007c6ba8c1d01b2013465f4049816600546ba801f001613e41f28049197e05d4a0b971b021d012600a85b5003e02cc6ba800b0f6603b468189ab053229a42fb8d7f0c461d7c0ee81db13320122076c4f9002a16d43c180b301da1d8c3d0837d009b013405980151aea007c2fb811905ea1a6c01940ed9aea14dc00f8159183a1d7c3d086692b6a36140b2877b0c4617dc2d440d982ea0a7c1db82d90d1e1a341c793b12d45032e005859c81671f8c00f40b18eea3f5a057c46f03fe02bc24d40638162116c03140b18cfa116c3b585bd0b861e8423481610166077a014c0b10341007e00f801506e2056c065835701b239f449f931b0ee6131c01485b528e610ac0a4835b01da0d9c4f0823707024e341a0805904fe524c1c840ed875e4e5a06cc01f002a03b2065c01f002a03b40a4835b003e0e44253801506e21bd42da815b02e21c8c10f862909fa032c23384f5114622ac9ab87f90bae05b40ba80d906cd032e014801f002a0e440b887230b6a087c31484fd01961e440a4835b20f241ec1c0823706f20dec64e85630681032e0a4835b094e056c0948381017a5064c1188ab02da05d43fc80cb06cd05c600f839102920d6c00a8371094e16d40ad821f030618a2014c14906b6007c1d0801506e21ddc1f38171005210ac1c897b3127a076c0ee8193054e0d5a0c9c86505ae1ddc0a4835b003e18bc73d8a9b046d00a61c8801f0b6a1e0c3b187a1049e05c400a837107420f9c3bb814906b65ecc49d802911d25ed4339867d046e0e6c2478f3c80530e841f3802882e3007c00a837107420f9c3bb85b50f06056c0a4835b0c520e4427e86f5094e5ecc454893f127a229c43284f508ce05c4a4a842b0ec652ac014c3a10eee056c0a4835b003e1cac27580290add060e27e8b35070105c609481bb0b36145c6f1415b82920d6c30083908293034400fc14902da0e9c1c8801f06e21dd4302815b06b614740768de282b7056c0bf8148803f056c00f809d0741057e3ba86f507c21f4a0adc381074e0e441b38ac906b6056c1b88149272602f4303860f26d23e4c1ab847d26f9052600f83a1074e05241b8809d06ce0e041c8891f15920d6a0a4c39102920e040adc3670dea0e9c302877507da1f4c49d92a526ae24fc47c87cd003e0e8426980bd19c6102c21589ed06b6084c3d8827d1e36056a0a4c6f5074e18143ba83ed0fa624fc98d87cd01b30e04065d49318ea09fa00fc32d003e032c1b8401f874e1df419687cd0c120ffc1c094a512764a9406c836709d6007c6f440d9874e18243be8381294a24f445d812b029208dc28c80d90af505260a487cd065a16f43b18125078a0e94206959f02f6253a06cc7cd074e0e4406c846d06ad05261d3842b0292057c11b41498a3205220afc2d707fe04ac3be8391287624fc49e88f910ca0cec1b58c870f02056e6e6835682930e0416b86090f4e1df4a52893d10ca411454a814881b30e441b8943b127a22ec43283ff0f4e0e9c095877d0f02056c11b80d90cd20e6c0af8a9d042610ac19e836b0edd03661c88371287624f443283ff074e04ac3be872b01b1057e3c0943b128220b449e88bb07fe1e9c09586070efa15ec54e84670856199435684ab017a60040ea415b8f020e9c09583910c0e1df419685370a32057c2bd84670cd219941cd862d0eae056a0afc15f07360e9c27c812b046e14641c88607042605c4334835682bf13e40af83d907fe003c1b8415f874e08dc1c887570c5a13e409585190c0e084c0b8835702b61df40af939510c64d4c48c835b0f4e2bb41b8417188da1bc4107415f846e1d5c31683a70722056c7a284f905ae10ac3b182d502be0dc496e87630f661dfc1ee83a70722181c27c812b07025674575967f017a009c7fe8535078a0e720afc4f905ae10ac3b18213074e0e4411b851902561df4a1d86f5127a1fa443285a1067a1e04a2e415b8c0e146427c812b0efa1ab437f84ab06e2529420080bd0f4e24ec4a08919105a0b540ea816d3005007e1d3837102ea0d6c27c8391287624f4432801f046e16f4292940b293610aa00fc8bb0216007c0a4c3570cd20e6a065c0cb0f0e0522065c391074e13e4065835b0c1e4da40a440cb8c0e))) (q (ReplayFast.packedGroup 6 0xf140e240d58802263a066c0b31a9d032e0598d62818f000c64a40a981663072053c0b31a05028e0018d308113093c0b44087a58e0e34347869280ff1d0c04440778bd20f52036c82305a5013616b8360809302cc0368d63000217242fd80031a9e012400f85bd00ee32fc03f8931125208949b98e432c5e05b4452804c80ff02cc00f80010092172403685fb00ee32fc0018d4f0b7a36443e08d7f0eaa307409283c52a7a19344d1407782ea0f7c77f8699259501b605980490006353c000801f0a465ed460e87550f8224a43b08df30f0601b40198861197d01ae00085fd0c02344a029c003149200041968b931a122b24241404d809202cc681806300b220045a1901f17610126059801f0d961b1401440458db2080403f4033af6a25f409195b4805b0b6c06e40298006353c68180631afd00060148003000200b40228d31000602940018aed1a1200cc5c9402980520004016832d1ca20124206819a809300040bf8029805200b4000877f008a000c024804d00a639440004049805200043bf800300922e4a029cd0915da00ce0548032809b000c0248d30805300b41968eeb00021ec40228003003e102405280e90ec216f472a890502321e3445c82db003e1e943be812b2246447c8928e3d08d615ac23687bf0f6e246c48c8873127a218c9969417119e28dca0e833b04ba097c0b78a9900510006000804d004a32a2026cd190006025c734836b001e0f642de80451aaa00b4095877d0ec2007c3d282db0676219c431897711f237346b686691ace18b436287510c7e2c8c48c4045808a00b4196823e805b000c016804d00a600540524053aaf2035a026c02d008b000c04b805b000100b60168c5b008a05b400f800b0006025c00085bd013a2e84a398ca91a321be4604807709f602f45bf84310205011600f802d0016316c6aa8003012e1e940009487001e1e143b085bd0f5e39a40228ba119520c34a39834704b2145c2938c0900ee0e243aa887301465ba43eb81151ad900b601685250f62007c27c804d0016014c07485bd0f0a282c3b08d0f07be157420f830d14320ba417383790302126415d80e511d24422029c2e5141501363c580498c1e393cab1404587be0fa438f402d816600b2019c6ff1a8d00b60018d4f1a62183c9b48d091726351c30380bd08da247cb42939308fa41d2014c2350435000e00180b30065000e024802d004a01340018ca92f1e1b5c48f860f00564da423e89f5191211b49c9872d03d641d2001c04d005a1ebc024801f00062e8436b891f0c1e329c015802326d211f40638bab171a11b4303928320ea17bc3df8b85249e5f740c5873d0c4646f405f81af2265000e0268025005a003c1ec87af003e1e94029816d123e1dfc68c8691017a1be40148b2d0d9a0ee40018763080a2ac416582dd0196524c0a2810328e60ddc18c83652fd2214c39282430b42171c2e288bb0ac64c9c47484e91d45000e0018029004a0d52001c01f005a014c0b6891f00522cb41dc86cd0a6e009468c86f9017a013434882590a3201243a9800305a233bc0358045156201dc081406b89f2038c5ad4045801e058c55882cb1d12481481194730cfa185c02280c68053014c0b68025001e01240358087080a080ca39948f016e00fc014408780d6014c0b6891f005a00943bf8d190df202f412c804d001e0f64024801f181201dc1db947f000621d443989c926365cb4677941f056635b437080b5056a084c21e812f09c901ae029816d123e00b4012877f1a321be405e8259009a003c1ec87af0092007c1d683cf080a302403b84d310ea21cc9d2931b2e5a24d41598d6d0532084c37f961d087a33bc3c682952d01014e12c804d005a003c1ec801f00a63464348800b2df652bc43a931b2ead014e026800f07b2012429b801f0dae183c653802b00464da423e80c700a6055403585bf0bce021c22580a7017a2facb3e83cf03fa164411640a7803e17bc836907f0892181c68f406b9996395c67d40538dae008c063860f26d20124015847d115e5fc412c800f07b21ebc29b801f095a5f7406a874b0dca014c04386cd0772245443a8225263601ac10981ed03de09ec04f96d509ca0804729406b87b21aa2029c4ad00565cf405a850f2daa07fc328805304710136012802d001e0f640248537003e355464f86d7123e183c015816d26d25fc45cd8d5d1a261bcc12c80bd009a17bc1e884ad2fba03543a5806b10ea4c6c15994b90426033405a86512da901ae00f89150cf62c9426e8c00809b0124007802d1aaa183c0128c9f1736344c05e93691aba18bc12c86f30dae008c063802b08fa247c0b683d9003e1d4c3d2907320fe13c402682130566214496487bd253901360248025193e007c00783d9005a355448f816d2ec62c943078b9b1a2602f49b486d7005611f401180c720e63574317967d205e300432983b71fbe16fc28b97dd07a100b600f8065009217ac012800b1912293c34386c5196219a401640338092358c00f804d0bf635d43a9800b286a340c0328cbf0d3600cc17a8d2a80cb002c2d6404d809a1afc02687b1003e12d40bf8577075a34ac035803300ca17bc68184ad003e00cc3668d2b1762524c4288847203e200433486d90e021ac2032c01f01962ec2026ccbf07be01946c2804d197e029c27c80858ec61ec404240a7803e) (q (ReplayFast.packedGroup 6 0x331400a802528e603f4001801126d200ac03d835f033211341f18167088603641f8851b0bfa3bec07b402b888210ec227872d0bf20afc4244011998a000c07e8015004a0044220844f04121cb415f80bd208240fc29e853f20723f743c6964b207615cc7f74011801e1f5c2fb8025198a51cc00183d9002a12243bf807b06be066422683e30886036407081750a3637ac12c84d305b21d6c947884510ea21ccb74931b040a0044334821304ee0454a2986c900561e3417195a1016a136203dc6eb00f611840b48349017a0b641d7810280f7022403d82288113146cb82842511b211749d2955680d3114c05a80690472141426c903d09ae1164141894e80f72b2420b40538c0e240200fc12b00a6027403a812d01ce00ec000919900f641349c9801f22ba069c887407b835206bc8ae8f67221d014e029807583ba045a029c0f100f602640cf819d29b6003c3ea812b025e030c3d780cb027a01d414a815b01223aac30b805325da026ca5e813f06b21994018855f0112091421790b08113025c06f84c280eb1ebc061800f01e201ec04c80cb033a536c0cf87d502560d543b1808900ea2afc04d40898ec604f454280c70c5202fc0448952819706747c082ce813301ec095964b0132026e01d88fe813303c4007812b00f61f5409787af29b64b7c9a381a1020a0d540fc8125023a3f9a03dc0f100f604c4097862901ca003c3ea80c30f5e031c4c3894301b618a41a9809b02ca02640c280ff0e6a014c759814b009e0914065843100765b2206dc00f01e21f543d7812f018601ec31480c7130e1cd4098805306a6026c0b28099030a03fc759814b0e9e1cdc4a1812b111605540b685f701b60644079840502d60d1c332810d098610a47ad410d80163d6c41f809681e703c403d8131025e0d4c314809b0f5e059404c800f0faa030c06389870e6a014c0c280ff1d66052c3a7816d048a025c2fb800f080a0384005883e81b7003c07887d50f5e04bc061807b0c52031c4c387350262014c1a9809b02ca02640c280ff1d66052c39b89430256222c07281550bee0f640d283ad080a05ac1a3866501e6091404b8c8301b6130a079c629019610c4b648ec9099240e40d7910080f703cc00780f10faa04bc3d7807b0f321fd203dc12b00f604340a3800f06aa200c20240f3825e06340c783d30f5e03fc4fb816301e2185c079808903d103c6078806e8037006c08f412f8efe04ba0cac3551c15045e0ed814881eb03d4265811681e31e2c078414d8e6e0b942c4401b832a006c7f981b721cd00760a6801c823f047c7b1414b8a52502208fc9631b6102be3b181fb0b1101a605a86e1015e11bc22d811f03fe01a2060c0c1029641fc0e3913a80af18d402b911b038e41620cac01b037207347f541938cfe158a022c377078a38747458a112c960114744418384620f3c5084067929e019c08f84570ab906061ae836f06fe0f5c0ab86c3057207da073c015001e0dac7348181004a0a3c30781830fce039a0c1c36b0086399c3af874f004a0f643f381930306094411182291c8209ba0c9c44104e210fc72084768307060c1b68a450699060e0ba83fd06a25c04b8241818efe0dac73487cd025204bc07880cf0bee06040c1817117ea013c005943517e20db4621418383021dfc07885f7019e00ec094836b1cd2060c1b685f704de0ff40f18335265e559c46982fb20d1060e139832f2d9e088a0c0c77f025e0dac73487cd012e05c4073c34906da11ca012c7030049000e38180028003039c000408381060002096c12d0001012e0258000817302e40004037806e00020a3c147000100ee01d800080f701ec000417d8e060d2a003c007000105e60d680008237046c0004105820a0002036c70300d9023e047800082e3073c00041698e0613420b3c7030999029638180a482cb369400041639b3200020afc7030685056eb4a800082b3227c000415596c200020a4c717000105163819300827b5f940004131b0160002097ccaf000104aeab78000825311140004121acce000208cc739000104061c3800081e3450c00040ed8cce0002067c67700010336336800081971c5400040c78e1e0002061c6fd000102ee37d800081671b5400040a98d060002053c6810001028e3818700812b1c0c9444087858e0002035c5130001014e2888000809310340674033875a12d40064029aa52376a00fc13d027e01d405d40038aca544407886288003000c00f80010066002c00a80a30052031c029830e8067000c3d780010b92007c007805b07b21d842de877f1cd201ac019809d061a0d1c29396690092514c080800b02ea021a024c00300b61d842de800f0f5e00cc18685272cd239a41a3837b013a093c00f80010f76025446d80630ac61f5c4af84e68067000c007840500530094001c0b3003e000400180cd01da01243db85ed005218b406180a9006637cc64380cb0f0a0a1c09840338006033407680490002007c06180a90b7a1d842f680290c5a029c3db85c9021e077401980cb050e13e43c2810901ba257a019c5bd0ec200cc3e784990211043e2de86290c46142c2878615021200ca061c5bd2f6a39c406140ed8016007a02ec79300b903a61ef81f281c718140af40dd8c3a13ba00dc1cb0035026e2ee809a80fb5ccc26a407980fa01e206cc00b05ed00a6059802881af) (ReplayFast.packedGroup 6 0x5cf41e686170a16143ca4d83f70212102c0018326804305b40c58189030e00841b7837f0036001448480088043075c3508875044a0f7c16182a104aa164c23f89b905f619f40f78f8d049a23a200ec017069e0f0c16c80ab003a0dbc1aa82c30a960a8412a887508fe19f41128279013e02340d0401d883a005c01b83c3069e0dfc00d800500125cf495786170c361cd439e85330976049c0b087a080376034aab40178fce009401c841d002e0b9401285bd141627843c28044802f00940248025000a00e420e83f7069e006c1e480170ec216f41e68e4108fe014400e8066803700940028039083a0d3c1fb82d706da016c23c848106de006c161804d0e3a1c643ac847f00420f3403984c52916219c434886511f222fc44083ef0af610cc0a9848503b24f4c33483c10dce022a026c02506de0b0c01c841d07ee0d3c3d987610b7a008402787a1079a01cc1ee95b5050e02547184039804a0d3c29b805906de00e402d83f706da0134013806f05ae0db436182c301a2133c1bf83cd09fe522c43388e30e0d0136012805906de00e436182c3009a3094206887e809b0d3c1fb82d70eb614dc243800500c2146c33e867f11d219a41e0862f0dce509c0268911079a1c1c2da82a8809f1e043c183c110d60f3201cc02500b2006c3c2853700da013c01c80612de61f1433e867f11d201c40bb85350b6a1e84314850f021101c60128059003614dc036804f00c200e433f867d11d21e141eb8da907d200943d9818129b6054407e404f85ca00941b787b3096a22cc25683d9072a0dfc1eb949110a2211c32d804f020d01b6012805906de006c161834f004e01b423f8def04a60f5a036c02705ca009402c836f00da22cc06883d901ea133c1bf815707ae128c27f885709ed01b617287850f663a5c3af8027004a01641b782c30a6e01f403885b52ad2093cb69872f00da42b2038c059004a0dbc16180050d8613142be88d507ae36a437682530ed901660128059004e01c417283d72ed60014642837e80e301640128577069e0fdc1b6805b004e14dc037c00500c201dc33483c080a717fc216404f8cd21b6405186b0808f158c2da862903ba062419884de808b321c30a88da8087035c1e287b302863a240c98044802f1d842da87830d36057400b8669076900e63b1876101d500de00780370dda0f5a01bc00f006e03441ae83c3004e0f5c36082c106fd00de007802700720f0c20780368073003c07a83cd07861eac23c8481004e1b04196803907b20f5c12c804306fe055c2518883114622ac952929d0ff218c43198729283e0acc6f494c502e605bc3f9404384b21eac029837e8073003c1e18027006f1eac1eb825907ea1b041bf80f502ae128c27f888311464a747a193471bb9003e037832d001d009e013804306e600ac00f8337004a00e401b833e8087009c02180470072013c2bb8b05199e2e24a498851108e1f9c013804300e2033c446404f8086009c3f3807102e2004402740718fce011c01c812d01ae015e0ee8148808f0e0c0218027008e0f443f3803b0022013c03283db19e630e404280cf17c633e43628a5d171100462de8155022e00440414047808605f404740438fce007a01ec863291500ae3078008804f1f8c01340178ec21e0c00b402782be009c0668316804f00ac19a80cf04ea010c01c83f9004e0f4430487750f9a1bbc73e893d12764d5c023832f05fa0c74058833702da00f4027404780760564042804f066e12c4a31404380560cd4172802707a2057c021976b27ba00ec19b816d122e0cfa021c043065e057c01383d10602033c13a833f126e0352021c15f0172009c0158335078a1ecc1ba814302be033c744403785120d1201ac8dd04ba097c3f7402b8056009c1e8402b87ce1f34304802b300e24f443288bb29360cbc0be8159009e033418b810b068900ae37b833e804f1f9404740238282188a00ec17b04d20c1a00dc00b069e0eec1b74015815e5882008c0a90b7a3d2c72a815502460cc2006c0090c32186c0bc40098036002400f801501f2010c147878b194e00aa004c01b0972009c0ee80092b1655e404785b50cea051430f40098036076c0ee8149097200d425a801b006e003417080232a525a14004801111ee2674191818704023a6400e4009806a12d400d8037001a0c843b181dd0c3a0374a39873d0812118c61a85e10012061c0e880a4806f00d425a801b0972008ca94840b00ad00d600d84b9004654a4013818b032e591cac98f5f0bc2178cac587350e7a00d406e807b2c3600dc0388047039206fc7be83c7201501ee33f867d11d100deb0d831f02f900d606e80368037006c2da8622803701ec25c80230c4a53cc01a801b02fe0224097840a8113188c25c80230c4a53cc03d803502fe006c021840a80e301c41e8407b8972009cb53862280b70fb425f402b81ba187a008c0ef0c3d003e00f87e7003e00943bf800f0192183c66294732fb5003e00f80110056009424a87610c961dfc3d7800f00b639a407e800328e60c341b5837906f60d1c28b85272cd2236ca29807b088210ec179844e80f701ec1af8167088603840ba856308a2164a03dc07b086a11840b48f05085901ee212845527aa117a015c01f004a11dc23983fd094e004402d8471026623649d2955706420d42008c01f004a003c202800f07b2)))) (q (q (ReplayFast.packedGroup 5 0x146c1144051800600ea027c001190d005e00b84c48023005c008404d802e041a025c0170159001600b80048093005c03e4047802e046a022c0170155010e00b97d88083005c23f403f802e102201ec017081500e600b841c806f005c1fb4035802e0f5a017c017079900ae00b83c28053005c1e04025802e0dfa011c01706dd008600b835c803f005c1a7401d802e32d200dc0171931006669a80178006007a00ac0130006007c04140138b7a000c00981190b1e18543d9803b24de00540a69621075645dc63481c120fd00562c7861501821554a8080930051004e00780030252007c01d86150b1e004c00a839724ae005c0968022802f03bc211923e802b171c001803b00ae034a009c7b30e91003e001800f003e023c01d807504c6000c1e4804b086e04fc062840d1851003e001809d00ea020c13183c90096029c084808f05ca1e1421b80b72d4e04841b240038fca000c19087e7001e00941e2841d096a001400980270d8200541d2816d2d6e23544bb88e325ca11fc546836f0586005c2678706802f003c0128013004e1f9c27f837e802b0b7c1e287b306420ddca3987850032343ca478e8b142216d400a803f026a0d940f4865d00fe36a2009c00f00061a6c00994730b6a010a009c7e7001e009434d836f0d86000c190841d078a12d4002848701ae0b7c1d2816d00260f3400b89490f020f041bf84a70ada5af200bc3c505be035c34d801302ee12d4190879d2d420f2c020818d09be142c2878136802706f4023400f801e005c3f3803700060c843b1841d0422001400d80130f0616d4a3987a107ee0dfc1be97050ac6236431493a503ba24b41988dc706dd006e1088017000a0f7c3f3803700060c8420e851b079a131400d83f706ee060c1b784b304aa03ec1bf401b82ea0f7c16d82852f8210bc01e40178fce00dc25b800306421724015821101a2002404283df079a01cc8ce840907ee38f489285f311ba237c41a880f002e09b405a84392d065cf47ca95a70c2e186ca358138802f000c190841d0a320f7c178836f096609543fd96ff00aa1d5cb034003802e003c3f38017090211e41a783c3006e1eac25b80030a6e006c79680052aae05d443a88770fee018c23f862d0d7a133c1bf8315094e610425485d711d617d429080348037000c00b803707860d3c055816d0d4221d4439897710ba018c23f82a106de1d6435e85bd0ec20b64017836b139e0c0c0f7811100d201e481a8081021d000e00b80ab069e0f0c01b841d003a00840b686a110ea0894439800306de0d54161825504f2027c0d28927014218a490181e8800721941e1803706fe006c00280d10012) (q (ReplayFast.packedGroup 4 0x8600181590006010401c8757004a005401183cf016600b4010851b005e59f40f380cd045500be0018025006e00ac16d87ab00be00d401f93b9019a00a410b85a708464792016c003004a0054011803900be00ac0288037005a0b8401a803f27720334014821723d500b600180410eae009401b87ab0ec618b44d6802f0a3200b447c80cd0095008e16f976b001d00560238041004618b40128037009a00bc02780390eae1464b7f802b078a12d4015800300ea0052027c04700060562026c003011d011e020801f004a00dc16b802306da09ac01a40258006009401c8785009d00960018059005e0094030802908da0124013805b0082112402680470aee00ac29b80a708ca11ec1ef803d24b1018600180cc80b7000c067404d8006033c02d8029008e008c0128049004e0104030802b0d7e0132030c6cf094615d4c02405b8006011c024802700461b3c02c80250f6202ec3c7805b008218b403086bf170600ac29887ab04aa045401a82132899018602d804100460136026801f0092009c2e588f1109a1b3c0238033203e00d202dc00301d9016606880468093000c09440478006011c047802e808f000c0948569008e005c01285a10042009c024932900b20102023c0030a6e011a02cc003022603b401440578eee053a02ac5c90926) (ReplayFast.packedGroup 3 0x234c3fb88bb1282007c1f68e7d0042000400783ed2f665ec402b834d002651ca00fc001001e007c21f844f08822c5c3ba97b108ee0f642bc401f8006003c1f08e7d003e008606683f0803f000c00783e12f660334245400783b6171c3148003026200ec0038f070061000600182f1000200ec0538129015223a40188f0724d218a40018015014e02a44748101025200ec0478001016e004c3cc8793142a00c40438194802b000c05380a911d20404094803b0002002401980311e0e4b7c314805d185204ec01e400f8006033c00a801f0aee003a00fc025004201140158037003e0db40018025006e033401483390069))) (q (ReplayFast.packedGroup 2 0x22d43a98043000a001c00f85a10026151422480cf00ca0072000c001002e025a000c007003e004c0078049004e014402a8001041208a41f08775256a066200bc003001e001c21a801706be007c2d080130876038c49e88bb019a014a00fc003003e01ac0a4401f800605e2000c05100aa000c00780170afa) (q (ReplayFast.packedGroup 1 0x1e7c01892df007a017461440018006023c0038049004e00043f180050016006400f8013003617f4074400b80021f8c024802700a2000c0058299125e) (ReplayFast.packedGroup 0 0x180110002001435f8014800b000c00080090f62001c01d801f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38535 : (runProg 6 (evenMask 217) (s38535,get4 s38535 0) p38535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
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
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6075 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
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
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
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
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h87 h96 h103 h110 h112 h116 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38535 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,Z6920,(R u1 Z4 1)⟩,⟨Z899,Z4418,Z7647,Z899⟩,⟨(R u15 Z1573 15),Z5386,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u15 Z2416 15),Z6110,(R u15 Z2416 15),(R u15 Z2416 15)⟩⟩,⟨⟨(R u68 Z174 68),Z3616,Z7037,(R u68 Z174 68)⟩,⟨Z1107,Z4686,(R Z7819 u110 110),Z1107⟩,⟨(R u4 Z1822 4),Z5531,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 (R u116 Z2709 116) 124),Z6309,(R u124 (R u116 Z2709 116) 124),(R u124 (R u116 Z2709 116) 124)⟩⟩,⟨⟨(R u65 Z421 65),Z3803,Z7230,(R u65 Z421 65)⟩,⟨Z1310,Z5134,Z1310,Z1310⟩,⟨Z2046,Z5703,Z2046,Z2046⟩,⟨(R (R Z2857 u87 87) u103 103),Z6493,(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨Z644,(R (R Z4210 u87 87) u103 103),Z7412,Z644⟩,⟨(R Z1441 u96 96),(R Z5250 u87 87),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2220,Z5862,Z2220,Z2220⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6719,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3420,Z6943,(R u65 Z28 65)⟩,⟨Z943,Z4508,(R Z7678 u110 110),Z943⟩,⟨(R u32 Z1618 32),Z5423,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u112 (R Z2502 u110 110) 112),(R Z6154 u110 110),(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩⟩,⟨⟨(R Z249 u14 14),Z3680,Z7085,(R Z249 u14 14)⟩,⟨Z1128,Z4729,Z1128,Z1128⟩,⟨Z1871,Z5557,Z1871,Z1871⟩,⟨(R u117 Z2739 117),Z6340,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3854,Z7259,(R u78 Z478 78)⟩,⟨Z1335,Z5157,Z1335,Z1335⟩,⟨(R u57 Z2102 57),(R Z5741 u103 103),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2920 57),Z6538,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4254,(R Z7449 u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1487,(R Z5288 u87 87),Z1487,Z1487⟩,⟨Z2242,Z5986,Z2242,Z2242⟩,⟨(R (R u124 Z3101 124) u128 128),Z6783,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3505,(R Z6978 u110 110),Z88⟩,⟨(R u68 Z1004 68),Z4560,Z7733,(R u68 Z1004 68)⟩,⟨(R u65 Z1703 65),(R Z5462 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2582 u52 52),Z6200,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3724,(R Z7133 u110 110),(R (R Z328 u79 79) u87 87)⟩,⟨Z1195,(R Z5077 u103 103),Z1195,Z1195⟩,⟨Z1935,Z5586,Z1935,Z1935⟩,⟨(R u53 Z2756 53),Z6410,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z546,Z3885,Z7298,Z546⟩,⟨Z1368,Z5188,Z1368,Z1368⟩,⟨Z2151,Z5775,Z2151,Z2151⟩,⟨(R u121 Z2939 121),Z6574,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4309,(R Z7479 u110 110),(R u15 Z719 15)⟩,⟨Z1518,Z5328,Z1518,Z1518⟩,⟨(R u124 Z2282 124),Z6038,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3183,Z6839,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3570,Z7004,(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),Z4608,Z7776,(R u117 Z1056 117)⟩,⟨Z1762,Z5494,Z1762,Z1762⟩,⟨(R u116 Z2648 116),Z6258,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u68 Z365 68),Z3749,Z7190,(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),Z5101,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1973,Z5674,Z1973,Z1973⟩,⟨(R u117 Z2789 117),Z6458,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4160,Z7355,(R u68 Z586 68)⟩,⟨Z1389,(R Z5218 u87 87),Z1389,Z1389⟩,⟨(R Z2185 u110 110),Z5812,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6634,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4368,Z7578,(R u65 Z840 65)⟩,⟨(R u32 Z1557 32),Z5361,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2344 u110 110),Z6068,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3263,Z6894,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3372,Z6925,(R u1 Z14 1)⟩,⟨Z911,Z4474,Z7654,Z911⟩,⟨(R (R Z1602 u79 79) u96 96),Z5393,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u15 Z2420 15),Z6122,(R u15 Z2420 15),(R u15 Z2420 15)⟩⟩,⟨⟨(R u1 Z186 1),Z3633,Z7047,(R u1 Z186 1)⟩,⟨Z1114,Z4694,Z1114,Z1114⟩,⟨(R u4 Z1833 4),(R Z5538 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2722 53),Z6316,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3809,Z7238,(R u65 Z428 65)⟩,⟨Z1316,(R Z5139 u103 103),Z1316,Z1316⟩,⟨(R Z2056 u48 48),(R Z5713 u103 103),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u116 Z2891 116),Z6500,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4220 u87 87),Z7425,(R u78 Z680 78)⟩,⟨Z1469,(R Z5257 u87 87),Z1469,Z1469⟩,⟨Z2225,Z5871,Z2225,Z2225⟩,⟨(R u121 Z3037 121),Z6726,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3430,Z6962,(R u65 Z32 65)⟩,⟨Z967,(R Z4520 u103 103),Z7699,Z967⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5430,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),Z6176,(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩⟩,⟨⟨(R Z254 u14 14),Z3686,Z7111,(R Z254 u14 14)⟩,⟨Z1146,(R Z5059 u87 87),Z1146,Z1146⟩,⟨(R u53 Z1888 53),Z5562,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2743 117),Z6362,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z493,Z3873,Z7266,Z493⟩,⟨Z1339,Z5164,Z1339,Z1339⟩,⟨(R u121 Z2119 121),(R Z5748 u103 103),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2927 57),Z6545,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4272 u103 103),Z7455,(R u15 Z707 15)⟩,⟨Z1498,(R Z5302 u87 87),Z1498,Z1498⟩,⟨(R Z2266 u60 60),Z5998,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6789 u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3530,Z6985,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u116 (R u68 Z1012 68) 116),Z4573,Z7743,(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1729,Z5469,Z1729,Z1729⟩,⟨(R u116 Z2600 116),Z6210,(R u116 Z2600 116),(R u116 Z2600 116)⟩⟩,⟨⟨Z334,Z3729,Z7142,Z334⟩,⟨(R (R Z1229 u87 87) u96 96),Z5082,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z1942,(R Z5657 u103 103),Z1942,Z1942⟩,⟨(R u53 Z2760 53),Z6418,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3970,(R Z7303 u110 110),(R u4 Z555 4)⟩,⟨Z1373,(R Z5196 u87 87),Z1373,Z1373⟩,⟨Z2159,Z5781,Z2159,Z2159⟩,⟨(R u121 Z2943 121),Z6582,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4322,Z7503,(R u15 Z723 15)⟩,⟨(R u78 Z1534 78),Z5334,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2295,Z6046,Z2295,Z2295⟩,⟨(R (R Z3208 u110 110) u128 128),Z6860,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3578,Z7010,(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),Z4626,Z7784,(R u117 Z1069 117)⟩,⟨Z1773,Z5499,Z1773,Z1773⟩,⟨(R u124 (R u116 Z2694 116) 124),Z6270,(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩⟩,⟨⟨(R u68 Z372 68),Z3776,Z7194,(R u68 Z372 68)⟩,⟨(R u121 Z1277 121),Z5107,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1978,Z5679,Z1978,Z1978⟩,⟨(R u53 Z2808 53),Z6464,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4174,Z7367,(R u68 Z592 68)⟩,⟨Z1393,(R (R Z5224 u87 87) u103 103),Z1393,Z1393⟩,⟨Z2189,Z5826,Z2189,Z2189⟩,⟨(R u121 Z2979 121),Z6642,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4382,Z7599,(R u65 Z851 65)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5368 u103 103),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2353,Z6075,Z2353,Z2353⟩,⟨(R u64 (R (R Z3285 u48 48) u60 60) 64),Z6901,(R u64 (R (R Z3285 u48 48) u60 60) 64),(R u64 (R (R Z3285 u48 48) u60 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,Z6934,(R u65 Z20 65)⟩,⟨Z916,Z4482,Z7661,Z916⟩,⟨(R u64 (R u32 Z1610 32) 64),Z5406,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u112 Z2433 112),Z6130,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3641,Z7070,(R u65 Z208 65)⟩,⟨Z1119,Z4706,Z1119,Z1119⟩,⟨(R u68 Z1853 68),Z5543,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),Z6324,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z440,Z3828,Z7248,Z440⟩,⟨Z1322,(R Z5147 u103 103),Z1322,Z1322⟩,⟨(R u112 Z2073 112),(R Z5719 u103 103),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u116 Z2898 116),Z6512,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4232 u87 87),Z7431,(R u78 Z686 78)⟩,⟨Z1473,(R Z5269 u87 87),Z1473,Z1473⟩,⟨Z2234,Z5956,Z2234,Z2234⟩,⟨(R u121 Z3041 121),Z6742,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3488,Z6968,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R Z4536 u103 103),Z7706,(R u4 Z973 4)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5446,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6185,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u78 Z268 78),Z3692,Z7120,(R u78 Z268 78)⟩,⟨Z1154,(R Z5065 u87 87),Z1154,Z1154⟩,⟨(R u117 Z1914 117),Z5573,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2748 117),Z6372,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z523,Z3877,(R Z7274 u110 110),Z523⟩,⟨Z1347,Z5171,Z1347,Z1347⟩,⟨(R u121 Z2126 121),Z5757,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2931 121),Z6550,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4282,Z7461,(R u15 Z711 15)⟩,⟨(R u32 Z1502 32),(R Z5309 u87 87),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u124 Z2271 124),Z6006,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6820,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3538,Z6993,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,Z4588,(R Z7755 u110 110),Z1023⟩,⟨Z1738,Z5475,Z1738,Z1738⟩,⟨Z2613,Z6222,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z341 4),Z3735,Z7176,(R u4 Z341 4)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5087,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z1951,Z5663,Z1951,Z1951⟩,⟨(R u117 Z2781 117),Z6428,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4128,Z7332,(R u4 Z563 4)⟩,⟨Z1377,(R Z5202 u87 87),Z1377,Z1377⟩,⟨Z2166,Z5788,Z2166,Z2166⟩,⟨(R u57 Z2951 57),Z6592,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z729 15),Z4336,Z7522,(R u15 Z729 15)⟩,⟨Z1544,Z5339,Z1544,Z1544⟩,⟨Z2318,Z6054,Z2318,Z2318⟩,⟨(R u64 Z3221 64),Z6871,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3591,Z7016,(R u68 Z166 68)⟩,⟨Z1088,Z4636,Z7797,Z1088⟩,⟨Z1789,(R Z5521 u103 103),Z1789,Z1789⟩,⟨(R u116 Z2699 116),Z6294,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u68 Z379 68),Z3783,Z7199,(R u68 Z379 68)⟩,⟨Z1288,Z5113,Z1288,Z1288⟩,⟨Z1988,Z5685,Z1988,Z1988⟩,⟨(R u53 Z2818 53),Z6474,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z612 15),Z4186,Z7380,(R u15 Z612 15)⟩,⟨(R Z1418 u60 60),(R Z5229 u87 87),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2196,Z5831,Z2196,Z2196⟩,⟨Z2999,Z6664,Z2999,Z2999⟩⟩,⟨⟨Z877,Z4398,Z7634,Z877⟩,⟨(R u15 Z1565 15),Z5373,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6082,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3323,Z6907,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3413,Z6938,(R u65 Z24 65)⟩,⟨Z938,Z4494,(R Z7669 u110 110),Z938⟩,⟨(R u32 Z1614 32),Z5411,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u112 Z2487 112),Z6140,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3649,Z7076,(R u65 Z218 65)⟩,⟨Z1124,Z4717,Z1124,Z1124⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5550,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u53 Z2735 53),Z6332,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z465 u14 14),Z3835,(R Z7253 u110 110),(R Z465 u14 14)⟩,⟨Z1329,Z5152,Z1329,Z1329⟩,⟨(R u57 Z2086 57),(R Z5728 u103 103),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2914 57),Z6533,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4246 u87 87),(R Z7440 u110 110),(R u78 Z695 78)⟩,⟨Z1478,(R Z5277 u87 87),Z1478,Z1478⟩,⟨Z2238,Z5970,Z2238,Z2238⟩,⟨(R u124 (R u116 Z3092 116) 124),Z6758,(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3495,Z6974,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),(R Z4548 u103 103),(R Z7719 u110 110),(R u4 Z984 4)⟩,⟨(R u65 Z1692 65),Z5453,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6194,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z281,Z3718,Z7128,Z281⟩,⟨Z1186,(R Z5072 u87 87),Z1186,Z1186⟩,⟨Z1925,Z5579,Z1925,Z1925⟩,⟨(R u117 Z2752 117),(R Z6386 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3881,Z7284,(R Z541 u79 79)⟩,⟨Z1363,Z5182,Z1363,Z1363⟩,⟨Z2140,Z5763,Z2140,Z2140⟩,⟨(R u121 Z2935 121),Z6557,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z715 15),Z4298,Z7468,(R u15 Z715 15)⟩,⟨Z1509,Z5321,Z1509,Z1509⟩,⟨(R u124 Z2278 124),Z6030,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u64 Z3171 64),(R Z6825 u110 110),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3543,Z6998,(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),Z4604,Z7769,(R u53 Z1038 53)⟩,⟨Z1749,Z5483,Z1749,Z1749⟩,⟨Z2639,Z6238,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z351 4),Z3741,Z7182,(R u4 Z351 4)⟩,⟨(R u57 Z1242 57),Z5094,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1963,Z5668,Z1963,Z1963⟩,⟨(R u117 Z2785 117),Z6450,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4148 u103 103),Z7337,(R u68 Z577 68)⟩,⟨Z1384,(R Z5207 u87 87),Z1384,Z1384⟩,⟨Z2178,Z5795,Z2178,Z2178⟩,⟨(R u57 Z2955 57),(R Z6614 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4356,(R Z7557 u110 110),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1553,Z5355,Z1553,Z1553⟩,⟨Z2332,Z6062,Z2332,Z2332⟩,⟨(R Z3258 u128 128),Z6885,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3596,(R Z7023 u110 110),(R u68 Z170 68)⟩,⟨Z1100,Z4648,(R Z7804 u110 110),Z1100⟩,⟨Z1815,Z5526,Z1815,Z1815⟩,⟨(R u116 Z2704 116),Z6302,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3789,Z7224,(R u1 Z392 1)⟩,⟨Z1300,Z5129,Z1300,Z1300⟩,⟨Z2002,Z5697,Z2002,Z2002⟩,⟨(R u53 Z2822 53),(R Z6480 u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4198 u87 87),Z7399,(R u78 Z632 78)⟩,⟨(R u124 Z1429 124),(R Z5234 u87 87),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2212,Z5855,Z2212,Z2212⟩,⟨(R u57 Z3013 57),Z6713,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z887,Z4406,Z7643,Z887⟩,⟨(R u15 Z1569 15),Z5380,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2412,Z6090,Z2412,Z2412⟩,⟨Z3339,Z6911,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3355,Z6922,(R u1 Z9 1)⟩,⟨Z901,Z4420,(R Z7648 u110 110),Z901⟩,⟨Z1592,Z5388,Z1592,Z1592⟩,⟨(R u15 Z2417 15),Z6112,(R u15 Z2417 15),(R u15 Z2417 15)⟩⟩,⟨⟨Z175,Z3617,Z7038,Z175⟩,⟨Z1108,Z4688,(R Z7827 u110 110),Z1108⟩,⟨(R u4 Z1825 4),(R Z5532 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 (R u116 Z2710 116) 124),Z6310,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩⟩,⟨⟨(R u65 Z422 65),Z3805,Z7232,(R u65 Z422 65)⟩,⟨Z1311,Z5136,Z1311,Z1311⟩,⟨(R Z2052 u48 48),Z5704,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2859,Z6494,Z2859,Z2859⟩⟩,⟨⟨Z645,(R (R Z4212 u87 87) u103 103),Z7414,Z645⟩,⟨Z1447,(R Z5253 u87 87),Z1447,Z1447⟩,⟨Z2222,Z5864,Z2222,Z2222⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6723,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3422,Z6953,(R u65 Z29 65)⟩,⟨Z958,Z4510,(R Z7682 u110 110),Z958⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5425,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R (R u112 (R Z2503 u110 110) 112) u128 128),Z6170,(R (R u112 (R Z2503 u110 110) 112) u128 128),(R (R u112 (R Z2503 u110 110) 112) u128 128)⟩⟩,⟨⟨(R Z250 u14 14),Z3682,Z7089,(R Z250 u14 14)⟩,⟨Z1134,Z4730,Z1134,Z1134⟩,⟨(R u53 Z1874 53),Z5558,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2740 117),Z6354,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z479 78),Z3861,Z7260,(R u78 Z479 78)⟩,⟨Z1336,Z5159,Z1336,Z1336⟩,⟨(R u121 Z2112 121),(R Z5742 u103 103),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2921 57),Z6541,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4258,Z7450,(R (R u78 Z703 78) u110 110)⟩,⟨Z1495,(R Z5290 u87 87),Z1495,Z1495⟩,⟨(R (R Z2263 u48 48) u60 60),Z5989,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨Z3105,Z6784,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3506,Z6979,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u116 (R u68 Z1006 68) 116),Z4566,Z7735,(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1706,Z5464,Z1706,Z1706⟩,⟨Z2585,Z6202,Z2585,Z2585⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3725,Z7137,(R (R Z329 u79 79) u103 103)⟩,⟨(R u32 Z1197 32),Z5078,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1937,(R Z5653 u103 103),Z1937,Z1937⟩,⟨(R u53 Z2757 53),Z6412,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3886,Z7299,(R u4 Z548 4)⟩,⟨Z1369,Z5189,Z1369,Z1369⟩,⟨Z2154,Z5777,Z2154,Z2154⟩,⟨(R u121 Z2940 121),Z6577,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4310,(R Z7483 u110 110),(R u15 Z720 15)⟩,⟨Z1531,(R Z5329 u103 103),Z1531,Z1531⟩,⟨(R u124 Z2284 124),Z6040,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R (R Z3205 u110 110) u128 128),Z6853,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3574,(R Z7005 u110 110),(R u68 Z159 68)⟩,⟨(R u117 Z1058 117),Z4613,(R Z7778 u110 110),(R u117 Z1058 117)⟩,⟨Z1763,Z5495,Z1763,Z1763⟩,⟨(R u116 Z2649 116),Z6260,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u68 Z366 68),Z3756,Z7191,(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),Z5103,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z1974 u110 110),Z5675,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2805,Z6460,Z2805,Z2805⟩⟩,⟨⟨(R u68 Z587 68),Z4166,Z7363,(R u68 Z587 68)⟩,⟨Z1390,(R Z5220 u87 87),Z1390,Z1390⟩,⟨Z2186,Z5813,Z2186,Z2186⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6636,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u65 Z843 65),Z4374,Z7579,(R u65 Z843 65)⟩,⟨(R u32 Z1558 32),Z5362,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2345 u110 110),Z6069,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u64 (R u32 Z3268 32) 64),Z6895,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3373,Z6926,(R u1 Z15 1)⟩,⟨Z913,Z4476,(R Z7656 u110 110),Z913⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5395,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R u15 Z2421 15),Z6124,(R u15 Z2421 15),(R u15 Z2421 15)⟩⟩,⟨⟨(R u65 Z202 65),Z3635,Z7053,(R u65 Z202 65)⟩,⟨Z1115,Z4696,Z1115,Z1115⟩,⟨(R u4 Z1836 4),(R Z5540 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2723 53),Z6318,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3823,Z7239,(R u65 Z430 65)⟩,⟨Z1317,(R Z5142 u103 103),Z1317,Z1317⟩,⟨(R u112 Z2067 112),(R Z5715 u103 103),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u116 Z2892 116),Z6502,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4222 u87 87),Z7426,(R u78 Z681 78)⟩,⟨Z1470,(R (R Z5258 u87 87) u103 103),Z1470,Z1470⟩,⟨Z2228,Z5914,Z2228,Z2228⟩,⟨(R u121 Z3038 121),Z6728,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3462,Z6964,(R u65 Z33 65)⟩,⟨(R Z968 u87 87),(R Z4524 u103 103),(R Z7701 u110 110),(R Z968 u87 87)⟩,⟨(R u32 Z1623 32),(R Z5443 u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2507,Z6178,Z2507,Z2507⟩⟩,⟨⟨(R u78 Z262 78),Z3688,Z7112,(R u78 Z262 78)⟩,⟨Z1150,(R Z5061 u87 87),Z1150,Z1150⟩,⟨(R u117 Z1903 117),Z5564,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2744 117),Z6364,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z512 15),Z3874,(R Z7268 u110 110),(R u15 Z512 15)⟩,⟨Z1340,Z5166,Z1340,Z1340⟩,⟨(R u121 Z2121 121),(R Z5749 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),Z6546,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4276,Z7456,(R u15 Z708 15)⟩,⟨Z1499,(R Z5303 u87 87),Z1499,Z1499⟩,⟨(R (R Z2267 u48 48) u60 60),Z6000,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6797,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3531,Z6986,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),Z4582,(R Z7744 u110 110),(R u68 Z1013 68)⟩,⟨Z1734,Z5471,Z1734,Z1734⟩,⟨(R u116 Z2601 116),Z6212,(R u116 Z2601 116),(R u116 Z2601 116)⟩⟩,⟨⟨(R u4 Z335 4),Z3730,Z7146,(R u4 Z335 4)⟩,⟨(R (R Z1230 u87 87) u96 96),Z5083,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z1943,(R Z5659 u103 103),Z1943,Z1943⟩,⟨(R u53 Z2761 53),Z6422,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4122 u87 87),Z7304,(R u4 Z557 4)⟩,⟨Z1374,(R (R Z5197 u87 87) u103 103),Z1374,Z1374⟩,⟨Z2161,Z5782,Z2161,Z2161⟩,⟨(R u121 Z2944 121),Z6584,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z724 15),Z4324,Z7504,(R u15 Z724 15)⟩,⟨Z1535,Z5335,Z1535,Z1535⟩,⟨Z2299,Z6050,Z2299,Z2299⟩,⟨(R Z3209 u110 110),Z6863,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3579,Z7011,(R u68 Z163 68)⟩,⟨(R Z1070 u87 87),Z4628,(R Z7787 u110 110),(R Z1070 u87 87)⟩,⟨Z1776,Z5504,Z1776,Z1776⟩,⟨(R u116 Z2696 116),Z6272,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u68 Z373 68),Z3778,Z7195,(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),Z5109,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1982,Z5681,Z1982,Z1982⟩,⟨(R u53 Z2809 53),Z6466,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z595,Z4176,Z7371,Z595⟩,⟨Z1394,(R Z5225 u87 87),Z1394,Z1394⟩,⟨Z2191,Z5827,Z2191,Z2191⟩,⟨(R u121 Z2980 121),Z6654,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4388,(R Z7601 u110 110),(R u65 Z854 65)⟩,⟨(R u32 Z1562 32),(R Z5369 u103 103),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2354,Z6076,Z2354,Z2354⟩,⟨Z3317,Z6902,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,Z6935,(R u65 Z21 65)⟩,⟨Z917,Z4484,Z7662,Z917⟩,⟨(R u32 Z1611 32),Z5407,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2439,Z6134,Z2439,Z2439⟩⟩,⟨⟨(R u65 Z212 65),Z3642,Z7071,(R u65 Z212 65)⟩,⟨Z1120,Z4708,Z1120,Z1120⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5546,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u53 Z2729 53),Z6326,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3829,Z7250,(R Z461 u14 14)⟩,⟨Z1325,Z5148,Z1325,Z1325⟩,⟨(R u112 Z2076 112),(R Z5721 u103 103),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2901,(R Z6518 u110 110),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z689 78),(R Z4236 u87 87),Z7434,(R u78 Z689 78)⟩,⟨Z1474,(R Z5273 u87 87),Z1474,Z1474⟩,⟨Z2235,Z5958,Z2235,Z2235⟩,⟨(R u124 (R u116 Z3086 116) 124),Z6752,(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3489,Z6971,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R Z4538 u103 103),Z7707,(R u4 Z976 4)⟩,⟨(R u32 Z1627 32),Z5448,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6186,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z269 78),Z3696,Z7122,(R u78 Z269 78)⟩,⟨Z1155,(R Z5067 u87 87),Z1155,Z1155⟩,⟨(R u117 Z1917 117),Z5575,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2749 117),Z6374,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z529,Z3878,Z7275,Z529⟩,⟨Z1349,Z5178,Z1349,Z1349⟩,⟨(R u121 Z2128 121),Z5759,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2932 121),Z6552,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4284,Z7462,(R u15 Z712 15)⟩,⟨(R u32 Z1504 32),(R Z5312 u87 87),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 Z2273 112),Z6010,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6821,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3539,Z6994,(R u4 Z145 4)⟩,⟨(R u53 Z1027 53),Z4592,(R Z7759 u110 110),(R u53 Z1027 53)⟩,⟨Z1743,Z5477,Z1743,Z1743⟩,⟨Z2633,Z6224,Z2633,Z2633⟩⟩,⟨⟨(R u4 Z345 4),Z3737,Z7179,(R u4 Z345 4)⟩,⟨(R Z1234 u96 96),Z5088,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1954,Z5664,Z1954,Z1954⟩,⟨(R u117 Z2782 117),Z6430,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4134,Z7333,(R u4 Z564 4)⟩,⟨Z1378,(R Z5203 u87 87),Z1378,Z1378⟩,⟨Z2171,Z5791,Z2171,Z2171⟩,⟨(R u57 Z2952 57),Z6602,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z730 15),Z4340,Z7525,(R u15 Z730 15)⟩,⟨(R u78 Z1545 78),(R Z5352 u103 103),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2319,Z6058,Z2319,Z2319⟩,⟨Z3237,(R Z6874 u110 110),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3593,(R Z7018 u110 110),(R u68 Z167 68)⟩,⟨Z1090,Z4642,(R Z7799 u110 110),Z1090⟩,⟨Z1791,Z5522,Z1791,Z1791⟩,⟨(R u124 (R u116 Z2700 116) 124),Z6296,(R u124 (R u116 Z2700 116) 124),(R u124 (R u116 Z2700 116) 124)⟩⟩,⟨⟨Z384,Z3784,(R Z7211 u110 110),Z384⟩,⟨Z1293,Z5114,Z1293,Z1293⟩,⟨Z1995,Z5686,Z1995,Z1995⟩,⟨(R u53 Z2819 53),Z6476,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z613 15),Z4188,Z7383,(R u15 Z613 15)⟩,⟨Z1422,(R Z5230 u87 87),Z1422,Z1422⟩,⟨Z2198,Z5833,Z2198,Z2198⟩,⟨(R u57 Z3010 57),(R Z6674 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z879,Z4400,Z7637,Z879⟩,⟨Z1566,Z5374,Z1566,Z1566⟩,⟨(R (R Z2372 u14 14) u48 48),Z6084,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3325,Z6908,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3415,Z6939,(R u65 Z25 65)⟩,⟨Z940,Z4496,Z7670,Z940⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5413,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u112 Z2489 112),Z6142,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨(R u65 Z219 65),Z3651,Z7077,(R u65 Z219 65)⟩,⟨Z1125,Z4718,Z1125,Z1125⟩,⟨(R u68 Z1862 68),Z5551,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),(R Z6334 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3837,Z7254,(R Z466 u14 14)⟩,⟨Z1330,Z5153,Z1330,Z1330⟩,⟨(R u57 Z2089 57),(R Z5730 u103 103),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2916 57),Z6534,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4248 u87 87),Z7444,(R u78 Z699 78)⟩,⟨Z1479,(R Z5281 u87 87),Z1479,Z1479⟩,⟨Z2239,Z5974,Z2239,Z2239⟩,⟨(R u124 (R u116 Z3093 116) 124),(R Z6760 u110 110),(R u124 (R u116 Z3093 116) 124),(R u124 (R u116 Z3093 116) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3498,Z6975,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),(R Z4552 u103 103),Z7720,(R u4 Z987 4)⟩,⟨(R u65 Z1694 65),(R Z5456 u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6196,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u15 Z290 15),Z3719,Z7129,(R u15 Z290 15)⟩,⟨(R u32 Z1187 32),Z5073,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1929,Z5580,Z1929,Z1929⟩,⟨Z2753,Z6402,Z2753,Z2753⟩⟩,⟨⟨Z543,Z3882,(R Z7287 u110 110),Z543⟩,⟨Z1364,Z5183,Z1364,Z1364⟩,⟨Z2141,Z5764,Z2141,Z2141⟩,⟨(R u121 Z2936 121),Z6558,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4300,(R Z7470 u110 110),(R u15 Z716 15)⟩,⟨(R u32 Z1511 32),Z5323,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u112 Z2279 112),Z6033,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u64 Z3172 64),Z6831,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3563,Z7001,(R u4 Z155 4)⟩,⟨(R u53 Z1039 53),Z4605,Z7771,(R u53 Z1039 53)⟩,⟨Z1755,Z5484,Z1755,Z1755⟩,⟨(R u116 Z2645 116),Z6242,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u4 Z352 4),Z3743,(R Z7184 u110 110),(R u4 Z352 4)⟩,⟨(R u57 Z1248 57),Z5096,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1966,Z5670,Z1966,Z1966⟩,⟨(R u117 Z2786 117),Z6453,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4150,(R Z7339 u110 110),(R u68 Z580 68)⟩,⟨Z1386,(R Z5210 u87 87),Z1386,Z1386⟩,⟨Z2182,Z5803,Z2182,Z2182⟩,⟨(R u57 Z2956 57),Z6618,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4362,Z7567,(R u112 (R u78 Z797 78) 112)⟩,⟨(R u32 Z1554 32),Z5357,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2334,Z6064,Z2334,Z2334⟩,⟨(R Z3259 u128 128),Z6886,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3613,(R Z7027 u110 110),(R u68 Z171 68)⟩,⟨Z1101,Z4676,Z7805,Z1101⟩,⟨(R Z1816 u103 103),Z5527,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u116 Z2705 116),Z6304,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u1 Z398 1),Z3791,Z7227,(R u1 Z398 1)⟩,⟨Z1302,Z5130,Z1302,Z1302⟩,⟨Z2003,Z5698,Z2003,Z2003⟩,⟨(R u117 Z2833 117),Z6481,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4200 u87 87),Z7401,(R u78 Z633 78)⟩,⟨(R u124 Z1430 124),(R (R Z5247 u87 87) u103 103),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2215,Z5856,Z2215,Z2215⟩,⟨(R u57 Z3014 57),Z6714,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z888,Z4408,Z7644,Z888⟩,⟨(R u15 Z1570 15),Z5381,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2413,Z6092,Z2413,Z2413⟩,⟨Z3341,(R Z6913 u110 110),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3357,Z6923,(R u1 Z12 1)⟩,⟨Z903,(R Z4470 u103 103),Z7649,Z903⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5389,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2418,Z6114,Z2418,Z2418⟩⟩,⟨⟨(R u1 Z176 1),Z3620,Z7042,(R u1 Z176 1)⟩,⟨Z1110,Z4690,(R Z7833 u110 110),Z1110⟩,⟨(R u4 Z1827 4),(R Z5534 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2715 116),Z6312,(R u116 Z2715 116),(R u116 Z2715 116)⟩⟩,⟨⟨(R u65 Z424 65),Z3806,(R Z7234 u110 110),(R u65 Z424 65)⟩,⟨Z1313,Z5137,Z1313,Z1313⟩,⟨Z2053,Z5707,Z2053,Z2053⟩,⟨(R u64 Z2879 64),Z6496,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4214 u87 87),Z7423,(R Z651 u79 79)⟩,⟨Z1458,(R Z5254 u87 87),Z1458,Z1458⟩,⟨Z2223,Z5865,Z2223,Z2223⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6724,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3424,Z6959,(R u65 Z30 65)⟩,⟨(R Z964 u87 87),Z4512,Z7691,(R Z964 u87 87)⟩,⟨(R u32 Z1620 32),Z5427,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R u112 (R Z2504 u110 110) 112) u128 128),Z6172,(R (R u112 (R Z2504 u110 110) 112) u128 128),(R (R u112 (R Z2504 u110 110) 112) u128 128)⟩⟩,⟨⟨Z251,Z3683,Z7107,Z251⟩,⟨Z1135,Z4731,Z1135,Z1135⟩,⟨(R u53 Z1879 53),Z5560,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2741 117),Z6358,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z485 78),Z3866,(R Z7261 u110 110),(R u78 Z485 78)⟩,⟨Z1337,Z5161,Z1337,Z1337⟩,⟨(R u121 Z2115 121),(R Z5743 u103 103),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2922 57),Z6542,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4260,Z7453,(R (R u78 Z704 78) u110 110)⟩,⟨Z1496,(R Z5291 u87 87),Z1496,Z1496⟩,⟨(R Z2264 u48 48),Z5990,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6785,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3527,Z6982,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),Z4570,Z7736,(R u68 Z1008 68)⟩,⟨Z1712,Z5465,Z1712,Z1712⟩,⟨(R u116 Z2598 116),Z6206,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z3726,Z7140,(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1221,Z5079,Z1221,Z1221⟩,⟨Z1938,(R Z5654 u103 103),Z1938,Z1938⟩,⟨(R u53 Z2758 53),Z6414,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3889,Z7300,(R u4 Z551 4)⟩,⟨Z1370,Z5192,Z1370,Z1370⟩,⟨Z2157,Z5778,Z2157,Z2157⟩,⟨(R u121 Z2941 121),Z6580,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z721 15),Z4311,Z7501,(R u15 Z721 15)⟩,⟨(R u78 Z1532 78),Z5330,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z6042,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨(R Z3206 u128 128),Z6856,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3575,Z7006,(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),Z4616,Z7779,(R u117 Z1059 117)⟩,⟨Z1764,Z5497,Z1764,Z1764⟩,⟨Z2665,Z6262,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z367 68),Z3763,Z7192,(R u68 Z367 68)⟩,⟨(R u121 Z1274 121),(R Z5104 u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z1975 u110 110),Z5676,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2806,Z6462,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z589 68),Z4170,Z7364,(R u68 Z589 68)⟩,⟨Z1391,(R Z5221 u87 87),Z1391,Z1391⟩,⟨(R Z2187 u110 110),Z5816,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z2977 121),(R Z6638 u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4376,Z7588,(R u65 Z845 65)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z5364 u103 103),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R Z2346 u110 110),Z6070,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u64 (R u32 Z3273 32) 64),Z6896,(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3375,(R Z6928 u110 110),(R u1 Z16 1)⟩,⟨Z914,Z4477,Z7657,Z914⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5396,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R u112 Z2428 112),Z6126,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3637,Z7056,(R u65 Z206 65)⟩,⟨Z1116,Z4702,Z1116,Z1116⟩,⟨(R u68 Z1848 68),(R Z5541 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),Z6320,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3826,Z7242,(R u65 Z431 65)⟩,⟨Z1319,(R Z5144 u103 103),Z1319,Z1319⟩,⟨(R u112 Z2070 112),(R Z5716 u103 103),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2895,Z6506,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z683 78),(R Z4224 u87 87),Z7428,(R u78 Z683 78)⟩,⟨Z1471,(R (R Z5264 u87 87) u103 103),Z1471,Z1471⟩,⟨Z2230,Z5927,Z2230,Z2230⟩,⟨(R u121 Z3039 121),Z6738,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,Z6965,(R u65 Z34 65)⟩,⟨(R Z969 u87 87),(R Z4530 u103 103),Z7702,(R Z969 u87 87)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5444,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6182,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u78 Z263 78),Z3690,(R Z7114 u110 110),(R u78 Z263 78)⟩,⟨Z1151,(R Z5063 u87 87),Z1151,Z1151⟩,⟨(R u117 Z1905 117),Z5565,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2745 117),Z6368,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z517,Z3875,Z7269,Z517⟩,⟨Z1341,Z5168,Z1341,Z1341⟩,⟨(R u121 Z2123 121),(R Z5752 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z6548,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z709 15),Z4278,(R Z7457 u110 110),(R u15 Z709 15)⟩,⟨Z1500,(R Z5305 u87 87),Z1500,Z1500⟩,⟨(R (R Z2268 u48 48) u60 60),Z6002,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6798,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3534,(R Z6988 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u116 (R u68 Z1015 68) 116),Z4584,Z7749,(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1735,Z5472,Z1735,Z1735⟩,⟨(R u116 Z2602 116),Z6214,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u4 Z339 4),Z3732,(R Z7159 u110 110),(R u4 Z339 4)⟩,⟨(R Z1231 u87 87),Z5084,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z1945,(R Z5661 u103 103),Z1945,Z1945⟩,⟨(R u53 Z2762 53),Z6424,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4124 u87 87),Z7320,(R u4 Z560 4)⟩,⟨Z1375,(R Z5199 u87 87),Z1375,Z1375⟩,⟨Z2162,Z5784,Z2162,Z2162⟩,⟨(R u121 Z2945 121),(R Z6588 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4328 u103 103),(R Z7508 u110 110),(R u15 Z725 15)⟩,⟨(R u78 Z1536 78),Z5336,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2304,Z6052,Z2304,Z2304⟩,⟨Z3211,(R Z6865 u110 110),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3586,(R Z7012 u110 110),(R u68 Z164 68)⟩,⟨Z1076,Z4632,Z7788,Z1076⟩,⟨Z1782,Z5505,Z1782,Z1782⟩,⟨(R u124 (R u116 Z2697 116) 124),(R Z6278 u110 110),(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩⟩,⟨⟨(R u68 Z377 68),Z3780,Z7196,(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),Z5110,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1984,Z5682,Z1984,Z1984⟩,⟨(R u53 Z2810 53),Z6468,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z599,Z4182,(R Z7373 u110 110),Z599⟩,⟨(R u32 Z1395 32),(R Z5226 u87 87),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2193,Z5828,Z2193,Z2193⟩,⟨(R u121 Z2981 121),(R Z6658 u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z859,Z4390,Z7602,Z859⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5371 u103 103),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2356,Z6078,Z2356,Z2356⟩,⟨Z3319,Z6904,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,Z6936,(R u65 Z22 65)⟩,⟨Z926,Z4490,(R Z7663 u110 110),Z926⟩,⟨(R u32 Z1612 32),Z5408,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6136,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩⟩,⟨⟨(R u65 Z213 65),Z3644,Z7073,(R u65 Z213 65)⟩,⟨Z1122,Z4714,Z1122,Z1122⟩,⟨(R u68 Z1857 68),Z5547,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),Z6328,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3830,Z7251,(R Z462 u14 14)⟩,⟨Z1326,Z5149,Z1326,Z1326⟩,⟨(R Z2079 u103 103),(R Z5723 u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u116 Z2904 116),(R Z6520 u110 110),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4238 u87 87),Z7435,(R u78 Z690 78)⟩,⟨Z1475,(R Z5275 u87 87),Z1475,Z1475⟩,⟨Z2236,Z5962,Z2236,Z2236⟩,⟨(R u124 (R u116 Z3087 116) 124),Z6755,(R u124 (R u116 Z3087 116) 124),(R u124 (R u116 Z3087 116) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3491,Z6972,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R Z4540 u103 103),(R Z7708 u110 110),(R u4 Z978 4)⟩,⟨(R u1 Z1663 1),Z5450,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6188,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u78 Z274 78),Z3710,Z7123,(R u78 Z274 78)⟩,⟨Z1182,(R Z5069 u87 87),Z1182,Z1182⟩,⟨(R Z1919 u103 103),Z5576,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2750 117),Z6378,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z535,Z3879,Z7278,Z535⟩,⟨Z1355,Z5179,Z1355,Z1355⟩,⟨Z2131,Z5760,Z2131,Z2131⟩,⟨(R u121 Z2933 121),(R Z6553 u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4294,Z7463,(R u15 Z713 15)⟩,⟨Z1505,Z5315,Z1505,Z1505⟩,⟨(R u124 (R u112 Z2274 112) 124),(R Z6014 u110 110),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3158,Z6822,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3540,Z6995,(R u4 Z149 4)⟩,⟨(R u53 Z1032 53),Z4598,Z7760,(R u53 Z1032 53)⟩,⟨Z1744,Z5479,Z1744,Z1744⟩,⟨(R Z2634 u52 52),Z6234,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u4 Z346 4),Z3738,Z7180,(R u4 Z346 4)⟩,⟨Z1235,Z5090,Z1235,Z1235⟩,⟨Z1957,Z5666,Z1957,Z1957⟩,⟨(R u117 Z2783 117),(R Z6436 u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4142,Z7334,(R u4 Z566 4)⟩,⟨Z1379,(R Z5204 u87 87),Z1379,Z1379⟩,⟨Z2176,Z5792,Z2176,Z2176⟩,⟨(R u57 Z2953 57),Z6606,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z731 15),Z4352,Z7536,(R u15 Z731 15)⟩,⟨(R u78 Z1546 78),Z5353,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2320,Z6060,Z2320,Z2320⟩,⟨Z3256,(R Z6878 u110 110),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3594,Z7019,(R u68 Z168 68)⟩,⟨Z1093,Z4644,Z7800,Z1093⟩,⟨(R Z1813 u103 103),Z5523,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 (R u116 Z2701 116) 124),Z6298,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩⟩,⟨⟨Z387,Z3786,Z7220,Z387⟩,⟨Z1296,(R Z5127 u103 103),Z1296,Z1296⟩,⟨Z1998,Z5694,Z1998,Z1998⟩,⟨(R u53 Z2820 53),(R Z6477 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4190 u87 87),Z7389,(R u15 Z615 15)⟩,⟨Z1423,(R Z5231 u87 87),Z1423,Z1423⟩,⟨Z2207,Z5834,Z2207,Z2207⟩,⟨(R u57 Z3011 57),Z6678,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z882,Z4402,(R Z7639 u110 110),Z882⟩,⟨(R u15 Z1567 15),Z5376,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2374 u14 14) u48 48),(R Z6086 u110 110),(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3331,Z6909,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3417,Z6940,(R u65 Z26 65)⟩,⟨Z941,Z4498,(R Z7674 u110 110),Z941⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5414,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u112 Z2498 112),Z6146,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨Z225,Z3675,(R Z7078 u110 110),Z225⟩,⟨Z1126,Z4719,Z1126,Z1126⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5554,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u117 Z2737 117),(R Z6336 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3839,Z7257,(R u78 Z472 78)⟩,⟨Z1331,Z5155,Z1331,Z1331⟩,⟨(R u57 Z2095 57),(R Z5731 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),Z6536,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4250 u87 87),Z7445,(R (R u78 Z700 78) u110 110)⟩,⟨Z1481,(R Z5283 u87 87),Z1481,Z1481⟩,⟨Z2240,Z5978,Z2240,Z2240⟩,⟨(R u124 Z3094 124),Z6781,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3500,Z6976,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),Z4556,(R Z7723 u110 110),(R u68 Z999 68)⟩,⟨(R u65 Z1698 65),(R Z5458 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z6197,Z2560,Z2560⟩⟩,⟨⟨(R u15 Z301 15),Z3721,Z7131,(R u15 Z301 15)⟩,⟨(R u32 Z1190 32),Z5074,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1931,Z5582,Z1931,Z1931⟩,⟨(R u53 Z2754 53),Z6406,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z544 u79 79),Z3883,Z7295,(R Z544 u79 79)⟩,⟨Z1366,Z5185,Z1366,Z1366⟩,⟨Z2147,Z5766,Z2147,Z2147⟩,⟨(R u121 Z2937 121),Z6570,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4306,Z7471,(R u15 Z717 15)⟩,⟨(R u32 Z1513 32),Z5325,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u124 (R u112 Z2280 112) 124),Z6034,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨(R u64 Z3173 64),Z6833,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3566,Z7002,(R u4 Z156 4)⟩,⟨(R u53 Z1041 53),Z4606,(R Z7772 u110 110),(R u53 Z1041 53)⟩,⟨Z1760,Z5486,Z1760,Z1760⟩,⟨(R u116 Z2646 116),Z6253,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u4 Z353 4),Z3745,Z7185,(R u4 Z353 4)⟩,⟨(R u121 Z1265 121),Z5098,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z1971 u110 110),Z5671,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2787 117),Z6454,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4156,(R Z7349 u110 110),(R u68 Z581 68)⟩,⟨Z1387,(R Z5214 u87 87),Z1387,Z1387⟩,⟨(R Z2183 u110 110),Z5807,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6630,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4364,Z7568,(R u112 (R u78 Z799 78) 112)⟩,⟨(R u32 Z1555 32),Z5358,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2336,Z6065,Z2336,Z2336⟩,⟨(R Z3260 u128 128),Z6889,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3614,Z7028,(R u68 Z172 68)⟩,⟨Z1103,Z4678,(R Z7808 u110 110),Z1103⟩,⟨(R Z1817 u103 103),Z5528,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 (R u116 Z2706 116) 124),Z6306,(R u124 (R u116 Z2706 116) 124),(R u124 (R u116 Z2706 116) 124)⟩⟩,⟨⟨(R u65 Z415 65),Z3792,Z7228,(R u65 Z415 65)⟩,⟨Z1305,Z5132,Z1305,Z1305⟩,⟨Z2030,Z5700,Z2030,Z2030⟩,⟨(R u117 Z2834 117),Z6482,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4206 u87 87),Z7402,(R u78 Z634 78)⟩,⟨(R u124 Z1435 124),(R Z5248 u87 87),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2216,Z5858,Z2216,Z2216⟩,⟨(R u57 Z3015 57),Z6715,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z895,Z4414,Z7645,Z895⟩,⟨Z1571,Z5382,Z1571,Z1571⟩,⟨(R u15 Z2414 15),Z6102,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3351,Z6914,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3359,Z6924,(R u1 Z13 1)⟩,⟨Z908,(R Z4472 u103 103),Z7652,Z908⟩,⟨(R (R Z1601 u87 87) u96 96),Z5392,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u15 Z2419 15),Z6118,(R u15 Z2419 15),(R u15 Z2419 15)⟩⟩,⟨⟨(R u1 Z180 1),Z3632,Z7044,(R u1 Z180 1)⟩,⟨Z1113,Z4692,(R Z7837 u110 110),Z1113⟩,⟨(R u4 Z1831 4),(R Z5537 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),Z6314,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3808,Z7235,(R u65 Z427 65)⟩,⟨Z1315,(R Z5138 u103 103),Z1315,Z1315⟩,⟨(R Z2055 u48 48),(R Z5709 u103 103),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z2882 u52 52),Z6498,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4216 u87 87),Z7424,(R u78 Z679 78)⟩,⟨Z1464,(R Z5256 u87 87),Z1464,Z1464⟩,⟨Z2224,Z5868,Z2224,Z2224⟩,⟨(R u121 Z3036 121),Z6725,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,Z6960,(R u65 Z31 65)⟩,⟨(R Z966 u87 87),(R Z4516 u103 103),(R Z7693 u110 110),(R Z966 u87 87)⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5429,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R (R u112 Z2505 112) u128 128),Z6174,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩⟩,⟨⟨(R Z253 u14 14),Z3684,Z7108,(R Z253 u14 14)⟩,⟨Z1137,Z4732,Z1137,Z1137⟩,⟨(R u53 Z1885 53),Z5561,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2742 117),Z6361,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z490,Z3868,Z7262,Z490⟩,⟨Z1338,Z5163,Z1338,Z1338⟩,⟨(R u121 Z2117 121),(R Z5745 u103 103),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2926 57),Z6544,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4270 u103 103),Z7454,(R u15 Z706 15)⟩,⟨Z1497,(R Z5301 u87 87),Z1497,Z1497⟩,⟨(R (R Z2265 u48 48) u60 60),Z5996,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6787,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3528,Z6983,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),Z4572,Z7738,(R u68 Z1010 68)⟩,⟨Z1724,Z5467,Z1724,Z1724⟩,⟨(R u116 Z2599 116),Z6208,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z3727,(R Z7141 u110 110),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1224,Z5080,Z1224,Z1224⟩,⟨Z1939,(R Z5655 u103 103),Z1939,Z1939⟩,⟨(R u53 Z2759 53),Z6416,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3890,Z7301,(R u4 Z554 4)⟩,⟨Z1372,(R Z5194 u87 87),Z1372,Z1372⟩,⟨Z2158,Z5779,Z2158,Z2158⟩,⟨(R u121 Z2942 121),Z6581,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4312,Z7502,(R u15 Z722 15)⟩,⟨Z1533,Z5332,Z1533,Z1533⟩,⟨(R u124 (R u112 Z2287 112) 124),Z6044,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R (R Z3207 u110 110) u128 128),Z6858,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3577,Z7009,(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),Z4620,(R Z7783 u110 110),(R u117 Z1067 117)⟩,⟨Z1765,Z5498,Z1765,Z1765⟩,⟨(R u116 Z2693 116),Z6266,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u68 Z371 68),Z3775,Z7193,(R u68 Z371 68)⟩,⟨(R u121 Z1276 121),Z5105,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z1976 u110 110),Z5678,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2807 53),Z6463,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4172,(R Z7366 u110 110),(R u68 Z590 68)⟩,⟨Z1392,(R Z5223 u87 87),Z1392,Z1392⟩,⟨(R Z2188 u110 110),Z5824,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2978 121),(R Z6640 u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4380 u103 103),Z7598,(R u65 Z849 65)⟩,⟨(R u32 Z1560 32),(R Z5365 u103 103),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2347,Z6074,Z2347,Z2347⟩,⟨(R u64 (R u32 Z3279 32) 64),(R Z6897 u110 110),(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3376,Z6929,(R u1 Z18 1)⟩,⟨Z915,Z4480,Z7660,Z915⟩,⟨(R (R Z1605 u79 79) u87 87),Z5404,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u112 Z2430 112),Z6129,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3639,Z7062,(R u65 Z207 65)⟩,⟨Z1117,Z4704,Z1117,Z1117⟩,⟨(R u68 Z1851 68),Z5542,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z6322,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z436,Z3827,(R Z7244 u110 110),Z436⟩,⟨Z1320,(R Z5146 u103 103),Z1320,Z1320⟩,⟨(R u112 Z2071 112),(R Z5717 u103 103),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u116 Z2897 116),Z6508,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4230 u87 87),(R Z7430 u110 110),(R u78 Z684 78)⟩,⟨Z1472,(R (R Z5266 u87 87) u103 103),Z1472,Z1472⟩,⟨Z2233,Z5954,Z2233,Z2233⟩,⟨(R u121 Z3040 121),Z6740,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨Z35,Z3467,(R Z6967 u110 110),Z35⟩,⟨Z970,(R Z4532 u103 103),Z7705,Z970⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5445,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6184,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z264,Z3691,Z7115,Z264⟩,⟨Z1153,(R Z5064 u87 87),Z1153,Z1153⟩,⟨(R u117 Z1907 117),Z5572,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2747 117),Z6370,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z522,Z3876,Z7272,Z522⟩,⟨Z1346,Z5170,Z1346,Z1346⟩,⟨(R u121 Z2125 121),Z5753,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),Z6549,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4280,Z7458,(R u15 Z710 15)⟩,⟨(R u32 Z1501 32),(R Z5308 u87 87),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u112 Z2269 112),Z6004,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6819,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3536,Z6992,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u116 (R u68 Z1016 68) 116),Z4586,Z7751,(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1736,Z5473,Z1736,Z1736⟩,⟨Z2611,(R Z6218 u110 110),Z2611,Z2611⟩⟩,⟨⟨(R u4 Z340 4),Z3733,Z7173,(R u4 Z340 4)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5086,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z1949,(R Z5662 u103 103),Z1949,Z1949⟩,⟨(R u53 Z2763 53),Z6426,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4126,Z7322,(R u4 Z561 4)⟩,⟨Z1376,(R Z5200 u87 87),Z1376,Z1376⟩,⟨Z2164,Z5785,Z2164,Z2164⟩,⟨Z2946,Z6590,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z728 15),Z4330,Z7516,(R u15 Z728 15)⟩,⟨(R u78 Z1543 78),Z5338,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2316,Z6053,Z2316,Z2316⟩,⟨(R u64 Z3218 64),Z6869,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3589,Z7013,(R u68 Z165 68)⟩,⟨Z1087,Z4634,(R Z7791 u110 110),Z1087⟩,⟨Z1787,Z5508,Z1787,Z1787⟩,⟨(R u116 Z2698 116),Z6284,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u68 Z378 68),Z3782,(R Z7198 u110 110),(R u68 Z378 68)⟩,⟨Z1282,Z5111,Z1282,Z1282⟩,⟨Z1986,Z5683,Z1986,Z1986⟩,⟨(R u53 Z2817 53),Z6470,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z611 15),Z4184,Z7374,(R u15 Z611 15)⟩,⟨(R u32 Z1405 32),(R Z5227 u87 87),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2194,Z5830,Z2194,Z2194⟩,⟨(R u121 Z2982 121),Z6662,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z864,Z4392,Z7633,Z864⟩,⟨Z1564,(R Z5372 u103 103),Z1564,Z1564⟩,⟨Z2365,Z6080,Z2365,Z2365⟩,⟨Z3321,Z6905,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,Z6937,(R u65 Z23 65)⟩,⟨Z935,Z4492,Z7668,Z935⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5410,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u112 Z2485 112),Z6138,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3647,Z7074,(R u65 Z214 65)⟩,⟨Z1123,Z4716,Z1123,Z1123⟩,⟨(R u68 Z1859 68),Z5549,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),Z6330,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z464,Z3833,Z7252,Z464⟩,⟨Z1328,Z5151,Z1328,Z1328⟩,⟨Z2083,(R Z5724 u103 103),Z2083,Z2083⟩,⟨(R Z2909 u128 128),Z6524,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4240 u87 87),Z7438,(R u78 Z692 78)⟩,⟨Z1476,(R Z5276 u87 87),Z1476,Z1476⟩,⟨Z2237,Z5966,Z2237,Z2237⟩,⟨(R u124 Z3088 124),Z6756,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3493,Z6973,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),(R Z4546 u103 103),(R Z7714 u110 110),(R u4 Z982 4)⟩,⟨(R u65 Z1689 65),Z5452,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6193,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z277,Z3713,(R Z7124 u110 110),Z277⟩,⟨(R u32 Z1184 32),(R Z5071 u87 87),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1924,Z5577,Z1924,Z1924⟩,⟨(R u117 Z2751 117),Z6382,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z540 u79 79),Z3880,(R Z7279 u110 110),(R Z540 u79 79)⟩,⟨Z1358,Z5181,Z1358,Z1358⟩,⟨Z2136,Z5762,Z2136,Z2136⟩,⟨(R u121 Z2934 121),(R Z6554 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4296,(R Z7464 u110 110),(R u15 Z714 15)⟩,⟨Z1507,Z5319,Z1507,Z1507⟩,⟨(R u124 Z2276 124),Z6018,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u64 Z3170 64),Z6823,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3542,(R Z6997 u110 110),(R u4 Z152 4)⟩,⟨(R u53 Z1036 53),Z4600,(R Z7763 u110 110),(R u53 Z1036 53)⟩,⟨Z1746,Z5482,Z1746,Z1746⟩,⟨(R Z2635 u52 52),Z6236,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u4 Z347 4),Z3739,Z7181,(R u4 Z347 4)⟩,⟨(R u57 Z1239 57),Z5093,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1962,Z5667,Z1962,Z1962⟩,⟨(R u117 Z2784 117),Z6440,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4144,Z7335,(R u68 Z574 68)⟩,⟨Z1381,(R Z5206 u87 87),Z1381,Z1381⟩,⟨Z2177,Z5794,Z2177,Z2177⟩,⟨(R u57 Z2954 57),Z6610,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z758,Z4354,(R Z7548 u110 110),Z758⟩,⟨(R Z1548 u96 96),Z5354,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2321,Z6061,Z2321,Z2321⟩,⟨Z3257,Z6884,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3595,Z7022,(R u68 Z169 68)⟩,⟨Z1098,Z4646,Z7803,Z1098⟩,⟨(R Z1814 u103 103),Z5524,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 (R u116 Z2703 116) 124),Z6300,(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩⟩,⟨⟨(R u1 Z389 1),Z3787,(R Z7223 u110 110),(R u1 Z389 1)⟩,⟨Z1299,Z5128,Z1299,Z1299⟩,⟨Z2001,Z5696,Z2001,Z2001⟩,⟨(R u53 Z2821 53),(R Z6478 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4196 u87 87),(R Z7392 u110 110),(R u78 Z631 78)⟩,⟨(R u124 Z1424 124),(R Z5233 u87 87),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2210,Z5837,Z2210,Z2210⟩,⟨(R u57 Z3012 57),(R Z6690 u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z885,Z4404,Z7640,Z885⟩,⟨Z1568,Z5378,Z1568,Z1568⟩,⟨Z2401,(R Z6088 u110 110),Z2401,Z2401⟩,⟨Z3337,Z6910,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3418,(R Z6942 u110 110),(R u65 Z27 65)⟩,⟨Z942,Z4506,Z7675,Z942⟩,⟨(R u32 Z1617 32),Z5417,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),Z6150,(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩⟩,⟨⟨Z228,Z3677,Z7083,Z228⟩,⟨Z1127,Z4720,Z1127,Z1127⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5555,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u117 Z2738 117),Z6338,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z473 78),Z3841,Z7258,(R u78 Z473 78)⟩,⟨Z1334,Z5156,Z1334,Z1334⟩,⟨(R u57 Z2100 57),(R Z5739 u103 103),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2918 57),Z6537,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4252 u87 87),Z7447,(R (R u78 Z701 78) u110 110)⟩,⟨Z1485,(R Z5287 u87 87),Z1485,Z1485⟩,⟨Z2241,Z5982,Z2241,Z2241⟩,⟨(R u124 (R u116 Z3098 116) 124),Z6782,(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3501,Z6977,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),Z4558,(R Z7727 u110 110),(R u68 Z1002 68)⟩,⟨(R u65 Z1700 65),(R Z5460 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2581 u52 52),Z6198,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z304,Z3722,Z7132,Z304⟩,⟨(R u32 Z1191 32),Z5076,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1933,Z5583,Z1933,Z1933⟩,⟨(R u53 Z2755 53),Z6409,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z545 u79 79),Z3884,Z7296,(R Z545 u79 79)⟩,⟨Z1367,Z5186,Z1367,Z1367⟩,⟨Z2149,Z5767,Z2149,Z2149⟩,⟨(R u121 Z2938 121),Z6572,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z718 15),Z4308,(R Z7475 u110 110),(R u15 Z718 15)⟩,⟨(R u32 Z1515 32),Z5326,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u112 Z2281 112),Z6036,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u64 Z3174 64),(R Z6835 u110 110),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3568,Z7003,(R u4 Z157 4)⟩,⟨(R u53 Z1043 53),Z4607,Z7773,(R u53 Z1043 53)⟩,⟨Z1761,Z5487,Z1761,Z1761⟩,⟨(R u116 Z2647 116),Z6254,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u68 Z361 68),Z3746,Z7189,(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),Z5100,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z1972 u110 110),Z5672,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2788 117),Z6456,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4158,Z7353,(R u68 Z583 68)⟩,⟨Z1388,(R Z5216 u87 87),Z1388,Z1388⟩,⟨(R Z2184 u110 110),Z5809,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6632,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u1 Z814 1),Z4366,(R Z7574 u110 110),(R u1 Z814 1)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5359,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R Z2342 u110 110),Z6066,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3261 u128 128),Z6892,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3615,(R Z7031 u110 110),(R u68 Z173 68)⟩,⟨Z1104,Z4680,(R Z7812 u110 110),Z1104⟩,⟨Z1818,Z5530,Z1818,Z1818⟩,⟨(R u124 (R u116 Z2707 116) 124),Z6308,(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩⟩,⟨⟨(R u65 Z418 65),Z3801,Z7229,(R u65 Z418 65)⟩,⟨Z1308,Z5133,Z1308,Z1308⟩,⟨Z2033,Z5701,Z2033,Z2033⟩,⟨(R u117 Z2843 117),Z6484,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4208 u87 87),Z7405,(R u78 Z635 78)⟩,⟨(R u124 Z1436 124),(R Z5249 u87 87),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2219,Z5859,Z2219,Z2219⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6716,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z897,Z4416,Z7646,Z897⟩,⟨(R u15 Z1572 15),Z5385,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2415,Z6106,Z2415,Z2415⟩,⟨Z3352,Z6917,Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38535 ok38535)
