import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s28280 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375457) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 1026933971449659420) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 9150593980134220103758) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501005) (lf 114362363281476) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403029131) (lf 138547525812229) (lf 10403029131) (lf 10403029131)) (node (lf 1071953480082833550) (lf 9371873825534146887724) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 981902380672499858) (lf 9372063002007264231514) (lf 981902380672499858) (lf 981902380672499858)) (lf 2007267)) (node (node (lf 1946329107) (lf 981897974504865797) (lf 1946329107) (lf 1946329107)) (node (lf 1423171021246398492) (lf 8855419035764380090414) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 123160135155916) (lf 15235334214) (lf 123160135155916) (lf 123160135155916)) (lf 1711436585663037500)) (node (node (lf 10335993998) (lf 1144040758250029158) (lf 10335993998) (lf 10335993998)) (node (lf 5973286981) (lf 9150611983537613340730) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243941) (lf 103364159832086) (lf 62129454243941) (lf 62129454243941)) (lf 3309861))) (node (node (node (lf 1597587) (lf 3359083) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 1035947767908483100) (lf 1417261) (lf 1417261)) (node (lf 1071971074416623758) (lf 9372062995410194464846) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 8523751535)) (node (node (lf 7527046280383705464964) (lf 126450682527749) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686313) (lf 9150593961442522431532) (lf 11879686313) (lf 11879686313)) (node (lf 135804250415303) (lf 9298194966416557129828) (lf 135804250415303) (lf 135804250415303)) (lf 2040053)) (node (node (lf 2214797335) (lf 1026938369496236037) (lf 2214797335) (lf 2214797335)) (node (lf 1441952) (lf 9298194936729743179822) (lf 1441952) (lf 1441952)) (node (lf 1843297) (lf 6493992581253686394892) (lf 1843297) (lf 1843297)) (lf 3195139)) (node (node (lf 2885984291) (lf 1144052852877934716) (lf 2885984291) (lf 2885984291)) (node (lf 5302231115) (lf 9150512914241415659596) (lf 5302231115) (lf 5302231115)) (node (lf 128108608659657) (lf 103364830920736) (lf 128108608659657) (lf 128108608659657)) (lf 3162419))) (node (node (node (lf 1237127) (lf 3506547) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 1117019159478976540) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 9150611998930776129622) (lf 123709085573325) (lf 123709085573325)) (lf 17114718415)) (node (node (lf 2214731791) (lf 1116988373152940039) (lf 2214731791) (lf 2214731791)) (node (lf 134153036398740) (lf 8043618181331607306286) (lf 134153036398740) (lf 134153036398740)) (node (lf 66526963769431) (lf 9372081028500401651824) (lf 66526963769431) (lf 66526963769431)) (lf 17114783959)) (node (node (lf 32437539397643) (lf 1026940568519524357) (lf 32437539397643) (lf 32437539397643)) (node (lf 97926681079912863791333380) (lf 9371864826031473524794) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843875) (lf 127552744914956) (lf 843875) (lf 843875)) (lf 3260685)) (node (node (lf 15369347237) (lf 963865983540641820) (lf 15369347237) (lf 15369347237)) (node (lf 14698504387) (lf 8855446073854818779212) (lf 14698504387) (lf 14698504387)) (node (lf 909421) (lf 11140579366) (lf 909421) (lf 909421)) (lf 3211591))) (node (node (node (lf 1384583) (lf 3539325) (lf 1384583) (lf 1384583)) (node (lf 34637770711055) (lf 8264979109117012951084) (lf 34637770711055) (lf 34637770711055)) (node (lf 8265082710607389065360) (lf 9150593986731289870426) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1085498367919390896)) (node (node (lf 11879587985) (lf 1116994970222804997) (lf 11879587985) (lf 11879587985)) (node (lf 34638576115739) (lf 8043708253324154880046) (lf 34638576115739) (lf 34638576115739)) (node (lf 9150593986187843141784) (lf 1022420480244023328) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 136905708437720)) (node (node (lf 33537051025421) (lf 1035953265466703877) (lf 33537051025421) (lf 33537051025421)) (node (lf 127008023060679) (lf 9371909862027747311674) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074083391570215076) (lf 84672327663636) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326231)) (node (node (lf 2751782949) (lf 1080966172666970140) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301381) (lf 9372081008709192351820) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958091) (lf 14496235576) (lf 1958091) (lf 1958091)) (lf 3473749)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 3959775267) (lf 1135020364117164060) (lf 3959775267) (lf 3959775267)) (node (lf 43435743043599) (lf 8855464089352839921742) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980517101) (lf 114362497499206) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476787339) (lf 95666571690012) (lf 11476787339) (lf 11476787339)) (node (lf 26941189365777) (lf 8486466138791496826924) (lf 26941189365777) (lf 26941189365777)) (node (lf 1531272257321074708) (lf 9150612004428334268512) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 2056403)) (node (node (lf 1237015) (lf 1117005965339246597) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 8412724199592309817390) (lf 12685107373) (lf 12685107373)) (node (lf 6510305367) (lf 15235481688) (lf 6510305367) (lf 6510305367)) (lf 1139548160517701820)) (node (node (lf 1297054836503805968) (lf 1135039056419192944) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 7047159881) (lf 9150620990736868098106) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243881) (lf 14765178902) (lf 62129454243881) (lf 62129454243881)) (lf 3309863))) (node (node (node (lf 172037) (lf 3506539) (lf 172037) (lf 172037)) (node (lf 33538124849165) (lf 1144034160575987740) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843434573) (lf 8855419057754612645974) (lf 62127843434573) (lf 62127843434573)) (lf 7449927759)) (node (node (lf 25839664226315) (lf 918828887084204037) (lf 25839664226315) (lf 25839664226315)) (node (lf 16174686377) (lf 9150611975841031946284) (lf 16174686377) (lf 16174686377)) (node (lf 135804116066455) (lf 9372026978707803340900) (lf 135804116066455) (lf 135804116066455)) (lf 2023543)) (node (node (lf 3825410069) (lf 1080981565829988357) (lf 3825410069) (lf 3825410069)) (node (lf 13356277955) (lf 9372026949020989390894) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 990895281510252556) (lf 53332287299617) (lf 53332287299617)) (lf 3449251)) (node (node (lf 11476983971) (lf 927836086473162780) (lf 11476983971) (lf 11476983971)) (node (lf 5302214723) (lf 8265105227498765598796) (lf 5302214723) (lf 5302214723)) (node (lf 136905372803301) (lf 118757993938976) (lf 136905372803301) (lf 136905372803301)) (lf 3277113))) (node (node (node (lf 204807) (lf 3424633) (lf 204807) (lf 204807)) (node (lf 103915460010125) (lf 1135039055815114780) (lf 103915460010125) (lf 103915460010125)) (node (lf 132505178595529) (lf 9150621006130030886998) (lf 132505178595529) (lf 132505178595529)) (lf 1974385)) (node (node (lf 3288473613) (lf 963872583899070522) (lf 3288473613) (lf 3288473613)) (node (lf 2015382) (lf 8855274920576303972398) (lf 2015382) (lf 2015382)) (node (lf 8120901705) (lf 1022420478901846028) (lf 8120901705) (lf 8120901705)) (lf 2023639)) (node (node (lf 14698111123) (lf 1117012562409111559) (lf 14698111123) (lf 14698111123)) (node (lf 8412634141899923931268) (lf 8486430117691059191866) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859747) (lf 90169483231246) (lf 1859747) (lf 1859747)) (lf 3260687)) (node (node (lf 88859811084653856798556166) (lf 1035923578652311580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 9150611993433217990732) (lf 44535388921869) (lf 44535388921869)) (node (lf 909411) (lf 11811668016) (lf 909411) (lf 909411)) (lf 3391821))) (node (node (node (lf 1253521) (lf 3441023) (lf 1253521) (lf 1253521)) (node (lf 91277957943849737030778894) (lf 9150422824656682041388) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8855446076609772716176) (lf 8855464095949909688410) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 958547)) (node (node (lf 1543675923) (lf 963882476215304199) (lf 1543675923) (lf 1543675923)) (node (lf 94905178115550791936065562) (lf 9371873826633658515502) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696388194831515674) (lf 15235022880) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1040507)) (node (node (lf 33537050976269) (lf 1135032458745249797) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023109831) (lf 8855419042361449857082) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798886) (lf 96766955749396) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391773)) (node (node (lf 3288670245) (lf 927853678659469340) (lf 3288670245) (lf 3288670245)) (node (lf 130306155323533) (lf 8486466157483194499150) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056395) (lf 107764756545596) (lf 2056395) (lf 2056395)) (lf 3178841)))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (node (lf 12550774955) (lf 1026938369496236060) (lf 12550774955) (lf 12550774955)) (node (lf 131405666967751) (lf 8855473096552094679118) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906676941) (lf 14765654096) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 113254932381701) (lf 1155085) (lf 1155085)) (node (lf 62125695672337) (lf 8265123224305089069100) (lf 62125695672337) (lf 62125695672337)) (node (lf 1531287650886516756) (lf 9371981940512506298464) (lf 1531287650886516756) (lf 1531287650886516756)) (lf 8389599349)) (node (node (lf 1252047976952643590) (lf 1135020364855738446) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 16980091053) (lf 9371954891426951331886) (lf 16980091053) (lf 16980091053)) (node (lf 8523620439) (lf 78074720927756) (lf 8523620439) (lf 8523620439)) (lf 8523735103)) (node (node (lf 1319065) (lf 1135043454465704056) (lf 1319065) (lf 1319065)) (node (lf 15638012103) (lf 9298239979323086733370) (lf 15638012103) (lf 15638012103)) (node (lf 62129454227529) (lf 96767358402586) (lf 62129454227529) (lf 62129454227529)) (lf 3506477))) (node (node (node (lf 1220741) (lf 3408241) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651596) (lf 1135030259721961500) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843418185) (lf 8412724221582542372950) (lf 62127843418185) (lf 62127843418185)) (lf 7449731119)) (node (node (lf 9961593105863934074886) (lf 1035922479140667397) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3959840787) (lf 9150666019036560490540) (lf 3959840787) (lf 3959840787)) (node (lf 9076770979996205891734) (lf 9150666050922397696102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8523800679)) (node (node (lf 5973155865) (lf 1117010364392734806) (lf 5973155865) (lf 5973155865)) (node (lf 14161600707) (lf 7600977394952135344186) (lf 14161600707) (lf 14161600707)) (node (lf 123709890896033) (lf 1044912086343729164) (lf 123709890896033) (lf 123709890896033)) (lf 3211529)) (node (node (lf 88255274378863047984037892) (lf 1026915279751708700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107521035) (lf 9150548943038434689100) (lf 6107521035) (lf 6107521035)) (node (lf 136905372803273) (lf 103365099356196) (lf 136905372803273) (lf 136905372803273)) (lf 3473723))) (node (node (node (lf 335877) (lf 3187075) (lf 335877) (lf 335877)) (node (lf 8707709974640019669132) (lf 1144052852273938460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 9298239994716249522262) (lf 123709085556937) (lf 123709085556937)) (lf 13577312605488510992432)) (node (node (lf 5436219409) (lf 1035930175722176517) (lf 5436219409) (lf 5436219409)) (node (lf 1405189058262794264) (lf 7600977388355065577518) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 136904298930391) (lf 16845488142) (lf 136904298930391) (lf 136904298930391)) (lf 13872496543863466164312)) (node (node (lf 120409073868947) (lf 1117015860944044037) (lf 120409073868947) (lf 120409073868947)) (node (lf 1630279) (lf 9371873833230728282170) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 103363622961166) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227925)) (node (node (lf 11745435815) (lf 1144009971319816220) (lf 11745435815) (lf 11745435815)) (node (lf 100344827885064449117683724) (lf 9150621000632472748108) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 614443) (lf 114361021104176) (lf 614443) (lf 614443)) (lf 3539277))) (node (node (node (lf 1646745) (lf 113258757996549) (lf 1646745) (lf 1646745)) (node (lf 131403519221927) (lf 8855355984270085161004) (lf 131403519221927) (lf 131403519221927)) (node (lf 680003) (lf 8855473103149164445786) (lf 680003) (lf 680003)) (lf 974899)) (node (node (lf 3422773267) (lf 1035940071326973957) (lf 3422773267) (lf 3422773267)) (node (lf 1126003273486385306) (lf 8486466139891008454702) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1126020867820241050) (lf 11811971120) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2089211)) (node (node (lf 10478020867438799912972) (lf 1144039658738401380) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8486466157489772093574) (lf 8412724206189379584058) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805324288199) (lf 9932619796) (lf 135805324288199) (lf 135805324288199)) (lf 3522845)) (node (node (lf 7046832169) (lf 1026932871938015260) (lf 7046832169) (lf 7046832169)) (node (lf 8117504253868195217548) (lf 9371909873022863589454) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 118759872987196) (lf 1941613) (lf 1941613)) (lf 3359067)))) (node (node (node (node (lf 1204363) (lf 3408231) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 1135024762163740700) (lf 11745452171) (lf 11745452171)) (node (lf 131405532684431) (lf 9150666037728258162766) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906480301) (lf 15571058792) (lf 15906480301) (lf 15906480301))) (node (node (lf 80999653353768227677749252) (lf 119852807454725) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030849709) (lf 9298140892434703007788) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973401623) (lf 9372063005305799114848) (lf 5973401623) (lf 5973401623)) (lf 1024117)) (node (node (lf 14429642899) (lf 1008923970718318597) (lf 14429642899) (lf 14429642899)) (node (lf 12617908384) (lf 9298185929530488422446) (lf 12617908384) (lf 12617908384)) (node (lf 8523571279) (lf 84671790792716) (lf 8523571279) (lf 8523571279)) (lf 17114808566)) (node (node (lf 1843361) (lf 1144050653250650119) (lf 1843361) (lf 1843361)) (node (lf 14564335817) (lf 9372080998813587701818) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642313) (lf 90170691190816) (lf 66528037642313) (lf 66528037642313)) (lf 3457327))) (node (node (node (lf 188423) (lf 3506545) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 1117018059967332380) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901283135817486237712) (lf 9298167937122211463254) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16175194287)) (node (node (lf 13892968591) (lf 1026916379263352837) (lf 13892968591) (lf 13892968591)) (node (lf 12617810068) (lf 9372062976718496792620) (lf 12617810068) (lf 12617810068)) (node (lf 6510288983) (lf 9372063008604333998182) (lf 6510288983) (lf 6510288983)) (lf 16712130791)) (node (node (lf 10805780629) (lf 1135024762902249558) (lf 10805780629) (lf 10805780629)) (node (lf 6778560579) (lf 8486421110491804434490) (lf 6778560579) (lf 6778560579)) (node (lf 123709823844512) (lf 107761535320076) (lf 123709823844512) (lf 123709823844512)) (lf 3326217)) (node (node (lf 15369281699) (lf 1135001672419213340) (lf 15369281699) (lf 15369281699)) (node (lf 13758980235) (lf 8855419052257054507084) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 118758262374436) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3350935))) (node (node (node (lf 598033) (lf 3416479) (lf 598033) (lf 598033)) (node (lf 34637904994343) (lf 8855220876281263800364) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178579089) (lf 9372081014206750490710) (lf 132505178579089) (lf 132505178579089)) (lf 132506789224625)) (node (node (lf 14026940559) (lf 1080966172666970117) (lf 14026940559) (lf 14026940559)) (node (lf 34638710399027) (lf 8855355985369596788782) (lf 34638710399027) (lf 34638710399027)) (node (lf 1117015867454570696) (lf 1022425977131155478) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905775456473)) (node (node (lf 18143888236557) (lf 1135030260326170720) (lf 18143888236557) (lf 18143888236557)) (node (lf 98530627489893313900199942) (lf 8486466146488078221370) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 114358739402766) (lf 128108474179749) (lf 128108474179749)) (lf 3211543)) (node (node (lf 15503515811) (lf 981886979388424220) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082885) (lf 9298239989218691383372) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941707) (lf 12616958008) (lf 1941707) (lf 1941707)) (lf 3342673))) (node (node (node (lf 1812045835) (lf 126452897726469) (lf 1812045835) (lf 1812045835)) (node (lf 792729753094504590) (lf 8412643133699505373228) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14430134467) (lf 9150666044325327929434) (lf 14430134467) (lf 14430134467)) (lf 679987)) (node (node (lf 10403111059) (lf 1135019265209892940) (lf 10403111059) (lf 10403111059)) (node (lf 33539064438813) (lf 9371909855430677545006) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890977997) (lf 16845865020) (lf 123709890977997) (lf 123709890977997)) (lf 1711436586065756268)) (node (node (lf 10403111055) (lf 1135033558256893957) (lf 10403111055) (lf 10403111055)) (node (lf 5436416071) (lf 9298167921729048674362) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394278) (lf 14765162516) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277089)) (node (node (lf 15637749927) (lf 1144026463994478620) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898083468) (lf 8855419053356566134862) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194605) (lf 14496235582) (lf 7584194605) (lf 7584194605)) (lf 3490139))))) (node (node (node (node (node (lf 548869) (lf 3440993) (lf 548869) (lf 548869)) (node (lf 3154485291) (lf 1035941170838618140) (lf 3154485291) (lf 3154485291)) (node (lf 7449747535) (lf 9298167932724164952142) (lf 7449747535) (lf 7449747535)) (node (lf 8389500973) (lf 118760409858116) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476770955) (lf 139647037456389) (lf 11476770955) (lf 11476770955)) (node (lf 1071952929991475342) (lf 8043744281021662281772) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5973368901) (lf 9372081016405773746266) (lf 5973368901) (lf 5973368901)) (lf 2007251)) (node (node (lf 1946361877) (lf 1035941170838618117) (lf 1946361877) (lf 1946361877)) (node (lf 1548475) (lf 9150566940944269787182) (lf 1548475) (lf 1548475)) (node (lf 138553499295962) (lf 15235416144) (lf 138553499295962) (lf 138553499295962)) (lf 1139548161054703836)) (node (node (lf 1318945) (lf 1117024657909678192) (lf 1318945) (lf 1318945)) (node (lf 7047028805) (lf 9298185936127558189114) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 108861718052886) (lf 66527500755045) (lf 66527500755045)) (lf 3326245))) (node (node (node (lf 1597603) (lf 3391851) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 1080983764853276700) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071970524325265550) (lf 9372081009808703979598) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 7584211023)) (node (node (lf 918828891447050372) (lf 136347495137285) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879686289) (lf 9371954890327439704108) (lf 11879686289) (lf 11879686289)) (node (lf 119311441649815) (lf 9371981942711529554020) (lf 119311441649815) (lf 119311441649815)) (lf 16980549861)) (node (node (lf 3825410071) (lf 1026938371845161046) (lf 3825410071) (lf 3825410071)) (node (lf 12617908384) (lf 9371981913024715604014) (lf 12617908384) (lf 12617908384)) (node (lf 6510288977) (lf 747674508118507532) (lf 6510288977) (lf 6510288977)) (lf 3227907)) (node (node (lf 3422855203) (lf 783720896249823260) (lf 3422855203) (lf 3422855203)) (node (lf 5167996995) (lf 9298086866831360507980) (lf 5167996995) (lf 5167996995)) (node (lf 136905372803303) (lf 10737926176) (lf 136905372803303) (lf 136905372803303)) (lf 3178809))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 1135033558256893980) (lf 130304007577765) (lf 130304007577765)) (node (lf 132505178595533) (lf 9298185951520720978006) (lf 132505178595533) (lf 132505178595533)) (lf 17114718383)) (node (node (lf 3288473615) (lf 1144009971319816197) (lf 3288473615) (lf 3288473615)) (node (lf 16577257623) (lf 8264979110216524578862) (lf 16577257623) (lf 16577257623)) (node (lf 66526426882121) (lf 9372081032898448162936) (lf 66526426882121) (lf 66526426882121)) (lf 2089207)) (node (node (lf 50031738724379) (lf 1035947767908483077) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311491) (lf 7896134307331279798330) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876195) (lf 81373390077966) (lf 1876195) (lf 1876195)) (lf 3162383)) (node (node (lf 8412490009117514285188) (lf 981880382318559260) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698504331) (lf 9150593979034708475980) (lf 14698504331) (lf 14698504331)) (node (lf 893027) (lf 11811618864) (lf 893027) (lf 893027)) (lf 3260743))) (node (node (node (lf 1646727) (lf 3359103) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169894) (lf 8412553061706957799468) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8855378520966094717072) (lf 9298167939321234718810) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1085498367650955440)) (node (node (lf 14027071633) (lf 1135009369739460666) (lf 14027071633) (lf 14027071633)) (node (lf 34638576050203) (lf 8412643134799017001006) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117015867454455960) (lf 891800693793931296) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 136905708339416)) (node (node (lf 18143888187405) (lf 1080989262411497477) (lf 18143888187405) (lf 18143888187405)) (node (lf 118211393151171) (lf 8265123232001670463546) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892455) (lf 6493974571253223391252) (lf 1892455) (lf 1892455)) (lf 3244315)) (node (node (lf 3288670247) (lf 1116994970222805020) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 8043744299713359953998) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958059) (lf 1802296) (lf 1958059) (lf 1958059)) (lf 3490133)))) (node (node (node (node (lf 548883) (lf 3375461) (lf 548883) (lf 548883)) (node (lf 3959775243) (lf 1144027563506122780) (lf 3959775243) (lf 3959775243)) (node (lf 7449731143) (lf 9150611994532729618510) (lf 7449731143) (lf 7449731143)) (node (lf 16175177933) (lf 118760544075846) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624270987) (lf 102258473926661) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688749) (lf 8855401020266358947884) (lf 62125695688749) (lf 62125695688749)) (node (lf 1531287650886631444) (lf 9371972933313251541088) (lf 1531287650886631444) (lf 1531287650886631444)) (lf 1859795)) (node (node (lf 1252013892092182534) (lf 1117005965339246599) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 16980091067) (lf 8855446057362144362542) (lf 16980091067) (lf 16980091067)) (node (lf 6510305359) (lf 1859804) (lf 6510305359) (lf 6510305359)) (lf 9335178535360133824700)) (node (node (lf 10625756950164750401552) (lf 1144046255204073477) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13490512069) (lf 9298194943326812946490) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755017) (lf 127553416003606) (lf 66527500755017) (lf 66527500755017)) (lf 3375405))) (node (node (node (lf 303109) (lf 3539307) (lf 303109) (lf 303109)) (node (lf 90671650296583557193433100) (lf 1026943867054456860) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 62128917192783) (lf 9150566962934502342742) (lf 62128917192783) (lf 62128917192783)) (lf 7449927727)) (node (node (lf 9961448974183116652550) (lf 981879282806915077) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174686353) (lf 9298185928430976794668) (lf 16174686353) (lf 16174686353)) (node (lf 1108004270019068102) (lf 9298276031209849946212) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 8523817079)) (node (node (lf 5972893717) (lf 1080981565829988359) (lf 5972893717) (lf 5972893717)) (node (lf 13624713411) (lf 9298276001523035996206) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401054597152) (lf 103363488743436) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3514795)) (node (node (lf 1017906985415508131) (lf 963864884028997660) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 6107553867) (lf 8412679180088710447180) (lf 6107553867) (lf 6107553867)) (node (lf 132506789388489) (lf 14765260832) (lf 132506789388489) (lf 132506789388489)) (lf 3309881))) (node (node (node (lf 335879) (lf 3449251) (lf 335879) (lf 335879)) (node (lf 8707709976289488486564) (lf 1144046255204073500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132506252353743) (lf 9298194958719975735382) (lf 132506252353743) (lf 132506252353743)) (lf 62129856913489)) (node (node (lf 5435957261) (lf 981886979388424197) (lf 5435957261) (lf 5435957261)) (node (lf 16510140566) (lf 9150422825756193669166) (lf 16510140566) (lf 16510140566)) (node (lf 8120901657) (lf 15234859020) (lf 8120901657) (lf 8120901657)) (lf 2039929)) (node (node (lf 12550627467) (lf 1135026961187028997) (lf 12550627467) (lf 12550627467)) (node (lf 1026930679425286276) (lf 8855364999165921312826) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 91268994875406) (lf 1876069) (lf 1876069)) (lf 3326223)) (node (node (lf 10847144907794660253702) (lf 1080959575597105180) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 44535388872717) (lf 9298185946023162839116) (lf 44535388872717) (lf 44535388872717)) (node (lf 909387) (lf 7969876242132420296752) (lf 909387) (lf 909387)) (lf 3440973))) (node (node (node (lf 1384593) (lf 3473791) (lf 1384593) (lf 1384593)) (node (lf 97318524510375) (lf 9371783753541599313964) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 9150612001129799385178) (lf 1728595) (lf 1728595)) (lf 958515)) (node (node (lf 1812111379) (lf 963882479503720524) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124557991190806554) (lf 8043744282121173909550) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 121510733439131) (lf 15235055652) (lf 121510733439131) (lf 121510733439131)) (lf 1007707)) (node (node (lf 10478020867438799962132) (lf 1144039658134208517) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 7896134315035445444742) (lf 9150566947541339553850) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563297027211302) (lf 9932570644) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440925)) (node (node (lf 3825541157) (lf 963882476215304220) (lf 3825541157) (lf 3825541157)) (node (lf 121509793800333) (lf 8855401038958056620110) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056363) (lf 108864268189756) (lf 2056363) (lf 2056363)) (lf 3227993)))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 1035945568885194780) (lf 11611234443) (lf 11611234443)) (node (lf 114912858267791) (lf 9150621001731984375886) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676909) (lf 127557308317776) (lf 15906676909) (lf 15906676909))) (node (node (lf 15944059559947) (lf 113254932381703) (lf 15944059559947) (lf 15944059559947)) (node (lf 11215841098488869093392) (lf 8412697176895033917484) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761367) (lf 9150666047623862812768) (lf 1761367) (lf 1761367)) (lf 8121131109)) (node (node (lf 1253527) (lf 1144027563506122757) (lf 1253527) (lf 1253527)) (node (lf 16980091053) (lf 8486529190285791756334) (lf 16980091053) (lf 16980091053)) (node (lf 8523620431) (lf 6493920523659648335884) (lf 8523620431) (lf 8523620431)) (lf 14093884496544902529086)) (node (node (lf 15100813465) (lf 1135043454599921784) (lf 15100813465) (lf 15100813465)) (node (lf 14027399365) (lf 9372026955618059157562) (lf 14027399365) (lf 14027399365)) (node (lf 62129454227497) (lf 10335223834) (lf 62129454227497) (lf 62129454227497)) (lf 3522861))) (node (node (node (lf 1351813) (lf 3441009) (lf 1351813) (lf 1351813)) (node (lf 90673421238057828838834188) (lf 1144037459110920220) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192781) (lf 8486511197877514797142) (lf 62128917192781) (lf 62128917192781)) (lf 16175194343)) (node (node (lf 13892722831) (lf 1116987273641295877) (lf 13892722831) (lf 13892722831)) (node (lf 1378133375235407890) (lf 9298239971626505338924) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 1108004270018969750) (lf 9298240003512342544486) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 8523800663)) (node (node (lf 10268893333) (lf 1135024762163740677) (lf 10268893333) (lf 10268893333)) (node (lf 8338874188302428700867) (lf 7896125300132025040954) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709622460577) (lf 9395748876) (lf 123709622460577) (lf 123709622460577)) (lf 3227913)) (node (node (lf 10773348921001831055364) (lf 1035922479140667420) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893214411) (lf 9298122895628379537484) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803241) (lf 11006361636) (lf 136905372803241) (lf 136905372803241)) (lf 3506491))) (node (node (node (lf 598021) (lf 3219847) (lf 598021) (lf 598021)) (node (lf 8707709976289488437388) (lf 7600842279266732589100) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178579145) (lf 9372026971011221946454) (lf 132505178579145) (lf 132505178579145)) (lf 13577312605488510795824)) (node (node (lf 9731956877) (lf 1035930177802911802) (lf 9731956877) (lf 9731956877)) (node (lf 1405189058262794264) (lf 7896125293534955274286) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 123709622509721) (lf 1022405086275698708) (lf 123709622509721) (lf 123709622509721)) (lf 13872496543863466164280)) (node (node (lf 120409073868939) (lf 1117015861816655968) (lf 120409073868939) (lf 120409073868939)) (node (lf 56630151028807) (lf 8043744288718243676218) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598382910851810972958756) (lf 9529966606) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3277077)) (node (node (lf 15503532199) (lf 918836583665713180) (lf 15503532199) (lf 15503532199)) (node (lf 12249124497688531386380) (lf 9298194953222417596492) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 109412288176133264657432618) (lf 118759067680816) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3178833))) (node (node (node (lf 1646761) (lf 117656804573189) (lf 1646761) (lf 1646761)) (node (lf 131403519221903) (lf 9298077842039919706156) (lf 131403519221903) (lf 131403519221903)) (node (lf 679955) (lf 9150621008329054142554) (lf 679955) (lf 679955)) (lf 1007667)) (node (node (lf 10134659219) (lf 1080976068271767557) (lf 10134659219) (lf 10134659219)) (node (lf 1126003273486385306) (lf 8855401021365870575662) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1126020867820175514) (lf 11812167728) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2056411)) (node (node (lf 10805797015) (lf 1080990361923141637) (lf 10805797015) (lf 10805797015)) (node (lf 8486466157489704943750) (lf 8486511182484352008250) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608413863) (lf 107762072190996) (lf 128108608413863) (lf 128108608413863)) (lf 3178785)) (node (node (lf 7046897705) (lf 1080976068271767580) (lf 7046897705) (lf 7046897705)) (node (lf 8707800064226900869260) (lf 8265123242996786741326) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194661) (lf 14765490236) (lf 7584194661) (lf 7584194661)) (lf 3391835)))) (node (node (node (node (lf 1335435) (lf 3424615) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 1144031961552699420) (lf 12550758563) (lf 12550758563)) (node (lf 1071971074416656582) (lf 9298239990318203011150) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 9298240007367613317292)) (node (node (lf 81000833945388945089052676) (lf 123151744991239) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702697) (lf 9371927868729675431980) (lf 11879702697) (lf 11879702697)) (node (lf 48934106488855) (lf 9372081019704308629600) (lf 48934106488855) (lf 48934106488855)) (lf 958565)) (node (node (lf 14429642899) (lf 1008923973201428566) (lf 14429642899) (lf 14429642899)) (node (lf 1540272) (lf 9371972905825460846638) (lf 1540272) (lf 1540272)) (node (lf 8523538511) (lf 6493974566855176880140) (lf 8523538511) (lf 8523538511)) (lf 17114808558)) (node (node (lf 15100813457) (lf 1144050653854679160) (lf 15100813457) (lf 15100813457)) (node (lf 15638077641) (lf 7896134317226884448332) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642281) (lf 91270202834976) (lf 66528037642281) (lf 66528037642281)) (lf 3211569))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 1135032458745249820) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298454544) (lf 9371954913417183887446) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17114718439)) (node (node (lf 7600842263877932630150) (lf 1035923578652311557) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16376103076) (lf 9372080991117006307372) (lf 16376103076) (lf 16376103076)) (node (lf 5973401673) (lf 9372081023002843512934) (lf 5973401673) (lf 5973401673)) (lf 16712130775)) (node (node (lf 14563877013) (lf 1144031961552699397) (lf 14563877013) (lf 14563877013)) (node (lf 5167980613) (lf 8855355991966666555450) (lf 5167980613) (lf 5167980613)) (node (lf 123709823778976) (lf 114358605185036) (lf 123709823778976) (lf 123709823778976)) (lf 3490059)) (node (node (lf 11611218085) (lf 1144008871808172060) (lf 11611218085) (lf 11611218085)) (node (lf 13893198019) (lf 9150566957436944203852) (lf 13893198019) (lf 13893198019)) (node (lf 9150634525732254580904) (lf 96768163708966) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3547567))) (node (node (node (lf 598057) (lf 3441021) (lf 598057) (lf 598057)) (node (lf 26941189316623) (lf 9150368781461153497132) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353737) (lf 8412724223781565628506) (lf 132506252353737) (lf 132506252353737)) (lf 1085498367919587536)) (node (node (lf 10805715085) (lf 1080966174076698682) (lf 10805715085) (lf 10805715085)) (node (lf 34638710399003) (lf 9150503890549486485550) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008925627905540248) (lf 1022435872735952918) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 136905641238745)) (node (node (lf 33537319477275) (lf 1135030260460388448) (lf 33537319477275) (lf 33537319477275)) (node (lf 98531217785703672605851654) (lf 8855401027962940342330) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229124) (lf 118756785979406) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227927)) (node (node (lf 15503581351) (lf 1008908577555300380) (lf 15503581351) (lf 15503581351)) (node (lf 121510062301387) (lf 9372026965513663807564) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941675) (lf 507960) (lf 1941675) (lf 1941675)) (lf 3375445))) (node (node (node (lf 1812062219) (lf 131950455947269) (lf 1812062219) (lf 1812062219)) (node (lf 1071953480082866342) (lf 8855364991469339918380) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14430134419) (lf 9298239996915272777818) (lf 14430134419) (lf 14430134419)) (lf 111830139851395718072385586)) (node (node (lf 14161207443) (lf 1144026463994478597) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860077) (lf 8265123225404600696878) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218715) (lf 15235317828) (lf 139103322218715) (lf 139103322218715)) (lf 14020088513050675347516)) (node (node (lf 10738679958) (lf 1144040757645852677) (lf 10738679958) (lf 10738679958)) (node (lf 5973286983) (lf 9371954898024021098554) (lf 5973286983) (lf 5973286983)) (node (lf 9076843046387410583718) (lf 127553281785876) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178789)) (node (node (lf 11879653541) (lf 963883575726948380) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 9150566958536455831630) (lf 1695823) (lf 1695823)) (node (lf 8389501029) (lf 1802302) (lf 8389501029) (lf 8389501029)) (lf 3539291))))) (node (node (node (node (node (lf 155659) (lf 3473761) (lf 155659) (lf 155659)) (node (lf 3959791659) (lf 1080977167783411740) (lf 3959791659) (lf 3959791659)) (node (lf 5436465167) (lf 9371954909019137376334) (lf 5436465167) (lf 5436465167)) (node (lf 7315497005) (lf 1044956072983199812) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624254603) (lf 94560953008133) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 8265105209906579554348) (lf 1450033) (lf 1450033)) (node (lf 5973254165) (lf 8486529217773582450784) (lf 5973254165) (lf 5973254165)) (lf 2023651)) (node (node (lf 10182728842672787832836) (lf 1080977167783411717) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685107373) (lf 9298140893534214635566) (lf 12685107373) (lf 12685107373)) (node (lf 138553297944780) (lf 1044959922616074328) (lf 138553297944780) (lf 138553297944780)) (lf 1139548161054703804)) (node (node (lf 53328528777241) (lf 1117024657037197319) (lf 53328528777241) (lf 53328528777241)) (node (lf 5973352521) (lf 9371972912422530613306) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642343) (lf 114359276273686) (lf 66528037642343) (lf 66528037642343)) (lf 3162407))) (node (node (node (lf 7158066364012550996100) (lf 3441003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 1117012562409111580) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 8265123247394833252438) (lf 1712209) (lf 1712209)) (lf 7584210991)) (node (node (lf 918828891648401540) (lf 139646432673797) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16174686381) (lf 8486529189186280128556) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415255) (lf 9150666049822886068324) (lf 135804250415255) (lf 135804250415255)) (lf 2072821)) (node (node (lf 5972893719) (lf 1035945568885194757) (lf 5972893719) (lf 5972893719)) (node (lf 1597507) (lf 9150666020136072118318) (lf 1597507) (lf 1597507)) (node (lf 6510288929) (lf 96766418878476) (lf 6510288929) (lf 6510288929)) (lf 3293443)) (node (node (lf 11208532131) (lf 837764092583575580) (lf 11208532131) (lf 11208532131)) (node (lf 6107537483) (lf 9371873843126332932172) (lf 6107537483) (lf 6107537483)) (node (lf 132506789404873) (lf 107762877497376) (lf 132506789404873) (lf 132506789404873)) (lf 3211577))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 1144040757645852700) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858316945) (lf 9371972927815693402198) (lf 114912858316945) (lf 114912858316945)) (lf 16040714415)) (node (node (lf 5435957263) (lf 927843786745823290) (lf 5435957263) (lf 5435957263)) (node (lf 1360022) (lf 8412553062806469427246) (lf 1360022) (lf 1360022)) (node (lf 66526426882073) (lf 1022398488668962828) (lf 66526426882073) (lf 66526426882073)) (lf 16577781975)) (node (node (lf 10404368996933625331722) (lf 1080983764853276677) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 125907840344261) (lf 8043708259921224646714) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892579) (lf 82472901722126) (lf 1892579) (lf 1892579)) (lf 3211535)) (node (node (lf 1368103) (lf 1008901980485435420) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 8486529206778466173004) (lf 1679437) (lf 1679437)) (node (lf 893003) (lf 103365904662576) (lf 893003) (lf 893003)) (lf 3342663))) (node (node (node (lf 1253509) (lf 3383707) (lf 1253509) (lf 1253509)) (node (lf 91277957880799342247591950) (lf 8486340038001930223660) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8855446076609906966672) (lf 9371954915616207143002) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1085497268139327664)) (node (node (lf 14027202705) (lf 927853678659469317) (lf 14027202705) (lf 14027202705)) (node (lf 94905178124558541550665770) (lf 9150512897748741242926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 1022425977802244128) (lf 1794139) (lf 1794139)) (lf 136905574121688)) (node (node (lf 33537319477269) (lf 1117018059967332357) (lf 33537319477269) (lf 33537319477269)) (node (lf 127007486173379) (lf 8412697184591615311930) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273252903) (lf 720657307998093332) (lf 57731273252903) (lf 57731273252903)) (lf 3277083)) (node (node (lf 3825541159) (lf 1135009369000722460) (lf 3825541159) (lf 3825541159)) (node (lf 130306960662733) (lf 8265105228598277226574) (lf 130306960662733) (lf 130306960662733)) (node (lf 1859787) (lf 12616974396) (lf 1859787) (lf 1859787)) (lf 3539285)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 11745468587) (lf 981902372551442460) (lf 11745468587) (lf 11745468587)) (node (lf 5302181903) (lf 9298185947122674466894) (lf 5302181903) (lf 5302181903)) (node (lf 16175177901) (lf 127556637229126) (lf 16175177901) (lf 16175177901))) (node (node (lf 13624369291) (lf 102258473926663) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688745) (lf 9298122878036193493036) (lf 62125695688745) (lf 62125695688745)) (node (lf 12544308436063285182484) (lf 8855473106447699329120) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 1126035163149254866)) (node (node (lf 10256777027746147745798) (lf 1135020364117164037) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548461) (lf 9150593962542034059310) (lf 1548461) (lf 1548461)) (node (lf 8523620443) (lf 2056412) (lf 8523620443) (lf 8523620443)) (lf 2089087)) (node (node (lf 1297089471455625232) (lf 1144046255204073479) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14027399367) (lf 9371981919621785370682) (lf 14027399367) (lf 14027399367)) (node (lf 66527500754985) (lf 6493974574551758274586) (lf 66527500754985) (lf 66527500754985)) (lf 3440941))) (node (node (node (lf 565253) (lf 3285391) (lf 565253) (lf 565253)) (node (lf 90673421238059478307651620) (lf 1080987063388209180) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750412305) (lf 9298140915524447191126) (lf 53331750412305) (lf 53331750412305)) (lf 8523735119)) (node (node (lf 9961593089371192508422) (lf 1026915279751708677) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8855234388183685070992) (lf 9371972904725949218860) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 972895731106496662) (lf 9372063007504822370404) (lf 972895731106496662) (lf 972895731106496662)) (lf 8121147495)) (node (node (lf 3825475609) (lf 1117010363385823237) (lf 3825475609) (lf 3825475609)) (node (lf 14161584323) (lf 9372062977818008420398) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961617) (lf 891789696731430924) (lf 123709890961617) (lf 123709890961617)) (lf 3383707)) (node (node (lf 1351717) (lf 981879282806915100) (lf 1351717) (lf 1351717)) (node (lf 5302214667) (lf 8486466156383682871372) (lf 5302214667) (lf 5302214667)) (node (lf 132506789388457) (lf 127554087092256) (lf 132506789388457) (lf 132506789388457)) (lf 3359035))) (node (node (node (lf 139269) (lf 3473785) (lf 139269) (lf 139269)) (node (lf 8707655931444491223180) (lf 1135043453861691420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573265) (lf 9371981935014948159574) (lf 123709085573265) (lf 123709085573265)) (lf 62129454063665)) (node (node (lf 3288604689) (lf 981886982274367546) (lf 3288604689) (lf 3288604689)) (node (lf 16510140566) (lf 9297996778346138517550) (lf 16510140566) (lf 16510140566)) (node (lf 103972048137830297584074776) (lf 1022425976594284558) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 66528440295513)) (node (node (lf 14698111115) (lf 1144034161180262490) (lf 14698111115) (lf 14698111115)) (node (lf 1026932878448541828) (lf 9150512904345811009594) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731139018789) (lf 96766553096206) (lf 57731139018789) (lf 57731139018789)) (lf 3178773)) (node (node (lf 11342766243) (lf 1116988373152940060) (lf 11342766243) (lf 11342766243)) (node (lf 12249124497688531386436) (lf 9371972922318135263308) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811083) (lf 107763951239216) (lf 811083) (lf 811083)) (lf 3457357))) (node (node (node (lf 1646737) (lf 3506559) (lf 1646737) (lf 1646737)) (node (lf 97318524510351) (lf 7896125292435443646508) (lf 97318524510351) (lf 97318524510351)) (node (lf 712787) (lf 9298185953719744233562) (lf 712787) (lf 712787)) (lf 974947)) (node (node (lf 3422724115) (lf 981896874993221637) (lf 3422724115) (lf 3422724115)) (node (lf 137451571470506) (lf 8265105211006091182126) (lf 137451571470506) (lf 137451571470506)) (node (lf 121510733373595) (lf 1022425978204897318) (lf 121510733373595) (lf 121510733373595)) (lf 1007675)) (node (node (lf 10478020867438799962124) (lf 1144039658604183652) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8486430125394151096454) (lf 9298140900131284402234) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777095) (lf 103364025614356) (lf 131407277777095) (lf 131407277777095)) (lf 3473693)) (node (node (lf 7046766629) (lf 981896874993221660) (lf 7046766629) (lf 7046766629)) (node (lf 130306960629901) (lf 9150548944137946316878) (lf 130306960629901) (lf 130306960629901)) (node (lf 1663147) (lf 114361826410556) (lf 1663147) (lf 1663147)) (lf 3277145)))) (node (node (node (node (lf 1138823) (lf 3539301) (lf 1138823) (lf 1138823)) (node (lf 11745452195) (lf 1080981565829988380) (lf 11745452195) (lf 11745452195)) (node (lf 131405666967695) (lf 9298194954321929224270) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484301) (lf 14765719640) (lf 16980484301) (lf 16980484301))) (node (node (lf 42333143965709) (lf 117653515763717) (lf 42333143965709) (lf 42333143965709)) (node (lf 11216124826914660876304) (lf 8855419034664868462636) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48934106587207) (lf 9372026976508780085344) (lf 48934106587207) (lf 48934106587207)) (lf 991349)) (node (node (lf 14429659287) (lf 1144027563976278094) (lf 14429659287) (lf 14429659287)) (node (lf 69823216705583) (lf 8855464071760653877294) (lf 69823216705583) (lf 69823216705583)) (node (lf 6107619407) (lf 81373255860236) (lf 6107619407) (lf 6107619407)) (lf 140204511772910)) (node (node (lf 1319057) (lf 1144050653250650117) (lf 1319057) (lf 1319057)) (node (lf 14564270277) (lf 9298276008120105762874) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738633) (lf 103364428267546) (lf 66527500738633) (lf 66527500738633)) (lf 3359023))) (node (node (node (lf 1613957) (lf 3457393) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307602444) (lf 1035953265466703900) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62127843418129) (lf 8855446079352376918102) (lf 62127843418129) (lf 62127843418129)) (lf 17114734831)) (node (node (lf 11745222795) (lf 1144008871808172037) (lf 11745222795) (lf 11745222795)) (node (lf 16443220133) (lf 9372026947921477763116) (lf 16443220133) (lf 16443220133)) (node (lf 1108003719927611542) (lf 9372026979807314968678) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 7986798679)) (node (node (lf 10805780631) (lf 1135024762768031830) (lf 10805780631) (lf 10805780631)) (node (lf 1613893) (lf 8043699252721969889338) (lf 1613893) (lf 1613893)) (node (lf 123709823844560) (lf 7969876222341210996748) (lf 123709823844560) (lf 123709823844560)) (lf 3260681)) (node (node (lf 11611185315) (lf 1080958476085461020) (lf 11611185315) (lf 11611185315)) (node (lf 13758980291) (lf 9371909871923351961676) (lf 13758980291) (lf 13758980291)) (node (lf 9150666052579048063176) (lf 7969876235535350530084) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3522875))) (node (node (node (lf 204817) (lf 3375485) (lf 204817) (lf 204817)) (node (lf 1433647) (lf 7895990184446622285868) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 9298276023513268551766) (lf 132506252353741) (lf 132506252353741)) (lf 132507191877809)) (node (node (lf 10805715087) (lf 1035930175722176519) (lf 10805715087) (lf 10805715087)) (node (lf 1405189058262794264) (lf 8412634127599762243630) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 136904298930377) (lf 1022420479438716948) (lf 136904298930377) (lf 136904298930377)) (lf 13872496543863466033208)) (node (node (lf 981886983751221386) (lf 1117015860944044039) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 56630687899719) (lf 8265105217603160948794) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076771388835266596) (lf 107761669537806) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293461)) (node (node (lf 11745419427) (lf 927843783054671900) (lf 11745419427) (lf 11745419427)) (node (lf 12249124496039062568972) (lf 9371981929517390020684) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958125) (lf 14765391920) (lf 1958125) (lf 1958125)) (lf 3244369))) (node (node (node (lf 7379454317793767374980) (lf 117656670355463) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 96218744414351) (lf 9371864818334892130348) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107619411) (lf 9298194960918998990938) (lf 6107619411) (lf 6107619411)) (lf 811091)) (node (node (lf 10403094675) (lf 1117004865827602437) (lf 10403094675) (lf 10403094675)) (node (lf 137451504222362) (lf 9150548926545760272430) (lf 137451504222362) (lf 137451504222362)) (node (lf 9224362949183415074970) (lf 16845766704) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2056379)) (node (node (lf 10805797007) (lf 1117019159478976517) (lf 10805797007) (lf 10805797007)) (node (lf 1646665) (lf 8855446063959214129210) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 114359142055956) (lf 131407143297191) (lf 131407143297191)) (lf 3211553)) (node (node (lf 11342766245) (lf 1117004865827602460) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132620) (lf 8412697195586731589710) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389533805) (lf 127555966140476) (lf 8389533805) (lf 8389533805)) (lf 3440987)))) (node (node (node (node (lf 1597579) (lf 3457383) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 1008926169741606940) (lf 12550758539) (lf 12550758539)) (node (lf 936862535504150670) (lf 9372026966613175435342) (lf 936862535504150670) (lf 936862535504150670)) (lf 1957999)) (node (node (lf 774698310208405636) (lf 125351036682245) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702673) (lf 8412724198492798189612) (lf 11879702673) (lf 11879702673)) (node (lf 5839052823) (lf 8855473108646722584676) (lf 5839052823) (lf 5839052823)) (lf 16980582645)) (node (node (lf 1761431) (lf 1008923970718318599) (lf 1761431) (lf 1761431)) (node (lf 1540256) (lf 8855473078959908634670) (lf 1540256) (lf 1540256)) (node (lf 1576312652178309198) (lf 720652910354235404) (lf 1576312652178309198) (lf 1576312652178309198)) (lf 140204511772910)) (node (node (lf 1335331) (lf 1144052852273938437) (lf 1335331) (lf 1335331)) (node (lf 15638143177) (lf 8412643151291691417676) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404901) (lf 96767761055776) (lf 132506789404901) (lf 132506789404901)) (lf 3244337))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 1144039658134208540) (lf 103915460059277) (lf 103915460059277)) (node (lf 101553901350691461164236816) (lf 8486529212276024311894) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16040911055)) (node (node (lf 1187857) (lf 1035923578652311559) (lf 1187857) (lf 1187857)) (node (lf 16376103060) (lf 7600896323561772761134) (lf 16376103060) (lf 16376103060)) (node (lf 8120901719) (lf 9298276037806919712880) (lf 8120901719) (lf 8120901719)) (lf 2040055)) (node (node (lf 14563942553) (lf 1144031962022789206) (lf 14563942553) (lf 14563942553)) (node (lf 6778593349) (lf 9150503897146556252218) (lf 6778593349) (lf 6778593349)) (node (lf 123709555343520) (lf 118756651761676) (lf 123709555343520) (lf 123709555343520)) (lf 3195149)) (node (node (lf 125905692598437) (lf 918829986595848220) (lf 125905692598437) (lf 125905692598437)) (node (lf 14698537163) (lf 9298140910026889052236) (lf 14698537163) (lf 14698537163)) (node (lf 9150666052579047833768) (lf 11140530214) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3195205))) (node (node (node (lf 79791760605869320014184452) (lf 3473789) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 7600896322462261133356) (lf 34637904994319) (lf 34637904994319)) (node (lf 132506252353681) (lf 8486511200076538052698) (lf 132506252353681) (lf 132506252353681)) (lf 1085498367919587504)) (node (node (lf 11879456909) (lf 1080966172666970119) (lf 11879456909) (lf 11879456909)) (node (lf 33539064487963) (lf 9371864819434403758126) (lf 33539064487963) (lf 33539064487963)) (node (lf 1117015867454570648) (lf 15234973722) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 1121531563521933528)) (node (node (lf 15944730714125) (lf 1144037459110920197) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768226848774) (lf 9150548933142830039098) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074085041039229092) (lf 127552879132686) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277079)) (node (node (lf 8486285992611741450374) (lf 1026922976333217820) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082829) (lf 9298276018015710412876) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958115) (lf 13153894456) (lf 1958115) (lf 1958115)) (lf 3391829))) (node (node (node (lf 80396297311661228071944203) (lf 136348502523909) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8781442908838841073806) (lf 9150512896649229615148) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569923) (lf 9372026973210245202010) (lf 14698569923) (lf 14698569923)) (lf 2023669)) (node (node (lf 14161240211) (lf 963883575726948357) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860061) (lf 8412697177994545545262) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766861) (lf 13154345028) (lf 139103053766861) (lf 139103053766861)) (lf 1711436586065756220)) (node (node (lf 10738679950) (lf 1144040758115811430) (lf 10738679950) (lf 10738679950)) (node (lf 7047028807) (lf 8486529196882861523002) (lf 7047028807) (lf 7047028807)) (node (lf 9076870067985174806694) (lf 87970996813846) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195173)) (node (node (lf 15637749925) (lf 981897974504865820) (lf 15637749925) (lf 15637749925)) (node (lf 44535523139655) (lf 9298140911126400680014) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315693645) (lf 15570108478) (lf 7315693645) (lf 7315693645)) (lf 3162463))))) (node (node (node (node (node (lf 548875) (lf 3490145) (lf 548875) (lf 548875)) (node (lf 3959808043) (lf 1117005965339246620) (lf 3959808043) (lf 3959808043)) (node (lf 5302214727) (lf 8486529207877977800782) (lf 5302214727) (lf 5302214727)) (node (lf 16175177957) (lf 14765555780) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403045515) (lf 95666437472284) (lf 10403045515) (lf 10403045515)) (node (lf 26941189365801) (lf 8412679162496524402732) (lf 26941189365801) (lf 26941189365801)) (node (lf 1531287650886631492) (lf 8855464099248444571744) (lf 1531287650886631492) (lf 1531287650886631492)) (lf 2023635)) (node (node (lf 83572884127876) (lf 1080977167783411719) (lf 83572884127876) (lf 83572884127876)) (node (lf 16980091067) (lf 9371927869829187059758) (lf 16980091067) (lf 16980091067)) (node (lf 138553499295948) (lf 14496325720) (lf 138553499295948) (lf 138553499295948)) (lf 1139548161054572732)) (node (node (lf 53328528777233) (lf 1117024658043895920) (lf 53328528777233) (lf 53328528777233)) (node (lf 7047094345) (lf 8855473085556978401338) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243913) (lf 118757322850326) (lf 62129454243913) (lf 62129454243913)) (lf 3211559))) (node (node (node (lf 106501) (lf 3457387) (lf 106501) (lf 106501)) (node (lf 26941055082509) (lf 1135026961187029020) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 8486484176279750525014) (lf 53331750412365) (lf 53331750412365)) (lf 8523735143)) (node (node (lf 1171471) (lf 139646432673799) (lf 1171471) (lf 1171471)) (node (lf 132503030833297) (lf 8855464070661142249516) (lf 132503030833297) (lf 132503030833297)) (node (lf 118211661586583) (lf 9298240002412830916708) (lf 118211661586583) (lf 118211661586583)) (lf 2007269)) (node (node (lf 2214797333) (lf 1035945571099918422) (lf 2214797333) (lf 2214797333)) (node (lf 4765294659) (lf 9298239972726016966702) (lf 4765294659) (lf 4765294659)) (node (lf 6510223393) (lf 9395699724) (lf 6510223393) (lf 6510223393)) (lf 3416479)) (node (node (lf 11476967587) (lf 918828887084204060) (lf 11476967587) (lf 11476967587)) (node (lf 5167996939) (lf 8043744298613848326220) (lf 5167996939) (lf 5167996939)) (node (lf 132506789404841) (lf 114359947362336) (lf 132506789404841) (lf 132506789404841)) (lf 3227961))) (node (node (node (lf 139271) (lf 3408249) (lf 139271) (lf 139271)) (node (lf 130304007577741) (lf 1117024657037197340) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573321) (lf 8855473100950141190230) (lf 123709085573321) (lf 123709085573321)) (lf 9372026984762097385646)) (node (node (lf 2214731789) (lf 963872583764852794) (lf 2214731789) (lf 2214731789)) (node (lf 2015398) (lf 8486340039101441851438) (lf 2015398) (lf 2015398)) (node (lf 8120967257) (lf 1022405085738827788) (lf 8120967257) (lf 8120967257)) (lf 2023655)) (node (node (lf 12550627475) (lf 1117012562409111557) (lf 12550627475) (lf 12550627475)) (node (lf 918844288368394372) (lf 8412643141396086767674) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859779) (lf 87970459942926) (lf 1859779) (lf 1859779)) (lf 3244303)) (node (node (lf 10846892702916925472774) (lf 1026916379263352860) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 44535388921925) (lf 8855464088253328293964) (lf 44535388921925) (lf 44535388921925)) (node (lf 892971) (lf 891809487940730928) (lf 892971) (lf 892971)) (lf 3375437))) (node (node (node (lf 1646725) (lf 3408255) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122169870) (lf 8855274919476792344620) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8855446076609906933904) (lf 8486529214475047567450) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 974965)) (node (node (lf 1204243) (lf 963882476215304197) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 9298086850338686091310) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6107521051) (lf 1044959918857977888) (lf 6107521051) (lf 6107521051)) (lf 1024123)) (node (node (lf 33537319477261) (lf 1117018059967332359) (lf 33537319477261) (lf 33537319477261)) (node (lf 127008023044291) (lf 8486484160886587736122) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 87970862596116) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375389)) (node (node (lf 7046766631) (lf 1144016568389681180) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301325) (lf 8412679181188222074958) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859755) (lf 990899682778054716) (lf 1859755) (lf 1859755)) (lf 3424599)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 1008923970718318620) (lf 11611234467) (lf 11611234467)) (node (lf 114912858300559) (lf 9371972923417646891086) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484325) (lf 118761215164496) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 112159246352412) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688721) (lf 9371909854331165917228) (lf 62125695688721) (lf 62125695688721)) (node (lf 1531287650483863572) (lf 9150621011627589025888) (lf 1531287650483863572) (lf 1531287650483863572)) (lf 2007157)) (node (node (lf 1252047977019793414) (lf 1135020364721520718) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 2072765) (lf 9298167915131978907694) (lf 2072765) (lf 2072765)) (node (lf 6510272591) (lf 15571116136) (lf 6510272591) (lf 6510272591)) (lf 8523800639)) (node (node (lf 10625756950164750401552) (lf 1135043453861691397) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564270279) (lf 9150666026733141884986) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642341) (lf 87971265249306) (lf 66528037642341) (lf 66528037642341)) (lf 3457325))) (node (node (node (lf 1155205) (lf 3375473) (lf 1155205) (lf 1155205)) (node (lf 90673421184014633310388236) (lf 1117015860944044060) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 62127843434513) (lf 9371927891819419615318) (lf 62127843434513) (lf 62127843434513)) (lf 8523735087)) (node (node (lf 81605370723237347941498886) (lf 1026915282100977708) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959840803) (lf 9371981911925203976236) (lf 3959840803) (lf 3959840803)) (node (lf 1108004270019068054) (lf 9372081021903331885156) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 8121147479)) (node (node (lf 5972959257) (lf 1117010364258517078) (lf 5972959257) (lf 5972959257)) (node (lf 13624729795) (lf 9372080992216517935150) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961569) (lf 972854491232059404) (lf 123709890961569) (lf 123709890961569)) (lf 3178761)) (node (node (lf 10773096719422698307588) (lf 1008900880973791260) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6107521091) (lf 8855401037858544992332) (lf 6107521091) (lf 6107521091)) (node (lf 136904835899561) (lf 96768029491236) (lf 136904835899561) (lf 136904835899561)) (lf 3391803))) (node (node (node (lf 204805) (lf 3506553) (lf 204805) (lf 204805)) (node (lf 8707709976289488486540) (lf 1144050653250650140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132505178595473) (lf 9150666042126304673878) (lf 132505178595473) (lf 132505178595473)) (lf 13577312605488510992464)) (node (node (lf 5436088337) (lf 1026922976333217797) (lf 5436088337) (lf 5436088337)) (node (lf 171527639466008) (lf 9371783754641110941742) (lf 171527639466008) (lf 171527639466008)) (node (lf 123709622509769) (lf 15234875406) (lf 123709622509769) (lf 123709622509769)) (lf 66527500640313)) (node (node (lf 14698373275) (lf 1035951066443415557) (lf 14698373275) (lf 14698373275)) (node (lf 1026932878649892996) (lf 9298086856935755857978) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076773038304280644) (lf 9529917454) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195157)) (node (node (lf 127004935774371) (lf 1135002771930857500) (lf 127004935774371) (lf 127004935774371)) (node (lf 12248998395249496195084) (lf 8855473095452583051340) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 811051) (lf 108863462883376) (lf 811051) (lf 811051)) (lf 3490125))) (node (node (node (lf 1384601) (lf 3539327) (lf 1384601) (lf 1384601)) (node (lf 97318524477583) (lf 8412634126500250615852) (lf 97318524477583) (lf 97318524477583)) (node (lf 745555) (lf 9371972930014716657754) (lf 745555) (lf 745555)) (lf 974931)) (node (node (lf 1812127763) (lf 1026932871938015237) (lf 1812127763) (lf 1812127763)) (node (lf 137451571470490) (lf 8412679163596036030510) (lf 137451571470490) (lf 137451571470490)) (node (lf 1126020867820241098) (lf 15235072038) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 2072827)) (node (node (lf 10478020865789331144716) (lf 1144039658134208519) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8486466154191170060422) (lf 9371927876426256826426) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777063) (lf 1044916484390240276) (lf 131407277777063) (lf 131407277777063)) (lf 3490077)) (node (node (lf 3825606697) (lf 1008918473160097820) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898132676) (lf 9298122896727891165262) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023323630321834) (lf 990910677894496316) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3342681)))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (node (lf 12550791339) (lf 1117010363385823260) (lf 12550791339) (lf 12550791339)) (node (lf 113813078204559) (lf 9371981930616901648462) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484269) (lf 127557845188696) (lf 16980484269) (lf 16980484269))) (node (node (lf 42334217805837) (lf 117653515763719) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 9150566939844758159404) (lf 11879702701) (lf 11879702701)) (node (lf 5973401671) (lf 9298276029010826690656) (lf 5973401671) (lf 5973401671)) (lf 8389566565)) (node (node (lf 1237139) (lf 1144027563506122759) (lf 1237139) (lf 1237139)) (node (lf 12685025441) (lf 9150611976940543574062) (lf 12685025441) (lf 12685025441)) (node (lf 8523571287) (lf 6493947545257412608012) (lf 8523571287) (lf 8523571287)) (lf 140204511772910)) (node (node (lf 15100813457) (lf 1144050653720461432) (lf 15100813457) (lf 15100813457)) (node (lf 15638012101) (lf 9372062984415078187066) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738601) (lf 14765211674) (lf 66527500738601) (lf 66527500738601)) (lf 3408175))) (node (node (node (lf 122887) (lf 3482023) (lf 122887) (lf 122887)) (node (lf 97318390292645) (lf 1080989262411497500) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 9150593984532266614870) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16175194319)) (node (node (lf 13892706443) (lf 963865986829303854) (lf 13892706443) (lf 13892706443)) (node (lf 16443023509) (lf 9298276000423524368428) (lf 16443023509) (lf 16443023509)) (node (lf 1777753) (lf 9298276032309361573990) (lf 1777753) (lf 1777753)) (lf 17114800375)) (node (node (lf 14563877015) (lf 1135024762163740679) (lf 14563877015) (lf 14563877015)) (node (lf 5167947843) (lf 8412634134196832010298) (lf 5167947843) (lf 5167947843)) (node (lf 1013430876934635680) (lf 990899679556829196) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3293449)) (node (node (lf 125905692565667) (lf 1116987273641295900) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698520779) (lf 8486484170782192386124) (lf 14698520779) (lf 14698520779)) (node (lf 9150666052579048063144) (lf 108862657576996) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195197))) (node (node (node (lf 335889) (lf 3391869) (lf 335889) (lf 335889)) (node (lf 26941189349415) (lf 8412499018511429255212) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085556881) (lf 9372062999808240975958) (lf 123709085556881) (lf 123709085556881)) (lf 132507057660081)) (node (node (lf 11879456911) (lf 1035930177937129530) (lf 11879456911) (lf 11879456911)) (node (lf 1531963) (lf 8486421103894734667822) (lf 1531963) (lf 1531963)) (node (lf 136904298930329) (lf 15234924564) (lf 136904298930329) (lf 136904298930329)) (lf 13872496542763149099064)) (node (node (lf 18143888236565) (lf 1117015861950873696) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687948871) (lf 8412679170193105797178) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307766132901) (lf 108861181181966) (lf 130307766132901) (lf 130307766132901)) (lf 3162391)) (node (node (lf 127005338427555) (lf 963872580610506780) (lf 127005338427555) (lf 127005338427555)) (node (lf 12249124497688531337228) (lf 9150666036628746534988) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941731) (lf 127555160834096) (lf 1941731) (lf 1941731)) (lf 3260753))) (node (node (node (lf 1006739467) (lf 125353386082309) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 8043708252224643252268) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698602707) (lf 9371981937213971415130) (lf 14698602707) (lf 14698602707)) (lf 811059)) (node (node (lf 14161191059) (lf 1135019264605519877) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 9298122879135705120814) (lf 1548349) (lf 1548349)) (node (lf 1126020317460381850) (lf 1859640) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2072701)) (node (node (lf 10805764239) (lf 1117019159478976519) (lf 10805764239) (lf 10805764239)) (node (lf 4899528773) (lf 9150593969139103825978) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394310) (lf 118757188632596) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244321)) (node (node (lf 11879653543) (lf 1135019264605519900) (lf 11879653543) (lf 11879653543)) (node (lf 8707854107422429315212) (lf 8486484171881704013902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194637) (lf 13153894462) (lf 7584194637) (lf 7584194637)) (lf 3473755)))) (node (node (node (node (lf 1335443) (lf 3506535) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 1026940568519524380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1071971074416656526) (lf 9298276019115222040654) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 7584211047)) (node (node (lf 918813498284261508) (lf 125353386082332) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686383) (lf 8855446056262632734764) (lf 16174686383) (lf 16174686383)) (node (lf 103367511405016791359471638) (lf 9150621013826612281444) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16712114405)) (node (node (lf 1677910037) (lf 1008923973335646294) (lf 1677910037) (lf 1677910037)) (node (lf 12617908384) (lf 9150620984139798331438) (lf 12617908384) (lf 12617908384)) (node (lf 1576329145255411790) (lf 87970325725196) (lf 1576329145255411790) (lf 1576329145255411790)) (lf 3162371)) (node (node (lf 2617548835) (lf 1144052852743716988) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 8855365009061525962828) (lf 1663051) (lf 1663051)) (node (lf 136904835916005) (lf 10737877024) (lf 136904835916005) (lf 136904835916005)) (lf 3309873))) (node (node (node (lf 1171591) (lf 3424627) (lf 1171591) (lf 1171591)) (node (lf 103915728511141) (lf 1080990361923141660) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858317001) (lf 8855464093750886432854) (lf 114912858317001) (lf 114912858317001)) (lf 16040911023)) (node (node (lf 1140973581) (lf 1116988373152940037) (lf 1140973581) (lf 1140973581)) (node (lf 16375906452) (lf 7896044228741662457902) (lf 16375906452) (lf 16375906452)) (node (lf 5973401625) (lf 9372063014101892137072) (lf 5973401625) (lf 5973401625)) (lf 17114783975)) (node (node (lf 1269787) (lf 1144031961552699399) (lf 1269787) (lf 1269787)) (node (lf 6778626117) (lf 9298077849736501100602) (lf 6778626117) (lf 6778626117)) (node (lf 827491) (lf 14765096972) (lf 827491) (lf 827491)) (lf 3244301)) (node (node (lf 15369314469) (lf 927837185984806940) (lf 15369314469) (lf 15369314469)) (node (lf 13893197963) (lf 9371927886321861476428) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052578913616040) (lf 103365233573926) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3162439))) (node (node (node (lf 1253511) (lf 3506557) (lf 1253511) (lf 1253511)) (node (lf 34637770743847) (lf 7896044227642150830124) (lf 34637770743847) (lf 34637770743847)) (node (lf 8855446076609906966728) (lf 8855446081551400173658) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8892402629997261095088)) (node (node (lf 14026940557) (lf 1080966174210916410) (lf 14026940557) (lf 14026940557)) (node (lf 34638576115755) (lf 7896134300734210031662) (lf 34638576115755) (lf 34638576115755)) (node (lf 1117012018962432152) (lf 1022408385615937568) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 136905708437736)) (node (node (lf 33537051025429) (lf 1144037459110920199) (lf 33537051025429) (lf 33537051025429)) (node (lf 127007486189767) (lf 9298122885732774887482) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003056068993060733092) (lf 6493947549655459119124) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3293463)) (node (node (lf 1384489) (lf 1035930175722176540) (lf 1384489) (lf 1384489)) (node (lf 121509793849485) (lf 9372062994310682837068) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056431) (lf 13959299128) (lf 2056431) (lf 2056431)) (lf 3424597))) (node (node (node (lf 9597722763) (lf 136348368306183) (lf 9597722763) (lf 9597722763)) (node (lf 1071953480082866318) (lf 9298086849239174463532) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14698569875) (lf 9298276025712291807322) (lf 14698569875) (lf 14698569875)) (lf 2056437)) (node (node (lf 1220629) (lf 963883575726948359) (lf 1220629) (lf 1220629)) (node (lf 68723570745373) (lf 8486484154289517969454) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218701) (lf 1022435875957178438) (lf 139103322218701) (lf 139103322218701)) (lf 14020088513050675347516)) (node (node (lf 10738647182) (lf 1144040757645852679) (lf 10738647182) (lf 10738647182)) (node (lf 5436416069) (lf 8855464078357723643962) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 96767089967126) (lf 1908841) (lf 1908841)) (lf 3227941)) (node (node (lf 15637815465) (lf 1008919572671741980) (lf 15637815465) (lf 15637815465)) (node (lf 5436465223) (lf 9371927887421373104206) (lf 5436465223) (lf 5436465223)) (node (lf 7315693613) (lf 108864805060676) (lf 7315693613) (lf 7315693613)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p28280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c2f74f6180ba04143a787309ebf375c6e986cf1b853d761b7854706621a327adc5e7043a086c346847988f211ec0124f598c4e15a236ec6810d0a1b722d1c54503b6168a7abc6eb0dd2320a6e0c0450959354e35886b31895096e6a9825b1b81300e60185130a222fba601cc030a3630e27aacd9102b234926c9cd6b02ae364a372c62f0c4e2c82371c6e30cfa1b927a9c38f072a0cca791c4d51e453d4631b83b3083d3d3e31b84430cc13d3631b844f0cc13d2e08982c88f5b1b9c3d64f49840e39b27a3c6bd058d39b618a8e6c84a70a941294e6d8c5e36363738e6c9ac71a5c2fd86fb8dce1bea3c7c8370f1d346e6c68d6302ba346a37ec6e70df9168e2d186b91e653d160e2828504c53d0e6b38d1f02ba363a7a0c6370896198274ac5a30c661972736c6fb10c73a5443147ad9cda1eb279fc29f06413cf63508f3b806200cc15f479590ca1e5279cc6370896196a79bc6371e6b110c32d4f338c6615e2798c4d10db93cbe31c829f0cb93cb635e86de9b6715346d94811906e2042795c6270acd1cce421873300b93ca621d87d58faa0172793c80f1096216a792c7e90eaf21443ab4f2389ae01d241ec859107a19ea790c18b1e033c043ad474f90a61d3a0c7c777031d3c7e074810c9e3b1bc478e8c05980a1424285850d17e1301678f8c050a2a30ea78fc5170a322f9278ec6f30de23c746328bf397e6146c6124f1d8de61bc478c8f1b985e143c5ff4f198a22144c5f14e918f4e1e7239ece910e793c5e26b8f1588ba01d241fc84b107e19ea789c7470fd7210c3f54f118ee61d0e42887429e03210c3bb4bfd97fa3c046164bfd8a2e146c5fe4f0f90a61cf2786c13705913c2e09e80e100e93c26020804305953c1e07180749e0b140c68647d58e66210c3ea42a7854e01d23bfc74710861dfa781c0d900e93c0628c8bee9dff0aac15480749dfb07a40d74ef59dea13d42f7847f08fa084c10780249cd71bc473547178de21afc31d87168fcf212c3f34efb81ca01d2734c6ed028639a23dac7bb0f69207641b881c90c7218c3d687138dd21c4c33882e49df3396442a4ef78ca20a1413d4ea58a823a9277ac5e50d1613d2779c21705e93bc61ab85669ddf18243824eed812e0cfc1ea4eeb87660fba774c39700e93b9e3bc87358e6a0172772c7770f4f210c3d347ab8ffe1eaa771c5730b753b8631c8660904f209c2e947158c6a1c52383c4fb0e0e1a0c27748578d821c52393c72710ad3b7e214865285e31bd410b82f09dbb02e420f47f190ca1fc276dc6f5043a054c1794e7f86d2387238dc6350e35201e31b8e7e8e571cac4034e318dea38c226ec28506310bbe37a82ee89b3136403884dc9db304740bd4ed78dea053c70f4ed58bc616de37a85b69da71bd436087189da31bd438e4eab8dea3aaa767c6c9023a0b32259c6010df112b6259868709593b361df83bb00491be637486f910463b2e37486b10c4e1c4a2b5c5410ad53b262a2863d06d21b142be4ec787663aca380c6990e013b160fc81f50ab920862a2854903b91cb639688210ba51bfe37f85d310aa219441047f98e561fe23f9c8590fe50ee61dc83b500493b0e2c085689d83151c2a4802485eb1bd417a4ebf90ba1f3641b87cc9d7b13fc30a87089d7717e421483a1012e0f4a75cc6511d6f215c42c88309d6b38844174eb38c3239fa758c6211d5f1ba43894d719b4635c40b18d329d5b06641904eab829e38a2411ce9510c51e5e2a085d310461c9c3cb881904d210342b5481b9096206a754c20704c53a9e101828b04c5389e71385d29d4b0d5c2b54ea38ba61fdc41b882685db178c2ef82ec9d4317d474fc6e70df13a7623b86c9023a12d274dc4250c9d3a6609f817305ce0bdc18c4e978fe23a5643288548f3320dc3cc4735905a1cd207dc68d01f60b22749c32906d915be021856f04e20772748c8530ee93a3e23b84f09d1b031c0c44e8b81ee1a3204ec639014a02743058085043217ba70ec6c71c393a262a285750bdd3a1e0d281c31d0b1a9c15e4e83834a070a197c045065e0ecc1b54e818352087a73fc6f5042217ba73ec3b30bdd39ee0f782ce9cf3083430c8e77876e17ba73ac045072201d2739cdad0c9a369a738c02f01391df6429877c8f7f21443df4e6f88a201d2736c72d10aa1bfa735c6430e2d39a6174867909d1399e377860f0d461c12732c39b00e9398e0a783049c771bcc71d4729867e1a6c04b853f0aaa203c394878d8f1a1f2c7198e618ba20f5272fc7cf0ba61cac4144e5d8c8a108a72dc149029a0092715c4770de638ac27b83c106d9396643287ac9caf32d42888c471cab1b24729c11d059107360e682c69ca3074414d828088cb0644089817e88bf117c03684649c9f0c1c7164e1f9c3e13da182c6f504220c141784e338c0a38ca726c30d0631392e30b8311049d392637a83070e0a176c1764e47823a12ba2adc5430ab53916364868c9c871bcc1db84f49c831bbc3834e3f8686009271ec6f308ee38ee1de84ee9c731bcc7154e378dea0bb271ac8670f5f21643d74e33812e08ca718c21705d938be1cb85bc8fa71d0c42887d29c5b1bd40a782ee9c570ef4714c47709ed389e42c88229c4b1a4430086fa9c471bc438d4e2190ca218a70fc47d08fe009270ec5450c7e076c2be4e1b865e0dca2dbc6c30e3916d62da80730b6d) (ReplayFast.packedGroup 6 0x42a82bc07b015941561c2837f1b95414e3ad810aa0a31b1c2be44af88f212ba827c20704cd214e1c58852a09b083c2f7504b8ffa21a2824c19f035d411e12081c2a08b17ec3018a86a0871bd4722504184220bca81fc46d091540f631e81d90af940ee08290398e9e1d6281bc63d0bdd40d61998024a067034c05250318d221bf2817c2ff205b1a647bf502b8bfa3fea814c3a507a9409e35e8fe2a04b076c166502381220fca810c6170e09407e35e86e0a03b06b419a8560a037185c80cc3110e09405e0d68550a02b18f436283690aed404e181831ca0231a6437e500f8d4a1c12806c57f0aa1402e356883ea0131a94803c30f0e09401617e8d62a007083413f5001841a17ba7ffc42507e529c63008a709ffb17ec3018aa69ff70cfc2aa4ff99eb638da7fbcecd0bdd3e0e3538f829feb13447f442ed85da388a7f9c44107663efe31e8fbe9fe318447f7c6a70ab53fb635b87189fd7180c74f4fe98d763f8a7f3c4bd090d3f9630182ff04593f8e35086e09fc307042ae4a718c0629c242cc63110b13f7e10e82f29fbb15fc2bc4fdb842e3ef27ecc73b10a93b9e77381889faf1cac4274e91859e3a4414a4fd586ca00927e9c1c10c2615827e8c5c51d3d3f3e10282e69f9b19142f74fcb88da121a3eac5430d1910e63ea84389f9317ec34b8e9e9f8f08447de4fc5810639c27e1c1b504953cae1db8f2a9f83110427c853a9f7f0da420d46db8c7a1a0c33e83690aee1b6c2554fbd860638da7ddc32d068d3ee631d871c9f6f15fc1a885769f6b15fc7d9c4b70da13ec641186fa9f5f1f8c42f4fad86520daa7d5c5fd09721a6c236833f090e0f347d4c7cd0fc13e9e34b85fb0fee1fe4408885f0aa21bec0d682f705713dde27f8f769f4b0e742bb4fa38afa15dc0fc85be9f431ef41a04f9f8d323daa7cec60f0d461c0a700c427067e38027cdc8351f331b447cbc7d710893e5630883450ab53e4e40e88349f230bdc37d4f798c1e3de27c7c69d1e2e0e743704f8d8e4e211a7c5c3a10dfd3e26226853c8f3f1e7c3984f878baa156a7c2c5831d0f17f47434f8383820aea7c0ce970df53dfe30186fa9efb1a8415e4f7b821a1d5c3924f798d46156a7bbc6150e053dd622083b308350a7614e829b00e93dce3218e229ee3153c7b7c4871edb1f8c4094f6b8c023a7a7b4c61509fa1c0a7b1c2071ec53d9e1838e669ecb0ef427d84ee9ec70bf437d8ef99df20b9a7acc64110ad3cae27c84ee8dff1b9c10382fd0dfd3c7e42e86fa9e2f1a7436f4efd83fe16e2150c2a3054201d277ac7df0fe93bc634a84c70da13a9e398879f05293a6623b84ee9d0f0cfc2a74e6989821b42723c20705d538ae0ff85bc9c3f1adc432c6410e392166101880e883b178420e485386520dba428c4bd0da11e5e318879690971bb474c48498de63bd2421c45b1e2d21061d28e68813b00bc04e483b8de6387a41bc0331d0d20d635a8ef08e0f1bcc383482d808a38aa394c6050e5120ae2a08f5890531b24723482780723c7a412c5411e55094e3068252902f00ac77e480d8c4a3a9a173c6ed05cd153e29f854e820b00a408245678a82159a0d8c02b036106ce01581b2835f00ac0d74341805a0d0204cc0270131026e013809a821b00e4086411180720442087c039021d042e01c810a815700dc05540af806e02ba056c037015902c601b80b0839300ec0e441c78076071a0e5c03b03950d6e01e835a86b300f41ac435d807a0d722b4c5410ad11da642c87688f9321643e447dd90b21f72404c85910191cee432873a8faf219440b4741905a1d023a4c82d0e911f0e41687d68f7720b43e1472390861c8a3adc8430eb51d4642187508f271eec3c947718f761dc203ec80900f91f8e40487e28f9f20243e7476f90121dba407c837104d1ffe41b88348ffb212c42447df90961f7a3f7c84b101d1ee63dc87ee8fb31ee43ec47c58f721f123cfc7ff0f3d1e263ff87888f031ffc3c0472190a61c823dec8530f791ede42987b685672144159471f90a21c7a3d0c8510ff91e1642887848cf7210433d473b907619ea2e9c82b0ba51ce641485d28e6f20942e942b38f420aca03ec73b00f9017639c805c8e631cdc02e472f8e620172392c72f00b9003e392800e8e471c8c00747218e42003a761c61f0a823b0a172c6ed05c90bae37682ea85d31bb41744e258dce3892274c6eb09d1154629f85508aa714fc2a945558a7e15527a9c5471ea53cce2a28f329ea3110c7a84f4f8c163d3a38dc6f10e353bbe3778eee8e2b1bc438a48578de2215a2b7c1f70add3b162a18ec49d2701147494ebd8dde3af2714c6f31c513a3e3798e8e9d0707d474141dd808607721b7c04506dd0dce022837286db01141b6436b808a0daa1b8c04506e1386e0228e1a8e331bc438c471d8de21c720e1c033038513ce37984f289e31bcc27844f78de613da277c6f309dd13d637984f4814700bc051409f805e027a0d5c54903550cce2a38332820f00c408340bb807e02ea2bec5450af9028601780a0814b00bc052455d8a8615722afc5430abd15ee2a2857a8af315142bc45778a8a15da1a4c03506910d1e01a8346869b00d41a6434b806a0d2a1a7c035069d0bce37a82f28ac3150c2b0470b8dde1c2a384c6ef0e111c1637787048e071bbc3814f578dce3d5a410c04310411c7e38f800e8117)) (q (ReplayFast.packedGroup 6 0x333c0238049894e12a434640479ab614940c1803b1a9600f46ab80470092012c85990f70ae635746a786cf05a61e9c87cc777031943de01d8d4b007a355c668804105863d741c6853ca1a30b0c37050b39ab6247425e901f12a9410e06e8e70a01f1b1c1644fb98ac207f42ad4fb38d2642ca768c0e301ca0c7a443c6570caa17ba2dbc041007e060223dc889110e11ec4e58ed1138216dc4e88517043a270a7cdc3b709f213ca10ec14f05ea17b410d821d107516de31a85b69da33ee44e2847b13963b444df8f9b089618dc443860b07663d447a78f39083607fc06b90d91ce93e6e7d98fb9138a11ec4e58ed1137e112c7cd81990a0a14ea7d9d0f71da33b447d989d0a01b0ecc2218fbe9ff30edc2774fb99da243e44e84ed188f6272c31a86c11da13e6e23d89cb1f3643444e84f9ba00e43e44e24ed38d8a3fe23b2c663035a4032332c7490ec90c2e185900e8cc719942ea8662906b182c22a865a8c3b150441a447b8c3a3b4c4e1868708f6274438e85e3029e0bd2769cfb90c3a1a1c7cd461d9da6270430e89c308f6274488385152085441e23d86c313a143ae74f90c19f1a1b427dcced3138211ec4e886410a2a26fa769c47b1da6274230ec61d0d5211ec4e8910713821ad47dc89c89f271a747b44f31a1ba193a30ec61d138a441c4e0847b13a23e4c4e68f310a1e26fa7cdc47b1da22742798c6b71e613e4e875861d138a441c4e084c108f6274486086db0e2e272236dc6230a8216147cd461d88f6274430e8f930db5187630e861f0e3a1afc4e44f93a20e270423d89d11f2626fc885c6411c453e4e7119007139e17d4860863b139215042c28f931d3d44263eb88549f273e4c42e510788f62744360814f09ee44162f0871ca1fb21743ff864ea08726fc798c6411da11b6e7f689cc88f743f423d89c3077a1b6c443888908fa11fc0a782f50436087401247d5843638da36dc14f09ed11ee87c89c5200e273c2fa90c11d3e1b6c87c89c510ba207428b89c10faa1a1c23d89c90d6244142bf85851e62273223dc62121f2271480389cf0a2e27043ea86871112221c23d90fd10ba1ffc2fa8369202a15fc32784251f7e40f476647d58a2e270436d87d5208627223eac5171382217440e86db0dea1ac488285850b0227344e386bb0fa944061b486c5095543fe0ec82caa1fb3ecc4df418f8e66063a821c54520853ece28d8519138243f44e146dba1f2271434186db0d561acc4e689c109a220a236dc6830cfa43e44e29007139e17d48608e9f10ba216c40e87fd21fe270c28b8519138226fc880910513921b6c1b489cd1f6612aa882c82b2207071476750ff8d0643fc87e89c0a20315fc80a89c90b0a16044e6869f138d43fe28d90eba1d626fa87eceab029e17b417a50fb8b1e1b4287cc5111382143428989c321ef26fc23b90eaa1eb0cd42a750f390d21ff436850f1876e38a2877c6a7038243b618682baa1d7053c83150e9877a106a873d0b10aa1439680389cea1c71b2416450e1a1621b4286fc6d11f2e159a803c6a5200d43763fe8832a19f1b142bb5007a19e272c3049006a1b71674319865aa1b3064c269853ca1a318d442b50cfa19e27348688f77137a43042fb830f1cce1c1472089c70baa176427d858f13860cfc23783a50a9e202c40987d70f9e1f8c1e68487084a10a425e89bf1382106c7ac8fbf06a2274441289c8a1a31ab486889c8a1af1b3c24350d58e5a1e2a868c6ab21a1434e8258eaea1a31c5c4e850cfa18e13ec4e190cf13823e2635d84d10dc1065e0cb8f88a19f145c28a89d11c3e26fa866c1990a79432e2a783cd21931f3c40950c7861e3902862c397069d4306860869b138d430634c89cf0c1e4302861c6210bee10cc32750c18d3240244e750bf8c2a40224d1c205134542f6363868ca14f1884355858f214e3aba85dc1c10547092c12882a3013d3bae2208eeaa17321ac4088551035a0aea856d0ad10d542de0e08613049520264048830a0bf417c43450b58b1e154485886d2a167163c2a750b19012211a80bc811202d42be7108eaea15b1ffc32850ab8bea4292854c6bd05913f863098fe09ff31bd47fc50a79d6a193a852c6991d3d395e72b8c8c9e7b16cc79e8074a1473a2c84c50a18182062284fc6c703b20b1a84ec3b30c8a421a3a5c7c50e95426e31f827a87f317542f083f287e30fe42ec83f087db0fb41ef85ee8eab041416787ab0ea9426609c8106a12f09dc84341c98aca072273ec34b068e184473e50958eae042a849c02701961c92848c52d0cc1423e353856088431f143b0441d883a1082846c06909c1422e1f38468a113161470b50878c3240026c3c49d1b0d421609e84e0a10714946f05081820e138c3508e8a9d7317d475c507f8d861c6283ec6c70c7e076c2bc507b8bb217b412550798c2e1c2283bc1eb005600e40918734a0eb126c0865073882602ea838c63d0d8e15e2837c49309b541b607a8106a0d715641a5506987c20d1a833c081013d414e3c2877aa073041481c810c815f01dc0574763a0a61d1a3adc0ef028a04343ad87628e27388472c87128f631bb4833880f0f6221ac38950678cda19dc832ceaf1c6b38d41725063877a13da75cceb91d3d4186090905701de1d1c3ad810c9dd300d4774505f8ffa1b4a82ec50d15d517062e08eaea0b71cec422505981de) (ReplayFast.packedGroup 6 0x3bde31f907d03b615fc77b51e789a2479623b8828a3c7387483e839106d5201e30683bd100d478623b8f2aa3bf19f438e47078e121764383504ba096350a430c79310c13ec67d88eae9e2b116c78a47978dd21e5a79ec5b11e7939f61c58e7ca2db048c8b64003807a000a3aac1290ea93d6e37a8f5aa38704c48e151bb870a46ea7e5c6991f953c860778f20a30720848c14967999e259a850c12d214120de0fa8836a37300cc8dc4f0780823c1a8cdc4fd23354776094914aa29b03148a6514f818a453a83cc38320f141d60929074a277035c89d41c983ce07228d5c39509bd45861cd91aaa2af04f48b05049872a455a0f0c1e120913ece2f98fb28c3b18a430e50db8c0e436a81ec6c7207902be05f80aea08f07ec8234a718bea29c27fec5f51ff920ae358882a904f047c41348258d62209220ac07f0829476e09c906ca27b035c89e4047806e011a024c38b009144860699120a3b30e5487c4fd38d4e3f4a749c38b1d253a0e0198e82a3af191405c8282a3ab071416351d38b563e528e8d1790aed473e2d491cd8d3e3cb28e5c39d09c547261c280d10e49471e06f80a4a38b0e6426f51c38d9e0b4a0d8c1e70a9a067c0d851c18d3e15728dfc0d7017644f404551bd843209dc04551bb8a46101421b51b99d061a9c7ca51b78c1a197a8dac0dd23291f4e3e98436a367178c2f68422a363037c1f39066a35f17542f1824aa35b0cac1a34e6583fe39928d5c6591c55463606f918ca0d30ca483451a981b211828d3c6370766182c2f741519076054401251a58c020e941e64f07826a3c1a8d1c3a10799468675b8652a33f1a747bb508da0ae03bc3b140058e861d5c056800502150a06036908c84f30a042f18278a33b150430f872c96232c4470e8c90a3370edc30a84ef0d061c2a6a2c60f1a89466614b831a87e30fc41f7519790ba20442aa5195810239c236dc6b5097a1b6a1f8c6191ce20fc28b2c6330aed3eb61bf832707fe4592197c41d10a645e4197863d083d39f67d683291cf9464e07e868ca2e30c9c8b85191805a0dfc39a511ba236026a8c7c38f00e9453603d914ca31b0f8c04f518b8ef2062a664c0df199146261ce802ea30f1d74085518580ee058c02c8f0f0676026a835c02120d500be09e802ea307007c85e81dca303445c780818c86970e5c1a5517f81b645f61f5809ea2f7036c04f517986520e2c1a35177872a136a8bac0cb0796026a8b9c079013545c61bc83589e430484790810ca2df048c0f9916d82160b4c8b5c7ab0ebd45a603b80bf0159459e03f80d3013d459624e8358a2c707f473a5161873214cc270515f81ea44fa008c011002e01d28aece8b020d456e1bc83ff086d45661958348a2af0fac1a351558d761ae41b75153889a3c8a8a8c63d0af1020e04180850bdd453e20280aca0d70e5c835514d880202b283cc3270aca0d6a20ac0d31ce100be01780db00e9103e20784150bdd3ce634886fa86270c4c83c42738c0e3ce2136c26d04e617ba8a5c0eb02094526034807108ce182c230402380460d940ee514780de01c42b985bc846b0794167422b8456171c11a51458e62450e3d582cea28307ac167513f8276041a001c7bb0e6a000c1ac4ec1819a3b0289ec08904da02ea732c0e51cc944ee13781dd003602ea89cc02d07021cd2834c39320d134162928d04a0c3030483050198c2e1a0480c51378f7e0d6a89ac129020944ce08f80e9021544be2a2912f067e2f5c898c58117a144be2c78583067e2f3a84ad095031144b6019802f04a144ae00c810699ab1cd43678cd4a25304ec2715127820e0af2891d123057944963429123859204ce09980f3020d33563d482d099930f9c04f4cc5998a33240b18cd4998b0594662512180fe02ea662c1671989447e3ae810ca117422c68750a78be6429a845c5430a8a422a88ac1730591422e8459115223b16142c78a34a2371cf40c55095a12a1dca646d11b190a163c646511b8b06161464351198032027a88bc121021944562a18545222728fc2c18a36a22302cc20f510f85d244362e884e89ee317f419f8f70a20f33ec2428d08a1f3150c2a3834aa1ef0f841c98348a1a31a1478450b38d0a0b22845c5430a8a3f8651c8a470b0229027aec5430a8a018c03085b89dc7037c8454ec18e6643e23cfc79f0525357606f84609aab05340a48ec097e71c346028bf29a9f0a6432e4d498a861514038806f0b7113d627a8c609a8b1a8c3854d438c421aac7574cd18d4e3f82667c5170a1a2d524b3cb530a222d8a240c3910901011e01c80471a8921fe39887ab1cf50ade2ea85db04fd012e18182ee808f00f46ab80471a9e1a8435388751ab60adc1c8838b1aba012c6aa42b78d4e1a8401d8d4b007a355c0248d5509023574025c04b1a92121415b8d4290eb04dc25184a9871e137a240c1f91dc5012e367854d12cd0126194834a808f00ec6a5803d1aae3344023813709460e3c26f804105861b7c2b98f5c808f00ec6a5803d1aae01046688ccf008e01cc16181d300923d72023c0471a8e00ec6a5803d1aae3344667804b00da038c02082c301f601243468f5d066212042ba836b094f0ef420f404b808e351c09a8d5b0076352c01e8d570082334466790d10092012c03a8875097a21fa025c0471a8e356c01e8d57071a356429181992165011e01e8d5719a2))) (q (q (ReplayFast.packedGroup 6 0x1b2c26c92e918494c2e83f8e550d96136461d92e9897a4ba2984c96716f53f463f987271fa24842983c31525d54c167e3830305920b1c099883685db0c0c1764ef99df21bf2981c20705d106fe35381bf057d4c060f7887e9def080477b52ff85fa1bf297ec58509ba194297dc2fb2059426e106829721354be642d8fc8a27707dc89d52f783ee0ab27fecffd1d3d482662f927f18b947de9048e9ca25b08348fb43c38bda0f041e1912d00494b9624587e30f211b06360868ca43b4b946194035806a487297ac5071c790b0637984770d924bd2018c03300620b0297ac6a50d194bce31992f2837f06fc0dc81dca5e716748e8855aa5e302e413c52ef85620abc38f877b035d4bb6235867908da0b9461287b50d9221bc3468ecb0a8a3172585c33f24851c2e27e870a96132c2c2c78b08a5d718bc75752e98a063852973c6ab10aa38847658eaf186618bc972d1fd15d94b8e7108d42a5c31b1c79952df83ea077296ec6210bea3ec2857d0af10a94b6e5188fc914554b6637986391cf14b5e0bf817b010e02ea6fdc5031bf54b566f88de9090a35b2969c39509c5472e08a91caa4a33c2416382c903aa04cc15f8e830a8617bc07d9250a5a336ac6bc81631a7d4b3e3528f68a59b110c1d983f2a597042416452c996f23f245b8503b81d2047c81d4fd79fae14aa963c6af20b62142800c61720324002962c395069d397e72f91a28ac3131c34a92570b1e3dbc408866f109a1b4201ac0350066158290ed21d0ab93dbe34a833f1ede495a91fc46d247d0fd622a860b09f20edc1fa400f801e071a86bce87067e435a961cbdf24a6293a960c59d20f9402e2a0900aa57f12f4428929b090d1b363ef86990dce14fc743833f107e1b342434f5b8d923d6a921c8550fe248ac237885b0fbe21743e6924320513fbe3038feea57b3a5c7e452bb8bca1a3295cc14f1f354ade27c924aa56b12dc37152b38d6a3b0a958cb0703b631da957c63d0aed490634c86e708da4902956d13923c54aae2e7867705c94aa62bf86e2a54f16048f852a5826642a2951ce83057d4a862a68340a53f0e1c399529d867e468a94dc57f066a156a912c44124494a6609f923ca52f215437e52958742203a7c5c6010c623e2a949c631101d4a460a1923ca51f1b442418fb2a4b739643f8846f0286496a946c15709154a2e2bf907ca513010c022857ca463187c91852878b0a2142942c85b0df94a0e09f8ef29dab053c76a5281834a077293fc61f0b0a1ab42b4527d886a031c32985cb07a549ee016802707ad49e6788818aa23701e40638159223549de308855aa07740ec0855275805200b424752738b0a1ab436952418a824902938c143190204fc7cd400f8f12003a937c3bd09e549b621491a2a4d70ef43fb52278d3617dc9138e868c970cfc34d853f074a17dc40887cd101e3a1c32583cca49f0edc9275239876e492c0ea84f3247209e2934c61d1975499e2ff854ea4cb1ab42b35263a46e2942864d0c92051498640e81c50ad120de41b82b8a4bf11dc346525d827e0ba2428c69510a1496e27485d105cd486634a92189fcf11b47f352598c8a0ef42f75257867e3eca040c08102a949560ed82c6a4a7050c915525184320092887c7f11cb2443a927c441249b191420d48518d5e2142925cf9b2272396a924c6230b1e17cc19f8429248f3ecc404864ea48b04cc0bd524382ba123a920c6b5107d3f763cc87ff04c619440e28fdc8f031e04007523f897a122a91ec46f075613a2751c3a51d4548be1d9922e865b0cb491f43c98792194a2aed08f247a157291fcfd319a248f61cb8346a47711041d983f4a47305e41624e778c1639da91bc0970c0a08c291ac3a107a9028606e80a09d473a8c91552338c0a203a76fc6231dbd48c62c28650a45f110420f4e3f8d4e38fa76aced505e948b63ff8652a45711bc91450b58be642d2914c3a509d10a8e041809e84a30a8c0408250a44f2024328522587661fda911c0dd01490cae195834ca4431854775521f8c4a194271fc6110ab638fc2ae521d837200923ecc05d0fb210da90dc55d0abe0e2c1948611068d486635784bd0da9485e022836700493e9626f84a91f49485675184e8a137076c84d50258d8e4092909c24f22ce09e2908c46f09d1483e127916720054836020920b807e05fa904d1790ab60e447dccfb90b7a156a903c4df026e0b12762cec503b94816356861f0b0a15a47cb86d29c5f3b142ae8e2f0ac11b6e34a86daa40706b42af4f87817205f271fc1b91c7d3b767c385769083182c31b83b31ea2106c20a804907e51fde3228edc8ba70e942e9880f0f6a1fdc4204e498d4a3922856c0810145405e2c786930be642b46a1828510d6405c1255127a24e03d415e51278576070c0379126a4030a9430686609e8b18cc32f8f451e6547fe33e82ba9f87083c7e151f5836a47d28fec1db23f71b1c16351f9816610728fbc6390532183432e824b0afe06b48f851f5842a07540d551f3850a198a8f8c5fb0d2e15428f7c4f109e611fc1e18024a3db07640d5513988fa0f04277505f876e3aca737c4571cdd0a368568d43051a0a3c435905f0f3200ec01b8268a0bf350c43588111f6621a43fe90ad0b1e1aac82f86d1026244e43d48e7aa3d718dc20f51e98c1a0844125505f8b1e417c6a150ad8c4217cc6a1858f2159) (ReplayFast.packedGroup 6 0x43847d949db812e48dc0b7816d019a040c0c6495f8dda081441e495b876e13f474c483d874248ca3edc6951f091da6373883d107e219c42d85c084ef29844af87690fb609dc667476992be256a1f6c5ff0e710a3e1528f4e84ef0a3c18786a5057a04cc15d87db09ca1bbc16482c50d0a1b1c0fa81a503ba1da42a58e830626083414b85011c960c641f691db04ee06023b4c95f12b60a3c18786a5057a04cc16281c505921b1c07f8eef0fb6276c0a18a2b0c42145c6188c3321de49fc542881910360be42fc8769106605ac0c192fc94571f6c28b8c3493b72c3c515495b851e0c3c35282bd02660b2436180ff1dde0aec3ed846f0d2a30ec64a895b097a2d8a420c4431081257e14786c90d4a0c3c89147db92be2c2435589db0fb6163c2f9828f0d2a1a9418782bd057604cc0d685511016204489182c50fae213436381c510a23b0c6194b558d2a11b49634b0992be1f6c2c785f3051e1a54352830f057a0aec09981ad0aa2202c3eb895b85920b1436186c7034a07d44ad81dc8fb7257c6128b0f13b641fc6458c310d5e12f42368fc716e20a3c18886490d2a1a9415e80ff09161f6c3f18e21109e350c5aa86d1062a1b1c92a8b0893b7309414790190582276a742c6c7255d321e23692be98b70a141904c25851e1a9418782bd057604cc587895c96c7122c3ee8818961f0a3c57dc30f1ccd276e1478e4f13b52a4618a8d4293b7276c14786a5061e0af415d813312b9276e4ed8a6116c5276e8778a9112be17e41028a1d05f241fc6328621051e183c35186ef0d2a0c3c74280ff0266276c57d83150516350c9768b0e93b7257c32489db204a0b2416286c9038a30949048a9f9f2e21424afc95f190e2a7c1478c8518b53b8634184ee953f2a7c1478e4f8c2e40225e0c39f027e13da54fc28f1c9e28b454f82f90d4a0c3c15d81ad0e522f04385c6150e15393e642828e9bdf025c19f85ff10221f343c78e8707ae48dc2bf8c9b884a47ca643c28f18be3216304900892bf0a3c187895e98c70a7c7704c39897a11b434a87df0ffa30e42464c5d862a18bc103906498734a6c428495f851e257c61c8c5d1c9e2dc262ec28f0d463bbc62dca6116e9257e1478c3912be13f462d8c870d4a3bba62dc28f0d463bbc5e0828f0d463bbc51685430d2a43bc74282c105762a7c07f8c35035a0be4102846d097a4b94719495f9a8a257c6434c3998be316c601c6a31ddd2dee3e187a896f31f0c21b4b5598624a1c6424b0f90d621a43ff87df0ca24a6c2474aed817219143fb85ed04fd276e2bf858520fa31724d7c5fd1ff63a1c0d6857f235e19724afc6090e11257674182c492b707140ed927f192125667a88506923b15fc21286629233167432e472d8c620e8439644f383060c82203c3ab25250f0e05c817e851f0a3c83f8c9b12b625645308b7907860c545878e551872101c60183bd0c8a02e43fb84f31ca2108c23292c90a0d101e28b8c6287870a3c3658e5509b230e425e8df88683178c127428f94c20f0c147834113b6101c25e846d0d561a5442e885b103a1f7c3f387fd090e122c90c88510a360cd41c181290afe07cc16787a30f7e1d5c899849f064e41e41ad927f0af62dd47f78b70868324641e1828f0d2a0d0497d92ff135e43bc96d4341897a11b435586e70d2a217442d881d0fbe1f9c3fe921910a2146c0f99275090e122c1c18129059e1e8c3d287bf0eae1ef4899849f0e2200f4193907906b615ec2a0924106820b7c15882af0c021c7c1d3880e9237181c2ad49198d960f0c25e8e5512bd101e817895c878739541478def0d2a2d5450782fd0dfa217442d88551cb24b9c18a8aed141e0bf448d891f0dce48742a08627080e246428384f30bb20e7c407820505be2a145bd830d23ea05241e14919862a2bb440e891b123e247448c86ab076e494427b813f23322a1410282e907522f9405c864524d6119472e8e5125930e34956c44500e9466618691988753189c2a08315103a0b7c15882af0752203a203c6030bf62a148778c3087530eb41d484070e424c24412878703ce071a928c3b712361bcc341868708fa0b2489182c702660c340e281d503a20afc93f81c3186a184431c925089e744e427984ef029a052434380251f6b07541634b7ba4de4ab4619900b08d613c2588c85b0fbe122a2e0c5c11d3d2a8e076875494c33f1c98283031fb63ef433e86c70faa0bbc89385db057a3b1409982c492bf13646fc495da59243bc530434386860cca2bdc5831055102e80a8fb522010a3e83f8695051e2dec7e38aa3146640bc42d87df1caa30ec23684bd091603fc18193050cfa0af2147d07f12ba257c6f784e50d2a395461d846d097a1abc51982fd0dfa217442d87990fbe1f9c3fe848b090e48644288103020215fc1c181f3059e1e8c3d487570f421cd4085849f0a3e0d441ab840b081a2c4464882070d8e15ec2bb81c50c6609941478c94a4a707cc3aa4defa4a641fc9748503261637bc28b8a0f1f8e2a1417f83031be537be36584d9146630ec7e384bd1bde2a8a985c6cb09b228746128fc7097a2a446f7c2ff060637ba974d2e924a54c26313856aa5d31b249825253a0fe3954984869526164ba45f98517123e246c50782fd02861bf442a87f124b6494c908831517520e7c57687f70c8a02e4222843f261b11947288074a5d3)) (q (ReplayFast.packedGroup 6 0x3404e81b31a411cee31c84c70f8215fc31386ad0a1a1484289851112b21cec808885d10be2074395856b0a560d44212865f0bb2182c20d8b9c8e77144426387c10afe1ab437382fb05fa200432f873b084a3f5c36a48018c16183453747c18d5a3e64415473b8a26189c3568541098e15fc2c5858d0cbe109429588051006200440e87df1c4215ac76582d90e7611c423983590eaa1f047d08490970f2d9473c8a6292b32d945a38b571c7a02e44ac4b838d4e328c2888b739caa30f2425c6a710963dcc5894b198d5a17d42c290ea90971904353868f0cfa1c6c16381c50e2a2c5433e8e6a8e2b17d493f91091d3d190635386a10d4a32ac4258caf0cfa1c5465387170e3a32843208c0d0db63954621484b8d4e1a9433e884b1ca6310a425c6a70d421a94655884b0a2209da425c6a50d4e1a84655907f14c22e0c65786830cfa0b1c1648e55038a310c25e851718da3cac28d8c0d077a38ec831817923d6329c3108b19040e0c546a1886b10ce1e643d78ea9050a212a58ccc0d179628ec58c92fd0fee2aac856852d26692d9e068930096b312a42bb4b49844a0f5259cc42707423eaa563c41b11a70e3c1b748d19caa2d6446888d316cd23561de931e91a3234446a8b7314cb13ec86349df8d0e3d2c0cc91c491a7145428b88d3169123564ef8b491caa23545ac49df9caa143c5ac48d58a22234e8858b8c91a32e2c4688b7311a62e3472a851116b1234e5c588d116e639545ac910b0a1e2d22468c8d120fe2e32468ce5516b2234428b8b6691a3277c9a68b391f3e216c0cc88d31caa2d6428d8b49077a1f9c42e87ff0c0211b4359852111aa23445328ac701721fdc72e91eb084a14b41a88853170e1884327865303e205fc0848133093e4d1425d84bf1d8129967cf885b0fbe21743c788111caa2d645328b7d067e3a1c7e5857f096e12f43718b88a03f1a7c80f4a65a1de299417f8203246e4d461428eac91af06fc16348d39caa2d6428d8b4911a6235c9378e3b2272396c34381cd1e964d44223853aa6a30dbc03a844d23f14d3e05c87f71cba111c1b7534d9caa2d640cc8fc10a362d229a5c7271f914d2609e8075071e0e6420e401f8036007c0aa436381720ef472d83631cb902ae03b80aaa68f09148da51938d1a464c27581548e071a7438144859ba635a42428dcca68b36946d484851acd4d0e743833f21911e3604b86050f194d0642e8f6a9f9b085c7e6533fa3e24cf67938fc8849b18e41068299049a09f23fdc60b0ff54bfe34c92fea5430e0c9504e798de639e292cc6f324b139de3798e76a3d7112c8f551bb818a46ea8e1c1f3238542860ad90a096130c34584502b8d3640aa984c6b126114b3630592cca0031bbc8004e878d363a1a85cc69321714cee2bf85830aee32ea90bc1d7242d4ce62bf85830aee32d2882d2d701ae05fa48cc4fb26721c0c48c867d22094ce62ea85d90abb1c7434384ee89e31a9c89c84f10aba06e472d46bf8d7e39aa4d1c20713451fee22a86608b9f1fd43fd883f0f6a173c17453378886106a99ac0971a794cce1429236a6631a947bb527d819a49f2997c5450c66197c04182a520854cb6221850f18454cae453818ea18f1a948635329807a00e424f53278fbe1ff4643532588de11b46175319a6323f228c6c2051bdd42de152830d1fa6070485b91af04a6084c8c69200a6470cfc8d150b18b061f6c8588ef0a633160c98c532188ee0ef471e91010a5a3efa98fc0b91cb91c2618787089cbf0e8472f51a3884e468a98dcca319a22aba86ec58f21f6437498d531d80d2118a798c61f0b0a3cc298dc6230856193a98ccf8d1de13cc67988ef0a62f43643315315884a14f2928ce9f1ed617d45ed505b8a7e416c87d503981d240e276fc5f71dbd0d26362925086530ca41a44d4f8c1a18e46a753138a0e49ba988c6210c9d4c3e316883ca6171bcc2a2863f1cf143d632f83ef0afe43d22e0c847108a1c9c71085c097eb2bf48018bf49fef18dc7fb52fd9632400c60652958c024a52976c53f0bfa4b9a974c1c504f14b9e376862f040e203a3c1c7b90f05407680e8e32a5cb1bb410285f9101d43ee34990faa5b70d9472d52c9889614ea907c20d241d1c1e27d8706a00702e414b864520054b1e0cc8f8695330c3454c52bf853e3ab294dc351104948ce22a9232a527161430e528f8866429a914c143245149461b484b49e6b18dc3058f34a48f066429d51f58c5e47d23cec4f90f3948fe362863f0af148ce3058c62a38b14e48e2853aa43b08dc12185eea413058468f51f58c5a2b9a8f9c4550cc5443686c910d08aa134c2828538a21b0aa478a90d9a1b214f42678efe8f3b115429d42938f3a0a4a26ec4dd1d7143862f5827ea19f0d4424f50afa4ae163c4288bb4a0f30bfc7c250658a362d3a7fdc6a7190f1a546434f8584063b86145923685bb1c9c7e882dd0df9392e23785c2999f080c145822e991718fc86749199dc21c0a3d6c8231f911da63d682e48b9318cc48c45c38ed2170c2e490af1d3d30ee34a833f14552a162fa86e70d2a3a7c5b8885d10b620443fe8a849867163c9234c318d2a48fa612c06905592dc629f8fd91f912c2614b8b0896c710941eb4b0f88ee13dc5878e8e849b459c1264b0f876e141a48cc60712312c2610690b685d744341754a858d2a163c9474a2b8b1e) (ReplayFast.packedGroup 6 0x18bc757831514c20b2472a810916ae11b425e88510a36127c2bf8b4712e30d44957440b8d1e1a0c20542dd85ba19047cf86a712e229bc81789f092e31a9c320868f001a15d44b889c70d063caa4e3ca93205e287a16ec96f0aea1aac32086a70d1e2c4c5628fc705ba4bfc74f8b650bea14645bf828f168d0b764ee89c7143e18bc18a82dd1c952b167cf8fc715892c4e53086410aea3e7c4b786a70d063cac562cb3713e2170c56a49719f3e146428b8e9f1fd63ff453c9045201a29ba4b7c837001916fe1c881fd0b7d25b642d8e9e8aeb00342ba863b23bd25661db84f6923b0fcc2834863a02a44048e58348909748ac74b8f9e906f19f492a48018d4219f47868fa48aeb1a9c530800d170a201408e8c45097a11b4400863d181e17844b8896d0c821a3c341867d147a4bfc163885b03b215d43ef84870a2a0cd463783331cb613da402c67d0591200600686410d4e19f451e8a61170a4bfc42d87e70ffa0b2472a8109188a11b425e86af10a23edc24f46fd8c661a8433e81991caa0c847a582a91dfe3c542d28b590a79174e3f3849e8b8718bc103831505fa218c97f456b807a00ec9844409838a1c520cec029005a1242006c00d013b19f4982400d8cf6003432086a7013a328c5be86ab0c5e0c5475788670e4e4bfc51a409d8cf61a9c04e8b85033a09dc353867d059204742888b56833b3ab404e85c3001a0a1432086a70d0627740cc831d061a298c10182ff205e21743c78f2b246e2cda04ec6410d4e174c33d868f001a19f4163809d04ee28f417e82c9026607142e1871525fe32a442e878f1d5a081c14282a5155a20dc91b83170f3a2f3204ec1c5040e18ac356854104aa1b9c26387151952027414281f7054a0774556819d0c063fac17d885d10b61e3c3cc881d101e1ff4118822d04ca15ac36a807703d606cc20480bf0efe02b22e9c00d0d5a170c32086a70d1e1a0c18a8ecb10d2219c3fe87271f3e4bfc97d880104ee131c77890a520222c642f882f70a260c6c4028bc7054a29ba2e1c67b001a190435385c318de319c5b283151d96219c50f872725fd170e42582770cf61a9c2e18b850a2e1fe22e1c68f0d4e1904006867b0b861904353868f001a1bf433d8a3d05fa19f416381c5040e18ac2a082550dce1a0433f81991caa0c8418e8c4503ee0c340ee8aad0352180c81785150ba621746078bcd103a469c93f8ca88dfb0c5437e45c388de328c5be86ab0c5e0c542e182dd85ba3aba425c67b0d4e212c48e850d0a123954622491d898e190433d800d0d4e1a3c33e8c6f18ce2474355862f062a3b2c163886b038a02743cc82851d5124766338b1918d1212e5c2850d16c920162bf8a011e6e28da400cf2b13e11bf63568e4b1d960b7616e886685b73e347cf400d8d4e0b6c0068b1b0cf719f438c400d9ee60b6c00682770c821a9c347867d19460b1c0e292bf0e2a32a216dc8010c82003413b86a705b619ec37e8fdb0d1e1a045be86f90bea18043018b7f166e18e45c346fd8c821a9c33d86fd10ce1c9c97d92ff1f3e1a0433f880513e2287c4d891e125b242745088a370db62802402c6a714691bf63558d431d963abc64e8c670c5a301c1de844b0fed19ee35586410d4e1a3c72585170cf60b744338ecb16e519ee32085170a321a9c347867b1d961be443386011fa204fc7798b37244a2d1a33dc6a716e50b6e40086a705b619ec633851716e519ee33d8fdb11a119ee3538a350d56190433e92ff10b60b243f38109023a30f423684bd0a36127c603835111a90b6e400800d04ee0b6c32086a70d1e19f41638e55038a1c5495f851b187d0b6e4008641001a09dc353868f0cfa0b6c16381c50e2a4afc60442db801a09dc40092250d1e1a9c3208801001a09dc16d867b0dfa083432086a70d1e19f405c931f23d60d447fe885d103a201237ec68f0d4e190416d867b0c8a1a0433f85ef0d4e1a94425926b20061bf2425cbf50fee1bf6225861a8cf719142f683bd0172475c13f81c5053e1c5463442db8c821a9c347851705b6085c71882f505ee04fc37e88550fe219ea16dc5170d4e0b6c3fcce5516ad0b6e35586410a2e11bc2a086e70d4e1a3c16d885b10aa402c3f882e10cf748ac9128e5517550b6e23786e71d3e1bf42e282d905b619ec3fc921090031a9c00682771626200457e85170e75200634186a70c82200425b84bd10522bba400c6831e562b547cf885d103a1a3c33e8b19162a2004571844b077a18dc20d8351100b475498448018a361cea006c6a71096003458d86a71001200e56292ff138d2006288873b9caa2bba006c84b098e1904353868f17061ab458c800d12de25ac6548fdb053e2e14400885b10be1ff43958ef10daa15fc2c5858d0e7604b416787a9147a061c39a4801a5fe28f239dc6390a56109432f860b056e2f3421380b9181d027626383210636060c17b901110b6217c3fe872b1de22474295400d8d1e19042638b190d4e003472a8511187d00363478641098e19f416381c50f8215fc7ed86270d5a1a9c3528639053e0034289873b0a223e7c42e885f103a1cac2b5852b06a2109432f85d9083639545f3400d853e1a3c32084c70f8216342c586270d5a1a0433f818306320bdc18682b52022217442d881d0ffa15ac36a812d0a26144416787a30f4a1ea43df877d00060d6405e80c7019a)))) (q (q (q (ReplayFast.packedGroup 6 0x15e42bb84f706ca285c0a8907d15e9054649789310b8605445ae41af832e1acc3478149001a1ba42368b711f3e216c3ef833f091e03b442e88112056068c7e584bf0c4221547108eaf1d0e16042c9878f07820c54159874d0ef6041483c81ae8783088c3508683107213dc83183c11826478c57248398d4200340a48f9f10ba2044743857f1072065c359868f0dd211b45b8885b0fbe0cfc24780ed10aa3884757902b10be1dbc2fd853f027e053c4b887f9148220dc4e649718d42234441b8aca8ff31e3c37482fd05be203c1d383a30ff120e64bb907d11811fe60d1802b0e3e4bbc3b989da89cf088c0a48197001a1a843418ba1077a13dc3fc814f1f922cf442e85c3103a2b6c41b931f17a20d442c08824844705240cb800d0d421a0c289851b1caa30dc6278f2b0b822ec20a4c1a1032e1ba4006853f0d421a943418cbd18fe17cc3108971192e3cac5ee833f09ce307c214851b18aa49b472f87cb0f9e1fbc41c8e8720563b7c2bf8581035a0a141118cb7156e0524186907a8293264427b8eab029205345ca8207165648fc90b8c8a89cf1a8435286831e562f744c88993001a1a9c33e83bd09ee139c43588111d0e40ac2bf8581035a32dc31e85790aee0d9472d81a923d9139e52683bd09ee3cac5ee833f0c4226444c984e718aa1acc757821d172a0c545959003263e2adc8568049012e34e2273c3bd0c4217cc27393211d0e489c65b880b0fde1ac476587d710663b0c412864f04b20d44212924d165525c635086a5032e144472a8c5492df141c71d48039caa30aa2e0c5f3067e17047cf47f99e5627d23dbc4b723c91e0e35086a50b2232f20d0c1970d4206843c1850d19251e0e0cb86a103421e0c00686830a1a146428b8c01186e218c7e48c8f10ba1ac440e91031d851e0e35081a10d4a32f400684e50d4e1e0c2da8cb70b02140c70c4783832e1a840d086a5106e2cac3c1809d17291e0e27283151bf5139e2bf8581202a32da0d0c19703421a943508e550a2e31520d0c4e70342065c72a85170f051e6e31e86a70d421a0c33e910106d2133c7d147838d4229845ae44e7832e1a8431386210c5e32c441b8b24834311bc00685fb0f0614840cb853f0d421a3c7e4885d10aa1fc47108e590a2e0bac3cd84e71096068409f92c71649139e72a8bb085d70c549738eaf0ce2139c175479b8f061a849128e5515e91e0e0cb8519032e1a8439dc5170cf739545f64641a5320c122e3c5810c39170675f926c8b233f2400641a190b61f7c42e87cd102211bc2fd86e7067e192c8158e872052123c24381a10b261644112812b035e1e0c2664153813a2e5a0a8c15303b205422bace871e4e1bea15ac00d1bca37dc15a8db286b712e46e943018dce14fc20381cf90ba3f220cbc6a10d4a19f40cb87191985065e33d8197001a1a846408fc910aa1fc45308b9725861a840cb8c81001a3f245308b9710aa1fc40e78c212522293a0e7c6a1032e320465f800d1f92217440e899b132e19f41d982c9058e395408b81c518ae073c22081d7256632e20ebc63d03b2107c20d80b71fa9073e2848c98832f1a8433d899b132e08745cb800d0bf61a8433d81971932429442e87ff0f9a32fc34181cf2646188c2158bdf0ca60edc14284f70cfa445419041cf801a17ec350867b1932429442f876f10aa396442d87e70fbe21743ff8811197e1a9c3418c2120c604fc52782fd039e158c2c0861f0b6a47c4328864f1bea149c186816d044e2ae20e7c6a118423264006868f0d0632e44318c5709b211b425c8df10916121c18682b50206040419c833d1bc22ae46dc81eb040a0b5417487a30ce245b43df835b093d065e350867b1336265c65f800d0bf61a9c34786830cfa0664795821d149e2f7c9288b97067e217442d82fd10221f343ef8e8724da15fc2c08c211972418c990863d0aee15e462b804906ca3f2c6f48e5b096e0c340eb81cf032e0ab419042dd90821412006c6a10d4e003416e867b19590b7600686a10d4e190433e82dd18d64c145c0830110ba207472a82c71882071428d8c0b077a28e42e18b17106e4c7c64f835126110c06350800d0d4e19f49828b810c824bfc51c42dd801a1a843538e550a2e310214ac85d103a1ab433e91d50ad10036320800d0aea1aac16e8277060217d4852885b0ffa3bc42bf907d0d4e15d416e82770a220a5439d4301852a15d432082dd04ee143400686a70d1e1a0418086330b823e7c7f5896f15fa2b5452b905f100517062ba82dd04ee0a5400686a70d421a0c2e085130a222b8c4318aee8b8315d435582dd04ee216c3fe8ef10afe41f400643018d56143458a8c690602216c3fe928b1de10c067cf8ffd26162f1a14ac6410aea0b7413b862f0d561fe475788670e4e42942fa85f10b8e40443478feb10da1cac43487df10d61e6426385c10daa3bc40f9857f0a1a0034353867d052a4bfc51b8f451e6610940e2852b04c604b40668e90852b1a3c0ce81f30afe1a9c33e89711e8a3ccc21281c50a56098c134812d019a0a5401b879b1d4e1edc1c1830102ca12424b8caa716fe398c63447f98aea0c542ba82dd04ee1a9c2888a610ff10b764e382dd10b61ff43f3896f0aea1aac00686a70cfa0b2472a810915de11b425e88510a36127c2bf897115c5271e16e88551c42216c3fe87e70aea1aac00686a70cfa) (ReplayFast.packedGroup 6 0x204438886a1039e2ae4111800d0bf62f7c19f902b1d0e06b42bf874c8ed3141c703474d854a0c348db8253084a02441eb42b382ae43c462b8251897240fa0e7c7110d42073c5ef822102a6052472a84f518ae143c61041cf8d421c44006833f078a054c11185210bf61a94347874d1f3e320442e885b0f9a1f7c991819718424bd462b41538e221a840e7815304a22ae20f6d02f03da21720a9c6a10e22073c006815317be0cfc1118c99029217ec347860d054a0c342c98f4110261fbc61087cf10b6293c1d083d50df60bf40488769172d09463508711039e293c11186a10e22073c0a98bdf0292003434782ff205e094442e918d172d054e3508711039e32640a4815303c22ae20a9c6a1039e1c440a986a1039e1c4464c814924662cb41258c21001a088c2fd86e70a7e1a3c34182fb1e5632043c18f1e84970a3c27a41cf839e0524350824b05661dfc27a8c008eff1a840e7824b0566146c39dce55186d0ace0a486a10d060acc27a8f2b0e762fea27ac6a710810ace3418f2b0a32146c35088028497092c0a481e1861a0782125c2230d421dfc125426385fa28ba125c6a10292088c00685fb039e0c34152860b0d1e092c1278201042208345bb8e6d1619092e35081490446073c186824b0d0219fc11d8a2f234e300428c8c6125b22c342e184f484970a94305824b23d208345bb8a2f0b862c320e7c00d044617ec0a486a10d1e073c5e1833f04c60acc15289490aea1bec2bf885d10221f3481581ad04a646bc0488b63236d252635081cf04461dfe51782fd09eb29845bb42b3839e098c3508aa1001a2f0c19f82230bf61a9c352868f0d0628bc28382ff205e025c6948de7248642b419584f484c71a840e7800d17860cfc11185fb0dce14fc352868f0d060c0c1868f9116ee2a84517885d2486081498782b318c107860cc8262839f003411181e1039d1da6108824e84c70a9419141e192e220440a4800d0d421a3c131859303c24afc52d426382921da400682230bf61f3419f88112056098c34781ed0292112c408800d1d0e15fc33186a1053e07844e64769801a088c2fd87cd067e204481582630a7e1b9c3b481490d421a3c0f68a06845308a46f447698f9a0e845a4930e8b271834152830d135d098e2e88b4883c318bc408800d1d0e15fc81581ad067e1f3411185fb0dce052429f86a10d1e1a0c0f083150ed225244bb83d707aa10942e8839f0cc607b4131877f09ee037483342638b262a5a0f6c2ff1bdd07863178811001a3a1c2bf902b035a0cfc3e682230bf61b9c0a4853f0d421a3c0f687691292098c4bb83d503c217446f749778122025c3bf8b6b060625da3bfc98506060c345344263835a0bdc17f81e1012226144bb41e18f321f341eb83d5084a17441d383a10cc60a141338263018a02b43bf81e0930b094c7168a6892ef094c54b4949867e17ec81492430df605840b4922b1dea19ea3b4c9e3060638b40258fbd144a04fc1008ea283db18bc408800d1d0e15fc3cc82230dce052429f86a1040e4bb494a83a503da281c51286370896129c33180a7050a413a0f6c00d25da0e8c1d383a5040e20448158e8703da00ac11185fb029214fc350868f05fa1d943b48def12924bba4b8c00d044617ec0a4853f0d421a3c4fa809d167a0bf437d8855257e2b6c18a876524b62eea3b2c3150d1e1a0c7b18bc125cd164e18682a50eca164a497c5910445218e1b483491f7e40f408d8ecc9073025c69b4251801a088c2fd86a10e221a3c37d885d0f9a20440a483c5067e40ac0d68251157237bc04b8e6084a3084412847f9827e0e7c90844178bda105c141479b850a09fa128c60d060a0c241284783840e101a3a6cfc910b61f7c42e87cd08de0cfc8d28523090d088e35086a50446330c388c71b0291065e23681968cf711bc19f848e8b2718348d7866089cf03ac1588e46887f1a0c33e84b484471a9435081490d0619f472a82c918aa145c28d8c7f183e06861de906302f247ac7a8896e832f12e42434151867e4324815414982a21a840d0843f04462fec0cb8c790c4200340a485fb0d1e1a0c7e486f910aa31cc7108eaf0d6630ac3cd8862887f05440d086a104462fec0a486a1034231e400685fb032e1a3c72a8c2b0a2231845308b6b062a2c0c912883720062eec6398a970b020bec2ba422383421a840a881970a36200a0a8c1970d421a0c11181511e5610fc60085110cf510fe0cb81490d0605441db84f71e561a8433e84e712ae254c517814f16ee170c586864524d602e47288f4b087e4ab2273c1970a22139c310800d02921a0c0a883b71f9221743ff84f70bf61a840a78e5516ba285c2e18af524d61094327857f0b0241f462444e78d06054479581970d42324c28882b59caa313a0a8c223032e1a8435281510a42144415a8c4f25ea306215ac1510d421a942908223056a2e8422f84330783141c70842b58d4a1a0c4b7415184461a84352868302a20ace4b78c0082a339540a841af860638b20a8c223001a05242fd81970dd214fc35386a10d1e1a0c0a88985189e30645eb87830d6611b41de833f10ba216c42f8b7109ee20443ef876f029e04fc5238e872056123c5c781ed01da170c17e8b25263e012415a87110ff105461118149032e003435086830cfa139c7cf885d10223a1c2bf8581035e2fb462483bd0c7a)) (q (ReplayFast.packedGroup 6 0x3a6c3fb42e38d5612f42888c3b04ee3cac59f41a18342019a165c63d0d4e1a0c33e8365066643142bb428d878a0cfc3b441cf897a0b72033ce550292073c00685fb06121c3429f868f00ce0a34165850d08de14646028fc910ba216c42a88110ffe1ff43f88e211cb210dc5f592bf15be18bc17542cb82920c24033828d0d1e073c5f1851304ee0b8c575867d106e4afc1638c27081230a2146c1cf0612145c28d828d15c2170c4fe428d8292145c28d84bd001a1a3c33e8837058e2fdc0e2840a80cf05240e7800d0d1e0a3432280b905963d4403384bd0a2e144413b844b0fee10741a8896705ba2edc0ed841685bb0cfc7cf8faf1f95019e14680b9059619f416e844b0fee107402283bf0776191420b81d503b60dbc03380250e9b045c16442dd851a05240e786ab001a09dc28682dc85970a340a481cf0d56003416582770a1a144416ed319106e309a165c28d07f605240e78309001a1a3c290922505960b746b1885d10b620443ff87fd086e0b860a4800d175e20dc3ed8c4685bb0bec16e88cd20062a2a16ed00314d90b2e912852107f605240e783090d56003434784bd0a2e0b2c16e82fb05c21cde82590fa85c3400c54a42dd8292073c00685fb0d561a3c7d886270c4247f463842cb8dd21aac165846d05b2358c42e885b10221ffc3ef87fd086e486486b8bb8859711b45b8428d8292073c18486ab0dd2003434782cb097a145c23682dd051a2c0431090fb20b6211c42287271c42358c16c8eae851b18bc2e18207062a0a3451142dd8292144413b86a70d4a112c31b819924020b72165c3fb0292073c18486ab0dd2003434782cb062a2bac286846f1f922dc442e885b05c220443ff87fd109610dc569824b15e50b2e1658aeb05c7170c50642cb8f5a3f242e5862f10aa1fc490881431381073e18486a51002145c72a8bfd039e312c1658af7062a1d32165c5170d4a073c62586270292143413b86e9001a14fc912874d05662ecc3fa85fd074a48ac1718736839f145c35281cf106e2bda0e7c6a50a2e05242868277135e1aac006868f040e0c54757886b039e0a3462841cf8f320c5410386a5135e18f449a800d08960b2c7a8841f039e2eca165c63d0cfa029c0598269038a3ccc82885a71cea044c16549af8c7a18843178c5115ee112c0ed8e1d082e1fda4b3c6ab135d200e2c190de9003052435283091caa30b433e82c7038a12f45fe800d0d1e102c63a88370c7a2c1440084dd862a37e2205c5830f810c2635284dd08160c245b68fdb16090c2672a830909ba102c28b86a515ee20dc625430989ba102c40181490a1a09dc28b800d0d4a160c4b38af717fa38c4912830917662a3450c85fd012e4d0a4b3c967001a05242c1868f22061f024b3c6831051200e0a4850d04ee145c28c846f001a1a9434786830cfa2b345a78b5f244a2cfc40188d10b061f6c7b8880b096e1f5c94d84aa90071a3c3419015220215fc25b8f70881713740a4800d0d1e29844b3850d0a32145c13b8fc910ba216c40887ff0ffa10dc401840b11a1200e0a4800d1f92160c3138294881705243558803257e2af42058abe90070524355880308162d2a4b3c00d25f2298426e89671581264e4c982ce886f17ec35586210b1e23347d986510c9e43ec8f886d3067a07a406884cb086e2dec1674967856647f446848cda4ae3c9c7cf48c58212433a3d6c6ab0f59137626e8a611caa259a26eca6102920034352868f138e23140cc862f02920034352868f1caa2d7c5ad858f1d721374145830d14bd231634786a5001a05244e38199241a1a9c75682a505ba233428c88c5221a2d0a466c199119a44345a949c78d5612f428b846d16da3f2442d87df0ffa121c42890fb067e15fc2c18b69166a210446842dd85ba4b223d6c7ad1d5d26be2c18f9910491d363a68eca933718dc20d49978466032411649938b2e07ac8f8499181a2032c1184985a2861d7a4bbc199063925c61db8e5b1c51068634186a50cfa0684164494997de24d496d9062925f17fc29f868f0d0219fc408885924ce0e7c19a85ef1f8a0fca414c4b7105121fe2638276908318cc41a480395e63f6c5ad474d856621a2388cb3b23c22d6a2bdc6830cfa12aa159c81b0292003433e91d50af508ee1de91ea839f0e7c97641bb8992132c5b3415381a221fa0a4c1530376052435086a50d0619f472a81cf0591088e3598a16839f1434289851117da068461541bb8d421c4400682230bf6054c497885d0f9a1d34610932317be05240e78ab90d02142c640885f0ede216c3ef88110d1e293c0dd905f04762e5c19a82fd0aaa06b415941bb8e221a8400682230bf6054c497885d0f9a1d34610932317be073c55c850b19020c340a4860d054a3f0c34092d90c6646bc0dd81dd0cfa0b1a11dc7110d42265c4cd800d044617ec0a9892f10ba1f343a68c2126462f7c0e78ab90a16320452781490d024b641db885f0ede216c3ef860d0d1e417c73b8b9704260bf415981bb04760fcc22c845301761dfe232807485670c3412982b901220aca3a6c92f10be1dbc42d87df10ba20440a487110d42073c55c860d02a6088c290800d0bf61a9434786810c6e1d3422183b31d8e2e5c152830d236e43d42bf854f0aa20cd40d692cd0122293c28182fd05720ace07f816f02e204fc159474d829218dc497885d0f9a) (ReplayFast.packedGroup 6 0x32d2009c6831e5605ac00681490b06019c009897b12fe02a42fd85970b2a3244852885d10b620443fe8a45030e061439887ab1326395490c8c4c82d70edc34184f7029200342c780670b06004c65a860b12f625fc1db83c5015217ec2cb85950d4e04fc1138c9110fe429442f872b0ede14ac2128a45029e234417e816b02da040c04880cb07e610e4024850f1d3a3132113c149001a163c0338583002632d430583b701521a3c8f0845509f231341f784bd08da0cd424387df25f1004e33e857f002615dc31982268027004c113c1490152019c006858f0afe41f4594807d017739546294065a02a3072009c6a700920edc2bf867f0c16089c33e857f1e660edc33f860b1d1206a422a845300261a8405d806509c6479205dc367008a25c2009c6830afe19f479983b70cfe182c7448ff907ce1a04221845306d600741db8045002606a476b80bb20fa087a05dc44308b2114c96c830d04a602ec0fa877e844f4cbc1f941418c16110c99792cc8153052403386a5028209dc0068583197615fc0548c83044e08a62858c22844f40542848c588153052403386a5028200342c78cc10afe1a0c0548c231e6a25ba054c14900ce1a940a082770d4e19f400680a90092163c660857f0b0632ec799863304520d9c1b082270cb6182c7008be0844f0fec0a480670d4a21fc00686a70d421a04132865d0c1a182c8a48abb1d062f846ae84e3067e34d46e582271b6909961fd899f134203942308e77035225c2114c0670d4a143c62c41418cfa1a940a4800d0b1e019c660857f0b0632ec79981410cc60a14319865b0bb2480455d81c50d4e02a4024868f053e2cbc101858f1982160c65d86330afe20d45f085fd0452202c40987950f9e09941a742298406163c6608583197618cc2bf883517c20cfc2fe902b06721f843e6878f0f320eb4132822907a909962e583a104ca308c05391ea875b0bdc9314339867e0ce41d68c23202a3f9c62c43ad840617f429f83a10e5a1f1c1a7ceed14a1050600680670d4a05242c78cc108aa2f842fe844b18461094353867d015201242bf8583197614fc0a0929d0f8e0ce483e8b2f04061cb219cc33f19f9050603386a5029200342c78cc10cfa15fc2c18cbb1e6618cc4cf89a11576183432e81f71e2a19f47a540a98b06163c6608cbb0c664cea049c3a1001a0cfc1e285fb02923f2492481cf10ba216c40887cd0fbe3a1c3ed83d5253a15fc05480cb001a40ac01581491d0e165c2ca833f078a019c353868f0d06024c0a08e030d9e37720a0c521096e14bc2488da502c6049c99540a980ce1a9c341804906560d341a78f530cfa15ec62991651899024e2128e0706560d341a78f530a6901f603e814900ce003433e930513ce11b435784bd1f92217442d88110fbe1f9c3fe8c3110a2486487d8129020215fc5c989930c661e8c2bb875706a2042c24f407d829200341dd88510b2e165490c82070dce11b435784bd00ce1a3c2058fc916e20bf442e885b10be0ac415788110fbe1f9c3b78487186249d499483390252264c3d187a90f421c7c39a81410152024c03e816d07620eb40c3851e881721442cb86af24321b9c2368fc916e2216c15887df0eaa30c21ddc00d2696211a184c00d0292019c38b86a517c23f2433e8e55176a11b435784bd10ba216c40887e70ffa42bc4288bdb0afe18cc2bb88c505910b8e2c7862505163ae2170c63d06d20d240bc84228597132c081849083431aac39b40678342019c0a486ab0dd200343418e5505960b8c31685130a3609dc79583090bf63f2442e885510223884757831507760b844668a8511ce23a456983a9106e2eb2170c2e115e50eee408800d0a7e1a3c95f8ad30b26257c52a430980ce1a0c0a4851304ee3cac28d86ab001a1a9433e8939176624d42fe924907420b1c62881c5257e1bf457b8c4b062a081c3cb42e38292068403386ab001a1a9434786830cfa0b8c25e851104ee3cac1848ba3121e24441638c3b038a306c20586fd18290c26033868302920b8c28882771e5612f40d08e550596003434782dd13d2170c1848ad1257e2e7a171c1a11caa0b2c352867d17de0b1c0e282e313f60eec2e192bf15bd0b8e00686a517de17ec0a486ab0d1e21fc852840b10aa2fa47108837260e2b7a165c067035e052416582770a2614445a142cb8d4a019c0d782b3029200343418f2b059612f428d82dd16610b2e03386831e5600340a481af0d4a0acc7e4885d1022231c4648b33119a1f6c5ad86fd11a10ace8328b5e8343395417181a102921a0c03383fb001a1a94347867d058e3c2416481c505960eec499893718a217cc310858f086e312c159840b240a20cc26484cb0c9e2d9c3284437a0c605e41de83fb0c7a427c4a4842287770524006868f1f920c2442d8a150566170c623883715e50b2e1fd868300ce0524006853f0d1e12f4288840b04ee3cac16585fb1f920c2416e885d13e62f3c3b2883715b10b2e033868320c60ef40a486ab001a1a941dd8c3b13120b2c65943bb8d06418c1de86a511f22f4c165c2cb213e396a171c3fb0292003434782e3061206841dd44098b0620921ddc2e300ce06bc0a4800d0d0639545ad84bd0a220b7413b8f2b16750c267e4885b0ffa21743ff88110d56163c778843685c7019c0d78149001a1a9434181a117220b8c72a8b5e85d7))) (q (q (ReplayFast.packedGroup 6 0x19e0d3821e80cb17ec99e854e80270edc27c83ee801b003400980930bf605240328277214a217440891f1035a1a3c43f885b0ffa1b5c3ef86d10cde122c07f82b90252153c19e81eb10a20674743885f0e5601f4033830d059e1ea4054816b1caa13d45da40a99caa286c49f8735085a061c29540938292019413b80670d4a024c641807d00260034347887f08de3dc45f085030452182c353863708860ecc1f780490835024e34186a5001a019c0098065029209dc049807d0d1e395462c8851109a211c40e87dd032e0cd499680a90c6e18cc9348c2281530edc30583f30d0219fc73b8083015208e482140a980ce1a944cf89a10d4e1a84341867d0cbe0b2416381170352120481a409397c225bc2fe8e87067e308c40987cf23450196009806702920034352868f0d06024c0548c831e562f8474380651022316442688291ee219bc36840a98d4a019c0498013001a1a3c341846f01522f840328f7110523162054c6a50126019c03e824b1846395428a8c58812701f4049824b08aa182c3418f2b001a17ec373801300ce14fc347867d03324afc53082c91caa0c740998ead1f4e4c9417b830d050a0aac37d885d10221e3c2a7833502da02a44f389d11416268c203416d8026003434788110a9e0cd43c7806716de2c1c54d8bff040e08c4497809107f102a605480f196a214545b040a982864a442748a810ba20e7c8118230813b216c7cf4093801a17ec03e801300ce0524347867d257e25dc17b857506122b7437d8bd5058e2174356862b24c101f600680930bf601f4009806702921a3c72a8c53013a217442d88110ffe1ff42a881ad015221fc0788af9106e313430f829481e317ec31282e30ca22a3c14281991c9902a60338c5300260524347867d0da21ab4626883715f21894328828505160b245478117061a0c6484c82b8813b1644049c07d00ce1a9472a8c5880fb004c0338149001a1a944288065108e1c9c03e8fc917c101f600686a50292019c0098851108e1c9c03e85f3109a1ffc35784bd09261a9c350867d012609dc26c90dd214a385c61189a1133e16d41d98837165e189432782c9084a045c0eb82c68127003434186a50292019c0098851108e1c9c03e884d103a19f479585911906267c4d082c9022e0b1c0e2851524fe308c65d84410766075a03ecfc919810196009800d02921a3c25e846d1ee1004e0a4800d0b1e019c03280a900262f6c2c18cb50bf615fc7cf81cf10ba314c3e69015183a4c8c049827680cb019c347800d029202a40328013013a0c242fd86e70b2e16542bf853f08de0cfc7cf81cf1096217442d8b0b10221f343ef902b0d9a4694814867b090e49d407880cb00f204ac03e8105127e1d4c80a8741122e02642018225107902762cb85830b2a2f544bf897b00fb0cfc23785fb1f3e212c42e885b161620443e687df0d9a4694814867b090e03c4065812b1ec10196009800d015217ec0a4858300ce1a940328bd518ee01f4648887f214a0b7442e8c4d0f9a4c8c97a8c1680fb02a400681490b06019c009806517aa15fc347807d182e18dc2258a452402198c557829f03da080c591407d815200340a4858300ce004c032809317a90196009800d015205242c1857f00ce14fc347867d1e660c24032807d013a2dbc958816d17fe3e2c514416d8afe40540e78c2e80fb01f433e86330afe15dc9448f330152004c184800d0afe019c0a48093039e061480a8365127a05b20c2c91517e20d9c0b6c1d91cb501f605480130612003419f85210bf605242cb858f0b2a019c347868320c613dc1cf80931f3e244c48b8a0b10ba216c3e687df07aa0f3416580951e510196353867d0c6615fc2bb804900260c2400686a50519004e00680a90bf605242c1857f00ce004c032807d030a31dc319816d2149061603e800d015205242c18067030a18dc3198639182e2c8c2fd8fc90602215410182070fe22abc32088d0830b02a403e8065001a05242bf8fc902db217c395860b106a196c13b887f084a14aa03ec013001a02a42fd86e70292160c2c7857f00ce14fc63e8cb500fa30747e4885d02da2e4c3c1907d165105b600681490b1e019c054801318fa01f460e8185044e48f409f8fc910ba0eac2fd86e70a7e1a040b68ef3156a21645944227801a4af4054418581520524006858f00ce160c65a85fb0dce14fc7e4885d10aa1fc40c2407d829200342c780670cfa160c65a863d26720d442bf901518a61abc25e80a9002631f42378fc910b61f9c965849e80cb004c00681490b06163c2bf806700ca01f472b8c7d192a142c60e901502831424629407d80ca004c00681490b0615fc033807d18ee32442858f35182d01f60328013001a02a40a485830afe019c33e8f3302824ac403e8e55185d0506353867d0afe18cc2bb804900ce052433f82770a12142c0a0816b9caa2fc2032c57f02d621040b58149001a163c0338227156a0524033800d0b1e15fc83e8b291f8e2e4c1038064844f019c0a4800d0b1e15fc0b5907d1652080c032c067029200342c7857f20fa2ca40098c7d015217ec03e830100ca314a0c2c63d0c7e307459483ab247a1e0c42c813f17260c1455a416d860a1fe4759416b8306004c00681490b06163c2bf8067196a31dc4be898108aa05ac60b8515262e31320b5c00d0292160c033858f0496) (ReplayFast.packedGroup 6 0x92c74c84770d920ce2125c2e3077a0eec0a78b8f22720eb465f8983059a0c54592824b269d0b3616683ba877f1a1c7a542e383320b8a1ddc3ad197e3a3c93783ba85c714e429d91c507324c72166d1391306261c72d814f171e291c09f83ad197e0b341718b25042a07548eb8ecf0777306428d8c4e85c7081c17382fd05f232f41898ab08497478c125907c859b260c4c38d55075a32fc3da886f1d9632c436381d907760efc76782cd189e0b8c28d92eb1832496459243bf875a32fc2f682151d322c9462786b325d50eee0ec86c70baa176c2be857923da155c2df43ad875a178471143ad89de0cf6343871885771c3436182ba85cb32fc15ac51705690b8e65f86b3023a313a15dc719197d093e6278f5918310936126907f193109361278c9705ca3184967824f192e0c3c5e1833d15420b8c5bb82bb062a2c341728c6112ae254c1268c01077a191493580b9263e1194728838d1da201d2126ca2f0c0a093c64b824d0f9e0e8475d8eed1926300c644433d85c62ddc15d831506790aee1728c61049e325c967824f192e0aec6428c9285772f0c1278c9705762a8480c83bb10d620441d643bba0fe32641278c9705ca318475886b3058230da1d6c00d21da43bc0d6902b19110aee83f8c990c42093c64b8a2f05c62ddc10282f90e261e2c71981ad001a0c3c15d4361871a0dba176c6b505d9093e12783610c76190c36181a686c3388c1274339801a1bcc95d43018de64aec27b42e585ca1cea174c3bf016e108a14ac3d70b8a0f3a131c5450a8616ea127ca2f1932093c3008bc30bf632243018aa10a860ba46498263161a4b64630851920063002131c2e316ee170c64c424f85c62ddc13182e9192632641718b77049e0c5458691fd191e1c041718b77062a2c3431c829f10ba215440e8e59052a080413f827b0172071460093090a32146c1a88338852b189c2a082e316ee0c5458686390dda255c4a9880f052a0e7c60087f701721124227930c849f3264127862d1802189c647862f161a254c83e8e7f186e145c180424f99320b8c5bb8309040e08145868aa1049e21547108ecb2136323a174cc9906c20ba455043099b1a0c243358e3485d30b8c5bb82fb05d2219c393902c85d30b8c5bb82fb040a18842fa8309062a0ba458643099d5e199c6c642e985c62ddc17d85f50612217442a8e5905d247f464742e9903a0b8c5bb82050c42255c4a9854125ca0e7c14a8c010fee4c7c2098351071a1194984829d25d10a5635882e316ee1bb44aa89510a320ea463082e9027e0a521b0d0ef0bea32641718b7719121a5c51782fd1e920cf68cc8b0c849f093c517424d85c62ddc1268c9704c60cf4550824d192e217c6b190ef19110cf61268c9710be40b214ac95712a60cf461b91e51d3a38a41c7882d03b648fc2b685ed05290cf64a9851b18020ef432287f701724c7c7c38e5103020e34783424da0fe32641718b77049a0c54586800d061e0af472a8c370a36300405c8465026641b40c0424da0fe32641268c9310da3ac4359873a851b17d437d424f85c64bfc5bb424d851a093c644824d16122a82126c24d18c2321464b82e316ee28bc17d8603040a1ecc42f81430df619ac174424f849e321464b424f851a217c40985fb0d2e093c5508f912259093e1b0839f051a0a7c42f82e316ee093c17d83ad067a30047a78bc286c3217c1718b7706c22f0c1dd8aa1190a325c17d833d8bfa0cf21ddc361178617f4146863910be204c8008c97225a1a5c7c84361849a3184146829f0c72217c1718b771e9e30041d583ad049e2a848008c97200a28ba127c53f0dda08141f6424d90be0b8c5bb824d1542093c64485ff190a0d8219ec6970df5093e146833d1786182c797857f076e093c600829f0c72207c4ab89530a86172473b8c8f042a187461b885708ee32644128351068625c219ec28d049e30041d682e316ee09345508205053e1bb430283a1067a1ce464485410b92323a1d6c62d0c52326435f8c8e849f0b8c5bb824d15420a3414f885f1e9e2f0c302824f0c0e18246448361992e1a5c1b0424f851a0a7c4ab895318c63cbc7a68449075a01d42d6824e875b0a3414f81910641093e1468813053e3d3c5e18f2f0afe3a1c644424d851a18e4306820d1a9e48041cd824f24b20a3c2a285430b7607f40fc824c849f0a3431c92011a9e0e6c2bf820d0c1a0a7c40f895712a6300412792d92616151c2a48c8f0c3a25c461b424f9aba0c34127428d961a0b8c5bb871b19320c543d9885f069e2a84146866b190a325c1b3c60306c30bec37d434f854a0c3418d433d8a7e17f41d087388673318474e8c3686130b8c97d8b768603092c630421b84360bd2176c6291d490b8e0d78c611f7a00344ab895305da3d6c17142e58a2a3004885851719310b8e64c8517186d0b2e379925e852b09ec14e811505890a3610282e505ee0bec0068eef192d09960d6902a84a705ec043817e84971b1c31e928903b602e4935902504f2044c7324229801a3cea113c445222100c600680311da508966028f1a843f003415d41ed83723a0c2be85bf0af1069e00682c9058e448c099830d11ae4a8a0c3c2fd24b506161d99336801b19f438c800c82db3ffc295416b8b0618720a4cfc9035a217440891f081531abc7344093896e14d203ec4f9076e004c1fb84572329)) (q (ReplayFast.packedGroup 6 0xbc239bc0391ef51c662fa87008d7f02e435f47118d26200a37ec0b90c8a09fc13c85ed03b60b8225ac2b718c50db61b684b48dbb1b2436f42db85b6214236bc6c9001a0b2a366c5f50df11afe32291b305050176193805d0f8a41bc1ac46a781ae4bda350c0d90d411a960fc83910ae616e2194c38b06511a861c6841308c51a3e06291908cff00348ae466783ee0b12332c1212129197e78081888cbb405446846438c6a4802320c1990c0e112c86c8f408a6b12dc21285348c5314644ea461b8a3227622f3c50712b2140a2e6c77d0f4a0b3a2e2c05500b217122cac39b0b2917162e2810c8b930c9c1ac45c58eba1eec1ac459786f21cd22c8c37d0e6915ee0ac8f20869b1cbc787834b82b245ca125c03d007633b2024ccfb0af616441a591d90d0a17742f2868b0a860124255841b1a02340c68483ff04950d2e8ec853506960d322bdccfb23b233ec1a585910b2d0d362eb85dd0cb61b74687834d0af609322c8c59119f5165e2ee85d70b2d16fe2f98c328b77047c81c4437886e249a2cbc65b0dba422a2cac5430a8a196477e459388da123a125c4970a46092a22ccf1917e5019634b8064869b340c2918d08849733ec22c91d917ca0d342f38bef04960bf417b8e371685153e2a78497093233622a7ccff093a336a125c5dd0a86175c2a28be717d22fbc2fd86970df62174408854f0afe16042c1865b0dba092a2c8c39321f10d2e2a1854706950516332814489631a143458041008a12c22bec1e505a115ee2a18545191915e68958e708aef0f9c8e3457580de41b22b6c87f0999157e0fb826f1041155e09491408a9717f4865452b8d0208fc15e451f81d23d8227ac249082913c60f281c689df160c2c0824e897f194475b828c87af1a142a185450d020f5c36f44bb8ee60622240c42d13750d362a185470d023ddc1a644438886339222cc5430a8e43da221ccdf0aca339a21bc4371a1d10e62fd8697232e3f2221bccef0aca3402216c42d17320bfc4f3442d85f60be4528440b873a07fc1314407a20e335a201c1f903b90a9e34286810dc100ce2a18549006607ec15381c287ef1ad42b443ef8c3e188c60b423f8a86152411f83ed83f6070a1ebc6e1073a3bf21e7c39d0b710f361cc8466877709dc12643ad948a293c2c28a4a86c7031c093816303110d861cc8f02868b36ac2938e108677332c66b816319d10ce6309859f23810cde6ac840d1c110cae3488b1886270e3c1cc841a85c31fdc1b0931e850f18dc874422ba272396c8f741a38066458a080c1010a22145c62f4101986a1434614407d8082011425a4035835e41fc5c9803516ea144472a8b5a806b01f45c880350d3213e459d860113c2148483f8b93001a39545ad851b04562e3c0808b7f067e068c408902b1d0e06b42bf82870df6216c3ef92b51f950a1e00682f723fe1b7a0d1c6992681040603e8b91006a13e459d8699268241fc5c9807d1722148401a89e109f22cec0068e5516b6146c1158b8f0d66180437487cd0f1e20747cf885b020212ec24b84bf05c2334453382ff012e0a1c1e982950ba20cd49018e3282031e3c3e6854b08da1a6430088dd11b21f7c7e5848b066a0cdc19d810102063f4c53382ff012e0a1c1e985d10b9a0e9c7198231107e07a40d1878103650a1e5a588dd11b210949358ac9040608c44c882871e5108ae35986990c02237446c84bd1f3e0b7442e885b16fe1f343c787df0ffa30c47f38c870daa1b4408183350676184c2bf81f314ce157c17f8097035a08cc11585d107a6034479442e18afe167c41288d0806b237c46d907f172600d45a5851b16b61c4474c847723c2176427891e11d322dfc23b832b067e0ce436286bb11a2093c2da85831c0900d603e8b9124de278446f88db2272396c0a68699027e38ec34182e10372087c17b80350be2184430986fb1676299c42f80970ede05bc07f82be806b06e471e8e3b08fe1a0c89c88df036a00d41a2908e85c349bc4f088df11b644e472d814d1c7a38ec1de86f316fe0b840da8a6706c63bac1d642e18d160b8430d81b5836a0b96186821e85c3176c2ea8441044e106c73e83f080fb237c83f8b9305c213ec89c82e516b6146c5a5926f029a0c4c03e8b7f07760d3430a83628777299c4f09221075b2cec856833f10710d8e1a68049088248ec20a841c80fb13ec1898f6508fe1a0c89c860f006a01f41a2c44124760d1420a832e85cb0b8400684fb1d32179423b86f31c890b8683f8b9316ea14442898b5b08ee2d2c71c88db11be355437982e10d3a1aec34642e196b611dc5a583bd1c720b8446886b112b62cec12790b116fe1a8c30791f685c7027c052860d01050b06022918e849f0b045c7824f18f2261c4c1821c85830b94171907f197e093c63c824b130e260c2898c191c72355416042e5a0fe32fc1258cbd049e31e417184770de614844c38983148e2c3c2e18b251aaa144c60c83bd1c7625bc1b1926b0c8a08541f285ee85c7313c125907f0a2232fa127c2e50496142c284824e85770be47e741ed836a07b2125c24b04990ad617d8205062a0996317830884970aec65f824b056a31e2125c9871306087412584fb197a13e45eb86010d32291c5c782fd0df621743c78811033209945588321040a4cca132c00d21de43b41328ca48497092c8f089df1e550b361df91c48497) (ReplayFast.packedGroup 6 0x18dc32d85a9205625820b7c8a1042225e4013802b005a00a40b8816f027e1da4458878d0fbe0bc471987910f9e0a54294848885e308444bc82050406234417888ba815302a47f6897481530c244a1821112f2246405488f106161556016802910fe1222185c21112f2228418582f7005600b43ef878d062222c2054c21112f202a44b086a306123da44a140a986160bdc1848943042225e448c894f114221e4013802b005a00a434980a912e6182431a8857124a09443f087e510221dc42aa902b02de17fc478813f11620edc27e884886170c244a1821112f224644a7864712ea0c2c4b986090c6a399c382919b10ae258433e88f1124a219459c89028c8f0c244a1821112f224644a7869d1f261adc3828e6711e221942ea89611206215c59c892486170c244a1821112f224644a7802d005202a44b086a30e1623c42fb843310fe49ec7d4848881530c244a1821112f224644a78027005a1a4c7d9858f102620443e7884d015224944ad88f108660a52184c8a1042225e4184830b1c922342185c21112f20be472788b0861308444bc83090d362584307864706162342323c66b0cd2009c014814302de443c3b34309804e00a4184816f0ed61f7c1d9c46f24e90c2609f814300962342108c2111162180c45082ff004e00ac34c86fb10ba1e3c119820311760814468885f0ede00a4941816e84230844015802d08722c244b042118c8e0ecc47886010422240c45d86310a32250c73188d1040e0c222e8c6190ba10ece1d98647a0fe25ea1d9c3b312e617d430c8211120622ec318802d00921c3428c864712861bcc1db8e630bde23441008309862a26bc18445d18de60edc27c904d12f90ece1d9871b12f50ece108890303c2144c4a74217804e00b491a41bd854a1eb42d481bd0cc6210c3714211804e00b410b83b311e2180410889a3128508461de83b311e2180410b821112e618dc013802b005a1a6437d885d10221f343c78555052a0f544b084250ba208cc458841b22f23f4a1d9c3b3128608444b98637005a012437a8603116239e445d88a1100e234488585c312f51bd634c821112e618dc01680490766250c73b8201042e009c01580290df6217442d88550f1e1f7c72c8233091e164c4588679124a201c71c925d11a10ece10b869908de49d43ef9284842f085c45042f3805600b434b8554842f0bfc17e88b11f8e2342108c21704220bca10bc8a1076623c410b89430bea009c01680290e02216c42f87df0ede05bc09f906308d61a642474211876623c410b8943005600b417b89af11a2084421c89611db6184c85d43b38c920ecc4cf88d08767271c1d9885d0d32264c14643b38d321e3c40883b30bea00b4024802b0aaa258430886f511761f444e3cfc711611f46013802b199d0bce4c988b0842f19244cf88d10bea009c015802d074a0f543e387d10f9a1fc43c9885d0e023dac17b866909d204fc18282f31162080410b822f051622ea4cfc99f135f0bf4450499f92e617d4013802b133e22ec80188b1040a08cc3c7885d2059268e1d287011d7e0f524cfc5f5221609944bd499385fe2282320c123122245ac73d4229845219021b0c22906c10b0611482c0845708a411548638452218a0ebc22903ad26461149348931308a47fb4987845243624c1c2291cb5260611492b692ff08a471f497d8452492a10ec229043925c61148e6e92cf08a491c495984523c524abc22922a525561148e6492a708a46aa44af845212ba23cc22908f10a76114829c854308a4150495184523c8a4a4c2291e15210e1148842909308a4424493d84523bfa49bc2291d990ee611483b8907708a441d4935845239d2012c229004901d611480748de3297453f82fd13511b0637886c0925f11f423b8372922b08a41cc8efa9223048c085490f8bee49f247cc00d2245165e01e85968f530e143d4466581de1992112c52104491e0e37587828d131a2433f46f58dea3f32347c0370d1d23a634a8fe6844f0ecc113467b8d3619ea20bc645082d05462fe81508e2b1a4438a45c986ee1722353c26f0d4d19ce36182c8815702fc05542bd801a0af214dc29b03a209e21d4c6730751239e00690b8841b083490948df801a449a46ec6ad1e61236e373929491b31a4c51548d78c0e4bca325c6eb0c95232634990b4918f44bc02448c58bee49b2437c229073a07fc785486da29e149c93c4597819e165a003c11f01d21274003911e8f53148c3d4484b85fa3be2420c13b2252210435d84da908304ec84042bf801a0afa41ec07f22f520e624e8f20869b009c1a640078e921eec056800706b11cbe1bf802d019e04b43974837804e02fc39248358c0a050c1028ea2905b01b403585bc90531aac3588c7290433e6c8b3434b818e0d2a33fc13b0cfd207e1698803a2d6043a400c5f904060a2c11647f99ada058c69547f7803a00840aa47f581b241ca3dac16522691246092810c8913124433484888f6708a403a81ff0dbd1eb630385a923811ea609584990ada3c94413460b82ba47722d2c6991f024842229c60b0c66114c2d2865a8f4b1e3c42e87008f2f058c0ab8d168f2b18dc22590e88f0305746c8477f8c121a74382477d89da05523b4c69d20351d961428eb884cb0c54132474190ce1c9c8554265840e099239dc2fb06111ce600686de860f188432842f1860e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc93c80aa85e718f4828836501720a0c10c8215004a045c81242f1863607ec10f42bb8d72167c34f86de850f0e3420991a8845f050c15d42298d3a3c5c370886f063906f62908502837304c48a2419d8286212a0cdc0ff057905c60dc8ec482df07d4940415183a6169c970411b9e9624f206ed0151d9207e40ec83690d8e18f4944886309560d2408d8137126e0d84211409d8d8e18f4944907d1c3a076c73f83650dfa02e420b841f1e962552029c11d2049014630082ff0f4a38ca027c0970f9a1e3c80e8294809b06540c8807480570a2c90f40138726118a001c0a902a2004c0018287002602a40a8816f000625a40b88933005647342bf85af0a3624344408951096e255c026882506a247e2026c02d005220643ee8488805702a40a88003002605bc80f89688007004c0b780a9000600ac7f6896b1106013449d84d1042d01367f6869f1e5a01342fa857f1fda06640278913013a14f43f0842508821f3493d88fa809f1a6401680290c3a20643ee8592809b15fc30f802d005212dc268893b0d3211b424686b50fc22074178402b815215047f686e7004e00ac016896b1106262c2d48607037a08a479782f3116a244c46188fb0c06080c1d0872d0f161f1c1178c9b07a1000e009816f005a012401380290336067434f83090452000c02685af009e21ec4a286f30d7a1b840cc832109ae254407d80dd020e3452027c0a90afe1a640cc86270eca0c82026c01302de47340ce4003802605bc0cd819d061205c4114869f0a42145c49481991e5a0134027805300a200ac016857f06160ecc0018779031a36942ac8d98876700ac0168dff0ab236da185c5f50152189c358804d009e014c016835110a6159c6d28819103606343e488330ef20c2c5bc931086130c2447283b310e2085a1d9c601005a12dc26888fd0d323f2c3ef819910b61bec19ec2f706390c26016804900520c2448086f309f23cac34381990a7219fc6bc43098d3e145c7c488fc85e71a7c2d491f323a624f426b86e2845316a4139419d90ee1a640ce82178d7a1b8c0cc83211e96255429e419d90ee00ac0168029096e135c26a84d1124211b424687e103320c843c7831d053a0a8449e82f7117222b440089628337004c0b7819b0a36146449091e71281066e009851b02e2409c26a84d710e61a7c1fd802700523cb42d7895103360c8414e910501ba04cc68a417189a21aec34f86e0802705bc0548965002641fc4ca892d10fa05444c7869902e21f7c42d8f9f11ea47844a385191d422424114824e82e31a644968521009e014c1d9894723c223d43008f6b033a217426687cd0fd2085c3d0851c802702a40a8898f002624240b8851b132905c6484809d0fbe216c28a8f9f128e23d419e8f2a813b1a641844013815205444c7809d11ea110400989470d320ecc3ef885b1fd6145c75088b3132a190c1274013815205444c7816f12ca027447a84410c22124c79580130d0e214c432924f132a4ae445f88a30b86238204ec69906121f7c04e416f815205440b785fd02e2263c34b82f310261f8c18485fd02a2263c17988130fc61f3c40587d70d2e1484013802d07aa0a5410b85cb087105c60b78171015110e6026804f00a601440168029033a123c266866f0fda1f0c001843b0b02159a185c027005a40a2184c02d0052164a0b8c1710d2e17f417988130f9e1f8c40587d7005a00a42c983090a420134027805300a2009c01683d5042e06742e584b7099a1b8c3f6857f0006159a184c66f24e905c60a881710d6241fc4ce417182a200ac815869b1016204c3eb87e302e20a1c371857f0c4e0bc62b48211838a3d1a0b8c02d005212dc268848d08da24ca0b7c0a902a205bc0b888f704220a1e7f6899c842308447fa89328423084428b894a842347844998fed133a06647e0851b121905c6015802d087105be0548151131e17ec17987ef10b6358c0548151131e17ec17988150f2605bc4598fc711c20bf4451416f82a2263c013802b02de08cc17f88a282df081410188e11fb622fa0a8c15102de4cc447a416f82a205bc532894682df2bec0b8896482a329940a8816f15f625020b7c15102de1da42a086eb190a2bec72488ad12c62274467861f106905be8cf8afb11dd05463b4919f02a217f42ff88a882a329943b48027005605bc1088151115508460b78a65004e00ac10881511131084601581710e520be472488ca82e3009c015815082df29948cf88ed061e1dfc479816f0d363db41d9416f805600b42c08552815300ac10889790612250c450816f129e13ec05489750d3a467c4788e411f3a1c0c17b89610c2e1ca445840a9815225ec0b889730c421aac1848943042225e40b7894f09f600b47ce896111b214d42df41718612250c108897902de253c27d86090e1105be0b78171124905be1848943042225e40b7895b11e105c60b889030152146c4bd41718612250c108897902de23c427e80a912f638f4288892482df0c244a180a912f605bc4ba851312061aac1e28521042225e40168027005615543f087e310221f34427902b052a3bc44b08425086615fc351860f0ab625cc8bc828682df08444bc8027005a05c43b6816f05ee1dfc4b98433052a1f2c3f782f7042225e4015902b1cce25820b8c21112f2009c015802d10221f3414a84250866109c4b989030c12) (ReplayFast.packedGroup 6 0x5946bc48e58bea17e44dc48e1856a26aa46ec3b7077a117a25dc0c109750e2609883888ed31da43b9433387260e3419946938d261b4a20fcdab0a4a3852051cb2b062a2e52042c4150146471c042841e91b318dc21148cf8bca254c71448cb807e011420e48c38bfa24f2227c44f00e922ee6b185fb0f06217245ccb91062a2c9a457c8af1ad5214e2938852916b17d413248b3801a1a3212ec5f523421c6212dc25b04b209746a548b19b8635fc3948d688dd71bac6b4471180f61c42457c1631a4d218e4318d68915b149c6e848ab83fe2c3c281486d81de445a39ec73d1d1920de060818a8efb1a4475c4711819e21b237ec6ad0e2115ee063857a811b02343be46898242043a015c5f90055169e01b8836811302242d343b581b61bf21a1c3b50685061631b81848ce31a1c34443a98ce20ea2454c6251fb90d3627c8966847b031c1a64083810608f2451c7010d322c42450c0e308cd0f3606c83cc913317942ee841e8003000488b4883904e1d5c3b98188910322044418a0b0a1a27f2441c50b0a2628a2440ca3313fe146450e487d873a1b6426f484987fe373a11ec23d1ce1169e13a8e808aab21242d3855490f7146c5064849943628a428a8a0a8aa31544424476d9d623ad418346b78a8e15142f285dd158d09ee2ea85db04f517fe2ff8a330eda286a2ffc5ff0eda1ada43cc1ad100121de6d58d3f02b2365a424d13117911bf688c9098866f1bf419b480b818a03446a640c98192032c6e847f98ff236823f1c80b0fc51c267a1870910923582439c5f50bee27da438c16702ca3452409cd971af2057469f480b9026058c40548658182031c688486382c6349242bcda710a734ec0b18d74909f055c0b28d94847b186411e85ee8e7b1cf41a547978f2e346a41ac8351bad212e0ae815f1a5521260b18d189087362c6bf864d1b0920d66dd85651b9d20560fc82c4902734946a0864d1a751386031805f09c1202e6b48d7b0c9a35d2403ce111baa193470c47e9848a488a3f2cd6902ae36423f1ce731b391f3e6b781631a611e5e3e7879702b2344a385c6a7058912363ea848d0e151f4603987d08faf01b403484de8b7b0e742de87d180de137a3e7c7971abd0d062ea83408aa3163c2c28bc4886719243e7442b8c921544219842b13d11f3e88e8fe08f970e3c1b847c78be61a4c87390fa87df18841f747b3824e3b9a3d6c0cf007204848c8918a8f4b127407785c4815f20dc3a180ae8f27010c0fb8074871307cc1c44791808601d23c6c0ef22d90e1e1c38e1306fa38221c3c38706f2383215cc1fb05711e2e6a6914d1b9d1e0649b8e5c8e731af439c477f807e034c03a477983f60afa25fc39d09c109f62fa8691097d022e10c808b04f90e2e022838b00e906260938188897702b43a184ba8b2300f42c843898712335206fc0df08d119063a7872e89e303bc3204009801213c23b8c6130d3e156a3b7cf2f053e0ada3b6c5110a1228a23b5c38f094604dc27047698eae44ca3b3c6f30dde1484782474b8de61bbc281473f8bae17941f94401880245343a585c8884f032c39287330e861cfc8b4842701351d96079909881430904050473b9b7a078c6e1472d83e64a7a1aec49b20ea10841ae4729823e2614899470b9fbe0092384c15902ae3452003c40d000d1c161bc83ff000d1c0e6a684011b9d1bf620283ff1aad1bd60f581ef1b5d1bae3c08d248d6f1434506469d8b6a0e447498fb88d370e4c234467d89aa1822337c00d0a8a42f2334c2050e750ad630182b48abb17b42f1855c86c300fc1b0466381de0e1443f83488adf04ac09781311ac9118e07286590736118a2acc26f237d0e5e0d2856f00860e5c2ac8e83243a0ee48ac4647827a136a321c06f1849183e28c8b428c13135c14e8eac8ad315a46be45ff941e145c50e45fd8082010c16245cb8b6e06040bd80d500e907fe18781fe8b7f15fc86141f9808607e403a45b9853a0c82226c44d088e01d22d3c5170a3227ea2cfca290aab283428d89fc886710cc2138a048aa328b44f7842913fd08a629784da83ff1a74796831b0d3a1c142ea8e670aa207fc2aa85b90d724a24114455586361da42a885550b2701b403982ac8b03149c2928e0e8ad3149c6c245559cce154434e86bd1e5a3e3c11480410aa90896602822488b301cc03784da844b11641128c648aa31af416480410aa11556162902503f216e22a8c6bd1f1e1a74796853506420b2415581130f6514d60c881951e79125624a90a9095704cc29a4495a0fe2ab424a8a631362154455582fd1552155454e90110b86216c52b8e550ffa4afc543885109562a9a2aad07f155a39542aa45518aa22aa22aac511150d154686385510aa70664187831c8aa315446428aa68aa32a7483f8aad0aa22a4c27e8a6f086617dc28988dd0a2229e455280dd150d154683f850d1559125683f8aad115e39545438517092914d67a38e83057d1336225853c895715fc2c2907d1549125610e8a92891f1abc40d87fd2016159c24a86d0891b051c17744898d261fbc2a881ad043d08a6114831a88771bac90a4439a45a21aa20bc1fd057d0f560d682be83ab0b842f6893703aa475a1e8c11b06410bce0ed82f2879306347808910876717dc3ff83c9101d0d2609284cd1e4a124206ec47701b90c2e2a1869f0d190c2609d91768157)) (q (ReplayFast.packedGroup 6 0xc1d4856f08d611c42398f2b17623aec76f88db012a082c10480550e460a4a28ec85d0ffe2074358856707fe4c42265c5f505fa2fb447f88fd0b0a253c13e851d06561c5442e87a10996078c3ff91c92621170617e85f504ca2fa4624892715e21a44146885d0f9a17045d68f2b13021a1c7da45c18b82231475d8c3d066a3f4c5444153984e14645f441498ac605240a98cbb184633043cf86db1985054e4bc85630292054c304824f183a32d41ab86b5172611b497f84bd10ba216c40e87e705da127c0e281090589054e0a98b5111a2182436d8b9682a70bf430481530b8e1bc42fa851512fa3202378c51518ed171e30486f105fa054c97f885d0f9a207494985c705da32b40e290ef058e2ae43438ebb1e562f7a378c2fd02a617d465c86910df6217442d87cd0fbe1ff435784bd10a223a487d857f066a328c98d8ff11d762f520a9c5f507de305c48b891318421ad4348858504fa1bec42e885b103a1ffc3fe927f0ace193c0a992728adf1b9c34c8fd9129d05260a4856f0a36306a2b7c14920ca05245fe89790ac6052430483ef0a36307c60a856f0a82161437484970d2a21445aa87c1109a21140e2878f1c420b141638ecb02661a1c16c82df057a0afc795830d035a2e8c7198a7e8adf16143598a9f0acd0dce28b8b6c869b1af4813867f1ef905262b1879f02920dcc4d782fd0a2e146c3598bfb12ea2fda0a4c79f0ac60d3401a851b11a21acc5a689750b0a0bfc37890ef05ca05245a3434d869a093c28d869105fa1acc60885410812302497f896910ba216c42a878f0fbe1ff47108c3111d2214490c8ecb001a03fc08183830b1a0b7c64385f1120a241c877914514f60afc0d68996869b25e428d82fd0bea09943598199241a24042a0897500062b9434c846d129e25a496e885d10b60abc16f878f103a1f9c2b78497114603fc15e82bf061a06b453e822d00a20a141a68ba08adf11b448586b3261220940e2857f09de16242c382c51816071c084813319a21e1424f856f057e29f439281ad052208b2480c2fd0d66304c348828d10b61f7c3f387fd08da214425e88e9243230c42cd859902061ca4167849f0f460c9c89b47f18a2e2da23cfc5630c1225e21b9c51b06e51e0e28b85c316010dce28b8bf886671f2c1b98e1b06e224bc199853c8c131af40cc920d042e135430481a68ac725e42b1899d1eae1e7c6298c5916c22fc461785f50c460bf40a183ab131e315c818885d10aa1ffc3f884e90cea1e0c4078ef715f11e7e5fe879f104330a428c8bea8f3f1e7c406c60f16a51e7e2fa82fd04ca47f456f851915d5158e2b189788f2f146c5a2433983820ce23a0c7411d6102562fa83a108523b7c75d83d3012a1e7a2b1c1990a8a158c006880d1846268466086c7058e3d2c0ec81db165e145464186f3130219bc8ae822b12ca0afc2758abb02fa0a2c41089010f2d203683286b30332146c406487995320c62406cc1b0d8e0b1c31081c503b62b9c18a8eaf10d61e64754880d050a393453f4563931e264c2b18b510a2a26745b74563801a158c12786c705920b1c97f813303b6259442d82bf16522ad43ef87fd035a3a0c1038c8700a218445ed456390f2158c28a86c705920b1c4ce813312ca4ac454d82bf129e081c14581ad10ba1e3c7f2499d8332483437986c705920b1c337813303b2076c23e8983133a05f243cc2fd183a1b1c16482c7129e04cc0ed896510ba0afc5748a810f1e21e24c9c993134626be28d85171689268e28d8199241a1b1c16482c7026607640ed8965057e260455e8a5d035a2cc410180509327264c28b851b17f2170c4d1499385fa17d413285170a36268c8fe89929347066490686c705920b1c09981d903b6259415f898114a606b4568820500a1267e54a90ef18d1267689087089327146c57048bb8a7e22ea4c7c6b9057612ae8548965095525f694991091e7110ee1d2843a8fa703143e990568b6f16dc10e45cf9be212646c045b1a2ce1c22179c2f303a914d637685ce87a31af437185fd0b6214d41e8497b8afe3cd2204c6b31ac6217442d881d0ffa1022227c29f01722bb414d8465089d25ae0e292f08813160c4b5840886ab161413e41538da2078c098835502a525e636c83ba92eb1a44146885d10b620743fe89738b0a20944b5c4970da125a6373869908da3f6497f46d98d7a1b647f148f985ee23e24b3c31505161db24b2c30d11f1258e34890c1206125860d680508db31b6426c495b9ada36840ab8d9492af3d546ce494f85fa1c624a1c68b0d0a250a476c8ed1be51b6639c86d91e1a253a4a8c5730046234a4a7c739073a136a4a5c2ad128f0c3418e4945826e136a1f8c3950de60edc8c983f09287254c18040af806e02ba4a0c5d90bc2196a499c933073a191a499c73909b113c66c48de31baa13c46cb42a38de617642f083b70545131e2638bec925b07940f78dba90cb219405f8d4687230e448a381f88e7f012419a873e920712e4481492580e201a42334903898e2ec22c0c9250b02240a492c5811b5116ae2d685ab00e924861c98fba921b0e4c8d649098d7a22ca481c5231b4d0416095810492030b1c353913b11ae3a0a47dc1ff0775239e2c788e691ef04cc15e48f59e22415a479c95d043d09061208318889f112422748f1862a391a477c9e114920bec4da48ed9b56) (ReplayFast.packedGroup 6 0x15402841b78c3e161493f8567038a0d4435f41b392f20254001418785fa061c4c68b29196a262c127820725fe217442d878f0fbe1ff40068c3111d2214490c80ff02060cd42bf84ef0b1a162c15f8ca9228a06b40e0927714e2265c55a4187a5fe216c3ef87fd039a06dc02a81870d5e12f442888e9065643ec2bf83351fe2328a0c3c1b70c4a4bfc42e881d0f1e215442d85f505fa26644ca8c81197249c434c85a5030e49041d883af055e0ac438f877b03663ae412c83f6839b2c8c9438b2c836f4bfc42d87fd10ba1ffc3c7881110aa0bf410381b70d5e12f4428832b21f615fc5ea8ee1263506de10385f50dce26644ca8cb917be49048ce82af05620e9c1d1871f0ef606cc743802b195a43bc55c41b389de162465681b321de200455c419d8b862c7456c8541081211b425e860112d22c5437c88a305be43bc07f82bf12c22962059c11b016501462fa86e7118222fc58f8adb0d32490415782b105be46741d383a30e421c7c3c3877b00a23ae41fb81e3038d01462778589162e06cc877805114b505ae12c871481670bf428b80b3049e31c4580869108120ad44cf40b38bea0994059411b8332483496383c301e31fdc07c81d481671acc57f89751605025e05986c706be3d2c8fd81d300e902563638199241a0b1c1648f4b03b2074c2268117126e075a034c14912f1003e2e18af28007000c38d800312f24afc03489790006003c5fe8c5918461454641406992f2000c007809500d2025c0788b6e812f025c28b860e812f1e5c5a9406985fa025c034814302362be45f88c570c620eac34888bb188a06747c5816b1769067633a866d0cee14d4274416b8d22115486d8c4d0a821bfc30190b7151d046e28a82fd18421a4408d8d6306ce303c85b8a8082372ba4103819910ba1e3c1a7832115020a148828fe502660f52034c097001e32046178bff160e18c410382fd2062217442d87df0ffa046c0348c6e823720744a6853f02d6236c63b8bbf0c661b1c229811b0ff5025e04b85190a2e2fb456f8691040e0c540ce4097801e025c28d8aeb056a0d3c541409785fa2b8418a82b514ee0c346f2409592f2000c027c19907a20c8426b84d51185003e95f800f012e308c04a8be107422e643768b2f0c62081c0cc8149009e32ec2a0831d069e3ab417b81b71575025e00782b3029247d437480950332013c04b8bef15ee2ecc6258541067a0e84103834f1d5a2a340dbc2850c0a435491b40978292146c0cc804f0666025460f8ae71746305425e8315034e0d3c7568a7f2446441404b811302660b0c6978d2d1a3a348c43e85650f9d003e95f800e812b06643ce400f801e1b9c0cc81490f3a013c46883330a820cf404a8b43157e2ccc1d086011f3e217442c81e114bd02562a086e7012a2b3c5a88b41172e18ac1d083570c021a4437d885d103a236c42c82ed14d6095c12f82a51b8d02560db851b169a073c7cf8b47012a216a0dbc51b1661003e95f800e82a715fc39c400f801e05240a98af915ea2b7c31682fd03321e745698e2510ba013c578854112be0d3c52a415383321e742e18bf1176a315c3488f8b0a82013c62641518d564baa007c00f02920bf40cc879d02a22cb45748add0d22180437d885d10b6013c408881d0fbe2c8c3ed861d11d22c6c2bf83351fdd05460cc879d0a362b9456892ff039e216c57180958fbe1ff4034c6071ff5003e0a481990f3a003c04a804f066601a417e860107421a642368f8b0df6150433b885d10b6215465c87cd0fbe396425e8c312606057494683d307fe338a034c19917be2f5435784bd08da0d5c1a78ead14ea441481781090ba6216a027c199009e01a408992d6809f18cc363928902a2054a007c1990f3a081c17e800f0b86305c6108ba50a8218ac348860108da12f437f86fb10ba216c40887df0fb6121c60783c70c0e42dc006804f1501003e0cc879d05fa170c6108ba50d22180423684bd0df6216c36387df090e0cfc0078c0e82a73e944ac853c8293263c30440958c62081c17e86b3062a3174389866b252d003e00688d6800741fc4bc85630292000c6298c5916c224ec49f8bf1189a0fbc17e800f0c12315a007c5410dce17d434885850d5a0a3413e885d10b620743ff87fd24fe159c32792730da2078c1a9842f07fa04c4398880f0f12081c10481c6800705242b1897900062ff46a98c4b127231445f78609001e17c42fc85f70be62a345d98c431e5626040db8683041e38bc0d5400f96be315449c800f00ab260400d8f2b0d161a1c3418f9b09f206641df81cd12e214dc3eb83f109bd003e34a85850a8218b43748bb3074210a49888833106220bc3fe87c91c4e388436888c51d96120c16f900a800705242b189790c12000c406815310421ac4313854105fa17d4132805517da23fc47e8be30b0a050c23785a504fa1c542b783b1075e078c15782b1001d0156313851900aa30aa001c00316b62d0c4688b5d07de17d434885850a3a3a82001c003125224ac5f58c47049e4bfc2e1885d10aa2bcc7108ecb04160ea430185fb0129082e97f885d102218b42e18af310b61a442a086e9201611ac7958baf12be1f6c04aca8b161230fa001c4e507de170400184ca80ab17d434885850a3a0a32001c6b10a820bf42fa82650e32217442a87cd103a1ffc710856b1d9614742c285890b0e))) (q (q (ReplayFast.packedGroup 6 0xb7e0248335080d0ace2ca86de855f0a9c15782b30732395426d813721650ace39c8e55054e0acc09d839d055e136a166ce5509b50ace15385dd0a86175c2a28417057e0f3c2958660855f0a9c26882a38a42025200bc01700be041a149c2c9043e0b1436392de82e323cc303800d11e6087c16482c50d8e05c2122c2450aed098e031806104c509ae6748cd702ae058c66e934719950976164825d0589097e2b885b484bb1b1c94082be84b70aac2f185db127a16ac32d839312350966099867280cf019c15f41dd858a06a62f581f704d606a433781dc84af200c73d42538972131a109c92d0e75082607082ac82d333146638ce102d2334a00dc2c5201e077200ac01b002a0064109898883b3256c10481d91acd090e1f38d5c82b7151437983bd206d02060ad8080846f12340a5802484631aac86986d483ab0754707422f8a46377a0b3c029005a35ca0adc15b2412363a0adc15b02ce3462107c0cf232105960b2820f045e4d1c6ec422f915e367a0b2cd9f02ca35aa034c41522ce01a47a79120841f364c6cf420ba3620782104c84f02be363a0f0c7f910e2347c0b48d6683b3056c6b041d58c9a385a0e9c1230e6d073612d8dc91b7609846a641b39b9e35346e684011b2106762b9840283271b3c8b741879c52233c15141858246207a0b5c5e5054504662029056800300e43b987770eae000439940d981b2046200fd20d023a1b2400f411b872215cc416401f84a6007a08cc4130235007e00f84af023205520a1c7d5003d046e1c6846682071cd43ae891081e330ac2858bec8167144c62b40858c6e10547a880848147137c29e4095800602544bc4097a54a0afa04ac199202501a614c86390ff5015604e80f0806b17e414582030461000e001855312f1008e2c787c6801f081c18a87b08007000c885800f00462d7c0018979173200d405c8055172208ec1b9405596be0dcc04e88d116be23541a88055172a16144288f9710490156034926a806b003c011897900062e6401a8b5f11c6052428b805516d900d601a8b99159a02544688b3f16be1acc5c885f702922e5434a84bd0b0a1f04428884d108a1ffc710816a8047000c88580228103368469581591b29008e001802312f2027408d40698d7a112c04e83bd11aa4d3c89c852d0dc21b8c34f86a51e8d008e001897900461104034800f020625e40cc8979000601a404082cd1c7502064bc800300d2008c2238321089602547158441001e14b40408097165e06140c3409791720c540518af7164212f48444081888e0c84225831d012a38ac22087e91b4634cc6fc8ddb1bfa04bc063818d1dca470a011c979033225e4001800f00d214f43e881430a76141404b80231eea02041fc8395016646aa040c1430102251c20a40238fa20e3c011408182fe05f408b80808167481c059801f03b9025e465863d020648bc04b8f74828725e40cc800312f2003c03481430a79061e3768207062a31646618cbb17c233040c385410c5617dc42688470ffe203c3ee864f078e23a20c3c85118b106166618cbb0b0a33020a1c143030a232c0a1819300aa061a0c9c7d1077a18dc3ca83130047234c0119206830f050c35b818720c605f433885b0830f16f43e887d7096e419c8af8d71030e22e44a587e2830f31646618be1198211b47b787e3195e33441564143877a232c31e86c71f4a129c20d8113016e0d9487f8142830b14bc937913902ea234c20e4143930620ea078c0b9241a05f4078817e8207061410380950332040c01a81870286064c6608c5919762f8431285f708ea150421d41938dca354c18a8143040e3abc43387f30f5e08bc47882e70cf20bdc9148319043e2f6453981c1046e090c80b8bca830f320c63d8c7510522ef418a85f70b0a1db4142828b10f106165978af70a2e2c12081cc551986145c63f400f8006442c00740b38226064c0bd40a992f62142028c6910da1003e001800f12f200d622581990a7a4afc02787d1006a061479a838f12a2481a01ac04f0896066429e87d1259214143ca838f0952481c059802306dd003e0018979001e052401a8b9316c22e5c25e832b012a234201ac00f00a200d40544051801e25e40a485f50d3225e4001819903664834468811b02063a7c35885f510ba2154028881d0ffe38845ae8abf24fe05ae91882591d61040e468862100aa061c0818b5d157e1a442c286cd02d609f20c3c19905ee0c6410f82bd03f604cc94082c482071ac44ba8acb167a1c6442e88110f1e3e1453490ef05ca2e040d692a681671b1c7a540a98fe22d6a028c6b110ba216c40e87fd0a2e2dac3488972801f000c4bc80690366003c17e8199023601445948207063a0c341908ab50b260a14321902f09be217429e878f088248dc5ed40518332483408d800f05fa17d40288691051a061c42e8c4d0ffe316c91840518332483408d800f030e315a007c2fd0332483408d80510d32003c12787830d6601540ce40518236066417e85f504ca42ac028885d0ffe02a4578858506564c4425b931481530bf42fa8265023642ac42d87fd0fbe0144355862103324834059897500aa02a445e8ad710a2486461885990b36040c1909145050a10d412e411b8332483405c864502360a6c232844d094d014617e85f504ca18840cc920d21562bd442e885b10aa1acc059881d0e82) (ReplayFast.packedGroup 6 0x50c3e880fb04b90026091823504c21e8c3ab878500122442153c2ed0599025e7a381a5012d09ae1118a1b0d5e293a122c6ad12e9082e26784d31279076634890ea837f0e744a08312828704dc43a84df13360e744a040fb8de604ec1c8906d074e21f44a084f68063003c26b84d50b721af41648f47095604cc01840558d7a1bcc1c88f47095600c615d81be803f139c3aa400fa0fe091401884fb001e007c51484cd13fa395443d401f801e00c427f84fb048a288c4f6805503fe289400f8a0d08da12f47b78afb143d015627d84ff13da288c72a8a0d08da07fc51284bd1ede3d9c50f400fa0fe091401884fb0416003c266801f0aa9003e1058245006213fc27d833f03b2007c135801f06020e9400f85f701f60a9c0a185190a2e28444fd8e6700aa0bdc0079006878f15fc2c2865c867f09140189027149e13fc52589f902862bec51e426b8a2e27aa122c20b0a42000c01884fb003d082e724803083b307fc01841438d2a0e9419f858f262a152a019c20b03b100c683f80310066012c5138a51028628248f2821d8a3628620a1c04b0a7a00cc0188a2714a213e40a18a4d0a4208744f291e514320c7419084bd048a36a469e8df91bc20c5409689cf015602e46ad41438896050c5244263a5c620ba0a1c8730c4227dc21286bd0dc21b8c34f857f1476193c4048e86806714f4019844b08b6117479f8ead25ae044c49e40339caa00c429e8521006613e422080950b3d00ce01982a3063e1b9c29e8217214a088c42e885b0ffe1f7c3fe8115142a09ac127869908da12f461892191a0e07cc551883e822b10943108c5b0ca500ce151831f0a42085c852885d10b61f343ff87df0ffa22944fc88a71436292c1318a4f097a48642cd8599186236a4094890f031d00c6018853d0286110422b8451022a13942aa4015806600521a6c03306990efe0198908876300cc45940838066020a045c03301150ebe0198558872f00cc1cb43ab806617421d4c0330d810e9e0198670874700cc42043a180661b5a1c8c0330cfd0b8e01982e2859700cc165437380664b621b7c0331ced0db601991bc86cb00cc8df435d8066469a1abc033081d09b6019826c86a700cc443434f8066428a1a1c033212d0cf60199086846f00cc74541e3806617ba0a5c0330d19051e2fa9310806314f40a184550882148401884e50a42007c04a403189ca02547f480308287139428241158d920c8416382c9022a1e4a01dc7fd0bea1a6430f92310e2a0cac939858503c600ec264833b0c9d012e72a82a28063012c0068303006238dc7e381470286052c11b433b81a206e2199c85d103a4aa4108401f803e3b62108c211105508de11b847911be176c1a1869d12fd0c7e2fa860113e50c6651183018a2e2852176c2fd05fe29a2173c8231ed50a9e1538a2485bf180c30089a6846f1f5411b42cd972a0be455b42a78a2e285a07dc9d90a2e275a021c6c720fa146c07d8315137e0ef48a8874d008503ee01986c70de6275400683bd22a203ec021427b8b1e4cfa135c24f13e6292416d8a1484471aac1114263949e294450d82db13f1003e317800e849704841e4423f81222192106c1230af9075e1ec890c80bb00b402e4169806e109a021c04303ad028e0cc898680fb09ec106406386f60d7202fc6030cd1012621285688067342c01986850d160124031805f014614bc03e908480bf012402f816881470124258803304c6011402180410a8a028a0b4c03304c6011402180410d0a1a2c2a1854500fa13842a78931123e248c49385831a0a110a02fc0330092098c022804300821a14345854500fa017c29680a38a9e10da02fc0490d161a1403e805f00c600cc051404982d2012434089430a0505a62eb900880db23444d982fb1485012689280490a5a0b7a024c033009217742a185d70a8a4334036873f02d208fc205865b0496343a11fc6810d161a148af83010e7e14bc18f830f0a0905a603685dd219a14bc01985d7047e102c32d826b02d2422a125cd031996231c1e5824a84d700cc205852f0bba175c32d803304d6422a11fc06d0bba433429785d721220cec153406da19a150c2a4806d047e411c10f423f8a5e0c8a036d0cd00661a1434585450a8e08fc09d8133061a10542bc889900da0db43eb423f859a08fc15f42cda19a0ace2978320854f00cc2a185450b6a422a125c551178d08a60f781b880671a1434086df054e0e746858e55006604f41144033a1a20acc34286810dbe0a9c1ce83d704960af410f813b00650ace1258322855f049c0c7424b9a160a9c72a86850d02092c09d915f055e0a9c34285dd0bca1a2c296871d0d6e13dc17342af89b60e7436f424b8d0a1a0412582b30641092e34286810dbe0a9c1ce82cd04960c6402483350bca175c9a383f3055e07fc02483350bca175c9a3891c855f0f5c15382af0092150c26b82ed12790c6615385dd0a86175c2a28661079e0c6472a845886330a9c2ee85d70cc23d74166824b055e1a14268871d0d6e254c2aa42cd8bba150c2eb85450a5607f433083ce84970abc15382cd0a8a151c72a88d3049601246748d0319d6335c66e8cf703d619048ee42e7855e1552166c2a7073a17742eb86611a920b3415382af0d0a17742f2868b09a21c7427b86b70aa9092e173855f04950bb644f833f111d0b9e01e80371999)) (q (ReplayFast.packedGroup 6 0x24446bf405d800a373c01e8dc303be04b402e8d251eaa009c06381351ba20de4773413580e60184035806f03be370c6e7802d000a364402e8d251eaa031c013803d002211a40ae8dd70b5604d41bd83771ba64b146e64135818e009c096801119ea063c39a85250ea6374c305813482bb370c096803d03be0df4773405d9baa0574002806b00c201cc0088cf5002a061c6e889790a5201720aec02d00221402002c1c7005a373c037806b0022419c692815d1b3a00141bd837706fa374c6e68dd725a616bc962415d9afe00440ae8dc31afe048c0ef89850d11071e02081b389e636720afc3e31b9900b60168dd482bb124c24d805d88b2374a016cdcf007a370c0ef802d1a4a009c02e8d9d008235fc091815d1ba203241bc8735000a1d746c880ef122105766e1805d1b3a01046bf8123005a34940138dcf03be01cc00883e11b9a0ddc19380051b2203bc0ae849d0b8a0fec450815f1ba621fc3c6415f80de01cc22c84e3087e16cc36e415d86ee00f40ef80110e6a1d7483a810d1ba6124c22c40059b8601046bf812303be05d46a680bf0b4e1034002405d805a349401383c51b9e00f46e181df00de04b4063805d1ba20f846e68377047a36448368d6910c61eca02ec0c7004e373c01e83791092149c3ec402d878a373c01e8dc303be0f9c1f58dd11b9a0dfc016815f1b3a04b4067815d00ba1c946d783fb0e061e140fe81f5224236ec41a82550395057e6e783271b8601046bf81231092017440581750f4a36420aecdcf064e00b41bf803d1b86077c037806b00e604b4067872f0e4a1ef43c292a11bae07e46dd819f00ba0fec381912104aa057202ec03d06fe00b40ef87250f7e01bc039801122e21f6402e835a82bb077c0e34135874635a2004c06f00e6038c0fc8dbb008235fc09a80ef1b2205d46a680091b9104d60208d7f0246077c031c985021501060088041026a1d940318dd101c605cc0a2807502ba375422c88ab09c505760a28dd5002212141f084611242418c280414587320e4c24240638eca35a46e1812902e636440148135008206540bb80471a9a202c20290570e8e1e9c3968dd700c601d47748935073a06cc6e784971ba504ae06088f5106d02b60a280ac82130e6c0fc401180223752031c1fd0aae36ba00bc3471b99004600882b31ba500460088d7f008212dc00781731b22018c0088d7f008212dc00785311ba205dc6a6880b080a01ec05687470ea2005c6b4812b2295018e0088d7f008212dc00785311ba20e14290806301b605dc0238d4d101610140b98d9100f61f4c05683c50e8e45ec0528019213235a4014812b1b86057c6e282490dea1cca031c0111afe010425b800f002e05cc375401785da004608480631baa00446e8852d2416003a008c01102ba018c6ea8017001d00460088d4d02ba018c6ce8cf522be04ec6c8840520c2124c24e8dcf227e0e441c784a900424552008c15d00c636740678dd50a4200fc166841522ce034c00783eb22be04ec1828dcd1b22004400187ad1072077c1608dce8023018c6ea82cd02ba459c1f58dcd005a00fc007800d19ea44fc11b80e70276034c6ce81210926133c250810d0022373c3ae81df0b2d0b3601f815d00c6375469282f3059a255a179c03f02ba018c6ce80cf084a0484290818b0eea3c3c1799175013637341e291791b9e14f441c833fa2be3642179c0631baa01e46c882cda2be003a12fc769031505766b4806301d2367406785210233092c6e14069821205fa031c2cd1ba20bcc6c880ef1baa14bc6e9849909221d743a480631ad212140348d2522fe0fac03f91790f1501a60ae85ba80c737542978dd309320bcc6c880ef09221d743a48521059a374409c801700d23494064806301aa04646a64063870a049401c849909221d5c84981df0eba1f0c1a4825f079637341c58ee91b9e375c1ff858d00c5097e0ef915b087a373c2cd89351bad01a66ea852f1ba614841798d9101de12641668dd1070a33d409c800d069e426400c84910eba1eec3e183490d96036c8bd917f0af20f146e68fd323763eb46a68dcf00d2097c7af4313a2f23732180d1db1ad10bce6ea91db1ad20bcc6e682cd1ba214bc6e98499070a05d46a6880b000e209c6e7875d22f21f0c1e291ba85e70cd48ed84850a5e3752176c1331afd090e1c18dd6802b33242bb8ee30486183400a42cd8a62375215dc4d90b01096668f85251a7905a6101828b115100de03b8037018e009c0b4818e846b003c29c422d8c063dfc430822c842f01046e041a78c3e0d520a1c6910d564b7202ac0550a4202544f54115801e14da02ac05520fe2ed207ec63b034d03ee12c82bc80ab2ea4289850d17362e9c0d78b3305ae0154290800313d501564f586d91752442c5da84d9120601545d980fb09ba2b4a07dcbb10d2a442c5da809d24d623545d6835122f2189c37e8bab1ef215fc8b0896b0f8101568858bb511d61bdc2e193130a0e25bc56980fd22720bca021d07f13a2010c4e280550a1a270a02ad07f13a2010c4e2851107422702021c0431caa2702021c04320fe2742021c8890a2e270c02a89cd0086146c4df405580aa085a021c517138612f487280fb139617d4359819908f63f044de8f9f05b6217442a832b0afe1ffc71089c91d62045402140fb8a2e270c0cc8493009e146c4df844b099a) (ReplayFast.packedGroup 6 0xfe0008dd3038e00146ce8525002212b44bc402f800e353400e8dd1000a367400a8d25018e010478780011ba6071c6bf8121002203bc0ac834b078a0a1c6e7865f20e900760008dd3000a36740e3801d1afd00560008dd3000a36740178dd10a520052017c007008a353200ac011005e001c6a69167007e1d843dc875d0002374c0028d9d038e35fc09080390022375400a852500b615b2020c759007f00046e980051b3a071c6bf81210932043a000c03f000a367445680051b3a071c6bf80071a9a00041b0813b1ad2370c07491330ebe1d643ab87ab0e9e1dcc2ab87b506c636bc6e284f51a4900fe0038d4d000200fc6e88361027635a46e180071a9a00146ce8041018e3494022c07f19923752020c1c71afe03a4002824b1b3900fe0028d9d038e35fc067803f1ad203a408c403f867e04ec0028d9d038e35fc0908011007e34942bd911b09260f2c1848dcc807f071c6bf80071a9a00146ce800101a61dfc16083951b9e373424e8fad084221b201bce5512f100b63b48188800f00fc24980051b3a001c6c8803722be35a401680c10082220c6bf4041823a00fe0088979000e364401b80051b3a37548af8d69005a149c6e891b11a4a00fc1fd840d0a1e144c6e78a1b0e2e1f2a01fc077024e12ea01ec3e10a0100de0028d9d1ba604bc01680110a4a20dc3bb87eb007a0e1401b403d800a36740168dd3025e149441b87770fd61dd478787730e86001c6c88dd5018200446798cf11ba246c469280770136026405591690c0a080c3188e5f070200de2b6802f892625e2016c0071b2200b46bf80051b3a3754008813310c646c46e88527023a25e2016c005014e01a200ec011002f0484294838512f2124c004c10f1e4a15b2003c005027e029c0be4005808235fc00080051ba604f40038d9101de00246a6803f01aa0d8416080751ba2373c1ca849d1b9a3eb43e28761022100260038041014e0602003c30102ea35340038dd1080a202c0028dd3008235fc000811f01d21c146e78045071e00bc692876322d1001e6e481751a9a00146e9813d008235fc00080e307320b043c880751b9e36ec13c849d04c23b3c45b40059b8601046bf8499000a06446c880ef09221d843dc8125000200440ca80170b96148c0c98dd10736375a002c0411afe12640ba8d4d000a015c02d800900e204e46b48dc30426209c00381f30dea1d746e78dd7034a1d240ce857304aa39541b883fb016100268ed8008800b01046bf8499000a370a00bc4b712f215b410b837500e900266e481751a9a01046bf8499096e00040088d690f523744071814500ea1e4410b8dbb04f2098445b4005808235fc008887f030900060ef8001036601044584001800215d46c840018002370c0088009002e36740208d7f024603bc00e8979092604343b087b9000a374c331856d1ba20e040af4005802e36740208011003a25e40168004803b005c6ce804100120004002801d006e374c016c4a103be33d41c888b0803b005c6ce80411afe03bc037806b1b86077c039802d003a20547af40378a4637541f38dd0805b005c6ce80411afe03bc0088dc303be01cc84286cb003b45b46bf40178012000400b83e71ba9005e00b8d4d008e370c0968009000204fc0ef806b002237444568979005a124c3888e711baa1f9400c83eb002a44fc00e402d800204fc008897921e237547278502803b1fb46e990550ad9005e0c18009000200140358cf5082a186400e8017224210640418322803b0f7c6ea4017817200140398cf5067a0d0c31f8ecf06e100561f383eb1ba2083c6e6400980020f1409f8dc31a4a00246ce8957025a1cf2004cdc303be01046bf812301de018a000c13f000a370c0ef806b00e6004467a8017008e35340048d9d025a03040008461007a0fec692895722d2009c09587470e8a14943998dd51ba60e8c00a40019b3a0304096813f03be01bc03580731ba200b400e809f000200641fd90570e8e1ccc01481071ad100766ce8d2512ae00da000cdd11b3a04b403d8011014a027c00e836b092600046bf84a31ba616048a78f130ad90006060812d01de445c000875d214241dc6e282491b5d002600b8d4d008e00146e181df00d601cc0088cf5008235fc09180ef0012349404f801d007a3744405805906d6124c086875d23220c4a02ccdd11016370c0208d7f024635341fd908c807b037c6ae841105c500266e180411afe048c0358011000a077c0398027017e00f46e8846107f645e48b48dcd0e8e00241218732807b02fc0138dc3008235fc091800503be040c016c37f0625005e0028dc303be01bc0089167050e34946e880270192005c6ce80411afe00e409180ef12221d7c3ae87ab23221cd41698dcd070a1b2c9698dd2802f001400882871ba2370c0ef806f00d601842939167027e3d540968011050e349406480271ba2446c0c5889b07961ddc0c7872d1b9a10c46eb83290b5628b200ad0691ad246146e6400580e6373c01680051b2201746ce8dc3008235fc07781350eba1d2400b8d251baa004467a883d002a35348a68dd0802f00146c880271b86373c02e8d9d008235fc07781350eba1eec091802d00d601cc008803d00b2032423083fb093a0d642e48325002d00f601e81df00d601cc00885910e6a375c1bd837706f2374c6e68dd1258a16b423441358082)))) (q (q (q (ReplayFast.packedGroup 6 0x14c86384fb1cce14649248a1e80a7399c0294057861e1bdc02083c500ae01f43518d450a26143c50d85010d920b2a03ec6f700ae01042b085131479014e9248a3c80830354504811501aa282404985f7078a03b483f8a0b14c2275402089a90c2e014c02183151a86429c4358a010f9a1ffc35186530c9e0a142bf85850622156c50183350d8e0a54048834123a1014e02089a920fe282c06a8a09012617dc1e28119262220cc40d8311052e426c09a807c808341fc53089d514161ba407680930bee081402080430232050498889fd105e0e948ce8a0300a61552020c315051601020a0d07f14161aac04985f702324c4441987fd0d2a214436887b713f504d60e2927f140503b631080ec81ab0354503907f1416024c2fb8a6113aa04d40218119262220cc41887271c4a0bdc17d821f091226a40e08a00826b03545038093056a0c544d490a721de280208cc57f0b0a41f450140d581263fb450580d5023213447cf885d0ffe4aa40a3411993f603547f68a0b0c42224c44880930bee04d40a386530afe07c414286e3096e3e7c34c846d05ba216c50087df1f96122c19a838301fe1dc408c8291135104d641887270e020bdc4bb40d593fe1d9c7f68a0b0a2222044fd84770d760ec2049c42901da10a404980d51caa27ea049c4291412024c08ac1ff140d024e214809301db41fc505409388522824049870d1caa1552049c429078a10ac48c8a0b0d5613ec2128f9d1402024c61d40d59f3e2154710842901aa281c28b89fd0d660f1421584250bee3ac40cc81af021e275425b831500860cac0ec928b140503561e2842b084a0664018853a816309342898a0680af23ec518400b80ae11b434884c10d5e3a7c0ec885b0fbe1f9c3fe848b090e1b54094838303e61d5481d82cf001603b424f87a32482143c89b40578c0617ec4dd90ef1479008e08a8011802228546428022807f11fc012402380222854011803f00ae013c1478145141d015e01f8011142a008c50c89d7142e015c021831502a2219c39390ef1f92284202bc3732466050201fc9ab13ae286417d803f002228540119233141e144c02b40239432004450a89d700aa008c508853f0d2e0354021813513560bec7bf885d103a02c42d18a1302a60842058ca170162189c8fe8a12826b004450a805501aa010c14c860d0c720c3490740d58046284434b8011142a275c18a82b51356183415280d5142e3a542598a1281ab275c18a802314221a5c17381508047004450a80230c5e189c02192c11425008e0088a1513ae008c2d4859d142e284c06a8043056a42dc4d540d58a8202c458489aa81631a4417d8f7f10ba257c02bc0d513f5008e30380231e5e010a011c2b519a226aa008c0110086275c09a802311c22862008c9d700ae285c09a8023143226ac7a3801103b6283c50980b106664bea02bcfdb0022283c02b89d70c4204d40118a1913560bec9a8827c82b348942aa41418e1a17fa08ad07f1435015e2bf858520fa284a011c115142e0c348778fc7142217cc011858f00ad04561868114804704d450c85f50c421c3444a8897142e09ac2c782e5028e19440d680d1004623241c28228826b275c1878011057a23ec07f8e4f14ca3af44d58a0d1cce015410281351421004600888670e4e21ac0ac8043028205720acc15914c2275a0acc01110ce1c9c0ac815da15628620acc31503fe285c008886b0ffe1f3485f80550bee430c947857f0b0a28445098f79066a468c8bc8e8513f500460ac8eb1044600440ff8a1880231c3429085ff035e275c008815d0085056600880430e1a14840ac401182be1c3437485210bfe144c38789fb0c8a235493580b9077a02741c682e114260cc48018465053626ac02e85f9088a004450b81ff12dd057e7658513142602744fd415d862a0ad47588ecb13561aa41118a13067212aa0acc5ff062a06bc4eb41458a2627ea0a0c145142605043ff90c3217e01520a2c7ff028a41f42df8054828316140a041458c2a1bbc31f8145076e13f40f182150135051638685210bfd05060ff8a16827f05045618e55157e143c288813f159d05062908e550006010a09fd10b157904d632587e10cf504be0fa82c4825b1b241d8412b8a4204040a08c7c824f02c48134119823214b42998d790f6636aa08cc521100e35d429782af1b4d028e09b80a2822b4a947be41118bfa08d2087c5fd0229040e2fe85b881bf17f410540318bfa00c2007c5fd001d03662fe825a809b17f402640d58bfa113a064c5fd0f0102c62fe867c815717f422640a58bfa0eaa051c5fd1229027e2fe886e813717f411540998bfa2642043c5fd0145020e2fe898280ef17f48c440758bfa2552039c5fd08f101c62fe829c80df17f4150406b8bfa2522034c5fd126d018e2fe83b880c317f441d40258bfa009202ec5fd00e901662fc816880af12244194045a1fa3ce2019c03311d9010621c8d42807f180c1328042805f1aac8798d42803b0cb47e94015835a08b2008c1b7103620cc05c8011246208043cd40118a82187c2c281b71032206c7138833073e0baa003c63506dd00161f583b48003004467a80051b3a001c6a681c71afe00e409080011ba600546928027018e00746e8802f1b22021c6ea8525093200fc14380d90fea0f941ed83e10c7237340f1838104ea15b43f682130e69) (ReplayFast.packedGroup 6 0xa7c00d81af00f20a9403383530006021c1dd4081801201fc03c81e080ff0a9420a91b5001205f203cc0790012491203cc00922be003c3a5800922be003c07a807f02f2321428184eb035e02040ee807881030024007801b077501fe004813302fd01ee14f8303054a019c00d82a900120eec03f815500f61bcc03c407f81f2097203dc01b09b20c0c642829f055600240aa86f308ee01ec96b835d12dd01ee00d84d908ee1bcc25283b080f3160420f808d06a501de583850915f101ae2bf802b008501960ac85fe80b713e42ae405393ee01045244019803223ba019c52d012500b618d80090639008635e84aa80371af48e784aa801341fc01983170012066414281910036003402982c50592438c854821f038a1a1c3638979035205bc14f829704de09c401682a70032008402d88d10b0a49fc40d8833060e14442fc85f51519016e17e82f90a222a32029c00d062e1f547ed8fc71f7a0bc410f820901b20fb200dc033062e199c402801b00a6399c81088f280371f54718801a80a700cc0cc8037062e014c02d81b50525016e333831701c205c4156405380660c5c00482970902438c01ec511004500b618b8e6703f63a0c141802c80670c5c47b402d862e406c7778208804310b453582fd1575006600c82fd05f22aca00cca6705fe2e4200bc58f0c4217ec3558fc900ca4cfc3be81d910ba216c1c081e90ffe1ff40a3833b0d2500160028415061a001420a904122ce005c72a81b5059219cc00182930d0e148405c8e430449005e002841502ee090410f40059b2e204c43b8d3f02c20014099831709e1004e0f2819f0b9a205a004c017003235440628ded017a004c0048df30a6202fa00cc017017a004c004801900fe37cc8be92d48033005c00980771b0200246b6811f1a56032c6f685cf016205d46ca884b00f237cc3ad92d509ca00f200bc017003201dc6c080091ada03a40148dd903a6004c00480d325a900660098df100ee36040048d6d01d2047c02d8dd9021a1d7c3d584c905a1005e00980770b9d004e03b8d81001235b408f80170a4200646d0801304be005c00c8da10026148403b8d81001235b408f818d0ee61d5c41384930545006603d8017802e01dc6c080091ada00641ca838f1bd644cc6f48ded00ee36043ae87bb1f59006603b8d81001235b4074811f003204f432384e309261b2c086875f0f5637641068dbf00a600040f782d4803300846ca80171bda368406780771b0200246b680e9023e00643fc80ed12f2124c8c04019802e37b46d080cf003100866d080091ada055c00b8ded019e01dc3328d80802f002400b8399006604f4071805d05720c6a00cc0771b0200240168d6c802f00246b6807720763602004c0090032001603b8d8101de0014050810a800b1d7c3d580211be200240028ded01c604e41cc805d03be01dc6c080a1002e455c36582d31bb100863af87ab00ee36040778009000a37b40718139024a008402e81df059e3762010c077000a37b46c0839b1bea064c6ec4005802e002467c80051be6426429780f7077e1362002cdf1070a01dc6c0803900d604940028d2b21261d5c01090591b29001603580091be637c403b8d81024a00846ca80ef000a37a40408d510d1e461a040cdf10042005c03b84152082173c0118523000501ae004809f213100868ed80088033476c6ca4017801233e484c80f7025900266d08cf90012148429385251bda37c41cc83a28013005c0048cf904ee09344bc86bb0721005e004813b00ee36046d08cf90026005c249810722be0e4401080e71b2a128488b8f211bd61d746f980810f7614b48248ded1bd20ffc8b840179b42004c004813b00ee36046d08cf9020e457c1c880210032039c6ca80171bd620e424e8081222e37cc664875d209237b43dd8fad1bd1005e1c7806b11a5002608880770b9e37c46c08da1024225e42568df3002e37b48348de90702002200bc0771b02005c6f8409987322512009c0cf1bda033406380c1013237146958d510882004a03bc0770639026667c80cd018e03046e28d2b1aa2459c89083dd07d209b203bc11d02e601dc6f881770eca37cc04c80ad1bda038c05fd2d503ae0e4c1f0869b08c245e446c40ad8a4625e204ccdf30a6214846ca8d6d01d637c46a88ded018a101482b87470ea20bbc001810480ef01dc03dc52f1be501de08e811702e605dc03b90991ad901de03d80db00ee116404c407781b641fc112816b09ee116426c868300ee3cb203dcd9501d6354403d82ef1a56212c05f80370046143c28480ac813f37640f281ef03e607ac0698dbf1b8a37d46d8809f1bd1034e6ec81eb01aa36c2050c1231bb1004e819822100fe034c67c80a10472091c6d883572242118c12a829904de37d400986a11b7e37a46f5819f0362414c0e440ed8a4e37cc8d88dec81ab376467c81e503de07cc6df8dc51bea41ac1cb409f81aa027c6f880e1001a07ec67c813901e603d407b81a300ea36046ca91831bd637b4137849b0802354206ac09f066a4b52058c5311be5024e298800e80d71ae436284de80a707dc03540419caa014c049804120fe0874528409380a6192404983c50162117c1e040b18bee0104311809300fb3e7c42e87ff26a2194a02bc5070135014e83f830f03fe01040298a4f0162293c28c87071449014e187804100ae)) (q (ReplayFast.packedGroup 6 0x32422089d3063e109403e4007807a00dc06489e30d22001c4e9907f13ce1aac00b8015084a112c019844713c2188400e8e25008a216c2bf858f078e16142cd87df0fce1ff44ee802311a2145c4ec8e3b097a11b424592191f7601fa00ac01720fe279c00389d30192278c348800d1caa008c7cf8517039e0b6c42d89d913ba15fc99383bd24d6175430386130836010c4f089a52436080c00e828b0029005e83f89e7002301b44ea4007809e00f401b804113aa48942208043000e278400889a5051606640878e550fa21f5c15680008023004400b89dd05ee3e0a003c03d000e00da00bc03d006e01544f1888d0192222c00b4055800e2782008c0c913c61a4401e8037001a01544ea844100b2442c14689e710b6066435587fd021e12dc72a805121f6008c2bf858513ba145c93b8f9511a218444ec832f02b641c4008808880b300f401b89e120fe001c4f34055807a00dc83f809313cd00f601e804fa0fe279a01ec03d0a1a0e844ec4007800e2764314804f13c61aac06484550c6e3cd47a7857f240200244d2810f0c06027a003c055000e279a02ad1e100aa008a029c05307e901561fa851b13aa014e31b80a50109010628c89d90742020200ec0e705ee192400e80c900a6087c15e81330ce602fc02f863d23fa1b1c0218a91062a21ac473805901420704067401d85ee0074020805505f6269c10f90ef035a09ec4f8401d81ce007401190a510b61f7c17b80c68077004c548802ba3fa010a00ec01d01ce429442e87ff10b6003417b80fb00e6016c009802b114a00ea02dc6c501ba052c02d8d0c80e70bdc07d87df0d221b2c324846b0d0e49d401d821f005618f41b481ed05d201ca015c01314890076073800d05ee274c7cf88cd10ba216c4ee87ff0fbe031c01183c701560ea4046801d00562692063c19b186102ae4f386ab0c421ff4446888b0d220f1c0ec8eb9262206ec36940118d5617d4055803710fe14440ec83c7002102ae31e8ff30046145c05289d8812702048f0861a80bf031c34a805f1caa033202fc05f019206bc033c51701a5017e02f80e30be643bc050405f8b0a0b5c310805f106621a4918864f15220a14212804315da01b4062405f8b0a1aac310881b0ffa49fc93286d1038a3b3c24b802280270b5c32485f50026017c0338265008601b450180b90c8a3954232829b0046144428b8037144202ac253406d8a363954008406785ae1b2c17b806d21de019c2448a3480bf17d4348896c802717d4348896d0b0a17d431086ab0d221fbc40d87fd24fe49942b5805124e607941bd8131019603b40a1805f01260bdc00980d123e206e44428f83113903b6348881b24fe07142c282d70c421ba4162811d0046123c16c824481971a4440d927f038a16142fa82d70d561884374876d04fa0b64162848f023a004201ac22100f602fc3488f7f0bf21894145885d0ffe194c3c780350196216c3fe87e704fa166c2cc857f034e291445388a51caa008c076921902464512076c02304d611b425e849f06a20ffc7428a0a81d7030452582b513c103a606789b5137622d44d240d59caa025204ec09d01aa036415a89e31caa01c428b81af1449035683f8a4e813b010c83f8b2d1caa02542888071942e0254038809d18ae14340d78c2a813b01c48858ed501e101c606a8b5d05fa01c457a80e910aa02cc62b910b013a2fb2059c207062a18bc389409d80e2000c05986c301fa388a038cb5d00063dcc62b80eb0a1a144c42e8c2b17da207446a926b013a02e41a8838d18924c240e292f108ca01c2075ca1701d34bfc06a4055a0fe2d0472a80550a2202544e9400b817e002c527403f8de600fc1d8407b80f61202029c07b00a501b603d806c81cf01ec439401980f60062071c07b11c9038603d85e681bf01ec4b740db80f62fba06cc07b1499035603d8c5481a701ec51340cf80f626e2066c07b1431032603d89e4818f01ec52140c580f62822061c07b13ed030603d8a48817f01ec52840bd80f63142058c07b198102b603d8506814301ec51d405b80f61412003c05b000d027e25b81d8811f023c127409b84061e3c1d9803481271884131864e811f01044fa408d9ee604fa022c5f50089022e03d8502810f1c3409540818a36004203dc30f0059015e0918256807309e402b876e804b047483f819902e601ec0bb8009004a09e401c897880f7009434382c68073073401c906300f62be42878ae880f714442898ade80af042425a4025804a0664016811d061a0c3c83f811702ee04cc15f81a503ea05bc0e1804d0b4202048dc8057044900960cc802d023a1b64187907f0586045c0bb817300120adc0e88fb5010e01341d88375011609fc03d85ed004a018419880c90449022e0ed811d12f2178c2f086450002011c112809b125e0184283813309b2023c1f383eb00f20cdc0b381ef04a635dc6ad812901864512043c5df21c1020631e806906be108a03bc95d057d00a608f8028807301dc288905c805300e4014851e80ff1a0c3438edd06a21ca424f407b8432022c1b6827e80f308bc6f040318a5e00c2033c4332226093a007c00900fe003c968806722be0024007800502f9019e007801b001214e420f83ba801f019c64281bd00360eec004800f01be0252033c07f00f200243848079029a0204033852100f5019e27686f3029a) (ReplayFast.packedGroup 5 0xf0a00ace55033224ca001c0030776190c2c984df001200543c980e50b01005600183bb0c86164c26f80090b020b1407282ad02661de2001c5210006001e00380228027003c1564011800e39540114007800e002e186802c800f002c0a4801f002a005c359907f000e1bb400880430c5e0c54975886b10ce1ebc393801300320ad404e828b01860074955809a8033033c7cf89a6802703ac4da4011803e005400386ed002203044da80190d32093c4f982df205a11b416d885b0afe1ff483e8a3f20160ac40184011803e005400b800b000e47f4008801300bd00460478517144a49ac0198010803f005400b8021018200a406c805f005612f434a80170c42001c18a8a9104620684017886910ce02842cd87af001a184400f8c388053005401080c1002e033c359800b001a038c00381271e5a010c2bf89668043005c00580070052008415a812700850086014800b000e124c83f8017002a145c01081270de641fc02180e905ee0d32014c00b000e124c83f8017002a145c01084f9227200a44da89b700261b1c01a804311f203a201ad22523c500a6003801700160ad497d804310aa388428d9225140a00ec5034021935a0ad40328042802b005c00580070036008401492330086005415a85171359005691980430d660c5497588690ffa036405480148053008400d8017006a019a010c01b002e008401a80150042006c01a846d01b212f40058007019e081400b86b304761e540538351257e010c317831525d621ac43487990fbe1f9c3fe826904ce23a4618849f10a2079c1448383005100d60058017000e00d415a92bf008500d64db89a705b6073c28d857f092a09cc4d440218016005c003923300a6010c00a82b50a3626a200bd07f137602fc03d80171496006c52786911efe216c00680210c0e4c9a018d21910a212f492988a2804341fc51e800b002e292c4dd807b0036293c0038205017e1a447bf885b0ffa1f7c756828510a223a42a6822c802f41fc4dd80bf000e4bec0058017001a41fc4dd885d0ffe3cb4093806a802f41fc4dd80bf00f6293c3488f7f10b61ff401a8043092609ac32488a7114a47f41d68a4500a21b4c0d38715098a130c0f282912289002e83f8493006e002c00b802104d600c405f807b149e292c260803512c6010c8fe83ac8043008483f8031006e143c50584930bfe1af4379830b2152025c23e8025007e020c05b817c8063144401b4017806e41fc28889ba801700dc288801b20fe002c01b40158a360312008c3bd1c7a44e41704007809e004401e8037000e005400b8031248d005e8138006802b00f401b80071c3e279c22589e10c42))) (q (q (ReplayFast.packedGroup 4 0x97409782be800741fc0078e550006006c26c4003801e0024001817b02fe395418680370026001c1a283cd002e457c3bc4013801205fc353817b268e035c8af8165057e07ec00980b9079a215c42980491ace366c0f28728801f0024001817b02fe39541868037083e001c007870a8007395418680370012000c00c841f000e05e49a38259008e08fc0138581022601d400e81630042007c84140218a4a385a00fc389026635da00ecd9f1b520e246d6401982f24d1c09b8099068a001c8af87790db20a043b584bf070e214c0b28013066e347c6b38d471b5a095409481f3015d001e045814f000d000e72a830d006e00240be8003026e160400c829f0caa195c00e8f1d06c9007601b80090b02196420f8f350159006600c8924800700240be801d006e3954010821b00521a9c7a382c700461a1c27b801f0206000a00fc00902fa395400f80b9044900a614b801f00dd008e2f6817d01ae1a9c0d581fb055a02e411288dd0575008608b800902fa007401b8e55060600842ec85e90bc2018c03483af08be16047a384d8804300240be80d71caa0084081806f0f263d1c0014021801205f472a801f017202d40308224803f0c342c9401d806e0024461801d227a0bd472a800f000d007631b8449037e160200cc0b90c85005e07282ad0146) (ReplayFast.packedGroup 3 0x2a007c6490235002e83f80170016144472a8017001614840808013001e06bc5ad82fd1429004e00b800f0016148480888551caa004c0d78b5b01662bcc8fe851317d60ef405c926b11aa1914170846505360e3423e805d044e037a009ce550016021c00b400b801602ec00b849300262e4c0d7812a8027005c25c8493001e2ad4301869905f608141b3885d10b6217c3c787df0e5609440cb80ff066a292c2848c7d00260afc74181ad1c6608cc5ed809102c60edc308816c802f0354008907f149606bc72a8318801f3954007907f0162144405e4013812a0b1429080250005003e04a80c0800700b40018320800f)) (q (ReplayFast.packedGroup 2 0x9416281c505921b1c72a83bb0012003403c8001001e107419b801301b62fa438a80708003000442181d50932015a006c30d02ea476c0c88025058a0654084800d00120afc003807703ea0adc2ad83930099004653080108027004c6c184991c15001672a907f000a00442db85fe8027125c6c3400b8072) (ReplayFast.packedGroup 1 0x2200b4000804b000500060cc802505921a1c0008025030203840024001804a06540c8800902ea000400591db000d000600a902702ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28280 : (runProg 6 (evenMask 217) (s28280,get4 s28280 0) p28280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z284 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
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
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h26 h42 h46 h47 h64 h78 h79 h90 h91 h96 h106 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u96 (R u91 (R u90 Z1421 90) 91) 96)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s28280 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R Z4853 u78 78),Z1023,Z1023⟩,⟨Z1984,Z5735,Z1984,Z1984⟩,⟨(R u53 Z2761 53),(R (R Z7807 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3966,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1180 u95 95),Z5147,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2131 u106 106),Z5836,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u42 Z447 42),Z4521,(R u42 Z447 42),(R u42 Z447 42)⟩,⟨(R (R Z1521 u26 26) u32 32),Z5288,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z6650 u64 64) u128 128),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4708,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u4 Z1833 4),Z5574,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2667,(R (R Z7256 u64 64) u128 128),Z2667,Z2667⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R Z4878 u78 78),Z1076,Z1076⟩,⟨(R Z2028 u111 111),Z5751,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u53 Z2808 53)⟩,⟨⟨Z277,(R Z4029 u78 78),Z277,Z277⟩,⟨(R u96 Z1219 96),Z5175,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2223,Z5855,Z2223,Z2223⟩,(R u121 (R u90 Z2976 90) 121)⟩,⟨⟨(R u4 Z551 4),Z4597,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z5305,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128)⟩,⟨Z2454,Z6794,Z2454,Z2454⟩,Z3319⟩,⟨⟨(R u1 Z817 1),Z4732,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u53 Z1874 53),Z5660,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2695,(R (R Z7452 u64 64) u128 128),Z2695,Z2695⟩,Z3553⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3840,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,(R Z4895 u78 78),Z1114,Z1114⟩,⟨Z2058,Z5804,Z2058,Z2058⟩,(R u117 Z2846 117)⟩,⟨⟨(R u4 Z339 4),Z4243,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u90 (R Z1339 u89 89) 90),Z5227,(R u90 (R Z1339 u89 89) 90),(R u90 (R Z1339 u89 89) 90)⟩,⟨Z2248,Z5871,Z2248,Z2248⟩,(R u121 Z3037 121)⟩,⟨⟨Z607,Z4625,Z607,Z607⟩,⟨Z1735,Z5531,Z1735,Z1735⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6883 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3376⟩,⟨⟨(R u90 Z908 90),(R Z4775 u78 78),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u117 Z1914 117),Z5689,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2721 53),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3879,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1146,Z5108,Z1146,Z1146⟩,⟨Z2078,Z5820,Z2078,Z2078⟩,(R Z2909 u128 128)⟩,⟨⟨(R u68 Z377 68),Z4409,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1459,Z5260,Z1459,Z1459⟩,⟨Z2293,Z6310,Z2293,Z2293⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z660,Z4673,Z660,Z660⟩,⟨Z1799,Z5558,Z1799,Z1799⟩,⟨Z2611,(R (R Z7067 u64 64) u128 128),Z2611,Z2611⟩,Z3430⟩,⟨⟨(R u4 Z973 4),(R Z4822 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1961,Z5707,Z1961,Z1961⟩,⟨(R u117 Z2744 117),(R (R (R Z7726 u64 64) u92 92) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1041 53),(R Z4857 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1990,Z5739,Z1990,Z1990⟩,⟨(R u117 Z2781 117),(R (R Z7822 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3984 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1185,Z5160,Z1185,Z1185⟩,⟨(R (R u42 Z2158 42) u46 46),Z5840,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,(R u121 Z2940 121)⟩,⟨⟨Z493,Z4541,Z493,Z493⟩,⟨(R u90 Z1531 90),Z5292,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u47 Z2402 47),(R (R Z6686 u64 64) u128 128),(R u47 Z2402 47),(R u47 Z2402 47)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4714,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1838 4),Z5578,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2673,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2673,Z2673⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3808,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1093,(R Z4882 u78 78),Z1093,Z1093⟩,⟨Z2033,Z5792,Z2033,Z2033⟩,(R u53 Z2818 53)⟩,⟨⟨Z284,Z4141,Z284,Z284⟩,⟨(R u96 Z1226 96),Z5180,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2235,Z5859,Z2235,Z2235⟩,Z2999⟩,⟨⟨(R u4 Z560 4),Z4605,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1689 65),Z5309,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,(R Z6844 u46 46),Z2472,Z2472⟩,Z3333⟩,⟨⟨(R u65 Z849 65),(R Z4757 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1883 53),Z5673,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2703,(R (R Z7482 u64 64) u128 128),Z2703,Z2703⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3860,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1119,(R Z4899 u78 78),Z1119,Z1119⟩,⟨Z2062,Z5808,Z2062,Z2062⟩,Z2859⟩,⟨⟨(R u4 Z346 4),Z4388,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95),Z5231,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95)⟩,⟨(R u42 Z2256 42),Z5990,(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u79 Z638 79),Z4639,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1761,Z5537,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6958 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3386⟩,⟨⟨Z940,(R Z4779 u78 78),Z940,Z940⟩,⟨Z1928,Z5695,Z1928,Z1928⟩,⟨(R u53 Z2726 53),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3672⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3883,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1155,Z5112,Z1155,Z1155⟩,⟨Z2082,Z5824,Z2082,Z2082⟩,(R u57 Z2917 57)⟩,⟨⟨(R u1 Z389 1),Z4479,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1472,Z5267,Z1472,Z1472⟩,⟨(R Z2320 u46 46),(R (R Z6346 u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z669,Z4685,Z669,Z669⟩,⟨Z1808,Z5562,Z1808,Z1808⟩,⟨Z2635,(R (R Z7117 u64 64) u128 128),Z2635,Z2635⟩,Z3452⟩,⟨⟨(R u4 Z982 4),(R Z4838 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1966,Z5720,Z1966,Z1966⟩,⟨(R u117 Z2749 117),(R (R Z7747 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1058 117),(R Z4870 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2009,Z5743,Z2009,Z2009⟩,⟨(R u117 Z2785 117),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z228,(R Z4005 u78 78),Z228,Z228⟩,⟨Z1198,Z5165,Z1198,Z1198⟩,⟨(R (R u42 Z2162 42) u46 46),Z5846,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4548,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u96 Z1541 96),Z5297,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u47 Z2407 47),(R (R Z6730 u64 64) u128 128),(R u47 Z2407 47),(R u47 Z2407 47)⟩,(R u47 Z3231 47)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4722,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u68 Z1854 68),Z5582,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2678,(R (R Z7342 u64 64) u128 128),Z2678,Z2678⟩,Z3533⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3827,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1100,(R Z4887 u78 78),Z1100,Z1100⟩,⟨Z2042,Z5796,Z2042,Z2042⟩,(R u53 Z2822 53)⟩,⟨⟨(R Z306 u15 15),Z4169,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u57 Z1254 57),Z5187,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2239,Z5863,Z2239,Z2239⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z566 4),Z4612,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1700 65),Z5521,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2495,(R Z6854 u95 95),Z2495,Z2495⟩,Z3352⟩,⟨⟨Z887,(R Z4762 u78 78),Z887,Z887⟩,⟨(R u53 Z1891 53),Z5677,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2709,(R (R Z7530 u64 64) u128 128),Z2709,Z2709⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3866,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1127,(R Z4903 u78 78),Z1127,Z1127⟩,⟨Z2067,Z5812,Z2067,Z2067⟩,(R Z2881 u64 64)⟩,⟨⟨(R u4 Z353 4),Z4401,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1418 u26 26) u27 27),Z5247,(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨Z2274,(R (R Z6100 u64 64) u128 128),Z2274,Z2274⟩,(R Z3073 u64 64)⟩,⟨⟨Z644,Z4661,Z644,Z644⟩,⟨Z1765,Z5541,Z1765,Z1765⟩,⟨Z2582,(R (R Z7000 u64 64) u128 128),Z2582,Z2582⟩,Z3415⟩,⟨⟨(R u91 Z948 91),(R Z4783 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1947,Z5699,Z1947,Z1947⟩,⟨(R u53 Z2735 53),(R (R Z7677 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3679⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3930,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1162,Z5134,Z1162,Z1162⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5828,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u1 Z404 1),Z4493,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1497 u95 95),Z5280,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2344 u111 111),(R (R Z6489 u64 64) u128 128),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z678 u46 46),Z4692,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1816,Z5566,Z1816,Z1816⟩,⟨Z2647,(R (R (R Z7144 u64 64) u95 95) u128 128),Z2647,Z2647⟩,Z3458⟩,⟨⟨(R u4 Z989 4),(R Z4843 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1972,Z5724,Z1972,Z1972⟩,⟨Z2753,(R (R Z7762 u64 64) u128 128),Z2753,Z2753⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3786,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),(R Z4874 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2022,Z5747,Z2022,Z2022⟩,⟨(R u117 Z2789 117),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z249,(R Z4017 u78 78),Z249,Z249⟩,⟨Z1212,Z5170,Z1212,Z1212⟩,⟨(R u47 Z2196 47),Z5851,(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R u79 Z532 79),Z4593,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u96 (R (R Z1653 u92 92) u95 95) 96),Z5301,(R u96 (R (R Z1653 u92 92) u95 95) 96),(R u96 (R (R Z1653 u92 92) u95 95) 96)⟩,⟨(R u47 Z2415 47),(R (R Z6778 u64 64) u128 128),(R u47 Z2415 47),(R u47 Z2415 47)⟩,(R (R (R Z3260 u95 95) u111 111) u128 128)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4727,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u68 Z1862 68),Z5586,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2683,(R (R Z7410 u64 64) u128 128),Z2683,Z2683⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3831,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1105,(R Z4891 u78 78),Z1105,Z1105⟩,⟨Z2053,Z5800,Z2053,Z2053⟩,(R u117 Z2836 117)⟩,⟨⟨(R u79 Z327 79),Z4229,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),Z5191,(R (R u90 (R Z1335 u89 89) 90) u92 92),(R (R u90 (R Z1335 u89 89) 90) u92 92)⟩,⟨(R u42 Z2243 42),Z5867,(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z583 68),Z4616,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u42 Z1720 42),Z5527,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z6862 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3359⟩,⟨⟨(R u90 Z899 90),(R Z4766 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u117 Z1907 117),Z5683,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2715,(R (R Z7560 u64 64) u128 128),Z2715,Z2715⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3875,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1134,Z5069,Z1134,Z1134⟩,⟨Z2072,Z5816,Z2072,Z2072⟩,Z2904⟩,⟨⟨(R u68 Z367 68),Z4405,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1448,Z5254,Z1448,Z1448⟩,⟨(R Z2289 u106 106),Z6206,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3086⟩,⟨⟨Z654,Z4666,Z654,Z654⟩,⟨Z1787,Z5554,Z1787,Z1787⟩,⟨Z2602,(R (R Z7026 u64 64) u128 128),Z2602,Z2602⟩,Z3424⟩,⟨⟨(R u91 Z958 91),(R Z4818 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1951,Z5703,Z1951,Z1951⟩,⟨(R u117 Z2740 117),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3954,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1176 u95 95),Z5142,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 Z2123 121),Z5832,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z424 65),Z4506,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1508,Z5284,Z1508,Z1508⟩,⟨Z2376,(R (R Z6568 u64 64) u128 128),Z2376,Z2376⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u79 Z742 79),Z4701,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1825 4),Z5570,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2661,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2661,Z2661⟩,Z3472⟩,⟨⟨(R u68 Z1006 68),(R Z4848 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1976,Z5728,Z1976,Z1976⟩,⟨(R u53 Z2757 53),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3760,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1027 53),(R Z4854 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u47 Z1985 47),Z5736,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u53 Z2762 53),(R (R Z7811 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3970,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1181 u95 95),Z5157,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u42 Z2138 42),Z5837,(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u42 Z453 42),Z4533,(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R u96 (R u90 Z1527 90) 96),Z5289,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R Z6670 u64 64) u128 128),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,(R Z3205 u128 128)⟩,⟨⟨Z758,Z4710,Z758,Z758⟩,⟨(R u4 Z1834 4),Z5575,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,(R (R Z7277 u64 64) u128 128),Z2668,Z2668⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,(R Z4879 u78 78),Z1077,Z1077⟩,⟨(R Z2029 u111 111),Z5752,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u53 Z2809 53)⟩,⟨⟨(R Z279 u78 78),(R Z4037 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u96 Z1222 96),Z5177,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2224,Z5856,Z2224,Z2224⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z554 4),Z4600,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),Z5306,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨(R u47 Z2459 47),(R Z6809 u95 95),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3321⟩,⟨⟨(R u1 Z819 1),(R Z4751 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u53 Z1877 53),Z5661,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2697,(R (R (R Z7460 u64 64) u95 95) u128 128),Z2697,Z2697⟩,Z3581⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3854,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1115,(R Z4896 u78 78),Z1115,Z1115⟩,⟨Z2059,Z5805,Z2059,Z2059⟩,(R u117 Z2847 117)⟩,⟨⟨(R u4 Z340 4),Z4249,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1387 91),Z5228,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2250,Z5872,Z2250,Z2250⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z609,Z4629,Z609,Z609⟩,⟨Z1744,Z5533,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6900 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3382⟩,⟨⟨Z913,(R Z4776 u78 78),Z913,Z913⟩,⟨(R u117 Z1917 117),Z5690,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2722 53),(R (R (R Z7642 u64 64) u92 92) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3880,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1151,Z5109,Z1151,Z1151⟩,⟨Z2079,Z5821,Z2079,Z2079⟩,(R Z2910 u128 128)⟩,⟨⟨(R u68 Z378 68),Z4416,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1461,Z5262,Z1461,Z1461⟩,⟨(R Z2294 u106 106),Z6321,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z663,Z4677,Z663,Z663⟩,⟨Z1802,Z5559,Z1802,Z1802⟩,⟨Z2613,Z7070,Z2613,Z2613⟩,Z3445⟩,⟨⟨(R u4 Z976 4),(R Z4823 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1963,Z5717,Z1963,Z1963⟩,⟨(R u117 Z2745 117),(R (R (R (R Z7729 u46 46) u64 64) u92 92) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1043 53),(R Z4858 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u47 Z1994 47),Z5740,(R u47 Z1994 47),(R u47 Z1994 47)⟩,⟨(R u117 Z2782 117),(R (R Z7826 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3993 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1186,Z5161,Z1186,Z1186⟩,⟨(R (R u42 Z2159 42) u46 46),Z5842,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4543,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u90 Z1533 90),Z5294,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u47 Z2403 47),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3209⟩,⟨⟨(R Z780 u15 15),Z4717,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u68 Z1848 68),Z5579,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2674,(R (R Z7292 u64 64) u128 128),Z2674,Z2674⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3809,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1097,(R Z4883 u78 78),Z1097,Z1097⟩,⟨Z2038,Z5793,Z2038,Z2038⟩,(R u53 Z2819 53)⟩,⟨⟨(R Z302 u15 15),Z4157,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1228 96),Z5181,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2236 u111 111),Z5860,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z561 4),Z4607,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1692 65),Z5310,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6847 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3337⟩,⟨⟨(R Z859 u89 89),(R Z4759 u78 78),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u53 Z1885 53),Z5674,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2704,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2704,Z2704⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3861,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1124,(R Z4900 u78 78),Z1124,Z1124⟩,⟨Z2064,Z5809,Z2064,Z2064⟩,Z2865⟩,⟨⟨(R u4 Z347 4),Z4389,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u92 92),Z5232,(R (R u91 (R Z1391 u89 89) 91) u92 92),(R (R u91 (R Z1391 u89 89) 91) u92 92)⟩,⟨(R u42 Z2258 42),(R (R Z6026 u64 64) u128 128),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3052⟩,⟨⟨(R u79 Z639 79),Z4641,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1762 u106 106),Z5538,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2560,(R (R Z6970 u64 64) u128 128),Z2560,Z2560⟩,Z3390⟩,⟨⟨(R Z942 u27 27),(R Z4780 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1937,Z5696,Z1937,Z1937⟩,⟨(R u53 Z2728 53),Z7662,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3884,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1156,Z5114,Z1156,Z1156⟩,⟨Z2083,Z5825,Z2083,Z2083⟩,(R u57 Z2918 57)⟩,⟨⟨(R u1 Z392 1),Z4480,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1473,Z5277,Z1473,Z1473⟩,⟨Z2328,(R (R Z6398 u64 64) u128 128),Z2328,Z2328⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z675 u46 46),Z4689,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1813,Z5563,Z1813,Z1813⟩,⟨Z2639,(R (R (R Z7127 u64 64) u92 92) u128 128),Z2639,Z2639⟩,Z3454⟩,⟨⟨(R u4 Z984 4),(R Z4840 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1968,Z5721,Z1968,Z1968⟩,⟨(R u117 Z2750 117),(R (R Z7753 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1059 117),(R Z4871 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2010,Z5744,Z2010,Z2010⟩,⟨(R u117 Z2786 117),(R (R Z7842 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z230,(R Z4007 u78 78),Z230,Z230⟩,⟨(R Z1203 u32 32),Z5166,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2189,Z5847,Z2189,Z2189⟩,(R u57 Z2948 57)⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4549,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u90 Z1544 90),Z5298,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u47 Z2409 47),Z6736,(R u47 Z2409 47),(R u47 Z2409 47)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u79 Z791 79),Z4724,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u68 Z1857 68),Z5583,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2679,(R (R (R Z7352 u64 64) u92 92) u128 128),Z2679,Z2679⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3828,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1101,(R Z4888 u78 78),Z1101,Z1101⟩,⟨Z2044,Z5797,Z2044,Z2044⟩,(R u117 Z2833 117)⟩,⟨⟨(R u79 Z316 79),Z4177,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R (R Z1256 u26 26) u27 27),Z5188,(R (R Z1256 u26 26) u27 27),(R (R Z1256 u26 26) u27 27)⟩,⟨(R Z2240 u111 111),Z5864,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z574 68),Z4613,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1706,Z5523,Z1706,Z1706⟩,⟨Z2498,(R (R (R Z6855 u64 64) u95 95) u128 128),Z2498,Z2498⟩,Z3353⟩,⟨⟨(R Z888 u26 26),(R Z4763 u78 78),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u117 Z1900 117),Z5678,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2710,(R (R (R Z7538 u64 64) u95 95) u128 128),Z2710,Z2710⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3868,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1128,Z5062,Z1128,Z1128⟩,⟨Z2068,Z5813,Z2068,Z2068⟩,(R Z2883 u64 64)⟩,⟨⟨(R u68 Z361 68),Z4402,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5249,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2275,Z6110,Z2275,Z2275⟩,(R Z3074 u64 64)⟩,⟨⟨Z645,Z4662,Z645,Z645⟩,⟨Z1771,Z5551,Z1771,Z1771⟩,⟨Z2583,(R (R (R Z7008 u64 64) u95 95) u128 128),Z2583,Z2583⟩,Z3417⟩,⟨⟨(R u91 Z952 91),(R Z4814 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1948 u46 46),Z5700,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2736 53),(R (R Z7681 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3938,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1165,Z5136,Z1165,Z1165⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5829,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z415 65),Z4497,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1498 u89 89),Z5281,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R Z2345 u111 111),(R (R Z6491 u64 64) u128 128),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u79 Z732 79),Z4693,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1817,Z5567,Z1817,Z1817⟩,⟨Z2649,(R (R Z7151 u64 64) u128 128),Z2649,Z2649⟩,Z3469⟩,⟨⟨(R u4 Z990 4),(R Z4845 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1973,Z5725,Z1973,Z1973⟩,⟨(R u53 Z2754 53),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3787,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R Z4875 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2024 u111 111),Z5748,(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z2805⟩,⟨⟨Z250,(R Z4023 u78 78),Z250,Z250⟩,⟨(R u96 Z1213 96),Z5171,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2198,Z5852,Z2198,Z2198⟩,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R u91 Z535 91),Z4594,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),Z5302,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128)⟩,⟨(R u47 Z2418 47),Z6781,(R u47 Z2418 47),(R u47 Z2418 47)⟩,(R (R (R Z3261 u95 95) u111 111) u128 128)⟩,⟨⟨(R u96 Z804 96),Z4728,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1863 68),Z5654,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2684,(R (R Z7422 u64 64) u128 128),Z2684,Z2684⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3833,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,(R Z4892 u78 78),Z1108,Z1108⟩,⟨Z2055,Z5801,Z2055,Z2055⟩,(R u117 Z2843 117)⟩,⟨⟨Z330,Z4233,Z330,Z330⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u92 92),Z5192,(R (R u90 (R Z1336 u89 89) 90) u92 92),(R (R u90 (R Z1336 u89 89) 90) u92 92)⟩,⟨(R u42 Z2244 42),Z5868,(R u42 Z2244 42),(R u42 Z2244 42)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u68 Z587 68),Z4617,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u42 Z1723 42),Z5528,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z6873 u64 64) u128 128),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3368⟩,⟨⟨(R u90 Z901 90),(R Z4767 u78 78),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u117 Z1909 117),Z5684,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2716,(R (R Z7577 u64 64) u128 128),Z2716,Z2716⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3876,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1135,Z5070,Z1135,Z1135⟩,⟨Z2073,Z5817,Z2073,Z2073⟩,(R Z2906 u128 128)⟩,⟨⟨(R u68 Z371 68),Z4406,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1450,Z5255,Z1450,Z1450⟩,⟨(R Z2290 u106 106),Z6214,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3092⟩,⟨⟨Z655,Z4668,Z655,Z655⟩,⟨Z1788,Z5555,Z1788,Z1788⟩,⟨Z2607,(R (R Z7030 u64 64) u128 128),Z2607,Z2607⟩,Z3425⟩,⟨⟨(R u91 Z961 91),(R Z4819 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1952,Z5704,Z1952,Z1952⟩,⟨(R u117 Z2741 117),(R (R (R (R Z7704 u64 64) u92 92) u95 95) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3958,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1177 u95 95),Z5144,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2125 121),Z5833,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z428 65),Z4509,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1509,Z5285,Z1509,Z1509⟩,⟨Z2377,(R (R Z6626 u64 64) u128 128),Z2377,Z2377⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),Z4705,(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨(R u4 Z1827 4),Z5571,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2663,(R (R Z7172 u64 64) u128 128),Z2663,Z2663⟩,Z3488⟩,⟨⟨(R u68 Z1008 68),(R Z4850 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1977,Z5729,Z1977,Z1977⟩,⟨(R u53 Z2758 53),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3761,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1032 53),(R Z4855 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u47 Z1986 47),Z5737,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2763 53),(R Z7813 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3977 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1182,Z5158,Z1182,Z1182⟩,⟨(R u42 Z2151 42),Z5838,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z461 u26 26),Z4537,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u96 Z1528 96),Z5290,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6682,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,(R Z3206 u128 128)⟩,⟨⟨Z771,Z4711,Z771,Z771⟩,⟨(R u4 Z1836 4),Z5576,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2671,(R (R Z7282 u64 64) u128 128),Z2671,Z2671⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3805,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1082,(R Z4880 u78 78),Z1082,Z1082⟩,⟨Z2030,Z5789,Z2030,Z2030⟩,(R u53 Z2810 53)⟩,⟨⟨(R Z280 u78 78),(R Z4045 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 Z1223 96),Z5178,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2225,Z5857,Z2225,Z2225⟩,(R u121 (R u90 Z2979 90) 121)⟩,⟨⟨(R u4 Z555 4),Z4601,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1659,Z5307,Z1659,Z1659⟩,⟨(R u47 Z2461 47),(R (R Z6828 u64 64) u128 128),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3325⟩,⟨⟨(R u65 Z840 65),(R Z4754 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1879 53),Z5662,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2698,(R (R Z7467 u64 64) u128 128),Z2698,Z2698⟩,Z3582⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3858,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1116,(R Z4897 u78 78),Z1116,Z1116⟩,⟨Z2060,Z5806,Z2060,Z2060⟩,(R u117 Z2848 117)⟩,⟨⟨(R u4 Z341 4),Z4378,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R (R u91 (R Z1388 u89 89) 91) u92 92) u95 95),Z5229,(R (R (R u91 (R Z1388 u89 89) 91) u92 92) u95 95),(R (R (R u91 (R Z1388 u89 89) 91) u92 92) u95 95)⟩,⟨Z2252,Z5958,Z2252,Z2252⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z621 u15 15),Z4633,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1750,Z5534,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6916 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3384⟩,⟨⟨Z917,(R Z4777 u78 78),Z917,Z917⟩,⟨Z1924,Z5693,Z1924,Z1924⟩,⟨(R u53 Z2724 53),(R (R Z7651 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3881,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1152,Z5110,Z1152,Z1152⟩,⟨Z2080,Z5822,Z2080,Z2080⟩,(R Z2911 u128 128)⟩,⟨⟨(R u68 Z379 68),Z4469,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1469,Z5265,Z1469,Z1469⟩,⟨Z2295,Z6322,Z2295,Z2295⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z664,Z4681,Z664,Z664⟩,⟨Z1803,Z5560,Z1803,Z1803⟩,⟨Z2623,(R Z7071 u92 92),Z2623,Z2623⟩,Z3446⟩,⟨⟨(R u4 Z978 4),(R Z4824 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1964,Z5718,Z1964,Z1964⟩,⟨(R u117 Z2747 117),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1053 117),(R Z4868 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u47 Z1995 47),Z5741,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2783 117),(R (R Z7832 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3995 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1189,Z5163,Z1189,Z1189⟩,⟨(R u42 Z2160 42),Z5843,(R u42 Z2160 42),(R u42 Z2160 42)⟩,(R u121 (R Z2945 u89 89) 121)⟩,⟨⟨(R Z515 u15 15),Z4545,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 (R u90 Z1537 90) 96),Z5295,(R u96 (R u90 Z1537 90) 96),(R u96 (R u90 Z1537 90) 96)⟩,⟨(R u47 Z2404 47),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3211⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4719,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1851 68),Z5580,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2675,Z7295,Z2675,Z2675⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3823,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1098,(R Z4885 u78 78),Z1098,Z1098⟩,⟨Z2039,Z5794,Z2039,Z2039⟩,(R u53 Z2820 53)⟩,⟨⟨(R Z303 u15 15),Z4165,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1231,Z5182,Z1231,Z1231⟩,⟨(R Z2237 u111 111),Z5861,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z563 4),Z4609,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1694 65),Z5311,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2491,(R Z6849 u95 95),Z2491,Z2491⟩,Z3341⟩,⟨⟨Z864,(R Z4760 u78 78),Z864,Z864⟩,⟨(R u53 Z1887 53),Z5675,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2705,(R (R Z7488 u64 64) u128 128),Z2705,Z2705⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3862,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1125,(R Z4901 u78 78),Z1125,Z1125⟩,⟨Z2065,Z5810,Z2065,Z2065⟩,Z2878⟩,⟨⟨(R u4 Z351 4),Z4390,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u95 95),Z5233,(R (R u91 (R Z1393 u89 89) 91) u95 95),(R (R u91 (R Z1393 u89 89) 91) u95 95)⟩,⟨Z2267,Z6074,Z2267,Z2267⟩,Z3060⟩,⟨⟨(R u79 Z640 79),Z4648,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1763 u106 106),Z5539,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2576,(R (R Z6981 u64 64) u128 128),Z2576,Z2576⟩,Z3412⟩,⟨⟨(R u91 Z945 91),(R Z4781 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1945 u46 46),Z5697,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2731 53),(R (R Z7666 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3885,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1158,Z5129,Z1158,Z1158⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5826,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u1 Z395 1),Z4481,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1495 u89 89) u95 95),Z5278,(R (R Z1495 u89 89) u95 95),(R (R Z1495 u89 89) u95 95)⟩,⟨Z2330,Z6422,Z2330,Z2330⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z676 u46 46),Z4690,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1814,Z5564,Z1814,Z1814⟩,⟨Z2645,(R (R Z7136 u64 64) u128 128),Z2645,Z2645⟩,Z3455⟩,⟨⟨(R u4 Z986 4),(R Z4841 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1970,Z5722,Z1970,Z1970⟩,⟨(R u117 Z2751 117),(R (R Z7758 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3783,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1062 117),(R Z4872 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2013,Z5745,Z2013,Z2013⟩,⟨(R u117 Z2787 117),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z243,(R Z4013 u78 78),Z243,Z243⟩,⟨(R Z1208 u32 32),Z5168,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2191,Z5849,Z2191,Z2191⟩,(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R u91 Z529 91),Z4550,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1568,Z5299,Z1568,Z1568⟩,⟨(R u47 Z2412 47),(R (R Z6747 u64 64) u128 128),(R u47 Z2412 47),(R u47 Z2412 47)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4725,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u68 Z1859 68),Z5584,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2680,(R (R Z7361 u64 64) u128 128),Z2680,Z2680⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3829,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1102,(R Z4889 u78 78),Z1102,Z1102⟩,⟨Z2046,Z5798,Z2046,Z2046⟩,(R u117 Z2834 117)⟩,⟨⟨(R u79 Z321 79),Z4185,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u90 Z1332 90),Z5189,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R Z2241 u111 111),Z5865,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z577 68),Z4614,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1712,Z5524,Z1712,Z1712⟩,⟨(R (R Z2501 u111 111) u128 128),Z6858,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3355⟩,⟨⟨(R u90 Z895 90),(R Z4764 u78 78),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u117 Z1903 117),Z5679,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2713,Z7541,Z2713,Z2713⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3873,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1129,Z5064,Z1129,Z1129⟩,⟨Z2070,Z5814,Z2070,Z2070⟩,Z2895⟩,⟨⟨(R u68 Z365 68),Z4403,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5252,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2285,Z6130,Z2285,Z2285⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z650 u78 78),Z4663,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1773,Z5552,Z1773,Z1773⟩,⟨Z2585,(R (R Z7015 u64 64) u128 128),Z2585,Z2585⟩,Z3418⟩,⟨⟨(R u91 Z954 91),(R Z4815 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1949 u46 46),Z5701,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2737 117),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3939,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1167,Z5137,Z1167,Z1167⟩,⟨(R u57 Z2095 57),Z5830,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z418 65),Z4501,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1499 u89 89) u95 95),Z5282,(R (R Z1499 u89 89) u95 95),(R (R Z1499 u89 89) u95 95)⟩,⟨Z2346,(R (R Z6492 u64 64) u128 128),Z2346,Z2346⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u79 Z733 79),Z4697,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1818,Z5568,Z1818,Z1818⟩,⟨Z2658,(R (R Z7162 u64 64) u128 128),Z2658,Z2658⟩,Z3470⟩,⟨⟨(R u68 Z999 68),(R Z4846 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1974,Z5726,Z1974,Z1974⟩,⟨(R u53 Z2755 53),(R (R Z7768 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3789,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),(R Z4876 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2025 u111 111),Z5749,(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z2806⟩,⟨⟨(R Z275 u78 78),(R Z4025 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 Z1216 96),Z5172,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u47 Z2207 47),Z5853,(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4595,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),Z5303,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128)⟩,⟨(R u47 (R Z2423 u15 15) 47),(R Z6784 u95 95),(R u47 (R Z2423 u15 15) 47),(R u47 (R Z2423 u15 15) 47)⟩,(R (R Z3263 u95 95) u111 111)⟩,⟨⟨Z811,Z4729,Z811,Z811⟩,⟨(R u68 Z1864 68),Z5657,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2693,(R (R Z7433 u64 64) u128 128),Z2693,Z2693⟩,Z3547⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3835,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1110,(R Z4893 u78 78),Z1110,Z1110⟩,⟨Z2056,Z5802,Z2056,Z2056⟩,(R u117 Z2844 117)⟩,⟨⟨Z334,Z4235,Z334,Z334⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u92 92),Z5224,(R (R u90 (R Z1337 u89 89) 90) u92 92),(R (R u90 (R Z1337 u89 89) 90) u92 92)⟩,⟨(R u42 Z2245 42),Z5869,(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u68 Z590 68),Z4618,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u42 Z1726 42),Z5529,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z6877 u64 64) u128 128),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3373⟩,⟨⟨Z903,(R Z4772 u78 78),Z903,Z903⟩,⟨(R u117 Z1911 117),Z5685,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2717,(R (R (R Z7587 u64 64) u92 92) u128 128),Z2717,Z2717⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3877,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1137,Z5104,Z1137,Z1137⟩,⟨Z2076,Z5818,Z2076,Z2076⟩,(R Z2907 u128 128)⟩,⟨⟨(R u68 Z372 68),Z4407,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1453,Z5257,Z1453,Z1453⟩,⟨(R Z2291 u106 106),(R (R Z6290 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R Z3099 u128 128)⟩,⟨⟨Z657,Z4669,Z657,Z657⟩,⟨Z1790,Z5556,Z1790,Z1790⟩,⟨Z2608,(R (R Z7036 u64 64) u128 128),Z2608,Z2608⟩,Z3427⟩,⟨⟨Z966,(R Z4820 u78 78),Z966,Z966⟩,⟨Z1954,Z5705,Z1954,Z1954⟩,⟨(R u117 Z2742 117),(R (R (R Z7711 u64 64) u92 92) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3708⟩⟩,⟨⟨⟨Z199,Z3962,Z199,Z199⟩,⟨Z1178,Z5145,Z1178,Z1178⟩,⟨(R u121 Z2126 121),Z5834,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z431 65),Z4517,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1510,Z5286,Z1510,Z1510⟩,⟨Z2382,(R (R Z6627 u64 64) u128 128),Z2382,Z2382⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),Z4706,(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨(R u4 Z1828 4),Z5572,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2665,(R (R Z7201 u64 64) u128 128),Z2665,Z2665⟩,Z3489⟩,⟨⟨(R u68 Z1012 68),(R Z4851 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1978,Z5730,Z1978,Z1978⟩,⟨(R u53 Z2759 53),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1038 53),(R Z4856 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u47 Z1988 47),Z5738,(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R u117 Z2780 117),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3982 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1183,Z5159,Z1183,Z1183⟩,⟨(R (R u42 Z2157 42) u46 46),Z5839,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4539,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1530 96),Z5291,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6685 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,(R Z3207 u128 128)⟩,⟨⟨Z773,Z4712,Z773,Z773⟩,⟨(R u4 Z1837 4),Z5577,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2672,(R (R Z7286 u64 64) u128 128),Z2672,Z2672⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3806,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,(R Z4881 u78 78),Z1088,Z1088⟩,⟨Z2032,Z5791,Z2032,Z2032⟩,(R u53 Z2817 53)⟩,⟨⟨Z281,(R Z4047 u78 78),Z281,Z281⟩,⟨Z1224,Z5179,Z1224,Z1224⟩,⟨Z2230,Z5858,Z2230,Z2230⟩,(R u121 (R u90 Z2981 90) 121)⟩,⟨⟨(R u4 Z557 4),Z4604,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u1 Z1663 1),Z5308,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u47 Z2463 47),(R (R (R Z6838 u64 64) u92 92) u128 128),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3331⟩,⟨⟨(R u65 Z843 65),(R Z4756 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1881 53),Z5672,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2699,(R (R Z7478 u64 64) u128 128),Z2699,Z2699⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3859,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1118,(R Z4898 u78 78),Z1118,Z1118⟩,⟨Z2061,Z5807,Z2061,Z2061⟩,Z2857⟩,⟨⟨(R u4 Z345 4),Z4386,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95),Z5230,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95)⟩,⟨(R u42 Z2254 42),Z5970,(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u79 Z637 79),Z4637,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1760 u106 106),Z5536,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6945 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3385⟩,⟨⟨(R Z938 u27 27),(R Z4778 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1925,Z5694,Z1925,Z1925⟩,⟨(R u53 Z2725 53),(R Z7653 u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3882,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1153,Z5111,Z1153,Z1153⟩,⟨Z2081,Z5823,Z2081,Z2081⟩,(R u57 Z2914 57)⟩,⟨⟨Z387,Z4477,Z387,Z387⟩,⟨Z1471,Z5266,Z1471,Z1471⟩,⟨(R u47 Z2310 47),Z6342,(R u47 Z2310 47),(R u47 Z2310 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z666,Z4683,Z666,Z666⟩,⟨Z1805,Z5561,Z1805,Z1805⟩,⟨Z2634,(R (R Z7081 u64 64) u128 128),Z2634,Z2634⟩,Z3451⟩,⟨⟨(R u4 Z980 4),(R Z4825 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1965,Z5719,Z1965,Z1965⟩,⟨(R u117 Z2748 117),(R Z7744 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1056 117),(R Z4869 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2007,Z5742,Z2007,Z2007⟩,⟨(R u117 Z2784 117),(R (R Z7836 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z225,(R Z4004 u78 78),Z225,Z225⟩,⟨Z1192,Z5164,Z1192,Z1192⟩,⟨(R (R u42 Z2161 42) u46 46),Z5844,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,Z2946⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4546,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z5296,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨(R u47 Z2406 47),(R (R Z6710 u64 64) u128 128),(R u47 Z2406 47),(R u47 Z2406 47)⟩,(R u47 Z3230 47)⟩,⟨⟨(R Z784 u32 32),Z4721,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1853 68),Z5581,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2677,(R (R Z7306 u64 64) u128 128),Z2677,Z2677⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3826,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1099,(R Z4886 u78 78),Z1099,Z1099⟩,⟨Z2040,Z5795,Z2040,Z2040⟩,(R u53 Z2821 53)⟩,⟨⟨Z304,Z4168,Z304,Z304⟩,⟨(R u57 Z1253 57),Z5186,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2238 u111 111),Z5862,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z564 4),Z4610,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1698 65),Z5312,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2493,(R Z6851 u95 95),Z2493,Z2493⟩,Z3351⟩,⟨⟨(R Z885 u26 26),(R Z4761 u78 78),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u53 Z1888 53),Z5676,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2707,(R (R Z7511 u64 64) u128 128),Z2707,Z2707⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3863,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1126,(R Z4902 u78 78),Z1126,Z1126⟩,⟨Z2066,Z5811,Z2066,Z2066⟩,(R Z2880 u64 64)⟩,⟨⟨(R u4 Z352 4),Z4397,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),Z5234,(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,⟨Z2273,(R (R Z6098 u64 64) u128 128),Z2273,Z2273⟩,Z3072⟩,⟨⟨(R u79 Z641 79),Z4653,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1764 u106 106),Z5540,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2581,(R (R (R Z6991 u64 64) u92 92) u128 128),Z2581,Z2581⟩,Z3413⟩,⟨⟨Z947,(R Z4782 u78 78),Z947,Z947⟩,⟨(R Z1946 u46 46),Z5698,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2732 53),(R (R Z7672 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3886,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1161,Z5132,Z1161,Z1161⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5827,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u1 Z398 1),Z4489,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1496 u89 89) u95 95),Z5279,(R (R Z1496 u89 89) u95 95),(R (R Z1496 u89 89) u95 95)⟩,⟨(R Z2342 u111 111),(R (R Z6446 u64 64) u128 128),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z677 u46 46),Z4691,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1815,Z5565,Z1815,Z1815⟩,⟨Z2646,(R Z7143 u95 95),Z2646,Z2646⟩,Z3456⟩,⟨⟨(R u4 Z987 4),(R Z4842 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1971,Z5723,Z1971,Z1971⟩,⟨(R u117 Z2752 117),(R Z7759 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),(R Z4873 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2016,Z5746,Z2016,Z2016⟩,⟨(R u117 Z2788 117),(R (R Z7848 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z248,(R Z4015 u78 78),Z248,Z248⟩,⟨(R u96 Z1210 96),Z5169,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u47 Z2194 47),Z5850,(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4551,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u96 Z1646 96),Z5300,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u47 Z2413 47),Z6767,(R u47 Z2413 47),(R u47 Z2413 47)⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R u79 Z793 79),Z4726,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u68 Z1860 68),Z5585,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2681,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2681,Z2681⟩,Z3538⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3830,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1103,(R Z4890 u78 78),Z1103,Z1103⟩,⟨Z2052,Z5799,Z2052,Z2052⟩,(R u117 Z2835 117)⟩,⟨⟨(R u79 Z322 79),Z4220,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u90 Z1334 90),Z5190,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2242,Z5866,Z2242,Z2242⟩,(R u121 Z3026 121)⟩,⟨⟨(R u68 Z581 68),Z4615,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u42 Z1717 42),Z5526,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R Z2502 u111 111),(R Z6859 u46 46),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3357⟩,⟨⟨Z897,(R Z4765 u78 78),Z897,Z897⟩,⟨(R u117 Z1905 117),Z5682,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2714,(R (R Z7551 u64 64) u128 128),Z2714,Z2714⟩,Z3599⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3874,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1130,Z5067,Z1130,Z1130⟩,⟨Z2071,Z5815,Z2071,Z2071⟩,Z2901⟩,⟨⟨(R u68 Z366 68),Z4404,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1447,Z5253,Z1447,Z1447⟩,⟨Z2287,(R (R Z6166 u64 64) u128 128),Z2287,Z2287⟩,(R Z3078 u64 64)⟩,⟨⟨Z653,Z4664,Z653,Z653⟩,⟨Z1782,Z5553,Z1782,Z1782⟩,⟨Z2599,(R (R Z7021 u64 64) u128 128),Z2599,Z2599⟩,Z3422⟩,⟨⟨Z956,(R Z4817 u78 78),Z956,Z956⟩,⟨(R Z1950 u46 46),Z5702,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2738 117),(R (R Z7687 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3950,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1174,Z5140,Z1174,Z1174⟩,⟨(R u121 Z2121 121),Z5831,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z422 65),Z4505,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1500,Z5283,Z1500,Z1500⟩,⟨(R Z2347 u111 111),(R (R (R Z6530 u64 64) u92 92) u128 128),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3158⟩,⟨⟨(R u79 Z736 79),Z4699,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u4 Z1822 4),Z5569,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2660,(R (R Z7166 u64 64) u128 128),Z2660,Z2660⟩,Z3471⟩,⟨⟨(R u68 Z1002 68),(R Z4847 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1975,Z5727,Z1975,Z1975⟩,⟨(R u53 Z2756 53),(R (R (R Z7775 u64 64) u95 95) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3791,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1070,(R Z4877 u78 78),Z1070,Z1070⟩,⟨(R Z2027 u111 111),Z5750,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u53 Z2807 53)⟩,⟨⟨(R Z276 u78 78),(R Z4028 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1217 96),Z5174,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2213,Z5854,Z2213,Z2213⟩,(R u121 Z2974 121)⟩,⟨⟨(R u4 Z548 4),Z4596,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5304,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u47 (R Z2425 u15 15) 47),(R (R Z6792 u64 64) u128 128),(R u47 (R Z2425 u15 15) 47),(R u47 (R Z2425 u15 15) 47)⟩,Z3317⟩,⟨⟨(R u1 Z814 1),Z4730,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z5659,Z1871,Z1871⟩,⟨Z2694,(R (R (R Z7443 u64 64) u92 92) u128 128),Z2694,Z2694⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3837,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1113,(R Z4894 u78 78),Z1113,Z1113⟩,⟨Z2057,Z5803,Z2057,Z2057⟩,(R u117 Z2845 117)⟩,⟨⟨(R u4 Z335 4),Z4241,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u92 92),Z5226,(R (R u90 (R Z1338 u89 89) 90) u92 92),(R (R u90 (R Z1338 u89 89) 90) u92 92)⟩,⟨(R u42 Z2246 42),Z5870,(R u42 Z2246 42),(R u42 Z2246 42)⟩,(R u121 Z3036 121)⟩,⟨⟨Z599,Z4619,Z599,Z599⟩,⟨(R u42 Z1729 42),Z5530,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3375⟩,⟨⟨(R u90 Z905 90),(R Z4773 u78 78),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u117 Z1913 117),Z5686,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2718,(R (R Z7596 u64 64) u128 128),Z2718,Z2718⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3878,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1140,Z5106,Z1140,Z1140⟩,⟨Z2077,Z5819,Z2077,Z2077⟩,Z2908⟩,⟨⟨(R u68 Z373 68),Z4408,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1458,Z5259,Z1458,Z1458⟩,⟨(R Z2292 u106 106),Z6298,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z658,Z4671,Z658,Z658⟩,⟨Z1797,Z5557,Z1797,Z1797⟩,⟨Z2610,Z7056,Z2610,Z2610⟩,Z3428⟩,⟨⟨Z970,(R Z4821 u78 78),Z970,Z970⟩,⟨Z1959,Z5706,Z1959,Z1959⟩,⟨(R u117 Z2743 117),(R (R (R Z7722 u64 64) u92 92) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3963,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1179 u95 95),Z5146,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u121 Z2128 121),Z5835,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2931 121)⟩,⟨⟨Z440,Z4519,Z440,Z440⟩,⟨Z1520,Z5287,Z1520,Z1520⟩,⟨Z2388,Z6634,Z2388,Z2388⟩,(R Z3183 u46 46)⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),Z4707,(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨(R u4 Z1831 4),Z5573,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,(R (R Z7237 u64 64) u128 128),Z2666,Z2666⟩,Z3491⟩,⟨⟨(R u68 Z1015 68),(R Z4852 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u47 Z1982 47),Z5731,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2760 53),(R (R Z7802 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28280 ok28280)
