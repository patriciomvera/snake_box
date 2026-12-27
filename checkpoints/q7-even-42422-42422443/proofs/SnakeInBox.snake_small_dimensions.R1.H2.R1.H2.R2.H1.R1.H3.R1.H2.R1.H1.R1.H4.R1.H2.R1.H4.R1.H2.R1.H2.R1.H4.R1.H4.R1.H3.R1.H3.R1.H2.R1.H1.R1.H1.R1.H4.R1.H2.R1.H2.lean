import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s21197 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1135019265344110668) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 138546787434596) (lf 3288670247) (lf 3288670247)) (lf 14698602707) (lf 1139548161054703804)) (node (node (lf 9887797105876965343236) (lf 1144052852743716988) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702701) (lf 1022431475628900388) (lf 11879702701) (lf 11879702701)) (lf 1126021967331868874) (lf 3260721)) (node (node (lf 10256777027746147745798) (lf 954862082686828596) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33539064487963) (lf 17181016076) (lf 33539064487963) (lf 33539064487963)) (lf 811051) (lf 3457387)) (node (node (lf 14966595739) (lf 17046683726) (lf 14966595739) (lf 14966595739)) (node (lf 117661100425350) (lf 17181212708) (lf 117661100425350) (lf 117661100425350)) (lf 2007251) (lf 98964972617780))) (node (node (node (lf 1335443) (lf 139646903238734) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 1022420479036063758) (lf 12550791339) (lf 12550791339)) (lf 1098997070630109332) (lf 17249050849)) (node (node (lf 783705509597364358) (lf 138550008840236) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550824083) (lf 1022421580829409328) (lf 12550824083) (lf 12550824083)) (lf 123710025195735) (lf 3547567)) (node (node (lf 5972893717) (lf 12214632502) (lf 5972893717) (lf 5972893717)) (node (lf 103916399665325) (lf 1153003977911222292) (lf 103916399665325) (lf 103916399665325)) (lf 7315693645) (lf 3441021)) (node (node (lf 855771900466610318) (lf 14630568026) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 981896882577490058) (lf 1153035865627951152) (lf 981896882577490058) (lf 981896882577490058)) (lf 7852433461) (lf 963870384875814966))) (node (node (node (lf 1171591) (lf 1008923973335646294) (lf 1171591) (lf 1171591)) (node (lf 103915728511117) (lf 15234924564) (lf 103915728511117) (lf 103915728511117)) (lf 122609976631447) (lf 3326221)) (node (node (lf 14026940557) (lf 116559910174766) (lf 14026940557) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 1022431477373730878) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 12986944728738332016672) (lf 3375445)) (node (node (lf 1270064574753816586) (lf 1144014369366769718) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 140200551866551) (lf 104463671476246) (lf 140200551866551) (lf 140200551866551)) (lf 7449731119) (lf 94566926106668)) (node (node (lf 15100813465) (lf 112157031956556) (lf 15100813465) (lf 15100813465)) (node (lf 52232238784583) (lf 17181409340) (lf 52232238784583) (lf 52232238784583)) (lf 17114783959) (lf 1144016568994218042))) (node (node (node (lf 83572548485252) (lf 1144034161180262490) (lf 83572548485252) (lf 83572548485252)) (node (lf 91277957943849737030778894) (lf 1022407286104293408) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 14564384921) (lf 3178785)) (node (node (lf 14161207443) (lf 102266661453876) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1022439175700070488) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13134604257418382426180) (lf 3375457)) (node (node (lf 10403094669) (lf 13690847308) (lf 10403094669) (lf 10403094669)) (node (lf 1613893) (lf 103364830920736) (lf 1613893) (lf 1613893)) (lf 2105521) (lf 11678048302)) (node (node (lf 88253503491431971867082756) (lf 9298122900026426048596) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12396644407632502259728) (lf 118761215164496) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1040507) (lf 1089638)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557292929102) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 1022405085738827788) (lf 3825606697) (lf 3825606697)) (lf 14698569875) (lf 14093884496544902398014)) (node (node (lf 11610988683) (lf 98967589650476) (lf 11610988683) (lf 11610988683)) (node (lf 1466419) (lf 140752723410980) (lf 1466419) (lf 1466419)) (lf 9224371956382669815962) (lf 3424567)) (node (node (lf 12282159251) (lf 954862083760619572) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124557991190806554) (lf 6493974567954688507918) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1941731) (lf 3359091)) (node (node (lf 12819112079) (lf 14227898452) (lf 12819112079) (lf 12819112079)) (node (lf 5436416069) (lf 7231979452087373643814) (lf 5436416069) (lf 5436416069)) (lf 2023603) (lf 963869285364187188))) (node (node (node (lf 172037) (lf 981901275925528660) (lf 172037) (lf 172037)) (node (lf 6862972516324592599178) (lf 15234875406) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1761367) (lf 3416479)) (node (node (lf 3288473615) (lf 1144008871808450604) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286613) (lf 15235153968) (lf 33538930286613) (lf 33538930286613)) (lf 140202699612375) (lf 3342663)) (node (node (lf 10268893333) (lf 918834384776822838) (lf 10268893333) (lf 10268893333)) (node (lf 16980091067) (lf 1153012774004375572) (lf 16980091067) (lf 16980091067)) (lf 7315497005) (lf 3383707)) (node (node (lf 999903581619536014) (lf 15033221216) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 12249124497688531386436) (lf 7969885253729721565240) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16980549845) (lf 1135007170716205110))) (node (node (node (lf 335879) (lf 117656804704342) (lf 335879) (lf 335879)) (node (lf 8707709976289488486564) (lf 1022405086409916438) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9076798002144061571222) (lf 3326223)) (node (node (lf 7674638256168252850316) (lf 11677761582) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857884217955877012) (lf 15235317828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123709622460577) (lf 3408215)) (node (node (lf 1794203) (lf 12482887738) (lf 1794203) (lf 1794203)) (node (lf 140200551833775) (lf 122055857782806) (lf 140200551833775) (lf 140200551833775)) (lf 2105583) (lf 963864887317676076)) (node (node (lf 1335331) (lf 1135023662652096590) (lf 1335331) (lf 1335331)) (node (lf 43435743043599) (lf 1153035866567475262) (lf 43435743043599) (lf 43435743043599)) (lf 17249001689) (lf 1105998))) (node (node (node (lf 1812062219) (lf 1135030260460388448) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155279) (lf 1022425977802244128) (lf 105015240155279) (lf 105015240155279)) (lf 15101272217) (lf 3326241)) (node (node (lf 10182836929063844724740) (lf 116560312827956) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515577) (lf 2097403) (lf 1515577) (lf 1515577)) (lf 13208400242012121219142) (lf 3514795)) (node (node (lf 12684894357) (lf 123158993305676) (lf 12684894357) (lf 12684894357)) (node (lf 97926681079912863791333380) (lf 1153035864554209312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 974965) (lf 954858787574546478)) (node (node (lf 810742502000967812) (lf 9298140915524447191126) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15101206673) (lf 122060286967896) (lf 15101206673) (lf 15101206673)) (lf 2089211) (lf 16912539772)))) (node (node (node (node (lf 1597573) (lf 119855827861582) (lf 1597573) (lf 1597573)) (node (lf 3959791659) (lf 1022425976460066828) (lf 3959791659) (lf 3959791659)) (lf 12544308436063486623812) (lf 9445881521099734106302)) (node (node (lf 13758734477) (lf 102266124582956) (lf 13758734477) (lf 13758734477)) (node (lf 12282405043) (lf 1022424878693253158) (lf 12282405043) (lf 12282405043)) (lf 69825498701915) (lf 3309881)) (node (node (lf 7896026202252887867526) (lf 1144013269855141940) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150619963546) (lf 1153030365788028942) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1958091) (lf 3539315)) (node (node (lf 14966546583) (lf 119861129461846) (lf 14966546583) (lf 14966546583)) (node (lf 5302231115) (lf 114360350015526) (lf 5302231115) (lf 5302231115)) (lf 1859763) (lf 1144013270325116980))) (node (node (node (lf 1220741) (lf 116557293076564) (lf 1220741) (lf 1220741)) (node (lf 33538124849165) (lf 1022407285298987028) (lf 33538124849165) (lf 33538124849165)) (lf 48934106488855) (lf 3211529)) (node (node (lf 5435957261) (lf 8265105209906579554348) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337364) (lf 1022431476971077688) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1144037465621479638) (lf 3359055)) (node (node (lf 10805780629) (lf 1144014369366589494) (lf 10805780629) (lf 10805780629)) (node (lf 1135011022429913260) (lf 1153030366190682132) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 16980484301) (lf 3506559)) (node (node (lf 1297089471455625232) (lf 16912449636) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 114912724033677) (lf 122058139484216) (lf 114912724033677) (lf 114912724033677)) (lf 8523800663) (lf 12483354682))) (node (node (node (lf 598041) (lf 1144031962157006934) (lf 598041) (lf 598041)) (node (lf 8707709976289488437388) (lf 1022431474689376278) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1777753) (lf 3277077)) (node (node (lf 3422724115) (lf 95664357359662) (lf 3422724115) (lf 3422724115)) (node (lf 31339772698647) (lf 15235334214) (lf 31339772698647) (lf 31339772698647)) (lf 1153045214564843680) (lf 3227993)) (node (node (lf 12550627475) (lf 123157785346106) (lf 12550627475) (lf 12550627475)) (node (lf 4765294659) (lf 96767358402586) (lf 4765294659) (lf 4765294659)) (lf 17248936113) (lf 94566926303276)) (node (node (lf 12013838499) (lf 1135024762163740750) (lf 12013838499) (lf 12013838499)) (node (lf 100949364644899552838074382) (lf 108864805060676) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2007257) (lf 14362402902))) (node (node (node (lf 11476770955) (lf 9060532324) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 1022439171941974048) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12765696389844703002650) (lf 3227943)) (node (node (lf 12147925139) (lf 12080414772) (lf 12147925139) (lf 12147925139)) (node (lf 1405154423445192728) (lf 6493974566855176880140) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 893027) (lf 3457381)) (node (node (lf 87971266199692) (lf 139651667968076) (lf 87971266199692) (lf 87971266199692)) (node (lf 954875284410613892) (lf 7010510435711887654948) (lf 954875284410613892) (lf 954875284410613892)) (lf 974947) (lf 95666572132398)) (node (node (lf 88858040197222780681601030) (lf 1135024762163855446) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6107603027) (lf 1711436586065756268) (lf 17046757502)))) (node (node (node (node (lf 1597575) (lf 9060515918) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 140752723214348) (lf 11611234467) (lf 11611234467)) (lf 119311307415701) (lf 17249067233)) (node (node (lf 9961593089371192508422) (lf 119858310889516) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550856883) (lf 15235072038) (lf 12550856883) (lf 12550856883)) (lf 52232909938767) (lf 3473723)) (node (node (lf 3825410071) (lf 116560447045686) (lf 3825410071) (lf 3825410071)) (node (lf 33539064504365) (lf 17181032462) (lf 33539064504365) (lf 33539064504365)) (lf 2056395) (lf 3219847)) (node (node (lf 12819030159) (lf 138552827412566) (lf 12819030159) (lf 12819030159)) (node (lf 14698520779) (lf 1153022671488221232) (lf 14698520779) (lf 14698520779)) (lf 8389566549) (lf 12214919222))) (node (node (node (lf 122887) (lf 1144030862645379156) (lf 122887) (lf 122887)) (node (lf 95119232770189) (lf 1022421578950361108) (lf 95119232770189) (lf 95119232770189)) (lf 119311441748119) (lf 3178765)) (node (node (lf 9731956877) (lf 100067235512366) (lf 9731956877) (lf 9731956877)) (node (lf 99517816152213) (lf 1022421581634715708) (lf 99517816152213) (lf 99517816152213)) (lf 53332689952801) (lf 3490127)) (node (node (lf 14563942553) (lf 8265105215404137693238) (lf 14563942553) (lf 14563942553)) (node (lf 69823216705583) (lf 84672461881366) (lf 69823216705583) (lf 69823216705583)) (lf 7449927759) (lf 837764097616855084)) (node (node (lf 1297089471455625232) (lf 139654889193596) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8707800064226900869260) (lf 108864268189756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986667575) (lf 981886982274367546))) (node (node (node (lf 1253511) (lf 119855827959898) (lf 1253511) (lf 1253511)) (node (lf 34637904994319) (lf 1022420479841370138) (lf 34637904994319) (lf 34637904994319)) (lf 12691792317210304249880) (lf 3227927)) (node (node (lf 12013707411) (lf 8265123225404600696878) (lf 12013707411) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 15235416144) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 843875) (lf 3440987)) (node (node (lf 14698373275) (lf 139650460008506) (lf 14698373275) (lf 14698373275)) (node (lf 14161584323) (lf 17181130778) (lf 14161584323) (lf 14161584323)) (lf 1941681) (lf 1144008872412823596)) (node (node (lf 1351717) (lf 1135030259721961550) (lf 1351717) (lf 1351717)) (node (lf 53331750395977) (lf 1153035867104346182) (lf 53331750395977) (lf 53331750395977)) (lf 17248755897) (lf 15033491552))) (node (node (node (lf 13624270987) (lf 139647037456484) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 1022418281489170468) (lf 1450033) (lf 1450033)) (lf 122610245066955) (lf 3408175)) (node (node (lf 14295670933) (lf 918833285265195060) (lf 14295670933) (lf 14295670933)) (node (lf 12416622745) (lf 104463000387596) (lf 12416622745) (lf 12416622745)) (lf 909411) (lf 3424615)) (node (node (lf 103364831641740) (lf 15033172046) (lf 103364831641740) (lf 103364831641740)) (node (lf 98530627489893313900199942) (lf 104464611000356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 811059) (lf 1144009971924451374)) (node (node (lf 100066766635142) (lf 9298167939321234718810) (lf 100066766635142) (lf 100066766635142)) (lf 14430150867) (lf 14020088513050675347516) (lf 963882479503720524))))) (node (node (node (node (node (lf 286731) (lf 1144026464464650316) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 139646433280100) (lf 3825541159) (lf 3825541159)) (lf 14430134467) (lf 2089087)) (node (node (lf 9887797121270329483268) (lf 1144052852273938439) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879702673) (lf 1022435873675477028) (lf 11879702673) (lf 11879702673)) (lf 1126021967331868826) (lf 3309873)) (node (node (lf 10256777044238889312262) (lf 1135006070466002996) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 94905178124558541550665770) (lf 1153002877996924942) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 614443) (lf 3506539)) (node (node (lf 10805764239) (lf 117661971955796) (lf 10805764239) (lf 10805764239)) (node (lf 4899528773) (lf 1153018272770555942) (lf 4899528773) (lf 4899528773)) (lf 2007219) (lf 98965106835508))) (node (node (node (lf 1597603) (lf 139647037456462) (lf 1597603) (lf 1597603)) (node (lf 11745452171) (lf 1022425976594284558) (lf 11745452171) (lf 11745452171)) (lf 9002984002601856041108) (lf 2105569)) (node (node (lf 1187857) (lf 139649520484396) (lf 1187857) (lf 1187857)) (node (lf 6863008549520194945170) (lf 1022425978875985968) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15101321435) (lf 3490115)) (node (node (lf 3825475609) (lf 12214648886) (lf 3825475609) (lf 3825475609)) (node (lf 12685107381) (lf 1153006176934510612) (lf 12685107381) (lf 12685107381)) (lf 7315693613) (lf 3473789)) (node (node (lf 999887088542466190) (lf 138553095848026) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1679437) (lf 122057602613296) (lf 1679437) (lf 1679437)) (lf 2072821) (lf 1008906381015384118))) (node (node (node (lf 1237127) (lf 117656670470230) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 1022439171136667668) (lf 103915460010125) (lf 103915460010125)) (lf 122609976533143) (lf 3162383)) (node (node (lf 11879587985) (lf 117659421818926) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 1022435875420307518) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123710025179345) (lf 3424597)) (node (node (lf 1269907) (lf 1144014369366786102) (lf 1269907) (lf 1269907)) (node (lf 12819325103) (lf 108861718052886) (lf 12819325103) (lf 12819325103)) (lf 2089199) (lf 954857687928700972)) (node (node (lf 15100813457) (lf 1144026463994675276) (lf 15100813457) (lf 15100813457)) (node (lf 44535523106831) (lf 107764890763326) (lf 44535523106831) (lf 44535523106831)) (lf 17114783927) (lf 13691297868))) (node (node (node (lf 1138699) (lf 123154228609120) (lf 1138699) (lf 1138699)) (node (lf 97318524510351) (lf 1022413883174158368) (lf 97318524510351) (lf 97318524510351)) (lf 15101272277) (lf 3211553)) (node (node (lf 7748434236364146507923) (lf 837768491972378676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 140752723837016) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 13134604257418382426148) (lf 3408225)) (node (node (lf 12684845205) (lf 116561923440716) (lf 12684845205) (lf 12684845205)) (node (lf 55530505183301) (lf 104464342564896) (lf 55530505183301) (lf 55530505183301)) (lf 1712305) (lf 95666437734446)) (node (node (lf 99517413499043) (lf 9298140914424935563348) (lf 99517413499043) (lf 99517413499043)) (node (lf 12396644407632368042000) (lf 122059750096976) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1007707) (lf 1106022)))) (node (node (node (node (lf 1138821) (lf 117656670355534) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1022408384273760268) (lf 1400875) (lf 1400875)) (lf 8043744303020015894674) (lf 14093884496544365527102)) (node (node (lf 13758472331) (lf 7527082324569524437036) (lf 13758472331) (lf 13758472331)) (node (lf 3691421747) (lf 1022413883576811558) (lf 3691421747) (lf 3691421747)) (lf 1826911) (lf 3473719)) (node (node (lf 14429642899) (lf 954862083894837300) (lf 14429642899) (lf 14429642899)) (node (lf 105016045559963) (lf 87970459942926) (lf 105016045559963) (lf 105016045559963)) (lf 1941707) (lf 3391859)) (node (node (lf 14966595727) (lf 14227914836) (lf 14966595727) (lf 14966595727)) (node (lf 5973286981) (lf 104464745218086) (lf 5973286981) (lf 5973286981)) (lf 2056419) (lf 981883683739484212))) (node (node (node (lf 303109) (lf 116557158842452) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 140752723230734) (lf 1417261) (lf 1417261)) (lf 52232775721031) (lf 3482023)) (node (node (lf 5435957263) (lf 7896161321232462676012) (lf 5435957263) (lf 5435957263)) (node (lf 31339638464533) (lf 140752723509296) (lf 31339638464533) (lf 31339638464533)) (lf 14967070935) (lf 3375437)) (node (node (lf 10805780631) (lf 8043699250522946633782) (lf 10805780631) (lf 10805780631)) (node (lf 12685058221) (lf 1153022669609173012) (lf 12685058221) (lf 12685058221)) (lf 2072813) (lf 3408255)) (node (node (lf 999903581216882830) (lf 138553498501216) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 12249124497688531386380) (lf 114361557975096) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16980549813) (lf 1144014369836744758))) (node (node (node (lf 204817) (lf 1135024762768031830) (lf 204817) (lf 204817)) (node (lf 8707655931444491223180) (lf 1022408384944848918) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 9076770979996205891734) (lf 3178773)) (node (node (lf 1204243) (lf 11677777966) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 140752723673156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 141302345375905) (lf 3424599)) (node (node (lf 12550627475) (lf 116560715481146) (lf 12550627475) (lf 12550627475)) (node (lf 17114325175) (lf 17181098006) (lf 17114325175) (lf 17114325175)) (lf 1958097) (lf 981879285692973100)) (node (node (lf 2617548835) (lf 1144030862041055310) (lf 2617548835) (lf 2617548835)) (node (lf 52232104501263) (lf 118760007204926) (lf 52232104501263) (lf 52232104501263)) (lf 2023641) (lf 14228168788))) (node (node (node (lf 2885902347) (lf 1144037459580928096) (lf 2885902347) (lf 2885902347)) (node (lf 105015105872015) (lf 1022431475360464928) (lf 105015105872015) (lf 105015105872015)) (lf 1008925627905638552) (lf 3178789)) (node (node (lf 10182981044251920580612) (lf 117659824472116) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772813353) (lf 140752723886174) (lf 31339772813353) (lf 31339772813353)) (lf 13208400242012121219110) (lf 3375461)) (node (node (lf 12684894349) (lf 13691027532) (lf 12684894349) (lf 12684894349)) (node (lf 117111747289283) (lf 118757993938976) (lf 117111747289283) (lf 117111747289283)) (lf 958563) (lf 963865986829303854)) (node (node (lf 98967590576260) (lf 9371927891819419615318) (lf 98967590576260) (lf 98967590576260)) (node (lf 123159329734800) (lf 17181638744) (lf 123159329734800) (lf 123159329734800)) (lf 2056411) (lf 17046683653)))) (node (node (node (node (lf 1138823) (lf 123154228576334) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 1022431474018287628) (lf 3959808043) (lf 3959808043)) (lf 12544308436063486623764) (lf 9408965512754617893054)) (node (node (lf 7527046280383705464964) (lf 112161729380396) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550840499) (lf 1022425978204897318) (lf 12550840499) (lf 12550840499)) (lf 53332690001999) (lf 3359035)) (node (node (lf 1253401) (lf 102266795671606) (lf 1253401) (lf 1253401)) (node (lf 9224218816401005428890) (lf 114358739402766) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1958059) (lf 3252619)) (node (node (lf 12819062927) (lf 123159664394326) (lf 12819062927) (lf 12819062927)) (node (lf 6107537483) (lf 1153035864956862502) (lf 6107537483) (lf 6107537483)) (lf 1728691) (lf 1144013270459334708))) (node (node (node (lf 1351813) (lf 1135023663256404052) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651620) (lf 1022408384810631188) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 52232641372183) (lf 3227913)) (node (node (lf 3288604689) (lf 9371909854331165917228) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025196665124454420) (lf 1022435875017654328) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1843297) (lf 3408207)) (node (node (lf 12416393365) (lf 7896161326730020814902) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 1153035863748902932) (lf 1564735) (lf 1564735)) (lf 16980484269) (lf 3539327)) (node (node (lf 158336117121048) (lf 17046683748) (lf 158336117121048) (lf 158336117121048)) (node (lf 130306155323533) (lf 17181376568) (lf 130306155323533) (lf 130306155323533)) (lf 8523800631) (lf 102263507501114))) (node (node (node (lf 79791760605869320014184452) (lf 1008926172224684122) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1433647) (lf 1022435872735952918) (lf 1433647) (lf 1433647)) (lf 53332287348821) (lf 3293461)) (node (node (lf 1812127763) (lf 7896161322331974303790) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 1022439174492110918) (lf 34638307581975) (lf 34638307581975)) (lf 9445746397715736690848) (lf 3277145)) (node (node (lf 14698111123) (lf 12483067962) (lf 14698111123) (lf 14698111123)) (node (lf 97322144410151951708749891) (lf 101165404979226) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 16040730801) (lf 94567060521004)) (node (node (lf 11476983971) (lf 1144031961552699470) (lf 11476983971) (lf 11476983971)) (node (lf 1712209) (lf 122058944790596) (lf 1712209) (lf 1712209)) (lf 2007225) (lf 14630821978))) (node (node (node (lf 13624254603) (lf 139646433263621) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 140752723378208) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12765696389844702937114) (lf 3260711)) (node (node (lf 14295408787) (lf 12080431156) (lf 14295408787) (lf 14295408787)) (node (lf 101717107974297) (lf 87970325725196) (lf 101717107974297) (lf 101717107974297)) (lf 1007725) (lf 3506533)) (node (node (lf 103364831690900) (lf 14227767374) (lf 103364831690900) (lf 103364831690900)) (node (lf 116561924366468) (lf 1153012775078117412) (lf 116561924366468) (lf 116561924366468)) (lf 974931) (lf 95666572148782)) (node (node (lf 100617059360931) (lf 1135024762163871830) (lf 100617059360931) (lf 100617059360931)) (lf 6107619411) (lf 14020088513050675347516) (lf 112159112151116)))) (node (node (node (node (lf 1204363) (lf 8926314574) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 1022398488803180558) (lf 12550774955) (lf 12550774955)) (lf 134704738771093) (lf 17249067233)) (node (node (lf 9961593105863934074886) (lf 123156845821996) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12282388643) (lf 1022439172344627238) (lf 12282388643) (lf 12282388643)) (lf 69825364451415) (lf 3506491)) (node (node (lf 5972893719) (lf 117659958689846) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860085) (lf 1153043559927758862) (lf 68723570860085) (lf 68723570860085)) (lf 1663147) (lf 3375485)) (node (node (lf 14966513807) (lf 139652339056726) (lf 14966513807) (lf 14966513807)) (node (lf 13758980235) (lf 104465416306736) (lf 13758980235) (lf 13758980235)) (lf 8389566517) (lf 100064484245558))) (node (node (node (lf 188423) (lf 981902375437156438) (lf 188423) (lf 188423)) (node (lf 103915460059277) (lf 1022425976996937748) (lf 103915460059277) (lf 103915460059277)) (lf 122610110881991) (lf 3195149)) (node (node (lf 11879456911) (lf 102266258800686) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447573) (lf 1022431477239513148) (lf 103916265447573) (lf 103916265447573)) (lf 53332287299617) (lf 3244369)) (node (node (lf 14564139161) (lf 963870382661222454) (lf 14564139161) (lf 14564139161)) (node (lf 69823216672815) (lf 6789122477532624715798) (lf 69823216672815) (lf 69823216672815)) (lf 7449927727) (lf 11543814188)) (node (node (lf 1319065) (lf 1008918473160114252) (lf 1319065) (lf 1319065)) (node (lf 1062963875027697804) (lf 114361826410556) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2089207) (lf 102263507681338))) (node (node (node (lf 1187973) (lf 1135026961791287386) (lf 1187973) (lf 1187973)) (node (lf 25841409253391) (lf 1022431474957811738) (lf 25841409253391) (lf 25841409253391)) (lf 123709622509781) (lf 3277079)) (node (node (lf 14161191059) (lf 100067638165556) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 1022439175163199568) (lf 101717107859607) (lf 101717107859607)) (lf 811075) (lf 3473755)) (node (node (lf 10805797013) (lf 7896161328929044070458) (lf 10805797013) (lf 10805797013)) (node (lf 13624729795) (lf 91270202834976) (lf 13624729795) (lf 13624729795)) (lf 17248919761) (lf 810743599364210734)) (node (node (lf 29140078338083) (lf 1144037459110920270) (lf 29140078338083) (lf 29140078338083)) (node (lf 53331750395921) (lf 122059079008326) (lf 53331750395921) (lf 53331750395921)) (lf 1777849) (lf 819205))) (node (node (node (lf 7453250302387237781643) (lf 138547525812326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11215841098488869093392) (lf 1022420480512458788) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 122610245066907) (lf 3457327)) (node (node (lf 7822230218758660702340) (lf 8043699249423435006004) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717040857240) (lf 1153029266142167052) (lf 101717040857240) (lf 101717040857240)) (lf 1007727) (lf 3457383)) (node (node (lf 10805797015) (lf 819278) (lf 10805797015) (lf 10805797015)) (node (lf 117661100425350) (lf 1153025969217847332) (lf 117661100425350) (lf 117661100425350)) (lf 111830139851395718072385586) (lf 837768495663366196)) (node (node (lf 100067236438150) (lf 9371954915616207143002) (lf 100067236438150) (lf 100067236438150)) (lf 14698586323) (lf 1711436585663037500) (lf 112159246549068))))) (node (node (node (node (node (lf 286739) (lf 1144026464598868044) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 1144052852273938534) (lf 3288670245) (lf 3288670245)) (lf 14430134419) (lf 14093884496544902529118)) (node (node (lf 9731940491) (lf 1144052852877934716) (lf 9731940491) (lf 9731940491)) (node (lf 11879686289) (lf 15235055652) (lf 11879686289) (lf 11879686289)) (lf 1126021967331803290) (lf 3424565)) (node (node (lf 12282175639) (lf 1144013269854961716) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550665754) (lf 6124994650483552600078) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 109412288176133264657432618) (lf 3285391)) (node (node (lf 12819112087) (lf 119860995244116) (lf 12819112087) (lf 12819112087)) (node (lf 5436416071) (lf 7010591501604692099110) (lf 5436416071) (lf 5436416071)) (lf 2023651) (lf 954862085975212084))) (node (node (node (lf 7158066364012550996100) (lf 963886877416013908) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 1022431474152505358) (lf 12550758563) (lf 12550758563)) (lf 1098995421161226388) (lf 3227907)) (node (node (lf 1140973581) (lf 8265060173910305767468) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 1022431476434206768) (lf 1482805) (lf 1482805)) (lf 15101321431) (lf 3195205)) (node (node (lf 5972959257) (lf 138550679928886) (lf 5972959257) (lf 5972959257)) (node (lf 139100906021045) (lf 6789122476433113088020) (lf 139100906021045) (lf 139100906021045)) (lf 8389501005) (lf 3506557)) (node (node (lf 999903581619568790) (lf 139652607492186) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 42336231399437) (lf 17181311024) (lf 42336231399437) (lf 42336231399437)) (lf 2007253) (lf 100064484425782))) (node (node (node (lf 1368199) (lf 117656804687958) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 140752723279892) (lf 130303739076749) (lf 130303739076749)) (lf 9076798002144061571270) (lf 3211535)) (node (node (lf 14027071633) (lf 119858445107246) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759956) (lf 1022439173955239998) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 123710025113761) (lf 3473749)) (node (node (lf 1269899) (lf 9372080996614564446262) (lf 1269899) (lf 1269899)) (node (lf 17114325179) (lf 114359276273686) (lf 17114325179) (lf 17114325179)) (lf 1958063) (lf 954857688062918700)) (node (node (lf 15100813465) (lf 963886874261880910) (lf 15100813465) (lf 15100813465)) (node (lf 61029271347279) (lf 108864402407486) (lf 61029271347279) (lf 61029271347279)) (lf 16577650871) (lf 13691314252))) (node (node (node (lf 1006739467) (lf 123154362826848) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 1022420480244023328) (lf 105015240155303) (lf 105015240155303)) (lf 123709622493337) (lf 3244321)) (node (node (lf 1220629) (lf 112162266251316) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 15235530846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 13134568224772871192612) (lf 3440993)) (node (node (lf 12684845197) (lf 117661435084876) (lf 12684845197) (lf 12684845197)) (node (lf 55531042086981) (lf 107762877497376) (lf 55531042086981) (lf 55531042086981)) (lf 17248690353) (lf 95666571952174)) (node (node (lf 94569074278532) (lf 1135023662652244052) (lf 94569074278532) (lf 94569074278532)) (node (lf 15101206733) (lf 17181573200) (lf 15101206733) (lf 15101206733)) (lf 1007675) (lf 16912449541)))) (node (node (node (node (lf 1204357) (lf 117656804573262) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 1022413881831981068) (lf 3154485291) (lf 3154485291)) (lf 1744981) (lf 115457101795695841518534718)) (node (node (lf 11611021453) (lf 810742496161595436) (lf 11611021453) (lf 11611021453)) (node (lf 3959857203) (lf 1022420480646676518) (lf 3959857203) (lf 3959857203)) (lf 53332690034775) (lf 3227961)) (node (node (lf 118209782145171) (lf 9371900851529957670964) (lf 118209782145171) (lf 118209782145171)) (node (lf 9224227824150620029098) (lf 104463134605326) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1941675) (lf 3424627)) (node (node (lf 14966841505) (lf 138552693194836) (lf 14966841505) (lf 14966841505)) (node (lf 5973352521) (lf 1153025969352065062) (lf 5973352521) (lf 5973352521)) (lf 2056371) (lf 98964972798004))) (node (node (node (lf 565253) (lf 116557293060180) (lf 565253) (lf 565253)) (node (lf 26941055082509) (lf 1022401787740766228) (lf 26941055082509) (lf 26941055082509)) (lf 65427317923927) (lf 3514795)) (node (node (lf 2214731789) (lf 954857685848326188) (lf 2214731789) (lf 2214731789)) (node (lf 33538661720085) (lf 1022420481854636088) (lf 33538661720085) (lf 33538661720085)) (lf 17114587355) (lf 3457357)) (node (node (lf 12416393367) (lf 8265060179407863906358) (lf 12416393367) (lf 12416393367)) (node (lf 16980091061) (lf 103364025614356) (lf 16980091061) (lf 16980091061)) (lf 1941709) (lf 3441023)) (node (node (lf 1318945) (lf 139653010145376) (lf 1318945) (lf 1318945)) (node (lf 12249124496039062568972) (lf 1153035866164822072) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16443416757) (lf 1144014369970962486))) (node (node (node (lf 335889) (lf 1135024762902249558) (lf 335889) (lf 335889)) (node (lf 8707709976289488486540) (lf 1022420479572934678) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 9076798002144061472918) (lf 3195157)) (node (node (lf 1543675923) (lf 138550143057966) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1022431477910601798) (lf 1499191) (lf 1499191)) (lf 1153045214564909264) (lf 3473751)) (node (node (lf 12550627467) (lf 117660227125306) (lf 12550627467) (lf 12550627467)) (node (lf 17114325167) (lf 1153043560464629782) (lf 17114325167) (lf 17114325167)) (lf 1958065) (lf 981879285827190828)) (node (node (lf 11208532131) (lf 981902372551442510) (lf 11208532131) (lf 11208532131)) (node (lf 100949364644900102929465414) (lf 122058542137406) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2023609) (lf 14228185172))) (node (node (node (lf 9597722763) (lf 1144037459110920199) (lf 9597722763) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 1022435873407041568) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1794139) (lf 3195173)) (node (node (lf 10182981059645284720644) (lf 119858847760436) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339772813337) (lf 5903597691702104670220) (lf 31339772813337) (lf 31339772813337)) (lf 108203214782563297027211302) (lf 3391845)) (node (node (lf 12684796045) (lf 13691043916) (lf 12684796045) (lf 12684796045)) (node (lf 112163408068740) (lf 122056528871456) (lf 112163408068740) (lf 112163408068740)) (lf 958547) (lf 981880385204600878)) (node (node (lf 1368103) (lf 9298167937122211463254) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 1153043564893814872) (lf 1728595) (lf 1728595)) (lf 2056379) (lf 17046741118)))) (node (node (node (node (lf 1204359) (lf 123154362794062) (lf 1204359) (lf 1204359)) (node (lf 3959775267) (lf 15234859020) (lf 3959775267) (lf 3959775267)) (lf 12544308434414017740820) (lf 17249067261)) (node (node (lf 1171471) (lf 11543363628) (lf 1171471) (lf 1171471)) (node (lf 12148170915) (lf 1022431475763118118) (lf 12148170915) (lf 12148170915)) (lf 69825498701911) (lf 3391803)) (node (node (lf 1677910037) (lf 112162400469046) (lf 1677910037) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 1153035863346249742) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1859787) (lf 3449251)) (node (node (lf 14966546575) (lf 14362116182) (lf 14966546575) (lf 14966546575)) (node (lf 6107553867) (lf 122056931524646) (lf 6107553867) (lf 6107553867)) (lf 9224480056518695862450) (lf 837769595174993974))) (node (node (node (lf 1613957) (lf 1135023663390621780) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651596) (lf 1022418280415428628) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 103367511432038939215151174) (lf 3260681)) (node (node (lf 5436088337) (lf 1144008871808647212) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025198314593222676) (lf 15235219512) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 53332690018385) (lf 3440975)) (node (node (lf 14563877013) (lf 9298113876334496874550) (lf 14563877013) (lf 14563877013)) (node (lf 34638576148527) (lf 122055723565076) (lf 34638576148527) (lf 34638576148527)) (lf 15906480301) (lf 783720902088310828)) (node (node (lf 158336117121040) (lf 16912449638) (lf 158336117121040) (lf 158336117121040)) (node (lf 1062963875027697860) (lf 107764756545596) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 7986798679) (lf 954865384510095418))) (node (node (node (lf 1106053) (lf 119855693725786) (lf 1106053) (lf 1106053)) (node (lf 34637904994343) (lf 15234940950) (lf 34637904994343) (lf 34637904994343)) (lf 12691760790363645214744) (lf 3162391)) (node (node (lf 10134659219) (lf 9298113871936450363438) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 140752723689542) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1153045214162190496) (lf 3359067)) (node (node (lf 12550627467) (lf 12483084346) (lf 12550627467) (lf 12550627467)) (node (lf 13356277955) (lf 108861986488346) (lf 13356277955) (lf 13356277955)) (lf 2105581) (lf 1144008872278605868)) (node (node (lf 12013854883) (lf 1008926169741606990) (lf 12013854883) (lf 12013854883)) (node (lf 53331750412365) (lf 17181474884) (lf 53331750412365) (lf 53331750412365)) (lf 2105561) (lf 14630838362))) (node (node (node (lf 10403045515) (lf 139646903238756) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 1022408385884373028) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12765696388194831515674) (lf 3440941)) (node (node (lf 12147957909) (lf 138550545711156) (lf 12147957909) (lf 12147957909)) (node (lf 12416639157) (lf 96766418878476) (lf 12416639157) (lf 12416639157)) (lf 893003) (lf 3359079)) (node (node (lf 103364831690892) (lf 14362001486) (lf 103364831690892) (lf 103364831690892)) (node (lf 1630279) (lf 103365099356196) (lf 1630279) (lf 1630279)) (lf 974899) (lf 1135002772669693998)) (node (node (lf 819750800901554310) (lf 9372081014206750490710) (lf 819750800901554310) (lf 819750800901554310)) (lf 6107586627) (lf 1711436586065756220) (lf 112159246368844)))) (node (node (node (node (lf 1335435) (lf 9060532302) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 1022399588314824718) (lf 11611234443) (lf 11611234443)) (lf 1098997070630109380) (lf 2105597)) (node (node (lf 11745239183) (lf 11543543852) (lf 11745239183) (lf 11745239183)) (node (lf 12282388627) (lf 140752723427366) (lf 12282388627) (lf 12282388627)) (lf 69825364451407) (lf 3522875)) (node (node (lf 2214797333) (lf 119858981978166) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860077) (lf 5903633724897170210836) (lf 68723570860077) (lf 68723570860077)) (lf 9224444023323630321834) (lf 3391869)) (node (node (lf 14966841495) (lf 123159932829786) (lf 14966841495) (lf 14966841495)) (node (lf 14698504387) (lf 107763951239216) (lf 14698504387) (lf 14698504387)) (lf 7852564565) (lf 100064618463286))) (node (node (node (lf 319495) (lf 981902375571374166) (lf 319495) (lf 319495)) (node (lf 103915728511141) (lf 1022431474555158548) (lf 103915728511141) (lf 103915728511141)) (lf 122610110881943) (lf 3244301)) (node (node (lf 14026940559) (lf 112161863598126) (lf 14026940559) (lf 14026940559)) (node (lf 101716973625493) (lf 15235252284) (lf 101716973625493) (lf 101716973625493)) (lf 1585320401457315920) (lf 3260753)) (node (node (lf 1269787) (lf 8265123229802647207990) (lf 1269787) (lf 1269787)) (node (lf 105015911309487) (lf 87970996813846) (lf 105015911309487) (lf 105015911309487)) (lf 8523735119) (lf 11543830572)) (node (node (lf 1319057) (lf 112157031776332) (lf 1319057) (lf 1319057)) (node (lf 1062962225558880396) (lf 118759872987196) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2023639) (lf 1135009369605242938))) (node (node (node (lf 1253509) (lf 1135026961925505114) (lf 1253509) (lf 1253509)) (node (lf 34637770743823) (lf 15234973722) (lf 34637770743823) (lf 34637770743823)) (lf 14564384981) (lf 3162395)) (node (node (lf 10403111059) (lf 7822239241346715402292) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 140752723771472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1859779) (lf 3490139)) (node (node (lf 10805797005) (lf 963872581550260282) (lf 10805797005) (lf 10805797005)) (node (lf 14161600707) (lf 96767761055776) (lf 14161600707) (lf 14161600707)) (lf 15906513073) (lf 837765197128482862)) (node (node (lf 55528894308389) (lf 139646433263694) (lf 55528894308389) (lf 55528894308389)) (node (lf 101553310987325458780586000) (lf 17181491270) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1153056760913395896) (lf 1089636))) (node (node (node (lf 1155085) (lf 139646903238758) (lf 1155085) (lf 1155085)) (node (lf 1369121227842846736) (lf 1022421580024102948) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 122610245001371) (lf 3178801)) (node (node (lf 1237015) (lf 8265060178308352278580) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1153035863212032012) (lf 1531963) (lf 1531963)) (lf 909387) (lf 3359083)) (node (node (lf 10805797007) (lf 835662) (lf 10805797007) (lf 10805797007)) (node (lf 13356253318) (lf 107763145932836) (lf 13356253318) (lf 13356253318)) (lf 2023669) (lf 12080685108)) (node (node (lf 819750800901554310) (lf 9372081016405773746266) (lf 819750800901554310) (lf 819750800901554310)) (lf 14295916739) (lf 1153060609606975724) (lf 112159246565452))))) (node (node (node (node (node (lf 548883) (lf 116557158711374) (lf 548883) (lf 548883)) (node (lf 3825541157) (lf 124805710831654) (lf 3825541157) (lf 3825541157)) (lf 14698569923) (lf 14093884496544902529086)) (node (node (lf 95117487743115) (lf 95669054717996) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318457409680) (lf 1022439172210409508) (lf 97318457409680) (lf 97318457409680)) (lf 1126020317460381850) (lf 3359031)) (node (node (lf 14429659287) (lf 7896161325630509187124) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550600218) (lf 84671925010446) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1958125) (lf 3482023)) (node (node (lf 14966595735) (lf 123159530176596) (lf 14966595735) (lf 14966595735)) (node (lf 5973286983) (lf 1153022670817132582) (lf 5973286983) (lf 5973286983)) (lf 2023635) (lf 963869285229969460))) (node (node (node (lf 106501) (lf 963886877550231636) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 1022435872199081998) (lf 12550758539) (lf 12550758539)) (lf 1098997070629994644) (lf 3260675)) (node (node (lf 2214731791) (lf 954857684640317484) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286629) (lf 1022435874480783408) (lf 33538930286629) (lf 33538930286629)) (lf 17114603743) (lf 3342661)) (node (node (lf 5973155865) (lf 139650191573046) (lf 5973155865) (lf 5973155865)) (node (lf 12685107373) (lf 7010510426915794632724) (lf 12685107373) (lf 12685107373)) (lf 8389500973) (lf 3359103)) (node (node (lf 999903581619568782) (lf 15033204832) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 44535388872717) (lf 107764488110136) (lf 44535388872717) (lf 44535388872717)) (lf 2007221) (lf 100064484442166))) (node (node (node (lf 1630343) (lf 117656670486614) (lf 1630343) (lf 1630343)) (node (lf 6936768500368374268044) (lf 1022401787874983958) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 8191327264458147414166) (lf 3244303)) (node (node (lf 14027202705) (lf 123156980039726) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 140752723623998) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 141302345441489) (lf 3490133)) (node (node (lf 1532059) (lf 112162668904506) (lf 1532059) (lf 1532059)) (node (lf 12819292335) (lf 1153035863883120662) (lf 12819292335) (lf 12819292335)) (lf 17114718383) (lf 963864887183458348)) (node (node (lf 15100813457) (lf 116555078336590) (lf 15100813457) (lf 15100813457)) (node (lf 52232238784527) (lf 1153030369009254462) (lf 52232238784527) (lf 52232238784527)) (lf 2105591) (lf 1089614))) (node (node (node (lf 1812045835) (lf 123154362843232) (lf 1812045835) (lf 1812045835)) (node (lf 97318524477583) (lf 1022421579755667488) (lf 97318524477583) (lf 97318524477583)) (lf 14564368537) (lf 3277089)) (node (node (lf 46732801122323) (lf 12080234548) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653868811560468630) (lf 2097379) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 107598678076771388835266596) (lf 3490145)) (node (node (lf 10805747853) (lf 119860458373196) (lf 10805747853) (lf 10805747853)) (node (lf 97926090784102505085681668) (lf 114359947362336) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1153052362329948336) (lf 954858787440328750)) (node (node (lf 98967120789636) (lf 1144030862041202772) (lf 98967120789636) (lf 98967120789636)) (node (lf 14027432081) (lf 1153043564356943952) (lf 14027432081) (lf 14027432081)) (lf 2072827) (lf 16912523388)))) (node (node (node (node (lf 1335429) (lf 119855693643854) (lf 1335429) (lf 1335429)) (node (lf 3020251171) (lf 1022420478901846028) (lf 3020251171) (lf 3020251171)) (lf 48933972254741) (lf 9445881521099734106334)) (node (node (lf 13758505101) (lf 100067101294636) (lf 13758505101) (lf 13758505101)) (node (lf 3959873587) (lf 1022421580158320678) (lf 3959873587) (lf 3959873587)) (lf 53332690034767) (lf 3277113)) (node (node (lf 14429905047) (lf 9371954894725486215220) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 108861181181966) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1958115) (lf 3473779)) (node (node (lf 12819062935) (lf 139652204838996) (lf 12819062935) (lf 12819062935)) (node (lf 1663051) (lf 1153030367398641702) (lf 1663051) (lf 1663051)) (lf 1859795) (lf 98965107032116))) (node (node (node (lf 1155205) (lf 116557158858836) (lf 1155205) (lf 1155205)) (node (lf 33538393350157) (lf 1022405086275698708) (lf 33538393350157) (lf 33538393350157)) (lf 52232775720983) (lf 3383707)) (node (node (lf 3288473613) (lf 9371900847131911159852) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593337380) (lf 1022421581366280248) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 17114587351) (lf 3490125)) (node (node (lf 14563877015) (lf 9371864823832450269238) (lf 14563877015) (lf 14563877015)) (node (lf 16980091053) (lf 104463537258516) (lf 16980091053) (lf 16980091053)) (lf 1941677) (lf 3473791)) (node (node (lf 158331889188880) (lf 835684) (lf 158331889188880) (lf 158331889188880)) (node (lf 114912724082829) (lf 8191327247407931654200) (lf 114912724082829) (lf 114912724082829)) (lf 8523800679) (lf 12483338298))) (node (node (node (lf 598033) (lf 1144031962022789206) (lf 598033) (lf 598033)) (node (lf 8707709974640019669132) (lf 1022425977131155478) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 9076798001593970114710) (lf 3227925)) (node (node (lf 1812111379) (lf 139649654702126) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930791) (lf 1022435875957178438) (lf 34638441930791) (lf 34638441930791)) (lf 1153045214564909216) (lf 3211609)) (node (node (lf 14698373275) (lf 119859250413626) (lf 14698373275) (lf 14698373275)) (node (lf 1144019321196298414) (lf 91269800181786) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 17248936145) (lf 94566926286892)) (node (node (lf 11476967587) (lf 117654455763022) (lf 11476967587) (lf 11476967587)) (node (lf 100949364644900102929465358) (lf 17181425726) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2105589) (lf 14362386518))) (node (node (node (lf 10403029131) (lf 1144037459715145824) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 15235022880) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12765696389844703002698) (lf 3260709)) (node (node (lf 10268876947) (lf 123157382692916) (lf 10268876947) (lf 10268876947)) (node (lf 11511025036863824265240) (lf 6493893502061884063756) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 909421) (lf 3424613)) (node (node (lf 846764701211852940) (lf 138552156323916) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 116561454579844) (lf 17181179936) (lf 116561454579844) (lf 116561454579844)) (lf 958515) (lf 95666437914670)) (node (node (lf 56628540203047) (lf 9371954913417183887446) (lf 56628540203047) (lf 56628540203047)) (node (lf 5839167571) (lf 17181687902) (lf 5839167571) (lf 5839167571)) (lf 2072701) (lf 17046683655)))) (node (node (node (node (lf 1335431) (lf 8926298190) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 1022439170599796748) (lf 11745468587) (lf 11745468587)) (lf 119311307530389) (lf 2105599)) (node (node (lf 9961448974183116652550) (lf 116559775957036) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170899) (lf 1022435873809694758) (lf 12148170899) (lf 12148170899)) (lf 69825498701903) (lf 3440955)) (node (node (lf 2214797335) (lf 12214452278) (lf 2214797335) (lf 2214797335)) (node (lf 1548349) (lf 122055320911886) (lf 1548349) (lf 1548349)) (lf 1859755) (lf 3187075)) (node (node (lf 14966841499) (lf 14362132566) (lf 14966841499) (lf 14966841499)) (node (lf 13758980291) (lf 17181229094) (lf 13758980291) (lf 13758980291)) (lf 8389566565) (lf 12214902838))) (node (node (node (lf 1105927) (lf 1144030862511161428) (lf 1105927) (lf 1105927)) (node (lf 90673421238057828838834188) (lf 1022420479438716948) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 103367511432038939215151126) (lf 3293449)) (node (node (lf 5436219409) (lf 98967723868206) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740197) (lf 1022439173552586808) (lf 101716973740197) (lf 101716973740197)) (lf 53332690018337) (lf 3457359)) (node (node (lf 12416458905) (lf 9371900852629469298742) (lf 12416458905) (lf 12416458905)) (node (lf 69823216705591) (lf 17181081620) (lf 69823216705591) (lf 69823216705591)) (lf 8523735143) (lf 810742499852582956)) (node (node (lf 1297089471455625232) (lf 17046683750) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 936861435992506508) (lf 8191237177614407335996) (lf 936861435992506508) (lf 936861435992506508)) (lf 7986798647) (lf 963872583764852794))) (node (node (node (lf 1187975) (lf 119855827943514) (lf 1187975) (lf 1187975)) (node (lf 26941189316623) (lf 1022439171270885398) (lf 26941189316623) (lf 26941189316623)) (lf 12691792317210438467608) (lf 3211543)) (node (node (lf 10403094675) (lf 9371900848231422787630) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 1022435876628267088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 827491) (lf 3391835)) (node (node (lf 14698111115) (lf 138550948364346) (lf 14698111115) (lf 14698111115)) (node (lf 13624713411) (lf 1153035864151556122) (lf 13624713411) (lf 13624713411)) (lf 1941713) (lf 1144008871808172039)) (node (node (lf 8338730055520019054755) (lf 1144034160575987790) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 53331750412361) (lf 114362497499206) (lf 53331750412361) (lf 53331750412361)) (lf 2105529) (lf 15033475168))) (node (node (node (lf 11476787339) (lf 139646433263623) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 1022413883442593828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 104576584825607806998102042) (lf 3457325)) (node (node (lf 14295441557) (lf 139650057355316) (lf 14295441557) (lf 14295441557)) (node (lf 12416639129) (lf 101164465455116) (lf 12416639129) (lf 12416639129)) (lf 892971) (lf 3408231)) (node (node (lf 103364428988556) (lf 14630469710) (lf 103364428988556) (lf 103364428988556)) (node (lf 56630687948871) (lf 1153024869706203172) (lf 56630687948871) (lf 56630687948871)) (lf 811091) (lf 1144009971790233646)) (node (node (lf 95668720124038) (lf 1008926170010091610) (lf 95668720124038) (lf 95668720124038)) (lf 6107586579) (lf 1711436586065690684) (lf 963882479369502796)))) (node (node (node (node (lf 1597579) (lf 138547525812302) (lf 1597579) (lf 1597579)) (node (lf 11745452195) (lf 1022408384407977998) (lf 11745452195) (lf 11745452195)) (lf 972894631594852500) (lf 17249050849)) (node (node (lf 11745222795) (lf 11543560236) (lf 11745222795) (lf 11745222795)) (node (lf 12550824099) (lf 1022420481317765168) (lf 12550824099) (lf 12550824099)) (lf 69825364418639) (lf 3350935)) (node (node (lf 3825410069) (lf 123157516910646) (lf 3825410069) (lf 3825410069)) (node (lf 68723570810925) (lf 6789077440436839301140) (lf 68723570810925) (lf 68723570810925)) (lf 8389501029) (lf 3416479)) (node (node (lf 14966841487) (lf 14630551642) (lf 14966841487) (lf 14966841487)) (node (lf 14698504331) (lf 114361021104176) (lf 14698504331) (lf 14698504331)) (lf 7852564533) (lf 963870384741597238))) (node (node (node (lf 581639) (lf 1008923973201428566) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 1022435872601735188) (lf 97318390243469) (lf 97318390243469)) (lf 119311441649815) (lf 3260685)) (node (node (lf 11879456909) (lf 11677581358) (lf 11879456909) (lf 11879456909)) (node (lf 103915996881045) (lf 1022424880303865918) (lf 103915996881045) (lf 103915996881045)) (lf 1585320401457315872) (lf 3342673)) (node (node (lf 1270046982567772170) (lf 9298167919530025418806) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12819325111) (lf 7969822184643240591382) (lf 12819325111) (lf 12819325111)) (lf 8523735087) (lf 918828890909671468)) (node (node (lf 1843361) (lf 1008918473428697164) (lf 1843361) (lf 1843361)) (node (lf 1062963875027648652) (lf 122058407919676) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2023607) (lf 1144016568860000314))) (node (node (node (lf 1253521) (lf 1144034161046044762) (lf 1253521) (lf 1253521)) (node (lf 34637770711055) (lf 1022439171539320858) (lf 34637770711055) (lf 34637770711055)) (lf 15101272279) (lf 3277083)) (node (node (lf 12013723795) (lf 9371765743541136310324) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 15235481688) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1859747) (lf 3318163)) (node (node (lf 12684894363) (lf 9372080998813587701818) (lf 12684894363) (lf 12684894363)) (node (lf 14161633475) (lf 101165807632416) (lf 14161633475) (lf 14161633475)) (lf 2105553) (lf 11678031918)) (node (node (lf 55528894341157) (lf 963886875201421396) (lf 55528894341157) (lf 55528894341157)) (node (lf 12396576851988690042896) (lf 1153043563685855302) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1024123) (lf 1106020))) (node (node (node (lf 9887652990688889487364) (lf 139647037456486) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1369121227708629008) (lf 1022424878559035428) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 120410684874907) (lf 3211569)) (node (node (lf 10256632912558071889926) (lf 9371864822732938641460) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638710399003) (lf 122055186694156) (lf 34638710399003) (lf 34638710399003)) (lf 909355) (lf 3391851)) (node (node (lf 12819112091) (lf 16912449614) (lf 12819112091) (lf 12819112091)) (node (lf 14362927238) (lf 1153029267752779812) (lf 14362927238) (lf 14362927238)) (lf 2007267) (lf 12080701492)) (node (node (lf 2751782949) (lf 1144037459110953056) (lf 2751782949) (lf 2751782949)) (lf 14295916691) (lf 9445872513900345131196) (lf 1135019265209892940))))))
set_option maxRecDepth 524288 in
private def p21197 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x346610d8d189a3f150c3084d1d895e332a42dc85b1a370fec21246d58daa1ca437084bc9a330c9c1274d1788ba1112378c7070de13456231842289d314dc27446338e2618cc02946698d7e06c434f86689a270f8435dc6bb00a534462cb851f09ae0b1c16281d9062e138c2f98cfd8dde1c543904cf3825a0182132c26503ed1c5e67a88910bb9195638b865498c311a40304891826e33ca385c71f0e1615ea444cc6111220c6c4444c61863a0c7c47046358c6a014a4f7c1b113d733f432c445988b203ac367864d8e32193222cc38b08b1199667c8630837319940dc49db819a04024e9c9db091a123c24889d293b731844ed849913dd275e4f5849313ad273624a84971399343e4d68d0d933a318624d89928c77318431d4d0b88d234261f480609a0f26e419c88cc9a0b33ec4dc49458b5e16dc4a246898e2a1a22681c59f0e1b1c54386857a8da31c4c3684d018cc2190e38b864299ff06c43688cfd8e26199267dc957066e2492366c5b5086a1b342744cf98e3218ea67bc10f05c533d609c8cf38186018239bc31d06361cda678c953063a2272677c0c500c12196046824c90af0ddc40c485590ae2154030486390c6219403046358c6a03ac38286508d771aec31943e3871a049425d845907c61b4435dc7130d7533b6020827699d721d443c806099d304ec0304ce7850233962a2827299c7300c2cc84f50be12ff62f38bfc884f10041ae837a883f107c2c0842699c33294243851d0812101c10e82190049337e0a38c0b864e302a64ac2a1053e3252373c5e5066e1b9a618cc310da931de2f38c768d971c543654cdd8dd21ae266dc0c700c131fe350869c98fb1c1c37d45058a0a31fc34c47278bca0cdc63e46078e4e1a4c2f086070aea0c0a66cc6e3097d335e61b871a99ab0fcc246846e95ab0ddc56a46b18e521ac2641c4d91905334e2d785370c09329628a858f090d1bfe1bb84e886d70dac01246d78dae1bfc6524c9987320fec2434bf98bda2fdc1898bf9053e0a8464c465d8e2e1972668c66718d331a40294bf78bda146c112822717ed333e332868d8e261a32348c6df0d21333608280608e031c042824ccb8a86183a664c54504dd325e2f68593053e0a8464b84888e3b17b42418593062918a6314871c991b178c1c985251919331e110851c998b14d4048824c99871ca436a460b8bc2182a660c53d0c1532fe61886b08dcf16cc304462f8bbe1c9c395862f0c521c6c36b8cbe8c5b18b43734cbf88e611c427a856d0be132f62298436997717b414c833f061d32ae2938cab0c0932e61fe83ff004932de2f683450c2532d62f68159192111362e2810f05cd111e2268587088d32ce29f85e10b660cec3034cb18bc217c433c8caf8bc216bc29b8606995b136427645fb8a4a16642fd4cab8cf217da654c4df03ed329e6038604994b11bc2bb85048dfb18bc37e850489a712942694ca38a0a1c6c39486fc8dbb18b436e4ca18a4a327e24e85e1193a17c438d862f0daa1c9c60e4c9d893a0e5429e85e10ad215b43028c2f08dd326e38f86d699330e7c64bc39d004932561cd8397004930be61786d68df31be43964c9389ba137c0124c91880212ac2444c8f8b62127c30246ad8e0e1ab2646c72b0c521b5c393862f0e3617c42b6846e991717843034c738bda31ca643c5c5021e0b8233ccc6f0e4d18ae26c86950d3218a431586790dee1c041308c8709d932262c9844e990f0f2428246f98e2a1be2642c32706193016602850499070ddc27646cd8df61c1c3664c818a0a1b6c63fc7070e0131f6147830298f70fbc21a4c7988021714255810f089d18162f0860498ef16a42fe4c758daa1ca43554c73828e0c52638c6d518df1ca438d467b8e0e19ea636c0d501f531ae17880530d1e31a6382863498cf0d541be42cb806607340f342c18582160c1654c65823a033c07481b318c71934630c7190cc5317e200848298bb02b40d740d981b603642ca4c5b85260c3262cc29105c1315e018813300c131560e681e498a7169c1624c5189ba0db2627c5ed04361472626c04500c1312e10b853518930e6428e4c47808e0182622c5a70591310e38f86f68cdb1c643364c41808a07340fc4c3f84ca07ee02281fa987b06fc25384ce8bf318bc38d85f8987713c427b857b06061c3438a86968e07017c23541578d5e1414316870282a7054c0ab8024987310042f58489073a0df261bc7290d2530d62f0828f0b660c2460c86069867306c25e4c318e521b82617c6290e5530b61ea839107552fd65fa84889823135c2cf8523182130ae087844898530a4c1644c2788a612f2612c6590e26191a611c5c50b2930862f58399090d307e07c8172983b178429e83950c0a15cc2374c1b97fe1b8260ac59b0a4e0c7c2f943078bc20c1a182c5e1182a18bc38d83050d2a18a439583078c12182c2b484ef0be50c16182856f060d30663958c178e3e1a5260ac5e10d261c9c18285750c11304e14683029823077c2734c0f87aa12f2183c30709ee17ca606c5e10daa1b5c31786290e361cac2f884ef0c09302e10d83109813178429f820d0c0e301e282872b180b1c7c37f4c038bc60fc42374c0186aa16941b74bff8e521c9a5fec5a90c012fee316873097f3121c2c9831297ef121c5fac407081200921c0c35b07012fce2e1861297e3124c1c883770799) (ReplayFast.packedGroup 6 0x1b742374b71824631aa4f6c39318051996013866493b7177c68847298bd6338238fc5df19551b3626c86cc8e33177c67147158bd62fd2279c4f318750f8e05a83e28dff16d437f4713808e30e2388c49d18391c3e19b8c348e1314e45f844eb89b213aa383c5c513d910e62c384388e0b17ac5b846758bca19d2380c03b13b513a626c84e88ddf17a468e4265808a0992376c5e118dd1ba62f18cd489c3135c27040e9805203a20f0c02b03c10da6016836886cf00b41b3407f804e01fa040c0270101020e0138082820300ec08041038076040a07fc03b01fd025e01c8096813300e404c409b8072026a0f8c03d03e103b601480ec81d700a40754379807e0de2304c5e10c111b7e38f86ec8c631ca431846878e521a1a004c705001119ce38286728cdf1c14337463f8e0a18fa340c7050d011af638286bc8c4b1c4c31246718e2619c232cc7130cb1193e389864e86a71ba41a946c78dd21b1a357c6e90d5d1b0e38387008d0b1c5434246bf8e2a1b0a353c7150ddd1a7e34f86a68d531a7c35f46a58d3e1aa2341c6df0d051a8e38c86a48af71c442bd46378e1e15ea318c7090af50d4e351835280a718dc02946278c62014a004c6270011189631280089983178466043038bca0c0a184c5e5061117c62ef85f08bef177c2fb460d8bc21832239c5e308e511de2f1847688df178c23744718bc611c223ac5e308e9138e26b84e289cb135c27244e789ae139a1adc04706b51a4e2f4869299cf17a468f42338a5a08ca213c047084d302e2f68c0a99bf17b466f4ccb842e339a648c5e9199531b60188c6c98cf011c6334c8f8a7a323a62fc5eb1921316e2f58c5e982b17b462d41f7808a07da0fcc04503f107f602281fc86fb011c1be437b808e0dea1bfc04706fd0e0602383808c2317a4308460f8bd2183a309c5e90c252fce2f48bf283cb00cc0f244858bd61212241c5eb09050c562f68314891317ac24444818bd61202243c5eb090d075e26f81d681430104050411180860442049c02f012503ee01880fa83d700cc0f541e78066079a0f4c03303d10db601a836c86e300d41b8436f806a0dba1b9c03506e50c362f6830c861f17b418743118bda0c42189c5ed062518062ef8c148bcf179c30045ff8bce17fa2fec5e70bf932162ef8c84993317ac64c40178066005a694c52f1a5132962f58ca4995301146544c51806a3142600c035180134e603c851c9a6f1654071807a9a67145c11382250b2a10162018405004901ee28b807a88b30484016845880f7145403d8c929a630b7c0ce82e297f705e40b9806f012513ae29b84ea8d732fec35c435b86b60df2696c041008a09c268ac299067e1132642c5e30bc227f21aec35d1887011c2234c2b89be145c0f3824a9403135c26c8a0098270e441ea83ce93e716bc2d889f293db129461549d985ee01824e8c9d9092e12544e849d993b2127c4f64b858b7a169422e85dc86bb16f4223844906ba0df25bdc5a51a292dce63084d4825b04bc09685dc96e316941fd8594964f26d41bb8998802f005c0f346fb8086011417346a18b7e0bdc08282e08d3b084419b87270d3a1a8469645f98bbe17e234ac4d90a7616dc34a46f58b2e1b5e109868b86721a2a34ac1ef09d51a2e29f86078bbe181a16ac031006a0b5221cc5810872177233bc5970a3e17ce2ef85f280ab1f9c2ef8ae900aa34a433b87dd0efa1cec28f85971a461e5c27687af04220c7434586930fda17e439346938b76347a345c28f1a521cec18e82110fba165c28f85df06661a4a33bc0550fba34a439d81df00662e02315c7070ced0b56231841e846700bc01a83e5077d07d61ca8c0280ab1f9c018803315d201540fa82330fba1d7c3d7877d09ae14fc10983391a461e5c2d9828f0fc207bc27586f70df61c7c38386950d161c9c16a831705d20b02276c323068300c401985a7185107d62ef81f504661f743af87ed0f5e1e5c3f084d70a3e16ec66582130a7616dc0f7848b1a3a12b43e787c70fa60ddc1ca86d7188613b2119c03100661df42d38d2a83eb348c3be405584660d04315860300ba0a9417d8055001e07d40188033069e1d7c3d787970fc20ce40f786f48c5718ac3ee46f5970a2c9c1558b708c571e5c3af87e103de015400781f50066346439d81df16e50d0657483410fda16ec665818d1a3d0d0611987e715d20d043f685df0b76347c19987dd0ebe1ebc3cb87e10f8e147c18d82130cea14ec2db81ef0c5517d62ef85f48ceb084c609434195d21fb42dd8d1f006200bc699830b02e108ce3ee85bf0fce0a945748c8504660cc4019873b063e077c5bb42338a3e135c2cd83410fda1cec18f81df0ebe1f8429f820d0b5e2dec27186eb0dde1ca438a86f50cea13ac12a823296f700cc19f8b7a86830d0468f4c858fce147c2df859b0bbe2ba46988d1f0fda1d7c64287af0636084c14683390d2531be1f9849b08e1181e2f98c6f0c0d1ade38386b6990b0a6410d8c849a6b126c3024d33806200bc0bc4d318fce0ccc28f859b0bbe1d7c68c87af0636084c1468693860617e62fc869288b3103c22c4d238b4e348a697c5e504260cd41814d2d8e6632ba68cc02f00663462695c29306460b22694c02f00660a0410b824a9a4f08cc37787150ce9349628985669a4700c4019829105ea0b1a690c1df14f5199602986650105)) (q (ReplayFast.packedGroup 6 0x10c06e8e89828a324a153c2a714f22ab41568a349d0f029c5124e859a3e093a6beca2f024229b2299c5330afe35f2741c1151d03033407f4e7f859e0bba73ec2ad039528fe092811d147d39ee033807e946f062c13b42a79cf628dc1538a309cf70aa41558a7a8c4f39ec3134a13815a02d45094e7b8c9a03b273cc2bd1a3d287e01e8039143d39de03680a095c32b8456b84b715b52b8625d84b915c111660678458957f28e42078abe9ceb23a4478836511c939ce32180969ce3045c0804e6f807e00ec5274e6d8b0a163c26e837d089539ae5378e6995b212ec56f4d1f89be079a571c52106ca347a565cacb081e2b8a733c2850acd399626e836f19c23142063c05b0182031c615443b89ba10ec1bd4add95c62b7425d8a729cbf00c472f4e6381820faa730cad315c210c452b4e5f81ae01bc649435586aa0dba636c12918d933862d48ce09cbb0a7c112830c9cb714d4127455d8aba154c28e41ab808601040d54e598732121238ac1590e2a0c5264bc593192d1c5628d8225044e1c52720c3651c81358e1f8849d1ac5395e0cb83129b670c946d94e558b7e0b82729c5b107e630326cecd9d19a939466af86049c9f0fcc63846ff89b21bfa23dc59308f62fdc18a4c718be231c463746d58daa31ba64bc489073e325a69ac5b11a69393623d8bf8837318cc0dc4dc18b7e3702725c391079932d665a81590a360c526e0c5ed1b81392663f8733191519fe057827b00fe33e433f4e47991613fc1814e458d8618da721c6f10db5390627083a91c7f1abc3794e3d87fa0db216bc0fd05ad38ee63786dd0e4a17da372c6e5097938e614885949c6f08441814e358922334a719c1cd03f935d62c98e1d1aea0c4a718cbff191538be128824d03c608740124e2d87f6362a715c5bf05ea3162714c59b063617ca713c13508d538960a78e23880230826d3c5ed1b4d38862cc85f081c3015403040df81be038470fc5d10b961652352c11101c2037c2ca43bf8d4a19221dbc3bf0a160eda334c0b50cd20f7270ec29f044a0c4a70dc0e905de1a443294e19816a06e270bc65501fd3856286851b07751a7e2ab854b0a390d9e1b3869f0c81001607f800503e1384e1fd8e118292120a644c2911be111362e2810f19121132707c50b0a3609221d9c5ab0bcd0b961d783b30a390b76172858905b920a6403849d1051383602180410351382e63e86369bd702e46f54e09819a03aa703c1d103cd381606780ea8caf195c701c64d01d5380606680eb0c9619543804dff80ca37fa322ccf90c8937560748dd5020137fe04c864519f202026fec5910b0a0b8a2bcc5710af237ee6458df998320c0a6fbc21b1a8e0c9c149829f03ce093a6fac5ad01f237ce0f282c89be316fc16f4d95892236526f7c6470cb204026f6c88911ea228418c89569bd701b40494de9880211224f1c3f307de278a6f3c4ef1915379667e84e08aeb15d41814de380d202621efc1ff07bd078607180248397072c0f04de1847e07926efc5971961377601a802f0771308e2f682991845376e10d83109b9f0a646e74dd987de104a6ebc0e91bab193432b4dd38a7e1832158c6850561365e1458d969ba308846d44dcf867a088418a4dcd87260eb26d8c5bf1b61372e29285f69b9315cc27e846e9b8f0bd46db4dc58e621c946e1c60b0c1213bc2b485f09b830a642ca4db18b4e36c26dfc1df0b3e138a6dec503061136ee18d86749b7314fc3054db78522314a6dac5990be936ce2d585fe9b630bd42ee4daf85220bd41614dad842e09326d5c1df055d36a61918c14861f0c8c1874da7852634cc60a4d8981f236221e8c3950a820f426d2c5f10cf218226d1cd330625368603680249b3f149c2f84d9d8a4a34fa6cdc6f90d2936662d98d689b2f13642db870c861f0a4c1874d958c5e182260ec5411839364e2d680f90845364627885f099a333440d74d8f83de2e3265ec3ef1979363627c86049b1716b407c84209b1316b41624d8785260b126a3c3271a8d36162cc8d1d18e227b26c1c14f17f136061cc8d6c9aff053c6104d7d865e179a6bdc3ef08211aee149859487bf1aec1ef4d798dba1cc43044d778a3e165c2f84d75844e32e26b9c0f9083d35c60f182489ad30fc46b144bf8b3216c42298d69097d35be1ac83709adb14d404883ba981b303423784f509fa17c433c86049ad716843864d638b321c64606846f0e56358a6b4c6e30dc218a45ff8d678be213bc3024d6597fe11bc6b1c4fd0c0911c636e84709ac30fec20e4d5f8cf217ca6aec1d103d1356e36387249ab334741ea8ce399c61c921b5c0f9052a0dac2124d578a42114c2ce83ef06ca10441d486c58d5a1b126aac1c709a91a8e1fc841c86d31a8c1b44d5382660bea6a8cc9b08dd353e2cc8d1c9a9b1adc3844d4b8e161caa6a4c5a319c1351e10d831299b31c6466c4d4586460c4a139c27304ea087c0fc4d4384420c3261ac521186935063958c9b13d934fe63885f29a7b149c2f94719993618a438c4d3b87261ba2618cc31097d347e27084110d8e1bca68ec5250be11c261ea87089a23149466a8c710be1338e31684bc99c314c42fe4cd587e632ae1c9846e98df0e542374c6b8d7e1b62341c39308e5014e029868304fd30ee2928cb0987310042404c3586ca138235ac6b50d9610d260ec20d0d852fd61aa837a97e3) (q (ReplayFast.packedGroup 6 0x6cc02581b49ee7347433c8c8e9b67084c79142d785d20b5a60ac325182a14346d94c39873230e2780c3911e013dc624f8978996b05642558c971969379e2ef870b0e1a1cac3908de69edf31541714dfb867214fc1098dfa9edb1c3436c846e98d7104c635846e9ed714f44bc4f69986e1baa2d5c5ab065a17fa791c54107221bf278bc5450bd614b478b49eb872a3c8a081c9eb02053d9e289824c9ecb14bc1254f6383e60b7a6f3cde70be13d86297824c9e231364788468b863a0844293868a9e673ccc3904f0f85363c3a7afc14918b5185629586150bf9316e2558c5a9ebb00cc01882c89d570d1c7554f5b966e2fac2078bd49eb312740fa45018bc214027abc49b1ad11bb624d8d790dd93d5629f8c8a9ea7053c6e74f51829e3962723c53f1c6338c438d4c4b8c5217d22bdc34718b115e62f5854518951406280857b0e1a31fc3968e468a0314042bc4c4d87ce3132663c545198d3afe0a38ebe9d3b151474e4f4f8892111c201837c99cf02440ba45c38b860d2c6734f4d86563d2278bc3991842329420384091e2e14726eec035005e016c74c8ddc9e9715941dc4f498502085c66249bf8a4a26fa618c48f18623d126ebc0cd022a375a21bc0fd086d0bce14880f505e60b120abc15707513d1e1a28f3a9e8b123c0fa4f438a8e0d343094f41839a092a79fc13301f53c9e0a78f269e7b136429c83950d8533de2e28cf69d8b161414c833f1dea055437d8ec49e77051c1874f398a2a165279bc5bd0b4e0a4c6998d449e6b33bc2ca4f338b32177c798c3ef1e0d37a622f85bd1bd13cbe017803102e13cb6234845f022135161498d449e570d945e14f2986ca0ea2561c1591de92afe55f8ac286230d0c1884f2785263542792c3910d853c8e2a086c28cb707c4339865a9e430c9c6c14f1f839a0b8a78ec1cd03ed3c6e1918d829a0334040d84dd79bae03fa78cc0cf01d1318e63181b09e0f13647834f178446087c0124daf8b4e36ba70ac347190d333619580911c2a331204ec1a7034a02746664dcd9c7e373278ac1490946120a789c4010b293c4629c86fc9e1f0a740124c898a623222786c4a31e17052472c4f099bd605c2783c5b50e193ba614a8ee89c3318cc70c4ee984323ba25f9c50b0a36093a123c033005e091a1a4c54706922fca6e8c3431ba12bde5d583a715ed31262968c489e0b017c1434f03817e024a780c5290d853bfe24184850b26146c189447587e20e4c23a4efd8a0e14441da4efb8d5a0eb25fdc179017e2fea6a1c33d1a852ebe1ab8370975304d407d4b3f975e2cfc2198ba88e3b1c7428d84849df3178c1f8870a9def051c6e74ef585320cfc18a4d5184420d0c18a4d359a6a0fcc24d8d510e553bce29785669ae308646b84ef18a3e165c2714eef89463bb6776815309061214204839f00493bb6203839d09013bae1cc80910a6a0ef2774c1e303ad3b9e1a78ee5828e3b8e1498d469dc314bc10d82489db738746a381e49d57151410b82810a5e09bc16582489d471c6c27f8eda9d3b085c297851c9cb7079c72d4d5f9abe322a74ace2919ae36ea71bc28d063238da742c4d91d45368e2f68da28d9f04843674e7d823a3a5271dc48f1c75386e08f8e1a9a6717b46994e498b6639226bdc5991af5040606981008af313e42bc4c2b8a1230aa632c02918c904ae021812a9ce702ac74e4dff83fe39f2075c11d01d5136e0528dfe86a7136c1a94c89865a0eca05cc0b91d55072e0ff81ca818f142406347018a123a1237fc2f519111bbe29c86fe89d716bc275467d822a1c02274c5af09d117062e086ee84fb02a413e8e730cf9187e30f8d489dbf188463b4e77817239da62ac03318a9392619b8e490e4d33be14b8cee9b5b0a046d64ecb8b763b2a76ec1bd0376018276dcc3706053b6624e847298bb13bc27b8dfa84c702ec05082631a7118ee31d8c5c9daf00641b74ed580320db2769c6810ccd3b462de844e9d9f02f40504cef852a0092095c12b19dd3b362e08ce69d97185c64846bb8bda1aea764c547069a1842627cd47189e3b1e0a68ec58296324a1d4c39107513b0e2c085870bb910e622385bd08721112760c4dd0b1e16141be844498ef14ac63b4e039bc6034c70142758c86195404c800101fd09b613a851304d93afe19f830e9d7b166c7284ebb8e461bc42734d438532350a75cc4dd06dd1c562c9847b0e291c3e109870e9d6f121c0c08480987312ac61c4141828219743254657819a195a704c1151c113ad603280a5010108e611c851c801b00540068eb3826a018274ec0691d3909461f3836c848f091c2868250887f10fc1bd45cd8b9a1652701cc2501fd1b3e22a8e030d9d3abe75780e89d6302c41d3808093df04747564101822e27bc0804e8187f6121a32bc1150cae3a02667c1af199e0bc2757c64d0cc606ba349c6170d253ab60668e949d570d0c73b4ea987f6120a753c00d002a0182752c1d10545004e005801300c13a8e38586f719590ade15b81e69c0b04747024ea180e201cc28e4e9f84be025a74ec3c3013118d601486349ccf14bc73343af81820ebc03980929cff080c73f4e9b87f211742d284229c0304547004e9987d63a5e29683bc84c701dc13180a09d2b06c463180ea9d2701a404b4e858a2e3a12748c2f51a3d3a3e02180451bf91b561f886d49d1b254419b891e9d17) (ReplayFast.packedGroup 6 0x26cc4dc8ef10d4e1c846bd85910afe0b1409a905484ff0824059827ea0ab00cc28b8509049a030403050538a2e142412488f71a43348445143b187620db221fc4dd087d41467638314a09f106475c47339d1e16142c88281048232a439982de810f324c28484dd1c5e021c0304d21863e3482273c7f10fda094417a88f71d220ba415a88a3018e276215ac7210d0a1c8c37885970a3e163c2bf831f03be2a0c27382b501ca103c211898ea09b00d4128c4dd04a22762825cec7062509962c2859109be0b841328dfca077059c0ad807a8e67161428b85910a12092c824828105c61ccc084903aa093145c284824b050232a20a9c4df09ba054a2fec5090afe17f2823c9b706ee2602822c28d0c61410e284857f02d6179a544c1df114528665448aab045a2862820c5850b1e16442c5857f030a05fc69b503f865a23da81ec4dd06f9054e0a98ca4a077066403d5039828a01ea399c5850b22137c0fb8732847b137c11e81e481d700040754b7585520aac5ba4da78b4e3d746d35037823a06ba81ac22702aa3bd2819c0c3050d40be5b78be509722fba68ac33f053234540a3902ea0632dbc5f584bb17c940be6a8822503ed308e1fc8c2297cf18bc669400f828e003c68a82991aa207da158c2b10be52f6e5f18b1707862f6a5eccb1507962f6258dcbe717be0f0c58d502d99a62552602c527180938ee0218047089d308e2d28c228e0b16fc3824b4d885610c45a647cb8f961f340304b2d976a2cb42078bbc93d7178c71d857713d53c1e1f98f06980f135c603502b863a0844814c339204f14fc303473385be063c17144ff89360fcc399847706121cac27f860c9e7315bc2f94c838b6a320a79ac5a70bd614541cf8f34891317ac79c84888a030fbc2d88500a04b16bc3064d6b87e235aa811c4d70a3e328c33b500da01a1c6a6fcc6f1056d181e30390230ade37e2811cc8b0ad2181a810c5210b2e17ca112c29f044a0c52641c53919053dde2d88e50981b0fcc24d85b118193b661ca8ed89af301bc01244739af211ca789c51f1bbd3a8e2f58f1298bb31747bb8ea30be5407e2d3803300620b1a80ec1471a89275e4e989d682af135c0ab501b8a5a0ed280cc31d1145307626b8c1ca01314848048c349b5b14bc6d64db38bca36ca80bc1cf0451379628f8de51aed3fee28f8ffaa02b14b41f283990769403e8078c34a027146c1da50118176099c14347138e2631e2489c3390676244a6bdc3170ced356e1b28d4f1ab635ea807ccfd1a9d40365ff8cb29abf0cec6af4d65998635927f6cf45185e3fb260ec5231839402e29f86790c15402671f8fb09bb3114c6ec4727863a1c9a602c20d1809401e60186dd1b8915d6305860909fe15d2802c21313d5400e69f81f482af0d94290815699230f9426a461b8c36129c64850018b6618327ffc3f106ca10527fec49d1981055e1ea815697a70d945e94f578b623d5a7fdc3f118e13fe661a8cfd0be53fde1f8848f18e13fd60678eaf823a3aba7f9c5b30e4d3fc62a28c488ab3156428e4fef8a5a331a7f6c53d093a18127f5c4630b4a17726abc3d50722355a7f4c61d18ed3e3e6468dc50c121b742b98f8e90cb14bc4324fe7895a3b2a7f2c52b1fc718747e94fe187aa124c6134fdf8e060faa7eec14918413f6e0a48c989a2312646884fd987f63c527ebc4911ad119c633c8d4e88b7116c1fc87068cb30fe422e8448800b196433880049fab019404b4fd38b4617f27e8c035008202ec6744fcf88ba10727e6c3270621373661a83651b993f2e1cc8ddc9f9307bc4db4fc78012197c09f43118442051c1884c958a5a35442c88c95198d3f160a38c1e9ef3180418f81df1ef21c827e1c1471a8d16b619180f90b5a361a7e0c3f3093231ba7dfcef119fa35da7dec36101ca10927dac52d1f6918d606686349f770e4c3614f879146077c47b4ec5863623da663c5ed198d31262f58c489ca712447294de98b623e1a6eec2331bb912862508de89b7f145c7624c358b3a30d215bc5231b7d07460e882b686d7160c1b54fb98a423ec2282c2130a0a34ba7dbc3e5072f0eec1db839706dd3ed61f285669f6705242424fb186ca0ea27d7c7230d5a0ea27d6c05f07d5055e1c8815687530f541d44fab8db23ea67a2897e9f4f330c7a24d2f851e34ba7d2c14903453e8e29782171a520a046968d090acd37560668dd499cf05246734fa185020d3a7cfc149090d11de60b8c9b08ed28de0c68a369e0314f47804e4b87aa392a6dec4911b4911de6de84769e4b14947924f9d89ae14842f2853f04261b0a604c39318113e6e24b8cc09f33065c0b94d419a8218327cbc36108493e4e7c988f49f2b319c2254c7f842e1514140826e8e6731fc399869b0dba0fcc24d860d09fa11da7c9c32b114115f61fc845b088e11242be8c6708453e4622d84ce9f1f12446554f8d89463aa27c5c979092225da607c497181d3e2624f89909f0f14f424f860c8e4f0a3c19b8c5d0be61c9c7bb4f85842e09c27c1c4d91c161a527c0c3e509a11c3e29f870e9eff051404f81a69efb022c1cd83ba825304a40884f7b84360a1a7bbcc5d1abd38c61f884f08e4f1c6c27f8c370e4d379e00a8f768bf317e418144f19bce13c427c8e310be13de634282ae9bbb14b46ee4f7780b203ea7bac04300820682158c2b10e4106d61088e488367)))) (q (q (ReplayFast.packedGroup 6 0x31e07081510a661fb447b88a30632031c4ac41518d2e26e2070c00d0186164426f857f05860b1446781e50a6626e43aa8dac801b021c26f825303fa00341a78251151d003604382530a2e16440a8800d062608f426f81fd1366038453a83231a8e3e1a0a8c7f10fda3b1a006c253010e09443f687f109be021c12981fd1516054418b80c30b0a143c2c8850909ba15fc4d9800d004a055445182610ace17740f28a7503be08b447b8a0b058e030409a8012801b054418b8591001a3f0c130c9b70b6e14ec04389b304a6137c0fe8a071146083430e89b90cee408c391867b18fa098465683c91301003604389b71366137c12981fd1516030c2c2850f0b2214242bf85dd0d2a1bdc36f81551146079415b856714ea23dc11682c71416030400641558b223f0a0a8c5170b22137c26e831302aa05443f887ed00490cf652682d115190b7e28f85971d7635da132c4df03f109567638d5084a30384467410d8a2e1644284831302c20432127c59d04c9031e28b85912095030e2eb85db018616142c78043008e21fc225882315aa2142061c0c70bae16142bf80c30fda1c5a061c0c70bae158c06185db09a904ae28b85911cae0d3a070cfc9124d031e06185d70bb6021c26f81f90a1e163c28484dd0ace3ed41f4836d207a03840958c5716f60954128824f03de031a127c4dd0bae030c2878fb506da163c284856707d2021c26f81f90bb640f4070812b18ae2dec12789e684a313742eb80c30a1e3ed41b6858f0a12159c1f4808709be07e42ed903d01c204ac62b8b7b04a1095654b8a911466103c4c7412b810e010c3d6887f0ef239b40f78851152e292c2188a9281c3175c061850f0a12159c28b8d2d01c21fb468440e189ba175c061850f0b1e14242b383e90a2e34b462b808709be07e413782710b0a16442bf805d025a064c04f81e0818726b406185d70bb6021c26f81f90256143c28b827704de16142c785910afe40f42b18add146e05f4244844501c104ae06185d70bb6021c26f81f90b0a143c2c785170b2215fc095856304e2067c0cc819306ba0952095c5d70bb616142c785910afe2b740c6817f0256095624480e193ae2baa061c9ad01c2175c2ed808709be07e416f82fb067a233c0618add153a09542b18aaa86c7256419a8926867b175c56380e10bb6021c28b834f05be407417d42df8b1e15fc0998420825716142c7818d030a1122070c9ad02560be42eb85db010e137c0fc88cf01862b7454e8fc912821eb43d5893700c20f9c4989009125d030e17c85d70a1e14240618567018a16ac07040c385f2175c2849033018614cc070c7f101c10ad62eb85850afe1c5c16f412b89ba0dbc2eb85db010e137c0fc82fb02662a740958fc904a3093c46b412b8bb6175c26e836f010e031e1278936810f021c29988a30fda1fc426f861d03ca143c28480c70ace04ac4ec80c1143104ae2878509010e187406385671cca14cc45187eb0fde1fb43f889b309be15fc0f282cd0b0a177415a8251025e04ac47b806103be028c1f38a7f14f229844b8836314ee2dc215ac509010e15fc30e85850a66228c4d985ff0b220b846fe833319520cf44ac903f056e3da471b40c79366021c29988a30a461fb43f8857f0c3a14242ff83170b0a031c47b82b500c2276482a42f789be0792128c087018f14242d5408784a20c5c4dc89b30a3e1fb43f880870a1e142417a82f700c2176c2eb88f7056a159c06384e70c02228a15ac279050a0a0c45188cf03be0adc1068d2684a31fb44dc87f11366021c74882f505ee018447b8251050a3482128c08705ea23dc2eb85db0fda1fc474889b913660ba428785170a12159c124825111460ad4300487d93721d6676289588eab1fc401885170b22137c26e8e5f0626256418e88a301e2022401242df8a1e14242eb856684cb147c7fc424f95962912086c24f0eb21d547634087810e099416f85910afe0434163832b02da2abc451410d8fda021c13282df1d1e043443a8dbf066121d62c785170b22142426f84dd049605b4044816503c1043647b89b90bbe26cc2cb87ed136e021c13282df062e3a3c28b850909be137443a824b01220c9c044897112b2054c012828d134a0434810899b1e0e1c8243ac8f713721efe4d988a30eef0adc399c6a70e42180216fc5910afe0b0c4d99053137109960438e8f0a2e1644284857f04ca0b7c16189b313721fb447b82a701aa324c34b8a7b03be228c044824e8d2f23dc3f6850f0a2a16442848ec5063e256462788a285bf21d419385910b0a21d4043824120920b7c199828104ca14542c78733203e22043c8887d0eee1efc698810f0bbe166c6dd828d0902213c34b8f0710bd21d613280871d1e16142c8857f10ea0cc480f82c702c603c40b6807b2022066416f487590ea145c77a8e8f1d8e016c1434875862e3a3c28a858f0a2e15fc19e8dcf1b52058c7638ddd006a22043c88875100610942cd851f1ff220da6bdc5910afe0cc40b482c6955f2aa4542822d142929de103820914ed29f653e8aaf055628e2043c4df1a3e0794043832b0afe0bca043c5850afe35ec2ee856109be079468f80331d1e164419582c501e2021a6bdcd7b00663a3c2c2850f0a12137c2bf81e50baa399c2b3806120ab04b41324d7b9af63bc62c2857f0abe17726bdce8f03b2137c68f856303ca) (q (ReplayFast.packedGroup 6 0x108407b8d8b1a3e142428a83bb09ce285400a856308aa0e8c736842b17ea136c541822d0c76020a273c2050402313453a44db89b608b454244db9cde19941c38ad080f7010c745811100f6066c7604455816602b4506442b824a045c529433d807e00f4549432d8a762b42176c12502462aca175c0b51d0d0b6e1e1866883cf00a40158a3081e300d42c7850909ba15fc75c836d08423df40798c928187082470d401594de005456480c30abe10aa061cac9002a1754176409584d239da00ac01514e62b240df8a2b0082143c01a85850286062c0c18ca50c1e0cf4575401595920b6c22a8ac91d722b2400a842b0b1e15fc2108c6705d60cb401a85150a1213741b683bb02ba163c2c88515030e038c28483bb0272137c26e8f7d1ada05ac0128df509be079c2c28591031a1bec17d82a70efd005656485150b1e030c75b858f0afe108407884c9002a122c765833c802b10342c7857f084203c41ae80350b0a143c04a801502ee05fc0c0814714ae290c3098ac50f62195c19b800c802b137c00a81e702bf0cac0f240158b1e15fc210840d0bb6011400a818d14ae290c55b8a9b05a2195a00ac5910afe0b1c062815f0a2e0c543d880150ac630aa262c1151ba9005600a80450afe35ec1438615001a1d8419c8aa104ae2a3a240c523063a1bd204ac58f0afe025401a85850b22162c0a18d3681e313241ae817b008613741b683a318ce025401a85150b1e121c03d818701e23ad431c86430cba042c0528065030e0254021807b01963b2c00690411faa08f452f8ac5067204fa11ec4971a1903c650883cb142d030e564835d012a00d40788ac9209e319c26e836d06ba13141f2823d0a2a163c24085850896025426f80c302d203e4420883d108a1c040f38789091e1d240ef8a86898b413c633858f0b0a112c28a84c502b6121c258818d0d2511566338a6907860f2c5358a7109ba0db41d1835d14123ad431e864f1d72103422a8a2f02e238240c88a4888ab1b441ae8eb9081a00d48278a6d070e136c52484310236115226dc0f3012a010c81c8c928287050c74442db9592139c16d442b82ce10aa16dcad909ba0db41d184db05b516ae08a863485b70d7450a426585b60992273ca6f09ce2b2229dcadf08622952299c31d0be510561f7841489cf0f4c21585150a2e164426f857f02ba410c0b5816706262af45208c511ada37cc26f81e9150a0ab44718903063a2232215c5150a1213741dd836c818703cc06143b18c8639ca1bdc5971ca50d7626e83b0867b00342c2858f18ce113c4e98335939a3432196cadb07862b4a17bc5971bc908f6730823d085610bc527423d959e10cc52940dd8086037411e42ed8b1e13742bf842106dd0bae1e383cb159909f6322807e820310c4080426f8b0a163c02180470895099e0208da081c31954070425581aa324a063c11905a2031c17886730d1d01d6020807484a313741bd423d89be13740178d7883e3099c6544151819e0542074c2ad01d1055628a8509048205520c9c0a51fa903c60ad80d501e105561da8dea82a3047407440f1808601ea063c20305a207c2061c031207502ee3ee82b70e7500562878517010d0036078800d0666143c28b88cf002a021e020804504ed005605d80c702a20054006808709be030c167823d018e0554078800d0666233c05d80870325030e05d80c702a2021c0aa80f1001a0ccc46780c3155a064e19882810a1e145c26f81f904dd055600683330a2e164463940f1802a003419985170b220cd44ac87f10fda4142063c015001a0ccc06185170b22407c063833512b21fc482840c7919e003419980870a1e145c0638c4104de0a0417b40c7810e137c0fc80c30b2215fc163901f001a0ccc287851704ee010407840bb802a003419980c3010e143c28b859109be15fc299861d02aa256419a80c7203e1fc4467826503ca09bc13b82c70176064a0aac4df0a660034199861d182a07a400a80c3010e055453c82cf04ca29d20c9c5850afe3acc2ee4015810e249a006c087124e003446780150fda078200ac9b304a226e40c98015062e256414786770e3630dc18182110502228a0f0c255008a143c28b834319da09520c9c08704fa143c28b84df032607e41384193802a09f42c880c305d6078447b81930a2e143c69680f189be137404f80f1004909562c8825483c3407c3c841938186021c2c8857f058e145c2878d2d0b1e164426f84dd18820afc138826f013e06640c981e085d709f417585170a1e34b42c887ed04aa256203ac03109be137403a80d700490bae17e82a50a2e143c13e8d2d04a2005406180870a120cc43f68d1f049621d40b68a7d04ca066413842c5842217e213ec00d119d094600a832d018f137c29981e902aa2a1200ac00d002a031c55c415591ee2a244d940c781862ab406385910afe09445268155203e0b1406a81850332324c5328a2100c6048c130c0a7021a025a0aac15511ed09460618aad010e137c168823d83f22a320aac0c3155a031c04384df05d6055454681fd04d630fc6208a21153e29ec153823d14b2397c507822d00ca19fa11ec06904f905560618aad05da0b44526818f030a066452c8a651442029c749810d8c86038633081ae818f010c022833c802b030c28480e1018e005402c80170f260a9c07d8bfd110a0c7c18d810d0f81) (ReplayFast.packedGroup 6 0xd2441080cb106e116c435848f1ebe217a065c06300c2004424583490196038c1be8c7901d62084435848f10bd03ae0758853092e203a071c48b08be038a076c59d15c503ae248849d1025038e2e2810f1e9d032e0318061006a122c1a480cb01c603ac05180ed1042217c249901510d503b601a8495093e203c80a881281d7200c24f87f281d333ac24f881681c7122c1a487f70916028c785883a81bb20ec24f880e8147037424d80a281bb03a442740cb81c6122c1a4806300c2032c06e883b01d3127440540e389160d2403180610196178406e880b1086211c1c883650a4234a43a380e31e221bac6088d230f0d038e105821115861eda06ec48b0692018c03080cb093e205c1b28495102634a43a08033006a348c311878103be2dfa065c031005e213c051885f1042124c43581bf029205c2051c499104102562e285a705223a8a03dc5a705223d72031c48b0692018c411804709160d2403180450082010c1a381a9089a214424981bf10dd01b602280410a36144413b40638082010c2458063068e06a40d5806d101a126c0a4881080db125c24f81bf1081018e02380450086122c2e2844f0b260d1c173404f84ae09ea025c5b71f0500de2908e408017295400580370096059c537404b801600dc025815d14dd012e025803714dd012e2c7859101c6013c005804b002a0d8426f857f027205ac2128063015602a456c84c908d610a45548de114822af404a8a8480c701b4514404f80c628a402780ab0ac62b62031c00b005e163c2c8804100da050c071404f806e018c5368a2f019a40f45348431009d018e005858f0b220574071806d00f6028c513843100c5028e21480a9154e09442188aa280c7018c511407b955202a450d80cd009e289a036c02f09be1374133404f809e005420786ce801728540578aa90ac6002c50a80af014a02c401b8a6b144a2a940f88a9515ae29442c2858f0b22062456082e703160b4c56d8449085e246a005c07b142a02c40578aa5014a289401b8a6b00da028c0f88041027213741be8061159a29442c2850f0b1e145c2c8857f0016028451b8f4302fa2b6c227800d091210cc11e880a80f701b4051801506c2145474c406d942a01b4057803700f6158c531407b89962b9a036ca1501622b62031ce6d04a100de01b80630ac6284a031c037016a012c051801506c2137c0178de100c60bac0aa8a81008201b40f88abb19262a5406580dd01da296c075807b033203a451e8ac10ca60ab43488c651cfe066c55885db15c103b626f8de1150200541b085150a12397c51e8dff04560ed404940eb80c60bac020802f00da324c051858f0b22038c077806081bb02d4031801509be00dc6f08a8105d607c454a8041005e01b464980cb06c2055402580a30cd619bc32880e914a203745608269014103a655d802f00f603a451e40dd80960b4c70b4095855a3752040c5b3051e13fa031c563006d01461a88378809b196c07f403781662aa200acac9002a00dc028845506ba0132028c01501e604740d7866315923ae420680f3002a19347028c51074601447048a1514ba037452a405199f219340758080809b00dc00a80b501662a9201bcac9006e142462885150ac60eea01bcac900c6413c520804d006e059456480631d72103400a8051012a12e45148a5d15ca381421d864b07622b42028c03702ca02fc5648063209e00d42c78591008201b4649825501c50136564835d002a013405a8ad8809b00dc0b28ac906ba018c8278c51074600540268a3d145a03b450d81e70c92190c3548661036201441ee8c67078628ea0f3cac900c6413c7398c67147503b626f8de11592018c827804d14620d7451e803702ca079c00a80350b1e1644020806d03e23f446498a33146a038c01e81ff024610fc51d83851c3101365648eb9081a005401a804d008201b464980cb1cf9013601b816515920d7475c840d002a013410380ed148e2b2403180bf006a0956097806081db033c73e404d802a04745648eb9081a010c02380ed13de2b2462883a3002a293c50e838505b500de05f84df1bc22b241ae8063006a03cc0268fd1006e33a2103c015023a2b2475c840d1d5903b600a82eb15923ae420689ef14a100de0238045006e010c00a82eb023a2b24031904f0afe16441648ad101da2a0455d8a51055a37543c783770f0503b65648eb9081a0e145428a55153207fc2d5404d802a03cc08e8ac900c6413c26f8de103ce3ae420682a701da1944329869104aa013404a84b9150a2ad4572820708762b4401f838518d10256564835d15b10136564835d002a013405a82eb156207c41778a95059e025456042559592018c75c840d01e6005408e84df1bc2413c15380ed0c9a198c0d9410198c603b2079cac900c6413c52040f1984a3a0a041c33d04ca39ba03dc04304a9018e00a8ac9006a163c26e857f06de0db420684211b1603dc1d18d1f00c60d740b0808f1cd203c46238043008200dc022842b05d601ec56b8a83159e289c54b838500560f0c1ef407b87c6296c566810114a1018e26e8ac906da145428483bb0ac62aa450a80151592142426e836d0a2a0eec2b184550b1e0dbc6c58d1f0afe108407983a301ee00d426f84e70106010c03d802500c6020431e868d209a0bb416682f11569020e564803509ba0db42c7857f06de))) (q (ReplayFast.packedGroup 6 0x182065c00f19b502ee007804319e5015600f839b06de0ef2007c0bb01d21f742cb800f0fda3b2c02a80cb0c2e122c29785c1095a1cec3e787d3063a367205dc7af09da02ea02acfe50c2e015205dc0bb0ef903a67f287e681773f9405d87e681973f9400787ed0f86185c07940bb801e1fb47f2861700aa14bc39d87330175016e30b85c2806b167c6d540339f7231d47a2400f801e1f9c019831700b900ce30e805b040e14fc019877d006a0c943d781b51a461e5a019c7dd00b600cc0ef8b7701960ca43d740cb840e01ec2d787e080f70a346fd405b80b6003c3f3805d8a56168c2f3405b801e1f9c197873a806b14ac1d9403186360ce40f3402f8b62099a007c20701961cec065807b031606ac075802f0a4a00c401a81f10f1a20ac18f86010e362ffc00785b11d36210a007ccb30f4a14fc301805d00b6394400780e883e307c418f877c83e3083429f802f0bc219dc811872307221bc40f883a518221e020f8c6770e4618ac017820d0a4a08dc0ef877c81d700bc29280eb03fe1ce40f887ba83ff1cdc36b41f189ae14fc29285e1041a07c434587230ef61bc431586c3063e077c60883a5046d03ae075875b0e6a1ddc3b741439bf21c8a03dc0eb0ebe032c01784ed0a4a14fc03d874f0f76083418e827c80f7062c065802f09da07fc39d859709ae169c292868b04660c5c03d8795028616cc19d8c090f7108ce2cb868b041a14fc2d385e120460e4c0a187b883ff03ac3b38743105612043da40cb806200cc06585a703fe0c8461441ff819614bc0c581ff0f5e00bc29280eb0fba1bd43af41ff8b4e17bc02e805b006200cc01a83171eba0b042c980550bb2108c3e540cb805e1494065820703fe3a543be41ff847a1eba0d5c5970b361e32065c02f01d6032c19c875e819714bc07580cb1a321d72065c53f0676032c3d740dd8b62125472840cb84361e5c68a8ac30f9e06ac3e9402f8316037412387c3005e1d047e580cb054d00be01787dd0a3e3f2c119833b067207fc134423381d60b220ffc21b0f2e1f1c64f8ac30fa500be0ff802f09de147c3c680eb00ba016c119876f102e218c24b860b0e56305c1188d190f7500be0178781193e3f2c3c5402f805e00cc2cd82c504aa1cac31485f3062e2fcc6ee42c5806a00c42d885af108e3a6c417424781ba062c3e18033006a07fc2d385ef005e0b14195824717e63d2c02a42c98ec6327c3b642c58e86032c0a18741054f327c3a541e78426409a06ec18b03ce03742d38031006634ac29382a7028609a2153c527063a0844814820684fb0ce4303427b863a181a134c7b3193e1ee20f3c18b00ba016c3e5877d006200d4300871b17fe3a6c0f34267892a181212ac0eb1eaa322c29e87628317062c3cb80eb04aa348c133871b186e1d7c3d782310ef90956133871b17fe0952133cd770fb9095600781e6847b14bc68c4231867236ea0c5c0eb03161d7a103c0eb0ebd062e0c58cb30e5618a46a78fcb0f8507fe296852f0e7d062e0c585b30b3203ac3af87d30efa0cec1458e308317062c2d385b30b3203ac01880330ebe1ebc19d8f5518521cac18b8c4a83170a3c19b85b30b3238c43e9417d8b32149469f89ec81ff0d940c540f38a5a0152075cd2903fe348c07980ff0e761e5c11e80eb0fce05f42d9872681d71cec0ff80f3005e00d43ee80eb19121f0c10383650462187457d40eb83fe348c3cb80eb0f5e03fc39d8267036908f62ce87dc83ff1df469487dd0e76077c0ff87e7040e14c47f1420781e600cc01a87c306ca18745bf41ff8e760c7c33b87230de202ea0c5c60119fa3042079c0f3031608f43f38255040e07fa12ac2071a46095433b83171a8634a4444425580ba016c00880ff0e362ffc6698d290ea1081e01a80311d36017402d801101fe081c6698847191e206a103cd230e5618a4103423d831603cc691805d00b6004407f8785106634a43a186010e362ffc669882e83173fa406e40f381e61f720bec4ed0f5d03a6074884281e7017402d80f305aa1f2a079c23d006200d406e8e9b0b4a03cc3d1841f084a11441f680ff0f3e12542d887a719a61cb4365843506ee1e6a079c7d701fe00d40188e9b0b4a03cc12a872b0e62326c3168d7704d205f40c584250fa60fb465587c284d31694018803510b600d40188e9b109603fc64d8d3b0ffe0fcc018802f006a107c1db845107a613040d68f2f027a051c3de8337051e11da12ac0ff006a00c474d825484cf14f43e342658b2e347211ec0dd05aa08f401a80311d361c6c5ff80ff04ab03cc07f85b30c0a334c29e881a847b00d40188e9b0e362ffc07f879f191e1e6a103c6010ef907fe694874e83e318042f9831d0ef5079e3e38c8f0f9d06ae1c98d348353125c0ccc53d1ca1062e1fd8031006a16a4212417d8c3a33820aac4d71a05050e01880351a3503fe3f680ef869a1a4a075c3250681038e1bb8c7a81bb017402d87ca8197147c293874e8147149c162406380ca029413e8fd48023032c03180610062122c07180a3021e0044075857d1051004603180610022028c1be8c788147038c065806300c2122c1a480a301de0372079c0f31016125440940f3892e127c41f40ef891603bc709880681df122c24f8e131049038e065806300c2122c1a488371042038c051884f10be124c1fd8f1510d5038e03180610916) (q (ReplayFast.packedGroup 6 0x16bc38f40c7968a2eac0638b90811716ac1704055811601523d7c5e31e79013e100804e8f5b15147d1409d868e02721b5c59306d50ac62cd82b08f5712443d3c5af1ad10cf619e87a5935a25e424e899c8f1300fc3c442a38496086415147a3877e3e2c4c046278412189a3cfc4f913f91e6e6f58174836f3b4c0db46918d223a023cbc12903d51e563cb8bd68c2318445ec8b1a82331e5408c40af837e1cca056c0af0159047608e811716411e5e1e58b128f2b2d1c5c982d117590ae615c8e06848b222412288f4867b26ac4bc899d067a261a057c0b3015d1e4e0b9817101220cc208ccba117262eb45a38119162900060548000823302a408c80008f23226c18f88ee8f1f02fc030478d841233423c2c1190f091e2e03780928f1300ec5a1468f8a1214541da412998a61a3c16040d581aa04a23c3c1e300491e1616880008f030a540d54507826a09020d7c5071ecd047e0d7811e8efb135c26c8a028a8f0c7c44943198a8e09c2122c8890632228211cc24504711dee593897e848305c41208172823f047c58e81191649108e2bf84228ef31434809410d80d2043201cc03b007100f601680b500791db60708e70835f04743b64103822e040c0d7476f811a0182313c123199d07a66ae81e909be165201ec389037100e601e8039160900a60148626823f047c08e81151675004e00980928e9f109476a8060815b02b458480a515e11c563a787148edb048c08b8b1e8ecf2e8c25c8b9e815b02b40538aee8447088c69c82708ec725bc7df896a8ebf01140e640af815202bc57641cd89ee00940e68c44821b043404c4101823a04023aec367119d1d6e2598334877f123c24b89a480a30f0c73983bf00a11d565c382011731025e03280968003095c000475197ca2c041d38bd48c232c6c1e383c11621183e307818d0c211d3e58183c316611c565958b0316462c8459481190e291d2e2ce8ef88adb149c10685df072a15043a586c30db61c8c637856d1b3d1d2e2bb856b18e109f624b853d0a4a0c74108871f0bee15c413e872289a7117c2694749863a08442938f3906051d1e2cd8c3a8e8704dc3a0c0c500c109ee108827a8e7f149c815473b84220c7472447399b3632ca39bc5b1092a182239ac431019a1b3a399c13908d51ca626c85b508a60fbc393c3770e161b2463d41d583aa07e238bc5b30b5e16c449d471585a2380a16ec043008a0b72389c04500c117fe7dc83650bfd1c062ce85a1122119662de8658810f1434283808687370964031433593a60cd41cd89fa8df31cb432946f587263e7236fc4f50ada11ba36bc59b06363fca35dce7703411a5e37f8c550cd11a461ce839f00491a3e14a81e48d1b1294267468b87761b6233fc62308c618546c5806105f23b0a33dc4ad1c2519ce0a48e808bcf0e742f3466f8b2a10741b0801489b7136c6c5466b80be0bea334c29105ea06aa280c5a1051a1402123c33f048d136e19184da89fb0a340aa44f9892a12444f4435986b20dba133c31b04cd11c627e84f91ed90d9e48988b9066e22ea04bceb1074e0d9a026c657092211c2002c4910cae182430586dd1b91000e14882c2800308040028647012e0004001804c883304d420c846a8327029468081928ccb0ce46e9465b87f23f3a32bc6570e621c942488dc28caf3f9424887310ca626d232ac0fd1979194e29b90248c9f03d40d5464d9d42024a324c5e31f75070e30b85c080571f6c01581c28c8b118c31dc1bf192118d62dd85dc8c2b0fa46aa41c39fca1f920e0c1c103860182309c6ef0df2323a1f1c0d917510b7e19d83e2805700ac01682de8bff38fc60843cd928e0c6c47241e18b6a0ddc29c8499072a0fcc35a83cc801f003c0f045f9801e3b1a15ac00f0569054e00781528bcf003c79a45d9801e3b722dbc00f192916ae0078f0e8b53003c65a45a3801e3c5a2bec00f1e4115760078f368a77003c78d4533801e2fea04ec00f013914c60078eec8a57003c77744ff801e342227bc00f19dd13b60078d8289cf003c745447b801e11ea26ec00f1c5d136e0078d748983003c64b44bf801e3932244c00f1b451016007840486d7003c1b54481801e34ca23bc00f16e5116e00789d888ab003c630444f801e2242226c00f1a1511260078bf6887f003c394443b801e2fe221ac00f197100960078024885f2bd45cf83a717390f8e0f783e28847163c7cb801487c7320c37c8de887bf14f42d884930c0a306c7f043dd891a393a1ddc5e31ad5013e054804e818f080c06343b38526369a1d8c5df18090e962908f28873712cc4eb43798b3a3fea1aec4911f1d0d262f190048683166c7bc433d8b32400a192c5991fed0c86293853285e712ac38942f18b3a3ffa177c5211b990bb671e8d6e85d7125425f40518706014216dc5a705e50b562d38d86859f169c35d42c38b4e0b0a0ffc3f903fd0b262968fb6858f166471842c58b4e276a153c5df1e4909f62f08f0084d3003c67a40719e060ebc038855c84cf18a460b828d1c5213dc1814255a01a3472123c00f0b4a36fc81a81471b82089465c423d801e1c5211bcdf90e5d08ce1fc845d01d1081e5798b67074e2d920ffc047008611740f8c5bd0895079e023804308023b420dac9ed1c8630d20d5c5a7058d062e67f845681e70fe42de8d1681d71714087844a81d316942104061801e) (ReplayFast.packedGroup 6 0x16de2c485dc801f003c1a18fef00da16da3dbc39519023f023d9c1f705cd1e7e0cf8f848cdf1614337478b87de382a3c4c2211ef51e1e2dc828f0e191e162a282811de519d619c87b30ce9014e05080528ec70e6474b40a981521e123a4c951135a0ce446346e7866a2fba045c2dd0115080e1018209170503de07b80f905f511ee23d84868cdf15fc2c8858f0cdd17364cc894d063623aa040c0811319030e06780c2855316fc27c40c38552030a0a8c5d30b990506067814102a11b86370899b09262602362c51f137d173e2e785c70b2918be3168fe08af71c5c30244fd8b36166448644f98b4e38e225dc40f0e6912e6060878a896f1c5c30444838b32165c2cd8908887b1c5c6d241539392054c46a44158a4e10f21c2c51d1d42405a0a9c9e1126a0b7c4f2402b82a610540158d0f070911f64d3898706ca25a220ac02b02a629bc56f84b7070b12c4572415382a600aa15cc897113a0d94449402b80ba00aa131c5e509f9073614882f51b5e16fc7b74081912e0c744a5402b810213b401541c98b4a35820d0c21f1fe101be60b86290e9100ae015808100de264c4bc89a906ee0dfc5dc406f935625444c98767063a226c03789870b32269c28f814919ce05d40b9896912f201f4072839106ca0eb4362841480570204276802a81d30be4030402b80562ef45b084bb1776157c5e0402b805615442af80c7818e18bc25b84b917c1031e5b58b6d096a2d9a015c1a1206202040158ded0bd60524063859308f203a20d0c081005637b40a4817502e6030407a806082270f9c03040e98bae15242aa82c30a3a073c0f240c7890e171c2f340b78a9e0732029c34f034100ae01585510102014c1cc802b08fa40c4731817480a70204015814902ea05cc046848718ae3b0a015c4f90572020429881c900420e64288851b045617ac0a480e902ea05cc24182630b2631b407d81a50346044c0998e7704d62ebc2138e6304a60a040eb87890af6031c01581d90ec60e1405b83d500a625d44b9820908a62cfa15cc4f9010211f40b9856108fa144415c44f9810213e47d946e1892e12544ba44f9810214bc370843f09f205ca370c1490101086610c80248c5f2f8c25d8be88ab7114c6ad455196de2fac25b8bee89f3154427c40e987f603a407b81490ede05d227cc549057314bc2f5843f08f2383c2e385cf05721652131c52f1ae2078c14082631b5e3b9c0d3448d89620cd45df4081891a02044ce89ad135625a46508978821b029c08641cd8ab60516060864c81030cd40e6848d010205144d5448d866a1ef42588be916da12ec2af8be2848b327472941558a7a165c7284145828a264c4d6889b063e05547ab899c82ab23bc7e28986828b02440a38174810305144ab87b9028a055404081cc82ab13e424689f48103268c64289991372020447a828d0b6205544b7824512fe3fb44c6415587e616c469d86d902aa26c2040c9b907e616c46b286e10d8218bc4c6845316d612f405a8081082616744d84081854a03947fa8080891b12343cf406f9b1603e460f859307fe0ff40bc8c4500de1e1a122c3f30b6226c4122862f81f2307c09e80819b8e33ec0408924848b091447a8f49051a23340aa872d0cc905163dc8145129a253c4ac8e530b2e254a0a2c145177a2d8425b81cd89622efa0a2c145134a266c24683f31366165c28f8c71130105160a28991092a267c6bb871b17fe1eda0a2c7c3028a07344c18fd70b5e265a0e6cc0d1eae165c4c44145863a073407c81451b8e16cc48d41cd863a16c40a2c491183e362c07c813d07fe0ff46e3862f1b2a05141b386e70666073463f888e8f870c6c4758c0d0f83165c47847bd89622fba3dcc993133a26b44d58c0d0b2e269a3b3c9ab12a20c6c47742ab8a1614442b3427f85ca159a0dbc27f016606da116c2ab045a222a36fc54f1df90ace6088fbd056519e61d7855b0a3915ee3b38b5c86d714b47be836a84e715141394385870a0e245e844c18b8a15ea081c5d515ce040a254c4a91d950cf61f88c6a85070a0c03043298cf20012170c28500c1040e0e181030bda0b8420084ab02b2079c2608e1e85c3040c3dc82e10652117419e8972877717dc36f85f4867b0c5c22e8985077e2632170c1030652040c3dc82e11a2a245c4bf89771f163662170c103064e040c3dc845d062e0b8419e889b0a4e26aa170cd15092e14f418b82e106460eea170c9a313420b8444c43bb9eb21b6436e87251b6a24944da88f50b66136414583ba8f7311744c78103065226b44dc87b913491eee2f085af1a96334a1cbc52d00c20f9c04783968e2319dc28f83490e45040e7f287bb08ba0c5c7af8103131a26144b983bf993a17d438d8cc317fe1c42081c317020626ac4ce8db50e36330c7ac89788207175418b8103134636d438d8bff12ee0efc3dbccd31341040e18b845109221ef46b487b719b216cc1e980b5035a040a3dec7bd0f82195c36e8fa88f830ccc67d810f1c551ef64ab88f5051a26d426c85af07763eaa3ddcfe5135a11744c78317137236d439186ad0f72269461c897113023ee44d947b9862e36d438d8cc31e8a26023dbcce31b691ed628f80308f673064332443d8a3e2272081c42916de40bc081843d16951db676b80608ebb124425e46d59d1a26b21b1c36706c61d722d5c48f0da9034e069876c85c3))))) (q (q (q (ReplayFast.packedGroup 6 0xcf62cc833c8a0b010c621433d872a0cf21e8cdc71c4e36c2197c5b507a10176197805c861716f4185415982b21fca27dc5e50a090f3e05380b5079d07ce22f81bf03e513ce20085e718bd139e1488db109bf1a8423543d186ee13642f283f3072a1c2c7428e450d660f4427944c189b216d43c586ee8977114c2d541e3852a078a126c2e10a5e086c193876f049908763d887e9063a1cf210cc21d043112e64a7831d113111f629387da88f740644ac445988b22692238ccd3138d11660be8970889f20ac48c44058f7a253a0f1c1e3058507ce25287070b26171408783471efe07ca173c339118907ce20281f305cd025e1f880971a81110629085291139108e0f789168017002c220441d80161a7a1f1c00b0a9909fe005827e82a3002c0a842a980160aa20d0c00b03410ef600585ce828b002c0a240c98016032205bc00b016d0e9e00586788713002c35242238016088a1c2c00b0c990e0e00583e280e3002c038435180163fba04ac00b01290cb60058704861b002c611430b80163a8a172c00b198d0b3e00585788573002c62442b580163a72156c00b059d09ee0058ea081bf002c06f426f8016387a128c00b05c9036600580d88473002c28e422f80161652116c5bd0f8d081624e81f5185e3ff2100c98d1eb225fa0dcc71b17fe1c8c63e8caf09d60ccc3e1418b918a0cec48e41818636093a0bbc96b194225ea0b5c29105c5059629e853711a1058e2cd87c082c31d7c774415f8b0616da095c6591709040e23d871c8203043c26040d78b621f82057c1250315025e27d8470810702cc31340178a4e09ea00ac3870e69002e28a8083002a0d8404b805701ae002c2648e9901ae002c04b84c9015e020c021816708461ccc2148abd14aa290426282a5055a005c5424097815e002c0af812b02c2056c081840d0106011c0808041002a2b445148ad9142a0d4404b410381ae020c02380410016040c00a416181ae020c00585850b1e108c0bb8733030238ea095c01501ae020c02380410016059c0ae842302071ccc52e8ad114522b642148050815f02bc06b40a3863a028a06bc083008e010c0058015074e035c0b38adf15a2295425d8a4081af163c2bf801506c2107404185150a120ef4137804700860cb42ac40838016035c09c87410105035e041855f0106002c2c2857f0e861772041c0d7025616142bf80830bba158400a83610d1e14242c5866f0016145c55e8aa902c2059c50a824d045e040a0b0cab5002a16446298a411a3e2dd473a415f837e002a095c12b015f00340058169084602ba095c00b02561d0c778412b825615fc2c2815f0ac217720afc12b089e002a095c00b02d20584095859102be06aa0b0c12b0016347c0b481610a2e1424125801506c21a3c5548ab5150a2b6450a822d148105860b5800a82570ad40054013817e004a081c2b90029040600a838307122b32005c00b01af1754573400d88be040a005c0831de2002c735858b0cde0032056c95111360c744d540838bae2b9a03ac3450961003600a83610d1e11f2005c00b1de210aa005c42b0ac6175c00584590a2e058c73c816100ea02b428784df0266035c17a81f904e2139c7368251074e081450f84b30b22133c253830d0019002e31185170856158c284810102f2057c12583e90176002c81e83a70106133c2fe823908b212cc287812b06620be417a80e90e2634b4253800d832e06e4006820106ce2a82095c30b0709040621583e90176002c2b1850907ca116426784b30a1e145c25c81650492347c74882a501d234b4253801506c21644006812b1f860d9c55f8a390202299a2acc0150ff2209c1b2884488b310ac778842b08b204cc2c584ff0ab219bc0ba82bb1bcd15662b18e790266145c284816d049203041f2801288b312cc22c43a7874e005206bc0d70b1619bc07d44f98f621dfc18d87e88857188c26a4205885608120dcc015005a06e4537415f89be057c68f4385864617e402c82fa861716142c885f906161bea11cca3f1af90816536811b14910806102820114e9032611c838480ef01dc06444418b8a13e42208c588a9b15342ac4229a02e1e04114420384061d5213fc54304fd0e9e1c1838b159d08b61d3822c906f0dbc3b1465981761962419c5bd07f23a6c22e8f94905f0d0c1108ce4861b395c186482b86762302225c5bd1d86112a414c50d1a4902a65a58b9717662e940548b18904b074c7a047a58f4a2d4a410c5930895206e1fc844a878f35440ea826c815702ac1e38de2902f25cc4b1898f130a32844c647a596722c1c5a880a9169d116600a8a4114ba116456f47958f4a1e52409cb0b16b62cf45af80a916b91e961e083c7161d1e8e3d187a4901f0e3422b480b868a1a4a09dc13b08d5201e16f890a90073f8465f870881c716d407147ff88622d123fbcd4d0e451a2e34581f48fe7112456147ef99a6323c4be47dd8fba26e23f6c5e10a7e083465347eb87e60fc44c147e58fca22f23f3c7e7093a126c4ba47e79f1225da3f2c971067624523f0c5b50b72250a3eec8cd067624923edc52511251f5e1b28952886f36c47158451086d1f4e19b89168f7713643dd47c78b4e1f1a3e7c29103551f2e4a289f314091f1e07485dc8f8707b437f47bd866e24721e8c25f07a119c63388c8e8e23135c38847b987e6012a3dbc20d0f6d) (ReplayFast.packedGroup 6 0xc9428b8834864b180c025832483ff012c28e40198c060ccc2c5872f0d6e00640ff8fe51002145c2a6883483ff00647f2881f059200647f2884d10f60ccc2c5872f18fa1bba00cc3330b161cac31483b900320b24028c0471aee2f74422885710e100661dc8603003206341da401980822c6402380190962065c21481ff06e22d645ee8be500a22f521dcc05900ae100424586230a52185c2ac8333031a0ed419287f10962162c0ff872b0c5235dc2c2885506ba1fea192c18d076a0ccc245852d096207fc2b880910b1e0ee41c785910a3e35dc38d8bff0b1621bc4308823064a20e22c8c05900ae21e442a90071059163e0ff8ed68ae31fc42b8872b0b17334c660881c8ae31f3431485990e32367c3a643b5876a0ccc2b88585091612ac2c7858b103a212441887fd1aae21c22c7c82310a220e44028d5710f1162e6698f130e6220b43fd88190c5e21122c2c86f10ce261c36285798b3232c22b8c333091607fc0cb87d9008e1f142b8887f104621441bb83d517ad15c66e280430c5a1abc66e8571103a212429e83d5181e1ffc72545718a4a334c3a3872b0c52372c18b817302ea03e403e8c2d0f050ed602c80570a5a0e647ed876d076914760ff851c8ab3188c20085290c2e15640d6848b0fb21f8c3f88cd30e5e1adc2b884ab0f921f442bc87090a3a1f122bfc2990df515e63ec87f10fa20bac3e64571896207fc3f187d90faa1fc43d587cc8ab33dd40a487e3027a122c3ea8be70fe109de02280410a8a09da2a9c04700861624410454d83fe2134434881f0e1221ea294c6230802122c30e88690c2e221443d8cd30e5e1adc28b883503fe213428e88010e12207a28ecfdb0961145e442887b0b5e21a42458517109a207c7f684ab10b9145e669872d0d96114c071881e88031f2402380410801143e0208043037e3e920f3c80d03ce20420b5c2f502d5142667185f68a0b053c75444f78a4a3ebc71044a9891e31ba200c79517b50e96060809284c30d9448a425d8b4e13dc11741af8b423cc20abc25d080209843f48ded09660c5c0a48fe710fa055c25585cd12fe06bc4b78509062e37b413087e9029206bc740851b074a3d8404683ea874b098418b8ded0fd205240d78fad05c1055e0a48ea904c212a47f3887d029239644b78ded12fe263424b853d08020f4c18b815719f624942d9860d0e5e1ab41d289b082af052472c896f0bca3aac4d888cd0426055a200cfe71bda09842548401062e17ac28785171a0e141228bc51b0a5e1e1414082490a2b381c1de450584c237b46c085051ebe21f44bf84970a7a17346f4872f0d6e1dec725450f88023e7a284c3df131910061fd840104c237b46c0897f12de17344c68d5713611416130896e895309844ab41af873214d40488d81035e10fa130c50f0eb2098418d84a90cf6252a254c2610636143c3ac85050ece252428483cd0952254c6ab85cc8a1f098418d859b1bda08ac4a48509079a018c12ec5050ecd018e292853d0bbe125c68e87230e361ab435b8bff185a304c660860500c609742b88f228a1313e46f68317073214d40488d81035e052421f4505862e128c0df8f1502923e340b984091752134e31184ce835f154c0d744c196c6057457c426184c223dc2538fe711d9098647384a711da17ac47a8ded062e180c29e81e10ece098424b88b7059e0ad46d683cd071e01f429283d507561aac3568bff0e4618142b48d1c894f239c47088f5094e3b1464f851f11e1129e47a81e10ece129c475848f0c2e12bc5f744a7872a07843b386e90dba1c946bb88f0865f084c197409b8e1e026a070c0e10cf9126620b822e81e3029407844398b7a1774600843888d31b844c98f711359117e24889588317062c4d2440b8fce269424c899a8763102c19383b082970a840a58d4688170c9c048821b1cb50986477846911ee236c65987310c5a1cac31484970efe117c20588e111ca3f0c68e829f05420984241446991de23dc22f88e104362b0a22fc4970a7e0ce4109860b0e5e1cac39886290c5a102c4728d1d0ad60a9a205cc391fb6360447588e907a6309a0f0c1e108ee23da0f0c1e111d23f9447a82c9009623ac472867111cd0ec60a38e1c83c30ec447b8619094e3f6447681bf187a3e4426888f308a223ac1e981e111cd0ec67ec88ed1fca23d402588e51942239a16ec5b31b790b4e24c89808593117c31180d7837e1a32025c62307ca012c22f84d3094a14140e0404b8c462ba430f83e505ba0b2423b863b08c611a4228852d0122023c0df8f0d072e3a9c3b68f810032102c1da848b04de0e3c144804b00da0ccc3e487e90762035c169887f1062358c42c43b1907a2144803882685a714e41bb86cd07e60fbc4c2404b990a0b4c260804b10321e7440e8811101220342ce87b8809710542a0804b109221c442c875309ae1eda025c3b1107a21143d088270b3a0fc402543b189b2150437783770dee1b341d883ef0e8913063b887730eca1dac3b4859d098111de2dd861a8593188c32282c885bb06fc31182dd0bb6324216ec2dd0b7e188c7f582c885bb16fc30f862315d206fc23b8043008a02446488f8108c6176c2e882dd05c60a64148838306623e6223bc1bf07ca188c0478476826f04dc17d42d3909a1dd4442881f10f60b7c3d44261829e1a4212cc25904c103c616980f11d3d)) (q (ReplayFast.packedGroup 6 0xfc4019859f09ae178c1c983650a420bbc0da8c3501da00dc37586f3071a12d466186c708ea0bc4218806701ce009c43680090da6197c22b842d208a04fa013c033186a1bcc36382f101ce0bbc3758cc308ea019c1b283f10b3e10c43538721036a03b41c98037096a0f4c1c68451091602c4013852109ae178c024805d0c02060444180091a26197c03f41818c42133202ecc350de61b1c17880e705de1bac661847500ce0fc42cf843101da0e4c01b838d0162009c73d863d0c7218cc32e875700ba220c0c0813e809300cc61a86f30d8e0bc407382ef0dd6330c23a806706ca0fc40da80ed0726167c01b84b5071a02c4013852109ae178c02480090cbe077473d863d0c821aa41f083c5078204fc37e8353042a18920eec3650066077411581eb06e62df203fccc308ea0e4c2f18432801302c401386bd0c7e0f8403f83c507821bf41a9820f001100ce26b85e311fe24341c985210e020fc401984b308420bbc61a80ed006e02c437586f3071a330c363847505e210c403380cf1e32192c328865d0d7a18fc03f83e108670f1409f82110df910c61f8836505e204842084421836a2432019c8ff121a243c019890485db1084176841e88030fcc24d87ba87970fbc26c85b50e4d0f2649684971251033600f801b011203321e3cbf10cad0ee64a5833911810ed636580e287670f5429e804486530ca46bb439782920bca1b8c5a70526026c80e436b867e337a12ec0d91e7d0006000825c83e700040f9415980020562192c00109e508660008218849b0004126422d800208b218cc0010f8d0c2600087428207000408140e9800203a2015c0010055044e00081128507000414142e580020e5a170c00106d509de00082e084eb0004348426d80021e3a0e0c001038109a600084da84cb000433f42478002091a12fc0010bcd096e00085d884ab00042d4423d8002168a10ec0010af907fe000855c8363000429d409d800202720b5c0010a61056e000852a822f000427f4115800208f2078c00109d9032e00080ca819b000426e40a7800212fa052c0010911026e00084808133000422d40878002115203dc00104d10186000844c80af00042244051800210fa023c0010875010e00084348083000462b40258002009200cc00100c1004600083230765000600880510fa212940208019002200040238043088e13240d14051802201ec02887c9093e015c647872b19361f3425181f50fa901ee02180010082068c02887c9093e004400c84c90996011c0218bed169a2f7a02cc3a502e1015e028801100ae00643e483e50f8a1fa46508fd90fa9015e76f8010808b30cc30240119fca1fa40438051002201143bf86d70f31011600880870fb21dfc3f187b10f320a2c02885af0a6e166c000801907a601143e287c9092e18143dd872b0e620fb4314862d184218043ea873d1ca61d746a387d108a2154a022c799000201440208c3b04aa0ccc3b08c0b064a0f1a008c0110b7e1ec419f857e80231f8c02880870efe0a342cd82fd09f2016402b8045008214dc2d7807b18ba1d84199826d00220a0438f873c810f021c04c80a501360144199827706cd026e052809900a21fa43cc87e3013632bc195872b0c52029c66287df04ca1f12053c0510f32026c3f18603003215941408799008a0d3c6c78760814b1e6402880a5042e1d84659872f18fa1a543f140a58f320264028809b843a1cf43d8869d0fc5026600080510526351c6a2830f0a360ccc04c8e810fd21cf43e685270b3232c43f140998002351411082931a8e014430187e90e7a1d843ea87a30ada1f22000c001091604f402881490faa026c36e873119a61f8a000c001035a056c053817f008e010402184c1165e2f345a08bc5161a019405280cd022a10cc1e58def0131029e000815b02ba01440228041008606fc0a487d90faa12445ca8b49162e2bfc59a806501e100060a387b1029204f4000869b0dba01443ea809b9db21f22000ce0d06661f5404d816b00a2006405380450082010c5ca8b49162e2db408b80010ac62e8a0b5c0510b660a3c184850308e6029e24e84911029026e259816b00a201040218b1916de2fbc5a580a7093a045c0d886610c86026c13a416b80a200640238043098e111c3e885b10dd901463f8861700a211dc3f840878b7e05aa028c7f100a23f943f440518b82011c028884110ce20541bb8bdc80a317040438019108a147c424880d0a7213642ef80411632011c0228b9717ba01441e485630e461b0c105825b06321daa043c01900862d2c0238bdd08660f4c21884bd0dc618a4214805080db077c5c040198f9201b400c83b903fe021c7e987e883ff011c1dc801900822c641b881ff04be1d82036c019077201b434987f10fa2184c3f1406d9d9a07fc0208b19008e0dc412f861109561d843c2806d010e0b943f887d50bde08741df437197920f0c5e3432580ae1e2413b828683cf135c27d416b808a010c0b540198772011c0208019091618447658823064a2054248849503cd0c962458ecb10460b24406849b0a1e204200cc3b90032170c1a687c903fe1f8c3cc81ef0ec1006600c87f083ff010458c8047008a2e3c1e18b9280330ccc1dc804700820064308858b0e5e1cac3788629103207fc6bb881e83ff352463b87f5186a202200cc603077200646a4804b03fe) (q (ReplayFast.packedGroup 6 0x10ea034c47509190196034811b015e06b4818855100d210a42b18ba5016602ac05e80c116322c040328259179e065c0698b5881572e9457485bd00d203f42148319018a02ac2258bb306fa020c01182cd05a207e45cb40c5974a02cc0708b36815f096c5b740ab8ba60972034c0af0156035c5a5810702162fac5b78125018a2e1407d80cf179e04840c8819b08862d6458c8bdd00d2043412c83c3174a158c5f24121970a154421c8f5b130d033e5a58429033a063c21c80ce818b02bc5a5810f020e0bea057c0ab0b7a2d2c087810717d62dbc09280af0632032c06080bd174a2c0458c806504b22f3c0ce85510326094c12b81fb172d02be5b78beb085240c40578be481572d2c0858107030e05ec0c28183018a10a45f58bef16b22f3c58c8be5096a02ac32382ef0da22cdc090880e818b16f421480c502560c6407d83090b0211141aa80cf97d62d6459b80cf17aa3d6c1c586ce86130c242ee44ad9172245c48e856d111d00ae25684ab005501760a4813e800317ac02e8000804300740108160894f11e412f44a58292040a074cfe501d1029e7f280a689433f9443e41579fca055a24ecfe5094d12667f287ca84033f9410040ad9fca02b2244cfe5102d12067f28d0688f73f943ee41eb9fca07aa0a9cfe502a511d67f28dec88e73f943b3445f9fca1e4a22dcfe51f25115e7f289e288ab3f94500444d9fca2742224cfe519f5111e7f289b0887f3f94450443b9fca25ba21acfe5124910ce7f288cc88633f944fc442d9fca24fa210cfe51369107e7f2895688373f944bf440f9fca257a201cfe513710cc67f2833087cb3f9447a43e19fca27c21e8cfe513190f167f289e0878319ac1f542df89b20b7a081c057044a040c18a839d073e0ed61508024871b3f94078815686bf0bd41c6832b1b6d09f61af840904f90e9e25886e6871b03e41c682bf05b611ac1c682bf05b60f4430b802b04e306f400c4131826209c21c6c2f50656000a1c4cfe513550dee7f289a285370a6c78f40819fca0202128c5450f0a09446d643779fca11ec4dc423b9fca08ea1a9cfe513310d160b6841e845f0364752822e865b0ed43964325915e22a4459880311690c2e823899a85ff04bc1c442ef86663b34087817b18b60bbc79d82f1037e05a40c38bc117de2d6417f845f0da90bc620289a485df06f40c3810b020e04ac07d40f781ee2e12022c3d50a7a011214ec4930e5109d6196829d053609d2159c5e117fe363431841df83be1a9c34282b285cf0b9c4a7407f821e01fa019c03313650b8657b8ba68597127416542df8bbe0e4465185fa85ab16f419242cb8f5e1cbc669427d873e0092031c27d00c509ee467827b117216cc0b28c8a84f709ec1658497117d0b2e463827b0596230c24f88be859709ec08788bf093a1284462427b998222fa139c5490aaa08e2029c09b04e620a4149805284e70a4c0a383130f1202fc0ba416f8c2e18d204dc09b05f203d416a414d8abe36c2074c8c9110e233c46688cb0a46377a053c335014a029c4bf8975130225dc1bd897a814f029c4c8899b1332105464f40a782de029c46789b90ada2692053c7ef0e5618a407480a7119235dc46640e9924235dc49240a786760b7c4da89a1135e10542cb82dc814b247c4d688c7135225e416f899281370a4c2d385ed014e16f404d80a5061608bc20181130bda05341d0841c814f029c765811701d20064062802a814f045c00c80e90526169c2f680c500ea029c11785bb005505be443888f1146225416f889e80eb12c403a869281d309cc149814704f603a406081bd02dd09ee09a80f903fe11aa139c2930bda13241f2901d028e3f0c0ba850d0a260512074c0e918a509c609a802a832b09dc779418987de1c241bb84530d690576390872d1acd04ce36086bf17fe1c846b340c385363d8a05dc0bb043604cc0ae8ee306263bfc14c8167068a06141a18189037e009c09b8e330f4a1e8c0ca8ba3177e2ec40618b3482bb057405d4133826602ea0cacb49172a0b445d8413382ba376a05dc21b1ec102662f682ad0a29014e0a38312803f2ea420d8498801300244e14015837e188c26a83e90132012c09980bb0a96155c7f284cf01d22ba400a817102e6051413d832708ee128c00f8052802b188c26a804b07d2026409985d305da0dcc05d82c906fe3f9426780e915d211dc2518197002a007c0a383628267188c0df84d50266045a084c4d709b22702058c109004901c61368170803f354c0ca817302e2007c0588071066237ac41740b1856a02241d0401f82e605c40588545003e008c0fc83a5050231fc0cf8270832b051c0ca819704e6332c1988532857716c41f98d650e3617dc27784f51a6908ee1988ded1781085620a8e470bed083e2f2878680933d3402441eb85fa34120eec54f074d06de14b82e08163143405840cd86560332091c123036d06d62338018802b2f145e58b41165e2f0c207801480f701ec0af41818b7a00342ee413f82e20aec0ba40ed8fce2602073c0b30f1902c6289823b070902be1c680b5015d002e17a800a808b125c02285691ab101fe3518c671035017620480248067002402580328093024463f82cb006d00ce7f2898f006635dc4dc400f828e003a019c033130100de14082171ec900ce38d8cc308da1e8c0fa4027864e3b82004c98f12e2) (ReplayFast.packedGroup 6 0x34f4449406f8876005c0a38c0b061e069400480e90a7e180c3f288e508fa34542cd8f7712c9010e2cd88e4804334544b24017802e00841648964804300844b1801700d601ba010c01700d616c401089470876259c45e849b0cca1cac60b823103c21cfc4498043022e0332037c43b1eae259a02cc9650936259a010c021002e01ac4b3402192c20e5429e8021002e07cc69a8964802f005c1998021059a10ec02c896300de0a9414882f5190e25942d883ef12d2114c175849501a202d408d406f80b202ac4b18947004210ec4728969051a03444b2839700dd03462cc85b107de12540aa40598042005c199806500b202ac037c43b12ce0efc4b0405980ca10ec14882f51b12321c4b383170242259200bc059002e2594010843b00de02544b4896b0652259a037c43b128e041c472405992d2125c4de843b1e2625aa00bc01700b212544dd4059928e10ec01085b10c121cac037842900b20d7c44940598876251c08388f9002f10ec4a3853d0042005c24f81071bd21cac31484290212091444980210876251c083835f00b2060c47d80d10609042647e835f1149016621d8963015636d2010c915128e10ec01086d711c9008648a802104ca00844a38337051e16cc21d85e112c61664164896507de04244b6870b0a6e1cac306848b093601644b34021928e087c19b828f0b6610ec01089630b320b1c4b384f107de04444b2402188760084104873a804303e419b85b3087625a4449802112d6165c28f82dd1b4a259c245816a843f0cac4498947122a0cdc21d83170a4e084430382098a7a25820ebc495093624b4035892a819b0cac06641a591ca151c21d419b84e617720c5c79f18fd056e2a186170b76183a010c0230041041617a829106be078c70a81f719ed01461cc853500a1027618680f6807b0ef413784d480772e945b78be517662d2c5ea8209007600f2035c4a300b306fc7af8059013a05ac00e806b1d9e3e9204ec16b043e01642f58fd902923c540d281a30b02164c2c3826b03ae0274082838309a5041677482bf031502760a4817102e6090c0cd40598bd601640a48f150b02161c31184cf013a0bfa02cc05900d7188c268405980c2056c267801d1d9e01ac30c8059020a045a116c17102e6090c1d24059869e03540b5801d043a053c7a88058844324b449c8d9d1279060e18d8182841f098449041e986a6108420d87090875077e0b882411e0503b620580ec83b704d4126409b8646026a0c5c1bf0292128c786879b034504be18b838c81d3202c0978ee51e760ccc074412f8866202c45b859b025e0ccc13d872b0c52367c68e8887076222f2097c80b119e10cc66f8887063e180438d8bff04f604bc4618d1504aa062c1df88be825f202c4678c8f117d01b641484d51dea0c54097806c81a73b9480e8053037a034a0e2c29f076900ae251802a8313124c0c440998b8e02620ccc5e9033101ae0df806a8307055c0c140438656010a004cef7001106be22c8402834f169417641998a5a09fa0c7c28f031d05de22e8e2c81a304f413a40b588a6375c0688cbd1d5e1b2c05a86e482ab05742ef82b30e1a1c6c086411182920b52081cfa70e3501ae251806a80db0a84088406b8292069a033c4c31d9e069a019c033134900d62c185890706057a007c4150be100260a38343044a0024110822c801300240a38d510b123f342f68dd10b26160c0f483e5087e01b4223400980ce002408183111f9a374400781471aa2164c1448583062e00d44cf8597082a24744bb85b3033100d620a8177062e00d403583bf11cd01ae18b806b0eee2252035c5b302a900d62cb8317111e245446d817d204200d448c40678012040c30187a305921f9a01ac1df0e4100267e68dd1028e35442c485450012122c65b88a3006a094448840359f9a00242a281471aa216242458cb7020626941a1822505120c44169899b1146019c39086850442160c1198317006a277424782c913fd0026004871b00cf3f341888415062e17da004ccc3001e051c6a881030b1200240d789a519aa25c2004ccc302060c447e68dd1001e051c6a88343044a16242c1831704420bf400481c5133608cc033888f11be083c4a04067882a228c4d2840d0d0e330c144831704a2244443b88731386166c34185f319560ac439187210ae60fdc1fa8e010c561a1416c82af03da076c6648fc704f2019c035823484a31ddc47b423385d20604116c56103f23322107c289068107160a38d510b1206ba004c00912c626144c78cab1e8612bc3f54009801206be30b8ec8801326940be80088207051c1a18102835b120420f419b9e1a3c220c9c5db002906462f08495035e1be20c7c5b90c6d061e38182868283019c0a040f781ee08ca044c28510c9010e07c81c508ca05e46c580890085033629780f90b4e09dc66680cd00860584046874e82c306fc0bc404381f20ff41ff81610085060e24e88ec82f7085c128412b87de13c2092c4d70b2e083a090c49b0575046e2cc8133082504362b58d908217017c230822c820f099c395831b0aea335c18340fd993618a41dd40fb8636166c146832e81c31e441c440d782be19ac17d8041038a05ca069c2871051033e256843480a70c8c02940c5829238b47548e810b92129a032c14904e90036006806517d502ce7658334815f150c0ca40ab879a)))) (q (q (ReplayFast.packedGroup 6 0xa44d680690e563ff44bc4069871218a46bb89a680bf043c2d382f5030204140e6401b803603bc01485bd071226b44a8853f004e0dc468a889b01c223bc48f85270b3616cc6af401b80be006c4a880271135017e02f802905fa1d241c48993133a231c2d883f3093614fc306872d0e56305c11888ef00d202b41af89a7024a247a034c629182e084c1c48d2f0606247c2b7835f0642226a00dc02900be08ac077853f07122544293801b01c23afc052401b80be26744c9849b0b620e2400d8ebd11dd006e02f8f57130e006c0a3826880cf03e434b405f935a00a630b85c100510106029817f03fd00f64a5837912a5001e2cc8fc10db21afc1f9845308220cf436e87250db61adc1ca8d1107ba36d46bb8c31097613bc18d83cf206e0f5c7578663000e0da201cc5250906369201ac38903120d4a014c0290d25007e25980350276007a01ac0f10035007e25980350072007c2358131027205e40488068807312cc00f846b026204e40a48172803f007c3494035807a0b04235813902f202443cb402986963b2c01a801f069a056c0ce819f032e010402f80f908ce00a400b8171011e0062014c61700be07ec1bf846701f210340ad806d07b20f6c0388039054a019c2ed811d040600a438a406d8c2e0e8c23b81fb08ce03e422882a51d96122c25e86e3193601b40b88e630bb60462036c0cb04da03345998b471a761312033c1fb0bb6204a02fc15b0c2e11dc38181fb00be0e8c7ef80190bb6022478280a880bf056c405801700ce0cac03640419d96065c0ad8617003e169c01a85bb08ee0c6431a805f00820b948188e63027d010630b801f0b760c640ad803501f2069c1f39030803f007c2968ecb08ee3f9c0cb819f033a056c1a68075006a185c1a585430082159c22f9031026a106413683b6808311dc2b183e70c2e07ec7658fe702b601d422f80410151007e765819f033a056c1a680350c2e0d2c0fd801f0ba2174c81885630151007e2f48fe70a8611dc1a586170b763b2c01a815b032e01d403c816f01323f7c73185630aae05d4198807b01b2105c11782a3003d026623b8ecb1fce056c03a86170476022630b85431de6141c057407982b6185c23b85db078240c201acecb09160d2c23b8fe70666202c1a68197006a01e203dc1a702e2119c731819480f3254446389790a8226741c4899311de03ec4d44035901611dc4a8815b0c2e202c76585bb08ee3f9c01a801700ce01e407c8171011e06d418c407986563f9c23b8ecb006a005c036c03d0a5a16ec30b847700aa05c40478319030e04ec114819880cf056c0b980f9007b03d41724035891600d4195817302ea03d401dc08d003100d61d180ad006a00f401d89a6807b15bc1478221085900ee1c485970146367445840358746275421889f7127a23641c885410d8a079a00dc80b0035005631180148037175400a802700360024053401b848e0cfc14c84de802b00240108147009606fc00d8247067e40d42df8299044a1ecc636801500ce077c0364015802a07dc6f8401b837e012c0a380270bda006c06a8171006a10ac2ab854b028900d606f8f2c803706fc02584b3001200840a385ed003618541f4866b08c600ec01a8ba901b600f201dc11f02e202fc1b9803a803706fc02580090042051c01385ed011237ac05081710036089c03c807b083a10aa044c1bf0012021c00a842b0ac607ec054407b88c62ea2013c32706d6009c31181c100a6051c7e1817303b6035a013cfc300f6164c2b08099004d01ee1b58fc319be3b941938089031a02ec09b807a8113337c0a3852f1f8616246fb80b90b26160c10d85ed0112068c03a810102be07c40e8835b07c6009a044c21b064e0224096801882031174080410787e212441e34101828e0c9c0a58ee5175205ca077c0e91175034e2c4859304be121a066cb5716d22bf40a08b32806726cc23680330942256406688cf0e222602066c5a50a5e128433b871b19861c8c378851f11ee166c23685450502085c01b856715d210741c784e10dd20d8432d899a816b03bc3df88f6806f185c037809b11ee166c05587230de214bc1408217136600cc28f85d509c613840ec836104920d1401b40ab9aee26ca04dc49101561cac646809b0c5203f400b8d771e9a33c2055c4910c4600146698955066e248c0558183077e25f2055c2f502020d7c4cb889f063a048204dc72b191a03f400b83171e9211d2037c6170c46016e1bd89a50012016c4a78183134201bc3d18cd280df026c1bd405b933a0dec0378f4d0972016c04dc72b0c5219dc4cf405b934a016c2028f9b12ed016e4d282f51342040402d406f933a005c4cf894f134a165c031897680b71d6c66940598712108471a837a80870d4c22983d0802f10ec4b080171fce259c02185bb1016185c7648947015625ac38888bc8087005c02181c312c9010e021859712d5010e00b8fe712ce0fcc7a389470bbe1a4c02d896b069a245426b851f117a25841a4818e802f25c400b872b0c5210ec6bb896a8043026c0694017802e008419f8333001203a40668cb303ae259416483c88043005c0a380090c06008403787e50916345438e80588043010c010801700123d540744021802e16cc2d880211229010e21d8017028e0c3c39586290086005c605830f0169033600b80091b7203a205ac43b034a) (q (ReplayFast.packedGroup 6 0x1cac3148d7701d6267a008c0271a2a004406784830b660cec20a8da480cf01b401a8119011e01a40fa86dd0e4a02aa02cc5bf0522139c6988019068e3c74327403580ce016401a801b00f60dec037801b014e195c36e820080b300d40468059014e006c1bd835307ca124468a841f0842106c14684d90b5e01fc34583d080ff01fc5c2408d8152002406f4067806a10a403d4059811a016402983330152017c273835f00cd023600d80a7006a0dec248805900a6107c32b86dd00f6106c02f853d1e8a10d480083d10b660a3c39680f9170a1a2416b883280b300d403d810b04e101360488fdd080e20da021c3fb0bd63f6c2d286730a16146c1cf839d06da07242128467036a09bc07c8e07038a08ec13b808d049500d602c83d10086005c02683e5014e106c21085af022200d202cc043009a0f942f580a7003605dc1fd8353055206c4054841b03d21ae46f440439fb605241e8804d07ca06c420f80a70036388c11e8e5906a6010c219848b0b62199420d832d08410136026822b054a016411d406f970a01fc07b405980b2056421a4059803601bc02c844680df0a2c166814f014e389411e8c9906a6037c1e8819108410166026801b002e01bc37586b100b20f442ff841a80b3027402c406f856e013615280a7003610fc03a841b095614f41a9802f0e5e1adc02680591fb60ec41e88157083e046c280405983d2006a026c01b059e07a201bc52f0a8a1e1414082cf0316398c41281f88063000c0b687ce800b188c00d80050232029c2ea809505ee0d840188d7301461ddc0508027006500c6311801b014e02546bb871b1986023c7a28068800b188c2eb85d5006201bc01b8005088e108402c85370b5e1cbc39586f118fa326c27581ed009a080415280f91ae636240d5836108b6076429184e4809b31f4210844708aa17542b0855f0a9215542c6828905220a5414b84350d2a10cc11180250e960f446b981b706ae005c139852104161922002c623003612442af804d052203cc0758d770e362ffc04d800481e70a44311801b036e005c04d835c809b188c00d85d7009a03e46c482c5062e0efc4bd404d89220134075c9af0f4e2622026c4911aee3efc38d81d917fe013466980171b0a262a037c06f06f6267c4d088c50e7224740dc8d76809b193c17240378062188c00d85c70bae009c1498323055a0b0c1f681e51db6397409e8333009900c62ea85610a9200c43118137004e00dc22a844707ca108402c841f0b3e16bc397872d0e560a341318c7d1df210041f684e909d60f441a9837503da03cc075818b086503ae39c80eb086900de01386230036124401b813b19a61cac31480fd1aee060c4a9413b935e23cc4aa87b5119504de00d8491026e10540b185f10e362ffc66989af11e61ddc44f403180de0dec4cf88ed118a147c018894f004e1ddc44c4137888e10fc1f2823700b104c605380ad012a156c04740419b0a023a008c5bd00820042095c4271fb9049648388d30062256a090c601114d02c6236845707e20f12045c0b10115036e3058db902c9003e241800e8153112406d80a88167175c2ed825b206101fe2eb85db0b7e12cc2d2812100ca01fc0594121896601d208fc2e70231047608e81188137033404d8448823b01a4053856d014104061e8841b0842040401a4029805213f2019c029006502ae01480aa80b700a402d40ed805203b208dc0290359046601489a4822f00a41bb411380520c92087c0290615042601482f0820b00a43ad41018052126207dc029035d03c60148fa081c300a424440df805211ea06dc02903d5036601486e081af00a43be40cd80520d8a065c0291dcd02fe01489b6817700a449340b980520d3a059c029096102be0148958815b00a44cd40a98052103a053c029080502960148904814700a447b40a18052228a04cc02913b9025601489b2811f00a44c740898052272a03cc52d0a8a0a0c00c83e70acd01d6044807508c2023a03ac07500f20b92047c02900ea3c2c373408980f201d400d855103760b9203cc01b00f2096c2a8407980ea006c233811300f101d600d807900ea384c00d83eb037a154422e80b317dd01d601480750f462fba03dc029074d01d600d8f5f1c2216042c3807500f3096c817407580363f7c184855080e300a4234406d80521e8a023c04702ad01a60148980809300a4467401b8052006c4d689a9195e01a4395401b805201b44ce89ad071201c44a889a90036226c2938211059625e200dc029135a0ccc036899d0712006c4bc80491942005a038c009003501b6014806d11de26b41c4801b0012254403886d7123d01c603688ef003600244a8828d029208f400b8473071201944c382f3135217ec799899280db00a44d6838900363c9c4a88149047a005c29280710daa01940368987113602b44d4897904223dac16f407180520e2400d8149047a005c29289ad00e201944c38579135101c60a4801b1e4e25442f5891f051e01c44c383fb1c5a034c1374071805226b40a482d5132616c41c485990255006e00d8f5f005202940388159003501c60148389135a231c4a880710052231c4a88213135a26a42d784d90a7e0e2400d897900ea11cc47782310cea1a6424582a71e16005a03ac0290036052403682d5014901c639f889a80db02541af401b8052006c17e8749133a) (ReplayFast.packedGroup 6 0x9400b801d0916011c5da83650053001c2238db50e362ffc66989ae804b17ac005852d0732308472c86df00aa164c2038409047200940e98d30803f0524206801f06b2308200fc40d06e5003e0a4840d00720d640078eeb0051003e00e800f02ae103401c835900360cc400f8029802e003c00e840d000e00c40198717006d007e20683991d2e396400f8b2d02ce00aa007c00b081a00e41ac8593029e351c01e8017022a0ccc003800901d2003c28d831300520c5c38b8214801f0024074800b081a00e41ac8593029e351c01e8017003a006c242848b001e00a201ec14f0bd60e6474b901b00ae077201cc01d0bd6001c005801b077a1c5c0ea8039066600f40ab80cd015231fc2cc8415035200b201ec333094900e60038717003a10347ee8017006600de0388039083500d639b801a8067006c1ef8f9b0e5e1cac35686291f72353c1f04031800e006c05485991a9e149439187250d5a18b40168fe11f62018c4ae402d8fa62522014c00700360d4c010c3df0835007600585eb003a008414983bc8043006c06c85eb003a0aa4206800d002e0084206800d002e17ac00e82a900510076016801d081a00346b78587002e146c253847f1a8a01c45e98020805b0074206800d002e3ecc24581b1005a008600d80070042114c1f0895d139e1664031402d803a103400680170053403c0804021800e24842d9897b0766006a00ec40d00030074005835f059a00346b780170bae006c0008021029a1584170842f005219a46d781690106081a014c14d0b0e169c2f58c55039e0a6c37f819b030a129c06340218baa002a000c01d00160d7c2c384070b26175c000827d03ca19a46d7864f02d217542d385d70bd605340cd856100ee006200ec00b06be161c2c9800d0bae17ac05b803118aa1bfc1718185003a06740b5401d8b0e164c00d801d01261c0c69880c6801b002c2eb85eb0a5a0e640d88055004216fc1548407106e00041ac803103420032010cfdd0a5a01540d8800b0b26161c20388370002068405c8359004203540a481670d75009e6c0854f00a1008629685eb0bae0e640d58763001b1b7c064400780d20034053801b0042005c0038fdb023202ac38d8cc30e4602542cb851f09ae02bc1a483dd0952012405683ed08ba362c01340078042005c053801b011e01a40038c390232040c055400780d2029c04785990036008400b800d015e177c05680d908a6001c08c8149025602fc08783cb01c62d541808c4b0d9100860538021023202ac1c9871b198600a4047806d180500a601081190726006c053800d01561c6c66186e9015a11741fc87230d5a1494057806d00d232ac1d4857706c236cc6c98049004f00cc05a4021814e149400680af0016006c01080c51ebe028c03480ad017e1fdc7144021814e006c0478d4f0e461ab40348fb90129003600681190042005c0148723004e01a2014c021002e003408c80a7001634746a7859b011e031405140278722029c00480e90bbe025460e821d014100860068119014e177c00d8c3903623f6c0ac8069015a028c0478029017602fc145829c801b051c00480e9003611b4013800d03fe041408e400d801203a423680270142083405385270036028c18f86010e4627ac034400b801a002c008c0090041002e008801b001601d4021800d006e05242558035090e2fac1c08bdd007e0e1c01e8bb306e6049c12d8bd520622dbc016856301ce2e9201ec00b001a052400d803701a617ac0a840378b0e3b0c18c80b3037a030402e403598423b0c17c82e4802300342d38075001612ac0a48043007a004400b8c21047a11ac2c381bb01ea04b435d8170802301d400584ab008600f42ed84510022003424580350036010418b804d03c604c401b81fd06ce01145c688bf084625f2020c525074614246e583d50e3601045ff81310fa640b2026c3170102045c09485990e2e011407281331bb225d201ec01100ea002c02184ab0292122c01a801b066602e401e823d002e01046e58d4f0101010600b871b17fe12dc0984011801a01d400584ab008636c417a870300b100360058043002208ec006804d002d003603a800b0956010c0068011047600f41a38157091600d400d8dcb0e362ffc19980db026100f603a800b006e02e2008c00d066601d400584ab0086122c01a801b067e004400b8525090610f40984011829217ac1cc8d7f00ae0ae420e83591df9003e00780110e3500360058149001a0c5c023400d80161294006401197fe0044089820d0a4a177c06b8f230132029407f80888023334c3f78996801b08ec0058035179e00347ee8f9f002e0e3c2888dcb0e461ab401a80170a4a08ac00d825b002240c41e983eb0ac602f41d58ba507362c62008c25b0a5e01d400584ab0292010c23581351fbe09042b3400d979e01d400584ab008617ac00d8593080e102423c8219056a1074066825b09be40c2005c01b001601bc03d400b806a01b400680170016010408c400b801a005c0368035001603846c2805a801b01ec574801b00ce002c0048079021608ec006817a801700d403d807515d2004446280ef118203a445f8205077e0ccc066800b0305004600d803500f601b4008805f00fe047c19c803d129101fe2418db90e5618a42fa85f1030613d44a781071295017e01a807b00da004402f80cd01b6))) (q (ReplayFast.packedGroup 5 0x1b6c1078efa803f0004164846d0012005c14785b3066e1f9c04b401d8002002400b8393001e0994164894d1296126c00686db0d5a1f5c1d6401b801200040358001001e099400d808f059203b407d401b8002003c13282c90c46005c035801100360dec1a980b1072616c424d800d0db21b7436587310842194c19984370151006e000806b059203b4000800f04ca0b2400d83930fd611bc0be86dd0e4a19dc4c4401b8002003c1328985049e267a00ac4410bc20d4c20d843f088e37a41c8853d0422301a007c00100160782006c3f308dd002e005800d00020b24025835312ea005c0358ca11321003600082c90159002e0008007037e002c00784d5001a0a14043400d8002001c0df800f09aa176c005822b174a0014006400f800200140038563174a002c11581bf032600365b781231765002e0008429054a001c11d806b002900260258000800f188c00040058966000600580051ebe0004002800a8003001c2f0800f0002005c1cc8fdb00120bf40d881591afe3d441d8835101de0fb4245844f1b721cb439581530c52003400d8907100e237200dc6010b36223c6cb88ac801b048448040098002005c7ed8fdd001211ac09c81350292003422f40098732002c2eb85eb0b02161c203819b0abe0dbc3bc4001800e00740048001003604bc6e5871b17fe0194709848b096e15ec29e802c80370004062800a80030004004801d001e007c38d8bff0035007e6bb89888037001c00d802d191e260a00dc01b006a3e6c4e240018bd6007c00082a8803f002c2df8009003a149400785d70bd6055c6e5871b17fe007c1a380c30042332c15a809f073a022a010c00f003a00240ab8dcb000e1c6c5ff84830042277c48381431155008600d84951ee611c200fc007024a0ee401a4009803a149400d800f000e053c00f800903623d4c2418cbb01d20c5c29f80dd1305002600f814f003a14940078007001203a422780210e5618a42fb85f1021a0c5c2b48eff090625cc2458ee507221fb444b4021806a32cc499401f803a002c2eb80070b5a1414252812f091600241998dcb201603a200ec353001e052400e8021000e006c1d180a9003e00d2010c00700360e8c00480e90a7e00bc00fc72f0d6e07a200ec27507a1003e00585d7001e00740a4801f004e005c0128029000e008400d4029800e006c24a85b10b3214940688da502ba0a2419986cb0caa3952013c00b004e05641984025932a0d9400d835309ee25d200fc00b0bae103400785bf0292007c0128017003a001c00d802b1dfe055c0188029092e12544e74031800e403c1b2844d176d00ae00585d7081a003c2df8149003e) (q (ReplayFast.packedGroup 4 0x20a46f5800f000a006c18b800b19ca000c2ed8db6801700141a3800b000700040038009074a024c0e384d5001e006c18b800509a200342ed8002801b0a4478e82bd0b9634c2005c01b001e0c5c6e340058012001c0068073000a0ebc78182aa800b000412d800d002201cc004800700360c5c0078005017203c43d687851c1e03d4116819700c2133a002c00d00360c5c002828118fe3104707400584b600340088009019a0004002800b00d608ac0398b631cee0e840d98b0d0046198c33381fd0cda1a045c581cb009e2de411f8b9a8023000428885190a160024003800f1dca014c0e38384801b001c0078011000e2ba400f800d0152007405c82b500290076054801f003a0056000841f0592002400a8016803b000421a800f04ca0f440038ae90012005c15a8373088e10840fd801d0865007e000800715d2003c1328009002e006c08b808f01760ad41b98095017e032c06681fb009200761b281ef171100360068021003e0072010c00100d6042200fc001000e2ba400782650012005c00d806b09720ad41b9899f01963caa00ec001001e09940358984801b000400480170a4a001c574800f04ca0b2403e801b0726007400f808113060ad424d800d1312230437a86da803f0004004801707261494164807d0b32007c48d849b001a) (ReplayFast.packedGroup 2 0x801b062e001400181610002003c1f480f5003100160018007001e0024000801704ca0dcc3a8400380360c5c007800505b600ec007801b062e001416d80090026003c00d8317000a0b6c00180850031000e000800700120e9404981c709aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21197 : (runProg 6 (evenMask 217) (s21197,get4 s21197 0) p21197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h96 h103 h110 h116 h120 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u120 (R u116 Z2697 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2703 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2709 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2710 116) 120) 124)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s21197 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4508,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R (R Z5855 u114 114) u115 115),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u121 Z2121 121),(R Z3209 u110 110)⟩,⟨⟨(R Z250 u14 14),Z4730,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u120 Z1212 120),Z6378,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R Z2342 u110 110),Z3548⟩,⟨⟨(R Z515 u15 15),(R Z5363 u103 103),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1453,(R (R (R Z6880 u46 46) u64 64) u110 110),Z1453,Z1453⟩,(R u53 Z2732 53),Z3806⟩,⟨⟨(R u79 Z735 79),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R Z1817 u103 103) u115 115),(R (R (R Z7563 u46 46) u64 64) u110 110),(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,(R u121 Z2933 121),(R Z4270 u103 103)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4550 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),Z6062,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2185 u110 110),(R u120 Z3304 120)⟩,⟨⟨(R Z330 u103 103),(R (R Z5125 u32 32) u96 96),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u121 Z1280 121),Z6458,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2428,Z3620⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5437 u32 32) u96 96) u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1531,(R Z7052 u64 64),Z1531,Z1531⟩,(R u53 Z2759 53),Z3876⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5627 u32 32) u96 96) u115 115),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1919 u103 103),(R Z7677 u64 64),(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u57 Z2956 57),Z4336⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4596,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1116,(R (R Z6154 u46 46) u110 110),Z1116,Z1116⟩,Z2228,Z3380⟩,⟨⟨(R u68 Z373 68),(R (R Z5237 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1335,Z6578,Z1335,Z1335⟩,(R Z2479 u64 64),Z3707⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5498 u114 114),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1592,(R (R Z7261 u46 46) u110 110),Z1592,Z1592⟩,(R u53 Z2822 53),(R Z4146 u103 103)⟩,⟨⟨(R u79 Z791 79),(R (R Z5693 u114 114) u115 115),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1982,(R (R (R Z7765 u46 46) u64 64) u110 110),Z1982,Z1982⟩,(R u121 Z3037 121),Z4420⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u84 84) u100 100),Z4648,(R (R (R u68 Z174 68) u84 84) u100 100),(R (R (R u68 Z174 68) u84 84) u100 100)⟩,⟨Z1155,Z6294,Z1155,Z1155⟩,(R u124 Z2278 124),Z3469⟩,⟨⟨(R u65 Z428 65),(R (R Z5327 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,Z6678,Z1390,Z1390⟩,(R Z2581 u52 52),Z3758⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5587 u32 32) u96 96) u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1712,(R (R Z7449 u46 46) u110 110),Z1712,Z1712⟩,(R u120 (R u116 Z2903 116) 120),(R (R Z4204 u32 32) u96 96)⟩,⟨⟨Z885,Z5759,Z885,Z885⟩,⟨(R Z2055 u56 56),(R (R Z7833 u46 46) u110 110),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 (R u53 Z3116 53) 57),(R (R (R Z4450 u32 32) u96 96) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4516 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),Z5970,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u121 Z2128 121),(R Z3234 u64 64)⟩,⟨⟨(R u78 Z262 78),(R (R Z5075 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1235,(R Z6398 u64 64),Z1235,Z1235⟩,Z2347,Z3575⟩,⟨⟨(R u79 Z531 79),(R Z5376 u114 114),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1473,Z6934,Z1473,Z1473⟩,(R u117 Z2738 117),Z3833⟩,⟨⟨(R u79 Z739 79),(R (R (R Z5611 u32 32) u96 96) u114 114),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u4 Z1831 4),Z7597,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2938 121),Z4280⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4558,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1070,(R (R Z6086 u46 46) u110 110),Z1070,Z1070⟩,Z2189,Z3331⟩,⟨⟨(R u4 Z340 4),(R Z5147 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1300,(R (R Z6478 u46 46) u110 110),Z1300,Z1300⟩,Z2439,Z3651⟩,⟨⟨(R u68 Z574 68),(R Z5443 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u78 Z1536 78),(R Z7106 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u53 Z2763 53),Z3881⟩,⟨⟨(R u79 Z756 79),(R (R (R Z5633 u32 32) u96 96) u115 115),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R Z1945 u46 46),Z7713,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2978 121),Z4364⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4604 u115 115),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1124,Z6174,Z1124,Z1124⟩,Z2238,Z3390⟩,⟨⟨Z384,(R (R (R Z5241 u32 32) u96 96) u114 114),Z384,Z384⟩,⟨Z1339,(R (R Z6614 u46 46) u110 110),Z1339,Z1339⟩,Z2498,Z3718⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1597,(R (R Z7287 u46 46) u110 110),Z1597,Z1597⟩,(R u120 (R u116 Z2890 116) 120),Z4156⟩,⟨⟨Z811,(R Z5715 u103 103),Z811,Z811⟩,⟨Z1990,(R Z7786 u64 64),Z1990,Z1990⟩,(R u124 Z3084 124),(R (R (R Z4428 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4668,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1163,Z6322,Z1163,Z1163⟩,(R u124 Z2287 124),Z3475⟩,⟨⟨(R Z461 u14 14),(R (R Z5342 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1394,(R (R (R Z6700 u46 46) u64 64) u110 110),Z1394,Z1394⟩,(R Z2634 u52 52),Z3763⟩,⟨⟨(R u78 Z690 78),(R (R Z5591 u32 32) u96 96),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1735,(R Z7478 u64 64),Z1735,Z1735⟩,(R u57 Z2914 57),Z4216⟩,⟨⟨(R Z915 u114 114),Z5794,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u120 Z2076 120),(R (R Z7843 u46 46) u110 110),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u121 (R u117 Z3142 117) 121),(R (R Z4464 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4524 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1032 53),Z6002,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R Z2157 u46 46),Z3259⟩,⟨⟨(R u78 Z274 78),(R (R Z5102 u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 Z1265 121),Z6418,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2404,Z3586⟩,⟨⟨Z543,(R Z5407 u114 114),Z543,Z543⟩,⟨Z1497,(R Z7021 u64 64),Z1497,Z1497⟩,(R u117 Z2744 117),Z3841⟩,⟨⟨(R u79 Z744 79),(R (R Z5617 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u53 Z1874 53),(R (R Z7619 u46 46) u110 110),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2943 121),Z4310⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4572 u115 115),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1093,Z6114,Z1093,Z1093⟩,Z2198,Z3352⟩,⟨⟨(R u4 Z347 4),Z5158,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1311,Z6510,Z1311,Z1311⟩,(R Z2448 u103 103),Z3680⟩,⟨⟨(R u68 Z583 68),(R Z5463 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1548 u96 96),(R Z7157 u64 64),(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u117 Z2787 117),Z3885⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R (R Z5641 u32 32) u96 96) u114 114),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1963,(R (R Z7727 u46 46) u110 110),Z1963,Z1963⟩,(R u57 Z3011 57),(R (R Z4372 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4620,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1128,Z6210,Z1128,Z1128⟩,Z2242,Z3417⟩,⟨⟨(R u1 Z395 1),(R (R Z5263 u103 103) u115 115),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1349,(R (R Z6638 u46 46) u110 110),Z1349,Z1349⟩,(R Z2504 u110 110),Z3727⟩,⟨⟨(R u79 Z637 79),(R (R Z5514 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u1 Z1663 1),(R (R Z7339 u46 46) u110 110),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 Z2894 120),(R Z4170 u115 115)⟩,⟨⟨(R u65 Z845 65),(R Z5723 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2003,(R (R Z7799 u46 46) u110 110),Z2003,Z2003⟩,(R u124 (R u116 Z3092 116) 124),(R (R Z4436 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4676 u114 114) u115 115),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1178,Z6338,Z1178,Z1178⟩,(R Z2318 u46 46),Z3501⟩,⟨⟨(R u78 Z472 78),(R (R (R Z5346 u32 32) u96 96) u114 114),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6781,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,(R u53 Z2722 53),Z3780⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5597 u32 32) u96 96),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1763 u114 114),Z7492,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u57 Z2920 57),(R Z4232 u114 114)⟩,⟨⟨Z938,(R Z5805 u114 114),Z938,Z938⟩,(R u57 Z2089 57),(R (R Z3179 u46 46) u64 64),(R (R Z4468 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4532 u103 103) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),(R Z6026 u64 64),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2177,(R u124 Z3296 124)⟩,⟨⟨(R Z303 u15 15),(R (R Z5119 u32 32) u96 96),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1274 121),(R (R Z6434 u46 46) u110 110),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2412,Z3594⟩,⟨⟨(R u4 Z554 4),(R (R Z5433 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1505,(R (R (R Z7033 u46 46) u64 64) u110 110),Z1505,Z1505⟩,(R u117 Z2749 117),Z3868⟩,⟨⟨(R u79 Z748 79),(R (R Z5623 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u117 Z1905 117),(R Z7642 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2952 57),(R (R Z4320 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4588,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1108,Z6134,Z1108,Z1108⟩,Z2219,Z3372⟩,⟨⟨(R u68 Z361 68),(R (R Z5209 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1322,Z6534,Z1322,Z1322⟩,Z2463,Z3686⟩,⟨⟨(R u68 Z590 68),Z5474,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1568,(R (R Z7184 u46 46) u110 110),Z1568,Z1568⟩,(R u53 Z2818 53),Z4134⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5652 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1973,(R (R Z7750 u46 46) u110 110),Z1973,Z1973⟩,(R u57 Z3015 57),Z4390⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4632 u115 115),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1137,Z6254,Z1137,Z1137⟩,(R Z2268 u60 60),Z3425⟩,⟨⟨(R u65 Z421 65),Z5285,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1365,(R (R Z6658 u46 46) u110 110),Z1365,Z1365⟩,(R u57 (R u53 Z2518 53) 57),Z3737⟩,⟨⟨(R u79 Z641 79),(R (R Z5520 u32 32) u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1694 65),(R (R (R Z7394 u46 46) u64 64) u110 110),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u120 (R u116 Z2898 116) 120),Z4188⟩,⟨⟨Z864,(R Z5736 u103 103),Z864,Z864⟩,⟨Z2041,(R Z7822 u64 64),Z2041,Z2041⟩,(R u124 Z3097 124),(R (R Z4444 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4692 u114 114),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1182,Z6358,Z1182,Z1182⟩,Z2332,Z3538⟩,⟨⟨(R u78 Z485 78),(R Z5352 u103 103),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u124 Z1436 124),(R (R Z6852 u46 46) u110 110),(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R u53 Z2726 53),Z3787⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R (R Z5601 u32 32) u96 96) u103 103),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1787,(R (R Z7535 u46 46) u110 110),Z1787,Z1787⟩,(R u57 Z2927 57),Z4252⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z5821,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,(R u121 Z2112 121),(R Z3183 u46 46),Z4480⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4510,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R (R Z5856 u114 114) u115 115),(R u4 Z978 4),(R u4 Z978 4)⟩,(R u121 Z2123 121),Z3211⟩,⟨⟨(R Z254 u14 14),Z4731,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u120 Z1218 120),Z6382,(R u120 Z1218 120),(R u120 Z1218 120)⟩,(R Z2344 u110 110),Z3550⟩,⟨⟨(R Z518 u15 15),(R Z5371 u103 103),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1469,(R Z6900 u64 64),Z1469,Z1469⟩,(R u53 Z2735 53),Z3808⟩,⟨⟨(R u79 Z736 79),(R (R Z5608 u32 32) u96 96),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u4 Z1822 4),(R Z7577 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u121 Z2934 121),(R Z4272 u103 103)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4552 u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),Z6074,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2186,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z334,(R (R Z5126 u32 32) u96 96),Z334,Z334⟩,⟨Z1282,Z6466,Z1282,Z1282⟩,(R u79 Z2431 79),Z3629⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5438 u32 32) u96 96) u115 115),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u78 Z1532 78),(R Z7067 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u53 Z2760 53),Z3877⟩,⟨⟨(R u79 Z753 79),(R (R Z5630 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1924,(R (R Z7682 u46 46) u110 110),Z1924,Z1924⟩,(R u124 (R u121 Z2973 121) 124),Z4342⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4598 u114 114),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1119,Z6158,Z1119,Z1119⟩,Z2233,Z3382⟩,⟨⟨(R u68 Z377 68),(R (R Z5238 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1336,Z6582,Z1336,Z1336⟩,Z2485,Z3710⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z5502 u115 115),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u79 Z1593 79),(R (R Z7274 u46 46) u110 110),(R u79 Z1593 79),(R u79 Z1593 79)⟩,(R u120 (R u117 Z2834 117) 120),Z4150⟩,⟨⟨(R u79 Z793 79),(R Z5697 u114 114),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1984,(R (R Z7772 u46 46) u110 110),Z1984,Z1984⟩,(R u121 Z3038 121),(R (R Z4422 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,(R Z4650 u114 114),Z175,Z175⟩,⟨Z1158,Z6302,Z1158,Z1158⟩,(R u124 Z2280 124),Z3470⟩,⟨⟨Z436,(R Z5329 u103 103),Z436,Z436⟩,⟨Z1391,(R Z6686 u64 64),Z1391,Z1391⟩,(R Z2582 u52 52),Z3759⟩,⟨⟨(R u78 Z684 78),(R (R Z5588 u32 32) u96 96),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1724,(R (R Z7457 u46 46) u110 110),Z1724,Z1724⟩,(R u120 (R u116 Z2904 116) 120),(R Z4210 u103 103)⟩,⟨⟨Z895,Z5766,Z895,Z895⟩,⟨(R Z2056 u56 56),(R (R Z7837 u46 46) u110 110),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u57 (R u53 Z3122 53) 57),(R (R (R Z4452 u32 32) u96 96) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4518 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z5978,Z1023,Z1023⟩,Z2131,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z263 78),Z5076,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1239 57),Z6402,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2401,Z3577⟩,⟨⟨(R u79 Z532 79),(R Z5377 u115 115),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1476,(R (R Z6942 u46 46) u110 110),Z1476,Z1476⟩,(R u117 Z2740 117),Z3835⟩,⟨⟨(R u79 Z740 79),(R (R (R Z5612 u32 32) u96 96) u115 115),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u4 Z1833 4),(R (R Z7601 u46 46) u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2939 121),Z4282⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4566 u114 114),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,(R Z6098 u64 64),Z1076,Z1076⟩,Z2194,Z3335⟩,⟨⟨(R u4 Z341 4),Z5148,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1302,(R Z6490 u64 64),Z1302,Z1302⟩,(R u79 Z2440 79),Z3671⟩,⟨⟨(R u68 Z577 68),Z5446,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u78 Z1543 78),(R Z7127 u64 64),(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u120 (R u117 Z2781 117) 120),Z3882⟩,⟨⟨(R u79 Z757 79),(R (R Z5636 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1948 u46 46),(R (R Z7719 u46 46) u110 110),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2979 121),Z4366⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4614,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1125,Z6182,Z1125,Z1125⟩,Z2239,Z3412⟩,⟨⟨Z387,(R (R (R Z5242 u32 32) u96 96) u115 115),Z387,Z387⟩,⟨Z1340,(R Z6626 u64 64),Z1340,Z1340⟩,Z2500,Z3719⟩,⟨⟨(R u78 Z631 78),(R (R Z5511 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u79 Z1598 79),(R (R (R Z7289 u46 46) u64 64) u110 110),(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R u120 (R u116 Z2891 116) 120),Z4158⟩,⟨⟨(R u1 Z814 1),(R Z5716 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1995,(R (R Z7787 u46 46) u110 110),Z1995,Z1995⟩,(R u124 (R u116 Z3086 116) 124),(R (R Z4430 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z192 1),Z4670,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1172,Z6326,Z1172,Z1172⟩,(R Z2290 u100 100),Z3488⟩,⟨⟨(R Z462 u14 14),(R (R Z5343 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1396,(R Z6706 u64 64),Z1396,Z1396⟩,(R Z2635 u52 52),Z3775⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5592 u32 32) u96 96) u114 114),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1743,(R (R Z7479 u46 46) u110 110),Z1743,Z1743⟩,(R u57 Z2916 57),Z4220⟩,⟨⟨(R (R Z916 u84 84) u114 114),Z5795,(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R (R Z7845 u46 46) u64 64) u110 110),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,(R u121 (R u117 Z3148 117) 121),(R (R Z4465 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4526 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),Z6006,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z2159 u46 46),Z3263⟩,⟨⟨Z277,(R (R Z5115 u32 32) u96 96),Z277,Z277⟩,⟨(R u121 Z1268 121),Z6422,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2406,Z3589⟩,⟨⟨Z546,(R (R Z5418 u32 32) u96 96),Z546,Z546⟩,⟨Z1498,(R (R Z7023 u46 46) u110 110),Z1498,Z1498⟩,(R u117 Z2745 117),Z3854⟩,⟨⟨(R u79 Z745 79),(R (R Z5618 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u53 Z1879 53),(R Z7622 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2944 121),Z4312⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4582,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1098,Z6118,Z1098,Z1098⟩,Z2207,Z3353⟩,⟨⟨(R u4 Z351 4),Z5164,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1313,Z6514,Z1313,Z1313⟩,Z2454,Z3682⟩,⟨⟨(R u68 Z586 68),Z5464,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1553,(R Z7162 u64 64),Z1553,Z1553⟩,(R u117 Z2788 117),Z3886⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z5642 u32 32) u96 96) u114 114),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1966,(R (R (R Z7729 u46 46) u64 64) u110 110),Z1966,Z1966⟩,(R u57 Z3012 57),(R Z4378 u103 103)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4622,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1129,Z6214,Z1129,Z1129⟩,Z2243,Z3418⟩,⟨⟨(R u1 Z398 1),Z5268,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z6642,Z1358,Z1358⟩,Z2505,Z3729⟩,⟨⟨(R u79 Z638 79),(R (R (R Z5515 u32 32) u96 96) u114 114),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1680,(R (R Z7349 u46 46) u110 110),Z1680,Z1680⟩,(R u120 Z2895 120),(R Z4172 u115 115)⟩,⟨⟨(R u65 Z849 65),(R Z5724 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2030,(R (R Z7812 u46 46) u110 110),Z2030,Z2030⟩,(R u124 (R u116 Z3093 116) 124),(R (R Z4438 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4689 u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1179,(R Z6346 u64 64),Z1179,Z1179⟩,(R Z2319 u46 46),Z3503⟩,⟨⟨(R u78 Z473 78),(R (R (R Z5347 u32 32) u96 96) u115 115),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1423,(R (R Z6789 u46 46) u110 110),Z1423,Z1423⟩,(R u53 Z2723 53),Z3782⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R (R Z5598 u32 32) u96 96) u103 103),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z7500 u64 64),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u57 Z2921 57),(R Z4236 u115 115)⟩,⟨⟨Z954,(R Z5809 u115 115),Z954,Z954⟩,(R u57 Z2095 57),(R Z3180 u64 64),(R Z4470 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4534 u103 103) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),Z6030,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2178,(R u120 Z3298 120)⟩,⟨⟨(R Z306 u15 15),(R (R Z5120 u32 32) u96 96),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 Z1276 121),Z6438,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2413,Z3595⟩,⟨⟨(R u4 Z555 4),(R (R Z5434 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1507,(R Z7035 u64 64),Z1507,Z1507⟩,(R u117 Z2751 117),Z3873⟩,⟨⟨(R u79 Z749 79),(R (R Z5624 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u117 Z1907 117),(R (R Z7656 u46 46) u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2953 57),(R Z4326 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4590,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1110,Z6142,Z1110,Z1110⟩,Z2220,Z3373⟩,⟨⟨(R u68 Z366 68),(R (R Z5222 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1326,Z6546,Z1326,Z1326⟩,Z2472,Z3691⟩,⟨⟨(R u68 Z592 68),(R Z5476 u115 115),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1571,Z7191,Z1571,Z1571⟩,(R u53 Z2819 53),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z5656 u103 103),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R Z1974 u110 110),(R (R Z7755 u46 46) u110 110),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u124 (R u121 Z3026 121) 124),(R Z4398 u114 114)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4642,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1141,Z6270,Z1141,Z1141⟩,Z2269,Z3427⟩,⟨⟨(R u65 Z422 65),(R (R Z5314 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,Z6662,Z1375,Z1375⟩,(R u57 (R u53 Z2524 53) 57),Z3738⟩,⟨⟨(R u78 Z679 78),Z5542,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1698 65),(R (R Z7419 u46 46) u110 110),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u120 Z2899 120),Z4190⟩,⟨⟨Z869,(R Z5737 u103 103),Z869,Z869⟩,⟨Z2045,(R (R Z7827 u46 46) u110 110),Z2045,Z2045⟩,(R u124 (R u116 Z3098 116) 124),(R (R (R Z4445 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨Z225,(R Z4704 u115 115),Z225,Z225⟩,⟨(R Z1203 u32 32),Z6362,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2334,Z3540⟩,⟨⟨Z490,Z5355,Z490,Z490⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z6862 u64 64),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,(R u53 Z2727 53),Z3789⟩,⟨⟨(R u79 Z732 79),(R (R (R (R Z5602 u32 32) u96 96) u103 103) u114 114),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z7538 u64 64),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u57 Z2929 57),Z4258⟩,⟨⟨(R (R Z968 u84 84) u115 115),Z5822,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,(R u121 Z2115 121),(R (R Z3184 u46 46) u64 64),(R Z4492 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4512,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R Z5868 u115 115),(R u4 Z982 4),(R u4 Z982 4)⟩,(R u121 Z2125 121),(R Z3232 u64 64)⟩,⟨⟨(R u78 Z256 78),Z4732,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u120 Z1224 120),(R (R Z6386 u46 46) u110 110),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R Z2345 u110 110),Z3566⟩,⟨⟨(R u79 Z525 79),(R Z5372 u103 103),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1470,Z6904,Z1470,Z1470⟩,(R u53 Z2736 53),Z3823⟩,⟨⟨(R u79 Z737 79),(R (R Z5609 u32 32) u96 96),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u4 Z1825 4),Z7579,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 Z2936 121),Z4274⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4554,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),Z6078,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2187 u110 110),Z3321⟩,⟨⟨(R u4 Z335 4),Z5131,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,Z6470,Z1288,Z1288⟩,(R u79 Z2434 79),Z3633⟩,⟨⟨(R u4 Z564 4),(R (R Z5441 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1533,Z7071,Z1533,Z1533⟩,(R u53 Z2761 53),Z3878⟩,⟨⟨(R u79 Z754 79),(R (R Z5631 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1931,(R (R (R Z7684 u46 46) u64 64) u110 110),Z1931,Z1931⟩,(R u124 (R u121 Z2975 121) 124),(R Z4346 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4600 u114 114),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1121,(R Z6166 u64 64),Z1121,Z1121⟩,Z2236,Z3384⟩,⟨⟨(R u68 Z378 68),(R (R Z5239 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1337,Z6590,Z1337,Z1337⟩,Z2489,Z3712⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z5508,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u79 Z1595 79),(R (R Z7279 u46 46) u110 110),(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R u120 (R u117 Z2836 117) 120),Z4152⟩,⟨⟨(R u78 Z797 78),(R Z5708 u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1985,(R (R Z7778 u46 46) u110 110),Z1985,Z1985⟩,(R u121 Z3041 121),(R (R Z4424 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4652 u114 114),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1160,Z6310,Z1160,Z1160⟩,Z2281,Z3471⟩,⟨⟨Z440,(R (R Z5340 u32 32) u96 96),Z440,Z440⟩,⟨Z1392,(R (R Z6690 u46 46) u110 110),Z1392,Z1392⟩,(R Z2583 u52 52),Z3760⟩,⟨⟨(R u78 Z686 78),(R (R Z5589 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1729,(R (R Z7464 u46 46) u110 110),Z1729,Z1729⟩,(R u120 Z2905 120),(R Z4212 u103 103)⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5781 u115 115),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u120 Z2070 120),(R (R (R Z7839 u46 46) u64 64) u110 110),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4461 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4520 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),Z5982,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2136,Z3237⟩,⟨⟨(R u78 Z268 78),(R Z5077 u103 103),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 Z1242 57),Z6410,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2402,Z3583⟩,⟨⟨Z535,Z5381,Z535,Z535⟩,⟨Z1495,(R (R Z7005 u46 46) u110 110),Z1495,Z1495⟩,(R u117 Z2741 117),Z3837⟩,⟨⟨(R u79 Z741 79),(R (R Z5615 u32 32) u96 96),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u4 Z1836 4),(R Z7604 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2941 121),(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4568 u114 114),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,Z6106,Z1088,Z1088⟩,Z2195,Z3337⟩,⟨⟨(R u4 Z345 4),(R Z5152 u115 115),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1305,Z6494,Z1305,Z1305⟩,(R u79 Z2443 79),Z3675⟩,⟨⟨(R u68 Z580 68),Z5447,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u78 Z1545 78),(R (R Z7133 u46 46) u110 110),(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u120 (R u117 Z2782 117) 120),Z3883⟩,⟨⟨Z758,(R (R Z5637 u32 32) u96 96),Z758,Z758⟩,⟨(R Z1949 u46 46),(R Z7722 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2982 121),Z4368⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4616,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1126,Z6194,Z1126,Z1126⟩,Z2240,Z3413⟩,⟨⟨(R u1 Z389 1),(R (R Z5245 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z6630,Z1341,Z1341⟩,(R Z2501 u110 110),Z3721⟩,⟨⟨(R u78 Z633 78),(R (R Z5512 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u79 Z1599 79),(R Z7291 u64 64),(R u79 Z1599 79),(R u79 Z1599 79)⟩,(R u120 (R u116 Z2892 116) 120),Z4160⟩,⟨⟨(R u65 Z840 65),(R Z5717 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1998,(R (R Z7791 u46 46) u110 110),Z1998,Z1998⟩,(R u124 (R u116 Z3087 116) 124),(R (R Z4432 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4671,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1176,Z6330,Z1176,Z1176⟩,Z2295,Z3489⟩,⟨⟨(R Z466 u14 14),(R (R Z5344 u32 32) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1397,Z6716,Z1397,Z1397⟩,Z2639,Z3776⟩,⟨⟨(R u78 Z695 78),(R (R (R Z5593 u32 32) u96 96) u115 115),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z7483 u46 46) u110 110),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u57 Z2917 57),Z4222⟩,⟨⟨Z917,Z5800,Z917,Z917⟩,⟨Z2083,(R Z7847 u64 64),Z2083,Z2083⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z4466 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4528 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1041 53),(R (R Z6014 u46 46) u110 110),(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R Z2161 u46 46),(R u120 Z3292 120)⟩,⟨⟨Z281,(R (R (R Z5116 u32 32) u96 96) u103 103),Z281,Z281⟩,⟨(R u121 Z1270 121),Z6426,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2407,Z3591⟩,⟨⟨(R u4 Z548 4),(R (R Z5431 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1499,(R Z7026 u64 64),Z1499,Z1499⟩,(R u117 Z2747 117),Z3861⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5619 u32 32) u96 96) u114 114),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u53 Z1885 53),(R (R Z7627 u46 46) u110 110),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2945 121),Z4314⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4584,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1100,Z6126,Z1100,Z1100⟩,Z2210,Z3355⟩,⟨⟨(R u4 Z352 4),(R Z5186 u115 115),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1314,(R (R Z6518 u46 46) u110 110),Z1314,Z1314⟩,Z2459,Z3683⟩,⟨⟨(R u68 Z587 68),Z5471,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1564,(R (R Z7167 u46 46) u110 110),Z1564,Z1564⟩,(R u117 Z2789 117),Z4122⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z5645 u32 32) u96 96) u115 115),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R Z1971 u110 110),(R (R Z7744 u46 46) u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z3013 57),Z4382⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4626 u114 114),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1134,(R (R Z6218 u46 46) u110 110),Z1134,Z1134⟩,(R Z2266 u60 60),Z3422⟩,⟨⟨(R u65 Z415 65),Z5275,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1363,(R Z6650 u64 64),Z1363,Z1363⟩,(R Z2506 u110 110),Z3733⟩,⟨⟨(R u79 Z639 79),(R (R (R Z5516 u32 32) u96 96) u115 115),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u65 Z1689 65),(R (R Z7379 u46 46) u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u120 (R u116 Z2896 116) 120),Z4186⟩,⟨⟨(R u65 Z851 65),(R Z5725 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2032,(R (R (R Z7814 u46 46) u64 64) u110 110),Z2032,Z2032⟩,(R u124 (R u116 Z3095 116) 124),(R (R Z4440 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4690 u114 114),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1180,Z6350,Z1180,Z1180⟩,(R Z2320 u46 46),Z3530⟩,⟨⟨(R u78 Z478 78),(R (R Z5350 u32 32) u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u124 Z1424 124),(R (R Z6825 u46 46) u110 110),(R u124 Z1424 124),(R u124 Z1424 124)⟩,(R u53 Z2724 53),Z3784⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R (R Z5599 u32 32) u96 96) u103 103),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1765,(R (R Z7527 u46 46) u110 110),Z1765,Z1765⟩,(R u57 Z2922 57),Z4248⟩,⟨⟨(R Z964 u84 84),Z5816,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u57 Z2100 57),(R (R Z3181 u46 46) u64 64),(R Z4472 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4536 u103 103) u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),Z6034,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R Z2183 u110 110),(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨(R u79 Z315 79),(R (R (R Z5121 u32 32) u96 96) u114 114),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u121 Z1277 121),(R Z6446 u64 64),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2415,Z3596⟩,⟨⟨(R u4 Z557 4),(R (R Z5435 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1509,Z7038,Z1509,Z1509⟩,(R u117 Z2752 117),Z3874⟩,⟨⟨(R u79 Z750 79),(R (R Z5625 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u117 Z1914 117),(R (R Z7663 u46 46) u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2954 57),(R Z4328 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4592,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1113,Z6146,Z1113,Z1113⟩,Z2222,Z3375⟩,⟨⟨(R u68 Z367 68),(R (R Z5235 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1328,(R (R Z6554 u46 46) u110 110),Z1328,Z1328⟩,(R (R Z2475 u46 46) u64 64),Z3692⟩,⟨⟨Z599,Z5481,Z599,Z599⟩,⟨Z1590,(R (R Z7198 u46 46) u110 110),Z1590,Z1590⟩,(R u53 Z2820 53),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R (R Z5658 u103 103) u115 115),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R Z1975 u110 110),(R (R Z7759 u46 46) u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u124 (R u121 Z3028 121) 124),Z4414⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4644,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1143,(R (R Z6278 u46 46) u110 110),Z1143,Z1143⟩,(R u124 Z2271 124),Z3441⟩,⟨⟨(R u65 Z424 65),Z5317,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,(R Z6670 u64 64),Z1388,Z1388⟩,(R u121 (R u117 Z2550 117) 121),Z3739⟩,⟨⟨(R u78 Z680 78),(R Z5553 u114 114),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1700 65),(R (R Z7430 u46 46) u110 110),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u120 Z2901 120),Z4198⟩,⟨⟨Z879,(R (R Z5742 u103 103) u114 114),Z879,Z879⟩,⟨Z2052,(R (R (R Z7829 u46 46) u64 64) u110 110),Z2052,Z2052⟩,(R u124 Z3101 124),(R (R (R Z4446 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨Z228,(R Z4706 u115 115),Z228,Z228⟩,⟨(R (R Z1207 u32 32) u56 56),Z6366,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,Z2336,Z3545⟩,⟨⟨Z493,Z5356,Z493,Z493⟩,⟨Z1447,(R Z6873 u64 64),Z1447,Z1447⟩,(R u53 Z2728 53),Z3801⟩,⟨⟨(R u79 Z733 79),(R (R (R (R Z5603 u32 32) u96 96) u103 103) u115 115),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R (R Z1814 u100 100) u103 103) u115 115),(R (R Z7542 u46 46) u110 110),(R (R (R Z1814 u100 100) u103 103) u115 115),(R (R (R Z1814 u100 100) u103 103) u115 115)⟩,(R u121 Z2930 121),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨(R Z969 u115 115),Z5837,(R Z969 u115 115),(R Z969 u115 115)⟩,(R u121 Z2117 121),(R Z3205 u110 110),(R Z4496 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4514 u103 103),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z984 4),Z5903,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u121 Z2126 121),(R Z3233 u64 64)⟩,⟨⟨Z257,(R (R Z5060 u32 32) u96 96),Z257,Z257⟩,⟨(R (R Z1229 u84 84) u96 96),Z6390,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R Z2346 u110 110),Z3572⟩,⟨⟨(R u79 Z526 79),Z5373,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1471,(R (R Z6928 u46 46) u110 110),Z1471,Z1471⟩,(R u117 Z2737 117),Z3830⟩,⟨⟨(R u79 Z738 79),(R (R Z5610 u32 32) u96 96),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u4 Z1827 4),(R Z7587 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u121 Z2937 121),Z4278⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4556,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),Z6082,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2188 u110 110),Z3323⟩,⟨⟨(R u4 Z339 4),(R Z5138 u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1299,Z6474,Z1299,Z1299⟩,(R u79 Z2437 79),Z3641⟩,⟨⟨(R u4 Z566 4),(R (R Z5442 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u78 Z1534 78),Z7098,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u53 Z2762 53),Z3880⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5632 u32 32) u96 96) u114 114),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1937,(R (R Z7708 u46 46) u110 110),Z1937,Z1937⟩,(R u124 (R u121 Z2976 121) 124),(R Z4350 u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4602 u115 115),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1123,Z6170,Z1123,Z1123⟩,Z2237,Z3385⟩,⟨⟨(R u68 Z379 68),(R (R Z5240 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1338,(R Z6598 u64 64),Z1338,Z1338⟩,Z2497,Z3713⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R (R Z5509 u32 32) u96 96),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u79 Z1596 79),(R Z7282 u64 64),(R u79 Z1596 79),(R u79 Z1596 79)⟩,(R u117 Z2847 117),Z4154⟩,⟨⟨(R u78 Z799 78),(R (R Z5712 u103 103) u115 115),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1986,(R Z7781 u64 64),Z1986,Z1986⟩,(R u124 (R u116 Z3083 116) 124),(R (R (R Z4426 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4656 u115 115),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1161,Z6314,Z1161,Z1161⟩,(R u124 Z2284 124),Z3472⟩,⟨⟨Z450,(R (R (R Z5341 u32 32) u96 96) u103 103),Z450,Z450⟩,⟨Z1393,(R (R (R Z6698 u46 46) u64 64) u110 110),Z1393,Z1393⟩,Z2585,Z3762⟩,⟨⟨(R u78 Z689 78),(R (R Z5590 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1734,(R (R Z7475 u46 46) u110 110),Z1734,Z1734⟩,(R u120 Z2909 120),Z4214⟩,⟨⟨(R (R Z914 u84 84) u114 114),(R Z5782 u115 115),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R u120 Z2072 120),(R Z7841 u64 64),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 (R u117 Z3136 117) 121),(R (R Z4462 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4522 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1030 53),Z5990,(R u53 Z1030 53),(R u53 Z1030 53)⟩,Z2151,Z3258⟩,⟨⟨(R u78 Z269 78),(R (R Z5089 u32 32) u96 96),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u57 Z1248 57),Z6414,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2403,Z3585⟩,⟨⟨(R u79 Z538 79),Z5402,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1496,(R (R Z7018 u46 46) u110 110),Z1496,Z1496⟩,(R u117 Z2742 117),Z3839⟩,⟨⟨(R u79 Z743 79),(R (R Z5616 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,(R Z7617 u64 64),Z1871,Z1871⟩,(R u121 Z2942 121),(R Z4296 u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4570 u115 115),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1090,Z6110,Z1090,Z1090⟩,Z2196,Z3341⟩,⟨⟨(R u4 Z346 4),Z5156,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1310,Z6498,Z1310,Z1310⟩,(R u79 Z2446 79),Z3677⟩,⟨⟨(R u68 Z581 68),Z5453,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u78 Z1546 78),(R (R Z7141 u46 46) u110 110),(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u120 (R u117 Z2783 117) 120),Z3884⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R (R Z5638 u32 32) u96 96) u114 114) u115 115),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1954,Z7724,Z1954,Z1954⟩,(R u57 Z3010 57),(R (R Z4370 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4618,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1127,Z6206,Z1127,Z1127⟩,Z2241,Z3415⟩,⟨⟨(R u1 Z392 1),(R (R Z5246 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1346,Z6634,Z1346,Z1346⟩,(R Z2503 u110 110),Z3726⟩,⟨⟨(R u78 Z635 78),(R (R Z5513 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1601 u96 96),(R (R Z7328 u46 46) u110 110),(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u120 Z2893 120),(R Z4166 u114 114)⟩,⟨⟨(R u65 Z843 65),(R (R Z5719 u103 103) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2001,(R (R (R Z7793 u46 46) u64 64) u110 110),Z2001,Z2001⟩,(R u124 (R u116 Z3089 116) 124),(R (R Z4434 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4672,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1177,(R (R Z6334 u46 46) u110 110),Z1177,Z1177⟩,(R Z2316 u46 46),Z3493⟩,⟨⟨(R u78 Z467 78),(R (R Z5345 u32 32) u96 96),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1415 u32 32),Z6719,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u53 Z2721 53),Z3778⟩,⟨⟨(R u78 Z699 78),(R (R Z5596 u32 32) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R (R Z7485 u46 46) u64 64) u110 110),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u57 Z2918 57),(R Z4230 u114 114)⟩,⟨⟨Z935,Z5801,Z935,Z935⟩,⟨(R u57 Z2086 57),(R (R (R Z7850 u46 46) u64 64) u110 110),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3158,(R (R Z4467 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4530 u103 103) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1053 117),Z6018,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2166,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R Z302 u15 15),(R (R Z5117 u32 32) u96 96),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1271 121),Z6430,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2409,Z3593⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5432 u32 32) u96 96) u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1500,(R (R Z7031 u46 46) u110 110),Z1500,Z1500⟩,(R u117 Z2748 117),Z3866⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5620 u32 32) u96 96) u115 115),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u117 Z1903 117),(R (R (R Z7629 u46 46) u64 64) u110 110),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2951 57),(R (R Z4318 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,Z4586,Z88,Z88⟩,⟨Z1101,Z6130,Z1101,Z1101⟩,Z2212,Z3357⟩,⟨⟨(R u4 Z353 4),(R (R Z5195 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1316,Z6522,Z1316,Z1316⟩,Z2461,Z3684⟩,⟨⟨(R u68 Z589 68),Z5472,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1566,(R (R (R Z7169 u46 46) u64 64) u110 110),Z1566,Z1566⟩,(R u53 Z2817 53),Z4126⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z5646 u32 32) u96 96) u115 115),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1972 u110 110),Z7745,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z3014 57),Z4386⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4628 u114 114),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1135,Z6222,Z1135,Z1135⟩,(R Z2267 u60 60),Z3424⟩,⟨⟨(R u65 Z418 65),Z5276,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1364,Z6654,Z1364,Z1364⟩,(R u57 (R u53 Z2512 53) 57),Z3735⟩,⟨⟨(R u79 Z640 79),(R (R Z5519 u32 32) u96 96),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u65 Z1692 65),(R Z7387 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u120 (R u116 Z2897 116) 120),Z4187⟩,⟨⟨Z859,(R Z5731 u103 103),Z859,Z859⟩,⟨Z2035,(R (R Z7819 u46 46) u110 110),Z2035,Z2035⟩,(R u124 (R u116 Z3096 116) 124),(R (R Z4442 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4691 u114 114),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1181,Z6354,Z1181,Z1181⟩,Z2321,Z3531⟩,⟨⟨(R u78 Z479 78),(R (R Z5351 u32 32) u96 96),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u124 Z1430 124),(R (R Z6835 u46 46) u110 110),(R u124 Z1430 124),(R u124 Z1430 124)⟩,(R u53 Z2725 53),Z3786⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R (R Z5600 u32 32) u96 96) u103 103),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1782,(R Z7530 u64 64),Z1782,Z1782⟩,(R u57 Z2926 57),Z4250⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z5817 u114 114),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,(R u57 Z2102 57),(R (R Z3182 u46 46) u64 64),Z4478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4548 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),Z6050,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R Z2184 u110 110),(R u124 Z3302 124)⟩,⟨⟨(R u79 Z321 79),(R (R (R Z5122 u32 32) u96 96) u115 115),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u121 Z1279 121),Z6454,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2418,Z3613⟩,⟨⟨(R u4 Z560 4),(R (R Z5436 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1518,Z7042,Z1518,Z1518⟩,(R u53 Z2758 53),Z3875⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5626 u32 32) u96 96) u114 114),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u117 Z1917 117),(R (R Z7674 u46 46) u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2955 57),Z4334⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4594,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1114,Z6150,Z1114,Z1114⟩,Z2224,Z3376⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1331,Z6570,Z1331,Z1331⟩,(R (R Z2477 u46 46) u64 64),Z3696⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5492,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u79 Z1591 79),Z7243,(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R u53 Z2821 53),Z4142⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z5687 u114 114),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R Z1976 u110 110),(R (R Z7763 u46 46) u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u124 (R u121 Z3029 121) 124),Z4418⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4646,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1146,Z6282,Z1146,Z1146⟩,(R u124 Z2274 124),Z3446⟩,⟨⟨(R u65 Z427 65),Z5326,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,(R (R Z6674 u46 46) u110 110),Z1389,Z1389⟩,(R u121 (R u117 Z2551 117) 121),Z3756⟩,⟨⟨(R u78 Z681 78),Z5586,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1703 65),(R (R Z7440 u46 46) u110 110),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 (R u116 Z2902 116) 120),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨Z882,(R Z5755 u114 114),Z882,Z882⟩,⟨(R Z2053 u56 56),(R Z7831 u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 (R u53 Z3110 53) 57),(R (R (R Z4448 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z4708 u115 115),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R (R Z1208 u32 32) u56 56),Z6370,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,Z2339,Z3546⟩,⟨⟨(R Z514 u15 15),Z5362,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1450,(R (R Z6878 u46 46) u110 110),Z1450,Z1450⟩,(R u53 Z2729 53),Z3803⟩,⟨⟨(R u79 Z734 79),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u115 115),(R Z7545 u64 64),(R (R (R Z1816 u100 100) u103 103) u115 115),(R (R (R Z1816 u100 100) u103 103) u115 115)⟩,(R u121 Z2932 121),(R (R Z4264 u32 32) u96 96)⟩,⟨⟨(R u4 Z973 4),(R Z5842 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u121 Z2119 121),Z3206,Z4506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21197 ok21197)
