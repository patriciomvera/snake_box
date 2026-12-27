import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s37187 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 13872496542763149099064) (lf 155659) (lf 155659)) (node (lf 103915728511141) (lf 117661435084876) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638143177) (lf 8412697199984778100822) (lf 15638143177) (lf 15638143177)) (node (lf 53332690051153) (lf 101164599672846) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 113261375783055) (lf 3326221) (lf 113261375783055) (lf 113261375783055)) (node (lf 1482931) (lf 125356003328046) (lf 1482931) (lf 1482931)) (node (lf 122609573945487) (lf 1022399588717477908) (lf 122609573945487) (lf 122609573945487)) (node (lf 1908841) (lf 127553684439066) (lf 1908841) (lf 1908841))) (node (node (lf 5972959257) (lf 3375437) (lf 5972959257) (lf 5972959257)) (node (lf 136901614280873) (lf 138554572243056) (lf 136901614280873) (lf 136901614280873)) (node (lf 12544308438262711205956) (lf 1022425978070679588) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 7584194605) (lf 122057602613296) (lf 7584194605) (lf 7584194605))) (node (node (lf 10847144907794660253730) (lf 3506547) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 3825606689) (lf 8265060181606887161914) (lf 3825606689) (lf 3825606689)) (node (lf 122610379350171) (lf 1044959922079203408) (lf 122610379350171) (lf 122610379350171)) (lf 974947))) (node (node (node (lf 335897) (lf 1007707) (lf 335897) (lf 335897)) (node (lf 26941189349415) (lf 138552290541646) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893197963) (lf 9298239996915272777818) (lf 13893197963) (lf 13893197963)) (node (lf 123710025179345) (lf 122055320911886) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 14026940559) (lf 3326231) (lf 14026940559) (lf 14026940559)) (node (lf 33538661720085) (lf 126456320278586) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843434569) (lf 1022405086409916438) (lf 62127843434569) (lf 62127843434569)) (node (lf 136904835916005) (lf 8560181050895361425440) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1270046982567772170) (lf 3424599) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 103916399648923) (lf 8043591159733843034158) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311441748119) (lf 1022439172344627238) (lf 119311441748119) (lf 119311441748119)) (node (lf 15906480301) (lf 7969876248729490063420) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825541157) (lf 3359103) (lf 3825541157) (lf 3825541157)) (node (lf 5167980613) (lf 9372080998813587701818) (lf 5167980613) (lf 5167980613)) (node (lf 8389369947) (lf 16846143582) (lf 8389369947) (lf 8389369947)) (lf 2056419))) (node (node (node (lf 10403029131) (lf 1139548161054703804) (lf 10403029131) (lf 10403029131)) (node (lf 131404458745999) (lf 125359358771296) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724082829) (lf 1022399588180606988) (lf 114912724082829) (lf 114912724082829)) (node (lf 1892579) (lf 104463537258516) (lf 1892579) (lf 1892579))) (node (node (lf 12013707411) (lf 3260711) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 126457662455886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132505178595473) (lf 1022420479841370138) (lf 132505178595473) (lf 132505178595473)) (node (lf 9150666052579047833768) (lf 8117450188125295378468) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10805772432) (lf 3342687) (lf 10805772432) (lf 10805772432)) (node (lf 4094074925) (lf 9150512897748741242926) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061472918) (lf 16845766704) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114718439) (lf 122058542137406) (lf 17114718439) (lf 17114718439))) (node (node (lf 1400875) (lf 1867876) (lf 1400875) (lf 1400875)) (node (lf 12027736550504451858498) (lf 8855446073854818779212) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 138553499295948) (lf 90169349013516) (lf 138553499295948) (lf 138553499295948)) (lf 7852564533))) (node (node (node (lf 112711552868493) (lf 3195139) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524526761) (lf 138555109113976) (lf 97318524526761) (lf 97318524526761)) (node (lf 8707854109071898132620) (lf 15234859020) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9003056068993060733092) (lf 104463671476246) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 152833727062034) (lf 3522875) (lf 152833727062034) (lf 152833727062034)) (node (lf 12819161239) (lf 125359358771296) (lf 12819161239) (lf 12819161239)) (node (lf 745555) (lf 1022431475360464928) (lf 745555) (lf 745555)) (node (lf 1941707) (lf 8191201142220318539824) (lf 1941707) (lf 1941707))) (node (node (lf 10773132750418941878306) (lf 3342697) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 8523341883) (lf 9297996781644673400884) (lf 8523341883) (lf 8523341883)) (node (lf 136904298930329) (lf 16845881406) (lf 136904298930329) (lf 136904298930329)) (node (lf 132507192074417) (lf 8191327260602071187536) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 24741897609229) (lf 136351119769646) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047028807) (lf 9150548944137946316878) (lf 7047028807) (lf 7047028807)) (node (lf 123710025195727) (lf 8117504218126684389388) (lf 123710025195727) (lf 123710025195727)) (lf 17114800375)))) (node (node (node (node (lf 548899) (lf 136905641238713) (lf 548899) (lf 548899)) (node (lf 130304007577741) (lf 126457528238156) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107537483) (lf 9150621006130030886998) (lf 6107537483) (lf 6107537483)) (node (lf 53332689952801) (lf 103363622961166) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 2214731791) (lf 3260687) (lf 2214731791) (lf 2214731791)) (node (lf 1532083) (lf 138550143057966) (lf 1532083) (lf 1532083)) (node (lf 122609439662223) (lf 1022408384810631188) (lf 122609439662223) (lf 122609439662223)) (node (lf 66528037642343) (lf 7305703374689027883040) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12416393367) (lf 3457359) (lf 12416393367) (lf 12416393367)) (node (lf 34638710399003) (lf 8264952087519248678956) (lf 34638710399003) (lf 34638710399003)) (node (lf 1761367) (lf 1022439172210409508) (lf 1761367) (lf 1761367)) (node (lf 8389501005) (lf 8560145035292481929272) (lf 8389501005) (lf 8389501005))) (node (node (lf 15503532199) (lf 3408249) (lf 15503532199) (lf 15503532199)) (node (lf 1441184869865881632) (lf 8855364999165921312826) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 122610245066907) (lf 1022439175700070488) (lf 122610245066907) (lf 122610245066907)) (lf 811059))) (node (node (node (lf 1384593) (lf 2056411) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169870) (lf 126458199326806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 9298185957018279116896) (lf 1679437) (lf 1679437)) (node (lf 123709890961569) (lf 82473304375316) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11879587985) (lf 3277083) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025196665124454420) (lf 117661435084876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62128917192777) (lf 1022425977131155478) (lf 62128917192777) (lf 62128917192777)) (node (lf 136904835915977) (lf 120957017227296) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 120409073868947) (lf 3227993) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150620029098) (lf 9150422825756193669166) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 135804250415303) (lf 1022418282294476848) (lf 135804250415303) (lf 135804250415303)) (node (lf 7584211023) (lf 8117504244514963456060) (lf 7584211023) (lf 7584211023))) (node (node (lf 7046897705) (lf 3473791) (lf 7046897705) (lf 7046897705)) (node (lf 125907840311491) (lf 8855365009061525962828) (lf 125907840311491) (lf 125907840311491)) (node (lf 68725987057741) (lf 6493893502061884063756) (lf 68725987057741) (lf 68725987057741)) (lf 1859763))) (node (node (node (lf 11476787339) (lf 2089087) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 126459138850916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510062301381) (lf 1022408384273760268) (lf 121510062301381) (lf 121510062301381)) (node (lf 64328477483045) (lf 114359142055956) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 14161207443) (lf 3391789) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 139651802185806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085556881) (lf 1022435873004388378) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007725) (lf 122056797306916) (lf 1007725) (lf 1007725))) (node (node (lf 123156108083344) (lf 3490145) (lf 123156108083344) (lf 123156108083344)) (node (lf 103916399665325) (lf 9150548926545760272430) (lf 103916399665325) (lf 103916399665325)) (node (lf 8120901719) (lf 1022438074040942648) (lf 8120901719) (lf 8120901719)) (node (lf 17114718383) (lf 8191291225207982391364) (lf 17114718383) (lf 17114718383))) (node (node (lf 3959775267) (lf 2064508) (lf 3959775267) (lf 3959775267)) (node (lf 118211393151171) (lf 8855464088253328293964) (lf 118211393151171) (lf 118211393151171)) (node (lf 69825498701915) (lf 8117360102938608271372) (lf 69825498701915) (lf 69825498701915)) (lf 16712114357))) (node (node (node (lf 112161729912970) (lf 3547567) (lf 112161729912970) (lf 112161729912970)) (node (lf 132503030849681) (lf 102266124582956) (lf 132503030849681) (lf 132503030849681)) (node (lf 44535523139599) (lf 1022401787338113038) (lf 44535523139599) (lf 44535523139599)) (node (lf 57731273252903) (lf 120956346138646) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14429659287) (lf 3440961) (lf 14429659287) (lf 14429659287)) (node (lf 1107989974287270038) (lf 138553498501216) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14430134419) (lf 1130524463487221792) (lf 14430134419) (lf 14430134419)) (node (lf 1958091) (lf 104465416306736) (lf 1958091) (lf 1958091))) (node (node (lf 99517413531813) (lf 3506539) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 8486421107193269551156) (lf 17114325179) (lf 17114325179)) (node (lf 1117012018962432152) (lf 1022431477910601798) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 132507057660081) (lf 122059750096976) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 33538124849165) (lf 117659824472116) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973352521) (lf 8486484171881704013902) (lf 5973352521) (lf 5973352521)) (node (lf 140202833862863) (lf 8191345237617185357836) (lf 140202833862863) (lf 140202833862863)) (lf 17114783975)))) (node (node (node (node (lf 1597579) (lf 1121531563521933496) (lf 1597579) (lf 1597579)) (node (lf 130304812884109) (lf 139651667968076) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302214667) (lf 9372081014206750490710) (lf 5302214667) (lf 5302214667)) (node (lf 53332287299617) (lf 8191237152325639897102) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 3288473613) (lf 3227925) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 138550545711156) (lf 12550824083) (lf 12550824083)) (node (lf 8781587041621250719886) (lf 1022425976996937748) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 66528037642341) (lf 101165807632416) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14563877013) (lf 3244369) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665754) (lf 8486421102795223040044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232775720983) (lf 1022418281623388198) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980517101) (lf 8560280143281303289912) (lf 16980517101) (lf 16980517101))) (node (node (lf 15503581351) (lf 3219847) (lf 15503581351) (lf 15503581351)) (node (lf 13624713411) (lf 8855401027962940342330) (lf 13624713411) (lf 13624713411)) (node (lf 9224371956933029609626) (lf 16846094424) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056437))) (node (node (node (lf 1646761) (lf 14020088513050675347516) (lf 1646761) (lf 1646761)) (node (lf 97318524477583) (lf 139652339056726) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132727140365) (lf 9298194966416557129828) (lf 51132727140365) (lf 51132727140365)) (node (lf 8302034753247350751392) (lf 87970862596116) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1204243) (lf 3277089) (lf 1204243) (lf 1204243)) (node (lf 103915996995749) (lf 126457528238156) (lf 103915996995749) (lf 103915996995749)) (node (lf 101553901350691461298454544) (lf 1022439171270885398) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 136904835899593) (lf 8117360116132747804708) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 119859250946194) (lf 3440987) (lf 119859250946194) (lf 119859250946194)) (node (lf 9224227823600260169882) (lf 8486421103894734667822) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122609976631447) (lf 1022431476434206768) (lf 122609976631447) (lf 122609976631447)) (node (lf 7449927727) (lf 118759872987196) (lf 7449927727) (lf 7449927727))) (node (node (lf 15637749927) (lf 1425454) (lf 15637749927) (lf 15637749927)) (node (lf 125357748953282) (lf 8043744298613848326220) (lf 125357748953282) (lf 125357748953282)) (node (lf 139103322218715) (lf 81373255860236) (lf 139103322218715) (lf 139103322218715)) (lf 8389599349))) (node (node (node (lf 7453250302387237781643) (lf 14093884496544365527102) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719405) (lf 139653278580836) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323533) (lf 1022421578413490188) (lf 130306155323533) (lf 130306155323533)) (node (lf 107598678076771388835266596) (lf 84672461881366) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1220629) (lf 3457327) (lf 1220629) (lf 1220629)) (node (lf 12819308711) (lf 138552827412566) (lf 12819308711) (lf 12819308711)) (node (lf 8855446076609906966728) (lf 15234973722) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 909387) (lf 8191201136722760400934) (lf 909387) (lf 909387))) (node (node (lf 2885984291) (lf 3424613) (lf 2885984291) (lf 2885984291)) (node (lf 103916332548268) (lf 9150611976940543574062) (lf 103916332548268) (lf 103916332548268)) (node (lf 8120901657) (lf 1022424880169648188) (lf 8120901657) (lf 8120901657)) (node (lf 62129454063665) (lf 120959433146436) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12550774955) (lf 112161729380396) (lf 12550774955) (lf 12550774955)) (node (lf 1035941177416278210) (lf 9150621000632472748108) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 52232909938767) (lf 7010609501709550452748) (lf 52232909938767) (lf 52232909938767)) (lf 1135043461982748852))) (node (node (node (lf 1216014781417381898) (lf 3227913) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 1080961229026328744) (lf 136350985551916) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232104501263) (lf 1022413881966198798) (lf 52232104501263) (lf 52232104501263)) (node (lf 131407277777095) (lf 87971265249306) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1677910037) (lf 3195205) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 136354743648356) (lf 1515577) (lf 1515577)) (node (lf 5973368901) (lf 15235022880) (lf 5973368901) (lf 5973368901)) (node (lf 2056395) (lf 8560172052492199690288) (lf 2056395) (lf 2056395))) (node (node (lf 810742502202319010) (lf 3441009) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 4228358193) (lf 9150512901047276126260) (lf 4228358193) (lf 4228358193)) (node (lf 52233044189211) (lf 1044959921408114758) (lf 52233044189211) (lf 52233044189211)) (node (lf 8892402629997261095088) (lf 122060555403356) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 90673421238059478307651596) (lf 138550545711156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399367) (lf 8486511193479468286030) (lf 14027399367) (lf 14027399367)) (node (lf 140202699579599) (lf 8191020979543525720078) (lf 140202699579599) (lf 140202699579599)) (lf 2023655)))) (node (node (node (node (lf 106663500726410) (lf 1121530463204868280) (lf 106663500726410) (lf 106663500726410)) (node (lf 8707709976289488486540) (lf 125358150811726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698520779) (lf 9298185953719744233562) (lf 14698520779) (lf 14698520779)) (node (lf 12986944727638820388896) (lf 114358739402766) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 5436219409) (lf 3211543) (lf 5436219409) (lf 5436219409)) (node (lf 29140480991253) (lf 117660227125306) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712209) (lf 1022439171136667668) (lf 1712209) (lf 1712209)) (node (lf 66527500738601) (lf 104464342564896) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7969822190145161576596) (lf 3391829) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105016045559987) (lf 9298167914032467279916) (lf 105016045559987) (lf 105016045559987)) (node (lf 103367511432038939215151126) (lf 1022425978204897318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 15906676941) (lf 7231979464182001549372) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288670247) (lf 3441021) (lf 3288670247) (lf 3288670247)) (node (lf 14161633475) (lf 8412724206189379584058) (lf 14161633475) (lf 14161633475)) (node (lf 6510321755) (lf 15235514460) (lf 6510321755) (lf 6510321755)) (lf 2056439))) (node (node (node (lf 1812045835) (lf 14020088509751603462204) (lf 1812045835) (lf 1812045835)) (node (lf 96218744414351) (lf 131956025983066) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827885064449117683724) (lf 9298276032309361573990) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1013430876934635680) (lf 7969840197942238478356) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1812127763) (lf 3227941) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 139651667968076) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912858316945) (lf 1022405086678351898) (lf 114912858316945) (lf 114912858316945)) (node (lf 9150666052579048063176) (lf 8117414159328276348964) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1318945) (lf 3195229) (lf 1318945) (lf 1318945)) (node (lf 8389107771) (lf 7896134300734210031662) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061571270) (lf 1044959919931719728) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16175194343) (lf 8560226103384309628990) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416589993) (lf 1687630) (lf 12416589993) (lf 12416589993)) (node (lf 56630151012419) (lf 8412697194487219961932) (lf 56630151012419) (lf 56630151012419)) (node (lf 123160135155916) (lf 6493974566855176880140) (lf 123160135155916) (lf 123160135155916)) (lf 8389566565))) (node (node (node (lf 9887797121270329483274) (lf 1148555360443678910) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 62125695672361) (lf 139653412798566) (lf 62125695672361) (lf 62125695672361)) (node (lf 130306960629901) (lf 1022435872064864268) (lf 130306960629901) (lf 130306960629901)) (node (lf 128108474179749) (lf 96767089967126) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 98966248267922) (lf 3391803) (lf 98966248267922) (lf 98966248267922)) (node (lf 16577405079) (lf 126458467762266) (lf 16577405079) (lf 16577405079)) (node (lf 8855446076609906933904) (lf 1022413883174158368) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 109412288176133264657432618) (lf 8117396151526836600880) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476983971) (lf 3408231) (lf 11476983971) (lf 11476983971)) (node (lf 1135011022429913260) (lf 9372080992216517935150) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123709622509721) (lf 15235252284) (lf 123709622509721) (lf 123709622509721)) (node (lf 13577312605488510795824) (lf 8191327255104513048646) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11745452171) (lf 139649520484396) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 8043744299713359953998) (lf 1646665) (lf 1646665)) (node (lf 12913153249393756520526) (lf 104463000387596) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 8121147479))) (node (node (node (lf 113811198697611) (lf 3178765) (lf 113811198697611) (lf 113811198697611)) (node (lf 1466419) (lf 113261375242286) (lf 1466419) (lf 1466419)) (node (lf 114912858300559) (lf 1022438071222370318) (lf 114912858300559) (lf 114912858300559)) (node (lf 9076870068535266394310) (lf 108861986488346) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214797333) (lf 3227975) (lf 2214797333) (lf 2214797333)) (node (lf 8120639513) (lf 136354877866086) (lf 8120639513) (lf 8120639513)) (node (lf 6241853461) (lf 1022418281489170468) (lf 6241853461) (lf 6241853461)) (node (lf 1941613) (lf 8117504237917893689392) (lf 1941613) (lf 1941613))) (node (node (lf 1026919682631073957) (lf 3359091) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 4228259873) (lf 9298194940028278063156) (lf 4228259873) (lf 4228259873)) (node (lf 104576584825608357357895706) (lf 1022438075651555408) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 974965)) (node (node (lf 97318390292621) (lf 131953878499386) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270277) (lf 9298194954321929224270) (lf 14564270277) (lf 14564270277)) (node (lf 1144037465621479630) (lf 7674566188674247294990) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 13872496543863466164312))))) (node (node (node (node (node (lf 286731) (lf 136905775456473) (lf 286731) (lf 286731)) (node (lf 97318390243469) (lf 119860458373196) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 9298140915524447191126) (lf 1663051) (lf 1663051)) (node (lf 53332690051105) (lf 7010609502809062080526) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 113261375774858) (lf 3162383) (lf 113261375774858) (lf 113261375774858)) (node (lf 12550840499) (lf 126455514972206) (lf 12550840499) (lf 12550840499)) (node (lf 131405666967695) (lf 1022401787740766228) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129454243941) (lf 90170691190816) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5973155865) (lf 3457357) (lf 5973155865) (lf 5973155865)) (node (lf 136901614280857) (lf 139654083887216) (lf 136901614280857) (lf 136901614280857)) (node (lf 12544308438262711205908) (lf 1022431475628900388) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8389501029) (lf 127555160834096) (lf 8389501029) (lf 8389501029))) (node (node (lf 1324114368224616482) (lf 3539315) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1441185969646010416) (lf 8412634134196832010298) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 121510733439131) (lf 15235416144) (lf 121510733439131) (lf 121510733439131)) (lf 974931))) (node (node (node (lf 598041) (lf 1007675) (lf 598041) (lf 598041)) (node (lf 26941189316623) (lf 139651802185806) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698504387) (lf 9372081016405773746266) (lf 14698504387) (lf 14698504387)) (node (lf 123710025179297) (lf 127552879132686) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 10805715085) (lf 3162395) (lf 10805715085) (lf 10805715085)) (node (lf 64325524299797) (lf 131953878499386) (lf 64325524299797) (lf 64325524299797)) (node (lf 62128917192783) (lf 1022407285433204758) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905372803303) (lf 108862389141536) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1270064574753816586) (lf 3473751) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 103916399583387) (lf 7600896323561772761134) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610110881991) (lf 1044959919260631078) (lf 122610110881991) (lf 122610110881991)) (node (lf 1957999) (lf 8117450201319434911804) (lf 1957999) (lf 1957999))) (node (node (lf 7046766629) (lf 3383707) (lf 7046766629) (lf 7046766629)) (node (lf 6778593349) (lf 8265069198701746569292) (lf 6778593349) (lf 6778593349)) (node (lf 68725718605901) (lf 15571116136) (lf 68725718605901) (lf 68725718605901)) (lf 2056403))) (node (node (node (lf 11476770955) (lf 1139548161054572732) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 126458870415456) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793849541) (lf 1022401787203895308) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859779) (lf 107762072190996) (lf 1859779) (lf 1859779))) (node (node (lf 14161191059) (lf 3309863) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 131955220676686) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556937) (lf 1022421579353014298) (lf 123709085556937) (lf 123709085556937)) (node (lf 9150666052578913616040) (lf 108862657576996) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 123156108083344) (lf 3375457) (lf 123156108083344) (lf 123156108083344)) (node (lf 8389107765) (lf 9298086850338686091310) (lf 8389107765) (lf 8389107765)) (node (lf 9076798001593970114710) (lf 1022420481854636088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16040911055) (lf 7674737355146901635140) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154485291) (lf 1884262) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504854519879) (lf 9298167931624653324364) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1826911) (lf 7231916387398939181068) (lf 1826911) (lf 1826911)) (lf 958517))) (node (node (node (lf 94567664820362) (lf 3260675) (lf 94567664820362) (lf 94567664820362)) (node (lf 97318524526737) (lf 139654620758136) (lf 97318524526737) (lf 97318524526737)) (node (lf 8707854107422429315212) (lf 16845471756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9003074083391570215076) (lf 107762206408726) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1252047977019793426) (lf 3350935) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 16577454231) (lf 126458870415456) (lf 16577454231) (lf 16577454231)) (node (lf 6107619411) (lf 1130517866417356832) (lf 6107619411) (lf 6107619411)) (node (lf 1941675) (lf 103365904662576) (lf 1941675) (lf 1941675))) (node (node (lf 10773348923201055662114) (lf 3359083) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8523341871) (lf 7600977391653600460852) (lf 8523341871) (lf 8523341871)) (node (lf 1117015867454570696) (lf 1022425980218163268) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 132507191877809) (lf 118761215164496) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 33538393350181) (lf 139649654702126) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436416069) (lf 9298122896727891165262) (lf 5436416069) (lf 5436416069)) (node (lf 140202833862875) (lf 8191291194421656813580) (lf 140202833862875) (lf 140202833862875)) (lf 16712130791)))) (node (node (node (node (lf 1161964990027153418) (lf 136905641107641) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 103915460010125) (lf 131955086458956) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167996939) (lf 9298194958719975735382) (lf 5167996939) (lf 5167996939)) (node (lf 53332555800657) (lf 7305793436785970806798) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 3288473615) (lf 3326223) (lf 3288473615) (lf 3288473615)) (node (lf 1466531) (lf 139649654702126) (lf 1466531) (lf 1466531)) (node (lf 131406606491791) (lf 1022413882368851988) (lf 131406606491791) (lf 131406606491791)) (node (lf 62129454243913) (lf 7674638256163890004000) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14563877015) (lf 3490127) (lf 14563877015) (lf 14563877015)) (node (lf 34638576050203) (lf 9297969755648862617644) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232775721043) (lf 1044959919126413348) (lf 52232775721043) (lf 52232775721043)) (node (lf 8389500973) (lf 104465953177656) (lf 8389500973) (lf 8389500973))) (node (node (lf 11745419427) (lf 3424633) (lf 11745419427) (lf 11745419427)) (node (lf 1597507) (lf 9150512904345811009594) (lf 1597507) (lf 1597507)) (node (lf 122610245001371) (lf 1044959922616074328) (lf 122610245001371) (lf 122610245001371)) (lf 679987))) (node (node (node (lf 1646737) (lf 2056379) (lf 1646737) (lf 1646737)) (node (lf 105015240155307) (lf 131955757547606) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535388921869) (lf 9371972933313251541088) (lf 44535388921869) (lf 44535388921869)) (node (lf 123709890896033) (lf 84672327663636) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 14027071633) (lf 3178785) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447603) (lf 119860458373196) (lf 103916265447603) (lf 103916265447603)) (node (lf 62128917192721) (lf 1022431474689376278) (lf 62128917192721) (lf 62128917192721)) (node (lf 136904835915945) (lf 122056528871456) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 120409073868939) (lf 3277145) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227824150620029082) (lf 9297996778346138517550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311441649815) (lf 1130506872374657072) (lf 119311441649815) (lf 119311441649815)) (node (lf 7584210991) (lf 8191291220809935880252) (lf 7584210991) (lf 7584210991))) (node (node (lf 11342766245) (lf 3506559) (lf 11342766245) (lf 11342766245)) (node (lf 125907840344261) (lf 9150512914241415659596) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389369933) (lf 7674485122781442850828) (lf 8389369933) (lf 8389369933)) (lf 1728691))) (node (node (node (lf 13624270987) (lf 14093884496544902529118) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 131956697071716) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724033677) (lf 1022413881831981068) (lf 114912724033677) (lf 114912724033677)) (node (lf 57731139018789) (lf 120956211920916) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 12013756563) (lf 3457325) (lf 12013756563) (lf 12013756563)) (node (lf 12819308723) (lf 119861129461846) (lf 12819308723) (lf 12819308723)) (node (lf 132505178579089) (lf 1022438072027676698) (lf 132505178579089) (lf 132505178579089)) (node (lf 893003) (lf 127554355527716) (lf 893003) (lf 893003))) (node (node (lf 123156108083344) (lf 3514795) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100906021045) (lf 9298122879135705120814) (lf 139100906021045) (lf 139100906021045)) (node (lf 66526963769431) (lf 1044959920468590648) (lf 66526963769431) (lf 66526963769431)) (node (lf 16040714415) (lf 114362363281476) (lf 16040714415) (lf 16040714415))) (node (node (lf 3959775243) (lf 2080894) (lf 3959775243) (lf 3959775243)) (node (lf 127008023044291) (lf 9150611993433217990732) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332690001999) (lf 8191147079233580695564) (lf 53332690001999) (lf 53332690001999)) (lf 16980549861))) (node (node (node (lf 112161729937549) (lf 3383707) (lf 112161729937549) (lf 112161729937549)) (node (lf 132503030833321) (lf 112161729380396) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232238784583) (lf 1022405085873045518) (lf 52232238784583) (lf 52232238784583)) (node (lf 108203214782563847118798918) (lf 122055857782806) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14429642899) (lf 3473729) (lf 14429642899) (lf 14429642899)) (node (lf 1107986675349635222) (lf 139653010145376) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14698569923) (lf 1022439171941974048) (lf 14698569923) (lf 14698569923)) (node (lf 1958059) (lf 7305793455477668479024) (lf 1958059) (lf 1958059))) (node (node (lf 125905692598437) (lf 3285391) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551866543) (lf 9371864822732938641460) (lf 140200551866543) (lf 140200551866543)) (node (lf 9150593986187843141784) (lf 1022435875957178438) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 132506789224625) (lf 127557308317776) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 59927477723149) (lf 125356405981236) (lf 59927477723149) (lf 59927477723149)) (node (lf 7047094345) (lf 9298140911126400680014) (lf 7047094345) (lf 7047094345)) (node (lf 122610245099727) (lf 120955675049996) (lf 122610245099727) (lf 122610245099727)) (lf 17114783959)))) (node (node (node (node (lf 1335443) (lf 1121531563521802424) (lf 1335443) (lf 1335443)) (node (lf 6936768500368374268044) (lf 117661569302606) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107521091) (lf 8412724223781565628506) (lf 6107521091) (lf 6107521091)) (node (lf 12986944728738600517712) (lf 107761669537806) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5435957261) (lf 3277077) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 139650057355316) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297806) (lf 1022431474555158548) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129454227529) (lf 8191201133424225517600) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12416458905) (lf 3260753) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550600218) (lf 9371864818334892130348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48934106488855) (lf 1022420480646676518) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175177933) (lf 120958627840056) (lf 16175177933) (lf 16175177933))) (node (node (lf 1035923583082487970) (lf 3375485) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 14161584323) (lf 9150548933142830039098) (lf 14161584323) (lf 14161584323)) (node (lf 9224362949183415074970) (lf 1022439175968505948) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2007267))) (node (node (node (lf 109962438312080) (lf 14020088513050675216444) (lf 109962438312080) (lf 109962438312080)) (node (lf 105015240155279) (lf 123159932829786) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928820162573) (lf 9298240002412830916708) (lf 59928820162573) (lf 59928820162573)) (node (lf 1013431976714764448) (lf 96766955749396) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1543675923) (lf 3326241) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 131955086458956) (lf 103916265447589) (lf 103916265447589)) (node (lf 101553901350691461164236816) (lf 1044959918186889238) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 136904835899561) (lf 8191147092427720228900) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 119859250946186) (lf 3473755) (lf 119859250946186) (lf 119859250946186)) (node (lf 1548349) (lf 8855355985369596788782) (lf 1548349) (lf 1548349)) (node (lf 118211661586583) (lf 1022435874480783408) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523735119) (lf 122058407919676) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879653541) (lf 1474612) (lf 11879653541) (lf 11879653541)) (node (lf 125358017388738) (lf 8486466156383682871372) (lf 125358017388738) (lf 125358017388738)) (node (lf 139103053766861) (lf 82472767504396) (lf 139103053766861) (lf 139103053766861)) (lf 8121131109))) (node (node (node (lf 1155085) (lf 115457101795695841518534718) (lf 1155085) (lf 1155085)) (node (lf 62125695688749) (lf 131956831289446) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306960629957) (lf 1022424876948422668) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307766132901) (lf 6789122477532624715798) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1243022086067363858) (lf 3424565) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 12819308695) (lf 139652339056726) (lf 12819308695) (lf 12819308695)) (node (lf 8265082710607389065360) (lf 16845586458) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 909355) (lf 114360350015526) (lf 909355) (lf 909355))) (node (node (lf 11208532131) (lf 3457381) (lf 11208532131) (lf 11208532131)) (node (lf 1135011022429913260) (lf 9150620984139798331438) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 103972048137830297584074776) (lf 1022425979681292348) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13577312605488510992464) (lf 122058944790596) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11611234443) (lf 117659287601196) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575462789314) (lf 9150666036628746534988) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 69825364451415) (lf 8117414146134136815628) (lf 69825364451415) (lf 69825364451415)) (lf 2023543))) (node (node (node (lf 96216999387275) (lf 3260681) (lf 96216999387275) (lf 96216999387275)) (node (lf 1080961229026328720) (lf 138550008840236) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 100949364644900102929465414) (lf 1022420479036063758) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131407277777063) (lf 96767358402586) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2214797335) (lf 3227973) (lf 2214797335) (lf 2214797335)) (node (lf 3825639465) (lf 138553766936676) (lf 3825639465) (lf 3825639465)) (node (lf 5973368853) (lf 16845635616) (lf 5973368853) (lf 5973368853)) (node (lf 2056363) (lf 107763951239216) (lf 2056363) (lf 2056363))) (node (node (lf 1026915284316102818) (lf 3457393) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 4228358177) (lf 8043744285419708792884) (lf 4228358177) (lf 4228358177)) (node (lf 52232909840411) (lf 15235334214) (lf 52232909840411) (lf 52232909840411)) (node (lf 1085498367919390896) (lf 127558113624156) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 90673421238057828838834188) (lf 139650057355316) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270279) (lf 9298167932724164952142) (lf 14564270279) (lf 14564270279)) (node (lf 9371954918371161194702) (lf 82472901722126) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 2023639)))) (node (node (node (node (lf 204817) (lf 2056315) (lf 204817) (lf 204817)) (node (lf 8707709974640019669132) (lf 126457662455886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 9371972930014716657754) (lf 13758980235) (lf 13758980235)) (node (lf 123710025212121) (lf 8191327224318187470862) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 9731956877) (lf 3227927) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286629) (lf 119859250413626) (lf 33538930286629) (lf 33538930286629)) (node (lf 53331750412365) (lf 1044959918052671508) (lf 53331750412365) (lf 53331750412365)) (node (lf 66528037642281) (lf 7305793446681575456800) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1269787) (lf 3424597) (lf 1269787) (lf 1269787)) (node (lf 105016045559979) (lf 9298185928430976794668) (lf 105016045559979) (lf 105016045559979)) (node (lf 103367511405016791359471638) (lf 1022431475763118118) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 15906676909) (lf 7674701321951836094524) (lf 15906676909) (lf 15906676909))) (node (node (lf 3825541159) (lf 3473789) (lf 3825541159) (lf 3825541159)) (node (lf 8338874188302428700867) (lf 9298167921729048674362) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332555817037) (lf 16846127196) (lf 53332555817037) (lf 53332555817037)) (lf 2023651))) (node (node (node (lf 2885787659) (lf 139104664395965) (lf 2885787659) (lf 2885787659)) (node (lf 105015105904783) (lf 136354072559706) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114947084) (lf 9298276037806919712880) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 827491) (lf 8117414150532183326740) (lf 827491) (lf 827491))) (node (node (lf 3422773267) (lf 3309861) (lf 3422773267) (lf 3422773267)) (node (lf 134702591025301) (lf 117661569302606) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085573321) (lf 1022407285701640218) (lf 123709085573321) (lf 123709085573321)) (node (lf 9150666052579048063144) (lf 8191201135623248773156) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 6509830169) (lf 3244383) (lf 6509830169) (lf 6509830169)) (node (lf 33539064504365) (lf 8043708253324154880046) (lf 33539064504365) (lf 33539064504365)) (node (lf 8191327264458147414166) (lf 11811971120) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114734831) (lf 114361960628286) (lf 17114734831) (lf 17114734831))) (node (node (lf 15637815465) (lf 1753174) (lf 15637815465) (lf 15637815465)) (node (lf 56630687948871) (lf 9298140910026889052236) (lf 56630687948871) (lf 56630687948871)) (node (lf 138553499295962) (lf 7674566187574735667212) (lf 138553499295962) (lf 138553499295962)) (lf 1024117))) (node (node (node (lf 1207006484530069517) (lf 1148555360443547838) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 7583703085) (lf 136355548954736) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898132676) (lf 1022438071088152588) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9003074085041039229124) (lf 7674674279463350894614) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 12080816274) (lf 3440955) (lf 12080816274) (lf 12080816274)) (node (lf 12819259559) (lf 131956025983066) (lf 12819259559) (lf 12819259559)) (node (lf 8855446076609772716176) (lf 1022420480244023328) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1958125) (lf 8560118009296671146032) (lf 1958125) (lf 1958125))) (node (node (lf 8338730055520019054755) (lf 3424615) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 138551150149804) (lf 7527109350565335220276) (lf 138551150149804) (lf 138551150149804)) (node (lf 136903762043081) (lf 16845865020) (lf 136903762043081) (lf 136903762043081)) (node (lf 13577312605488242360368) (lf 120959567364166) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12550758563) (lf 119858445107246) (lf 12550758563) (lf 12550758563)) (node (lf 4899528773) (lf 8412679181188222074958) (lf 4899528773) (lf 4899528773)) (node (lf 12913288357932669026390) (lf 8191237151226128269324) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 8523800679))) (node (node (node (lf 95667176464522) (lf 3195149) (lf 95667176464522) (lf 95667176464522)) (node (lf 3959857203) (lf 117659421818926) (lf 3959857203) (lf 3959857203)) (node (lf 122609573945543) (lf 1044959917650018318) (lf 122609573945543) (lf 122609573945543)) (node (lf 9076870068535266394278) (lf 114359544709146) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3825410069) (lf 3260743) (lf 3825410069) (lf 3825410069)) (node (lf 16711622837) (lf 138553901154406) (lf 16711622837) (lf 16711622837)) (node (lf 5973254165) (lf 1022420480512458788) (lf 5973254165) (lf 5973254165)) (node (lf 7584194661) (lf 114361021104176) (lf 7584194661) (lf 7584194661))) (node (node (lf 1368103) (lf 3391859) (lf 1368103) (lf 1368103)) (node (lf 4094107697) (lf 9372080995515052818484) (lf 4094107697) (lf 4094107697)) (node (lf 104576584816600607743361050) (lf 1130524466708447312) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 958563)) (node (node (lf 103915460059301) (lf 138550948364346) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638012101) (lf 9298239990318203011150) (lf 15638012101) (lf 15638012101)) (node (lf 1144037465621446862) (lf 87970459942926) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 13872496543863466164280))))) (node (node (node (node (node (lf 548875) (lf 136905775325369) (lf 548875) (lf 548875)) (node (lf 103915728511117) (lf 123158993305676) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302231115) (lf 9298167937122211463254) (lf 5302231115) (lf 5302231115)) (node (lf 53332690018385) (lf 8117414147233648443406) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1187857) (lf 3211535) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 131953073193006) (lf 12148170915) (lf 12148170915)) (node (lf 113813078204559) (lf 1022405086275698708) (lf 113813078204559) (lf 113813078204559)) (node (lf 66527500755045) (lf 91270202834976) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10268893333) (lf 3490125) (lf 10268893333) (lf 10268893333)) (node (lf 1116994424494424216) (lf 139654889193596) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12544308438262308438036) (lf 1022435873675477028) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 7315693645) (lf 103366441533496) (lf 7315693645) (lf 7315693645))) (node (node (lf 1324114368627277863) (lf 3252619) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 1441185969646010400) (lf 8855355991966666555450) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 121510733373595) (lf 16846028880) (lf 121510733373595) (lf 121510733373595)) (lf 974899))) (node (node (node (lf 1188989886728962064) (lf 2072827) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 34637770711055) (lf 119861129461846) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698504331) (lf 8486529217773582450784) (lf 14698504331) (lf 14698504331)) (node (lf 123710025113761) (lf 5903633724897170210836) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 11879456909) (lf 3195163) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 138550948364346) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412305) (lf 1022408384944848918) (lf 53331750412305) (lf 53331750412305)) (node (lf 132506789404873) (lf 114359947362336) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1270064576834265106) (lf 3490135) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 105015911276699) (lf 7896044228741662457902) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804653084887) (lf 15235072038) (lf 135804653084887) (lf 135804653084887)) (node (lf 7584211047) (lf 107764756545596) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825606697) (lf 3408255) (lf 3825606697) (lf 3825606697)) (node (lf 6778626117) (lf 8412643151291691417676) (lf 6778626117) (lf 6778626117)) (node (lf 6510321741) (lf 16846225512) (lf 6510321741) (lf 6510321741)) (lf 2056371))) (node (node (node (lf 13624254603) (lf 1139548160517701820) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 131956428636256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 1022405085738827788) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859747) (lf 8191246162823429537812) (lf 1859747) (lf 1859747))) (node (node (lf 10403111059) (lf 3244331) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 136353267253326) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132505178579145) (lf 1022425977399590938) (lf 132505178579145) (lf 132505178579145)) (node (lf 909421) (lf 114360215797796) (lf 909421) (lf 909421))) (node (node (lf 15033704600) (lf 3408225) (lf 15033704600) (lf 15033704600)) (node (lf 8389107757) (lf 8043744282121173909550) (lf 8389107757) (lf 8389107757)) (node (lf 1777753) (lf 1022431476971077688) (lf 1777753) (lf 1777753)) (node (lf 16040911023) (lf 8191246189211708604484) (lf 16040911023) (lf 16040911023))) (node (node (lf 3959791659) (lf 1966192) (lf 3959791659) (lf 3959791659)) (node (lf 118211393167559) (lf 9371954907919625748556) (lf 118211393167559) (lf 118211393167559)) (node (lf 53332690034775) (lf 7305703363693911605260) (lf 53332690034775) (lf 53332690034775)) (lf 16980582645))) (node (node (node (lf 112159850864778) (lf 3416479) (lf 112159850864778) (lf 112159850864778)) (node (lf 132503030849709) (lf 139654889193596) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898083468) (lf 1022398488803180558) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1892455) (lf 108861718052886) (lf 1892455) (lf 1892455))) (node (node (lf 152837887819799) (lf 3375425) (lf 152837887819799) (lf 152837887819799)) (node (lf 855785096216887446) (lf 131956428636256) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14698602707) (lf 1022435873407041568) (lf 14698602707) (lf 14698602707)) (node (lf 1958115) (lf 7674701315354766327856) (lf 1958115) (lf 1958115))) (node (node (lf 99517413499043) (lf 3391851) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216705583) (lf 8043699249423435006004) (lf 69823216705583) (lf 69823216705583)) (node (lf 1008925627905540248) (lf 15235317828) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 132507057856721) (lf 8191345275000580702288) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 26941055082509) (lf 102266661453876) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286981) (lf 8265123242996786741326) (lf 5973286981) (lf 5973286981)) (node (lf 123710025162959) (lf 114358605185036) (lf 123710025162959) (lf 123710025162959)) (lf 16712130775)))) (node (node (node (node (lf 1204363) (lf 136904835801273) (lf 1204363) (lf 1204363)) (node (lf 130304812884133) (lf 136353133035596) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302214723) (lf 9298239994716249522262) (lf 5302214723) (lf 5302214723)) (node (lf 53332555800609) (lf 7674728318260832927758) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 5435957263) (lf 3178773) (lf 5435957263) (lf 5435957263)) (node (lf 1466515) (lf 119858847760436) (lf 1466515) (lf 1466515)) (node (lf 8781650092566125297862) (lf 1022418280415428628) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66527500755017) (lf 96767761055776) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10805780629) (lf 3178833) (lf 10805780629) (lf 10805780629)) (node (lf 32439015923739) (lf 8412553061706957799468) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232775721031) (lf 15235055652) (lf 52232775721031) (lf 52232775721031)) (node (lf 7315497005) (lf 108863999754296) (lf 7315497005) (lf 7315497005))) (node (node (lf 127005338427555) (lf 3449251) (lf 127005338427555) (lf 127005338427555)) (node (lf 4765294659) (lf 9298086856935755857978) (lf 4765294659) (lf 4765294659)) (node (lf 9224371956933029675210) (lf 15235481688) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 111830139851395718072385586))) (node (node (node (lf 1384601) (lf 2072701) (lf 1384601) (lf 1384601)) (node (lf 97318524510351) (lf 136353804124246) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132727140421) (lf 9298194964217533874272) (lf 51132727140421) (lf 51132727140421)) (node (lf 123709622460577) (lf 6493974571253223391252) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 14027202705) (lf 3211553) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740197) (lf 123158993305676) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553310987325458780586000) (lf 1022435872735952918) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905372803301) (lf 127554087092256) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 102264984453258) (lf 3359067) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227824150619963546) (lf 7600977388355065577518) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 135804250415255) (lf 1022424879364341808) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523735143) (lf 114361826410556) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879653543) (lf 3539327) (lf 11879653543) (lf 11879653543)) (node (lf 112163609419970) (lf 9298086866831360507980) (lf 112163609419970) (lf 112163609419970)) (node (lf 12839492374438441861196) (lf 8117206980551277395980) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 9224480056518695862450))) (node (node (node (lf 11476885643) (lf 14093884496544902529086) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 136354743648356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960662733) (lf 1022418279878557708) (lf 130306960662733) (lf 130306960662733)) (node (lf 107598678076773038304280644) (lf 122055723565076) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 14161240211) (lf 3506477) (lf 14161240211) (lf 14161240211)) (node (lf 12416606375) (lf 125358687682646) (lf 12416606375) (lf 12416606375)) (node (lf 132506252353737) (lf 1022439171539320858) (lf 132506252353737) (lf 132506252353737)) (node (lf 892971) (lf 96768163708966) (lf 892971) (lf 892971))) (node (node (lf 1335331) (lf 3375461) (lf 1335331) (lf 1335331)) (node (lf 139100906021037) (lf 8486484154289517969454) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510288969) (lf 15235219512) (lf 6510288969) (lf 6510288969)) (node (lf 9372026984762097385646) (lf 118760409858116) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 90067113590792198824411146) (lf 98967589650476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127008023109831) (lf 9371972922318135263308) (lf 127008023109831) (lf 127008023109831)) (node (lf 69825498701911) (lf 96766418878476) (lf 69825498701911) (lf 69825498701911)) (lf 16980549813))) (node (node (node (lf 1171471) (lf 3178761) (lf 1171471) (lf 1171471)) (node (lf 132503030833297) (lf 119858310889516) (lf 132503030833297) (lf 132503030833297)) (node (lf 44535523106831) (lf 1022407284896333838) (lf 44535523106831) (lf 44535523106831)) (node (lf 108203214782563847118798886) (lf 127553416003606) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 117657945956498) (lf 3522881) (lf 117657945956498) (lf 117657945956498)) (node (lf 1107989974287171734) (lf 126459138850916) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14698569875) (lf 1130525562998865952) (lf 14698569875) (lf 14698569875)) (node (lf 1859787) (lf 7674728336952530599984) (lf 1859787) (lf 1859787))) (node (node (lf 125906229469349) (lf 3375473) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 8043708256622689763380) (lf 17114325167) (lf 17114325167)) (node (lf 1117015867454455960) (lf 1022438074980466758) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1085498367919587536) (lf 120960775323736) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 90671650296583557193433100) (lf 126455917625396) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047159881) (lf 9371927887421373104206) (lf 7047159881) (lf 7047159881)) (node (lf 140202699612375) (lf 122055186694156) (lf 140202699612375) (lf 140202699612375)) (lf 2089207)))) (node (node (node (node (lf 1597587) (lf 9187586568371679461560) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 119860592590926) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893214411) (lf 9298167939321234718810) (lf 13893214411) (lf 13893214411)) (node (lf 12986944728738600517664) (lf 108861181181966) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 3288604689) (lf 3293461) (lf 3288604689) (lf 3288604689)) (node (lf 31339638579237) (lf 112162668904506) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092566125265038) (lf 1022435872601735188) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129454227497) (lf 103364830920736) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14563942553) (lf 3342673) (lf 14563942553) (lf 14563942553)) (node (lf 94905178115550791936065562) (lf 9150512896649229615148) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232641372183) (lf 1022421580158320678) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175177901) (lf 122058139484216) (lf 16175177901) (lf 16175177901))) (node (node (lf 1384489) (lf 3391869) (lf 1384489) (lf 1384489)) (node (lf 13624729795) (lf 9298122885732774887482) (lf 13624729795) (lf 13624729795)) (node (lf 9224371956382669815962) (lf 1130525567025397852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2007251))) (node (node (node (lf 1138699) (lf 14020088513050138345532) (lf 1138699) (lf 1138699)) (node (lf 131404458762415) (lf 125358956118106) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132458639373) (lf 9298276031209849946212) (lf 51132458639373) (lf 51132458639373)) (node (lf 1013431976714698912) (lf 101165002326036) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1812111379) (lf 3178789) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447573) (lf 136353133035596) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085573325) (lf 15234940950) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905372803273) (lf 96768029491236) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 981886983751221386) (lf 3490139) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094124085) (lf 9150503890549486485550) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068487) (lf 1022438073504071728) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523735087) (lf 7674728344649111994430) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416524453) (lf 1523770) (lf 12416524453) (lf 12416524453)) (node (lf 125358017413317) (lf 9298122895628379537484) (lf 125358017413317) (lf 125358017413317)) (node (lf 139103322218701) (lf 6493947545257412608012) (lf 139103322218701) (lf 139103322218701)) (lf 991349))) (node (node (node (lf 1206988890464952330) (lf 140203773386943) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 62125695688745) (lf 136354877866086) (lf 62125695688745) (lf 62125695688745)) (node (lf 121509793800333) (lf 1022425976460066828) (lf 121509793800333) (lf 121509793800333)) (node (lf 134705812644037) (lf 87970996813846) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 98966248267922) (lf 3473717) (lf 98966248267922) (lf 98966248267922)) (node (lf 16577454265) (lf 123159932829786) (lf 16577454265) (lf 16577454265)) (node (lf 8855378520966094717072) (lf 1022407286104293408) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 811051) (lf 120957419880486) (lf 811051) (lf 811051))) (node (node (lf 11476967587) (lf 3506533) (lf 11476967587) (lf 11476967587)) (node (lf 138551150198964) (lf 9298194936729743179822) (lf 138551150198964) (lf 138551150198964)) (node (lf 123709622509769) (lf 1022431477239513148) (lf 123709622509769) (lf 123709622509769)) (node (lf 13577312605488510992432) (lf 127556503011396) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11745452195) (lf 126455380754476) (lf 11745452195) (lf 11745452195)) (node (lf 1035945575865450695) (lf 9298239989218691383372) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 69825364451407) (lf 8191201122429109239820) (lf 69825364451407) (lf 69825364451407)) (lf 8523817079))) (node (node (node (lf 113809185431691) (lf 3293449) (lf 113809185431691) (lf 113809185431691)) (node (lf 1080961229026295952) (lf 102266258800686) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 100949364644900102929465358) (lf 1022431474152505358) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 135805324288199) (lf 104463939911706) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 3825410071) (lf 3342661) (lf 3825410071) (lf 3825410071)) (node (lf 8120639541) (lf 139653278580836) (lf 8120639541) (lf 8120639541)) (node (lf 6241804309) (lf 1022408385884373028) (lf 6241804309) (lf 6241804309)) (node (lf 1663147) (lf 8560181059691454447664) (lf 1663147) (lf 1663147))) (node (node (lf 1026919682362613922) (lf 3482023) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 4228325425) (lf 9298167918430513791028) (lf 4228325425) (lf 4228325425)) (node (lf 104576584825608357357961290) (lf 16845946950) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1085498367650955440) (lf 127558247841886) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 90673421238059478307602444) (lf 117660227125306) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638012103) (lf 9371954909019137376334) (lf 15638012103) (lf 15638012103)) (node (lf 1008928926708973774) (lf 84671925010446) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 2039929)))) (node (node (node (node (lf 335889) (lf 1024123) (lf 335889) (lf 335889)) (node (lf 8707709976289488437388) (lf 131955220676686) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198019) (lf 9298194960918998990938) (lf 13893198019) (lf 13893198019)) (node (lf 123710025212113) (lf 118756785979406) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 10805715087) (lf 3277079) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286613) (lf 123157785346106) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843434573) (lf 15234924564) (lf 62127843434573) (lf 62127843434573)) (node (lf 108807751488355205487591464) (lf 8560172043696106668064) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 50031738707987) (lf 3473749) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559963) (lf 9298194935630231552044) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610110882003) (lf 1022435873809694758) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980484301) (lf 8191210156016643063868) (lf 16980484301) (lf 16980484301))) (node (node (lf 7046766631) (lf 3506557) (lf 7046766631) (lf 7046766631)) (node (lf 1613893) (lf 9298185936127558189114) (lf 1613893) (lf 1613893)) (node (lf 68725987057755) (lf 1044959923018727518) (lf 68725987057755) (lf 68725987057755)) (lf 2023635))) (node (node (node (lf 1812062219) (lf 139104127525053) (lf 1812062219) (lf 1812062219)) (node (lf 105015105872015) (lf 138553095848026) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939107644646129676) (lf 1022395190134030348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 843875) (lf 8191201126827155750932) (lf 843875) (lf 843875))) (node (node (lf 10134659219) (lf 3162407) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 119860592590926) (lf 103915996881045) (lf 103915996881045)) (node (lf 132506252353743) (lf 1022408385213284378) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855486620552901755048) (lf 103365099356196) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 6509830161) (lf 3277151) (lf 6509830161) (lf 6509830161)) (node (lf 68723570860085) (lf 8486430111093989425198) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076798002144061571222) (lf 15235153968) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175194319) (lf 118760007204926) (lf 16175194319) (lf 16175194319))) (node (node (lf 15637881001) (lf 1785946) (lf 15637881001) (lf 15637881001)) (node (lf 12027664488512367419458) (lf 8412724216084984234060) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1135030266232520908) (lf 87970325725196) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 8389566517))) (node (node (node (lf 95117487743115) (lf 9408965512754617893054) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703081) (lf 138554572243056) (lf 7583703081) (lf 7583703081)) (node (lf 8117504253868195217548) (lf 1022439170599796748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9003074085041039229092) (lf 8560117995003019984918) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 12080840853) (lf 3473723) (lf 12080840853) (lf 12080840853)) (node (lf 12819259543) (lf 138553095848026) (lf 12819259543) (lf 12819259543)) (node (lf 1728595) (lf 1022424878290599968) (lf 1728595) (lf 1728595)) (node (lf 1941731) (lf 101166881374256) (lf 1941731) (lf 1941731))) (node (node (lf 1351717) (lf 3457383) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 8043618184630142189620) (lf 1564735) (lf 1564735)) (node (lf 136903762043033) (lf 1022431477373730878) (lf 136903762043033) (lf 136903762043033)) (node (lf 13577312604388730732592) (lf 122059079008326) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12550758539) (lf 126455514972206) (lf 12550758539) (lf 12550758539)) (node (lf 5436416071) (lf 8486466157483194499150) (lf 5436416071) (lf 5436416071)) (node (lf 12913288357932668993614) (lf 107761535320076) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 8523800663))) (node (node (node (lf 113259362508938) (lf 3244301) (lf 113259362508938) (lf 113259362508938)) (node (lf 3959840803) (lf 119858445107246) (lf 3959840803) (lf 3959840803)) (node (lf 131405666967751) (lf 15234875406) (lf 131405666967751) (lf 131405666967751)) (node (lf 9076843046387410583718) (lf 120956614574106) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5972893717) (lf 3293511) (lf 5972893717) (lf 5972893717)) (node (lf 16711622825) (lf 139653412798566) (lf 16711622825) (lf 16711622825)) (node (lf 7852466197) (lf 1130506871569350692) (lf 7852466197) (lf 7852466197)) (node (lf 8389533805) (lf 118759067680816) (lf 8389533805) (lf 8389533805))) (node (node (lf 56628003282983) (lf 3424627) (lf 56628003282983) (lf 56628003282983)) (node (lf 4094107681) (lf 7600977394952135344186) (lf 4094107681) (lf 4094107681)) (node (lf 122610379350227) (lf 1022439175163199568) (lf 122610379350227) (lf 122610379350227)) (lf 958547)) (node (node (lf 95119232770189) (lf 139650460008506) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564335817) (lf 9298276019115222040654) (lf 14564335817) (lf 14564335817)) (node (lf 1144036915530088654) (lf 7674638246268285353998) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 13872496543863466033208))))) (node (node (node (node (node (lf 286739) (lf 136905641238745) (lf 286739) (lf 286739)) (node (lf 130304812916909) (lf 125358016593996) (lf 130304812916909) (lf 130304812916909)) (node (lf 5167996995) (lf 8486529212276024311894) (lf 5167996995) (lf 5167996995)) (node (lf 53332690018337) (lf 8191201123528620867598) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1140973581) (lf 3244303) (lf 1140973581) (lf 1140973581)) (node (lf 12148170899) (lf 136351119769646) (lf 12148170899) (lf 12148170899)) (node (lf 122609439694991) (lf 1022407285298987028) (lf 122609439694991) (lf 122609439694991)) (node (lf 57731273498665) (lf 7231916398394055458848) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10805780631) (lf 3440975) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 8043564137036567134252) (lf 1531963) (lf 1531963)) (node (lf 12544308438262711091220) (lf 1022438072698765348) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 7315693613) (lf 7674701319752812838968) (lf 7315693613) (lf 7315693613))) (node (node (lf 11745435815) (lf 3375481) (lf 11745435815) (lf 11745435815)) (node (lf 1441185969645944864) (lf 8265069188806141919290) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 122610245066955) (lf 1022438076188426328) (lf 122610245066955) (lf 122610245066955)) (lf 811091))) (node (node (node (lf 1253521) (lf 2089211) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122169894) (lf 125358687682646) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8043708269824413548682) (lf 8855464099248444571744) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 123709890961617) (lf 6789077440436839301140) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 14026940557) (lf 3244315) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337364) (lf 113263388508236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192781) (lf 1022413882503069718) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789404841) (lf 118757993938976) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1270064576834265098) (lf 3178841) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 105015911211163) (lf 8855274920576303972398) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610110881943) (lf 16845684774) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523751535) (lf 8191246184813662093372) (lf 8523751535) (lf 8523751535))) (node (node (lf 7046832169) (lf 3441023) (lf 7046832169) (lf 7046832169)) (node (lf 11953940561512800755778) (lf 8486430127586663841868) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 8389402717) (lf 5903597691702104670220) (lf 8389402717) (lf 8389402717)) (lf 1859795))) (node (node (node (lf 10403045515) (lf 9335178535360133824700) (lf 10403045515) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 138553498501216) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793849485) (lf 1022407284762116108) (lf 121509793849485) (lf 121509793849485)) (node (lf 1876069) (lf 8191291198819703324692) (lf 1876069) (lf 1876069))) (node (node (lf 12013723795) (lf 3375405) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 138552290541646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132506252353741) (lf 1022431474957811738) (lf 132506252353741) (lf 132506252353741)) (node (lf 893027) (lf 8560280132286187012132) (lf 893027) (lf 893027))) (node (node (lf 15033704592) (lf 3473761) (lf 15033704592) (lf 15033704592)) (node (lf 68723570810925) (lf 8855401021365870575662) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510288983) (lf 1022435875017654328) (lf 6510288983) (lf 6510288983)) (node (lf 17114718415) (lf 108864805060676) (lf 17114718415) (lf 17114718415))) (node (node (lf 3959808043) (lf 2031736) (lf 3959808043) (lf 3959808043)) (node (lf 127007486189767) (lf 8486529206778466173004) (lf 127007486189767) (lf 127007486189767)) (node (lf 53332690034767) (lf 7674638245168773726220) (lf 53332690034767) (lf 53332690034767)) (lf 16712114405))) (node (node (node (lf 918828891648401546) (lf 3514795) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 132503030849705) (lf 95669054717996) (lf 132503030849705) (lf 132503030849705)) (node (lf 1695823) (lf 1022399588314824718) (lf 1695823) (lf 1695823)) (node (lf 65427989127239) (lf 114359276273686) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 118207768879251) (lf 3408193) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974287270054) (lf 136354475212896) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14430134467) (lf 1022438072430329888) (lf 14430134467) (lf 14430134467)) (node (lf 2056431) (lf 8560145030894435418160) (lf 2056431) (lf 2056431))) (node (node (lf 125906229436579) (lf 3457387) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325103) (lf 8265060178308352278580) (lf 12819325103) (lf 12819325103)) (node (lf 1117015867454570648) (lf 16845930564) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 132507057856689) (lf 120960238452816) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 33538393350157) (lf 112162266251316) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028805) (lf 8412697195586731589710) (lf 7047028805) (lf 7047028805)) (node (lf 140202833862871) (lf 118756651761676) (lf 140202833862871) (lf 140202833862871)) (lf 2040055)))) (node (node (node (node (lf 1335435) (lf 1121531563521933528) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 138552156323916) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107553867) (lf 9298276023513268551766) (lf 6107553867) (lf 6107553867)) (node (lf 53332555735073) (lf 8117450176030667472910) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 2214731789) (lf 3195157) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 131953475846196) (lf 12550824099) (lf 12550824099)) (node (lf 8191291231262545068174) (lf 1022420479438716948) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66527500754985) (lf 7674674284960909033504) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 12416393365) (lf 3211601) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665770) (lf 9297996777246626889772) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 65427317923927) (lf 16845668388) (lf 65427317923927) (lf 65427317923927)) (node (lf 16175177957) (lf 114361557975096) (lf 16175177957) (lf 16175177957))) (node (node (lf 15503515811) (lf 3187075) (lf 15503515811) (lf 15503515811)) (node (lf 13356277955) (lf 8043744288718243676218) (lf 13356277955) (lf 13356277955)) (node (lf 9224371956933029675162) (lf 14496522328) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023669))) (node (node (node (lf 1646745) (lf 14020088513050675347548) (lf 1646745) (lf 1646745)) (node (lf 105015240155303) (lf 138552827412566) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388872717) (lf 9372081019704308629600) (lf 44535388872717) (lf 44535388872717)) (node (lf 1013431976714764496) (lf 6789122476433113088020) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7674638256168252850316) (lf 3244321) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973740181) (lf 125358016593996) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901283135817486237712) (lf 1022438071759241238) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132506789388457) (lf 91270471270436) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 119857170497674) (lf 3391835) (lf 119857170497674) (lf 119857170497674)) (node (lf 9224218816401005428890) (lf 8043699246124900122670) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122609976631495) (lf 1022425978875985968) (lf 122609976631495) (lf 122609976631495)) (node (lf 7449927759) (lf 8117540273311982485564) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416524455) (lf 1409068) (lf 12416524455) (lf 12416524455)) (node (lf 1026932878649893058) (lf 9371873843126332932172) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 123709890977997) (lf 78074720927756) (lf 123709890977997) (lf 123709890977997)) (lf 2007157))) (node (node (node (lf 13624369291) (lf 14093884496544902398014) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 138553766936676) (lf 1450033) (lf 1450033)) (node (lf 121510062301325) (lf 1022420478901846028) (lf 121510062301325) (lf 121510062301325)) (node (lf 107598678076773038304280612) (lf 127553281785876) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7748434236364146507923) (lf 3522861) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416606359) (lf 131955757547606) (lf 12416606359) (lf 12416606359)) (node (lf 132506252353681) (lf 1044959918455324698) (lf 132506252353681) (lf 132506252353681)) (node (lf 909411) (lf 8117414160427787976742) (lf 909411) (lf 909411))) (node (node (lf 2617548835) (lf 3391845) (lf 2617548835) (lf 2617548835)) (node (lf 139100905971885) (lf 9298167915131978907694) (lf 139100905971885) (lf 139100905971885)) (node (lf 8120967257) (lf 16845832248) (lf 8120967257) (lf 8120967257)) (node (lf 1974385) (lf 8191345268403510935620) (lf 1974385) (lf 1974385))) (node (node (lf 11745468587) (lf 102266124582956) (lf 11745468587) (lf 11745468587)) (node (lf 963883583378350274) (lf 8855473095452583051340) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 69825498701903) (lf 101164465455116) (lf 69825498701903) (lf 69825498701903)) (lf 16443547829))) (node (node (node (lf 1215997189231337482) (lf 3211529) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 797232803100295312) (lf 125355869110316) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232238784527) (lf 1022408384407977998) (lf 52232238784527) (lf 52232238784527)) (node (lf 108203214782563297027211302) (lf 6493974574551758274586) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1253401) (lf 3547567) (lf 1253401) (lf 1253401)) (node (lf 1107989973884518550) (lf 131956697071716) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 981902380672499858) (lf 1044959918857977888) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1859755) (lf 8117450194722365145136) (lf 1859755) (lf 1859755))) (node (node (lf 125906229502117) (lf 3408241) (lf 125906229502117) (lf 125906229502117)) (node (lf 139650796044462) (lf 8412643138097551884340) (lf 139650796044462) (lf 139650796044462)) (node (lf 1794139) (lf 1022439174492110918) (lf 1794139) (lf 1794139)) (node (lf 1085498367919587504) (lf 122060286967896) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 90673421238059478307651620) (lf 131953475846196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512069) (lf 8412724217184495861838) (lf 13490512069) (lf 13490512069)) (node (lf 140202699612367) (lf 127552744914956) (lf 140202699612367) (lf 140202699612367)) (lf 16577781975)))) (node (node (node (node (lf 1597603) (lf 1121531562716496056) (lf 1597603) (lf 1597603)) (node (lf 8707655931444491223180) (lf 123159127523406) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980291) (lf 8486529214475047567450) (lf 13758980291) (lf 13758980291)) (node (lf 12986944728738600452128) (lf 8117504219226196017166) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 5436088337) (lf 3162391) (lf 5436088337) (lf 5436088337)) (node (lf 33538661834773) (lf 113262180548666) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781650092016033906830) (lf 1022438071625023508) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66527500738633) (lf 7674701306558673305632) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14564139161) (lf 3375445) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124557991190806554) (lf 8043744281021662281772) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103367511432038939215151174) (lf 1022424878693253158) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980484325) (lf 127555697705016) (lf 16980484325) (lf 16980484325))) (node (node (lf 2751782949) (lf 3416479) (lf 2751782949) (lf 2751782949)) (node (lf 14161600707) (lf 9298140900131284402234) (lf 14161600707) (lf 14161600707)) (node (lf 1810525) (lf 1044959922884509788) (lf 1810525) (lf 1810525)) (lf 2007219))) (node (node (node (lf 1006739467) (lf 114852565098911132447113276) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221903) (lf 126458467762266) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947140) (lf 9298240003512342544486) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1013431976446263456) (lf 7231970434992514236436) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 3422724115) (lf 3195173) (lf 3422724115) (lf 3422724115)) (node (lf 134702859493557) (lf 138552156323916) (lf 134702859493557) (lf 134702859493557)) (node (lf 132505178595533) (lf 16845553686) (lf 132505178595533) (lf 132505178595533)) (node (lf 136905372803241) (lf 8117396144929766834212) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 981886983751221386) (lf 3539291) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094124077) (lf 9371864819434403758126) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068439) (lf 1022439173015715888) (lf 135804653068439) (lf 135804653068439)) (node (lf 7449731119) (lf 107764890763326) (lf 7449731119) (lf 7449731119))) (node (node (lf 15637749925) (lf 1671244) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 8265123241897275113548) (lf 1630279) (lf 1630279)) (node (lf 1135030266232520908) (lf 84671790792716) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 8121131061))) (node (node (node (lf 1207006482650996746) (lf 1148555360443678942) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 7583703087) (lf 138553901154406) (lf 7583703087) (lf 7583703087)) (node (lf 130305886822541) (lf 1022431474018287628) (lf 130305886822541) (lf 130305886822541)) (node (lf 134705812644005) (lf 6789194535126662774806) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10201768082) (lf 3359035) (lf 10201768082) (lf 10201768082)) (node (lf 12416508055) (lf 125358956118106) (lf 12416508055) (lf 12416508055)) (node (lf 8855446076609906966672) (lf 1022408385615937568) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 614443) (lf 7674674293757002055728) (lf 614443) (lf 614443))) (node (node (lf 12013838499) (lf 3359079) (lf 12013838499) (lf 12013838499)) (node (lf 138551150198956) (lf 9298276001523035996206) (lf 138551150198956) (lf 138551150198956)) (node (lf 136904298930391) (lf 1044959920737026108) (lf 136904298930391) (lf 136904298930391)) (node (lf 111225344864161882050265136) (lf 114362497499206) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12550791339) (lf 131952938975276) (lf 12550791339) (lf 12550791339)) (node (lf 1035945575865442498) (lf 9372081008709192351820) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 69825364418639) (lf 103363488743436) (lf 69825364418639) (lf 69825364418639)) (lf 8121147495))) (node (node (node (lf 113811198713999) (lf 3326217) (lf 113811198713999) (lf 113811198713999)) (node (lf 1080961228892078224) (lf 112161863598126) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 114912858300615) (lf 1022435872199081998) (lf 114912858300615) (lf 114912858300615)) (node (lf 131407143297191) (lf 107762474844186) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5972893719) (lf 3162439) (lf 5972893719) (lf 5972893719)) (node (lf 66524279119913) (lf 131956831289446) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241853509) (lf 1022413883442593828) (lf 6241853509) (lf 6241853509)) (node (lf 9224444023323630321834) (lf 108863462883376) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1026919682631049378) (lf 3539313) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4228325409) (lf 9298185932829023305780) (lf 4228325409) (lf 4228325409)) (node (lf 104576584825608357357961242) (lf 1022435876628267088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1085497268139327664)) (node (node (lf 103915728511147) (lf 119859250413626) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027399365) (lf 9150611994532729618510) (lf 14027399365) (lf 14027399365)) (node (lf 1144037465621479638) (lf 6493974567954688507918) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 66527500640313)))) (node (node (node (node (lf 598033) (lf 1040507) (lf 598033) (lf 598033)) (node (lf 1433647) (lf 136353267253326) (lf 1433647) (lf 1433647)) (node (lf 14698537163) (lf 9371981937213971415130) (lf 14698537163) (lf 14698537163)) (node (lf 123710025212065) (lf 120955809267726) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 11879456911) (lf 3293463) (lf 11879456911) (lf 11879456911)) (node (lf 31339638464533) (lf 125356808634426) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412361) (lf 16845537300) (lf 53331750412361) (lf 53331750412361)) (node (lf 132506789404901) (lf 107762877497376) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 50031738707979) (lf 3490133) (lf 50031738707979) (lf 50031738707979)) (node (lf 103916399648939) (lf 9372080991117006307372) (lf 103916399648939) (lf 103916399648939)) (node (lf 119311441748167) (lf 1022438072832983078) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980484269) (lf 104466221613116) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288670245) (lf 3539325) (lf 3288670245) (lf 3288670245)) (node (lf 6778560579) (lf 9298194943326812946490) (lf 6778560579) (lf 6778560579)) (node (lf 6241869901) (lf 15235530846) (lf 6241869901) (lf 6241869901)) (lf 2023603))) (node (node (node (lf 9597722763) (lf 1139548161054703836) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 139652607492186) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301387) (lf 1022398488668962828) (lf 121510062301387) (lf 121510062301387)) (node (lf 1876195) (lf 103364025614356) (lf 1876195) (lf 1876195))) (node (node (lf 10403094675) (lf 3227943) (lf 10403094675) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 123159127523406) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085573265) (lf 1022413882771505178) (lf 123709085573265) (lf 123709085573265)) (node (lf 9150634525732254580904) (lf 7674701308757696561188) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1297089471455625232) (lf 3318163) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 68723570860077) (lf 8855364992568851546158) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076770979996205891734) (lf 11812167728) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16175194287) (lf 120959030493246) (lf 16175194287) (lf 16175194287))) (node (node (lf 8560118009301034123428) (lf 1835104) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12027736546106405347394) (lf 8486511192379956658252) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 138553297944780) (lf 8191093036038052151308) (lf 138553297944780) (lf 138553297944780)) (lf 958565))) (node (node (node (lf 112711552835723) (lf 3162371) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703057) (lf 139654083887216) (lf 7583703057) (lf 7583703057)) (node (lf 8707800064226900869260) (lf 1044959917515800588) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8707908163813707907236) (lf 101165136543766) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1237015) (lf 3506491) (lf 1237015) (lf 1237015)) (node (lf 12013854871) (lf 139652607492186) (lf 12013854871) (lf 12013854871)) (node (lf 712787) (lf 1022425977802244128) (lf 712787) (lf 712787)) (node (lf 2056429) (lf 8117414165925346115632) (lf 2056429) (lf 2056429))) (node (node (lf 55528894341157) (lf 3309929) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341807) (lf 8412553066105004310580) (lf 4228341807) (lf 4228341807)) (node (lf 136904298930377) (lf 15235268670) (lf 136904298930377) (lf 136904298930377)) (node (lf 132507192074449) (lf 127556637229126) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1417261) (lf 131953073193006) (lf 1417261) (lf 1417261)) (node (lf 5973286983) (lf 8855401038958056620110) (lf 5973286983) (lf 5973286983)) (node (lf 123710025195735) (lf 108861046964236) (lf 123710025195735) (lf 123710025195735)) (lf 7986798679))) (node (node (node (lf 927837190414786698) (lf 3260685) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3959840787) (lf 123156980039726) (lf 3959840787) (lf 3959840787)) (node (lf 114912858267791) (lf 16845488142) (lf 114912858267791) (lf 114912858267791)) (node (lf 9076870067985174806694) (lf 122056126218266) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3825475609) (lf 3342663) (lf 3825475609) (lf 3825475609)) (node (lf 16711622809) (lf 136355548954736) (lf 16711622809) (lf 16711622809)) (node (lf 6241689621) (lf 1022421580024102948) (lf 6241689621) (lf 6241689621)) (node (lf 7584194637) (lf 120958090969136) (lf 7584194637) (lf 7584194637))) (node (node (lf 1324083581899038754) (lf 3473779) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 4094042145) (lf 8043699252721969889338) (lf 4094042145) (lf 4094042145)) (node (lf 122610379350219) (lf 1130525566220091472) (lf 122610379350219) (lf 122610379350219)) (lf 958515)) (node (node (lf 103915460059277) (lf 113263388508236) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638077641) (lf 9372081009808703979598) (lf 15638077641) (lf 15638077641)) (node (lf 1843297) (lf 96766553096206) (lf 1843297) (lf 1843297)) (lf 13872496543862660726840))))))
set_option maxRecDepth 524288 in
private def p37187 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xed421484610b2e1eec4198995132e239c1c481010c22009425990d790e2261448850d584da00ca5c1cc631b0a209c378882b08be359c2178bc717062f341b08f7f20bd434e3cc86e70f221dbc3b690d1901e433e0dc80ad07fa431a866c82b06ad22e64c288b8a17f1e84373882b0f221ab485f876f0cba08041a950cb814200ca864c17b05d53dfe7bf8382a18f045c0194133905220ac098c133001a04c2862c4b70be5430e2ea8be2a18308141ab50bf8f421e643e486ad10220acc32e50bd838a0cfc18950bb84ca1cfc12450b99f0a1eec365882ea16f13941cb83cea16b0bbc17380c5021203b2859c0ab029200bc26c48358e160d1441a50b185220a3c81f5057904e1d2482b50af904e1fa43a088589ef33de44965079a0f22162856c98d124142ae4a5890aa153045c853c1b9214b02b401948e191de2382851c97512b942862a38f6ea13f0944114509d879a19e246bc9a111ae213640f884d0f0a0c3a84dc9450c2942667dd8992a12f1d541278244a12b00c413b5093a05e1bda848c9971289423e3ed872d1095423604f807ca1171bb43d38592a1130eec33550878d061d52842c1b90609420e20a845aa1030fec019507f9156228e4c788a290e721cc012507d89c6146283dc7130ed9158e3938562a0f31e7c19450778e4e212a4b3c9670db141d639d8856a0cf1c5420f9066a0e71cfc12250718fd6215a820c82b0f560a3c14890410b2941be275801890cb21944ca506d893a1d62435c1d70ded15e681f86f68ac720842b18579125a212c4358779132620ba818c9a3125915e641085790aee1b448184851903e2142835c82b03ba04ac1975069805600bc0a14f93879a051a4a4c73310a124be4ca899711cd158e40e89a1134a21ac4328993125e158a433c8671291159e4158f928ac715e42bb86cb0efa20ba2a0c5470a3109ce2b1802f0acd09c6139802904e114ee2a0879d0a75419e39e86f6a0cb108420e8018a0c7207c4179061a026417e40f87db0e5a2132337c63d0cdd41763208743079a1fbc33f505b882a408282cc70910731eec41c505786d6216282ac36d10b1414e0d881ab0cb9414632086450325258e43589630db1413e36c89931346258a826c7151d3a08541328192926b219c49a504b8e12168c824c5d5103e411c417899310d624b44d088eca08f17542078733103e1de43be884b09ae15d2822c997125d410e02781292083108c00c503f8836105c00c503d9096135e26b892ea07700540974399809e0e640668018a07308bc13a503784b61d5281ac6830cd940ce4ad89a6a0631e0c425502f8c86191400c502d8fba175c425502b9336240e4ba8902a05316d438e8844a04f1d54812c995132e25ba811cf7d12d940863908fe8a03f13842cf8574a03b1c9c80dc81f1099406631f87cb0e2e197280bc1d70491405631f871b1fd1404e80589a0a013207c804495b931a256a491c95d12ea248a808c0a504e940260e1836304a2214c8048226a01f137c28b484b903e212a480c92d13462402806c92d2017268c4c948d192ea2342804c8d112ea26a2439c96b10e5401e14687ad01920ba2802c38f07a10b260d5815302e90afe15f87970591400e054814aa00308140314fff932222b2093c4e50b1d049609380010249030606180c10f593ff614183289ff71fcc0764ff98e7e01ac0318713008a076437b4ff785020ba27fac7c901b9051e3f881469fe7147429287ac9fe303342c484ee9fdf043c01946778c8219dc37b4fed82a605ca750c395082a0f3a74ec1ad0356085274dce9b1d420f6c74e4e9b87c20f9c74d4feb87de0fc422d4fe99056074437b4fe78e86105437b4fe5835e00ca7f1c0bf01ab043c06a4fe1839e1c8420c86f68a5f14d429787ac9fbf044c0a04fdd87ea00ca7edcead0ea23a927ecc20504ed3f5e10580629fab02fc15c80d49fa7018c032872104293f460518140916f264445b4fcf822605227e6c005004a0ef443688f7931e23da7e5c0a500c93f2641287170f9621027e3c3ff00653f163638837132621ac46b8979061e1b543c646c78d8e1b343c6830f12fa263446d4fc3817a036a7cfc8290bc23e7a7e0c0270ac93efe48286d910ce25a27dec74b092d3e2627288291f12165421183d09f77268c46b4fb99f4a184a7bcc9a31285135e43289a489a3134401584d68877126c202843a9e333de42ca4dd19e3237442178f1a9f2318ec3e087071f213ede14182c69f6b24b427083a510d6245c2804fb38a8e184a7d8c63f0cb53ebe44d8985110d3eb63f987ac9f5720a420c859291db207c399840f10961e0c2ba486990d223b27d4c3f9101d3e9e14487ac9f4b3df44a14fa3906a1b341874fa1905213942f58f9f883e16327cec82909ca17ac20f85949f371ef4385834710613e66415828906513e36188877f1f193e5e4d288d9932e23627cac27b061d3e4e14481d706513e460af86509f1f126c3094f8d86261b344184f8b903e24b4497886b10ca264c4d2882f0d8a212a7c4c41f09ca16524b2c6d9134a265c4b24f878a961f643db82f50ff93e1641084e10b4215d27c1c38f07de1f1c1d84f8184a21cd41b18383109a3dfe4728f7d934626827bdc86713553de627584ed0031051e3208745032219fa0a2c145004e051a7bbc7ed10b91aee013802d04ed1ae635c80310d75) (ReplayFast.packedGroup 6 0x20a441387990dce1e444908773163a204c5bd82e1180a00cc2ae90c516b130162658b59905216dc6cd8b0b961616642cf8bc285c31e643c8881316f62d64413882b180a00cc05082e106dd30162ae8c0485c31bcc37382e1048d2c2e60a85a517750b862e187990f22204c5bd8b591052209c37886e705c22c2c2608497182200cc1e48c05822a3012585c5c30f321e444098b7b10521e8c4158b0b0aba150c01983d10996004400a85b7026e366c669857115b930164148b0b096e16dc6028cf30c06366a602c829104e30bc60a85d3180921ee7ff887a98232dec26080330aba17dc5d0c3d3092d2dee2b08b61899e00ca5acc7990f22204c6b087a50f320d745ac90df00652d661ae86f30dce2d6258ec6e712421dcc5ed86b7173a1bcc58e835d05fe00cc5acc0a10492209c4158b5917420d8c5954b5986c20d7c5ac4b1d97b61adc5ce8b1d163f0bfc0194b1d8dce24843b984c10142133c6088bdb101a1a8c35b86810712191c31d8829104e206c3d187990de620ac6b08cfd05f60b441698179048e2c748618da10be62d845d08b7b16b22c7c19a82511a55430e3d187990b8614f45854cfda19a30465ed880d0dce24843b986a30d6e0e243238b9d0de60bfc01980a70432304410b497d931a25f43c64c119052209c3d18799056605d400b8033099e13046b083d105a614fc58590d297ff26144944bd791562e7e4c7888296f304fc4948b4f930a22ba585c829104e2c2c6118bff0ba23042585cb0b2186300a585c5d30bae2faa490cbdb07122e743cc87911242204c17f8b0a963b20ac1a98b1d173e2d3c5bc4b618fb61cb429f853d0b860edc42990330cd52d3e19a8b4e961f09a40194b0b8d6e1e643c8881305f600cc323882b04da0d4c0bc8b0b161e2d840af834119f92c2e415835321c62c2c19a8d5a969f057c67e492192422d3c5eb49238fbe145c491866a97af209c4148c23185e166486e4b4f973a2f6c35b8827124220a4611876b0de21b9c2b0855700663044052809f169e186c2498da10ba22ffa5a7c8271052308c37884611b36167c5eb492197b61dac35b83890c8e2e7441486f10dce1d3c49085ff0ac2155c5a78033010a029404f8da10c3611841da8d9b1b0a318c63f8d67086200dc1f184b300ae429e4878b97932221ea5a7c5c3169e174c2ea8be30066027c2494b4f8b86300c01985d7013e124c5f5492197b61dac35b8b9d10521bc4373882b124230545cb90a70b86173c2e68beb1806124c2ae895d813e00ca490cbdb101a1dac35186b70d020e2431d8b9d104e206c3d287990de21b9c41590e5173630b439687db124215740858c050ba60d8442989a912ea2574864866c924300cc04f89210b8617542498bf292432e6c1b0803304d22d3c1368b190fb61cb42a2900910a605ec4d3898d05d60b9c49080df21b241f460250e597b61dac35b8b9d217e438467950a7a14e0d846b050df82160ba2853cb9d0712191c5ed876b0d6e42fc6d090a70d4620a441386f1045e064c00b85f70aba00cc1d880a508be16dc6c28cf30c1e366a853c6b7101a20a4413882b214e35842fb90d98aba436401950bf822a30aa853c7a50f320d741734bdb973a1e6437387910ede1db44088bdb214d0e265ce87990dce1e4485f83890d5a1dbc3b690a710210e265ce86e721be0e240dc86b70edd2e763cc86e70f221ad43b68b0d87fa203a1c4d0bf07121b9c58687731ab635041bf8cf3163702ac0194b0da17e0e244158b1b1ab60d1419c90d516192c6e85f838910562e74019826d1636438e19b8d5aa1bf42fc1c487990f22204435b86b51ab6353c1be837b19e635043b590dea17f0e243cc882b0f222f6c6ad90bf1026353c08a837d19e542fe3568303217e2e7419a8b76a17f0c0c3568b5f86860ce45af4bdb8f321e444078b83822e20421c4c7990f220e244098bdb170604546794b8397b61e443cc838910221ad435b8813217e293c4148cf321be2e0c31690dca18b43146d050df8dce1dcc615c0a900652f6e3c887990712204435a86b7102642fc52788290dce30ac87190e50ee636145ed855721bd2f6e2b280331b0a20a437886e7013e029463f90eb0c363684249846f17b62f9a875cc631b0a20a43788d9b08c210c4874c5a1177143866c285ff0c1e4382873c87b13222262872c6b50d6e20a45c18d9b0c4e16ea5c1c5a7170600ca871cc2b0f221e641c488110d461ad440990bf149e20a42b0855d0216044465b8c9f21c6439425b85b7076a366c27f8d66a1cb20a441385f307aa36846ba8bdb0a2a3002871c8291b0a437e86f90e1a1b6366a86fc60f0b42304a86dc8290b7530ae3cc87910712204c85f8a4f1052209c60d90db0ac230ac2ce90dd8b76366a86dc7910f320e2440888271056353c35a86b700660e041bb8d411ac24366134836ea1a717cc6d04bdb8ba617545ed504b804a058c693c8b710dd0e2686986b5217e20ac1c4904b1a820bec1a9826d0402343c0cb8d2705fe3f92825c199033e349c68782b305912e0e41488270982132c2678bef18562ef48258c128713434c4068d910d6a42fc52786e707121dcc4148b831b3643062d08a34970720ac5c18c9f09f6359c22483b497070ad41aa43899056430485f90d30ed620346c88d8507d2093c35186b505e2293c199881b0de21d3c63180931706)) (q (ReplayFast.packedGroup 6 0x2634469491b931a246a4a0c98d12a1238e471894091eb238c47a495f91c6258248ac8e3122923fe47188fe927f24fc4af48c3927e230a45dc93f117521864c888609273264449c48f1932223c2452c9911149217e4c7885e917b263c45e478d93061e32462c9810f1921de4bf878c90eb25e43c646d992d21b620e6c8c50399009643b802490df21d4012486d90de0092431c86d0049002e431800a90c3218400550358e4a18f481a4949903e2522187c823061d0c5e41183168623208c188431590460c52417c81d105d20de40e883690a7207c4294575904215d22bbc8210aed15ee410857a8c9f18ec32746518c76194287cc64321f1438641390e098ff209c63f4bdb8c822f6a879c4b721e543b638990ec829b20940a650bb839e42ea83ac82720e941c64139070a003029480050538c7e414a814c825205140b6399902c824f20a40934ffd90563ff27f6c1ab1fd944d60208fd690b7209c42d4859904e216242bc82710ad2176413885c9eef209c7bb4591905216422c7c8290b1d0cc641583308b2b20a42ca458d905216322c9c8290b25210e412884282b719140ad439b8c860e6a33fc6410cfd197631f865c8cc318fc330467d8c8219f233dc6410cf519e63208678865320ac194432b90560caa196c82b06590cbe415832e9f3720747cd465f8c7e197a331c63f0cc5211e4128846908b20944224841904a210241fc825107d442640e910891071c3c441508b9052422a6e0c1e703c6370242fc85f001544ce03d80492263012c37b512f804a034c447886ea25b178c098512b8b0204c2894cf031dfa1fdc76e439787a6190c1cb87aca24f1eb40679120a24b1bbc0ee81db0f5a448e27384e90031448637786ed00a240ba88fce951e0a0e04771511d802a00342134f7b8e5a19b2485c81f0e6611d44298f7b1215446e0508479222944661ca83d0a22f1e4c3cd880ea22b012c03e511383ae0d9c12450d38c82064486951118f8e1ab4407510f8832165419386f6a21b1c1c0af81eea2172ba42e48adca213208440f8c22a13b1f9439e86410d464272883c6450dde44160ba8216a207101424d8474a2033c541c08eaa98171f6c3ee8c0a9c8f0bfc723465b8f8e3ea432d50f181d243c25aac7350e5a2d525d0c01108422e8287fc7e5103314ec29e839707a1205e40b878f103143f66698638a1f704540a550f987e60fe41cd4cd38abe334a877d0ef141d43de0858109102543d62ae853ea1e71cf420a8492a1e3157429d4e4785fa00ca722c7e70d6e0bf44084df19c8e37c42368e44a1df167c51e50ed8e7a12dc3b950eb8e7a13043b95091838e0d948754995a1222652875c7352017207480549a19346268482f50e58f721c0c418c81d1061438e32090d2a1c31f8463f50df8fc2415a465c9751195437675e8e3f053e3c1286cc40f1f09435e1dd8d6e906720744194f95838e3e52869c6a30fc62f6a866c1f70ded432639e84bd0ee5431635187390edd402e41888d7a016235a484c9751211430e2e9884aa0c320748308830a17f147c3d649538c52400a46ac2a512a625d446a4b1f84a22c7a7ffc6eb0ee536861aa821a9b23179431b4d618c96368a6adc1971a45304660880249a9f0094608805a9a1f1cf425e876c99e71cfc0eb8367049931fe39d885897b71ce433d4b9d9f7623925bdc5a51f652c7e0e18226925b24b44d189430c2524a63f28557101d220e31f888291670a2417348838f8e1ab432d487192ea254a40dc98f110601c23ccc72d0cd5191e4c28871004917ce48a813f11c622ca1c4c4b105c3435c012414d8be61e443cc8b9d17b61adc3738b7b0ee60e241708cfd0d461a04323881b0f4a1d3c6c28cf31252203458f80330aba042c0888c9f1ac235d41ee8d911a9e03fc6c280970dce1dcc6ad81df04ca31fc0a68da11a1e068414f8d27804a349c0b04da18f4a1e6416482ea9b231ee4381863b058a0b0c0ae83330c9e20c46b3c951131a26626adc82b1ab535866a787a510561e441e9801718fe09940b982c51ab70d4c1be8d5a98ff1e943cc8c6383260baa58fcd4f01fe361404b80a5013e318c63f803700e2220c4c788ab21c204fa494cd850f221e6467e8cf3012e1fd44098d9107d2040430884b11222261449485530a122c7c1e98015071e359c27d8c9f185f043c06b4b1f8a1220a441386f10dce35d4289850d196e36840848033013e12442fe45f38f221e645ce8bdb0d6e1b9c5bd877319fa1a8c3a787f508ce361467980970be6204c6c881010c2235841ea8c2f013e2c7a6b0cd851b220fa423387a30f3214242a98929130a24442598d61185e14fc04f81090065358621483d1200a00446b3842f1f96318a2f9cd850be61574019809f18fe30bc23785231b4117ce6c284671052209c1ea8c2f1aea027c23580331b4215842f94d2b845e064a67ed0bf1856204a493c927112f263c44b4cd38ac200ca615c113185525ee4cb897b0f1930be6c28d7508da31fa602c59d20912dee5ed8b9d180a1e643c88b7b10261adc58f4b4f827e2d3c44d488f9322223a602cb9d07122f6c5bd84cf0996191c6028d9098232e5c4374c0590520ed42db8d6709ee366a5bdc76b101a2dec0558b599a9e2d646a04b7b901a1dac35b8d4f1a8200cc08a8b59870233ca58ec5ab176d248605980e285c32f6c35186b7173a) (q (ReplayFast.packedGroup 6 0x2282959d1230a7940ce3ed905f20661e62958c03f00f53e361f78f8ca55f25444d352ad829e0582955c20302e5273e19a8341139d4aa6119809f04dd4a9e4288fa50c2d4a960e8929f24e54a8e41582891f594a8608880dca3ff04548ff8564a53f1e5c197527b851249ea94ec37b1d214a6e8098832a533137c2815297814601aa94ac09d01014a4e3a1818f0cfd4a46069928f911e2262946c047025d4a2e04d806aa5131f341a5828310821b8c19748c99192239a943c28905d14a160d18872a5071ec441951798f7645e2931c28906d2498c93352818e0a48e293fc27b066a0c4293ec02704e949ee1b381d7066149e63ea884ea4ef03344c5c4ef002204ba1b5c36b131549d63e2880e8653449419452738e3e0d3442052478fce491a938c7dd109d49be0c882eea4db0314076526b8f061b442ba517385f645ca934c851109e1b143bc882ea4cf1fb4932c36910b1498e375833093230ce44c852618e3e21028e4c5452391491e3e49246a4bf1f54917525d8e861fbc1e68678a4b71004361525982be1f043274317909e1b4c3c28316a4af0cf44bf52558e6a21428b9c28122e5494e4a48b88a4a31eec419524f8f9a2102926c6810c9d26063f687491301492e3e28812a4930a2c0c9524785f6204a922c1cf0431490e0e78248a4831f3c3d6523f839e1bda91ec56f0b7548ee2708576a4730e94328523782de0b1a91ac283224a3ff2919c3210f5948c683286f6a2ff1f3c8bf522f905e404c427491992322692916d125065d48ae20a91db8e86476a914c719244f1f3c7d852178f7a1c2c90b52258fc2216a911c03f00314886385882ea43f1f8c33f521d8e6a2cfa90dc5490a0148660b7865ca42f0d1c41b4f958e6e3e5290ac4530ded484e3de8832a42321d44c9520f8c8e221a906c031241700b42b6454189be1502904c6f50431481e20a85f4a40b00b40a1498b8e92075c4c55093825604a41939092a40700ac1d75201822a15b48ffc02b029147f601384daa3f70c74098420d841a1bda8fcc16f0e36198a8fbc719076147d61a58846a3e70cdc0e28312a3e31d2c37b51ef89be14028f6cfa50c2947ae0e88328a3d30a0c3d642e185c212ba7c5c7d50f623e2a8f3c9a523cb219441751e38e061ee441751e183a23ff28efc04300c5472e27091caa3bb044c019513d883244f28edc3cd0919473e8e78614a3b30e4c1d651d78fd21d0442b51d58e160d1441851d3a026212a8e5c7bb0b423e2e4cb8f8b0aea26948e551d191de24428e7c945128621947be882f0d8a212a8e6cf7d0aea472e368884aa3931a0440751c78d020edc33c51c5926a15da8e1c681238315143fc51bfa02620c28dec15702e146ee48f899ca373028412451b7871e0f3a8aac5a922aa126c8a1d143133946d6418909906213e1638285470f7e137c2d283a50a0210dc481891c8d631ec43ec918b0a923e141db89310d6219e28d9c5b522d546c63a087e907e6100433c51af8cfe19e40d886c2a35b157c354880ea35703147fd51a989f639328d3d0450ae946961db848ca3471c5c3e5883ea3430fcc1fa880ea33f26348cec7f92337244c4c346b192a21a043fc465b8d62196a1d5c71907563ec28b6c71722d946661d29180a32f011c03d51958f8a44dc2008812a32721944c45191822e15b28c7c1bd0d7946363d986850ff5426e4cb909aa317138c2a48f852313145c8568930a30f075c1945185808e020a8c1c68520ab1c1482a51818b3e42f44b5517f82de0b028bec9a5208a25aa8bdd00d106d45e63858836932f41144328996a2ef004403d517590c222128b9c7c9058545c6071916f912e218a8b6c7cb1f6145ae38e883ea2d3011c8465167808e01f28b2c629102d458e25a8415091945863a4915f8fc2215a8aec74920e1166e2cd913ea2b71d247bb515984f60c5a8abc64d0a02247c4aa51558b52454e384882ea2a31c742d9883ea29f4034417514d814202028a5c71d108145263a39070a28f153c2cc8612a28b02ac0a1514390ce184a7d9c5a71f65450627185a3227f10242ba513d8b5e163289dc7470bd2215a89cc1b302f144de3e28810a21f06ec35e510789c243d62078574a17b140448d8930a1731ed42a787f8a1131c242d49062a0f3177c272858ca0ab0e94326501f8e0620da804c1c7062d3fc60dd86c09fb31f847eac74710ad3f1648390ad0a2d3e8e04f80809f2b070c4b3448f8dd2123a7c6c38f07a53e062a487f892d710244b54f7b9056443a78cc81d1f8930ae40e8fa2934718fc88349238c7a248a4cbc81d21711b264148f188d8f1b243634991903a3e324c7c81f1f01196e31f865a931b1f7c844498b904e41e24c2c735201123b62ea88ec930718f47bd4981904e41524bfc8231f291e6631e879892f306e461549758fca43d24b9c823217920d640e883492d7208480f49698a3a3fc24abc10f1fa9253e0528fd88627208c189464d8c761932335c63d0cd5213e40f884e8cdb18f433648c9932e232248cc9971231252e4cb894e90eb268c43a49139346255a005c96b001523064b588c090ff25ac43f488992d6222247dc96b122523e64b588fa91e7261447948bf930a22fa44dc985113522464c2889091df261447c48cf91de233a492c94b1249247e4a5891e920b252c482496792ea259a4b0c97512e525464c6898a91a7) (ReplayFast.packedGroup 6 0x3963a0885c80b3016407293511e010396072803100561d3c704c98104e9039699980591d5603948eb874f0bfe4ca49aa8f690c223dbc704856b1eea4c1c0168027022e3c0413b8f1503523cca9aac0590e9e17fc9a88f01015a4cec26c5353829e1a2c0c088bd116a218c3498162a6a3095c9a1c98113614ca6999805901ca1d3c2ff8fd922c24d0c9948f01269b095c4d853439d561d3c2ff8f690c223dbc9a193531e014d0e983880d22013826360802d0ad50166072805904ae26043f68fd514f2172c53d4059a6661d3c02c84a31c1226049a84e0980b2119c07291d70e9e17fc1ea8e0909b202b405093399dee11c46ff4e0980b2128c233933301ca1d3c2ff8ea51df63d5c09e86070c0611c470c809f268601fc13a82711c1200d40ca81bb036606b40ef8de500aa3dac7628ed3267221f202cd33301ca1d3c2ff80590852129c4c09351269a3a9477d86071ec64d4e93e8564a69b17fc268934f1fb24d329a8c02b006209d47468efb0c0e0ff477e534f815a136a9a6c5ff1d1a3bec30384db1dfa4cfe013856a80b34ccc072874f0bfe016499f86090c0e180c4c08e099c124d34015803107fa09d477d534d8aca00b401382751dfe3bec9a5c44f09b5382677e8f631b1a38229a4c0a709b14cfe2ff8e8d014a4cfc75286051d4e26049a2c275268300c40168564a67f33c44c08e09814a209c1388275265207e4018874709570bb426d4059a66603948eb874f0bfe0164042813d09563a346de8ea5010e37ec9a18275265200c401681bb035a06e47ec847f0ad63ab47428e911d464cfc7534059a6661d3c9a093451c1236f402c8dfaa4fb00b493e4059806e01629a3c0e1000e05fa02cc071110a2e5c02c81df1c3b26041384e09a68a03943a785ff0c12181c3018e0906fa4d1c0dc8e1d25fe37949a48de69c3b06e470c8e1d269302b41fe811704ea45842b553479c024bfc6e74e09904e4d2497f8c7d1c32387470f93471c114d264138c611bca379c6f58dd7268f02b41fe84db09b210fc22687471fb21bdc2b581f70d754d1699988270e9e17fc04f934304e209d40dc93451b9e36f4630837d0c12375c6f2820703ee4ca423c87470ded4d1604f874f268609d40d681b30376065413881df2666016c43e93451d5a3a0c7429339917222fc0a79338a68b027c3a7934304ea00b401880e50bfe1824303933b265215947b153438e9208cc7bb5341a66603943a785ff1b9a3a3430486071df63bf41fe92ff1bfe028426c8fd904e54cfe28687f70cd2302299ec6db0dd2118299dc7ed1fa94cde390923ea5eb02d497a53338bfe0512983cf6920971d447ba468b8d161a0c8255205912e2482859c03100521362072c0e504ae45744d84f2d8d060e9a072d15d229214243a785ff1e5a134499484291e0242cc77e83fd09b2021405580a1014e3a346ff8dcd027600dc02b887d10f2226c5cf807108e23bdc29580e51cb13cb68ae914923ae1d3c2ff8f2d26664c1c2559204a60f45248ae91d71e5a4ccc99b874f0bfe4c1c2539204903700f440d53378e9e17fc2519205a40a3a92983d15d2666475c8a48f2d0e9e17fc9028ea50bfe1d3c902827103be12a499b8275014a027c6de93071bf54cde0168195037206ec0d981ad1d223ab47418e85029e4cdc4368863116e22f499cc1630d06060a99bc0fb01ea38c472a9335817a035a902c0a9240a09d2999d1d72292457479685ff028a3a32998c0a321f54cb695080d70ada1f2406050278dfa409a796cf2d26573c043048efa9e5b04f409d874f04e2077c9968275006200b40ca81b903763ccc3048f0f1ed60df479682052656379403f8011006a0f4402a8f5710fa4cbe1f086469e67077c09e813b1ed23c5425384a906fa353c79982051bd94cb60158027014a027c9958f691bda388425184a7260f00dc9838070a657142430486071bca38647b1803700aa21f443c889b173e01c42388f5707a214ac00a8e671242035c72450b38bfe181c8598e8ca65302b426c803104e94c9e37e87bd068620c2992c7ed10b54c8e3f88745032219ea475c96111d54c8637086f504290bb622084510ded0b96176879f05c94c7e28980e2a63b032c020832102694b6696c8910a637032c3d6531985021eb298bc15702e94c56069800100a94c4e29580eca62314242b2530f817e035a986c2d9059e1eb2985c2df0f594c2632c83b0a60f4bf402c530587a21a7c26c53038082019244ac8bb11294c061c78f8d0d420ec297fc03700e2015c97ecb9711094a3e069928f01c54bee1468018a5f30f3425b86c095174afc4434a7f94fe29e42e78a8aa5ef02e409180e31136229a0c2c8c303094bd601c805525e7048c4518878a5e300fc04d807c909b3df47dd884ca5df1ea43cd82eaa5db208c975896711ba26a442652eb8f021e24974d01b25cf3e5c18752e5836605d2813d027105d4b8e0da8172a5c31f9c17352df8f76169c41952dd81523f3a96dc0f3258602e444392d99136038a1c4c3e90c22025c1c452d789ca14f296ac9510ff54b4e2e98f8aa5a307fc03152cf8d8a406a464c8c907054b366b3864ca5971e1418752c981720382963c08b01123a2a962c10f056a0c12961c03d00e14b0604b808d1bed4afe44d80e0a57b0fa46c052bb9ad634743348d8aa57308cc03d52b78e161eec41852b591c6)))) (q (q (ReplayFast.packedGroup 6 0x1afca3bcda31b1a1fdc6a6547585ea3532a39c68b0fea1c7ca3294730fea190431f86b928e2368aa39c6e50c7e19043b6877304d6100435f5471a8e2294e31f864114a61a1452554718c7e1904a37c6890d222922a36d46d0c22183c6c3546d9af218346bb54698c7e19140db8174a8b706dc10b51578e0a0e948ab543d89f635928d0c48125e12c3613687728d17516c4df834f0c7e191438f81df28d22c340158029010a508c8c7817523424d2c678813b1a1a368c6b2863f0c820f9c32581a314962924012868b11ea360c004946ca69718fc32183b0a34300a405380ad13452c3638f834f137e515ca2d9469287a46848c78b0d080251928c7c63f0c82463c887942ea34350f43cd863f0c8a1e4c4078cf1027a04ec9a5803107b2468458683f902ea18fc6d18d731aca360c686838d0346192c4368a4b11e251b625383a6a69750f4678813d0f361e4c40786410c8651b46b983d128d6119c6cf86091b06136c9a5847f0852318497f8c7ca8db1e6c3c98811101e045c01986ef0c8206bc0dc943b2696368c6928d831a7a19a43a88a52927f24fc437546b8c82190c29183d2a8d351a435b86b50dca51ac3b989a3014e50f4723942ea8d719043cd86450f2609b41328033032643dc17f92eea8d31e6c37287931022203c3b6876f28b2045c1fe90d4a8cf2e5c02a545ba8ae26fc31f871f149a516c31f864128c2518c35f802b005e10041ff814b28cb36346c1861119e1518e014802d04d606f40a5942ea8c31b9431f86430eda1dbc6d182011a1a192c6b2945f889251761fb83aea8b718fc32086b914b6368aa2cc26b037a1dbaa2bc7930e3e20fa52dc63f0c82293452d94558d062952a29c10f01b9514631f864113861a0c4e0544f8c7e19044f789ed0d0627aaa26c3f7014e112c26d544b934a236418854499a960e0469c54478c7e190ca22c3f90761510e6738d49070234d2a20ca430d062912a1fc0a7269550ee08b8033037250eaa1ec79b0f2650b487d8812a87706d410b5439869a0dbaa1bc0a709a550d635a876c961b1e6c3c983ff161946863cd8793234150ce0da8174a8631f0432582a4a85f33c46a683811a7932c66b78d890a2632c2a16d4231f9d50ae132876ea85302fca13c041205d509631f8641005e00b435e5423805202a405189a2a84302b426c541f8f96211aa0ec7270faa406a90cc7cf2431506e38d8fb0a8330fcc2b45417871e0ec2a0ac41f092538066ff83811c01504e456888f01a54c2e7fd930aa823054c0b8540f814a018aa06c1ad037619f2a05c2890fe20ba2a04c663036e3ec29c3c72104353b863d993869bab375475d81e51dc1501e05280ad08bd1da604e91968ec71da43b186f6a80b10642d78590a0831eac82054038dea076c0ee86c8a80302a487d53ff882a12dc8ed53fd883216329fdc34325bd4fe60da8178a3a71ccc8e953bfa1c643149fb81ad277d49ce3e29272a7ef1ce4351876ca13716742a7909aa7eb1c449f9c34b249d4fc64c387fca7df1f9c17453eda37e212a3bbc3770ff91dd63bb86db0ee94fae38984c70ed9263631e898ca4cf1cec93353e9820e03b29f3c82f201a43d29f2c92d21e93de67bc9146a29317c48a453e38fb216742a593e1905e464c3fc53df8cd61fe41db85450a714d4e0d19352a7bb17b442e4e978f8a4542747ce8b1d2e0dd4747519f8e5218f4344919ea7b71d1c7bb53d99226264a9ebc99b12c21d4a820c595084a41029eac4e50a714f4e0b28c2ea7a30f343f78538a1871f7486153cf8fce4f328d4c6910ff13f9e3208fe69ea73d4c8d48f6ea79b20ac7d353cb934e25443fc53c98bbe049a9e3c41f09194e2638382f502be4e229e2c6830e4a40da9e1c5df22794e169c287f8a3371fe48cd866aa78301ec24853bf815a09ba9ded01b0da60c3a153c8d312a225f415384f30ff94eee3fd895112e14ee612d81eea06f1c0481b53b7886e12643b653b58d3e1ce43b653b38fda41d29d8c73b20e14ebe3fb850090ef259c43b53ada55e406a9d5c5e923ad4ea68ec83ad071e14e29d3c871126525563268437120b24144aa4fa9876a0fec7d453a58bc6215a9d1c1b702f14e861fd83b4a73f1c9c1b092eca73b1a8440a539b877640b42eb89a9121211ca5cecb9d07054e6641387ed26314e5e12d8382a72b1c9c37f84a70ea54e4e0e2830ea7231a041278754a10712d48415381a70226a29c7c5df0a7130be1418fb7185e0b029c6c94b12dd4b5696a89a6a7171a449c4c64f270a1fea9c3c6910c994e164a58988a70704548a24977919e25da9c0c9610ea94dfe3f382fb1fed4df63de833d10614dee0888564a4331c6c90c5235905648d29bcc5a726ef1eec41753758d6e00ca9b9c4d109b6028424b5371818e0324401c80710061eb29b7c013001a039c959536d81824d5a9b5c29f02c14da606480c70f594d9e01f809b00c60194978807b266f10543a59336a6cb0ef49b1c8ff11154d863a28244a6bf02740a0531382164c4a9aec6db0dd2117a90fc6bd243e1b0a232c4650dc211729adc459088e1bda2f9c0970be612b29acc28f03b60cba9abc10d01ad08fe11f9336830319a40c05355812e2444256846725e122f645e817f043e01ea9a8c09310c54ca637186f508c14c1e1ff84db1eeb1d943af86f69e67189c3b9449591fe2282247c48f0929) (ReplayFast.packedGroup 6 0x559e2258064aacb17fc0a155638c3e0512a4ec0a7293955864059518982300e40498c112a755526aa480d2aabf1d94361421d88fe01f2109c2130dc60872aa3d54710c5557624a83c0aab7119c03e5559878223fc45080e2aaaf0454a755413a82604faaaac5810b75545e08b9516aaa70fec1d8555187ea0f4aa0dc171283605d2aa7c0a32a9b1154032554b822e20342008568aa932234aa3c89701c155160518064a4830a049205543802a0e2c0768509077955061c783ef075954fe22584d2aa7b0fe42b2553b812610bc02b55398862015aa9bc03900ad54d63f585f129d15456488890f11de2e5ca8a953387ba0ef2a98c57115a92d3e0798b4f01c554be0de8032aa5b045404e8148aa5700dc0438070aa531ab4a93c70f0edd54969b480ec85c70b7417187acaa470fcc1e75521807e026c032551f871a547628a83bcaa3702f4076551985aa0b2c3d65517837a0c12a8ac00500ad544e0208fd2a9a302fca6855118f920a0c7f94ff59fea035aa87c0c101ad54361ee846b09594c565cb9314aa17009c015856caa130ff405584d2aa0f000402b550581b23fd67fa80c0857711541d642ad855a05d2157c0d9055e0aec3d655038e8619eaa80c4b504e5035615a80d4a9ff0ad47f140438086011437b54fd8a4e53c2a7dc659075d53e62378070a6130fec984541183565042a7bc46d00e153d61c68669077d53ce1038270961b1c5458654f1821649b2a77c9b9137a17544e554ed8136018aa75c0a3006511e623c84830ded53a63a3885ca563123c20a848d267a1d2c95854e7866a0d7c4bf54e58f6220c2a71c361038a2132a70c39307652c2ea708b0a963b1c3c6874b0b9616169c58e54e18b422c2a877d0ef29bf16842d58a02845b08b411b86f683eb02d414f80d283db07b436681f4a9bb187c0a148b7829e21b443788b711860584128817e8307230c0c154db805600a41d8801702e9536607b83ed2509535e07980b9169e0382a6ac531019203b2a69c4872229534608880d6a99f12241e74fc180563f02a66c3ef091246da7e3c0ad1f8d532e01e806ea9930aeca2954c7939653164da83651361530e3e687cb02e93f2e10a8fcb043553062898cb2a97f252c4ac4e9d9d3a34ac17454bd811e016aa5dc0b501a622344518122a973011c8175441a8822902a5bc08925b552c66648611198d4f9637794b09a8713849f24c8d8c22351a14dc29b19f2350c1508c8ca96b022463a54b39efa213aa58c21b25ca0862a57c2fb286552b664280fd19c9525e07880b301c12f4e3209497074a2f4c5e8c68317a1525e3488685074a2f3a6add4971ab6342aa55c10101f23252a54c09b256148169028862a94f023ca52c03900a94b9631f864525c9528e088856ca943035c16153358132022c63a4c8f820a4cd20a5c10d02950a6ea508c8f0536321aa50c29d053e33eaa4fc02d02d20372345c71f0f261a2c420549d889e0192a4dc32f06dd526631f86432915525e0d1819d19e9349e0a78d26a92b043c98754938c7e190c1d95491811e025c62b548f8c8e21b443e9315911e4c52504ca090d0a281aa46c00d01ad522e22a83b2a913027c1198274a90f294c6675485857250caa41cd810c22362aa40c03f00fd51ae1f9946aa8ff36246728ceb0c0a33826c4cd891aee181c6be4d898c2218246c4547d992a1844649543d822e0fcc2b64a5b90e622c409f4a43913a038a345ca5b287a0d3ca19868b0dca1bb4377863f0c82190c3c9871f107e46cc30d8627076651fc521920b28de50ec032803f09260f44a3e547fa86618fc32183b30c82157c2ab880d07a651f637286ed091a18fc6868d651b4635cc6cf8d830c9611ac50c543d869e296c34587932366514c64e8d8d0c7e190c1d9943ca8eb192c524547394a6368aa37c029004e0c12a31c22318f5482e01780310609294e31f864114a5296e34587930e3e296c9058629107d515e315883ea417296c345834f0f2646cc6c68b6f0c7e190c1d9920b1ac9513e2b88cae96df043406e4a5b96de3532529ca5b28de294a5b7c34f28ae518c38f868b16de513c37287930eda20fc3139476a8af2dbc3cd863f0f2651cca2b8811149951cea318b6f069e513e3cd87931022513aa34c0bf01b5513ea278a5aa8c72dbc6d1487b90f604fa5b7d463069e1a2c31f86410f261c7c41f91b326962dbc35f81bb285d2dbea34879b0dca1bb431f86410c861e4c409861b0c4e155c95083d3091a35946868d731b0632746cf829f08d62d8c1d28b6ea8c70fec200802f069e03746b294619b1a482e27d8c9c96cf0fdc9a54a438c7e19040de86bf005e0c12345d20b0d16290c5b354338c7e1914a1954578f261c7ca30883e948718fc3208a430d0a29025b3cda324161a2c3fa834f0dca1bb431f86410e3e1ae4a3186bf005e0ffc1fd83050ee6081422f945728ea2d9aa2bcd831aca10bc6305423801a0192905c68b0fea18fc320942328e60ff4a2b920b0d7d33763258cdca89f0bd4a27547b8d0a2702a38c0f301c5515ea11947307fa1a2c3fa834f0c7e191438f856d254200b408b817528ae368c31f94711a9a3274686946128f30a7c4f554738d16153c6c654638d161fd431f864128c61ae2a16c79b0f4e1904321853f0a7a11ec1e854238d161fd41a7863f0c821c7ca39942d284643ec0a5802f005a)) (q (ReplayFast.packedGroup 6 0x362b27c3cb003159360d78192ac97029cac953c58df61a0c9e2938d24b1592608580ecac8f02a40a0536183224d82937c7f124dd056e3a2818d02b64e8c33d5645a63604bab21c4e10af559060568276ac7f1eac1908592a0df20ac19887ad263604ac837563d848a4234126563b851e4eec198465da81200c41fd865ca0a7414c0c9465d82e219727cccf990dd63ddab1cc681206d58de38081f089df004427756358e36080432e866307f63fc28cfc7b5233d58cea01904106615026331940902e157ee144927b09ca04ac27590b5031600628d3c7130e7a1054879848d29da505c22f50c3a186138c2e991a7134952860208068a5c716d4afd4fb78506528405f8fb725c60b0aa50c283185e05cc01681b5294158c638a8772ac5f06443f8932305ce1a0417887faa7231d1412293910cf558b612b9380ac5710643899092a59f07540c5815aa36b43944c98fbb1efa1ee438191b506261e14369901a91cf1c0c3dc864e91cb1f543d888e711ca21947be92cf106156ce39595b2ac5313ac211858ca5ab1064810437ba7021f541bd92d4ac4f1cf42f08492a6b34eec9ac52d58d224b54a0e53818e4e1beca0e8691270144361a0825103864432b12c7e110b1425e3a2932303221a0484b561193261b4cb08562383a23e62b10c1cf0e2a1bda843c257210d4f0e27293c2ac3f0a2419753bb801e004c09753938b86215a7cdd3bb0ea9233e1a381c304a63e6c88688cf133d46fe8df901a96c313345b048a984f60cec9c9400b801622a409144ab814e12aa9bac6b526e948b6415922c865320ac19450939056424a4b2c81f12c9586e378961aaa2b024ca8a42af821e0aba9c4c7c127114c161f89304a5f30fd497c438982020e228c5c7d9231544964159124ac2f0cd4b0b560b8e32582a302c3e90c0957961f695e4a3df1eec8f755b38dfa56caa71c33729c554464159510a5b702e496d4b4f81722d3aaa3c0b92a8d4e6e079813ea5d71ccc9cd46cf8d9e4baa8c0c4e1230146663df919893471b744d155f981ee57e20fac0fb03e9567e227959eaadf0234ab754f7811a53daa7cc08d29f153d61f394f4a48318fc920531f81ee4c7aacbc4232b2d516638a9458a5ff021c97f4181833a06029b5c1a126d54c061fd9300a35b1f8c8d649978b42265a8c6c7d723194536240914cab9f0fd4ae74f6188363d82156c1b50559546e082951aa9f70feca7d42bb87f20aeaa84c62d2a114ab60cb92ac9dc31bec77053e58dba4f924c6c72f13194ed638793b4a54b0d3495252938fe24a4a955c1b325554b1e04692c6a583026496049838fb6260a490c0f112411e663ed87989a5706b46954969872625a24a7c1b9129d57de04d95f6a9db00fca76561d821a4c3aa0bc3ef282d520604d948081cb1fa407251f98f9e47e28dbc3ef236d053636f814ca00b0fbc80249658c7a259482f561ba636013c09b5619866a095cb0b55cd850e5732b0bc35f173a539a922c26524895856470899f1065584e3f09074ac233eec18750e186d24382b07c6ad11061ce4b06d5410cf1582e34f93b508923ec2b04c6c50d9a4ba2b03c4010ad9431e0dc90c6ac0b06cc0b8560383761b0aa64c10f299156161d69585076158061f4809910c557fe053806aabfb0ff42b455fb8e3a211aa64d4c92a1d57e628980b901c557de01f92f10e9601eaafad1670e96465aaf9c7ef0cf957c6018802b04e957be07b8646a44f05c49138172abdb1f1c32e55eb814212048b355e98dc2124aaf3c74b09211816302846f095957960d481038206191aaf1c7150ee157860529592abbf027c8cb55dd8dd61bd424b55db814e113c98155d987220eb2523ca471466169c51e55d788965502aeac0a100fd3f1e0dd8fc6aba7013c02686f6aba310a4aa055cf8ce211f41e85567814e559aae6c2850031572e29185f4ab931cf420a95c78e261bdaae2c6c902520062ae1c7090812168c21b4b1b820e2c6aae0c7eb18fd47a641591e8ab7f1c4c20a90f32b7b08b4addc09f226547be2d591eeab73101421b55b78a9e169c3fe87830a0156d68128758ab67095c3aa55b18f8a46caad7c7950f3a204aad6c3f107a156ae5698ac90ba22b7aad4c8270e92215c3cd86f6ab4f04340a04a8ba58602e4545533f973e225c038800101c1092e015933e8487092c375824284531cac11455a58d424c8aa0fc717283d568e4d68850ab4316442c984e50bf5567e41484510082422c0215591ab22116aaced1f708c1117622e84610e32505aacdc09d22cd566627285ed0b19030e08680d7261e030c2c9559780220054275812d0b25565605195938082018a523c599148d467e3ef8549233d3d8602f8f5983a6014270dce1b1ec211b47ac55918e42018c2324a478b42291aa8ec3e3071a11aca8e5515aa1a11aca8a492b90e624ac2a94ea1891e3e34aa08ea10e86124aac7c3ad2a820e442464185830a23f2ac6c5711449562e1e7950307a54c6e066931aab1310c4ac3c037010e015aac2c7190cb9058e0fe86f6801300240b15583871a54caac0c46b2a6555fe30085710bb155f60a7817eaaf70bb4032557987c621ca96dc03d011203cc96d92f70b8e2d3aabbc467258555d6088957387fa00caab8c3f3006555be01e94f6aa8f025c079954690f721ec02b556d915a04faab5c3f108fe0f3aab4c48925e1) (q (ReplayFast.packedGroup 6 0x269c278887112a2193c14a87fa89e31a4431d87d5103e1ed44d489a710e22544278897caee7207c31e872d10ed45e639b840512c525ce19f897322f15b2e20796caaee31fb4bb7c85910b61d1c2fa576d8dd608621d4c3a907355dae3428982a38749748e193d0aed31c5410c466f8e5a19babb3d1c71331453e8a790d8aecb1a4461251c78fb2152426f90ad12a2145c8e39694aec70cfc95b497f867a25fab6ed00d2db95d8604e807ca2a716ac8a952fb85164beabafc7cd0e3e0d3c4205599ab321ba4b8b45078e0a141abaec6e92e995d6e3f585ed20e95d66aff96610ee55d5e95a85d8ad5720a43f585ed2b32049c37684252d555d56a7188c6aea71c4441f4973a13225ca464c2f50faa2322ba8c91b1332454aba7c2b10f595d3627285ed0b295d2e3ea9742ae9317047d057479f2e47caba2c733080a4bb29eec7cd263148e67dd88a892831fac9ee450785e20e943da8941123648e482a815d0fee0afc0688506ae870d8cb9a560d8e72583281ed03d12d55d0634f925cac1b1a7cb068fb0a76f1c141d284090e761c4483a85c312d624cc438890320aa1a049db573f9c963db427d8f50ae7b1754883573b8b66211a3c6c81f0f195ce61db8146a96752cc4c3571590462364b8a57378ba6472ab9ac73520355c4684597110b255cce3f88bdaae6306ac0c9572f8c7e1f2c9e656158e4e1bf48df53bda66e0dba5bac6911dc213dc3fc4b1990521cfc7f048c98682263a36ac341221a094446446cf89ae43d2153c3610faa207c17a827b066a1b3c15388db0da91e36367878d12fa238436ac9a727791b3e36a86ce92ff58544bf4b0996122dd41a08b1896130d0c1a28b08a5374a6c80d572d95d62b542ea8abe9e4b1cfc4354e3f9e623c9427d8e3eae571c2c1a291beac431cfcb10572987f215b2b93c7950a855c967548f1307023bfab91c1ad04dd5a8e31e840f2d4556feadf90ecad5f14f43d187a709d2139cb575721825604a4817571faba65aaab8ec7eb0bda216ab8dc8270e923f82b8cc5ef1fa95c5e2f69070add35ba41985715adc625eab89c69f0ee15c4627584ed2d5f5abc37b567f8e2612dcb3f570f896e105422f570781be5c1ab86c3f707692e661d28b98ae170f2c2135709869a588ab83c2f11fed59ae25187292cd5552605980f12a9159e6ae99678ae0b0a241b491eb869a47aa7bcc4a30b8e3de4b7c48d585ea23529c5d60708024e2ab7cc5992df119e63a08678a47f1c7c345923eacb7095cb2d570387f20ed27dfcfbf2b715c061d28500adff1f2c38b8662adf7095cb7d56fd85ea5862446c88d01a55bee395875891ab0d0446a56f98b8e441a8ccc4e1233146469059190831758f40c59042adef075c39f826510520d9c93d8245025604a40c5902f20865882b7ac41908c15bce2d58a109ba710bc6e956f18ff213dc32653afa0aa0e949d756ef8d3e4c8ab6ad6d50a015bb63f99124ad071184b418462add71bb43d656e983a20d6ab73c7430cf15b96ae687acadc71b543c4830ea5af155c3f292d68a1f143c4be53918ba243620c6c18d27215b863f387c905f62052b6fc331065a0a0c1ad43a78c960e9ab6ec5a12475590e2d09642a8131f1ca0456db87d6191ab6cc3a52b715b5e3a58492adab1a041ce8fb0ada71f8c33c56d181fe296a40dc08d095a206c48656cf81f6140ab66c40512cd5b2e39b8966ad9311ac33556b3a58603fcb5956c782ba07ba278c7f909e23b82b62c68126455b0e37a8216918305fc460889cad831f3c8f450a7a14e12b2b5fc15303255af639286890fae19b29cbd3c313e924be8ea892f272d5aee5eb813e90f700e4047887aad731c647d856b7816a034aa09c0b501f2504ab5ac6890fae1fea9cbc345272d3e661b48f98ad670fac90756918c7a5a42967c28b259d5ac620f85e10b215abe0ec81d500315ab624e95b8ad574c6c09656638f7e1bfcb319054ad530d7c0e38312918b140448f88c4ad4f13943d656a58bbe4f52b51c72f12c55a8600b83a928115a563da9694aca71ed4b29521b89be486ab4fc74b083e1bdab4ec3a51dc15a6e1d88464ad33064417348eb91d640dab4bc9112a195a563ec8f80ad27025c5a7538b805a1b0a46ac70102be1a449c5864f0f0a23529c6c7290d221bec1d2849d1dc24e343a956918fbe25f2b47c17b05e20b9a5cec1c704ae2e74187467b8e821fa433d568d8e8e4102153c7b5054d5a2e1fc83ac8af7167c2bd56898bd253a2820c41520813dde3a4836d1eed5a1e2158758ad0b004400a812cad030e4cb40568389860ec2b40c3fb075959fe20a8460acfb1cac81b567b802a04dab3cd31b026d59de552833714e548de3e79236aceb06e413743918722109ab39cb0104ae2a22b38d2d52605500e0e8828306920cba8f0c34923c141b6394906ca08312d42494c3ba80641041974c33987630cc3428c36acdf1a4461c566d8f3a165222bc44508ae1bdab35c9610eb115ee270857aa7171bec9c5457b881215eab34c04300c9599e9e1812e9f973f2c020821aaccb1bec34896631dc159762cf965cacc74e343aa5661814a01aab2fc6db0dd2116ab2ec7bf0df61a4427083a5081219349d3857aacb71cac3aa456786ce159a32ed4090cba0eb281dc0112075596600a80daacaf009448a84acacab00bc0a056538fb215243fe56518222) (ReplayFast.packedGroup 6 0x187c2c9584d8b7e18ba0f0c6d703c1612e2d091e2a5270f34bdc91db252603ac83252cb90a2213c36992ca9f7f0e947df534782364d1ab65c1c72d95612686c85a122f560b626f982c8a0b13841d2859f0a09611e05a827f20114a46a4b80b3252160b62a38500927f10242cf84e10e0a0e9440f863b305a25ac8cc8933126221c448189671236415421e84370e5a14140d183eb012603f449f51d1ab064744a86502b8df616ac1d2902b22a561163e489c6ae6f1f74b9b51af8e861f3c3e487950f1e17949e883cd0aaa46bac21c72710a16106c1a87030f5e1e3c9c993e789c216849f3499589464de44ca8fb2b07f02b426a502ba0565ab2c1ec5ab14195b76b6e9378af0b16ac82a8d67106d5b16b629054ad93207431d85a12d96266c8f15699ad921d4ab00d1a70b7d426619c96a9213253928e1c7af0f2a470a9ecc41f0b2908861b38567056e0882398c11b0e6147963d7878f0d62471c3658999105d410e20c8594a01b117c2e04a9f86722a7a193c32721263f2c0b290428e6315ec335d00d22a508863cb878f2d3105f639887d70c7a168440e86fd0d124f649f0882f204e47940be85511336266411090a312c25b2c4b389510cd61d4c20997852c01464e8c99152a25f04f4897583b8e764e92c1cc7131e4960de2d78faab06b1f3c4e0519d8fae46744c157078a4e09ca9f0c7d70dfa1a249f053d98dfa5af49ec882e8a331ebc3c790ad12a21464b8387fcb03b1ccc2ea884aaccb103cc0e4b759352269c438895116e925c637d86910eaa59944b884f712a21ecac19c99b12c256ca61ac6890d0630d2c17c7c7305d60c6356877483c3078421e4f85893610147c2582f8e761f84854493f927e1a725bac7d516e960b64b593a72501473e2d387bb0a9e1f548e7582b8e8e1232c14c48d304f0fcc1e95825883e17bc2c65823808e04b2854c70f0d5a54a4888865b0eda42a44084137808e04dac10c5e52a3554be1ff952eb03f0bd43db87fab03b1ccc861581b84b641b25bdc49b0b962dea8f6c54b23d960662e698178fba41dac0ac4a30dfa184c4ca882eb0271f5442558118b92472ac07c851132e2692c06c257038658dac05c3a51ea94d1e20c974ca3cb1ed437e85a123ca5a52693c1971a4d22fe44d88bf268d602601b806eabc30814af058078f5a4c6c2c18134b00b1f1441f5803901614843d6580181124e6c5eb94caafff3bf471984fb1de53a9e74f8ea709f638c2785c3791e155ff625b873d20f547c60eb91f0aff7138c2e890f4af071cfc0e782652f06091abf5c7132fd55fe6204896687130e241c2577d8c7e5df2b51c8212d453c964158f24a7bb20949ee43a787ce0e9ab50c7192d4158ee0ed963aad3f20a4b4f5627897a589ab16c3632c5918160468604ae271c3cb8957b38fba5ecab60c63f2d814a063df92808cdf1f6c33751538f76454a96bc5df25ad5c3e389970ea47f209491f50558f7e415292cc70724b10ab60ab82acafef1c4c3b757f58e0a56e2bc3c5e30b625fd441f97870f1e1ba49d257f58bc61b6c37093a50f3a1632bf9c3fd09a519e63f48678afe3131c2308465267a105caa993eaafdf24d4b7c57ed88321c742d99786afd7131c3b957e989321182bf3ca2f0b562802bf2c5e322795f8e3e6916a92f71f348d948758a9e1ed44bd8874afb35f648f155b9874a56e2bf0c02709a55f6634297d8afbf1a249eb4fbf880a3efaadcc49b2b715f7639484a30ea55f6e01e92f6afb3464c85c57d78e2e1f2c2a787b512362544b6a4989873a1a048b6487590ea262448b96d5adaa42e29d8c5e727614a3e059928eafab071c187506d8dfe41b2be9c33914c95ee63f797b8afa31c4442257cf866a27c2be6c38f075d50ae38a873f28555f2e24c8770af93128c3ac57c7894e1bfc3ac57c58e4e1d4a7f0c8290c821d147f057138e725c4abe1c7090e06281a918c73d24615b3638496ccaf8312f431a57bf883e17842ca57b58dd2118a8d4c8230e6a071c4b347b38f6646a25d2c4a3094e2e92612c825184945f68be88528d9f5ed42ea86ceaf7b179431752438e96490abddc5c90b35432638890c89f1f173c7c757b9879a150abdbc5cf0946184abdac7330baa214abd9c7330bae214a5a1c73516855ec60e7824696871ccc5a156018eaa1d4cb0087f8af5f131c3ba57ad898e18d2462c63b074a2312bd5c5ab14155ea6393873315855e9e53c925d15055e9654b925d15415d76bae9716af4717042c657a183a209babcfd609237d5e763388542af37162c8495799838e5e42612c74b247d2efe61283a5177d5e1ebc3883eaf2f404c8f157958e7a56fa5bac7b516e959b62f7841f2cda5c62bc9c7150edd5e461879099106d3b863da83a51dc15e3e39c91c6ac9f593c33f578d8dfa20babc5c1b91fdd30be14182c7017e30ba908c63b2422478abc4c3c907355e1e3ca858c89e313c4a0e4013802604b2bc2c8f72a65583638887cb2c195e0627285952f02049a0c6c1d503195e0ea908216af0310642e057678b865d9a8f2d1e5131145e60e391789dc31a449c28ee0a3071ed48c1577f8faa41da91ac7cd069648d28d3c4b7234d5df632086b91b455dee7f682eaadcf1fc4b73577980825512b9dc71d2e75414e82982eaa5d30d9439a81c725d15dde27292a2aeeb574c09642958d221bec3ea87b51352))))) (q (q (q (ReplayFast.packedGroup 6 0x41521e2c76d0ede02b426943898dea116a1bdcef30c963ad201dc03b13950dc604f82312e450c9e01d8ab9039b0adc0e698350e0661148eb85a10e821ebc2e193e723ca2a9c2f88aa8839b1e3cc1a9845039a0c9c4df82b71dbe26644c98703103a18ec3ca8a9515560dc47bb8a772132071c08d85950806107c4b18737154d0dc63a085c30bda471c5544327b06a0adc3818741039a61143c793a50e822dfc11083391762475cbb394e4856f1f3455b41cd8f9a2adc01d87cd039a5bcc3a090ef00765bcc3c785a7274a26fa0e6c1cd00762ae2110c5e710ad07361b49845306a1e3c0e680e50b861d048f18999238e250455441cdb06a1c0cc2287af0f1e1d0407285c323c626648e38aa9155654d49f38aa682a3165c7cf89fe80771f344e49845056e0c9c2e187d5306a1ebc3ca870300760d8419c91bb20c246d484890e50e66046c4cd859510e2106420f8aa714f25b14560403b8f5e60d4c228371056e0c9c2e187d50f2a1e4c3c8803b039a478c4cc899312a23df4ba18151227a26fc2e697d921721a044c2932315822bdc3a595be82a361143ea98350f2a0c9c2e182b7007607348f189931efa5d0c4cd90a310e21ebc1b881512306415434083c5130a078699189c282a3611415b83270b8660d43e6879514ee2a545538ab30e96107c2c685c1097a12341db837b02a107362cb85ab0b1a106420f8aa680770adc19385c30f2a173c2eb89bf227a00ec2d58519155100ee19385c3056e1e54c2285cf137e44f439987d5103e60d414991e3133626644c98f7d2e86406c01d835d152a29dc8c6815184422ac201dc90310e21c0c31d83a5080a5b3482a9281087a05440f086990076058445c81cc86f71a143cc42b7b06a26f4c2282b73096264c7be9031064e17542e187d50f5e0dc4ba1837b2382417c368964302361cc45608af71506469c93d8ab115420ce41c44731b08a1f5415b9835137a612c4c98f7d2e861ebc1b8899b10e20c9c2e985d50b861cc455d8a7b159e4c8c8d3868120aa2aa2398d835308a26f415b87d5309626644a883270b8621248e194ee86f761143ea82b7306a26f4c2589931efa5d0c4cc8951064e17244df85d30baa170c3d7879706ba0decb178a7b235e29e21bdd835137a611415b984b13320d748c683610faa264c7be97430f5e0dc419385d50b862b0457b8a831542469c93d873115610adec228327137a17244df85d30baa170cc1a87cd0f2e1e3c5638ad1235e2bec342894b06ba0d841b18aa51512159c15b8ff705ce05ec0c3837a92971f543d787950f1e40ca1e2c54923390deec1a98452ed625644a5918310ca0c9c2e489bf0ba617542e187cd0f5e1e543c7837b0a8a612c5638ab715a21d2c82080e90a7201dc1e28032a35f1e548d784bd25250e262d084e123c6266448d899f10d2266c48188710e060e94bc295c3275e140434c8388a3770ce41b091bea33b0e948a991bb23dd466e342919a86f71a148ce43718e061f5439386912c4e478c872897106e20deab13c7270faa266c4cc899312c225447be87550ff60dd4a0e5397ad3a4e3e6b39152a3831f542d09797203540ce819905f076e269c29c89512381469e3e787930f224cdc8d341f1a71e185c04a808f03e14e3e04c809303e1473681891cc89af5be426b981c9e831f5419c8f409ef716945074b758a9e26fa53ac87120a90c9e3e683271391274e5ba977e8eef1c0c3ea8685211e26a44d389a510e2254443296f123c514669e189b6864f0c9cc2298350e061f543d78685211e14644d489a706ba21c44a896f1245d0c9e19389c28a33423c8c689a6864f0c9cc2287d5239626f2193cf7b064e08844da4327b08a60d43bb89bf0f9a1ebc28c89d314ea26c438187d50e6a58b41b193ed2e5648bc19985970b565eacbf389d10e724f248f08715064d29d6c2298350e061f543d7878f0a922d2c4d883632e8648bc4d3978f2f55274e28c98450eee26fc3ea98350f5e1e549e1983713a629d44d39743136129d6c1a98450a922d2c3c791c70e7227124e9c7d513621cd4b1683632e5628ac4e987392c56478228ccf7b14ea21241b79845306a1c0c7bd8777137e1f543d783632e8648bc4d385ab0a324e5c54a4b85970a4f0c5c84b238e661cd45914f7bb08a1f54c1a8f7b1e824aba9bcc7950f1e4e3a8c6c95112b66114c1a87970f1e5dacb47918ca55f1f344e451cf883e589a7bdc7cd0672272228cd8450a92137c28c4f41a1ca264c7be985696971f54bbf92af0f652a669918b4a94e75e9454c4985af4e29ea3bbc985306a1c0c3bb89a510ca4de23bbca7312a261143ea87af109e1f542a78777239d29cec1a870313324de24c2cf41308a1f543e68aa5130a269c847974315f608845444985b08a1f342a78f41154a1f54c1a87950f261e3c4a890b90f661a043428b0115f61ce411091c717b62a24568817b2e8649744c289a5158e29cc82296f90e2a4784a01834915ba5e6c7bd83269e8361142ff87d5109260d43e487cd0f5e1e3c1839859134e26944a8886530b6153c85c83610ffa1a0434282f115f64c8c1b78f3d1fee5c1c7a0585b86724392c2cd8450faa615e1b0884eb0ab0d8c92a585386c24b2aadcc7dd14594a6680988509dbf1c0c9bc4905920a56e2767c5472531381676f8e0504463b3ac28c1312606074410c584f8b2a) (ReplayFast.packedGroup 6 0x214a30cc79d0b12215a2a8c63b0e06413c87245178f0e1dec3c087891e31141e320863f0d7d12be0e2833f06c2129680584a50efe4b9a252d01b0ef2402a208c6fd1061103631d8705080a1b621d1c935135624dc4709852873f06dc0b9432780864002189c7dd27d90ade0d882e484430d24a018283246e52548bf41cd90525a9a0a8c78b0f061df419c83612c125e7cb08883081cb5f4c4fe40bb84b6299a05bc11b062500ee3c787af306a00ecc2280bb0fb2137c2a480e510424abc38185a1309648444cd8999132621c448d90ad12a240c428385010a061ff43fc87b327220e7c05b80fb0d0a05442e185c5137e41d457b93ab1585054628b907d077e125407040e584420c9c01d87cd0f2a054407298250b2e073415b93ab137d0ade2ff85c0839b611405d854909be60d43e687af039a0adc4469156839b15243ec8703233a20bc4cc89510ff21a1455840e582a2611405d85490fb260d43e687af039a0e8c8ce8ba712b203944df43a397f22eb4342938523050736c2280bb0a9200ecc1a87cd039a46745634151b08a02ec01d98350f9a1e543c7971902a22b1c3a097e5137e3b7c1d1899882a3611401d87952fca26fc3c787cd2e324184c1a40e5b08a02ec2a487d9007660d43e687af0f1e60ec0a88ee1233a03920a8c03b0f1e60ecc2280bb0a921f343d78795174e2eb45d4815127c10c9e3e68add0f1e00ec1938221308a02ecc1a840d27562852206c741137e3b7c4cc91c70b863f5455e432795b20c9cc2289bf306a1f344ac8adc864f088401d878f22762852110d835308a02ec2a492af05261ebc11089bf233a410401d8795064e5f944de43a3a726471a110c54909be1f642e585a71dbe266448d90ad12a2140c2a087fd01f64a420bece3909fe3c82072cc3720822fea05dc03b308a60d414987af017626fc072836d02fa1c0c206822108221a449cb8729094a29f427085a1309661044a09027133626643a083a304be097443890a312362544541864f2d7a154445b44a580761e54bf28a76882308840be80bb137e103401d80e506da1e3c2088a8530764ec45a24411807660d43d7878f1172170c83a8a84844305f420698350e0600ec07283690f5e1e3c208822111725b242e181c720ea2a8a110c411308a05f405d89bf306a00ec07283690f1e12942f393b10442475c3748adb27621c0cba6811b21322e1455086850879129620880bb137e00ec3c78acb307628aa208c40d0e6e61140be80bb137e60d4381803b01ca0da43d7878f0d22596c12b896f204e25c443285a10fae439419c8aa10e8208849d28aca881b02ec4df80e500760db40be840d0f1e44ec55d440d80761e3c9d8913b15861e3c01d82210e461ba489d9845306a0a4c3d787950d224e5c206841104ae409c2cb90791429104659d97e51659103634884e10b42612c4cd899910e2258448d895110dd05f60be803b017626fc3e68ad10bce475c57d417d807603941b68369308a02ec4df98350f9a1e3c342913b02fa2b1c3978ad127622c045448aa52ce61bec0e387552d4625b20bed845017626fcc1a86850cca00ec3e687950f1e05f42068c032fca60ec5da938d1819103601d87cf0f921f343ca93b10d72103455b97e515b9103601d93b1308a60d43e68429074a4e347aa894b184105f601d878f227660d43e787c90f9a1e545f18beb27625f944a586b930162eb2072c78f007602ec4df885b0bce178c565983501ca00ecc2280bb137e1e3c42d85e70b8642bc4c08c7f2d121ebc45c8b3917be05f45ee40e5807602ec4df878f10b6179c3e68ad081771e3c01d80bb01ca216c2f689ba81cb03944de40bb81ca00ec1ae836906da4abc01d9845306a256425789b5017629ec5418a7d0bda475a05dd835308a1c0c14987af21323b7c4cd863b103a1c0c39b81c712ce103420885a70a9e266448d88710a0e267443389931f76254419c97d50f161e1405d827d0a061fe43fe88610d3203ec4368bb1094a1862257d835308a3b7c4c98fbb1332246c4ac85a70e06153c01d87af0f1e193419383a5087a12bc280868106661e2c4c297d514e519363268a9714f22aec55e9347213119367ea85f10bde2b2a283c3a30d2e1932257cedf1332254448d85a7074a141cadb42f98e7641ea072c03b308a60d43e6878f095e170c2e382f901ca53a4830cac712b22b0217cc03b095e170c7bb85c70f9a1e3c1ae836905f23f54563488d8d0a2bea17cc59909c261142a7803b306a0a4c3d7878f0e06612c4cc8993123625447dd85010a060e7c7ea8a9714f20ce40e3984721325e4408f878504fa1ff442f82f911190c9e1938ab0895f6114c1a87cd05261ebc4e4870330964f9c4cc85990a9e138448d85010746140c4a891990e06612c84d8997132603e44a2896f2062451c91d8575012e02d436880d3112623ec25786910eaa0e0440050418fb20eec397919aa067415c4d84bb1816a44ba482c70520aa16944824ab38e2a4912411c82322f121be2a887030eaa1d4c04c88e7033e19341d1843d0c8e2444256854f10dd15462a896cf100121be38187550ea60264473819f0c9a0e8c21e95790c8e21bc4498911117612b481b85a702c2140c00380d292b31f5c2d397d892971f3ca0b970326f1250638192cd309522e638193e68e631f5c9ef451982620c74a05443da71e)) (q (ReplayFast.packedGroup 6 0x2d9c67045a38ed6443a1d7c3b700da1b94376849909220ebc6b29447076e18fc3218b852aa6168a5c2cce5076e1e6c3d38ca10a7e144c50945a38c82286c31f8a190f361e4c67793d30d0a287c16b8814875f168c37683b70dca01b424c84911aca42646cc80a30f361b9437687a70c7e190ca23920308aa45bc1d7806b0d162884834861f309e14e442b9117142a284c4e58b85143d42666b285a30dda0edc372806d0932124484c9121288e558c3cd87a70a725bcc2868a12a2431bb436e8461292542666b283b70dda1b940368499092244848c6879b00da1e9c3c987a90f42449c083863f0c864d2c1d99553288e00ac84c842929ba14e450992fd0a92203c50f52fda5fe31628c6c3b70f361e9ca2380bd0a7e284c286890d0c3e41a49a5490d9b0e144c657460b806e015497e94f68b470f746b285a30c16165c37683b70dca01b424c84911aca18fc36e86410c86286450d890d08c20ebc4ff83fb0862317c622c6830eda2872486cd652e9a1bb41db86e500da1264248890d231a311450b518d81465592622c5970f4e1bb42c98a150c82286c31f8a190c860eccaa98ccf0b421a1451095b1143d243605186ed076e1b9403684911aca1e6c3d395952de24c0c3458a21231a45bc29f8a130b4e143450b96eb27d6144c88b8a531b15182e65c860b2852511c64284f919c9182e2cb808d09321bb431f86dd0c86118462283af006e10c402b83f91102339448a860b0959168e2cb87a70dda046c2c983b70dca01b424c8491142a166437683b70dca01b424c8491121a10c42cb87a708521bb408d85930b4618fc32183af005e00ac510868b00d6050462245a38b462852486c3dd011a2432b95c0a32e552436256890d173e55ba8b5cda322d6360abb5c63f282d5d9e7d78920ae9b00bc9a5572b822a05028dfc63f0c860fdc8df4cb19b2635b428a8cae995318fc6b2864320d20ec2286ccb12e5614342888ca8ae5735ac28a8cacade7041c93652038c7e190c020845524065532b78c0c5284d5bae30f934b2132509c0628cb4add34d2c01780d6adcb4bf402a4d1787e6345ab6bc59f0b562b72b69c611137d5b3e10b835aad9b113c2e056c987fa528ab62c0bd205d282631f864114115af636e879327262102b53c44f2bfd5a8ea468062a737180c9cd569d8d1616f234bc6410c861a5ab47cb750aa55a260d6823120a159ce3828954ac87119c1de5641806e0152b15c233232d53a605a94e8ac4f1424490500b837a20348055611812e04faaf4c7a90f26444c16192e4ab87081413855b7807e4002a74c0f901a505fe0cd817ea9cb022404a8c70a0c31e6c3c99061102152e6342868315fd518e65380bd191540963aa9025082141f63cd863f0c821e4c83e8810a8bf483ca6553fd8c8a190c02380bf00314fc60e2979092a704544a94ca5994a32cc3348ca8a7db4f7c6b453d3a7a6337a95ed2bd07da0fac6bb52bda57a362a9f0c63f0c86517a9efcd810cd2346a9e9ccd70cd233ba9d5d3ab1b45358e6b1864b1a014ebe8458b0a98a7314c62c84fb187d4eae69286691ae54e5e0dc9640a7270ad4a29538f9b4635943258d0c99bb337467752918f7e4a42696cd2d1a654e3620092eea70b323c8dd53478dca1b743b78773285e06f480552ef8376141a865c63f0c8a432a975cb9729794b9eb3a927b06ad4b4e05280329aa3313c6a8842f1aa94abea3289bea5231c0cbc2524582e60acc10c52378362064a908c4010a0d47960d69050a38700ac0a051c18c5a4e0a8dfc44b075d345e32086430a560f4a67accf50c96345a8ddc79b0f52190432282e91a564bba66eccdd19a946d637786dd042e09941359050a35f100490f51a7853e3412696cc8b09f634b28cdc4a709464bfa8c6d4471ac905260a4918ea307343469e81e518c145fe31f864122f300ac01486bca2df18fc3219552a2d71d4469e51478146569a897c79b0f5208cc11882e6a22718fc3228201219706cc0b950b99ab2427e6a6837d19e1426e3148144a1331bb431f86dd0c860fdc848c461076541f64098401221d41ee06294b8a0c31e6c31f86410f261ae40d8904f9026412620086bc9a47518c6914eb9853a0a7c75c5041aa16409e1fe84d89ebb1fcc1b48f5ca0170ffc2834fad8aae49d27aec5e710b5296652c8a630d12297a790c73f22253c6605496749dc30ff48654e3b8dfa412271cce831b7a07947464c379d523d9c3048f7097f72fec77f4c219df63b140f28de497f72fec79f432badd20caa606c017031e0f425fdc3791d512f8e36d95e897bb0f9c8b74bb58faa17242cc87b516ea47349f84bb196ea1ff25d6d2fb1f592e9e3f093a4970b138c9694b399c3211c47ab4ad18f624f82544cf691eba11b47104a8389ca4ff253dc747082a125a539c40525d5299e3999812930b1f148b54971881e430a4b7c6a32da525960e1909e92b31f149e7494b8f8e4f3a4a0cacf0bae2b0a49bc7f3116f0a2c3d6488d8fda44ea437d02f105200ec3d684eb27a600620f5c1eb00a9214e032806b0e2a010a3e7c46f25fd1f3607b92f68f930dfc1bc8f1e8f671694bfa47899e4638ec27d8f2e8f0f0d844544737867e07141b284a58e6a129236cc72d038a1c344b24699882a5b5a34bc3f107a5199613d87bd2f21109601d88290dda1094b72464f90525bac2ca464d8fb6) (q (ReplayFast.packedGroup 6 0x43c9878cc92a8e323c65643b3902a348c6b583af1aca1a1c9f08d77012e362c95e863f0c8652ac64a932f10da21f444783b3085211546638c58902b359434393e1075e24441d78b671aca1a1c9f092bd102a040431f864310da00945cb88ff0766359434393e11a460ebc3088d691b1217fc080879b0f4e10a422a8c57191a015cac38581000a31d483d85470a7e590c2fa4c0990da2e5ca9b4b679aca18fc32195631aca1a1c9f083af12221a1c6b293e1257a040c40a8d2318120ebc0808cf91a2231844368025172e2454a9b8b67192252546624b67a7c23194a42810f26962d9c987802b006212cc2368cbb18d21d3c3a88cbf04ee5a2413a81df197a087c9a94c6588ce324c64184b308da1d44632916919153446a4c8d6499f31a1c6b293e1257a0ebc080863f0c8621b45cb888f198e522c6304cc7820635943cd879300ae000406982932696203c9054c09875e04046b293e10c7e190c1d98455292221b40128b97122a12b46b48c572a6e331c02b95871f9a31d4289907b1955244604294b5292200fcaa64815875e359434393e11b02025ca418101257a18fc32187f718be21b40128b97122a4d2c1d9802b0852015cac384ad006a556c63d47f79aca526434341039aca1a1c31f86430fee040c40a948b18bd1fde3cd86ef0f5218fc36e86410c8a06543fb81a70352068c0ce8d2919f234440b991132bd2323c74e47f79a9606940d08d391a164e14af441038fee0ebcbcf8d650d0e4f8495e88151b1636046a583af011e359431f864326960ecca0b802b006210a46b881031a9e2444a2481df09661d3c13b4b6799264c3c66348158f361e4c40a8d650d0e4f8437286dd0eda294a3fbc3af2f3e359434393e1257a18fca418b6728fa1fdc6a38c09282e35aa604c1a9075e023c6b2932f10fa21b4447863f0c8a190c9a583b3006210a402b8d4f0002077c0698173234d1fde1d78d650d0e4f84a418b6728fa023c3cd8793102a5e7c3d386410c2235143fb81a9191a348c6b4932f10fa151c84c934b18ea00c483d97850a7e4fb46044d23aed63592646c3af1aca1a1c9f0808f2962448401c863f0c864cbc43e956300ad2d9e1d7808f2f3e359434393e10c7e190c9a583b3282e00bc214930f296200e402b887d16ce4cbc6b586111ad12d9e34e81a919191a1e6b28b670d0d340e265917e99971b9437786410c8a06bc0c98fe505a202b48dc4c67a90a356c680851305ae328a343cd650c7e190c36e86870dda424234ec1a903463514a428d028d0f0ebc6b291bf0d0e025c04a94b51af235dc698916f0d3a13e4649469da37e53b434596891af21bb43d3863f0c824ff42c9941727da31ba343d56518ce1a1c6c58d9709f2326a343c63f1aca1e9c63394172696524c21483af237e559409c86ed0d0e1a742c9863912bd31be52b85a1146d257e36e8793107e291a486d0c1149d1a76a36869d1ad613e4648469d8056564cb7894ab257a1b943d4863f0dba19143c994f70ee21a7495595e10fea0b1c90591ba8d3b1b94377863f0dba1904322874f0ee24aacaf08265209a4144012891512be12cc9ef869c8d0f18fc6b287a718ce505c1d794ab237e559495e946d0f36361c6b68c6f19965bc429f890d0d0d31be31f8d6518ce505c6b68d87237e35e4a498429075e52acab292bd28da31bcbc88c7926aa4cbcaf2819d1a920b5c68f46878c7e19045148687144d31be657890d169d1a1e34386851255319eba6930f2e9a037436e87931a460ad44238293290a35948df9565257a0ebca3694872dd2319c64797a698cf1b9436e8d65237e1dc405287a90dde0ad41978793108e0a4ca4283af2f36319c6378c73807e53b4132807a98df31b4637973118e5319eb4482d729ae319ab74c7a90dde0cbc6648cbb19820404b988cbd05a20dcc6615487aaca521cb748cceae63349c1a2833713f5521e69194851aca46fcab283af28da521cb74d6e114a5521e6b291bf257a0ebc32286431b165eac08080bd2f36006401f8c7a9a4735948df9565257a0ebca36879b0c7e190432286430f262054bcf97d32dd2521c52980bd199e006401f8c7b2f2e5e6c10f92ab1a725cc469156e99aca46fc37287a90c7e1b7432287930ee24aac1609001001a5ba2be9d74d01b9521ea438a532f570ebc6b2864119665a4c5a785091f195d36ba68d64989702540478c4aaf4f04040798cacaf4b24346b6579f820203fc6a3579b875e5e5c09f821f116221cc828c19520a2356abcbd6bb299552d604b94b4af2311b42f95693999e360465994c12d255e163cd87a90c8219140c9823d05d153066c594c11ae15bae51785a1144955968b78d64aac710a41d952fdad121e6c3d482ee875f0ebc97e8cf09fdf06f47f752fd9aca31f4ba6935e99531b9431f86dd0c821ae49778772970b1db4a3943af9aca1b9431f86410c860ebc2339005170a4d2c1d99553288e0fdc97e8ca927d653de88b8a52a5fb36042368d70a31b03c49474c4588ce173cb964b858c82119c8028cdf08da2e121d7c3af1aca2d9c31f86431aca554c03686e50dda5dac2488d710dca18fc36e86411889448631f94171ad10ebe0368d650dca1bb431f86dd0c820edc1d7916f16ce12446c08c459436311450c50998c7e190c27c83b31af210a422a958718ad168e31f86410b45040e1ef8102970b) (ReplayFast.packedGroup 6 0x46ec34381610912060434b83b300fe006c00f801d010a008434e8fcf19ca335c9e98cdf071a144c1e0955911fa001c0c1469da3760ecc03f80851f9e32820c0c79b0f4e060429f468787663184048809300fe02146708d311f9e46ea244c3b3010a43ec03f8cf0876731840488087012601fc010839d0dda1b7432083b309121a1c31686970c4e18846508c6b19b2337c6738ceb02c25a2428a843527a6118c5d946878126360a244cd830f361e9c316862118d605cc2a143b398c2024c3cd87a7076614fc29e85e501ce360a1d9cc610122021c03f802109120ecc34e88150d0e328431584f7195d2056010864119ca31dc69986250c560584b44850d1b0e4aec21a8bb28d3b00841ce86ed0dba118c3158cf08d0f0244043807f004218fc320868718d6336466f81612d12144c9e98bb3074a301a343c0210c5613dc6cc43b398c2024c03f8021073a1bb436e845f19c232ac6bb86870c3e0eca343cd77004213dc6bc448998c2021c0498021073a1bb436e86410c861a5c1eb845f195631d46bb848907670ecc6be429b8c5a0a6a1d9c511004218fc184cacd074a2aa214dc69703030fc4a16407f803e00840478089076601fca488c3d02c25a2462f8c4902e631541c68669053631043438c430172060418483c1092a51c2184c17318aa142428a851318ba316431083fd26f5060603f808f0536310400f9491011230f41d996891892058462f817318aa19a4010838d010a30fc184851318b20ff40c04687804205cc62a838d27fa57ac61f8c5d0a2a0c26aae89208537023c03f8089187a41ec03f808f0766022461e9689189252440b08c5f02e6315433480210f361e9c37787a90c7e1904621829b020a1a74627832f15420c2462882332a36453429c8ee103661a1a34ec07f011e0ecc0448c3d2d123124a48816118be05cc62a8669004218fc32091130d0f51d4623429b811e01fc1d9829b222601fc04783b3011230f4b448c49188e0084a48816118be192c0b98c550cd218fc3208aec8537310c37787a90f26313c197868718a20b4caf482c1053626ca343c309136901fe1d98097010a01fca5a95b7007e355495c83731ab9193e45e88b4830b006c00f868680ff022403f8c7c8303431c8dd407f80fe05ce23f80e680ff0ecc03f95e12bb60084a1487a72bd65bc408d803f205e02c4b4481610c8a18fc955808900361e6c3208543030205cc3278185190232646438c891922192c3348515180d193e34e8cae830b13fc01041739966342c0b98c9b1aae35c428a82a1251d06061d9803f211901fe01f83b300fe4232073c6410c8656b203fc3b302c2368c32283b30c7e4aac01f8467090211fc042807f2d1200843cd86e50dde1ea43208cbd19763314a7a814f257219a447e885d0662330c55088c313960d940c0407f8c8a0ecc31f92ab02c200fc03f8467090211fc40a87a90f261e6c3d3864f2d1200740428021073a1b9446092b910ba272c03d821f01ce33d46b194f50cd20612073c47f090200fc817879b0f4e18fc56b85d30b922b34570853901ce12d4770826125152306010863f0c82328c652949d0c96513c60b481587665a24010863f0c8234846848d6f1b3a192c3348aec82c30ffc2d1407f876600fc81790010c8a18fc95580b1293a2054b44801b003e021401088c100fe119c240847f02c2348468c838d0a2a1a1e34380e282c302c400d80e10766007c00e889f1132227445d88a511f22acc6258d6f1a02354c2b8814f024a0cdc19a81609897037c010838d077a53d428a850d1b3a0ff42d14ab380423334a8f8cc492230e341de48c1807e40bc46080b100360382460c3b30466087c01f90012d12191431f92ab003a227c46188c106e633fcabe8d149183344cabe8cfa902b0eccb44801b003a02146838d1f029e1a7403f821f0fef2304070469d81be006c00f802108ce120423f8cb11ada038c1c68687913a23e41de43b3812a025ca728c4b1a6200fc1d9949d1a690ece04a94e51896025c69883b3007e40bc058801b004213fc6459429197e1a1c233848108fe34dc69786030ae21454bab80e28d0f312c97894e48767329cb7887a90f261e6c3d391a10c9e00fc817946301a200841ce84ff1a5a34d422786272d3a4a2a1d7c195034e06a40d18ab31a5105ce6678c7b2bd63672081c3e110e500866b294471aca18fc32195530c7e19043228103076606540108d8b102a069c0ce8d331a3a4aac0b9819280433594343863f0c86522c1d987f7033a1a740818d650d0e4f841d789111a36184401049118d3a0ecc3fb81a3020606540d38ab3003a0b5c4884ab38dde18fc36e864519ee4914a1949118c8219140c9821f2d1205cc6438c47194631b4c048faf292d05ce31f864502e6444ca578ab314a50086010801d032a18fc3228c891892356ca1981730526077c63247f78d3a0ecc010801d032a040c6b2868727c20ebc31f86452906326c488943302e60a4c0ef87f718be319698a956c96cf027cb154911803a0ebc6b28d5b20a2342c10f819f05ae34e46599689292e31ec44e98011112333cc04920318bd1a761d981031aca1a1c9f083af0c7e521408794171ab64c3c16b88150d3a520cb49469da90a356c16b801d03461a746338ca3197618445a748159b16068c68243b38206359434393e1257a0ebc40a8d770766)))) (q (q (ReplayFast.packedGroup 6 0xec7db4d558e265fc26a9c7db2ee5056e0ea815a985f00ec617497f8f7a25fa46ac7b711a9352e38093b89a8f1bb4b0d4bd397a600826a2c6ff2d5934e6a7c86092d75034e05980d29a6f0e4caa94d33885e333a521c0f1016614540028a4294d359dc19c834514d134c674a83771e0934be39e84b70e26106441485b31f4259fc22d839d00424d9c02184911f1a505cb899001283d34b69239289069653448b94d298696159a0c5c12b0dd2107c0c54d23ae42422a690c7c5108d347e36d86e1092134763c787950a7d18c689e940508324f0c8db90b707e20fcc7f584650c621c84aca4d1b896a458c24795f7267934664b593a720a934569b3849098e75ff487684b70e26105439e86430c820084aa8839d09225c3ca038c729a271c4c010839d280e344c654802f0802400ca324d138f361e4c0dd943526ea33f42ae94649a235ff487681bb096e1cf420a90f3091a56fc04f83f51fba1e4c3d3879b0a0e157487b853c9a0f20ac20a84b70e261cf432093ff079a3c9468384909a170b743d6450d8222528c28687e50ac91436088932c829f053c28642c580760b125bccb792d1d342608494d52619341e7d1848b2b7515e680385789a0b446c040807d09b2134c024873f2b8d34062338c452e5a171c56f4cff8a2a2d3a1dec343068a2732002c88911f201c400283bc99f30f8c04b80ff10d933de214838b075933d617e92e099d75dc42fb4ce1abfe0194104804299bf01042c0812e99bb1e7440795af037a4772172c2e524920ba266cd329267a119410b86592bc5335e2eb8aca99ab5014a904ccf811e54da244c1110911333617d803b051245cc16283491fd921aeb9081cc83df1c040e1825303dd1e963d290b110d53326008967a998f331474c83751d2133161c08f0a9987022c0488dac997f1c840e9805f042d32f607b80e280f3076403c80509977129c24e8b8699733bfcb308dea8d971b2c41c4cb386ce1cfc0eb8244996300cc86381bb102132b60568fc7218e2042655c70f0d5a57b2653c2e91a560baa352c7130e721314352876c994b60cc9934ca38f7a0cf4bcc4c938dea117a3abc6810ead32463de978c991b1f8489d4c8b9dc637340f48eb499134d742dc4c87907e1c7c1a849018f662404b7c414b82963834708846b1c1529d62e1861b12d6203c499868114e9321601d939899071c4439d876e9903167c9db4c7b8e7a12f42f093c68df71bec1b18735210e408c82f4c7988623bb263bc71112df1f144204477853e38ca1e2c7390d4643143f190e312de4fdc0fb880f0cee189c23b843f078931d619c84a586ca12922d4c5a9094e3d9a638c73912dd12960e384a498db0d9492b466b8cd625aa635c5a10f761c248bd896a98a30e942d58c5098d33dfc4284c678e4e1d52632c71f3009317e388980498bb075c1b3936098b317241d197ba98ab1c9c81b4c51a42e359c7c84c4b86c24e02620c3a312d530f61d2815f1d81301e93d82891f2606443f890b483cf079c7594bb38dfa20e2559c61b10ad26563dd86fd27cd243637e85cb132923f61dd900e91831ec49f148bd8e164fc245ac037010e5b94c0448958f7e455a42ec3d10a8520568c996948d3b1fcc01d828103991a5e1d28f908d0f561c23690a68c9f0e3401288ff26220ef2004c64b00120e9a2d1c3ef2f9908c611882748a1b4dac44a81f489134a8401d950e87673e4c4d8429b83f2477a0c1c5a7302905ce2e090430b75052e0a58f4908da3d120a5c47108de3d0a00ec58d21dd001e65a86ed0f4e1b743c9801d000e052c14d862528ae18ac316858d0a1a1e9c3cd853f2dd636620a5c1450039006e8778d98800f0074003814b003602147ef414b810a00841ce86ed0f4e1b7422d92972a424c0c345859321de35e40468c78828708141ad401fa8c2008200dd1bb003e007400380850f361b9437687a70f521e843208793029600fc00d94ed019e1a2c978807b02e616ec0a190690b0204549b78397091905ce3cd86e50dda1b7432086430c52187cb57848d2caa0f4a0a5d33518e20234698401f803a451c003401d800e01fc3d387a90c7e19140a5801d00fe001c00f814b1972060c3d3800d0dda52742c9882d076633640458c6b02e60034a4e8ce72342337c3cd87a719d6150c28a958c87671e9c376800d293a164c6738021073a18fc32292ab02c23374486418380fe001c00d8c6b01163364322863f255600841ce816119ba27020a5c007284e008403f800703063384aed814b19cd060e03f80850765007e03f8085003e060c67083b3811a02646358cd92c564bf20c1c007003e01fc01095db19ce509c0a5c0bf09fe321200fc00700fe00841ce863f0dba19143c9801f0306006c635808b19b24aac0b08cdd02961a2caff844f107d039e23d80e68307007c03f8007010a00841ce87a70f5200340678063293a1a2c67383b303060ff40a58cdd0b46402ca174183830600821d9c07f001a5274673808500c60084a4f9575030713dc672414b8c7e293a00fc07f000e1e9c3d4863f0c8a0076670808d013231ac66c803f003653b495580cf03be007c03f8cd52d12335c0a7801d010a0a4c32792ac803f514c8dd401b8c8a190c911400798c20ecc2448007012201fc66c808502960244010839d1a59001e8dd83b318c2021c03f8085000e5a247e78c6a800f) (q (ReplayFast.packedGroup 6 0x26ac3268bf921a60c6a352c6a50d4e13a40ad89ab0b9220bc3519271153120be353815b0b9226ac605884e8d4f13a40ad85c91356193484e8afa8d4b17244d5925489d3056c2e489ab24f21a943268c3909d2214439a873316a51a962e489ab24f226742ce86a482b717244d588510e6a213c3ee894902b6317c93c864d0d4d1b4e3e286a3218a4fdc86891368d4f1a9c52a46a5909e1f743268949109e21443bc86c50e6a20bc35244e98b9226ac938415b8bfe15bc2dd89ab0b92213c42887350fba2524274815b24f231dc35385c924f2193457c46a7943e28b47c989e08d4b2d4c61c44e9935617241e2d8430c9a2bdc4a4884f10a20c5e3ee8735150a2b3c7c98ac283b71f7406f854082b70f144ce833325be0c5c08d85c91356610c93c864d11be4b2c42788510fa61f740ad81db15421a94869899e83b7172493c85ff0ade49ec2dc871303b62d5441d8b2883b716e4389882b0e6a1c8c32085bb1fce416c41d831f277e44945a4415b8e6a1c8c23385c9308649e432685ff0ade2bdc32084e9105616e40ad85bb082a20f40ed86f689d324fc59343c5933a0ccc96f85c91356610c46f83c509d24b2c92944e98b921934c218af702b62c521e2c99d06664b7c18b811b0b9226ac93c864d11be15bc965894910a21cd427486a7078a49ec59e43c58ade17fc2dc85c924f2056c1e28b408d4f2a845c590d3164513a62ff85ba862f17fc2b783170b750c6e5a18850862f26ac369899d06664b7c2b785c9062e2c9435385ff0b7220ac41d883d09d223347f3831b064639d2466c9ab0da6267419992df0b920c5c59286a73086233458ac949243a2142466c6d30ade172418b8b250bfe16e44d5899d06664b7c353883b107a13a41a5834d24f223341e2960b12922fdc5b88b15221a2d02274c5c91356610c3268af709d2286c594c34d10561cf420a84b72ffa43b40dd826f0056027ca03909121e612449a595c9063e14ba353c56f0bfe16e441585c9308619340eb815b15ee1cfc35395c9082a12dcbfe90ed1a2631ca353c15b0b92193450d84e98b9225220adc6a721a61a9c2e498430bfe15bc3a287e30c82075c4158949109e1f742dd883b107a0d341a586f72b4a16e420d90b1082e3f9c3d6815b003213a45ef46a78b92610c93c8aff0b9249e42ff856f0c82075c10f882b1292213c3e987dd16a620ec1a6834b0d4e16e420d90b1082e5724b0587ad02b600642748be0964b26ac93c864d1542610c4a4884f10a21f74352893f21a62cca4cfcf9317251a9639a8b23164a2ca484e8b26878b1a941e246d3862e17244d59279133e172493c98431292213c42887790fa61f74362873517b61b4c59a8b9516563e4c5c64b35966a2ca463b8b26966b24fc63b8b3397263e4c5c5493f97123e4c5c846d38e461cd436985ff0ade16ec2b3893f167e31dc5a0493f9056190449f871d1fce076c63b84b71692341c3b941db83b607744158aff168e1f148918fa6927f172459a8aff168e2ccc92e893f0d422a0259acc772c1a2cd449f8b5096a7303c5ab8f9317f9267e2e489ab0c9a0c5c2ff856f133e2d4c3938af718ee16ea5edc5c92db92d4e2e48850933f17244d592550b92267c326c72d0c99267e550856716a50c5e2e489ab11be0c5c2e489ab10a11cae0e2872704b65d54b1b45a38b465384b8185388a9f153cb6a41ab83565afa1e2c711104a1f1463b83c518bd1a9e41287390e221bda28bcfaf2a5511a60c486a72e650f161e293be87ff06ec0d68bda831f1d0c82e83cd24ba063c0d882290f46448c21091db092e0ffc0508049006644cc98390f10e32557a114d25d20ba06c40c783cd0fe21d0c94985392f7203ac08590651dc2125a113c517038e207437e872b04ae20e44cd8993133e23444b089671f7621a411482272df6596cb54838707060234234819d2d65424620a9407013e3e34248508790425fe2834c4170735410e356876ca03f1024861500b8fca155c8884ec39d963b0c3348eaea00f1ab490c5001808204b2615c33906c2406c4d288d910ca20cc3bf8c2a973b0d7c5ce4fe5a97e1e627e7c7e72221248e39683bb0bae248a7e6c0c12ca13a0e32c8e82963b1ab458e4fc58fca5a927dbc7dd0d9d2d6e1a1833916b53bbe3ef83bb0e5e174420784e31f8a11ca6e4d61d1f6d31e66e48c791df210bc7774c79886a31e26e4cdc91b8e10b46e14fb78fce3edc0559173063a0514098983b06de491c39f8629161a317c1ab4fb7828a05042b092469f230f6c3274ebd8432074c0e8812c9baf375c0f28ebc9eff0c741aa4f7b8f72407a7a2c5570c5d3d0e36686d3253220ba785c7330fba172c4258fa516f53c163a4874103253b06a6188409d670ff48524bb58bfe2ed274ec7e5300532063df8c808013068c0044ca384f6328a74cc08f2735199619e86648aa320742a84e958e0a5b6245cc7bf11711dde3df87769c232084b654e0d8f764f9a705c7bb309136b638a97829b3b1e8c2444d89905647c2622c849188935f608394dc926f191449b4d6f8f6a486a6b6c5a71ef514163df850481a703c4069421d81420872488c3db122101e62108078980f0d9c6034d698112532a6b3c4e72f11359604398089ac700ec8f442c180760b02163c03b058d0b0e01d82c28fa300ec3e84d5d8f221e4c3ca878f055d23163df88c49ab7) (ReplayFast.packedGroup 6 0x38967298e2501ea38ba72dc37907023c22025c09f12ba098403d80810022012c1e9982a9caf396c07980ff1cae1d4472e4dab812a36aa6ddcdab013202446dd51a7891e0fcc8d351bf808e124a576d1bf15e21a245764ec78a4619fa0d1c1a3034206a476351bf8d2251521c4c6e30711396e07980ff1cb546e63f682e4a05f033c81740bb84ae02ea8d3c7470926123c20e83d29bfb02546fe519b845a09c2449c8931bf9389e07c8e26912702644494ef184b6095c45a4eeb9dd63bc41ed8ef49dd70f9c1f08eea9e23021426d8daa9d6f19143d64395872a0f3a0d1ceb703463c428ccc1ad0065464e9368e72a3131b8c0ea81cf244d43468688ae6a1e3025c8784e5381f603e40788e52a2f7350469e87aca2df025c77d51639bca590470c4d339ce637346998ef289d3466c27451579302223494a5131a2623dac1f08f56a2630fac1ee8f5e9d1737fc97f8dcc9bf306cc0dc82be9b8f37fcab78ef69b5736ac04780971b8d36ae6dc80931d151d763ae8df7010e36e26d3cdab1b4e37e2772c4a3154d369e049808d1b4d37e66dd80871bf136ae0478097011236aa76bced706ee3b92773ce511cce37ccab78e6496e31f9c5b84edb9db60ddc7734e2781fe03cc7135121813600ca878c0891c3137f696392c11bf9434634497649b5306cc0dc82c48ebb023c0448da88eb725843ae86c50eb5430e3078efaa04b1bf43d89024a1831b7c3788460a16f43943dc92cca16301dc05750a9849e447c1bf929ca14f3c3c1c08ea4a14b076489882469127022c6fc487f87de00ca0f2cdef1c9e53a4449887f03ca3b2a84cc08b0122369a848d6e52a55365632286dd0f52489c1624d7f806a519a6bdc0a709b533e64478cf899db1c6c674c7c71f61338e2ff882510524ccc6bd8ce319da18042dd8ce89af720a441285ff1af635fc3078d949af720a441285ff0b7635ea827c8631f73225cb1385649ec70fcc295810b0ad535ee30486031af536562dd8d949e9b0454a9e4ed9912e525a758c92111324634452833d024930461f18c109cef1b74376845e9cc711b4ab793631221385670a8ed9033e3ada70ac1a1034a3ac2033c2ed00cd384e37b858b2cf12ed60d496da892b144c98f8495078506161c6818497570a24b7649cf89c22ed2466c4e11199273657f84a709462eaa352c9cf13ca0cdc4e6422384461a926f3c81105d645e40a986629a1714846854a4388e2290a5d4c9bf00b22712596c3dd08d6290a594c7c52ea620fc38f827690335a043d64397828a56c4bc38c8d0fc21f144128ba90c3e18ac314907522c2457c42d91d71026203c36d86e505e23f7ca64884100560214051809d059645e416991fb10321eb41cb91d90cc60acc5ab8e63165a38546f38e1309f62ca270ace151e95398e0a58dc11c2b3d8c27d8e48975305143f087c5107e210c36d871f2c4a215c311881305f62df25b1ce1516c637ac2168ddc96fb0da41a84b63885e10c47a84b2d96c62cb45be9619175138567a58de5086a3d9a709ce131cee390c73180fd1515379e6f3842f1e99375e6ff846d1ded3706544846f08d63852645cc8b1b82375a7dac2c506a1138e27191892ff53ebe3e390a896a7097c5a94d918aae36424c4c6ff12c2240c21b89890ea53e9e01d86410fe24c62369c7e30da53ce61a690289e6b18cc3178ebf822602aca9747a58f521e9273ac03b2e9d2c8e3a2923e8e6f1c2c39b48f381ee144c2a942ad87f2201440582ad16461eb21dfc38d11de23cc79683be82ab05540b84dd5835203ec9974dcb8dce1bc42484dbf8dda1b942484d1388aa4c0a688c0a707ee54fa683c0b328e132ee08a856498e700ec8fa454f89c21ed42a74c398dba20fa607cf391d7e192c79a4c0b882a1d0c2484c079f2e610a2bdc1b1006512ee3df8fb50af507a67dc984283cf12fc25d803283c737540f381e303d2372a0f3c1e71b7d2ff62e985d514252916253849b1439285e5228a05093a285a5fcc1e90c9629ba5fbccbb1702128c5be4be19ce639ec3a88e8097bf38646b28de497b718247334bb18352551a4aac6272fe51f063e0827b0e0a41541d2894d12aa3eec36b830e972b172455e4b938476446c37b4b919a2231ccbca4b8d8fba48ba5c5c73d28292e269ba881696e300ec17d881096af0da49924b55897a18da5a9c9611212128cbee825d08ea11cc1f0945e96a309ec19a830e9693108c2124b478f8a452a5a1c28105f60b125a0c27910e92cfe3da8bb0967b1c9c0e2825b06c20cdca71872b25da25b4b434b358e8a075c1b3819124f6301cb1e804704992cce3f08c7f215e413c4084b2b805e47f2594cdb1085e39220dec1b7037a0b12592c36120363e5c93f41e583ca529a591c39307612c5601c812095f3029c0fe8acf808655ea54cc09110e5278607b83df0a265a3a493c0f70aa6249c65e499f812654da49fc7d50b92212a114c4e50bd608a20c5c1d724f60d9c0c548df8c7e1f1c3d648cd82b617248e248bf8fb6270a417c5c902b6213c428893524d51fde68c91c923311a9e38d95ec8d4b066445f888700de000400187f68b3b0444a9e44e9810e5aec6b2415b8b9226ac42785c91356056c428431b8fc61a8418bc7c71021056e2e489ab0c9a610c18d815b15ee1ccc18b431b935626742e4859d24d1056e2e489ab12921a94274815b0b92))) (q (ReplayFast.packedGroup 6 0x47f4aa58117101615948d883ab1362270c4e082570d063c0a8fed3410e9e3f0413a8b2904e6035c41392b923fa2d1c74b87c50e3a20fc2fa84470e8e010c96886f6a3fb4ae48fe94a90e9e3f049a0827504e6035c2fa92930b76291c3a3841509224c0402f80bb1dfd4ae69a0874f1f8209d459482730fc2035c41392b91d2e1c7489b85f50e8e1054899845f2602124295cd3410e9e3f0413a80d7257247f62f791fca3ef3eac23296f509d60fe48fb52b99f8217d494985bb0e8e1054200845d08364f02334c6691e054a4e2dd9292a55b3a3494ec3771db94a5e23293290e42200410b9805082e4c24949ca471f5149863c987a90f4e449a4d1c9a306b5489e3a79451231e368a84cc0952131487e64589aea37b4d9c01f8d149bfb39b472c87511ccd19a676686691ded368636d97b4912737f444940f59df63b4c7878e671c32022c07a42af8f8a4982060c81101820aba5c1c3f9076a15943e38b8296f75464408413b9fb63b741be8ee281af035c3a7813b0c42186c5bd8fc9108a47fc38f85690056496c13b8da096f704ec2f185e90c42186c5be413ba37a170c3a793411f82487c2dc85c10bde15fc5bd867b0275487e06b827323fe1d3c7e084250b5147fe3e28842a37b188c8ff51b9893a28828cac2331f4542a6854911f1d1a0df476e511d814a32c22d4c9c9136e16a44df506196c6183c43d4fed9b9a37bc3a88de49a6b26048dc40d79a6a035c777c61b04e538264e091c9138e1a447b54247848e38ca69ac0d71a6a1d3c01585691c1134d63a780d71a6a09cc2f185e916fa035c2b4874f1a6a468c92d8da19f5209cc2f18da09a6b0ff4310856b965615aa123ce4f0ea239220f2c9b9244e26f44dd8eef1385035e0f287e1048e035c413874f1a6a1f84413848920fa0ad493842478222186c9c98565232a170206bc1e50fc2209c06b8621048e34d6c0286dd0911091e3f0874f09a259b44138246857b07ec8de42479dda122206bc1e51fda178c2f487e1104e04443a780dd01ae4e4c7fa82bd20fe003488e86dd0dde1b94a23917f20c201f476d9805048e2d8c10b90ef14ee29ac1298d349fdb07943f088271fd941fe01d82b510213fb69a08b2909113ea67b38eff0ea23dca776cb0b1b3107960f285e30bd2188430d85869dcb3bfc71984ff1de5161e2c38da1937a167c4db4c21840a59825bed0ef0b0f489c7b341e58e9e4d047e08e0903ca59b42dc858686f70dec78145878e9e3f0421287e103ca59b49a08b7d0f8a60148d185870e3e4a5a5bec74f1f82109458591c91ecd10961fe84da83cb3f049a0874f0bea07942bf84250b822dee13b82750e9248fa5a9d07f02452ca63a786410c7e41248b5458782163b94019840122d510968ff867b0b8604ee3a784d1136e26ec4dc89bf1df63a9473d86ff080a2dec394813b04ae2d4c4a341e59f824d043f081e5165217d47e093410e9e209c13b8275040a080410381f720ae1d24b888da12b2e161c21241e58bea47fc8fe98050dc2164c3d584eb2a46601436d867b23461c7c3a784d126820794200880d243e3fb4162929283cb601438f8fc100d636ac3f086db10b21f148d18fa90e9e3f6c5f091370cf23d9c08b8b7d0aca0a4c15983d91dda0794a2081a71c923794610813b291d3bb671984ff1dd94a6604f8cb0a52f4924949d26306a1492617d9248a4ff1d3c1ad83572d82358c141864124fd4a3e8538efaa4ff45ac0de86bca4e3498c1aa526badbe0d5a7edcfdb1d19230646089af0e1627228dfc2b1237908e611c91329183271c4df89bd137623044e45065a77604bc83291bea4d31eac1755257935e4f144e15255ac5240ea929c9c3137626e48cf89c681eb03d4111520387f25c0cb4591d92bda237c90196c12379324e3718c92a4932d0c140977aa42b511c90a4ed7a88e488a20dc4650022106cace4eb7851605649704e8f9d1e3adc76b52458e4a1ca450d4f9986b63e62913c9b9093a26da911c6dd0dda116a90ec6dd0dda118a817c25b135d16f618e8356872b16042de43898cf20e548db83889a2b1ea43d3902e857f105402f9447282e34520b1c2c3057e1ea40b14c639eee318a90bc3f92bb115a60189216805700ac0138568a43710043609217805a15a2905d5f124fa15a2904c3f90726561277ac3dd07d63bd2901d62919913c160a98f04a3fb26e44dd89bf121a2722866d02708bd385e10390cc9bc3378445a8e16a3eb12842548abe9dcb042c772497f936226d44d9897f139147768ee89b0a3e31b6c37586e51cea085a810c7ad03f632fcae649a386aa268c81051e9837625728eec9c9138626cc4e08683194936fea358dbea39326dc25389be93cb0d0c4f251c58f7a605202fc05f00c2564210dc6dd0dde086a784c1f904121bda5decba517de2e9424e8bbc9e0f1b7437782189dcb209c07687ed26d13b6eac880649cb71b849044e278db65db2712c6910d122f1a1cad1b1072929167138e24942f209cb8f467b8e9e285c5228ee4841b0fcc1ea41fb83f6083233bce5b1db50e56413867b0cf20e5433b4eb787020de478348018e4211823ffc7ff0ef2200272ec0af0065083e1b4928682c7083c0b14ae78dc25b0a4e6c9cd15cd394e43e9586986b1bf49eb8e52986330d4b378c309ca71ef42084e2f840209c26ddd41b262e3ada6d5cdab1b75) (q (ReplayFast.packedGroup 6 0x60fc31a856482af189c268413b81ae48940f294f122be1b9437586db23ae3f648b087e1104e1d3c09d8401101a201c599815710820c741a88217036e3c1435e84ef06d65e1c8c28fd90e9e134433d80f489df4c6c46f98070b0613ba0abcb330276055c06b922503ca457c37286eb0db6209c50b4b678e9e134433d8efa942f20347bf85bf0432160c4018325142d2cce06b915f0db6601409d880d02ae079437592251efe08647cc8a178d4a447a4c5c0f901e638a20b1c3e707c23d1a09dc1e501ae457c37286db244a1f84413813b0f8a601498d8b7b0b06262a09dc15701ae48940f2915f0dca209c7bf81630b8216fc31385832ac204ea0b1c0d722be1bac36d922503ca3dfc10c815722c23f643f091d70e9e058c2af863509aa00a450b87e1104e480a0b1c74f09a22e0c255415782c6100465d86290fc2079406b915f0dca209c403931b072e4894a7886db23ae201c40681150e9e05047bf8ebd24aa45e4b4594090cc6055c6f3416381ae3f64a8481e5072e0454912915f0dd61b6c3f08827028a05047bf8629005208649018ce902f2058a584c0f901fe38d20f2c0d703ca1f143e391d722c2477242ace491ece13fc7a541e581ae457c37486eb0db6475c8b085070abe158442a862903ca21042df859509da1eac8ec80ed065e2ccc584915f0db61f848eb874f1022443c0dd86631e0a0baa599c0d722be1b6c42086eb22c2475c10c86a5223e2c264068a1799d247720f2d27101ae141c42a85b123ae3f640f2485581ae3f648af86e90b22475c0f246578ac2157c658450781ae106e3a78ba886d70c94098420f8cc6443a0fed45b006504de1fe846481af04dca6880d6826f1d3c06b8137041e2154015841b2b26486c85782730bc647ec3a0856924b610042838a1703fa04c41b5932083fb1c6c3f48741104e07f432b83691c25083e09b8eef01ae215410781370056564a107c41b041e18842f485e301ae215409b85450e9e04c479c8b0906d757841b5920a96133ea412384ff0755285e3908fe90261215610780d70bc640ec310841b0c361194a22820f0bd2178c310841b0c3611941ce91a30a8a0eaa20dc41b01ae44b4107441b86d2083c2f185e9215e07962a281e4841f09cc09bc0d7026e178c09880d70836010409b861b0c42178c3f08827041e202c42a8ed72c892156107880d10a9083e06b94fd0fc2083a09dcfdb223e0dfc09d485581ae04dc2f186210c36106c42a91ff116f4c0c87780a51f51215602088272bc20c7498e94a1025e589493980cd0dca43bc4018fa8883704dc31085e90836186c36d9805267a178c5be441b826e035c2f1841a8d87045c2b241378e9e04dc7e090270e8e17bc06b841b82621f8493242bf8642351a15bc58123f504de06b82b71f82564c15b80d70fc204dc40388270e9e10042b2942526363f049a082bf10aa01048009671025d0afe66f8041100e20343f088272ede216459985890b161b6c375874911be40444b482150cb23b6a15bc7e1026e201c06b88270e9e10042b2942526362034a7e82bf0b12160440182b7064a1b0c20d812c8d87035c15f858116ce035c09b82bf0b021b0c9d08b63136d12ae2558b631ada2812361c0d7026e209c3a784010aca509415f8589100653f44068807056e0c9442a85810fc2468c361924106a51b0e38d8a16857f1f84bb78137100e035c413874f08021594a12931b02620c944c58802856f42bc15b8d3484473a346fd8e5504463a120bbd00121ba1f1c98d41378fc2035c36181370b025dbc8fd8b472aa904de7e086c3240e035c0bb80410fc2209c76b81371d2e162415f803b0f8e22dc42a8b0921bb010476d968528892c2696a9592916f42bc42c874923b90afe408931b116e045c00c90f90ac904de7e093410d86481c0bb87e101ae209c2fa976f0e8e04dc3e382bf2b2529ae584911e826f1d1c3f08827102204dc08b90df2ae252a4248496980820c8409646c381ae1b0c0bb43898d164c6a0bbc7e101ae209c5359207071225a45a39555240e035c230846510021c641fc83b10aca005cb4281171ab605dc4e489b3077a43724b4c31d22560c74230846510023b5c38e896906a600ec5bd4d4785560d4a535c0d714d646c42c08b67a3fe16a2535ca6b01ae2d9c2c485ef1a8e1f1401d8f7e9a8f1f844138b7b0cf6360a5b3ca6b23f6035a09bc8111a8e045cab8849116ce04dc8b5931aa36329ac06b8369026129ae3f080d72ede21642c086db300a16a2361cfc1260512ae33d8f6687135dbc42c85812679058e5b18c8b14d5035e25581630bd2186c31085e301ae170c2b4874f24a609dc8d8871d23461b0c1c451df8ea23d2a255c0d702c656c42554eb997c23f6ca09824695f3119438e91a308c2105c1d844ab8bd2178c2e18276875727244de89bb13721eec9c884e10b4242f213bc9c9137a26544dc416381ae1d3c1398fc107560ff48138565197659b43a38415022e044413b844f08a26014228844f104e1d3c52392270956477c7898e4b15f207fc0b18eb9136509de1d583fd0aca045c139874f1f824d0406b92bd04ee49f295ec3ab0e9e3f04813848101ae26043a78fc1204e119c21489b104ae3a2a903c419240d4ae639081ff0ded47f620a95e6875726041d54277904e41f413b93372e3617d21d5cfc104e64d0406b874f04ea) (ReplayFast.packedGroup 6 0x6fa77ac11125420d3cb514e579fb62f847f68fa91cae41849474c398f2630e2378c82509111b9e37386f1092d28cea23921c912b15145018fa90d0230dc5198a051482138444a4eef8f8e1acc4084edba1ce333a0b6c16d06a53af6a22941709ce150a75cd1d92a82150a757c3f92b1d3a5e3c797269d0b291c5ca8f70990f0c746434e35aa16410476d45179bd6392c70f85171cd138a652397249c4b1f944129137234660144c286db0dba1b843718493092e4c1c1e6917897fb2c2cb924bd197fa2f4228bc5171241384e78093391d1538066638df9a55a3ba26f4ce59231a38ca6f3c6a12d420f426f1c0a1204d04d6412834d0269376e24790bf07131bb43728492826b0e2409a4dc1905648ca6b6d32f110d351e7fb8350972b5cb46a38b951445351e2e385cf147d34d6408913700760d52670cf5523be3bca33bc6770ea23a3a633c60f0be6128452d4bfd9c020e0497f8dce97a337ec97f8dbc9797183cb0845f39dea17ca501ca472346601438e871f2e0601ac5b18a050b32280a5d0c82526360104ac9834d02692df6b5891150b212d1e77d846b1ded2ce695c806296673da48258f00958b388497f8dec94f7468c1fc8af92e05285e27f824692ef3cfc78983751dfd09d613a8f651bd210bc7a744e981f213a232bd5ab17fa335c50a413b9c4a04ea2b5d2f129525484a7684151849115e1ce8021048208ec22b4507a03a408c63343ab8c86190437686e5305109d613a8ddb085a378a13ac431086a3d22131c6db0dc60912130c70103da25dc3aa41fd815e07f20f2c26304c200ca0b5c9c713665bf44da415982d61a9a0abc00f02b23f4a025cac5009504ee5e88bca81af508c9ab404b8096141a063c3fd0755012e06b915f00961b943f088270911012e06b933b13021d3c025920b1a8d012e025810b01ae03b406380c91302475c41387e122be237c37281e500761f148ee404b8276035c3a78157009609d422c84471666482c09d874f02ae035c32b813b009609d422c815701ae111c59991d7089e52a48d38a7a89df10047f842758276055c13a874f01ae02940358065041207e402295a9241509d606b81570e9e04ec32b80d722be1b6c09d804b02ae30844b785c0809709d459c80d7142e13bc09d8157014a209c06b8a171faa1e6c3a38b390e9e09d40258ce10c69012e2b5804a9667456c11595a8942f09d4283c0d71a6909d609d8157142e57843a7850707fa035c7ec94210ac2457c36d980522c21f8405291d704ea44746fc87c723b9285e0ab850707fa1d3c06b8fd928422ccc8af86db300a50145a346578ac2458405282750372195a283c0d7027645840ab80a516721d3c31a934489df540450b415782ae04ec06b91d7104e1d3c2838d471faa1e6c9b391a7089e13ba53dc20d199129ae5448a6a8a0f055c59c813b01ae475c5be850707fa29ec106847d08fe2e84032968d04e529ee06b813b02ae2ce45be91d7104e141c1fe8d471faa1d1c3cd936714f62e840324d4781ae055c69ad1d724a5141e59c80d70e9e18d45d441578276035c283874f1fb2055c8eb820d25e22a244dc4cc9951233220abc44f02ad332602c8abe968f09dc4dd89b90ba226f2283c13b1672035c28386350e9e157c7ec8b4709aa112c8b0934d1dc92ce6b95813a8097475c02593da9513370459c8a888caf1f842af8657233232ee3cb82ea990f0d5c1aa820b05892e0e51085a11429026604680991bfd2d1e5a38fc096fb092c5a3c0a70c6904ee09d80d723ae09cc44692528097469c11982712be249f40254b3387fa60fa568cb9322652b1606b933a8ad70ff42b54a6b958e2b145688ac0942f18d4139497f8122024c77d44ef87fa189c2b543ab814213520b4cc8706a904ee09d91730fc2035c8af86e502763f64413874f02d213bc1c9c2fb16860dae73a839312fd0796413810b2a4905a609d80d722c21d3c0b48e2f1685066e37e86ff141d05be0d0819b1d5d05a609d80d722be1bac36d92250fc2475c3a7836b0a0e157c0b483572f0e47ec3f080d722be1b9409d803b0a0e15841d5836b0e9e475c36d86eb0abe05a41ab83971fb260140ab8dab0bfe0a4c0f2816e8757209ca92416f8fc200ec408915f16860a0417581b71e0905a601d8217056605a40b786bd10210dae06b8b5683cb203475c413b83ca035c3a78fd922be04ec27783f9073a1bac8b0854524fa09c42b295b106d64e1c0d9827509920eac99e497fa88a4c2418b41e581ae457c37586db06d6086409d8b470e9e3f6427783f903ca285c4bf84c914d61a94723911e94d7035c7cc4a178276035c8af933d06d62d1c3a78fd909de0e742a28a17075716bc1d54a1781ae457c37586db06d6086409d8b470e9e3f6427783f903ca159408b805914d50dae3a780d71fb2457c09d836b09df1ba436d8da108be189c4bf436b81ae3f648af813b0dd21b6c9128545073a0dac22498051efe13ba3aed0990eb925fe7e0902689df16441d5436b81ae04ec8af933d12fe457c37292250fc2209c18e83552fda1f141b58cc909de51124bfc74f01ae457c09d933d24c60d542da8ba883cb1ba436d81e51f823d3486641e58c5218b499e413b81ae079409d874f142e4584af8927d0aca4584912859706ba2d5c098978712fd285e06b813b22c23f643a78a17022a591a50bd5f124fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26fa49fc0c100be042c1fe856c900313947d5436b94f61192093d4b71bfd017e49f81270b52049c02f893f028a03048d181112a164c3c9c98ef52c0e5c0c72b412780be22dc49f80c1024e044498796071f564a4a093d7e32541017e49f805f0b52017c49f80c123461d3cb81938b19c2285c7d4405f8182051449f8c67195a20a42728fab08322a0c292805f0802049a02fc14518ce49fc400805f06d61f4432a8126995b03040a2893f18ce4a4c52396071d523bfc08b83811e25319e3a791a32fc64e2c8c88fa918ce3f6a604c4670a123ec492e8aed1b4a39b47568e8126ce52dc7114bfd8d3a3dfa49fc0c1127e0ff40a2874f208215b408b8f98927f468c1fe874f0a8a542c820938b09b63e848a4925d2fc62bb449f4127824e3ea25fdc7eb104e342a49fc9c7137a26fc4e589b30e4e1f5449f87b727952fd6044813e978b025c69c409387ba024a0d6c1ad207123362cc88cc96cf1c0c85b48f387be23ca25dc59f09752cf60478b4e8da71c443694b298dfe2cf2318c5af0c6128ce2ea8cd681af028c06b4a039b7e0e224bbc80d2a2d0ea620b83a892d3155c7e248b78f3a367244ac7e51f5905663598158883b10746b346df87fa32b2343c3672bf519de38d8cd8895704447fa4451811e3022049c0930d0d0c463f7964e82ef272c4dc89bf0b9e05da15fcbf5093a2f1213bc35d1e0906664de89cb0b9226fa0bbc9b9139226fc8e289b2824f27242d389be818305dc406819904ee03047d09292818305dc406827722d6066440587e50aba156c188882909ca07342c380c1048e05147ed82bf01f24bc41b58893024e3eac33d8b670a46399c12e9131209d0afe40682bf0556202c8b584511b8205a215fc41923ee200415f431182ee203413b8199252509de0cc855b0e9e0c449a48fa104ee12ac26cca471b3112ae0cc81770e9e156c18893491f422034a26855d228a1f9428484890b0e291c7548e4b1dfe3dcc7348f511316069c1f38d07112e0254431431182ee202c3f2874f066612ac2728fa12b323be426885c314663eac0e6811b1b8209e418844ab833212ac5198eec895715748a2874f095645242688177104e202c40687e50ab613645fd8b7b0a3a139c8388da12b0a0acc1b48168895706640bb880b0fca156c2558677056a3f344158d9b0dbe12e45854677833209dc255855d228a05dc406855b0b0e13646f58ea91c963bfc7b9808f01f2069c7348ef1209e11fc1f08f5a8b0f0b3c74e44d98332291a255c1990bf23a120ccc17710161f9461c98050dc206640e6963f055605a20ccc177101a06643798fa8851f096c77d41998fca05dc4058985300a1b8436d8c39104a156c3a781990f5a0aac9e781688333147428f937282ef1f940bb94d1033220a48458488833305142ad92270fca05dc0cc848904ef291c6cd4211a2023c020ccc825187212220bbc199051e5cac0bb84ab008209dc9818029165208447d084628423528410898050266010445b931d2776448c4014277826626145418277100e4a4a255c177051e5cac09384ab17fa05dcc02828f0956084409380530de640bc65c44ab930a0664147972b02ee049c5238c37137d11de3019530826b010409a868b09ca0daa13bc7e51dae2a0cb22423f937226f44df85c704ed05de147972b03321f942ae855b0a3a148c293847710523e84255858b08c6136493f972b148a10a476b806106d605dc0198807063a06547d4823f1fb513663e28c3906d512ae7d5846288ef066414785230a4e15742ad84772e5629145238e4b1e263d9c77f8f5b1cd23aa433b81a507ba413a23bc985300a548468f858686d71eb498d8968851f0a3c7d0836b03320514231c67b251d11462c9921709550a3e1b5828f16163c4c0a28f651dfd0a466e08130851f0dac0cc87e50e9e601489b91a30dc211441478e2523b654b48bc8894851f601422881990a46347c4128c390f8a3fcc53d86e11ace118c18c8291051e006403a8a0312ed118e140816888a306641b5858688831f6c81e436b83321f942ad836b09ca5bd438e872124fd0dae4c2819908ca430476b87e50ab64a5c93f835b0f560dac16241a39d6a37a423b8edc83333d342ae855b0e9e06643c887930076201c1ad8451289a35ec220934926ce082c95c84671f4211f452381a31d1d11467a6819900760d541ad81d10f8e15748a2855b0e9e3e6426c84d10e42085ca6d8463083238a20cccf4d0fca15742ad874f10223d3c053944d1af611049a484510af6359c2338fa1148e366476a8eff1b3606649b38b392b9e3a3a7a7cf4d0aba45143a78f991e9e13427cccfa11c513d961c08ea89e9f28cc7a6855d228a1f947a78f65148e073420c963e9ecb15748a297249e9f0d5c0b48e291052139420c959723e240827a6c55b0e9e20948d18c39130a60143e297031af6136c26886e10dc6359c0508fa11c4a3fcc1448f4982d204c402895cc9e8f14845d64b3980862ce279fc527224d3ce62908c84980f1f9429093dc8623272c4da8361180e0c42782c9bd137e272c2e489bf139607a4379c9bd0b3226fa36fc8250dbe1bcca1d83529de337ac77f8ef11c3d3be67d08a8309a13a3e7258f131dfe387c7ad8f5101f6022c7c84c67937e183c85390c28cef025404b8ef8847f3a3c33b809718cd06fe01f809b22425204a768fd7047e) (ReplayFast.packedGroup 6 0x4c0c2dc806509ca01142ca41358be6323c123813526623f6c07c809102165ca47b18527085214242b683d9137e3f6c5998ce30c124d9c77d8f6b1e963d5c44981a704b104d62f980911ec6149c6478b330852542c87d8509026a3f6a2f9c05f0be61b9c998852501221514a8589bf08b211543a8883b0b662e8460489bd138e3de44dc47518b8616ec2f580c08dcf17cc147c05f1fda149428e80912a1643ec14785812aaa20ec14845f39bfa17cc02f8455085202442849331137e2ccc7ed80f319c618249b38efb1ed63d2c44981a707ce09644398f57113a0fcc49094a3048d17ce04885f28c9f54ac6ff45f396660f067f68dfd0a12542c87d8fdb051e26fca6886091532091a0cfc54309ca16ea048c1450121049e4908005113902462ae87e50ab6017c3a781270a42149c295819f1fb60f04667874f1fb650fc214844901223a6c6de8ead1d563a8c74f8dfb08e20efc72940919fb63b840ca874f1bc6119c74d8dbd1c623ab47468ea31d3e02441df8f9110fa03ec748805b036a38e21e0c42509a2028437385c10f8a4c3489b425990da009447888ff078106fe73a82c8833f1d3c02f819f024e14ac29387e5037e109426880a10dce161c89b85c084ab37bc97f8e22837f1d3c2ad805f033e50fc3f28ccf089210a4093852b0a4e15740df8e331b9a3bdc7798eeb01f2023c7098de31dc2119c0ca864e837f1f946678449085214ac2ae81bf1bde393c7af8f5501f20f6c2f9819504aa096477088b51c4517ce04a875c874303e412e8450837f1f9466783a1037d0f061c68f2d07810e8629080f91612327c1d041bf834e025421481bf265e21f41c0825b06f2016c6e782d31bb106fe29585211aea06fc1d0c80b261906fe1c08f0c833f049c293852b00be1f94667855d0ab614240cf85b90b8220a42c39136835f1d441bc90a705a63cea0cfd131048e03e45998429026a11542238ce1033e3bec5a38f031dee025c30483bf2d2d067e2148b33012a067c7b58f5f0c1211ac8e8419f885244c40d387511b0a3d5c327838d10c621b42338a8911ee23c40df912107820e9c0da81af1d8504d6898824701f23fb46d5819f026a3bec5a386090be5067e7b58f5f0c12545209ac1a70eb9049e02f87e5199e156c3a78509024e04d47ed8e55287e2f6c2248dbd1c623ab47468e9f01e224840d3809117b90616099844d1bc6120c0238479043a0c8c2a187952e3d04d609a805f0e9e049c5ed844d089233a42ad943f0fca333c2ae8509030a067c0798e331b9a3c0c7798921011e0f9c44e8de9250a413c1498eb5033a0b24766419f8ab61f94667855d0a120254214874f287e0e846f78e4f124222645cb819e97b71f9426885b90b8217ac41484e50f8a20f42a1931b1b8211f4bba43a1834e0254079874f287e10a422483a11b62390c1f3875d84b6353a1d0c1a7012a03cc490904f11320f9c5cb8ddd033f096c02d41859b66396465b838104ae096c1bc8e5f116a39844058df3063a32b209ac7e5199e091c6fe80f30a12248444e8897026a2f6c77d8f03012e0fac4319285033a06a475a8ecd1dba0acc1059410826b37f4284805f0fca333c123892111322e5c44e80f3024e15742ad8095030a1f941d08da51ed6067ca5085c10f8a04d20cfc45508b233a47aa9579034a067c78b8ecb0566082c9fc43a1834e1d4408188731eae0f9c67084552a81061604a824701e63fb412e825b0742413a093c05f0fca333c2ae855b0a12049c72a874f1fb650fc0c28db91cde38b44908899113a2e5c44488f917c202143ae8f11204e1124233847f1d0e24447444be1aa6e10a421284d10142119c9618df6830b39c46de80911b7a38c4756892101e2069c44c889d209e040c5cb83e71d4654dcae88e9e824f1d3c2ad805f0aba1f946678be1287e14240938085011e02543ae902709b636cc6da846708fe112405c8dc5030a370a093c05f0fca333c3a7855b0aba2f84a1f81269a7322ac4568897172e541c0714be1848e2f8404a916e97c337f42848921113a22240798be100be0a3c5a78fed1a7254848908455032a3384827957907ce3daa69ccd391df637fc25192c29a7303cc12e8257209e35a42548e18999f41fc95041278aba156c02f874f0a12333c66c84291a72049c739855d0ab6359a093cd65024d34e6728898b1a7133662dc8f9d09a1333e6d98dcd1b6e03cc3a780b928e22274444825d04ae36c46f7904f1ad20f846d78cd91bbd049e3a780b928e222645cb8ccf0852109426880a108ce049a6b3c0f30e9e097412b825b1d0238ac82788b507c237d466c8e789acb02e4a388899172e096ca534d39999e21e45cf887d0e9e39b472c81a7265e095c7328d651be6336623f8de297b7017c2848fdb1fda0a3ca688247167a2ccc4df860915322f6a59ec7e50b021474aaa87c505212a6605980f901c6226444e8b971df6097412d8a99074352f489883a108525504670428f9fb614245f08b3d1bfa03cc05c80e311322e5c14794a6967b37f40798b3d017233640714d07967a248466cc4a71db5335e49090e72a6d32e605c9470995b4c6cc114c678a4214ac1cd8f468307442c58240c1939226fc4dc87bb0305017e02f80c1142f18fc320874f15da5df214fcec9053e393249fc4811bc5017e060805f0a4e042c49f92012c0e3ea47ed8b330c06)) (q (ReplayFast.packedGroup 6 0xf2c982845f134649fc32a902080e71d3c035840100be01cca1f80492c0e045c0d8874f00d601242009607005a1b0402f8073287e045ca858459088e03044128b390e860752060c05f0a8a06bc2dd85c31f3a0302039c06b00be0124b038117034e06c43a784012c0e042c08b80ef2716528c21481550a1226fc0c28dab00e612a412d825d0702353c6e741b188c63e742dc41a78e9e01ac02484012c0e00b436087ef02164e2ca859041084a4be482e87430e32069c49f85430f4608e47f341a780921d3c820805f2a161094224806b27161c642009607005a1b043a18f9d25f210543f784970a3a16ec412883b0cc61eb415882bc8347262c5cf88971dce038c49080b91c55061672c8e731b9a38cc6838efa819f00f45e240af81421092041ce792a6e377a03accc50105013645588ad112e2e5c02695871a7237ca026cdb1124236ca024c06b100e20343f2805f009201d459e813303f609542dc85c10022013c023804d025620f437b80af1a163802057c4e5101a15743f284010a8619c4ae783d103fa4524b4f836f017637e2041cedd06ee3ba203ac04900d6203402f874f0b7233647ce846280e737947338ea51df6359473d404980d6201c40687e50802017c3a7807300ea113402486bd01062cf409981fb2ba619cc33880af0a424f3c1488fa7048d020e3a7807500d610042ae807300921af4067805f287e10a42a281850b86020c060418588521d3c200943f035e020e2d98082819f417425c857a8093017c3f2806b100e0a3c03a844d0e9e20340db90b300922cf409981fb197e574c23e80cf0a424f3c07acb4306a1033e0d880af8fca49a42a1404980be01d4224874f216601ac23380290fca201c147843f089a1004a1f8429101a3e742dd88250092033c0d340838aba3b844068b590e9e100435e8807034e119c04185231fe617e4857874105b646ba041d1d71a020842024c52b0a4e319c02495dd00a1012623c804918cd01d603588070aba1f9420080f500ea01cc035874f080203d435e88070aba1f9402f81850a42149c295803302e648ac4128c07279e1eb498b8351028e018465f8083015d0616039806b0e9e100407a86bd00be20342ae81852242068c2d981bf0a46302c0ea41bfa3ae48ac0d2cb950421068e035805f101a068a0c2c07300d61d3c20080f50d7a017c3f2828f101a15740c2851d0346209428481d520ba06fc0d241a3875216ea0c2d22b03a903d602f87e500d6201c14781b701ea14840c281fb0522370465f8b4322a20d620c2c7e500d6201c07a80910a56149c29081b70052017c1478073085205cc41285b3180e4dc49e787ad06a20a2c65f903f18ce1154111818481eb01ac3f2880701ea068c12ac04103f5068e02f80f50fca01ac147880d036e09541d08523075216ec28481a303aa40bc8a491fd2872331a1d4cf9d03a90e863a781af0b662ea40cc821084ab46f42b590da81eb017c3f2806b051e20340d881950852095452280f484ab017c3f2806b100e0a3c12a804703f50a3e25586f121b50956035880d03aa142403584291b560984406805f00e600a414783a1036e3e7424585bb0346209441e825508bd0e863f281af1d7a20f422f428f882a4452130ce311b7a39c466b8e548447088c2474185830a2e547554223882a12349ae874b22ee554a07acdab01ea088c0d384a10946296a12ac453242a44cc11d8cc4848f45441aa407583f60104123407380d6201c039871900be1154331820b02ba014c3508074835f5e042dd407580d61a0419989c3135e40bc392826080e71c6403586a10d66201c406855d0fca100402f874f035e1484295809100660ea40398ee1097201d409981fb2636342cae9930b04861d3203ac5270a4205cc4128c07279e3d1c7b0835080e7157401985270a421f9412380af02e620947a3807500e506be03582550e32201c02f84490cc6126435081af101a1f9434085970a8a0ccc4df924513722d6414389bd09ca454473a89c9186a26ca143c5c71a85095603581af101a0752123c1fb008e39720fdc133263604bc0968321039907564df89b909464a3a0d7c06b0d66157420081af097200ca0d7c06b0d6620342ae87e50802017c0d78f9d0b76209424484150e32117c32c86b30a1206920d7c8070aba1f94200813300664c6c0578075025a04bc190886a834b068c01990b1269901ce29087e51a163d1c49b807300921d342bc4185972a3da48fa81848123149c04841859c9a3c046f683a11cfd05565228ea51d1a38c47488dbd1ce2267c0d2887d1822224474f81f51d0502465fd885a80d7017c035874f07fa0244a8584db089210a42b6810b022e00b4820925d08ce528ca1f8185048e07540998449089a10a420a925d08ce55540d792290cbe5ae43c7819f08fa1bdc0fd8154848f1d3c03583fd00be50fc04894a32a1641042b6802d022e042c0c284db089210a492e84671f3a16ec0ead16d035f2bb412a418587fa136c224844d082a24fc06781850266465c3cf8479266e36248c48fb4819f120c224841d089a10547ce85bb104a11e48998049266e36240ea912300320d4414380ce834f2f4474541359b8244aa035c0912a1643ec035852716663f6c4df86091df606bc7b5406b80be024409a81a7051e542c035820b0a8a1d4480c8e08834f017ca858b330782) (q (ReplayFast.packedGroup 6 0x192ca3c40c18e9e27340608bf718962ef20d3c4012c0e13bcb01810b0fde3ae4331408382921d3c024805b02aa087c099834f25420814a85883d10765004412805f22a2020c0d1d1150459055693e95f10ad90526099883b104a017c024874f0fca052489b894f02aa457483881831c5e2dec27292091911055602481330fca052489b855d0ab620ec94c882500be05542dc84e5039a2dec95182ab059a0d440f2867b1c323da47698f3b044a29fa0aac14916e204cc41d9151009215742ad87e50292069c41e8155196207941a8963b254649ecb0283992412501a0aac1330fca052489b88250e9e017c02494010aba156c41d9299129e161c8a88429091220f42848e2f04e240640ef834d1d7a04c422f8f61082e068c02641498fca156c099883d107601243a781490b7207340aa915d23ae060cbae8e2f221e0c643319685075905563f28133107605242dc81cd101a01242ae855b2802017c34e81550cf606b20aac31902aa0d420a4c049037615742ad813310761f9494c88250912500402f874f22a20524baf827125a6087c8ae8082835b07fc7524149826620ec024855d0ab61f9494c805f0e9e05248ae907123ae570c9ae900519910526099883b22a210a44068049037615742ad87e52532209441e805f0e9e06b40d781b1221e06fcb8492d31bce05220dfc1af009215742ad81e506a106c63a281e506a2075c3d286f70662013c0fd41af8266209402487e509121d3c7178b951e2a0a7c4d941ad826620ec8a881a7809215742ad813310761f9494c88252802017c28491fb046e2e5473f8f691cd63aac71094b721e2128c5a7417783d21182099c1770092069c099851d0bd6122c24382310b76291c0d84133834e05dc024940100be06b4af081332bbe1d2c0d7848d1c2e147c11841af882a485c2e0819f96c6067c50241ad835e067c4df41a782ee012402f8509035a147429385250a4617ac1188dcb0b76291c1028489034d06b60bb81ad0e9e012402f848f07e614ac28f8529079a0f241188207040a08040df84150d32117c93e8ebd2e523e0cac28159101a0b920d6c04902ee1d3c11c809f046652240d6927d1c5e57c4a7981bb20ba15b45b895ed23b908e60bb80492802119c02f85090472147429385250a4617ac1188dcb0b76291c10284890a2d08e623385090472123c7ce81af0a56291c70f8e691cfa52dc754423fa1a2129c09d423997fa47ea11bc52d1a1505de024823f09ca08c4414940100be14240bb85270a4a148c24481bf040a081c0ef882908521064b7a8e170b02013411ac2371f4505de11f84e52f0205dcb8e8c851efd05de02f81bf009208fc2728231105210640bb8e16846301243a7835b06ae016c3f28d6282ef08fc54185972f02534402491692bc220a402f854526ba0fe40bb8745200a29ac3f2855d03ca0e4c1ad417787f208fcbc094d1009220a43a7854524fa1d342b687ef072605da115c7492b864cf20d1c51f1759020e2fc8b951d563da47108ded09d2393202dc6bb2a1642542b6404d9b4e09844c581a3009a21e409f805b0105030606082bf09462eba111c69d06a907fe78783771e7507a620b969a80b7458c02d83dd094636c46d981271b5d075611a822f0cfd06fe2e085a8834f387c7ad8f6708da145a0cfcc37033e3a943018f68833f18043078eaa830b1bf42b141838fd6216a0a4ca89172a2b1202fc74f00920ff4a10934f082a017c0a483fd030a07f42b64163845608d437b41498d76309493e405f82c61d3c02483fd284202b424c8333037e54d402f85c30a4a17ac523814880bf1d3c02483fd284206fc0b1934f082a02b4199805f08fe120c74b81a703fa13bc2b6874f0d76385cb1a8aed1b49017e3a783fd284254d49c1934f082a075402f80ad0932093c0c18fa10b2e067c4e44149849e15140a48b0515d2431c0f48361250e2a920fec7e50aba1b7a0d3c7ef20ba5034118418380be093c2a28a47034e067c0c190c71d560ddc78a41d5879a1d0c24b41bf8e9e01241fe9421015a06b482e934f0932093c2a2914906ba0ccc0df85eb034d06fe8a4835d0666069c4149781063a4ef42de41b19b36385a0d3ca4700be067c0c18b0503d22ba20cfc6fd2b6a2eca0c2c7c50ad9058e0b1804907fa042c05691991f8e431c2b6852d116634d20b1c52b0a4e1d3c02483fd269e508420a84990a8a058c8a4836f063a3e7413b416384663ef20aac1e506dd052637e8839133626744b088670eb2184c3938aea80bf1c9c3928afc8093017c024879b029245ac1fe81630e9e50fc0108509238205540038da3196a327467883af07ce03cc9024163999e528a0aac049029245ac02f91c10e9e0ff4a1f8021288e1b9437685090a4e345c6479373085234f46d18cf1193a35cc04a83af02c603e412c414980921d3c200942522fe0522060c4a7057d01ce7248bdf2ece399a024c145009101ae1448d46809301cc024806b00be1d3c06084012a16581c9c593031a2644d4ac9802d02161c6433181ff0d821e3c3c8879510764d6caaa979c8183017c039804900d610043a79607005a042c36087ef026603042e085b9107620f4272858103f6150c33895d2818301cc02f81330e9e01ac02484012c0e00b4360810b022e4e2ca8594a3018216cc28c40c18e321fbcaaa85bb033e139420c82290ce2) (ReplayFast.packedGroup 6 0x455454a41b18b9e2a5c55383610e1242242528ac121a629e20cfcaa5156e2b1c1b085a50b9e3e3c7d2894882db272c03b81a70fca43b427283330446358c1ad92d50e72272496f89931efa056484789c282b3173c4dc4077834e272c03b8c5f0b7226f487685f9028a26fc87685c91e023aac1bc815b2fde26e203bc1a702b2272c0b68ad50aba156c1998add25be264c7be819f157a1cf484e8ad90fb6417cba1835d14fa075c80b824500ee061c019419f988a2524847836315b2317453e416d834e272c199816d09c215145238ae903622afc3dd925121da2664556891b0a020e741d2888315c105b62e4816d213a43b40cf981118d61f6c558419f95f6084455b416d8b3208aa0acc9cb034e15740ac871118be165c0b68ad509c2431454e8ae306c21f6c367820f157d05b60d389cb02b215740cf816d034b1c441078abc833f272c0d3815902da317c19985b918be165c3e2882521da069454b4159833e2b5440f855d0ab60ccc2a281b1040e2c2c0ac41b1948e06c4574419f866607fc0cf8add157a2a6c96f909d06c2264c4d08ad8833f1ccc6228a4715ba067c54d41ff866608b42cc85c909c208c40ff8c6b152908c65528c59156d08b62cc90ed045717e42dd85c91ee105263888148844b1f0c8c041a586c2151427085c902b620bc1d18867134a15d430a861311b21b5c09c8499061e1dd413c880d1fe60692108c72d088105b638890c518be165c3e28825066615142e7816d13ee0d844a489ab10ce18543098139093228dc3ba87730fb6203439f821113b63fcc13c92e8841f1cf4107876e83ff05441b085c9105e0e8c4d2857510ca1b2a0b6c16d0d4607fa0acc33309c205643dd92511332264c48d8f7d0a020e74441822506c2417c115909d177d08ae5d183a517dd08965cc8b8082b32f0c5cd8bf30e7a4274616863d0e5a1f6c1128c2919561c3c35681590ee21304019422589c21efc1d2870509762314280830d210e2472103c71321da2fcc5f28b870b4249441b089931efa417c1038bf0841f43ac9ba420798e21ce435184692ae2132c3b8419f8f764b7c1b0819e83ff16640b682870e725f2a0b6c5cf2df2135c1d187db154105660ac816c83ef4d743b941e98b320a1a0eac301006506fe27090bd2df106c68238833132640c47be88ec835f1f6c97441a7809227120cfcf4311ad058e1b08363164d05566358aa7155e1c0c705414f956e24045794149afee1dcc09ac4cb26e904ce8a192de818327644f98a1118a22942041c70314dd004e0078012809b07146a94049809a012450b405b94a65df2024c05b009a00841ce804922261d3c041907d129e39da041c63f0c821d3c6c18083047e5df2041cd8300420e743cd863f0c821e4c3a7855b0aba4a648878a03271e2ef2039c2c506b5016e024804d00b6285a02fcc4d188630fc623814f1891016e3c981fc809b01cc8a480730266209402f80490e9e1514a00804d0106016c0aa91a3040a4cdcb818b63033e28445038a0d0b862d2a041c073009a0124099805f0ab61f942ae87c50106148c94c87c51a3e20fa041c08302661f142ae87e50ab601cc412805f009203043a58eaf083a4a643a58ddb09261eac2108bac8183012409987c5009a1d3c1388207107d020e0a4804d80e604cc41280490e9e20f4026805b02aa07dc99b969f0b710136099883b00925004039882500be1d3c284855b0fca157424492990106149c29185eb167a16e421491fd223a09c40ef804c810701242ae87e50ab604cc41d9299104a20f4039805f0e9e020c6ed848f1c5e09c43d583cd07920d3406083ad0cc6443c5bd89c1298e472460740c18fca04cc2ad855d1076012402f929900e6123c65880290e9e209441e808304e20d341e483cd0a5638bc88e841508be5614406836f05c9020e3a580830b72107c116941481071054116869880e7030404180730bda04cc412805f00921d3c09a8c2102c6542c02d815503be081c0fb821f0e921bdca69867b0de637820b1c049026a308409980830a4a01cc41280c10bda148c28e805f0ab615743e292991fe6601453d86db0dc21b8c42c839b06323d2209ac74f009204cc03980c1104a017c38e822b064e0daa060c133104a020c292883b091201cc28e81350092254c2f685230a4e017c3a785090b7210a4060950b00b605540ef82050e92385ca69804c81831d3c02481330106149403985ed0b7210a4412883b09123fcc28e813512a6148c293805f0a12156c2ae92990182077c102804c818320f441d882504e206b482b874906a22164155816303aa44dc221820e80e7069c04185250266209402f8049049e12240398207040a0d341b591a3300a29ec060885480e7012402f8133104a069c28480830a4e1494244874f0d76016c2ad8271043e01ca0d6c1b3237d01ce3e29299130a308403941a7826620940418525091220f402489530a4e017c28481a70ade16cc2c0857f184206b40ef8e17046a369c33d8e491bca4bd473d41ad8e9e09c48cd821f00e719ec03941a78bf2020e099805f00921d3ca008083034e016c102836b033d069e09980830092500402f81491842067e53d819e82932614099408380921d3c0a4815522ba0524099874f0092016c1a79191254208041a6883d1076017c1278083034e4064b8180c11e9639247878ec51ed6)))) (q (q (ReplayFast.packedGroup 6 0x841ce8e7686330e3ca7d4171836a05c2163c7a921960b1a111c22306722792186c33729490c161fb91d886071a8c91b43019d6e0062172c4b70e7a549ca2e42df8fce0982166c7e71976204a15fc21d002255aa15ec7c91dc60dcc77442b1806e42420bec17d0f110aae5eb92c2853f205c40987c727410a3e00b8ca6851700b4936417d82fa13dc27c8e3681830304532428786ca402213bc9f914ba0cfc4eb4063ab3e018a0b3c65302ce414a134c9ef14ba0cf44fc42678fce0b920b1c1631605098601d931884b34cfc45542559db222aa041c70b0105091e3d8925e848b36646c6860d19e108fe393903c847316642a08237aa923b3a11ac27b066a5c52119c1b5060908c61be837329661ff2116c7bb082108ae4e483391369088ebe78aa4841f1c2c25741d586060752103c7950f3a203a0ffc02f2fc107e625b95c92cfe1bac0fc963083fb20a483341fb936a271c4d783612e8e49e20fbc9c1138e1a144e141cd8dc21ba43b941b18b4e16945ea41358e7a12dc09a90ec80d353b403495ff008a124a030c061099602420d7c021086a10b462b41ad8dca1b74654876c834f22a47cb9278834b0284682418f8e7a125a0b7c40107fa1dd209bc3f9026d056601083e707b635c2048c71303ed01ae048806b187201ac048818f028a1a2c37286dd0f2601242d989c502b21dbc0fe876c82b31b74372975900421bb43d387a90f4218fc32086450c861e4c2ae87e50ab6203435b9375073e05640d2930f191e3e740d683d103fa09a46688d4d196a35cc6788d8323ca05bc1ed9546834b0b141a8886b1e7e16520c7c09100d630e4048855b00d64d2c37286ed0dba1e4c2ae87e50b72069c0d2814882f3309c1d28bc08123156c2ae81a7031e05e40358d23012205140d6c6e50dba1dbc0d5c80d285d063e2e0806b034e156c9a5855d0fca1bb436e8793031e0696a038cb0831f1b9436e876f0ee6340c9ba41798b7613640354159a5323b843b9406b80d626fa09ad5bd092103d647095a280d703d40ac87c52eee1f940d381590f8a03d462f882b0b7205e40358ff3063231fc2fc406b81ea069c0ac8c5f0b7201ac3f287c50e220d341a5882b026a57849dd8dc103f60e64b0281fd2ba6117c3b09208826b1f9407a81a702b21f1462f85b902f241d40358711026a063c26e87ab224a0cc41ae8597139626f40cfc8bf0d9e26e20c7c1590f8a1f949e680f482b3069c07a806b0aba1f942ad815909ca358c0b64159834e03d4035855d0ab60564b09951102db01dc1ad415980d603d40d3818f148e16ec0ac8c2108ce20ac3f284890aba156c284807706b600ec94c816d0a2d063e2fc85bb1d0905e641595c9063e44920b6c521279d056641597950a3a20acae497fd063e200a09ac55d0fca0ffc75993f681eb01ac2ae855b01ea069c09a8077104e584c3e28ff30fca149c0d68cab104e12249248350826b069c035855d0ab601dc07a81a72c2614740c740f580d615742ad81a700ee01ac09a87e50f8a20942448159039a06b407a415980d6069c09a8c5f0b2e0ccc4e58351136a26f42ae87e50ab61f1494c88250b920e8c140973d1fe607f46ed89b8829f102436c4135834e01ac2ae855b012104ce1338b0e81230d5c03bc26b21a901ae3f2833300d6209c03b813301221cec63f96132a525c5c8a483190b8614747f988030f8a5fdc574815515a904ce03b806b0aba1f94048873b2e2e04cc56a873b2a522b840a48c81155904ce03580912c26170c8a4873b2e2e54a403b855d066606ac3b787730d0204cc6098c1525224dd42658bb682672ba409a8154812301dc0248ae480ef01ac41387e500ee02443e281a718fe41d418c8ff2812301dc03588270fca0ccc0d3873b18fe584ca9491492e2e0c642e1851d2a22200c3b787752fee1c542db8b0b2fe65c0c014817901222b5c5368a8d187a2aaa048c155029e2b1a03bc7e500d601dc3e291490ab604cc27285ed2eba475c048968510b904ce0358077229215743f28545034e1cec64195290d0204cc0d28ad70292241455541338e761c443b9849918be165c83a85c3125a1384b7c859b02922a9a03bc07700d61f9427285ed02da067c5a4835480ef01ac2ae83330a8a01dc39d96132292170c0d5877302b212642d381328357584c28e8715031f32141a94159aa521dbc3b9868102b22fac60c9375120a132c5dd4159958e2bcc9ba890109962ada03bc06b00920ccc03b8f3902b2063c1b6937e831f0ccc96f89931332012456d903112361eec2d38f390fca151427096f90a062b0c068828105f62d0c17585f1031e06aa0acc049160101de58092df132640c47dd8aa300ee2a147bb85f115865be456d4077a9ce2a3a035c7e500ee05643e284e5279a272c0ac87e50aba069c38880770f8a07340d8806b04f2431419989b5138606bc4d8406b8e7e1dbc3b9880d0d6e3b8485d824305be01aa0d8c7e50f8a07348a8836f05b61a74722873f06a254a498b8dac833f1394bd1415982b226fa0b6c41909ca20a42ca835506ae00ec73a8cbf03f5056603b816d2e92272c0d387e5066615140cf81b10f764b7c4c98f7d02b226e4847915512922ac41b18c5d14ed0566ba4815883632adc56385a50b9e3e3c4a3894312063df43d9908f15e6583c57d419f833e1eec96f89931efa3eec0d89853152e) (q (ReplayFast.packedGroup 6 0x1e6c37687a70b8216fc2af861b0c4e44742ca867f27ca1a940af418f803605e667887930f361e9c3d48d5906fe45ea00dc6c100420e7437686dd031e006c0d5811102f24874a0386a882f305e40c786dd300a06ac36081b11b3105e60d5879b0f261aac36081ab02221e6c3c9801b0abe4a640bc94d10dde1bb402896c5101a46ea0dbc3ab0dda1e9c2c690ef0cae364a0d5c18f0042366427f8c9c82f3157c2b0879b0f26447200dc6c102f20ff400d806b0f361e4c0d586c3102106ae0d586c0836353449d741798dba1b940db8771031e00841ce9223003660148b58d99036205e20dbc01b0d8201ac37286dd08021dcca12856480371e6c3c9801b0d561b040db86e50c42457c0c786dd300a006ca68908b0c82190c0359827101a07d4a21401b8d82063c03586e50dba60140db862122be006a0fac64121de31bcb7584b50cae435c5c1401b8dda1e9c2c68021003612d432b8d9309fe32620dbc18f0dba1b042af8021073a1b943b992230cea008431f8a4b074a282a0c7c6c100d61e6c3c9818f02224e4ca6881b70d821e6c37286ed0f4e186c313878880d7155c03541b78aca1004408418f8f361e4c262818f0d661d320bcc0210c7e05e20c7c18f0f361e4c2628810831f1b0426284010f5206dc16281f50e9a00841ce86ed0dba578422f818f0eba1a2c1a886f10cfe16e23aec021073a1bb436e95e12019063e83e86c10f361b9437686410c861e4c2ab85610c362accc139299031e1d742d8816c836f1b9431f86dd0c8257a40db8773209107d6262802119e2360c6868c9d19a235340d08cf903e91d36a1784c58d821e6c3c981170f1e1e7c36f95db101a1d3437786dd042e00841ce863f09891e7e3c786c1101a1d34010839d0dca1bb431f86dd0c821914321876d0f4601ac3cf98270f4a292452593ab22d65934b4495e12bce117c5d28d828f4b00846b08d0c8f471b0440686e50dba1db43a6811700420e743cd863f0c82190c3c985570abe186c55998270756272c6cf894122d64a64544938f14311e3e360878f0c4e01ac1fe86c28f3f20343a687a28f1f1e3c32086430d8201acc13880d0dca1b743b6874d00420e7431f879f129e1b3c9d5938f14911e8e010839d0c7e4e3c520479f8d82203437286dd0eda1e468b589c48f1f1b04372879b0dda1e9c2ab861b0f132acc1d585950ebb195c6cf4751953e293a3a6c021073a1e6c3d387a10c7e1e4c0da82b31b7517ce03f8021073a17cc6a78c528e871bbc36e94332d9d1bce27b84ff19291bc62c08021073a1bb436e95550b721a2c18f94072b2517ce2f980208dcf00841ce8cdb1aa2313c43d8cc082bf086c010839d0dda1b7422f863f1aa233ec50389e702be2742370cd0d1a4e3492339d7a70ce51b6601083e307ca35da367c79b0f425a2416b92608d9752aca5646c1a48e1e6c3c9881328a6007a35ec06b0ac91ace0b088108d574e4c40846a9840a5a8a34cd52114051a16b66868b2d4d19fe37686450c8604acae2467b8566085a33ad18f22d519ce67280f719410e7e3d4863f0c8a0e7c0394671843629a2331c1130dca1b74b2381410ee645fa32cc0a50536214a262d38f230629ba1cac1052d8a00841ce86ed0dde1b74136826500ee131422f85bb072a19640408050898b13148a683951eb119662f5951a8cab4e3c5774653840a5a9a325c6750d710b8623682e08c2b1a742dc4487890e1cf424095bd0ee5162e71382131cb640540ba43c187820ba2027c04f0b1604ba0e9c00f001a074c9184601889e50da2f9c3db07ca35aa2e4cf2907d23cba024c049009516f62fa95c10bf116a6b8784151f1a04d22cdcfeb07a1161e3ea93ad0ff9054e0a981928aff1cfc0998f328af30c741a845638fca155c925455d8fca1f144b7806b1025143e7e1946925420374017850e8ab753b4a9084a121da5202265c5dd099624f2294c5291df5154e3f295af0a7d14a677b8dff1de6398c73945258dc63ffa28fd1190a7d0e4622283908a33029c56745178fca140a287c4e50a7614f43f78f888a171e3c3ca853c82af11bc961415382a6055a281c0dd01b64a849b744ef87d2154a14dc0a505364d6a274c10d2a091366285850e89972224a95448d891a5cf2260c7df11f903d61b280f52fa90b861ee82e089770edcb7344b98e1e410a034c73d29da43cc03444af8abe431a255d1d911bd12a639486892d31129674a849927ed1186263871308c11286132873f2fd508fe3ee85d3047d125e393845889275344739448d926a26ac53343a98fba0d84bd983a913490e863e283a080a74e7c3ac805308065fa2245c6ad16e111fe48d8d6e88f318ec7df4463838e0d9497644598fba174c8be444180761102229c2d32151111e6188c32878f0f1c35496e683131f8c355818888871ec43fc444183aa204a21fc3a50e7e1c54132942b0ee61a0424c9672886b1f54b9a44218fce491c2449172883b3eec1af96e31045105e1eb8ef68823046c195422786be089a1ffc8e1135a5cd21e4c79f10250f06b2682ee875f127453943a989be08d21d0c16923fd0e4e344902486fb1f8c3e3939c86db1a043ff41d783ae5e8211ac7c304690dae39f82652c610d661b0944b10a10a161aa8357050a059416243539a623c7a0c4c1892a050d3e14493ee867b1b84374876c844b03c411296b6863f) (ReplayFast.packedGroup 6 0xe74376863f0dba190cb4190832852422c2fe405fb07a298202dc4fb192d00be6478542800f0354039805b000e00bc00d863f0c8207dc6d1402f80364e340b0947f137d001e0af8007015235f402d92dd2375001e00386dd0f2621040af82150036020402d96c9005e02b402f90cb00365b2402f863f0c8a4aac00d8a1728ee2bfc1ca91ba815b00bc10a80e702b2057c00d808100b65b240039485015a043ca42821b003600841ce863f142e05e432a40adad4e07d2040c0070dba1e4c420821502be001c01787a9010202b416195e927ca07d2056c15f000e016c10a808101ce00bc86786cb0b82555421486cf1a4a063c86581df19e217cc0ce8da28103016c342400780b605140af805b003600bc00384c5042a5b24889805f803600841ce863f28ee4e3c526400780b600bc10a8007056e06ac3cd86e510b216042fc84b70b71001e003868b02be085432980e72226016c01786ef0f521904322805f058a0d441988d2b0102006c3cd87a12e0e483495492608103006c010864128ee295464e84fb2575017e02d815f005e0854329800703561a2c056879b0dca1bbc3d481b902121b3cb3a8c7f066209341a884810526017c08b8ee080bf1b2c2fc856f193a33440408c60800f057c10a865300b600bc003955500420e7437787a906b649ac6d481091b29001e02d9555005e057c889805b0356099482882150ca646d413581df01ce056410c8eb301de042c08b80071a2a017c6bf886c84331b2c2e084290be633c210ac01b005e1aaa0bcc63f0c8a4aac13291e503be006c84282930d6500be0af801b25de00bc0b0938d00b6400c957415f81aa01ce039801b0dca1b743b7947281ab016c0a24081807252ea039c01b0c8218fc9a386b880b7016c06a81610c4e02b4039862b0102057c266978b2709057e36e87931082006c010863f0c8219146788d8d1ab2368c03f83e50202427c0af8447290a34ac1a183450dc1020603980d50036020206ac05b00e618ac0bc862b01aa0854b5e942e842b0ad4a1740d582f2527400680d5285d01ce02d8627003d016e372807300361b7402d938d170906ae00d947280b71b9403986dd1e66016a0afc3731abd04260dc879b0f4e1ea43d0879305a64aa48934081898a4e12039c073003e5af41bf405b8036016a039c79b0f4e190432180730c3e0424040810702be06ac83d96f3071214e48e183d083575b1408386ed0dde4d7c028408180e6057cb0e810902be020437787a9065e09dc1778081803602041cf415f82120c7c039861f0dda1e9c2df984f0cfe057c13b87a91e0e4f940548fdf0585057e3d4835706aa057c05491131fbe0b120afc6ef0dba19ec19f410980e6451c00f4073843208540398c8f0c6e0c7c35485bf0bc2177c08490cb058e06ac0af41098f52190c32083d703be4f94161810901da00348468da718fa360c630860b1ae50bbe783821b290a46ea10cc215063e18dc3318673042a01cc2ff86ef0f520cbc37382ef043246ec37787a9065e17fc37394850ce1086600d86e50dde18fc36e86410ee6086435c867485df1ea410a8637063e1e6c3d387a10f26449c35485bf2d1217848ca82ee842b007c64782148d6733c46c68d0d1a4a01fc0808d2684ef29a46ac4215803e50a403982152376006c37286dd170a01cc00f9429042a02940879453052618fc32292ab0ce6001c37786d90036190435c96a303be413437042158dde1ea4197801b0dca18fc36e86410ee60cfc35c948522d6085452982771aad1aae37286dd17091aa600d80210dca18fc36e86410ee61ae45298d8b09f6326a33ad16b04ed020626291ba80e718dc039831f0102198e2c085be8103006c039801f073e131431b80812375165600d80210c7e2ad41d28af081031bb437796c500a2027c8979821010113160dc92c4873f0cfc15ac2b50e8501ce039939306ff323c8dd833f80361b9431f86dd0c821dcc35c916b28ee2bfa039c63700361e6c372863f0dba19041bf80732bc20adc3b988590d72272c8b585c3067d01ce37287a9098a444c10280a5073e4fac4a78072873f4b9c1cf44c580361b9431f86dd0c821dcc35c879086ff18dc2e1801b0dca18fc36e8641184216fc3b985e30d72272c8b5833f80362bfc31f864115ee2c043bb8aee836f0cfc45e41b1885a360a00dc01b0d8247040d884c506fe155c0db44c58362426c00d43ab89ee36320dbc6dd300a00841ce922300361b94311915f036d06c60d8911686ff051400d41b18f361e4c0d8881285431bcc01041b18cc6006a0afc0210c7e27ac1d289e68037057c00d90b882bf1bbc00d87a90d82057ca68832f290a1b743c98841101a00841ce863f1ab24e3c3a8418f843607d20afc2fb0dba1b040c781b9022e00841ce86ed02be06c4a039573244506c60c792e500361b0440681b12cc207d20d8c18f0f261b0408b879b0dbe063c00d92e504361b0440686e50dba1db40c792e5003606e40d841f5804218fc6ac8da318c22fe468641ab9ab232741508d0c82bf057c0c786c1022e4b9400d86dd03722034010839d0dda501c0fa845f27ca0ff46658ee1272e09bc67981aa83eb063c36e86c125ca006c0dc880d0dca113c3b681b1a022159c0d5c6dd0f262104010839d0c7e356464e8d0d271e2d7c1508b7682bf063c972801b0dba1e4c3608841022e))) (q (ReplayFast.packedGroup 6 0x28bc4fd8a2107520b1a122c39d03ea0b943f3924722225f0c12242e5af52063c162c9a9134a240c43282c5141e28846a28a5c858b0e249bb42c38bbe0c22126c00702be55042df82c3049a0b144e485bf0c6e17842e1821b05ca26da162c007049a057caa085bf073a284416282c314610b1653187b514ca165cba88d6e849b16fc0af95410b2e25a41268c7b0c6e16044e589c90c6e170c3f391112f8626dc16289b8846708cc1bf424d82be093431b43898dfa1c24505437f8f7648ba126d5410b7e25a42cb85e1138a491c1264373856a272a189c0070e7a1b8c37a8312867f001c161432b850258ba18fc011002e108c3644313890e1242184c7f327a90b0e9bc9776844f005c007842682bf057c10ac6370bc616fa0afc5bf044e057a0d6c2c3136e1eec8a9899b1332264c85189511efa271c3ea9743136226e4399901b035a2cd410a42c3936e3e7408d8229083e1eec272882922a6266c4cc90a312a2271c10a87d5058508561ae81f5042a270a161c00722a6264c7be97430e121eec83189dd2c4227544b98aa11e4a1c3c3e892a282bf16fc0af82c30c6d0bbe81689b885cb454c8e989b88587272c2cb85c30b02178416189c8858f491c4f842c385860b1c171d153136d0b1e4c98f7d14ce26e2161c9c711065f0c3dd89b9136e0b140fa9247058627a44fa8f430cc90b1639987bb080a491c144832b06ba0b0c51389e906863d0c2a842c38f762e3215ac9bb0ba626f2119c70b0e12274210ac0070e5a139434e87f32eee0a249ea853d0e621f441db80e90d021c3c337865f02f608cc17341a393022cea05fc0bf2519066e51e8a0f203e28ba04fc007013e068a0afc19b056a16fc2cb86370afa271400385df0bc620a41308fa70fa6057c52c821482bf178c2ef85e10586170cbbf815f134a1a24432818114ad0b0e5068a63145a287c1d78a54856b16fc2cb86370bc6177c2f0824d13890ac67208f3709f63cf2150c9b30686272213bcf1b08de380a0cdc5bf0c6e178c2ef85e1138a491c0cd424d937226cc4dd89c9139640b48098c908337066c2e18245937226cc4dd89c913961ccc3e183430625089e2ef863682bf1c9c2e185e102be212a10dc7d52b7108664dc902d137508565318a651462205450841bf8d02406c82f87dd14521a840df41b9837207d61b089b4837f2804517843d144d06e611589bb139227143ee87bb2c2906c600382e2835f001cbbb41ad939230ac4da41ab800e4f3a0c7d01b0fba26ea0afc9a510ca057c0c0c7bb2f1905e63cb83c882c3001c4a5810882bf057c507413b82762ae2084c109136d057e52e86ff135226944b088650ea6454c8dc4159874a052a09dcaf525222c12084c9c11392271481589b881eb1cd423140e78e6a03d206ac2e50ee902b62cc81be80431e7401040878ac61572040c08705610186136806080ff0cdc3954045808a0e42039c7952411018e2cc854e80bf0a0c437405b8fda318a017c10116f100b619c822680571e5466e402189da1a1a00fc3df092900762e884e280370f9c1df4007800e051400e4007803600740038021073a488c316805a803700b400e80210dca1b7400f862d00361db40d88072803f001c61c8007005a007437690ef01860a8200dc01b0c8218fc35c801d0c5a10040d6401d800e00841ce802b2446007c1fe801d0036528c0178681000e00841ce802b24464874053801f07fa017c00e801b0f361e9c37787a90f4218fc36e8793241a15b408b810b00c6211c1618a471b76422c8dd951280c7007c003802b003a017c017895f0036001c1398021073a488c340921d014e1b9437687a721161634acf80630bd65784bc98e34805f001c010839d0056488c00f83fd00be007400d94a300360084906802f09fe326a015c01d00be01fc4df85a5005501fe02f801f003a001c00d82732a1648340178cef00fe3604bf98fa118722c2a03fc60f137d017e0038ce700fe007c00e801b00420e74139950b241a142402f803307fa488c00e801b0c7e001c906802f1b2e26fc6bc80210b2a28241d2849b085e286434c8c5a80bf0084003802f1b2e0f9c0778111022e042c64b8d49195e02cc0d49170805f006c908402b9412006c506401f800e007412289be803b001c61c802b003e00b401784c7003900be0038021073a1bb436e86410c86017c841859b0c421e6c00d80210f4e13fc64e8111005e57f202fc6210dda1e9c003858d00bd01ce00d80732ef9017e00d805e803b188400e40738036190431f813b179252e45e7402b81021b9436e876d005a001c010839d2446006c015805f80e65df2015c01f010200b40038021073a488c00d86ed211641e4015805f2606368c0d78a088103006c00f86e50c8218fc35c86dd271a1dca00ec0070dda1e9c00e4073803618fc320844717a616ac874405b80420eac016c0071b31007e00386330c72039c010879b0dca18fc03984c7003e179c9d290ef1b0e00b464797a5061100b6003805b0041007e003863900e6007c6478181099a12f42638633003618fc32085fd21165254987802d0d7e51dc2ca4073800e18cc31c80e70f361b9403985e7274a007c64780ac80e7007c647818100e6001c6cc90ef0102525484540ad800e006c31f86410d72294c6cc94c12dd50206003801b0c7e190435c8d9928ee017a039c0070042) (q (ReplayFast.packedGroup 6 0x272c4db85b10b6a0a6c0d689c5137a26bc4d986ff0e4e08fc12d87c313761fcc0b889c705621f5446a82f50b8627047cd86372e5e1a04182916c82e30a243f985b10b6a0a6c4d781ad13660d0412d88250f8a0b9c44a856306ba1a042f5963b2cc605c4b7f89c085cf096c3e2860f0fce56bc40782f10d0223ac1c1429b869a0a6a0d6c34b26b206b2158c7270dfe102440f903d12d61e043ea88bf1266259c5388b3503862a1a14dd3590e3e07449528fcb1d8200a40d99850835b3f246ad9288825704ac09a861d276606b409a861d0256165c8eb84990536272411589c3138a271c94187250dfa5f7a14dd161139227144da802d136106b609a861d16ae04ae09589c882c33f9482a415f954a2adc54887c115e504ae095813502c2131c30e85bf02be04ac09a8161098e16fc30e859713960a6c0d69541067d057e0af829fad0a0c7a14dc13502c2131c267812b0b7e133496b8e4701d22e220afc4e5097a13343f993d50a7a0f44074815e825704ac09a8161097a18744dd89cb1372271c2a485d71edd066e18e832308223802095d2470336058409a84c7097a1334267861d1c8e205c3b586a307aa04ac1aa90a88257165c24c87e72222205c34082b10d4656bc14f814d025658cc61d835d06660b9c14d89ba82571d7c3b28585025204ac321909307360c02173c9ff25222862158ca2314a228443dd83a5080a59ca14dd7b3135226948518865131a3dec524419b826a0c240b0c19b026a187424c85970536058422485af056228e451f8a3b0dfa1c9c0c0899b132625847be87592f8a507434086890d2228dc51a87ef2452140c1b442b18986132424c8a39147e1bf40c0899b12c25f1434081e79c8e205a0b0c29b026a18742cb83890b7e05849bb89931efa153c3f993d507e2079c26a983f139651bc4e38e010faa27141ae901c83cf04d430e829b0b7e058427287f327aa55042a7850f083e11f417e82a11c7d058614d85bf09ca04d424c859712d24b5c1f89541191e153c0f3983f06ea05841aa81f508a60ac20f3c29b0b7e4b5c09a861d01d2153c4b483f10fca139425f93d127b2079c7238179102e3bbc2bd910f05ce3dfc85443758712284452f8a23030240ac394899b14a225843e387530d0224a217ec35506b60ebc80a87d08537066c09a8597053616bc25a8a39144a28fc50a86fd0f76479c816429b826a12642cb89cb053627141c4937713263df44cc89511336258410d8727203a1d641ba828a853727141c484990fce06044cd89612f8a1a0440b880f05fa0bfc3e381e702110a2e4dd9653138d066e09a856f06120a6c53281350c3a165c52e872703360a2c22484b50992130c51085d5030a3d4c1bc8a60833715bc517819b2cca12d4510429b8ade04d414d8309898e16fa14dc56f026a18742cb83090516112425a84c90986272c14d856f0fca0b0c28194ef1ea50c262b781350b2e16fc25a86570c8a5ea430a89710611191652f899514451856b9b8a12800f001c30a41d3800e074a321c0071ee9190600386588a33001c28c45a9800e16a2274c00709d11086003842085bf001c16f41f9800e07e231fc0071e1107f600381fc84c3001c130460f800e2562148c0070521182e00395248bf3001cb3445f3800e2b42033c00700cd17ae00388188bc3001c85245c1800e2e4a156c0070559166e0038d088b2b001c6c4458d800e60e20d2c00703491576003930c8aa3001c45b450d800e14322a7c0070d39122600384888a5f001c4294327800e0c9a28bc00720b513fe0038f2489db001c58c44e3800e574a262c00720dd125600393368923001cb4f448d800e5882243c007299111fe00395c888c7001c6b14043800e010a223c0072a1d109e00395188847001c7fa4411800e1d8a1f2c00727990f5e00393668793001c9b643c1800e32121dfc00726e10eee0038802875f001c95142ed800e0bb21d5c0071ff10ea6003852e873f001c7f94395800e3fa21c8c0070ded0dfe00387ac86f30b0c28b436986f23a9a161c7e508810a2e2b785be82bf11a45b0413582be04d42d789bc826b27242cb813505160b0c31b85c31372436449a899d05cb08ac92842c38bd218da145c28b026b04d44e441858baa123209ac15f1396061431b84e10b2e170c16185c323961f6c1728713029a4fdc09a8aa114360ce41d190d885cb5cdc2e182e52f5207d4c07418582be272c0c28636853753bc270829a861328ac71d8a12830b13842cb85c31f16271c2e1882b030a1c4c9fb813523961f4c3ed9111143622e452441358b5e179409a41858b86165cb9b8997134a0b94bd4885106ba27140c28289248e1042172c5e513750b1659a89b08587272c14dcf8b138d04d600387130bfa0b0c20a95c90e7a43b409a93b50536505c64942c3800e1c4c2fe85a90e7a0a6c876428b82be16bc126c3692c760a241b487ed1eba260493190af216a0f041458192848f031429f42458e264fda10ac18113263df4c0b8aca82bf08540af42338776270a0afc15f0b7e5504161859702be16fc12682451396086c1ce86370b861784162824706d607d41ab8a6904663cc4517854914c1091ea638247145e29845108d6f12325eca123c9c7048e49e438489a708fe2802162d7a9058a212a163c84b211e1f7451442458b2e057c2df824d139618dc2e185e1048a) (ReplayFast.packedGroup 6 0x1e5c135826f2b2a5c8ca4d8cf484d75ebc263833d0282118405281b304d6334c7ef881684ef203c257881083675ebc26381410c7215842af8077067a1184389845b014a334c0d995ed07620044a07414184fe205c0a081130039050613f97af098e09dc1368141003909fe314805b2ffa131c17c85570b5e56c4389876d0e7e165c51789b114ca288451e84df06c63eda13bd7af0e261db439f82772b6204d213bcf1922c908de218887a845f0c3458a41bb80d61f841578fc9226e09c40dd9049045e08da133c267148d09a63a3966d0c326092133c5972b3108e62ab804a846f475c3a08ec6845b0074319421ba1ee182a10ac34d20520a6a005c1c506c21f5480d92ed134a102c20388d923e60c3c13e827f00150176136805d099e389c586420d8b020a443f087e50bed079e84787990b8646920dfd6c70581063e594818e837b147402541b99f763df419c85d530a5068619c822c832f269c85685cd0fba150448d87bf046d063e3938701066e071403f825b23e6352c1c18759070e06841f580ff08a1060693c978f134d05c608d88cc82db007431c4167956600720b1c711104a46cc81485b52fd61f2c1938d5482771f74099c5c50471039617a8586811b086c51887d914c50016046846d0009016e099801d032e016c07285570c362d5c09d89cb0aae186c5ab872713620dcc4de8363301d04ee5ab816c81cb016c0cb8133003a155c2cb80e5009605c40b140e58266271202dc1970fce04cc00e85610abe155c30d882d0b5e016c072880d10160bec0d5858323b213acb198c3b05a20d6cac58ced0cfa47744e240e596ae1f9c41484890a8a03944e2813b136228c450889f3233a32945288681062d04ee2cb85450fce27144168727136206041b189991326246c7be81bf203620443c187790fba1f1c51397011401039614487e700762dc41b58b430c160c6c0b3405b826600742d781970aae186c2cb805b05f604ec2cb836f01ca2c0c0b1c9e3005a27f2072c82d06aa53141158f1e80b71f9c2b08829091216bc2ab861b105a165c0b1805b01ca04ee912804b06ba277c1c489f9194627ba072c82d06aa0dbc072835280b71f9c01d828116e204ec210860b037a0dbc14291d700b5058e414884906de04ec0b194c5031d058e416835510920dbc0b182691e3d065e3f38133003a15842ab819703ce0d9c2b3927b24da06e41ba41e79302272c4c0859702e305b40fa837302e208520cbc133003a15842ab81e7032e26044e541e786ce008493d81ab24da06e6405834e832f20b40dc418f8e4e1eecbc689931efa063a0b6ca5f14565cdc51c4133803a158409986a316e2155c30d819727ee1dd4234855f12ba2f8c38a816d24ce1be43dd8597077a20dc4c98f7d0432272a0cbc6270327133c26681e682db04cc87187390d464fac638882d003a16fc30d86270aae4fdc3ba871506e22e2c14f952282771f9c01d860b26fd04ce3f3801d0c36584c2b0855f0aae189c0a6882d084604cc2df84290e262e442bf820d0cae018403b8fa302760a240c986ad0972237c5b886eb24ee05b41974193905a584c03b813b0e9e0dac0b69139077a4d6475d8e071e5638f47498f27011a03e41708195032e064c768413b86de0d5c53494c71e3901860a687e708461dd429298310d6e201c40693750c16099c1b7828906d606ac93b8d37065e01841ad4133803a15840a687e70abe155c313861b0b5e04ec099827705120c941cd84ab11050e6e2cb9613029a1f9c211836b00ee0ef44e580830f7620dc4c98f7d04310dae14487e700760bec666860b05d50c9663d839b239d09de2b0855f00ee598409996130aae20b41b7829f06ae29a4b45982718f63e8ca638f1d1ba209dc4ff413b829a1f9c2119613105a165c3ba98310d021adc403880d0c160dac133836f06ba0c941448c3b05d60ccc666835b0f7658c4391813b117e4a6a1b5c775101a0dac1b3834e86d70dac416835721510eee59b8b6b179a4434589439b87a6577c18f437989be248a1bad27705210c96192858307750da6ad58a330ba62aea173c2e72c250cfe384870317710c26246911b21750c1601d87f686030d948d4878120390b9e2e1866a809b09ec02642b192d624d44d59842849b1f94891846282e31c9cc07412b8e5a116200ec12b0b6226f409585b5136e05c4095824d05624ec42da859713760b9c4e387ed111a1f642a48c811372270400e960d04650b9e3e287e12c2660bc53a89c0856316d44db89c5136a1bfc3f6888d130226e44d88729093a095c15889b3066a5bf420e89c712da1f143ab880e85631bfcbaf89af066e10744b6981a849b04ac0b885b1049905c609585b1137a04ac0b882e70b6a16c4180975f139626dc4da81f513660ac44b582a7126a271c4d586d30c9a270a180c71105fa272c4db89b50562310217ec333249e1a92173c12b02e216d42d8859713960ac44de828b85364fd44db89b3135e25ac4998931126a21c44a889ab0d2e27047e789c705ea0614847828b13725d044e142b18b862d54a7741e58f9606b693d903b277619720b8c171139607d409585b50b6220944e289bd136e26d4270849708121bfc59489bb135e1c7cbaf89b3054e09ec3e18335138e1e3407a87c50ac61f6c4d889c305fe46b47c981910e8a051c59181e50bc25c2a0b8c12b0b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x3dfc2c58ab7077a020c41b899b1196428c0288799077501465988b1116d244345e3402b801e0114555800f008a402c35a83b50d461f942ab814d005601443e2871118be158c00e848712f23f7ca2b861f2192027405290ff0a662a9c2ea81f880a3003c0228ab7008a16fc0a585c30aae0504007900b140e22e44ff402b808a4ec455c800f808a402c35a83b50d464ec42ab814d001e1f143888c5f0ac600744bc8fdf28ae187c864809d014a43fc299802b1592056457a402b808a4ec435186b5026a02440078c5f0b2e155c00e87c50e22515c2b189790a4a43240a6861f0ee61cfc05284dd0f5643fc169819f00560cc4a62402b826253bc145400f826a1a8c35a86b720161f942ab8045029a16fc0a0800f00a2016c31c805d0ece1d8405481d72c8e0e4401581070a3d01762df86b5076a1adc351852500ba028c5b1405d8fca00cc2208fdf020e0d6c2a9871507a2004400b80652209016e02285bf00a2155c0a086b50d6e402c3f2814d099e1dac3b2875f088217e41ad81d1072a085c113817480a31ad43f2855706aa0d5c01d82c30e2a204c01384cf04da0acc31c85251fa2085a007c135008a16fc2ab814121de402c35a83b50d461adc3f285090bfe017400780510c725d8402d80a919fa25e4b23802b0f2e041c29f828f07a1016e292805b01465da45348f231ba63ca202dc5250d6a1adc3fa803308823f7c03280ef18f25da466193a314d2385479785c91255014609a805d0aae01142df814b0b86050487780910d6a1a0480593b10fca12642678441139607d4150815502bd003e006800f026201142df900b0d6a0ed435b87e50aae053402884cf0ed61d943af84410bf205d406d821314d205f2028c55702821a8c35a801107a218e4028811300b5014635a86b726ea53acb23809d039a1494028405d826a01142df900b0d6a0ed435b855701d218e4060805d020e53ac5b140c18aae4d640a086b50d461f9489181430231017609a80450b7e155c07486390296170c0a090ef0122402c35a86b70d464ec43f2801107a214fc68e855309ba1eac0158cfd227e0ca4916809d00ba24d41ae8dc91356159c16880c11362193470289ed06822752074d359008a16fc2ab81410d6a1a8c3f2814d099e1d943af844101d200440ee84e307a20cbc19687ab02f20b4c29f414b8aae050435a86b70d463d143198b1b21fd03a62ab80450b7e050435a86a30fca448c0a18119008a16fc07441198aae1ad435b87e50c7204640548cfd03ae4a7a0a1d03b025e0f4412341198a4a587a074c1430aae050435a86b70d46133c5b0862501d2391c08c41438d6a1adc3f285571e8a18cc58d92b2828312f4bde4135808a402c35a86b70d46155c4b485df25ae13947c480c5013e0f4400880172c5204b42d8801d049a2c6c083959b2ef205d40d596471e420a24404852506064b847bf9769243d027e96b84bd1b22473c083809d26e90246022900b0d6a0ed435193b1029a024409a85c30bca050430f8c5f221228fc3408143013e2f9c21e8bea8287307421e8c16813f2b5c38287db0c7a1ccc20286810f7e41541d2894d2ce63df448989630c9a1e6433681c106ba11b40bd8e0f252a41cc3b3809e8283155c0b681350bca170c04886b50d461a0480593b10aae01140a68499099e187462f91090282050c2a983b72232190c0e0814b183e308c60d8bed0e5e1c2423c414b82962f9c0b08be8829710143998473120e42ac4ad840d0f32305a0a1c3b51fde5cfa08cc553023259641e84141826a187435b8b610aae1ad4048804520160ed4082973e826b1ad435b8557008a04d43e2850b045a2c6cc264135808a402c35a83b50d6e1a8c3f28557029a204c79a80a509ce04d475f8cfd005616fc04e90c907a22af40a583a515ad04d62ab822c814b1f942ab837f059e14f2048c59718be011487740618e26105439e90ed008618fca07405b820e56bc4ba404580c201140a086ad0d02131c12287132b62053404881350a8a155c2d48d5500b629945178a2106f2295a048c061008a1f9c0a086b50d6e1ab42638245029a02942d7861f0c522e4492384e9028600cc723802b020e0b340bc853d0122329c00b95530365024626397eb01221cfcaa98017246d050e3f3814d014a18a4923861f172216bc030804502821ab426382450e2656c405485250122401469b94db0a72085c32b835b03c626ba052c04502821ad435684c70e2605da030c04502821ad435684c70e2656c4b098061026a187c0bb40618e7601143f381410d5a2acc6aa4045828256c426380450d6e050c09a88070aae0294bf587e70d5a0534aa580612cbe34dc13083e502d242a2030c1412b62131c02286b7028604d42ab8027014a5fac39d873f048a16bc0304135826a18e20a1d5b121fa334c09a40458fce050435a86b70d5a131c12295b1029a028c0a180452fd643b40e6873b19a600ac0198e47088213a4083817905d20b3491b8153002e3034643955312ea613c0d941f9829637c427d8e1a836717f432b8f528287028c0a684a1075501163f381410d6a1adc67e81410ec2028c3f386b50d6e131c12295b1029a1e5c01d88071012050c5b7803304de1904083863f03f2329c20c804526b2088c0be4141898e0cf40a084612b625ebc0d98b7102861f9c05287130eda1cfc37582f904ee) (ReplayFast.packedGroup 6 0x548a055c0a7010a3bcca0b91a32c3a38cc77f84f91dfa188c7808dff006a3bec23785ff1242228447185d90b422722053d61d1c66021477980351df617fc30f86291e023bf428883e9014e37fc04c8a4312423bdc44e954111f610a430240a79e0258747198efb1a8202741eb87692b3637343a5846712fe029c21496552b1d029e1f48511016603c496c84ac810b0e74b0e97ff0c523b92033d7791b9900d6055862d1dfa18ac77f84f92b4e38ca001ce8d000600d431080671dfa3bcc042810480cf000c77f862109ee3bf2001ce8d0c6618d40288002806b3a3409a8e8d1df6025c2ff94d6800739cc05c8e8d1dfe188478085710006373474c803916a5000e77f8e730c423c042b88e8d000600d4a0297ad096a2b6c0258656806b17fc7468e7329ae3a3404495211bfd000e05386211e0203cc2ff8d410a1215645a78cb925b64bdc089889f113222846ff80350006230c45288e3024a17642ed846706c25754774821f047608f41208ecd05da019c0bf80c728b23b720a1c97f007210c4979805681b33bfc2848efd09ee3bcc6478e5901b23c04319862f0a765874aeb8e731b9a15c401c87cc81b3323c72c8efd1dfe14242f280851df618e41f480d92c3a3bdc73980b9197a226444e8b97000a37fcbb092f1006a37344bf953881b33bfc27c8e331a8204345b785350076111a042c5e50bbe14243128e8d1dfe03646e68085028313e471940d98c4a3a3408085ff1dfe023c06c813f1ce622b4af58b971bfe561c21496d723465c32042c5ff1a8201449788e731bfe02245a780851cb104161fb8eff028237342258051020a3bdc2898aa90b56167c8ec95d92e1a164c8d18c028283036409ac0511ce5036677f81010c1a023c09f84f71de622ac44b84f91c66036472c80b9169e4c7c2848ef7020b11ec8db40d99a82021605e81052a3614c429b826101b100be77f860d137d00060808dcd011e04fc4578bff13c23bdc4558b9f07de0e3c0008509236e533c233864e800304046e6808f027e22bc5ff89e11dee22b45cb88ab112e00bc69c8cbd07da10a40008f030632322c02a40759f7222aa028c0511366046477f808521860ff403a8117026a3734020964b014e559c8fc80332a5e27040da837a826b3bfc04290c30c063c04af58dff023253f472c805100ea350409a887d1122034c71994ff09120b5415e41358b4a561a042c075023201446a089b3007604d40428e330aa2109a042c07500a2046409a82d31cb202444d98eff01a6223c4568bcb010a3bea09ac9b3057a53fc719813529e2552472c408581f204641fe8075022e014409a94f11cb2034c44788ad027e021408981d50ad104d601d8d410a12463472c85210a5a0a041bf41198232396477f8efd0c1a04040288075027226fc31986392bd637fc044813f115a22c45cb888f01a638cc08794ff12ae3ad4a6c8f032a5e029c6e68c8b2c81046677f8efd0c1a014403a81391a8226cc01d89bf0b3618ca089c09701123bec7708dfe80a30a4c03a811300a2396408c94f112ee14ac16b86692be6270a08cc0751fc638cc77f84f91df9014603a8fe31c66525c71980f900ea3bfc44b88ab17963b9427c8efb1dfa045c08c8f0100a23a646ff8dcd008e559a08cc3fd0c4215b42b2806b0579044e03a82931fc638cc07c8eff02323c04089889711562f2c27c8efb1dfa0ff431081170ada26fc2b2880b0b4e01ac42189c882270a4c03a82d31cb23f8c089411980ea3f8c77f860300ea0b4c72c8e3301f23504a4b88971dca22ac09f80511d3202146ff8dcd2a42115c8cb4113a92e38ca03ac11300ea3b7409c829321520bd42bc8f7f18ca271a089c07506ba046c77f813921520c744d991fb136a044c4e5854f13761f7408c89a5109e407410c85c30c062714be089be8233236443291f3132226bcbaf89c8822700ec18e968523f609a4b5589b9078226042c491851e02475c6ff8471082d03a66478e5881b7045c30d880d2c0d02fe2c080be818306741688ecc81530f5c6e640a5812e023c0448efb1b9a46846ff409f890218741fb81a48123350408080ff01e603e477e8edd1cb238cc041c0bd2a360b641678d5d0a420dfa032cd41014e112c297405da952446c246928a80b75274b53943f0c021c540e940518c062fd2015c71109fd005e01d9235245a0d740b840118022005c0158a92802f004400b802b85ce00acb0985c3191a01140aa90e116b500aeb09873b0fc2444431084b8802f011455c80110b42003c00b834318d641641b4899b13322c74438891b15ea4a0414c8504802f00441a185a1001e31ac82c836913322c7448d87bb103a2bd4569863b074a13648f740118f76003c0228a3f0fc231fc646835d21c2537c0088aa916e62f645c78709080a60bc13d8ca3180206dc5a2843f162d00460088b5d16da2d9419c870920b2264c4c0841d164100461ae83431302004482c899b1332264c4818fbb15361c2426f87bb103a09ec65188a92d22068c5838b4d305e1c542528a8080232dfc597982f067e328a007c557001e205c00b81130022591c3ba40178aae05b4008c5570326003e80593b10fca155c02286810d461adc35a800f005625a42ef92d709ca027c1db8f8907a2052c0628011002e165c2d8801d2a8a5d84096810708c60f94b2382890f5e2024790923725c2)) (q (ReplayFast.packedGroup 6 0x546c01a404d802a000c72c8d410a5a14841bf803b1f8600d671980fb05a63b72002c04d1d1a00540018e592c3a38cc07e8efd0c5a53f478080350a5603ec76e82d30306007c29080930a1200142b794ee809b024400a40358006396400f96f300a23a3200ac01f006a3a3409a80851dfa00542ff80351d1a007c3108f0100ce02646ff8eff0ae2046c026409981120aac5fa4067803e3bfc0428efd002a18847808571023600d474680031cb217fc0268dff007a2fd423888ab1dee228c98980b10245013631080a116fa26f200ac01f006a3a340428efd1dfe000c72c85ff1df618d411b85271b9a0134233810b01da4bc400a95231bad013600f80351d1a3bfc77d8bcb11562e7c2ff82371b9a025c6a092c301a100d60428efd0c5a3bec3118f010006396401a852b1dee11ac1ee85210aaa007c77f85ff009a15c473980932b3637fc04c8067095a595c4878195172e555cac48dcc809b021477e80031cb200d42958509009a00147394093818a123c7cf809d2bea4192002c62d1df6188c7808ef708d60f740018e590216007c2ff85d9127624f447780052b06550c6ff8ef3013a459c958968a809b021477e862d1df6188c78080031cb200d42958ef708d60f742aa85090216007c77f811b279255fc55e893b1a3623bcac1804c806b021477e86230c5a00d2042c0031cb202146478e32810b007c03ec4f91dfd019e214843100cd0136aa183ad1de5007e026801f1dfa18a474680031cb2323c71980f90c4e3bec04b861b1e0217fc09f88ab116223dc47d807d0aaa14ac77b846b2b065604a868cf71de501f64dd804d803e3bf43148e8d000639646478e3301f2189c77d80970c363c042ff8509009a37fca78813f115a2e5c03e89bd06e61744025888d0fda41d450e407d8c4e3bec3148e8d0c360c7c66a85af2d1634ca026ce8d1e02000c72c810b232603e4067401f8a8a0074315861f003e142401acefb00063964b798f0127d2003406480351bfe11bc4dc97bf111a0dca01ac09d22ae01f4bdf8372803f000c72c8545003a18ac77d861f020e0134b0e96f3235600d46e6897f26be3c042ff8dff08de007a026c0031cb2151400e861f0c5602146478e731b9a3bec1f48f010006396408385450bfe38cc07e84fd2ffe13cc026935f1bfd013605a803908de1f3c040952b099610a42158433110e2214aa088ef1122229477b96b7024201341e140859ce6151400e862b1df60fa430f8f010bfe35041eb8dff013211bc01e881b00e2221c445889117fe245447184b10bba1bfc39380091c6603f432384ef2d6e1ed43ea869b05ee3e6a01ac0c52ef20104b3396f2803f54ac71980fd1e0211bc1f48545110e222c5ff8647122a13bc30284b12ffe10a434d93a907f63c0a004c0e900070024001801f1df6189c00e401f803e002400e8002803f007c6a083d71b9a00d40048e8d012e126407985ff027e22ac4568897172e0214a9d80571de610a4aa08ef701263c0431b8cff0925024e0048003017e186c73995f91df902160048003007239cca68801c806b0024746809701e617fc7198255027d007e00480030c363c04746809701e617fc6ff846f04b204fa004c0351df6021473980b90126187c3148f011dfa144465e8899113a2e5c4528889001238ccbff801f1b9a553c22a803f2a82371a00fc0b912fe00e4a528121231a077c19d830705260d447714009812618a477e861f1e0214440428e73017232f444e88890bfe00d477d810d001237344bf801f013a055c6ff401f87d203dc2888cbd112e4d440ca889d11f6249c051842f1de621fc8408ef71e0611ac347801e81470654a8684b31dee1a6c7ee8f028013024c3148efd0bfe021473980b90c3e3c0428880351df60fa46a0810d01ba00ec1e49357001a32f444e88f911f62264478889f1176249c3fa80a32a8a553cb5184291de647e40ef86052a3a37fc77b855b0c963c0c894800905723ad2049c0351df63504049809912fe02a2049c5ff006a021477f80f11dfa18bc0638e33014e13dc7798efb07d2043473980ab1dee036406b8aa90186373401c809300ae37fc43e8881013a2ffcaf7891511e60654259869b21023c0a061c10d01462dbcb5184452ebe030cb7540d7885210c406b8dcc815700d40428eff01e23bf431780c71c6613dc7798efb07de0e3c77e83e91ce617fc06c9541299e0f3c2148dff08ce206a053cefb1ce614242898ef7014e37344bf80390862015c43c8b9f01560412053c5131dee39ccab48dff022610a421680a68227144c77b850907d2206c23391b7020b13dc77940f1818e38cc0868eff010a39cc05c80351df6188c780857102863f446e640d187ae37fa063ceff010a39cc01a8efb09f23bf43118f01018e3bdc23585152afe4ad449040c79dfe021473980b9006a3bec27c8efd0c463c042b881431b9a028c08a80d11dca17fcab89541282e10a48d180c70a1224848c688990526229449c81250b5a0c1c75883551dc5031e1c783f928320f4c0c491b6815753348db8dff013255da053d5411de502160428ef3006a3504b0e8e33014e3bfc27c8efd0c460fe405583d70ed2566c3a5958f082a117468d40abac3a38cc0538eff09f23bf43118f01006a3bec6ff8099165a3bdc0428ef32c3a38cc0538eff09f23bf41fc8623006a0e3c05585091d42) (q (ReplayFast.packedGroup 6 0x26fc3048f010b02337c06680cb005e42a4018801b100a202c1bf40318006119cae58dd6805f002473995db1df6000c4df86091e02337c0668581056e029c00d8467094616f44e2401b801239ccaed8efb00023bf400189bf0c123c042c0903b05763bcc1f194fd1cb244aca688e33011226e400d85090a46049c77b401b8bee092c3a393030a2e564a006c89b292d002608d80011dfa02440018009001a045c0128e590172006c139856d2e5250f428483fd1de63bdc01880e31df60e34978889d08ce23e4a99401b801a009472c80b900023bf408b800900ba0244001880d1e0600d400d86c30a122d3c071889d11124a1475a81b5224237fc01e97db296e4b6c2b781e9005e3c0200dc009001a000477e880d1e060ff41fc816f07e63bec7798ef7000635044df83d7138a37fc6eb84a72ade006c443402580023bf46a080a50151003600480011dfa000c6a080251cb2042c054809900d659247e08565001a0a3406483bf07f21f9c7eb88df0099009676e800900ba000477e8091027200e41ec83fd07f210041f98efb1de63c0c77b81a9176a0e340128887215223d4ab7803f1bfd00e602e8edd001201f40008efd0122000c6a0850d1c6626fc1eb805b1bfe3bec041954915162274179849f10e500260008efd000635046e680090222027472c80391dba013c2b680970ac9013e0008efd07b20ff42008efb17623c0a01ccd4100023bf4004809d1cb202e46e6809127263b8c02780e08013027c6e6811b00023bf40488e33016a02c472c800900720ff477d8d33257e21f201cc0011dfa045c00186c3012e15b2004c0b11cb238cc05a809f1b9a00e403e805d0236000477e80910272000c6a08edd06ee02ac77490a9010a34cca9b8efb085202f44578887114e048c2b78009027e07a42db950b258620f421284d31bfe1cf42f940099c6602d46e68039012201740588e59013e3bcc0429537017a229c0918887074a10a408d8d331df602ac03e859700023bf400180970aca2cac4418ae1159a00242e28f00817b02d495f4085810a21f2058ce33013e000477e81390006350408580a9014a3b7405580670ac902ae02e811b00023bf41fe840107e63bec7818ef71a66375443e40a980023bf40858003137e15b4b8383fd26550296402880b043614842ae409f9b9a01f408d80011dfa04e40018d4107f2027c72c810b2e521594290806b0a4e42a405881731f920ab204fc0011dfa0fe41ce807d0b2e024400180a5294609cc2b68e330a12045c94e809e814b02e40008efd07f20e7403e859700ba024400180970d86167476e8e3306ee027c07080b90072226444b8b97111e22944559537024604fc2e28224813f02e401c80e325ee463444c84e10f862e5c4528501294e048491c8916812f02e40008efd0122142403580e3009e3b8a03ec11b00023bf40018eff137e16642d285a7137a26dc4e48801130a09ca02ec11b00023bf40018d41012e023c04480a51df637346ff8f0107fa446c02e807c813b0444a8d80bd1f863fec2908260809f013c44c407d9dfe164423b405d889e0174a1f402f80023bf4001956f00e23bdc23395ca8013170c77f80011dfa000c6a08d3b09320ff43098015128e25146ff904511b200f40388d690242048c23390f506be3844300878b2faa07ac6e64001805e38cc03e8003137e0004739802f0156027405286111df6027c4e34001800600040048eff2bb602a2004c02f02810006004800100a100260048099827242a2000c00101323bea000c02f1c66002404e80030c2213ec15e8ef305a6000472c4099813a1604017854500060262017c003005e000c4df80090272184477d80bf28a642a205fc009027242a408782b901625234a4e40b18426487a027cb97114a013a055c00316e9013e047822e801300240018b75138d01361bd89c08013013c001804d0012151c4df404d8a8a000cbff804d01535b4c77d4009809e15140018d41272626fc4dd8c8f102e154c308860d07ea002477d404f813a15140018d411b9a023c0278e73007226fc308860d1df63bfc2a3809f272626ec64781790aa639641d487cd107648f204fc54500063504bff85470a9a1124aa0809f07ee5c3477b8dff075a0e2c054846709a24444c1787e50bf502a69b292c2809f046c04e85c30a8a000c6a08119137e029c2cb912b0b02184426e80cd040e0c8c4de8efb0aee013c340864312661d6c4e240a7841a20ecaaa40a3857e37fa04ecf010c0e026e00189be807f00fc04d95211fae10a41d38eb4810354ac040888703be22441a8829301a50266bff84490b71024e35e856c810b226c041c0f3259100c61fe83f907e614a2014c195005200c4001810310e63c0c1ef83db07ba3bf47798efb2e061abc26d406780d642a2032cbcb1dfd01360018d11289a1cf403240359e06000c1f583e707c23bec7798ef71a2251341c780d4804701ac361401589020692004c05b1dfd00160a28003802a000c77e80fd001238ca001c015000a3a3407f8edd0006396407c8e331a82020a002c01f1dfe001473986231e0215c43168efb002a008c07780031cb217fc01a804d0a124f242958ef708d6176455e893b1a3623bcac195432d163bca026c005003e3bfc7398f010ae2005407780031cb203b406493250b1e0ad456f4035802a000c72c82dd009a) (ReplayFast.packedGroup 6 0x21641ae80472ea65f4462f91a3007600cc4e089b3004a26bc1a886d52065010e02389bf004e271402489c1008626dc2dc975b2e3226ec7c289b8808701244e08597004e271439d88570b86011c38888270b6626f44108039137217d42079107126621c4026808712de01ac02186810d6a0bec4d99259135e0bfc03b8148809b18ec01389c50e76011c01989af0e0e3e549a1403988fe12dc0308039192501262cb8027138a1cec42b8047137e1c44413982f0f96271c02491512c1626f44e184e10fae5f5c49896f9137201842f885a88093011c01389c5305e271c5ba89bf0f96165c39d88570e22209c2dc960d2eb615f44e189bb04e60dfc31e87d709be363c5a04047804e271439d978702c626f44db87ed10ae32044e091a30c3e059a013c01f004e26fa019d267138e5d7c01289b3136a2dd44c089b12c2e539c12788db2f2625441b640278e9e009c02989ae804f00cc3a7975f13025c1401389b080671d3c02c8033037a2604ad789b105e2095c000827124e65d7c4da9619136500ce3e287e10bfe209c3a7837f04f200cc36d8749108226c4199804904ae011c00082f104e22e7493989b480671f8441387c506fe01341658858805b106c00fc01f111a26e200fc01f005a272200fc8490e9e017400f8b570e021bfc4d789b72ebe00ca02ed787137a21243a785c30bce012c4dd805d138e467c4e187e90e8242bc8e3835d11d224c44b59107136e165cbf19029004a00cc199834d20ae02ec1c1405daf0e26f4ad887e1072e1f144db801d0fee468c4e0401faf0e26f44c089b104ae1d3c3f691d716ae215c4e189b50db618f470888dd29ce26cc01d975f107e09c400f402d930226c412b87ed227626e4394874f105a1bf4000927d2c8e016c8eb8b57138626d41158393005a271c2cb82390c65016e2e185e31c1a26f202ac9bd00aa0d741b1963b136249ec59a8399117e165426b89b880ab166439388cd105e056c08d89a9126a49ec46588d12e7a26c4c0692ff12c9014e12d8e1d0001014639497c8809f171c87a404d8e9e1f841cb804710b208e40258049037642a2023c7e12495010e3f09274807f139441487e511bd00f64d889c1138a58b44e34039a82e0c4a01bc8dd13524b2a01ac7270e02096c0e294e3066e01fc4b68052806756c44e58027268500c64de81b9137100be7dd8307105a08ac42484ed137a07d40dc985320be26e41b98f93138500a64e092571365009e0b589c4804b271c17a89b28047010c03c401b8042183a00ac5192bc5003646581be80131f9c63b87110d5a444432d8023226d00163938361031e40da001c7f3212e06440a38745031a07641e5831125f603ac9374001800200147464001801239cc000859700a100060068efb001239cc0018eff000216040144001801a3bec00180271dfe000c7808001002a26fa000c02f00023bf406d8f03004a39640048e7329a238cc018801b1b9a023c04880030bee142429189211dee227408180c10579005601780251cb2000477e80091ce6534471980311dc6003477d801b1b9a024401984a70096142400a4033801a00bc77f80011dfa3c0406d87751e06009472c80091ce6534471980311dc634fc69d8adb09c248ec49880330a12148c8c68ef70cf20a8c14b8af70cce25f2019c00d0eea00bc0008efd022e000c2b282730bea0fcc1e3880515ee5dbc16886688063003477d80091ce6000477e80031a82026c86186091dfe3c04018858122560c842dd883b073e33aa017c00d1df6006c6e6808f00023bf4048813900063b740178eff00ca430c21888af155a2ed409b846515f20e7457490a906662d9c57087192dea291a018c00d1df600247398003056e00a2017cedd005e39640008efd001239cca688e33001a3bec00d8dcd011e024409c94972a92225c14e88ab1dc604fc3048e01056e3c02017c0011dfa0024739800d1df6000ca7e80299e02009e30489be801b002473980011dfa04e46a0802f001a3964a78810b235614841308027215238047bf883b0361009e00680251cb1003601480011dfa002473994d11c660ff400d8dcd011e024409c8003004e3b8c854811700ea04fc0068f01002a142428a85cb1dee4bfc05140158166038c8c6889906824baa006c0011dfa0ff400180091ce653447198029003637340478d41002a00346ff402780023bf41fe8003012600bc01480091ce626dc22680011dfa534471983fd0036373404781390006350401381171c0200346ff8047034a120c2e0807a8053000477e80091ce6534471983fd0036373404780910272000c6a08429006237fc02380a100f657ac10e911b015e12347808ef7006a3964059851528e2463444e8293005200cc08b90a903360d4201ac0091ce600c46ff80470006000477e8429015e028403d83fd018a042c0198187196604b2018c01b1b9a002473980011dfa04e400180311cb253f4a7880c502164c4c78085091dee11c4a95888711de24447799729004a019a018c01b1b9a00dc21480011dfa0024739802f29a238cc0478091000602cc018850901c6463444c889d172e222402a80710682119c771895500d6542a018c3fd0272159436181ff08ce42a4700831d0101003601b8057001a21f2017c0090269006e6a083d7001239cc0288dff001239cc0008efd0272000c6a095db1df6)))) (q (q (ReplayFast.packedGroup 6 0x272c002800d1365005e003871f000a26cc00889cb18be21144e3800d869a0a9c4da40078b6a16c44db89bd000e0854005c9b5000a26cc00889cb03ea0a9c4e386d3001e270c09589ba800f16c44de84e10b6a26dc204800513661f0c00889cb138a1bfc14d89b504f6001c19981f5047e0ac43c689bb29de1f6c4e180f50765001e00289b304f61bfc00889cb0e4e138420487c3103e0abc7e489c713821f54278863b2cba0c2c43b4005800a5d7c4d7400583be00ec00889cb000e00144db870d00161c449fa975305fa26d40fa85b1038a26f4ba28409029e26e407a89c3097a343c4d893b50d023e4c4e082b51a31002e0ef8005136e0a0400889cb138a096c59489b5069600340058d2d138d00361a58fc880171fd44e280111396270401e80472701001e4df81df0022272c0028281136e001c4e2872704b62ca4be389b512da0d2c7be98191376153c3f980171379001e38881df000a00cc4df803b0022272c0058333066e211c63b89b50b2e001c4e38d29137602344d885cd0a965d0c11891ec80171c440ef8005136e1c3414089bf0022272c00589b5069631cc6948c77000e26c4046974304a2070c4c789a905e20032005c1df000a26dc386801113960d840e297451372002c39a872d1362270c36987f11f26271c4dd85cd0301002e0e281df000a26dc386801113960d84ba289b90e7a0a4c9768409137a002c2a789c713761b4c62f87e70b9a3ebc1638597032e2702002c9af050200cc01d801113961c744bd89bf006a00144da81f50d9a1b143808707066e538c4e289c1122e261c00489c70faa018c80d89bd134a16cc20c8d2f11b202dcad04005937e00444e589af006600d40fa871d0852209400285b3083200b44e28d2f18be26e4ad085cf023607ea002c9bf136a071419b803b052600444e589bd033204c42cc84e1105e23340ad8037074626944d6811d023e219c48f8925119623444b0804f0aea236443481f113721b442098005061e27143c2827d0e7a04cc42f8861137621e444287f300ae4b0c1bf81f312ca05744d892cf0046448a01ac03b0022272c1a592e32e7626fc4de803506ba0d8c8c389b0806b00ec1498011139623340ad811b123e24941978bab027626ea019c03b006600e4199914b006600e41998043138a011438b8034808731dc021404786ba461a019c03b0e021c1c38689c5050227044db804713721ed40198c5f138d00e601c89c50f7e27042458042808f1cf425b80350f6a12e44e340398ef21df400889cb0e4e096c01c802d0b2e01142da85b3137a06643da87bf239a41dc4e389c1118e25b44d29037208a1a042ba95ed0dae5b1a022c011139626dc59493f31369010e3da89c68073096c00889cb0e4e1de4371871d0e2e26dc4e08b29136a0d2c7fe835d2036141c4d489ad0c921a5434988cb12c221a40f697c7070e0e0c04796d0806b1efc4e040338e2e1dfc3bd87790efa00444e5881f0b2e411c4de85b10b6626fc4db88751e16271c01f89ba805b00444e58c73136a00d459489b680330b8c00889cb105a00cc4df802d007227043dc90e523aa0ccc150822b135e20ac39081d1003226e420a847f0b2a3f9c4e289b10df6270a00cc2832806270438187b90022272c61785a102ba05944de93c320d604a44dd805f00321f7481685d70f3a26a44d38871215a19441ce84f720d20edc8074039807226bc1a292b6807300e4415802d0b2e00cc4df8011139620b40e8822113660a843de9327106227143628045098e11fc4e3802500860d741b189b104ca42ec9788676808700444e587d50f7a0394472838520360e0c0808095134e093c4a897130ff6270c346868f14b500e601989bf0022272c41689b503ea08ac0a89763135e00e44d987bd26fa4c9c13d89c50d8e01143ea89c6807320b41158011139607d44da802d006626fc90c86810f7606842d08831138a26f436686c5008a4f0c42689c7137602344c38f80805b20b441a91e3005a26bc4e0822105c900ce41685a7106a478c4d789c1005a088411592de805b20b44d982a12425009e34088c0803f095c00040118022271400f85c30059007e00889c50066012c4dd8027003e42844df401f8022007c4e240278022271401389c90dfa00e44df85e900b626e201cc011138a00cc02589bb004e27242ff85a70a8e24347b689b90bde16ea019c011138a007c4df80590b8645244dc8027139200444e286fd0f76179c2f68267229e26f2008c02713921eec39d801113765c5c8a493b120e226f452389b9137e170cb7c8935133a00cc4e38b75250622e491080ad138226bc1ce91f9054100ce9d889bf229226e439d9717137a5be449a899d004e2724c178edf1381004639d80271392212401989bf00721f845d39613305e01144de80110b86270418289b6807300cc4df873b004e27244e387ed111a4e9442b89b9137a170c20786b10466462a019c547004e27242d385ff0a121cec01989b3007209cc7b685bb0fda0f042be88568073151c01389c90b4e209cb09982f0b8627048f1919d133226744db90ad10ce1c4c01c8fb31372126426093f7138500ce01389c90a8e169c2ff85090e761eec41393fb1332267448d895110ce60b47c3839d138e220cb0989c10b8646747d989b709321c4c903877308b6190422f40278fda010c01389c50e76) (q (ReplayFast.packedGroup 6 0x13944df800f227a0422003c1d11056001400089c90032264c7be80111396001c4d897430fba22fc14489bb001208241028203065e3f2c7f389b929de173c9e189be801300444e580011392001c4d8801913263df41b18435138e5d0c45f81d11056002438a87390d460052004c01f1389001e41583d7000a00044e4801913263df44cd8961214600444e58289166a0d9c2b3927b138622fc85d820b040a01044e292cf0486490c37e817b13720864254903522461fcc4e388df1381001600089c90032264c7dd8f7d0022272c00289b50456614a002c001139200444e5801913263df400298551361001600089c90022272c00c89931efa423c00b40018022272c0028001137e001c4d8800b1372173c1b18949134e254400489c7004a1f5459f40098022001c4e58005136600044df89b1001626e42e78013136a006c00889cb000226fc00589b90b9e001c4d88363000a26cc00989b5119200244e3400b800e26c400289b30022272c005800d136a004e13d833501cd003600580111396001c4d88363001a271c00e811b254a26bc004c00513660d0400089bf0022272c00389b10e6a183c42889a9119644344e08717134a411400989bd12d6002402a89c4803b00344e380111396001c4d8800b000226fc1b188cd137a004c00dd273135d004e3e280111396001c4d88735000226fc42889a7215a26a4468800513660d041288b1f18d205ec17882890fce06bc17581db1375003600889cb000e26c439a800b00020d8c42889a712a200144d987d505ea2cfa005c001137e00444e581990b9a26ec1148f9d09ca270c08d800b0022272c4e187db000e26c400289b306c6417c4d389510fe6183cb9789c703ee607a005c01113961f6c00389b1000a26cc4da94c7038e0ffc8ac4007800226fc00289b30022272c00389b504f6002c4d7833b038a00342e185cf0332173414f89b913763e847ce85b30236004c4db831511ba21c434b89c10f961c5c32e400d801626bc00389b5000a26cc00889cb06c21e1c1a881a711c2271c4d68c770789002e00389b5000200144d988250022272c38f81cf003600344e283350746002c4de801d137211fc4b589b6803b001c4da8001137e00444e5871f039e006c00289b3066a0e8c00596f91379002e000871f039e006c4df8011139600344e28265000e26d400289b3066a07d401b90a31212240c438800b247e100c0ef821f03fa13b44dc89b70e66126c4a49103134e269403688b511b242ecbd88b5102f6064436689c3087210ec4c1839d00521a048b681f6803726fc00889cb0b9e0072006c01b0046165c0068007136a00444e581f5000a26cc3938851134a23645a886cd134e0cd401b896110e2002c91f81cf0052425c12489c30ad61f6c0158ae680531f9c3e28007136a00444e581f5000a26cc46c8b510d9a002c91f802915ce057401587790fb6270cad29323249a2702015c15d11a6001c4da800513660cd413d87c3046a13d415440298022272c00381f5001626d400289b3104a15acbd882db03220dfc4e184dd0fb608d2006c71f138e00344224023800226fc00889cb0e4e002c91f8403000a26cc00389b504f6087c41281f5066a0d6401b8851120624244b089a7134a234c46c8b510d9a008c4dc8495136e4724be39395086e2624953838128622702011c72710a226ac43384a308ea11ccbdb8051254e022ca6583df02020974907401b800226fc00889cb0e4e001c4da80051366209412781f5066a00dc4288961134a5f1c46c89b716a2125436680511371002e0058011139600044df874b1372173c39f89c50e3e165c00d8d21283e271c4e989c0803700444e58001137e1cfc4e2874513861f6c391874b1372173c42589a511b226a44b0890909461ba400289b3000e26d413d821f066607d45928b512c12046c36b81cb03920144ad0890b08e6097c4de94cb077204748ba400b8022272c00089bf0e7e27143a289c30fb61c8c3a589b9000e26d410f8005136607d42e7884b1356219c25186172f6e04044d288d913522584484827b066a2d4409e96090dae072c02897dd121611cc037825d1ad9001e00389af069a159a003c007138200444e581df000a26cc4128b3524f600a445f89c50e221cfc01584e3031604bc066860f138e07dc9c44007800226fc00889cb0f961c5c00389c706ce06ac59a927b003658ec4e188bf07320664396802b0b2a212c4e289b913521c0412d966a800f00144d9800105ea001c4e2800b005500760cc84911371002e00889cb137e062c4e789bc800f0bd400889cb0faa1edc393870104b6008a000c005136600444e58007135e00b42da85b10002271c00589c51192235415389b1138226d43e587170359002e3888011139600044e387d5000a26cc01685b1137a16d44db8597000e26bc00588c9136206144dc8d0f0d024e240f289c0800300b42d889bd0b6a26dc003801113960004369800f13860ad41084001935e00444e589c5047e096c4dd80010aae1aecb23801c805b001c4d78005005a317c8d183a1138a096c0148001166a09c2016c007000a468c4d789b3138200444e589c70faa23249c489b10d024c8c0fb40239f361a2400bcb351385001e00289b30022272c38f8007002e2714c0289c7001a211ca0f879713820a54153941d136a0d748f5400d8022) (ReplayFast.packedGroup 5 0x1c4e18001139200144d7870b0022272c4df8c0513724c8c8698f93004d002600089c9000a26bc38580111396002c4de8009001a26fc60289b9096e19ac4db400b800e270c00089c90022272c0058b3521a65bbc4da89c71e822702006c499000e270c00089c90032266c48480111396131c25e89b713721014399973908e5002e00889cb000e270c00589b90e6600144d7800113922cd410789b4801700444e58229097a26ec2e689be800f001400089c90032264c7be801113961f6c396901b211e07d42b3835b000e00242a789bb0432173425e89be801300440cc84bd29dd001e00080050022272c39689c90032264c7be87db203607d42b3835b007649ec84785c30e7e001ca77837320ca03341d740078002001400889cb0e5a272400c89931efa1f6c80d81f50ace0d6c415873f1336428c010818b0a9e0b7c27f8219138e1c3ca3d81e6800b00044e4801913263df400889cb000a270c3ed872d0012406a002c0051362002c4e28007136a00044e4801913263df44cd88710022272c0c893232dde1a044e088e7005e05746d6400b800a26c400389b50002272400c89931efa266c4b0801113961bf4393800920be406c4e187dd028e4c8c4dd83cd0d0226e40188753093a3f844db40098022272c00381f4800b001c4da80050002272400c89931f763df44cd8011139631b41b289b30012271437e83012e6a1e143ee8287137615cc2a789bc801300444e58001139200644c98f7d000e26d41b28435138e3eec63689b3200e27043818c74800f002c00381d1105600142e180110012271438a9769042e0d2400689b11e420d9c93d96f70e7e13fc18494ef06e658ec832848507321fcc0758542801b00044e489b30f7a0574199801913263df44cc88d30022272c1b19743086a1e143ee88bf138e0a944dd90e305e201ac1be82c880130a2400580050002272400c89931efa266c4b080111396003462e89b106c65d0cad984350fba1a044e389bb24ba0022006c00b000e07440028001139200644c98f7d133225444cd90a310e200444e589c3117e417cba1835d136247844d987bd001a270438d800f138e0094b5a400f851220ac3f387c711be003c010963a801f0cc400884c507321654a77400d8d0640d4473817b02ba098c10b400b8002272400c89931efa266c4b080111396093c00589c30fb61cb482f974306ba26c48f0962304ca0a8410089c50dfa1d541c986810d06271c35389c08017001416285c30002272400c89931efa00444e5821f06c65d0c21a87dd0512271c4dd8009078e427492e83cd24fa3f1c8f4848e8013170c0008011139626e4a7785cf007e))) (q (ReplayFast.packedGroup 4 0x1c9c00289af0e16266c4b0800b000626c2005c00913861fbc2e18001139200444e58007138a00144d7801913362584129967d0d0249744dc94ef0b9e41b49ea89bf0c6226da004c011139600044e48007138a00644c98f7d20be1c9c00289af133625841b181f5068a096c62a89b10ace0e4c340835b16e2271a003c001139200644c98f7d0022272c00389b10e6a00244e187db06c6406a004c007136200044e4801913263df400889cb00121a8cba589c6801300444e5800713621cd400289af0002272400c899b11a25ccc0bd8363163d001e00389c32646002400389c3000a26bc00089c90032264c7be899912a2266c438801113961a04351869f138e27043d887d524f249641ae832b136500260048007138600044e48019133621c400889cb001626e42e785d7137e26ec9e189b726461a0434f90551381002e0048007138608a44dd93230022272c3ee8001139200644cc89510d021a8c4e38549088500260048007138600044e48019133621c4008800b0b8653bc1b9922b2e8249744db89c10d024152005c9bd0002272400c89932062002c86c89b88017002c4de8009000e270c0028001001a26ec2f287ef2e824ffc2d180692c0209d44db400d8002272400c89931efa40c400889cb0fba45044db8415109e16340fa400b937a) (q (ReplayFast.packedGroup 3 0x244e187f1001a1a04001899b11960d1c46781ef138205743e388df00e61982005c00d0d02002a006c011139600044e480191336258400389c5000a31544d740038022272c00389c50e4e00044e48005135e00644cd89612c72000c00489c30002272400889cb000e271400289af001626c4b7089b30f7a233c4e0837d05e20d8c497400b80120782001c009138600044e480111396001c4e2801913263df44cc8951215a271c3ea941d000626ec17796950a92137cb298681001612ec28d400b85e20d7400489c30022037c991940b298d000e00889cb000e271400089c90032264c7be89c7283a0d74bbf80091386) (ReplayFast.packedGroup 2 0x22272c00089c90032264c7be8007138a002c4d88003138e0d8ca0e4003800600244e180011392006400889cb000e271400589b10fe200144d78737136a20ac24481c31336232c00689b322e62d0c199815d1a95003600089c9003200444e58007138a002c4d88005135e1cdc4da82891056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37187 : (runProg 6 (evenMask 217) (s37187,get4 s37187 0) p37187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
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
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h32 h64 h78 h79 h91 h96 h106 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z3973 u14 14) u15 15) u78 78) u79 79)
  have u66 := (R (R (R (R Z3974 u14 14) u15 15) u78 78) u79 79)
  have u3 := (R (R (R (R Z3975 u14 14) u15 15) u78 78) u79 79)
  have u67 := (R (R (R (R Z3976 u14 14) u15 15) u78 78) u79 79)
  have u42 := (R (R (R (R (R Z4741 u14 14) u15 15) u78 78) u79 79) u106 106)
  have good : Claims4 f s37187 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3078 u64 64),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1113,(R (R Z4840 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u68 Z1864 68),Z5790,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2456,(R (R Z6991 u64 64) u128 128),Z2456,Z2456⟩⟩,⟨⟨(R (R Z332 u67 67) u79 79),Z3380,(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4931 u15 15) u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2012,Z6102,Z2012,Z2012⟩,⟨Z2666,(R (R Z7397 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z564 4),Z3671,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1435,(R (R Z5052 u15 15) u79 79),Z1435,Z1435⟩,⟨(R u42 Z2157 42),Z6374,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u53 Z2757 53),(R (R Z7686 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z940 u3 3),Z3840,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u32 Z1623 32),Z5525,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2325,Z6666,Z2325,Z2325⟩,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u57 (R u53 Z3122 53) 57),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1130,(R (R Z4857 u14 14) u78 78),Z1130,Z1130⟩,⟨(R u117 Z1913 117),Z5833,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2485,(R (R Z7035 u64 64) u128 128),Z2485,Z2485⟩⟩,⟨⟨(R u68 Z367 68),Z3430,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1305,(R (R Z4974 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2036,Z6174,Z2036,Z2036⟩,⟨Z2694,Z7472,Z2694,Z2694⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3719,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1479,Z5200,Z1479,Z1479⟩,⟨Z2219,Z6438,Z2219,Z2219⟩,⟨(R u117 Z2789 117),Z7743,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z984 4),Z3880,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u42 Z1723 42),Z5586,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u42 Z2354 42),(R (R Z6708 u64 64) u128 128),(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z3206 u128 128),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1175,(R (R Z4883 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1954,Z5962,Z1954,Z1954⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7144 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3503,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,(R (R Z5007 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2066,Z6254,Z2066,Z2066⟩,⟨Z2717,Z7542,Z2717,Z2717⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z3757,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1511 32),Z5265,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2240,(R (R Z6492 u64 64) u128 128),Z2240,Z2240⟩,⟨(R u117 Z2843 117),(R (R Z7795 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z1023,(R (R (R (R Z4745 u14 14) u15 15) u78 78) u79 79),Z1023,Z1023⟩,⟨(R Z1789 u3 3),Z5689,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6805 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,(R u57 Z2955 57)⟩⟩,⟨⟨⟨Z270,Z3319,Z270,Z270⟩,⟨Z1209,(R (R Z4901 u14 14) u78 78),Z1209,Z1209⟩,⟨Z1974,(R (R Z6026 u64 64) u128 128),Z1974,Z1974⟩,⟨Z2610,(R (R Z7264 u64 64) u128 128),Z2610,Z2610⟩⟩,⟨⟨(R (R (R Z514 u3 3) u15 15) u27 27),Z3596,(R (R (R Z514 u3 3) u15 15) u27 27),(R (R (R Z514 u3 3) u15 15) u27 27)⟩,⟨(R u91 Z1384 91),(R (R Z5036 u15 15) u79 79),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6326,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u117 Z2740 117),Z7649,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z885 u2 2),Z3800,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u32 Z1557 32),Z5338,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2287,(R (R Z6600 u64 64) u128 128),Z2287,Z2287⟩,⟨Z2892,Z7834,Z2892,Z2892⟩⟩,⟨⟨Z1082,(R (R Z4781 u14 14) u78 78),Z1082,Z1082⟩,⟨(R u4 Z1828 4),Z5722,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2429,Z6870,Z2429,Z2429⟩,(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3093,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1118,(R (R Z4844 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u53 Z1879 53),Z5808,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2463,(R (R Z7000 u64 64) u128 128),Z2463,Z2463⟩⟩,⟨⟨(R u4 Z339 4),Z3386,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4935 u15 15) u79 79),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2021,Z6118,Z2021,Z2021⟩,⟨Z2671,Z7427,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z580 68),Z3684,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1450,Z5081,Z1450,Z1450⟩,⟨Z2189,Z6390,Z2189,Z2189⟩,⟨(R u53 Z2761 53),Z7703,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u91 Z952 91),Z3859,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5538,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2334,Z6678,Z2334,Z2334⟩,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R u121 (R u117 Z3148 117) 121),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1153,(R (R Z4871 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1924,Z5841,Z1924,Z1924⟩,⟨Z2493,(R (R Z7052 u64 64) u128 128),Z2493,Z2493⟩⟩,⟨⟨(R u68 Z377 68),Z3446,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1313,(R (R Z4993 u15 15) u79 79),Z1313,Z1313⟩,⟨Z2047,Z6206,Z2047,Z2047⟩,⟨Z2700,(R (R Z7485 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨Z644,Z3727,Z644,Z644⟩,⟨Z1495,Z5232,Z1495,Z1495⟩,⟨Z2223,Z6450,Z2223,Z2223⟩,⟨(R u53 Z2809 53),Z7755,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z990 4),Z3884,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1744,Z5659,Z1744,Z1744⟩,⟨Z2362,Z6719,Z2362,Z2362⟩,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3211,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1179,(R (R Z4889 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1961,Z5978,Z1961,Z1961⟩,⟨Z2575,(R (R Z7162 u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z428 65),Z3528,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1340,(R (R Z5011 u15 15) u79 79),Z1340,Z1340⟩,⟨Z2071,Z6274,Z2071,Z2071⟩,⟨(R u53 Z2723 53),(R (R Z7565 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z3762,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1531,Z5282,Z1531,Z1531⟩,⟨(R u42 Z2245 42),Z6518,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u117 Z2847 117),Z7805,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u53 Z1041 53),(R (R (R (R Z4749 u14 14) u15 15) u78 78) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1802,Z5694,Z1802,Z1802⟩,⟨Z2404,Z6825,Z2404,Z2404⟩,(R u121 Z2976 121)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z3339,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1218,(R (R Z4907 u15 15) u79 79),Z1218,Z1218⟩,⟨Z1981,Z6038,Z1981,Z1981⟩,⟨Z2623,(R (R Z7289 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨(R u91 Z529 91),Z3616,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1390 91),(R (R Z5040 u15 15) u79 79),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2125 121),Z6336,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2744 117),(R (R Z7659 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z901,Z3808,Z901,Z901⟩,⟨(R u91 Z1592 91),Z5358,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2292 u106 106),Z6630,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z2901,(R (R Z7841 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z1093,(R (R Z4790 u14 14) u78 78),Z1093,Z1093⟩,⟨(R u4 Z1836 4),Z5727,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2435,Z6878,Z2435,Z2435⟩,(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3100 u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1122,(R (R Z4848 u14 14) u78 78),Z1122,Z1122⟩,⟨(R u53 Z1887 53),Z5816,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2472,Z7013,Z2472,Z2472⟩⟩,⟨⟨(R u4 Z346 4),Z3415,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),(R (R Z4950 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2026,Z6142,Z2026,Z2026⟩,⟨Z2677,(R (R Z7443 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z587 68),Z3691,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1470,Z5133,Z1470,Z1470⟩,⟨Z2196,Z6406,Z2196,Z2196⟩,⟨(R u117 Z2781 117),Z7728,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u91 Z961 91),Z3868,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u65 Z1692 65),Z5555,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2345,(R (R Z6688 u64 64) u128 128),Z2345,Z2345⟩,(R u121 Z2931 121)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3180 u64 64),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1161,(R (R Z4875 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1939,Z5855,Z1939,Z1939⟩,⟨Z2502,(R (R Z7081 u64 64) u128 128),Z2502,Z2502⟩⟩,⟨⟨Z387,Z3472,Z387,Z387⟩,⟨Z1319,(R (R Z4997 u15 15) u79 79),Z1319,Z1319⟩,⟨Z2055,Z6222,Z2055,Z2055⟩,⟨Z2706,Z7508,Z2706,Z2706⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z3737,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1499,Z5253,Z1499,Z1499⟩,⟨Z2228,Z6470,Z2228,Z2228⟩,⟨(R u53 Z2819 53),(R (R Z7762 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R (R Z4734 u14 14) u15 15) u78 78) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1762 u66 66) u106 106),Z5672,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨Z2377,(R (R Z6747 u64 64) u128 128),Z2377,Z2377⟩,(R u57 Z2947 57)⟩⟩,⟨⟨⟨Z225,(R Z3235 u64 64),Z225,Z225⟩,⟨(R u32 Z1184 32),(R (R Z4893 u14 14) u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1966,Z5994,Z1966,Z1966⟩,⟨Z2585,(R (R Z7187 u64 64) u128 128),Z2585,Z2585⟩⟩,⟨⟨Z440,Z3540,Z440,Z440⟩,⟨(R u91 Z1372 91),(R (R Z5027 u15 15) u79 79),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2077,(R (R Z6290 u64 64) u128 128),Z2077,Z2077⟩,⟨(R u53 Z2728 53),Z7594,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z817 1),Z3778,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5300,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u42 Z2258 42),Z6538,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z2878,(R (R Z7814 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u117 Z1058 117),(R (R Z4756 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1814 u67 67),Z5699,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2412,Z6839,Z2412,Z2412⟩,(R Z2998 u106 106)⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),Z3353,(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨(R Z1230 u96 96),(R (R Z4918 u15 15) u79 79),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z1995,Z6054,Z1995,Z1995⟩,⟨Z2645,(R (R Z7306 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u4 Z548 4),Z3633,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1394,(R (R Z5044 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u42 Z2138 42),(R (R Z6346 u64 64) u128 128),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u117 Z2749 117),Z7665,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z911 u66 66),Z3828,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u32 Z1608 32),Z5370,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2299,Z6646,Z2299,Z2299⟩,⟨Z2908,(R (R Z7850 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z1100,(R (R Z4797 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u68 Z1851 68),Z5733,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2444,Z6898,Z2444,Z2444⟩,(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z3104 u128 128),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1126,(R (R Z4853 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u117 Z1905 117),Z5826,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2480 u64 64),(R (R Z7026 u64 64) u128 128),(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z3424,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1296,(R (R Z4970 u15 15) u79 79),Z1296,Z1296⟩,⟨Z2030,Z6158,Z2030,Z2030⟩,⟨Z2681,(R (R Z7460 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨Z595,Z3708,Z595,Z595⟩,⟨Z1474,Z5176,Z1474,Z1474⟩,⟨Z2212,Z6422,Z2212,Z2212⟩,⟨(R u117 Z2785 117),Z7733,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z976 4),Z3876,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1703 65),Z5566,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u42 Z2349 42),(R (R Z6698 u64 64) u128 128),(R u42 Z2349 42),(R u42 Z2349 42)⟩,(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z3184 u64 64),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1167,(R (R Z4879 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1947,Z5866,Z1947,Z1947⟩,⟨(R Z2506 u128 128),Z7132,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z3491,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1328,(R (R Z5001 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2060,Z6234,Z2060,Z2060⟩,⟨Z2713,Z7527,Z2713,Z2713⟩⟩,⟨⟨Z758,Z3743,Z758,Z758⟩,⟨(R u32 Z1504 32),Z5259,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2236,Z6486,Z2236,Z2236⟩,⟨(R u117 Z2833 117),Z7785,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z1013 68),(R (R (R (R Z4740 u14 14) u15 15) u78 78) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1777,Z5681,Z1777,Z1777⟩,⟨(R (R Z2396 u78 78) u106 106),Z6781,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R Z251 u2 2),(R Z3259 u128 128),(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1195,(R (R Z4897 u14 14) u78 78),Z1195,Z1195⟩,⟨Z1970,Z6010,Z1970,Z1970⟩,⟨Z2602,(R (R Z7237 u64 64) u128 128),Z2602,Z2602⟩⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z3591,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨(R u91 Z1377 91),(R (R Z5031 u15 15) u79 79),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2081,Z6302,Z2081,Z2081⟩,⟨(R u53 Z2736 53),Z7639,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z849 65),Z3786,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1551 u78 78),Z5312,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2275,(R (R Z6566 u64 64) u128 128),Z2275,Z2275⟩,⟨(R Z2883 u64 64),Z7824,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u117 Z1065 117),(R (R Z4767 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1818,Z5717,Z1818,Z1818⟩,⟨(R Z2423 u15 15),(R (R Z6855 u64 64) u128 128),(R Z2423 u15 15),(R Z2423 u15 15)⟩,(R u57 Z3002 57)⟩⟩,⟨⟨⟨Z323,Z3372,Z323,Z323⟩,⟨Z1235,(R (R Z4926 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2007,Z6086,Z2007,Z2007⟩,⟨Z2660,(R (R Z7382 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u4 Z557 4),Z3645,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1413 32),(R (R Z5048 u15 15) u79 79),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u42 Z2149 42),Z6358,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z2753,Z7674,Z2753,Z2753⟩⟩,⟨⟨(R Z916 u66 66),Z3833,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u32 Z1614 32),Z5410,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2319,Z6658,Z2319,Z2319⟩,(R u57 Z2914 57)⟩,⟨⟨Z1105,(R (R Z4822 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u68 Z1859 68),Z5745,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2451 u79 79),Z6940,(R Z2451 u79 79),(R Z2451 u79 79)⟩,(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3086,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1114,(R (R Z4841 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1871,Z5794,Z1871,Z1871⟩,⟨Z2458,Z6992,Z2458,Z2458⟩⟩,⟨⟨(R (R Z333 u67 67) u79 79),Z3382,(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,⟨(R u121 Z1268 121),(R (R Z4932 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2013,Z6106,Z2013,Z2013⟩,⟨Z2667,(R (R Z7410 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z566 4),Z3675,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1436,(R (R Z5053 u15 15) u79 79),Z1436,Z1436⟩,⟨(R u42 Z2159 42),Z6378,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u53 Z2758 53),(R (R Z7687 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z941 u3 3) u27 27),Z3841,(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5526,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2328,(R (R Z6670 u64 64) u128 128),Z2328,Z2328⟩,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u57 (R u53 Z3123 53) 57),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1135,(R (R Z4858 u14 14) u78 78),Z1135,Z1135⟩,⟨(R u117 Z1914 117),Z5837,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2487,(R (R Z7036 u64 64) u128 128),Z2487,Z2487⟩⟩,⟨⟨(R u68 Z371 68),Z3441,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1307,(R (R Z4975 u15 15) u79 79),Z1307,Z1307⟩,⟨Z2038,Z6178,Z2038,Z2038⟩,⟨Z2697,(R (R Z7473 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3721,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1481,Z5224,Z1481,Z1481⟩,⟨Z2220,Z6442,Z2220,Z2220⟩,⟨Z2806,Z7744,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z986 4),Z3881,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u42 Z1726 42),Z5656,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2356,(R (R Z6710 u64 64) u128 128),Z2356,Z2356⟩,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z3207 u128 128),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1176,(R (R Z4884 u14 14) u78 78),Z1176,Z1176⟩,⟨Z1955,Z5966,Z1955,Z1955⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7151 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3505,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,(R (R Z5008 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2067,Z6258,Z2067,Z2067⟩,⟨Z2718,(R (R Z7551 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z3758,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u32 Z1513 32),Z5266,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2241,Z6494,Z2241,Z2241⟩,⟨(R u117 Z2844 117),Z7797,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u53 Z1027 53),(R (R (R (R Z4746 u14 14) u15 15) u78 78) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1790 u3 3),Z5691,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2401,Z6821,Z2401,Z2401⟩,(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z3323,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1211,(R (R Z4902 u14 14) u78 78),Z1211,Z1211⟩,⟨Z1975,(R (R Z6028 u64 64) u128 128),Z1975,Z1975⟩,⟨Z2611,(R (R Z7271 u64 64) u128 128),Z2611,Z2611⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z3613,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u91 Z1386 91),(R (R Z5037 u15 15) u79 79),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u57 Z2095 57),Z6328,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2741 117),(R (R Z7651 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z887 u2 2),Z3801,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R u32 Z1562 32),Z5352,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2289 u106 106),Z6602,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z2895,(R (R Z7836 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z1087,(R (R Z4783 u14 14) u78 78),Z1087,Z1087⟩,⟨(R u4 Z1831 4),Z5723,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2430,Z6871,Z2430,Z2430⟩,(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3094,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1119,(R (R Z4845 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u53 Z1881 53),Z5809,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2465,Z7009,Z2465,Z2465⟩⟩,⟨⟨(R u4 Z340 4),Z3390,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4936 u15 15) u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2023,Z6122,Z2023,Z2023⟩,⟨Z2672,Z7428,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z581 68),Z3686,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1461,Z5086,Z1461,Z1461⟩,⟨Z2190,Z6394,Z2190,Z2190⟩,⟨(R u53 Z2762 53),(R (R Z7704 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u91 Z954 91),Z3860,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1659,Z5539,Z1659,Z1659⟩,⟨Z2336,Z6682,Z2336,Z2336⟩,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R u121 (R u117 Z3149 117) 121),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1157,(R (R Z4872 u14 14) u78 78),Z1157,Z1157⟩,⟨Z1928,Z5842,Z1928,Z1928⟩,⟨Z2495,(R (R Z7067 u64 64) u128 128),Z2495,Z2495⟩⟩,⟨⟨(R u68 Z378 68),Z3469,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1315,(R (R Z4994 u15 15) u79 79),Z1315,Z1315⟩,⟨Z2050,Z6210,Z2050,Z2050⟩,⟨Z2701,(R (R Z7487 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨Z645,Z3729,Z645,Z645⟩,⟨Z1496,Z5233,Z1496,Z1496⟩,⟨Z2224,Z6456,Z2224,Z2224⟩,⟨(R u53 Z2810 53),Z7756,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z999 68),Z3885,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1750,Z5660,Z1750,Z1750⟩,⟨(R u42 Z2365 42),Z6725,(R u42 Z2365 42),(R u42 Z2365 42)⟩,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z3232 u64 64),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1180,(R (R Z4890 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1963,Z5982,Z1963,Z1963⟩,⟨Z2576,(R (R Z7169 u64 64) u128 128),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z430 65),Z3531,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1368 91),(R (R Z5021 u15 15) u79 79),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2072,Z6278,Z2072,Z2072⟩,⟨(R u53 Z2724 53),(R (R Z7566 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z3763,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1533,Z5283,Z1533,Z1533⟩,⟨Z2248,Z6526,Z2248,Z2248⟩,⟨(R u117 Z2848 117),(R (R Z7807 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u53 Z1043 53),(R (R (R (R Z4750 u14 14) u15 15) u78 78) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1805,Z5695,Z1805,Z1805⟩,⟨Z2406,Z6826,Z2406,Z2406⟩,(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z3341,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1221,(R (R Z4909 u15 15) u79 79),Z1221,Z1221⟩,⟨Z1982,Z6042,Z1982,Z1982⟩,⟨Z2634,(R (R Z7291 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u91 Z535 91),Z3617,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1391 91),(R (R Z5041 u15 15) u79 79),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2126 121),Z6338,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2745 117),Z7660,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z903,Z3823,Z903,Z903⟩,⟨Z1594,Z5362,Z1594,Z1594⟩,⟨Z2293,Z6634,Z2293,Z2293⟩,⟨Z2904,(R (R Z7842 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z1096,(R (R Z4793 u14 14) u78 78),Z1096,Z1096⟩,⟨(R u4 Z1837 4),Z5730,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2438,(R (R Z6880 u64 64) u128 128),Z2438,Z2438⟩,(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3101 u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1123,(R (R Z4850 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u53 Z1888 53),Z5817,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2475 u64 64),(R (R Z7015 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z3417,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1288,(R (R Z4951 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2027,Z6146,Z2027,Z2027⟩,⟨Z2678,Z7450,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z589 68),Z3692,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1471,Z5137,Z1471,Z1471⟩,⟨Z2198,Z6410,Z2198,Z2198⟩,⟨(R u117 Z2782 117),(R (R Z7729 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z966 u67 67),Z3873,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u65 Z1694 65),Z5556,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2346,Z6690,Z2346,Z2346⟩,(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R Z3181 u64 64),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1163,(R (R Z4876 u14 14) u78 78),Z1163,Z1163⟩,⟨Z1940,Z5858,Z1940,Z1940⟩,⟨(R Z2503 u128 128),(R (R Z7117 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z3475,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1325,(R (R Z4998 u15 15) u79 79),Z1325,Z1325⟩,⟨Z2056,Z6226,Z2056,Z2056⟩,⟨Z2707,Z7509,Z2707,Z2707⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z3738,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1500,Z5254,Z1500,Z1500⟩,⟨Z2230,Z6474,Z2230,Z2230⟩,⟨(R u53 Z2820 53),(R (R Z7767 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z1008 68),(R (R (R (R Z4735 u14 14) u15 15) u78 78) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1763 u66 66) u106 106),Z5675,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨Z2382,(R (R Z6763 u64 64) u128 128),Z2382,Z2382⟩,(R u57 Z2948 57)⟩⟩,⟨⟨⟨Z228,Z3237,Z228,Z228⟩,⟨Z1186,(R (R Z4894 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1967,Z5998,Z1967,Z1967⟩,⟨Z2599,Z7191,Z2599,Z2599⟩⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z3566,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨(R u91 Z1373 91),(R (R Z5028 u15 15) u79 79),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2078,(R (R Z6292 u64 64) u128 128),Z2078,Z2078⟩,⟨(R u53 Z2729 53),(R (R Z7622 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z840 65),Z3780,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1548 u96 96),Z5304,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2267,Z6542,Z2267,Z2267⟩,⟨(R Z2880 u64 64),(R (R Z7816 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u117 Z1059 117),(R (R Z4759 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1815 u67 67),Z5702,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2413,Z6844,Z2413,Z2413⟩,Z2999⟩⟩,⟨⟨⟨Z310,Z3355,Z310,Z310⟩,⟨(R Z1232 u96 96),(R (R Z4919 u15 15) u79 79),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z1998,Z6062,Z1998,Z1998⟩,⟨Z2646,(R (R Z7342 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u4 Z551 4),Z3635,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1405 32),(R (R Z5045 u15 15) u79 79),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u42 Z2140 42),(R (R Z6348 u64 64) u128 128),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u117 Z2750 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z913 u66 66),Z3829,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u32 Z1609 32),Z5382,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2310,(R (R Z6650 u64 64) u128 128),Z2310,Z2310⟩,⟨(R Z2909 u128 128),(R (R Z7851 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z1101,(R (R Z4798 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u68 Z1853 68),Z5736,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2448,(R (R Z6916 u64 64) u128 128),Z2448,Z2448⟩,(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3105,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1127,(R (R Z4854 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u117 Z1907 117),Z5827,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2481,Z7028,Z2481,Z2481⟩⟩,⟨⟨(R u68 Z361 68),Z3425,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1299,(R (R Z4971 u15 15) u79 79),Z1299,Z1299⟩,⟨Z2032,Z6162,Z2032,Z2032⟩,⟨Z2684,Z7461,Z2684,Z2684⟩⟩,⟨⟨Z599,Z3710,Z599,Z599⟩,⟨Z1475,Z5181,Z1475,Z1475⟩,⟨Z2213,Z6426,Z2213,Z2213⟩,⟨(R u117 Z2786 117),Z7735,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z978 4),Z3877,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1706,Z5570,Z1706,Z1706⟩,⟨Z2350,(R (R Z6700 u64 64) u128 128),Z2350,Z2350⟩,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3203,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1169,(R (R Z4880 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1948,Z5869,Z1948,Z1948⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7133,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z404 1),Z3495,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1330,(R (R Z5003 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2061,Z6238,Z2061,Z2061⟩,⟨Z2714,Z7528,Z2714,Z2714⟩⟩,⟨⟨(R u32 Z777 32),Z3753,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1505,Z5260,Z1505,Z1505⟩,⟨Z2237,(R (R Z6489 u64 64) u128 128),Z2237,Z2237⟩,⟨(R u117 Z2834 117),(R (R Z7786 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z1015 68),(R (R (R (R Z4742 u14 14) u15 15) u78 78) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1782,Z5685,Z1782,Z1782⟩,⟨(R (R Z2397 u78 78) u106 106),Z6787,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),(R Z3260 u128 128),(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨(R u32 Z1197 32),(R (R Z4898 u14 14) u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1971,Z6014,Z1971,Z1971⟩,⟨Z2607,Z7242,Z2607,Z2607⟩⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z3593,(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨(R u91 Z1378 91),(R (R Z5032 u15 15) u79 79),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2082,Z6310,Z2082,Z2082⟩,⟨(R u117 Z2737 117),Z7641,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z859,Z3787,Z859,Z859⟩,⟨(R (R Z1552 u78 78) u96 96),Z5328,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2276,(R (R Z6568 u64 64) u128 128),Z2276,Z2276⟩,⟨(R Z2884 u64 64),(R (R Z7829 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u117 Z1067 117),(R (R Z4776 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1822 4),Z5719,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2424 u15 15),Z6860,(R Z2424 u15 15),(R Z2424 u15 15)⟩,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z3373,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨(R u57 Z1242 57),(R (R Z4928 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2008,Z6094,Z2008,Z2008⟩,⟨Z2661,(R (R Z7387 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u4 Z560 4),Z3647,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1424 91),(R (R Z5049 u15 15) u79 79),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u42 Z2151 42),Z6362,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u53 Z2754 53),(R (R Z7677 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z917,Z3835,Z917,Z917⟩,⟨(R u32 Z1617 32),Z5417,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2320,Z6660,Z2320,Z2320⟩,(R u57 Z2916 57)⟩,⟨⟨Z1107,(R (R Z4824 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u68 Z1860 68),Z5748,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2452 u79 79),(R (R Z6945 u64 64) u128 128),(R Z2452 u79 79),(R Z2452 u79 79)⟩,(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3088,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1116,(R (R Z4842 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u53 Z1874 53),Z5800,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2459,Z6997,Z2459,Z2459⟩⟩,⟨⟨Z334,Z3384,Z334,Z334⟩,⟨(R u121 Z1270 121),(R (R Z4933 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2016,Z6110,Z2016,Z2016⟩,⟨Z2668,(R (R Z7422 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z574 68),Z3677,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1446 u96 96),(R (R Z5056 u15 15) u79 79),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u42 Z2161 42),Z6382,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u53 Z2759 53),(R (R Z7696 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z942 u3 3) u27 27),Z3854,(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5528,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2330,(R (R Z6672 u64 64) u128 128),Z2330,Z2330⟩,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R u121 (R u117 Z3136 117) 121),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1146,(R (R Z4868 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u117 Z1917 117),Z5838,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2489,Z7038,Z2489,Z2489⟩⟩,⟨⟨(R u68 Z372 68),Z3443,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1310,(R (R Z4977 u15 15) u79 79),Z1310,Z1310⟩,⟨Z2039,Z6182,Z2039,Z2039⟩,⟨Z2698,(R (R Z7478 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3722,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1485,Z5226,Z1485,Z1485⟩,⟨Z2221,(R (R Z6446 u64 64) u128 128),Z2221,Z2221⟩,⟨(R u53 Z2807 53),(R (R Z7747 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z987 4),Z3882,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u42 Z1729 42),Z5657,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u42 Z2359 42),(R (R Z6712 u64 64) u128 128),(R u42 Z2359 42),(R u42 Z2359 42)⟩,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z3208 u128 128),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1177,(R (R Z4885 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1957,Z5970,Z1957,Z1957⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7155,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3521,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,(R (R Z5009 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2068,Z6266,Z2068,Z2068⟩,⟨(R u53 Z2721 53),(R (R Z7556 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z3759,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1515 32),Z5277,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2242,Z6510,Z2242,Z2242⟩,⟨(R u117 Z2845 117),Z7800,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u53 Z1032 53),(R (R (R (R Z4747 u14 14) u15 15) u78 78) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1796,Z5692,Z1796,Z1796⟩,⟨Z2402,Z6822,Z2402,Z2402⟩,(R u121 Z2973 121)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z3331,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1212,(R (R Z4903 u14 14) u78 78),Z1212,Z1212⟩,⟨Z1976,Z6030,Z1976,Z1976⟩,⟨Z2613,(R (R Z7277 u64 64) u128 128),Z2613,Z2613⟩⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u27 27),Z3614,(R (R (R Z518 u3 3) u15 15) u27 27),(R (R (R Z518 u3 3) u15 15) u27 27)⟩,⟨(R u91 Z1388 91),(R (R Z5038 u15 15) u79 79),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2121 121),Z6330,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2742 117),Z7654,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z895,Z3803,Z895,Z895⟩,⟨Z1568,Z5355,Z1568,Z1568⟩,⟨(R Z2290 u106 106),(R (R Z6626 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z2897,Z7837,Z2897,Z2897⟩⟩,⟨⟨Z1088,(R (R Z4785 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u4 Z1833 4),Z5725,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2432,(R (R Z6873 u64 64) u128 128),Z2432,Z2432⟩,(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3098,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1120,(R (R Z4846 u14 14) u78 78),Z1120,Z1120⟩,⟨(R u53 Z1883 53),Z5812,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2467,Z7010,Z2467,Z2467⟩⟩,⟨⟨(R u4 Z341 4),Z3412,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4944 u15 15) u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2024,Z6126,Z2024,Z2024⟩,⟨Z2674,(R (R Z7433 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u68 Z583 68),Z3689,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1464,Z5109,Z1464,Z1464⟩,⟨Z2194,(R (R Z6398 u64 64) u128 128),Z2194,Z2194⟩,⟨(R u53 Z2763 53),(R (R Z7717 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z956,Z3861,Z956,Z956⟩,⟨(R u1 Z1663 1),Z5540,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2342,(R (R Z6686 u64 64) u128 128),Z2342,Z2342⟩,(R u57 Z2929 57)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3158,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1158,(R (R Z4873 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1935,Z5845,Z1935,Z1935⟩,⟨Z2498,Z7070,Z2498,Z2498⟩⟩,⟨⟨(R u68 Z379 68),Z3470,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1316,(R (R Z4995 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2052,Z6214,Z2052,Z2052⟩,⟨Z2703,(R (R Z7488 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3733,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1497,Z5247,Z1497,Z1497⟩,⟨Z2225,Z6462,Z2225,Z2225⟩,⟨(R u53 Z2817 53),(R (R Z7758 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z1002 68),Z3886,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1760 u66 66) u106 106),Z5661,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨(R Z2372 u14 14),Z6727,(R Z2372 u14 14),(R Z2372 u14 14)⟩,(R u121 Z2945 121)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z3233 u64 64),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1181,(R (R Z4891 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1964,Z5986,Z1964,Z1964⟩,⟨Z2581,(R (R Z7171 u64 64) u128 128),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z431 65),Z3533,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1369 91),(R (R Z5023 u15 15) u79 79),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2073,Z6282,Z2073,Z2073⟩,⟨(R u53 Z2725 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z811,Z3775,Z811,Z811⟩,⟨Z1535,Z5287,Z1535,Z1535⟩,⟨(R u42 Z2253 42),(R (R Z6530 u64 64) u128 128),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z2857,(R (R Z7811 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨Z1044,(R (R Z4752 u14 14) u78 78),Z1044,Z1044⟩,⟨Z1808,Z5697,Z1808,Z1808⟩,⟨Z2407,(R (R Z6828 u64 64) u128 128),Z2407,Z2407⟩,(R u121 Z2979 121)⟩⟩,⟨⟨⟨Z281,Z3351,Z281,Z281⟩,⟨Z1224,(R (R Z4913 u15 15) u79 79),Z1224,Z1224⟩,⟨Z1984,Z6046,Z1984,Z1984⟩,⟨Z2635,(R (R Z7292 u64 64) u128 128),Z2635,Z2635⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z3619,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u91 Z1392 91),(R (R Z5042 u15 15) u79 79),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2128 121),Z6340,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2747 117),Z7661,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z905,Z3826,Z905,Z905⟩,⟨(R u91 Z1597 91),Z5365,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2294 u106 106),Z6638,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z2906 u128 128),(R (R Z7845 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z1097,(R (R Z4794 u14 14) u78 78),Z1097,Z1097⟩,⟨(R u4 Z1838 4),Z5731,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2439,(R (R Z6882 u64 64) u128 128),Z2439,Z2439⟩,(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3102,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1124,(R (R Z4851 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u117 Z1900 117),Z5821,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2477 u64 64),(R (R Z7021 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z3418,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1290,(R (R Z4967 u15 15) u79 79),Z1290,Z1290⟩,⟨Z2028,Z6150,Z2028,Z2028⟩,⟨Z2679,(R (R Z7452 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u68 Z590 68),Z3696,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1472,Z5145,Z1472,Z1472⟩,⟨Z2207,Z6414,Z2207,Z2207⟩,⟨(R u117 Z2783 117),(R (R Z7731 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z970,Z3874,Z970,Z970⟩,⟨(R u65 Z1698 65),Z5557,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2347,Z6692,Z2347,Z2347⟩,(R u121 Z2933 121)⟩⟩,⟨⟨⟨Z175,(R Z3182 u64 64),Z175,Z175⟩,⟨Z1164,(R (R Z4877 u14 14) u78 78),Z1164,Z1164⟩,⟨Z1942,Z5860,Z1942,Z1942⟩,⟨(R Z2504 u128 128),(R (R Z7127 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z3488,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1326,(R (R Z4999 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2058,(R (R Z6230 u64 64) u128 128),Z2058,Z2058⟩,⟨Z2709,(R (R Z7511 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R Z650 u78 78),Z3739,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u32 Z1501 32),Z5255,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2232,Z6478,Z2232,Z2232⟩,⟨(R u53 Z2821 53),Z7770,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R (R Z4737 u14 14) u15 15) u78 78) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z1764 u66 66) u106 106),Z5678,(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,⟨Z2388,Z6767,Z2388,Z2388⟩,(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z3257,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1189,(R (R Z4895 u14 14) u78 78),Z1189,Z1189⟩,⟨Z1968,Z6002,Z1968,Z1968⟩,⟨Z2600,(R (R Z7201 u64 64) u128 128),Z2600,Z2600⟩⟩,⟨⟨(R (R Z487 u66 66) u78 78),Z3568,(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨(R u91 Z1374 91),(R (R Z5029 u15 15) u79 79),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2079,Z6294,Z2079,Z2079⟩,⟨(R u53 Z2732 53),(R (R Z7629 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z843 65),Z3782,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5305,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2273,Z6546,Z2273,Z2273⟩,⟨(R Z2881 u64 64),(R (R Z7817 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u117 Z1062 117),(R (R Z4763 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1816 u67 67),Z5703,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2415,Z6845,Z2415,Z2415⟩,(R u57 Z3000 57)⟩⟩,⟨⟨⟨Z311,Z3357,Z311,Z311⟩,⟨(R Z1233 u96 96),(R (R Z4923 u15 15) u79 79),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2001,Z6078,Z2001,Z2001⟩,⟨Z2647,(R (R Z7369 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R u4 Z554 4),Z3641,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1407 32),(R (R Z5046 u15 15) u79 79),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u42 Z2143 42),Z6350,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u117 Z2751 117),Z7671,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z914 u66 66),Z3830,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u32 Z1611 32),Z5401,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2316,(R (R Z6652 u64 64) u128 128),Z2316,Z2316⟩,⟨(R Z2910 u128 128),(R (R Z7852 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z1102,(R (R Z4817 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u68 Z1854 68),Z5737,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2449 u79 79),(R (R Z6931 u64 64) u128 128),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R u57 (R u53 Z3110 53) 57),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1128,(R (R Z4855 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u117 Z1909 117),Z5830,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2482,(R (R Z7030 u64 64) u128 128),Z2482,Z2482⟩⟩,⟨⟨(R u68 Z365 68),Z3427,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1300,(R (R Z4972 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2033,(R (R Z6166 u64 64) u128 128),Z2033,Z2033⟩,⟨Z2691,Z7466,Z2691,Z2691⟩⟩,⟨⟨Z618,Z3712,Z618,Z618⟩,⟨Z1476,Z5185,Z1476,Z1476⟩,⟨Z2216,Z6430,Z2216,Z2216⟩,⟨(R u117 Z2787 117),Z7738,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z980 4),Z3878,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1712,Z5575,Z1712,Z1712⟩,⟨Z2351,Z6702,Z2351,Z2351⟩,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3204,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1172,(R (R Z4881 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1949,Z5954,Z1949,Z1949⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7134,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),Z3498,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,(R (R Z5004 u15 15) u79 79),Z1331,Z1331⟩,⟨Z2064,Z6242,Z2064,Z2064⟩,⟨Z2715,(R (R Z7530 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u32 Z778 32),Z3754,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1507,Z5263,Z1507,Z1507⟩,⟨Z2238,(R (R Z6490 u64 64) u128 128),Z2238,Z2238⟩,⟨(R u117 Z2835 117),(R (R Z7790 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z1016 68),(R (R (R (R Z4743 u14 14) u15 15) u78 78) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1787 u3 3),Z5687,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R Z2398 u78 78),(R (R Z6792 u64 64) u128 128),(R Z2398 u78 78),(R Z2398 u78 78)⟩,(R u57 Z2953 57)⟩⟩,⟨⟨⟨Z257,Z3263,Z257,Z257⟩,⟨(R u32 Z1200 32),(R (R Z4899 u14 14) u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1972,Z6018,Z1972,Z1972⟩,⟨Z2608,Z7246,Z2608,Z2608⟩⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),Z3594,(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨(R u91 Z1379 91),(R (R Z5034 u15 15) u79 79),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2083,Z6318,Z2083,Z2083⟩,⟨(R u117 Z2738 117),(R (R Z7642 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z864,Z3789,Z864,Z864⟩,⟨Z1553,Z5332,Z1553,Z1553⟩,⟨Z2278,Z6578,Z2278,Z2278⟩,⟨(R Z2885 u64 64),(R (R Z7831 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u117 Z1069 117),(R (R Z4779 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1825 4),Z5720,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2426 u15 15),(R (R Z6862 u64 64) u128 128),(R Z2426 u15 15),(R Z2426 u15 15)⟩,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),Z3375,(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨(R u57 Z1253 57),(R (R Z4929 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2009,(R (R Z6098 u64 64) u128 128),Z2009,Z2009⟩,⟨Z2663,(R (R Z7394 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u4 Z561 4),Z3649,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1429 91),(R (R Z5050 u15 15) u79 79),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u42 Z2152 42),Z6364,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u53 Z2755 53),(R (R Z7681 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z924,Z3837,Z924,Z924⟩,⟨(R u32 Z1618 32),Z5521,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2322,Z6662,Z2322,Z2322⟩,(R u57 Z2917 57)⟩,⟨⟨Z1108,(R (R Z4825 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u68 Z1862 68),Z5750,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2453 u79 79),Z6976,(R Z2453 u79 79),(R Z2453 u79 79)⟩,(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3092,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1117,(R (R Z4843 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u53 Z1877 53),Z5802,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2461,Z6998,Z2461,Z2461⟩⟩,⟨⟨(R u4 Z335 4),Z3385,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R (R Z4934 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2018,Z6114,Z2018,Z2018⟩,⟨Z2670,Z7426,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z577 68),Z3683,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1447,Z5065,Z1447,Z1447⟩,⟨(R u42 Z2162 42),Z6386,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u53 Z2760 53),Z7699,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u91 Z948 91),Z3858,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5535,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2332,Z6674,Z2332,Z2332⟩,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R u121 (R u117 Z3142 117) 121),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1151,(R (R Z4870 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1919,Z5839,Z1919,Z1919⟩,⟨Z2491,Z7042,Z2491,Z2491⟩⟩,⟨⟨(R u68 Z373 68),Z3445,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1311,(R (R Z4991 u15 15) u79 79),Z1311,Z1311⟩,⟨Z2044,Z6186,Z2044,Z2044⟩,⟨Z2699,(R (R Z7482 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3725,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1487,Z5231,Z1487,Z1487⟩,⟨Z2222,(R (R Z6448 u64 64) u128 128),Z2222,Z2222⟩,⟨(R u53 Z2808 53),Z7751,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z989 4),Z3883,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1735 u2 2),Z5658,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R u42 Z2360 42),Z6716,(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3209,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1178,(R (R Z4887 u14 14) u78 78),Z1178,Z1178⟩,⟨Z1959,Z5974,Z1959,Z1959⟩,⟨Z2560,Z7160,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z427 65),Z3527,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1339,(R (R Z5010 u15 15) u79 79),Z1339,Z1339⟩,⟨Z2070,Z6270,Z2070,Z2070⟩,⟨(R u53 Z2722 53),Z7562,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z3761,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1518,Z5281,Z1518,Z1518⟩,⟨(R u42 Z2243 42),Z6514,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u117 Z2846 117),(R (R Z7802 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u53 Z1038 53),(R (R (R (R Z4748 u14 14) u15 15) u78 78) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1797,Z5693,Z1797,Z1797⟩,⟨Z2403,Z6823,Z2403,Z2403⟩,(R u121 Z2974 121)⟩⟩,⟨⟨⟨(R Z277 u66 66),Z3337,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1215,(R (R Z4904 u15 15) u79 79),Z1215,Z1215⟩,⟨Z1977,Z6034,Z1977,Z1977⟩,⟨Z2621,(R (R Z7282 u64 64) u128 128),Z2621,Z2621⟩⟩,⟨⟨Z523,Z3615,Z523,Z523⟩,⟨(R u91 Z1389 91),(R (R Z5039 u15 15) u79 79),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2123 121),Z6334,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2743 117),Z7658,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z899,Z3806,Z899,Z899⟩,⟨(R u91 Z1590 91),Z5356,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2291 u106 106),(R (R Z6628 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z2898,(R (R Z7839 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨Z1090,(R (R Z4787 u14 14) u78 78),Z1090,Z1090⟩,⟨(R u4 Z1834 4),Z5726,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2433,(R (R Z6877 u64 64) u128 128),Z2433,Z2433⟩,(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3099 u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1121,(R (R Z4847 u14 14) u78 78),Z1121,Z1121⟩,⟨(R u53 Z1885 53),Z5814,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2469,Z7012,Z2469,Z2469⟩⟩,⟨⟨(R u4 Z345 4),Z3413,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),(R (R Z4948 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2025,Z6130,Z2025,Z2025⟩,⟨Z2675,Z7438,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z586 68),Z3690,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1469,Z5113,Z1469,Z1469⟩,⟨Z2195,(R (R Z6400 u64 64) u128 128),Z2195,Z2195⟩,⟨(R u117 Z2780 117),(R (R Z7722 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u91 Z958 91),Z3866,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u65 Z1689 65),Z5551,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2344,(R (R Z6687 u64 64) u128 128),Z2344,Z2344⟩,(R u121 Z2930 121)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3179 u64 64),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1160,(R (R Z4874 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1937,Z5852,Z1937,Z1937⟩,⟨(R Z2501 u128 128),Z7071,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z384,Z3471,Z384,Z384⟩,⟨Z1317,(R (R Z4996 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2053,Z6218,Z2053,Z2053⟩,⟨Z2705,(R (R Z7500 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z3735,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1498,Z5250,Z1498,Z1498⟩,⟨Z2226,Z6466,Z2226,Z2226⟩,⟨(R u53 Z2818 53),Z7759,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z1004 68),(R (R (R (R Z4733 u14 14) u15 15) u78 78) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1761 u66 66),Z5662,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2376,(R (R Z6730 u64 64) u128 128),Z2376,Z2376⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z3234 u64 64),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,(R (R Z4892 u14 14) u78 78),Z1182,Z1182⟩,⟨Z1965,Z5990,Z1965,Z1965⟩,⟨Z2582,(R (R Z7172 u64 64) u128 128),Z2582,Z2582⟩⟩,⟨⟨Z436,Z3534,Z436,Z436⟩,⟨(R u91 Z1370 91),(R (R Z5025 u15 15) u79 79),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2076,Z6286,Z2076,Z2076⟩,⟨(R u53 Z2726 53),Z7593,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z814 1),Z3776,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1544,Z5296,Z1544,Z1544⟩,⟨(R u42 Z2254 42),(R (R Z6532 u64 64) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z2859,Z7812,Z2859,Z2859⟩⟩,⟨⟨(R u117 Z1053 117),(R (R Z4754 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1813 u67 67),Z5698,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2409,(R (R Z6838 u64 64) u128 128),Z2409,Z2409⟩,(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),Z3352,(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨(R Z1229 u96 96),(R (R Z4915 u15 15) u79 79),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1986,Z6050,Z1986,Z1986⟩,⟨Z2639,Z7295,Z2639,Z2639⟩⟩,⟨⟨Z546,Z3620,Z546,Z546⟩,⟨(R u91 Z1393 91),(R (R Z5043 u15 15) u79 79),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2131 u106 106),Z6342,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2748 117),Z7663,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z908,Z3827,Z908,Z908⟩,⟨(R (R Z1603 u79 79) u96 96),Z5367,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2295,Z6642,Z2295,Z2295⟩,⟨(R Z2907 u128 128),(R (R Z7847 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z1098,(R (R Z4795 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u68 Z1848 68),Z5732,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2441,(R (R Z6883 u64 64) u128 128),Z2441,Z2441⟩,(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3103 u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1125,(R (R Z4852 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u117 Z1903 117),Z5823,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2478 u64 64),Z7023,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),Z3422,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1294,(R (R Z4968 u15 15) u79 79),Z1294,Z1294⟩,⟨Z2029,Z6154,Z2029,Z2029⟩,⟨Z2680,Z7455,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z592 68),Z3707,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1473,Z5157,Z1473,Z1473⟩,⟨Z2210,Z6418,Z2210,Z2210⟩,⟨(R u117 Z2784 117),(R (R Z7732 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z973 4),Z3875,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1700 65),Z5564,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2348,Z6694,Z2348,Z2348⟩,(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3183,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1165,(R (R Z4878 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1945,Z5864,Z1945,Z1945⟩,⟨(R Z2505 u128 128),Z7129,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u1 Z395 1),Z3489,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1327,(R (R Z5000 u15 15) u79 79),Z1327,Z1327⟩,⟨Z2059,(R (R Z6232 u64 64) u128 128),Z2059,Z2059⟩,⟨Z2710,Z7518,Z2710,Z2710⟩⟩,⟨⟨(R Z651 u79 79),Z3741,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1502 32),Z5257,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2234,Z6482,Z2234,Z2234⟩,⟨(R u53 Z2822 53),(R (R Z7775 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z1012 68),(R (R (R (R Z4739 u14 14) u15 15) u78 78) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1765,Z5680,Z1765,Z1765⟩,⟨(R Z2395 u106 106),(R (R Z6778 u64 64) u128 128),(R Z2395 u106 106),(R Z2395 u106 106)⟩,(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R Z3258 u128 128),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨(R u32 Z1191 32),(R (R Z4896 u14 14) u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1969,Z6006,Z1969,Z1969⟩,⟨Z2601,Z7227,Z2601,Z2601⟩⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z3589,(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨(R u91 Z1375 91),(R (R Z5030 u15 15) u79 79),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2080,Z6298,Z2080,Z2080⟩,⟨(R u53 Z2735 53),Z7637,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z845 65),Z3784,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5310,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2274,Z6562,Z2274,Z2274⟩,⟨Z2882,(R (R Z7822 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u117 Z1064 117),(R (R Z4764 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1817 u67 67),Z5707,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2418,(R (R Z6847 u64 64) u128 128),Z2418,Z2418⟩,(R u57 Z3001 57)⟩⟩,⟨⟨⟨Z317,Z3359,Z317,Z317⟩,⟨(R Z1234 u96 96),(R (R Z4925 u15 15) u79 79),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2004,Z6082,Z2004,Z2004⟩,⟨Z2658,(R (R Z7376 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨(R u4 Z555 4),Z3642,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1409,(R (R Z5047 u15 15) u79 79),Z1409,Z1409⟩,⟨(R u42 Z2147 42),Z6354,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u117 Z2752 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z915 u66 66),Z3832,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u32 Z1612 32),Z5406,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2318,Z6654,Z2318,Z2318⟩,(R Z2911 u128 128)⟩,⟨⟨Z1104,(R (R Z4818 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u68 Z1857 68),Z5740,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2450 u79 79),Z6934,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3072⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R u57 (R u53 Z3116 53) 57),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1129,(R (R Z4856 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u117 Z1911 117),Z5831,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2484,(R (R Z7033 u64 64) u128 128),Z2484,Z2484⟩⟩,⟨⟨(R u68 Z366 68),Z3428,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1302,(R (R Z4973 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2035,(R (R Z6168 u64 64) u128 128),Z2035,Z2035⟩,⟨Z2693,(R (R Z7467 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨Z619,Z3713,Z619,Z619⟩,⟨Z1478,Z5192,Z1478,Z1478⟩,⟨Z2217,Z6434,Z2217,Z2217⟩,⟨(R u117 Z2788 117),(R (R Z7740 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z982 4),Z3879,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u42 Z1720 42),Z5579,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u42 Z2353 42),(R (R Z6706 u64 64) u128 128),(R u42 Z2353 42),(R u42 Z2353 42)⟩,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z3205 u128 128),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1174,(R (R Z4882 u14 14) u78 78),Z1174,Z1174⟩,⟨Z1952,Z5958,Z1952,Z1952⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7136 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3501,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1335,(R (R Z5005 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2065,Z6246,Z2065,Z2065⟩,⟨Z2716,Z7533,Z2716,Z2716⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z3756,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1509,Z5264,Z1509,Z1509⟩,⟨Z2239,(R (R Z6491 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u117 Z2836 117),(R (R Z7793 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z1018,(R (R (R (R Z4744 u14 14) u15 15) u78 78) u79 79),Z1018,Z1018⟩,⟨(R Z1788 u3 3),Z5688,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6803,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨⟨Z264,Z3317,Z264,Z264⟩,⟨(R u32 Z1202 32),(R (R Z4900 u14 14) u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1973,Z6022,Z1973,Z1973⟩,⟨Z2609,(R (R Z7247 u64 64) u128 128),Z2609,Z2609⟩⟩,⟨⟨Z493,Z3595,Z493,Z493⟩,⟨(R u91 Z1381 91),(R (R Z5035 u15 15) u79 79),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6322,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u117 Z2739 117),Z7648,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z882,Z3799,Z882,Z882⟩,⟨(R u32 Z1555 32),Z5334,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2285,(R (R Z6598 u64 64) u128 128),Z2285,Z2285⟩,⟨Z2891,(R (R Z7832 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨Z1076,(R (R Z4780 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u4 Z1827 4),Z5721,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2428,(R (R Z6868 u64 64) u128 128),Z2428,Z2428⟩,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R Z330 u67 67),Z3376,(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R u57 Z1254 57),(R (R Z4930 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2010,(R (R Z6100 u64 64) u128 128),Z2010,Z2010⟩,⟨Z2665,(R (R Z7396 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z563 4),Z3651,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1430 91),(R (R Z5051 u15 15) u79 79),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u42 Z2154 42),Z6366,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u53 Z2756 53),(R (R Z7684 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z938 u3 3) u27 27),Z3839,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨(R u32 Z1620 32),Z5524,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2323,Z6664,Z2323,Z2323⟩,(R u57 Z2918 57)⟩,⟨⟨Z1110,(R (R Z4838 u14 14) u78 78),Z1110,Z1110⟩,⟨(R u68 Z1863 68),Z5752,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2454,(R (R Z6981 u64 64) u128 128),Z2454,Z2454⟩,(R Z3077 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37187 ok37187)
