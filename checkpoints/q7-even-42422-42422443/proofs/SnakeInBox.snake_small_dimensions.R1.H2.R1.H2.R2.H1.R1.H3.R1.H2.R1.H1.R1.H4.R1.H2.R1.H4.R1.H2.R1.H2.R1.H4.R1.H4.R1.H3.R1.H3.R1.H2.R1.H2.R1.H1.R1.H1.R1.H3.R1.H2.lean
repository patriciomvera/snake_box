import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s37725 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227927) (lf 124809066037336) (lf 90117)) (node (lf 3422871587) (lf 963883579015348302) (lf 1153030368606601272) (lf 3422871587)) (node (lf 12685107373) (lf 126456320278586) (lf 12685107373) (lf 12685107373)) (node (lf 9003074083391570215076) (lf 1080981565829988436) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1384581) (lf 3342663) (lf 828740403070435342) (lf 1384581)) (node (lf 15637881001) (lf 1080958479173025836) (lf 15637881001) (lf 15637881001)) (node (lf 98531217821735768159698950) (lf 819754094268170292) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941675) (lf 1022395190134030348) (lf 1941675) (lf 1941675))) (node (node (lf 11879587985) (lf 3539315) (lf 1153025968278323222) (lf 11879587985)) (node (lf 3691405331) (lf 963883580558852174) (lf 3691405331) (lf 3691405331)) (node (lf 1071971074416656526) (lf 1035927976699068470) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 974965) (lf 1044959918186889238) (lf 974965) (lf 974965))) (node (node (lf 12416458905) (lf 14362001413) (lf 1153018272636338212) (lf 12416458905)) (node (lf 100617327796375) (lf 819749698234925100) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108004270018969750) (lf 9371972912422530613306) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1024123) (lf 1130517867491098672) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335429) (lf 3309861) (lf 7674566187574735667212) (lf 1335429)) (node (lf 99517413499043) (lf 139646433132551) (lf 1153030369009254462) (lf 99517413499043)) (node (lf 139650796011678) (lf 117661569302606) (lf 139650796011678) (lf 139650796011678)) (node (lf 9076870067985174806694) (lf 1144040757645852756) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9597722763) (lf 3539285) (lf 1153040261392826382) (lf 9597722763)) (node (lf 33538393350181) (lf 1294460) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047028807) (lf 98961684267060) (lf 7047028807) (lf 7047028807)) (node (lf 7315693645) (lf 1022431474018287628) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161207443) (lf 3359103) (lf 7969786158045244817434) (lf 14161207443)) (node (lf 33538930286629) (lf 117658348109910) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178595473) (lf 100063880314934) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056439) (lf 1022408385615937568) (lf 2056439) (lf 2056439))) (node (node (lf 102815008776339) (lf 1089656) (lf 1153040263003439142) (lf 102815008776339)) (node (lf 8120639543) (lf 1144008871808434220) (lf 8120639543) (lf 8120639543)) (node (lf 12765696388194831515674) (lf 8053751884) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902529086) (lf 1022431476971077688) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 565253) (lf 3424565) (lf 7674728317161321299980) (lf 565253)) (node (lf 88859811120682653817520134) (lf 9060712538) (lf 1153040265150922822) (lf 88859811120682653817520134)) (node (lf 1597507) (lf 14362034262) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 1080981566635507798) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11610988683) (lf 3244383) (lf 7969786154746709934100) (lf 11610988683)) (node (lf 130304007577741) (lf 927841589400289334) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638143177) (lf 98964368687156) (lf 15638143177) (lf 15638143177)) (node (lf 17114734831) (lf 1022425976594284558) (lf 17114734831) (lf 17114734831))) (node (node (lf 10256777027746147745798) (lf 10604306516) (lf 7231916398394055458848) (lf 10256777027746147745798)) (node (lf 134702591025301) (lf 1144039660281905252) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610133) (lf 9371981917422762115126) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566565) (lf 1022413883442593828) (lf 8389566565) (lf 8389566565))) (node (node (lf 1319053) (lf 963869285229969460) (lf 7674701315354766327856) (lf 1319053)) (node (lf 34638710399003) (lf 1144008871808827436) (lf 34638710399003) (lf 34638710399003)) (node (lf 17248755921) (lf 126451891093580) (lf 17248755921) (lf 17248755921)) (node (lf 3260675) (lf 103360737558588) (lf 3260675) (lf 3260675)))) (node (node (node (lf 598023) (lf 3440961) (lf 6494001589552452780046) (lf 598023)) (node (lf 7046766631) (lf 139646433427461) (lf 7046766631) (lf 7046766631)) (node (lf 97926090784102505085681668) (lf 139653278580836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1007725) (lf 1080989263216902244) (lf 1007725) (lf 1007725))) (node (node (lf 2214731791) (lf 3228009) (lf 1153012774138593302) (lf 2214731791)) (node (lf 7583703081) (lf 1035930179480633402) (lf 7583703081) (lf 7583703081)) (node (lf 52232238784583) (lf 9371981916323250487348) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507191877809) (lf 1022425976996937748) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214797335) (lf 1144008871808172039) (lf 1153024869437767712) (lf 2214797335)) (node (lf 34638307680295) (lf 11543412780) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641372183) (lf 927843785873408058) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 1022425978204897318) (lf 7986798679) (lf 7986798679))) (node (node (lf 855771900802187414) (lf 1144014369836744758) (lf 1153040263674527792) (lf 855771900802187414)) (node (lf 9224227824150619963546) (lf 113261912113206) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 59930430971941) (lf 1026933971449757774) (lf 59930430971941) (lf 59930430971941)) (node (lf 3293453) (lf 1022435875822960708) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 90119) (lf 3195163) (lf 127558583386206) (lf 90119)) (node (lf 11476983971) (lf 1144027563506122759) (lf 1153040264211398712) (lf 11476983971)) (node (lf 4228341815) (lf 139650460008506) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563847118798918) (lf 126450683035732) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1646737) (lf 3440975) (lf 7305793436785970806798) (lf 1646737)) (node (lf 3959775267) (lf 12080889908) (lf 3959775267) (lf 3959775267)) (node (lf 118211393151171) (lf 9371765743541136310324) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958059) (lf 1022405085738827788) (lf 1958059) (lf 1958059))) (node (node (lf 1204243) (lf 3424633) (lf 936831192174034966) (lf 1204243)) (node (lf 12550840499) (lf 1080977170870698062) (lf 12550840499) (lf 12550840499)) (node (lf 62127843434573) (lf 927841584434233398) (lf 62127843434573) (lf 62127843434573)) (node (lf 974947) (lf 1022408385213284378) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 737285) (lf 7231916401692590342182) (lf 1269787)) (node (lf 7010591510958326464662) (lf 7600896322462261133356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 102262903865402) (lf 66526426882121) (lf 66526426882121)) (node (lf 2089211) (lf 140749300326448) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335431) (lf 3227943) (lf 6936768482219049484300) (lf 1335431)) (node (lf 125905692598437) (lf 1026938369496236039) (lf 1153049060707205182) (lf 125905692598437)) (node (lf 4228325425) (lf 131955220676686) (lf 4228325425) (lf 4228325425)) (node (lf 57731273498697) (lf 8322482260) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403045515) (lf 3211609) (lf 5903633724897170210836) (lf 10403045515)) (node (lf 90673421238059478307651620) (lf 98966650322996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973352521) (lf 98964368621620) (lf 5973352521) (lf 5973352521)) (node (lf 7315497005) (lf 140752723214348) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801122323) (lf 3473791) (lf 828747000140202010) (lf 46732801122323)) (node (lf 93091568025198314593337380) (lf 117658348355670) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 963870383869182006) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 846764697520144416) (lf 2056419) (lf 2056419))) (node (node (lf 12684894363) (lf 1089660) (lf 7674674293757002055728) (lf 12684894363)) (node (lf 8120639513) (lf 94566053740588) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451407) (lf 1035945568885194828) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304358953151) (lf 140752723574840) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1613957) (lf 3424567) (lf 1153049057351761932) (lf 1613957)) (node (lf 127004935774371) (lf 1035953267547095140) (lf 972891875030270032) (lf 127004935774371)) (node (lf 13624713411) (lf 14362280022) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404873) (lf 1035953265466703962) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961593089371192508422) (lf 3514795) (lf 1153022669609173012) (lf 9961593089371192508422)) (node (lf 6936768500368374268044) (lf 1026920781202620470) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107553867) (lf 9371909858729212428340) (lf 6107553867) (lf 6107553867)) (node (lf 17114718415) (lf 1044959917650018318) (lf 17114718415) (lf 17114718415))) (node (node (lf 118208171548823) (lf 131951999639664) (lf 792721501656055840) (lf 118208171548823)) (node (lf 9002857885867424759972) (lf 1144040759793533030) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308436063486509076) (lf 1144014369366933558) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7852564533) (lf 1022421580024102948) (lf 7852564533) (lf 7852564533))) (node (node (lf 1548437) (lf 98964099989511) (lf 7674728336952530599984) (lf 1548437)) (node (lf 34638576050203) (lf 113261777895476) (lf 34638576050203) (lf 34638576050203)) (node (lf 140751985574048) (lf 131949717749836) (lf 140751985574048) (lf 140751985574048)) (node (lf 3547567) (lf 140752723607612) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335889) (lf 3490115) (lf 1153012773601722382) (lf 335889)) (node (lf 3825606697) (lf 139646433460229) (lf 3825606697) (lf 3825606697)) (node (lf 125907571876035) (lf 139653412798566) (lf 125907571876035) (lf 125907571876035)) (node (lf 1007727) (lf 1144039658134405220) (lf 1007727) (lf 1007727))) (node (node (lf 3288473613) (lf 3391851) (lf 7305703369191469744150) (lf 3288473613)) (node (lf 132503030833297) (lf 1144016570537721914) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232104501263) (lf 1144013269855338548) (lf 52232104501263) (lf 52232104501263)) (node (lf 141303419347153) (lf 1044959918052671508) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3825410069) (lf 12214902838) (lf 1153029267484344352) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 126455380754476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511405016791359471638) (lf 102260621869114) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783959) (lf 1044959919260631078) (lf 17114783959) (lf 17114783959))) (node (node (lf 158331889188880) (lf 927843786880041018) (lf 7231970454783723536440) (lf 158331889188880)) (node (lf 4094124085) (lf 125356540198966) (lf 4094124085) (lf 4094124085)) (node (lf 107598678076773038304280644) (lf 8486529207877977800782) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244303) (lf 140754334285892) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155659) (lf 3211553) (lf 5903597691702104670220) (lf 155659)) (node (lf 55528894275619) (lf 117656804573268) (lf 1153029269363392572) (lf 55528894275619)) (node (lf 105015911309471) (lf 737356) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805324288199) (lf 1035953265466703956) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7379454317793767374980) (lf 3244369) (lf 7674737325460087685134) (lf 7379454317793767374980)) (node (lf 12550774955) (lf 13825720398) (lf 12550774955) (lf 12550774955)) (node (lf 8486430125394151096454) (lf 7896044232040197341236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1663147) (lf 1130500272888872972) (lf 1663147) (lf 1663147))) (node (node (lf 1812127763) (lf 3219847) (lf 140747555454998) (lf 1812127763)) (node (lf 12282388643) (lf 117658348077140) (lf 12282388643) (lf 12282388643)) (node (lf 62127843418129) (lf 8486430115492035936310) (lf 62127843418129) (lf 62127843418129)) (node (lf 811059) (lf 846761398985261082) (lf 811059) (lf 811059))) (node (node (lf 1270064574753816586) (lf 15301910628) (lf 8560118003799113007142) (lf 1270064574753816586)) (node (lf 9076653869361651826838) (lf 9371783753541599313964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691760790363645214744) (lf 1026933971449659468) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1711436586065756220) (lf 846777891659677752) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1597579) (lf 3162411) (lf 7674638245168773726220) (lf 1597579)) (node (lf 8412490009117514285188) (lf 117656804851798) (lf 936856480941473860) (lf 8412490009117514285188)) (node (lf 4094107681) (lf 14362001492) (lf 4094107681) (lf 4094107681)) (node (lf 66527500755017) (lf 117655797973078) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7453250302387237781643) (lf 3342681) (lf 6789122476433113088020) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 98966650437684) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399367) (lf 927840487338524724) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 1022405085873045518) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 1294341) (lf 1153040262198132762) (lf 83418980840614172431630340)) (node (lf 101716973740181) (lf 126454441230426) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107619411) (lf 100063611928630) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 1022425977802244128) (lf 1859763) (lf 1859763))) (node (node (lf 1269909) (lf 17046683655) (lf 1153022671488221232) (lf 1269909)) (node (lf 833265998702641304) (lf 1035922479141044268) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1576329145188302934) (lf 1144031961552699468) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 1153061709118619838) (lf 882808887701962812) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 581639) (lf 3391803) (lf 675618015739559950) (lf 581639)) (node (lf 1035920284480454790) (lf 1144039658604183652) (lf 140751984640088) (lf 1035920284480454790)) (node (lf 14161633475) (lf 15435874394) (lf 14161633475) (lf 14161633475)) (node (lf 1080992019110461640) (lf 131949717749850) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 113810124955787) (lf 3457381) (lf 140747421237268) (lf 113810124955787)) (node (lf 8707709974640019669132) (lf 100066162343990) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921869) (lf 8486529193584326639668) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312605488510992464) (lf 1022407285298987028) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118209782145171) (lf 139648580960263) (lf 7010591498306157215776) (lf 118209782145171)) (node (lf 9002857885867424645268) (lf 10604216440) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587159) (lf 963872580610654266) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023543) (lf 124805576376356) (lf 2023543) (lf 2023543))) (node (node (lf 88521357582479) (lf 1144013269854748677) (lf 7674737344151785357360) (lf 88521357582479)) (node (lf 94905178124558541550600218) (lf 125356405981236) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 811075) (lf 963883575726997582) (lf 811075) (lf 811075)) (node (lf 3227913) (lf 1022431477373730878) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598057) (lf 3260741) (lf 7305703364793423233038) (lf 598057)) (node (lf 11879653543) (lf 11544018988) (lf 11879653543) (lf 11879653543)) (node (lf 125357748953220) (lf 1015928) (lf 125357748953220) (lf 125357748953220)) (node (lf 811051) (lf 1144040757646000230) (lf 811051) (lf 811051))) (node (node (lf 5436219409) (lf 3408241) (lf 1153018271696814102) (lf 5436219409)) (node (lf 131953274978448) (lf 10603937868) (lf 131953274978448) (lf 131953274978448)) (node (lf 114912858300559) (lf 837769594302578742) (lf 114912858300559) (lf 114912858300559)) (node (lf 132506789224625) (lf 1022408384944848918) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5973155865) (lf 12483354682) (lf 1153035864554209312) (lf 5973155865)) (node (lf 101717107957911) (lf 139649520484396) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 963872580879171642) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 846773493613166640) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805829785) (lf 1144016568994218042) (lf 1153024871048380472) (lf 10805829785)) (node (lf 68723570860085) (lf 12214829110) (lf 68723570860085) (lf 68723570860085)) (node (lf 134705812644037) (lf 9371981930616901648462) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178773) (lf 1044959921408114758) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548883) (lf 3178789) (lf 6493929530858903093260) (lf 548883)) (node (lf 55528894341157) (lf 8053751813) (lf 1153035866433257532) (lf 55528894341157)) (node (lf 105015844192414) (lf 983116) (lf 105015844192414) (lf 105015844192414)) (node (lf 135805189808295) (lf 1144039658134208596) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2885787659) (lf 3391829) (lf 936826794127523854) (lf 2885787659)) (node (lf 837764100167843978) (lf 15302115428) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1646665) (lf 837768494790950964) (lf 1646665) (lf 1646665)) (node (lf 8389533805) (lf 1022420478901846028) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013707411) (lf 3441021) (lf 7010555466210603302938) (lf 12013707411)) (node (lf 1482805) (lf 131951999451220) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 9371873831031705026614) (lf 14027448521) (lf 14027448521)) (node (lf 2056437) (lf 1022431474957811738) (lf 2056437) (lf 2056437))) (node (node (lf 10671579275) (lf 15436144742) (lf 1153025969352065062) (lf 10671579275)) (node (lf 31339772813353) (lf 1026915279751970860) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384921) (lf 113258019799116) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 1022424879901212728) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3260721) (lf 6936804511016068513804) (lf 7158066364012550996100)) (node (lf 1368103) (lf 131950455947354) (lf 936857580453101638) (lf 1368103)) (node (lf 1441185969646010400) (lf 16107044948) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 62129454227497) (lf 1026938371106963542) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9887797105876965343236) (lf 3473755) (lf 6936768486617095995412) (lf 9887797105876965343236)) (node (lf 97318390243469) (lf 98966650716212) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270277) (lf 98962086985780) (lf 14564270277) (lf 14564270277)) (node (lf 8523735143) (lf 1022418280012775438) (lf 8523735143) (lf 8523735143))) (node (node (lf 12147957909) (lf 98966650789940) (lf 1153012774809681952) (lf 12147957909)) (node (lf 103916265447573) (lf 139648580960346) (lf 103916265447573) (lf 103916265447573)) (node (lf 117661905731730) (lf 9371972910223507357750) (lf 117661905731730) (lf 117661905731730)) (node (lf 8389599349) (lf 1044959918857977888) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805747853) (lf 837768495797583924) (lf 7969840213335401267248) (lf 10805747853)) (node (lf 101717040758936) (lf 9371972904725949218860) (lf 101717040758936) (lf 101717040758936)) (node (lf 1777825) (lf 1035953265466703948) (lf 1777825) (lf 1777825)) (node (lf 17249059056) (lf 936852083230507068) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 1630343) (lf 3522875) (lf 7674566188674247294990) (lf 1630343)) (node (lf 1384489) (lf 1144040757645852679) (lf 1384489) (lf 1384489)) (node (lf 55531042021443) (lf 17046683738) (lf 55531042021443) (lf 55531042021443)) (node (lf 1080992019110232232) (lf 139646433460314) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 927828394321764486) (lf 3424615) (lf 7969714098252183502870) (lf 927828394321764486)) (node (lf 62125695672361) (lf 102265185271866) (lf 62125695672361) (lf 62125695672361)) (node (lf 12249124496039062568972) (lf 9371972909123995729972) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577312604388730732592) (lf 846758100450377748) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7896026202252887867526) (lf 810742499852582956) (lf 1153022670414479392) (lf 7896026202252887867526)) (node (lf 34638441930791) (lf 100067101294636) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 1144016568389828666) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 1022418281623388198) (lf 8121147447) (lf 8121147447))) (node (node (lf 105014032031895) (lf 100064618561590) (lf 7969930285327948841008) (lf 105014032031895)) (node (lf 103916399648939) (lf 12080611380) (lf 103916399648939) (lf 103916399648939)) (node (lf 1859779) (lf 1144027563506171982) (lf 1859779) (lf 1859779)) (node (lf 3178765) (lf 140750239850558) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1384583) (lf 3211591) (lf 1153018271159943182) (lf 1384583)) (node (lf 12416524453) (lf 94568603877420) (lf 12416524453) (lf 12416524453)) (node (lf 98530627489893313900199942) (lf 819754093328646196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 139646433460344) (lf 1958125) (lf 1958125))) (node (node (lf 14026940559) (lf 3359091) (lf 828744801116946454) (lf 14026940559)) (node (lf 3959857203) (lf 10604183628) (lf 3959857203) (lf 3959857203)) (node (lf 113813078204559) (lf 100061195894838) (lf 113813078204559) (lf 113813078204559)) (node (lf 8892402629997261095088) (lf 1022425977131155478) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14563877015) (lf 13825064967) (lf 6789149506826970382372) (lf 14563877015)) (node (lf 101717107859607) (lf 810742499248603180) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108004270019068102) (lf 102262903619642) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 13872496543863466164280) (lf 1022421580829409328) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1335331) (lf 139646433067013) (lf 1153029269094957112) (lf 1335331)) (node (lf 8389107757) (lf 12482936890) (lf 8389107757) (lf 8389107757)) (node (lf 9003074085041039229124) (lf 1144027563506499662) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293461) (lf 1044959922079203408) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3277079) (lf 1044959922616074328) (lf 155653)) (node (lf 11208532131) (lf 113258758094926) (lf 936849883871707192) (lf 11208532131)) (node (lf 12685058221) (lf 131953878499386) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 117655797940308) (lf 1892455) (lf 1892455))) (node (node (lf 1646725) (lf 3375437) (lf 1153022669206519822) (lf 1646725)) (node (lf 1400875) (lf 94568604172332) (lf 1400875) (lf 1400875)) (node (lf 118211393167559) (lf 8486322028001467220020) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958115) (lf 1022398488668962828) (lf 1958115) (lf 1958115))) (node (node (lf 14027071633) (lf 3252619) (lf 1153029266813255702) (lf 14027071633)) (node (lf 3959840803) (lf 113260301598798) (lf 3959840803) (lf 3959840803)) (node (lf 1071971074416623758) (lf 100063611813942) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 958563) (lf 140754333909014) (lf 958563) (lf 958563))) (node (node (lf 14563942553) (lf 14362386518) (lf 1153022670682914852) (lf 14563942553)) (node (lf 105015642742935) (lf 819749698503360556) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108003719927611542) (lf 1035930177198932026) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1040507) (lf 1022435874480783408) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597573) (lf 3326245) (lf 1153009474932572172) (lf 1597573)) (node (lf 125905692565667) (lf 139647037456468) (lf 1153035866567475262) (lf 125905692565667)) (node (lf 4228358201) (lf 13825163342) (lf 4228358201) (lf 4228358201)) (node (lf 1908841) (lf 131949449314388) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3359063) (lf 1044913185855619086) (lf 10403029131)) (node (lf 26941055082509) (lf 17046945918) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416069) (lf 98962086920244) (lf 5436416069) (lf 5436416069)) (node (lf 7315693613) (lf 1022435872064864268) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161240211) (lf 3383707) (lf 792718203121172506) (lf 14161240211)) (node (lf 33538930286613) (lf 1026938373388664918) (lf 33538930286613) (lf 33538930286613)) (node (lf 16174948553) (lf 1144014369366638646) (lf 16174948553) (lf 16174948553)) (node (lf 2023651) (lf 1022413883174158368) (lf 2023651) (lf 2023651))) (node (node (lf 102815008776331) (lf 983047) (lf 6936804530807277813808) (lf 102815008776331)) (node (lf 66524279136297) (lf 927836089292013612) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825607806998102042) (lf 8322187340) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902398014) (lf 1022435875017654328) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1155205) (lf 3473717) (lf 7969876222341210996748) (lf 1155205)) (node (lf 10847144912192706764806) (lf 139646433181701) (lf 1044943972181196870) (lf 10847144912192706764806)) (node (lf 4765294659) (lf 125358687682646) (lf 4765294659) (lf 4765294659)) (node (lf 108807456308923179341512744) (lf 117656066654294) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11611021453) (lf 3277151) (lf 792714904586289172) (lf 11611021453)) (node (lf 103915460010125) (lf 100066162016310) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 1144013269855010868) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 1022431474152505358) (lf 16175194319) (lf 16175194319))) (node (node (lf 84023517546404981246148614) (lf 117658348077063) (lf 7305703374689027883040) (lf 84023517546404981246148614)) (node (lf 103915996881045) (lf 1080990365010231398) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308436063486623812) (lf 1080963974449463350) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389566549) (lf 1022418281489170468) (lf 8389566549) (lf 8389566549))) (node (node (lf 1548449) (lf 1026919680013271092) (lf 7969849220534656024624) (lf 1548449)) (node (lf 33539064487963) (lf 100067638165556) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564335777) (lf 126452159529036) (lf 14564335777) (lf 14564335777)) (node (lf 3326211) (lf 1044938474623098940) (lf 3326211) (lf 3326211)))) (node (node (node (lf 139269) (lf 3522881) (lf 7305658328797149446158) (lf 139269)) (node (lf 3288670245) (lf 139646903238776) (lf 3288670245) (lf 3288670245)) (node (lf 97926681079912863791333380) (lf 131956831289446) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 893003) (lf 9372026978707803340900) (lf 893003) (lf 893003))) (node (node (lf 3288473615) (lf 3309929) (lf 6789194535126662774806) (lf 3288473615)) (node (lf 7583703057) (lf 1080966175754420282) (lf 7583703057) (lf 7583703057)) (node (lf 44535523106831) (lf 1080962874669400116) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419347177) (lf 1022431474555158548) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825410071) (lf 1144008872412823596) (lf 7674701306558673305632) (lf 3825410071)) (node (lf 34638307581975) (lf 117659287601196) (lf 34638307581975) (lf 34638307581975)) (node (lf 65427317907479) (lf 927843786141843514) (lf 65427317907479) (lf 65427317907479)) (node (lf 7986798647) (lf 1022431475763118118) (lf 7986798647) (lf 7986798647))) (node (node (lf 855771900802187406) (lf 1144014369366392839) (lf 140749300285488) (lf 855771900802187406)) (node (lf 9224218816401005428890) (lf 12214501430) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 64328477483045) (lf 113257751461966) (lf 64328477483045) (lf 64328477483045)) (node (lf 3326221) (lf 124807723860036) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155655) (lf 3244315) (lf 17181728862) (lf 155655)) (node (lf 12013854883) (lf 1144027564110495822) (lf 140749837156408) (lf 12013854883)) (node (lf 8523341883) (lf 13825065036) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 8053801044) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1384601) (lf 3457359) (lf 7674728318260832927758) (lf 1384601)) (node (lf 3959775243) (lf 12215107638) (lf 3959775243) (lf 3959775243)) (node (lf 127007486173379) (lf 837768491838160948) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859787) (lf 1022407284762116108) (lf 1859787) (lf 1859787))) (node (node (lf 1543675923) (lf 3449251) (lf 1153035863883120662) (lf 1543675923)) (node (lf 12148170915) (lf 113260301844558) (lf 12148170915) (lf 12148170915)) (node (lf 44535523155985) (lf 7896134305132256542774) (lf 44535523155985) (lf 44535523155985)) (node (lf 974931) (lf 1022413882771505178) (lf 974931) (lf 974931))) (node (node (lf 50031738707987) (lf 1089626) (lf 7305703377987562766374) (lf 50031738707987)) (node (lf 9076653869361651925158) (lf 837764094328520748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882073) (lf 1144016568390189114) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056379) (lf 140752723509296) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597575) (lf 3260711) (lf 7010555458514021908492) (lf 1597575)) (node (lf 125906229469349) (lf 1026938371845161046) (lf 7674737355146901635140) (lf 125906229469349)) (node (lf 4228325409) (lf 13825409102) (lf 4228325409) (lf 4228325409)) (node (lf 66528037642343) (lf 139646433427540) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476787339) (lf 3227993) (lf 6789077440436839301140) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 927840489888661556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047094345) (lf 1144013269854945332) (lf 7047094345) (lf 7047094345)) (node (lf 16175177957) (lf 140754333827084) (lf 16175177957) (lf 16175177957))) (node (node (lf 46732801155093) (lf 3506559) (lf 1153022670011826202) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 117658348388438) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 963870384137617462) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 1022420480244023328) (lf 2056403) (lf 2056403))) (node (node (lf 1319067) (lf 1015815) (lf 7969822198936891752496) (lf 1319067)) (node (lf 94300641405253634983526424) (lf 94566322176044) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 69825364418639) (lf 1080981565829988428) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304358887615) (lf 140749837393976) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 122887) (lf 3178809) (lf 1153002877996924942) (lf 122887)) (node (lf 127005875314855) (lf 1035953267681312868) (lf 1044949469739335760) (lf 127005875314855)) (node (lf 14161584323) (lf 14362312790) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404841) (lf 125352647884890) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1216014781417381894) (lf 3375461) (lf 1153024868632461332) (lf 1216014781417381894)) (node (lf 8707709976289488486564) (lf 1035927980457377846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198019) (lf 98964100300852) (lf 13893198019) (lf 13893198019)) (node (lf 1974385) (lf 140752723230734) (lf 1974385) (lf 1974385))) (node (node (lf 118209782161559) (lf 10604306552) (lf 8560081971703559094304) (lf 118209782161559)) (node (lf 9002857885867424759956) (lf 131951999516784) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 1144014369366966326) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 1022424878559035428) (lf 7852433461) (lf 7852433461))) (node (node (lf 1548429) (lf 98964368424965) (lf 7969876242132420296752) (lf 1548429)) (node (lf 32439015923739) (lf 12080283700) (lf 32439015923739) (lf 32439015923739)) (node (lf 1859683) (lf 1144046255204073548) (lf 1859683) (lf 1859683)) (node (lf 3383707) (lf 140750105829436) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598033) (lf 3178821) (lf 6936768483318561112078) (lf 598033)) (node (lf 7046832169) (lf 139646903238780) (lf 7046832169) (lf 7046832169)) (node (lf 109964384813188) (lf 16107110512) (lf 109964384813188) (lf 109964384813188)) (node (lf 909387) (lf 1080990362728530022) (lf 909387) (lf 909387))) (node (node (lf 5435957261) (lf 3457387) (lf 7674638250666331865110) (lf 5435957261)) (node (lf 97318323159184) (lf 113260301500492) (lf 97318323159184) (lf 97318323159184)) (node (lf 100949364644900102929465414) (lf 7600896327959819272246) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419347121) (lf 140752723279892) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5972893717) (lf 12214255623) (lf 7674737335355692335136) (lf 5972893717)) (node (lf 93696104730989123407757334) (lf 131952938975276) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 102262635135034) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783927) (lf 140752723427366) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805829785) (lf 102263641817146) (lf 7674692312553558081592) (lf 10805829785)) (node (lf 4094124077) (lf 126456051843126) (lf 4094124077) (lf 4094124077)) (node (lf 107598678076773038304280612) (lf 9371972923417646891086) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260687) (lf 1022431477910601798) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286731) (lf 3244321) (lf 7674485122781442850828) (lf 286731)) (node (lf 29140078370853) (lf 9060434004) (lf 1153030368875036732) (lf 29140078370853)) (node (lf 140200551866551) (lf 15301640268) (lf 140200551866551) (lf 140200551866551)) (node (lf 135805324288167) (lf 1080989262411497556) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1138699) (lf 3260753) (lf 7969885230639977381902) (lf 1138699)) (node (lf 11611234443) (lf 1294420) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 837768492777685044) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023323630321834) (lf 828739303894351884) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3422773267) (lf 3375485) (lf 6493974574551758274586) (lf 3422773267)) (node (lf 12282388627) (lf 10603937876) (lf 12282388627) (lf 12282388627)) (node (lf 12396576851988690042896) (lf 8855364996966898057270) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 679987) (lf 1022420479841370138) (lf 679987) (lf 679987))) (node (node (lf 1270064576834265106) (lf 15435874309) (lf 1153022670817132582) (lf 1270064576834265106)) (node (lf 9076653868811560468630) (lf 927836086473424940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900403601495359512) (lf 1035941170838618188) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1711436586065690684) (lf 1022420481854636088) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1335443) (lf 3375405) (lf 7969786150348663422988) (lf 1335443)) (node (lf 8412526037914533249156) (lf 117656804884566) (lf 8560226106682844512324) (lf 8412526037914533249156)) (node (lf 4094042145) (lf 737364) (lf 4094042145) (lf 4094042145)) (node (lf 66527500754985) (lf 117656066408534) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1155085) (lf 3359067) (lf 7969714097152671875092) (lf 1155085)) (node (lf 95119232770189) (lf 1035926880945750068) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270279) (lf 927840487606960180) (lf 14564270279) (lf 14564270279)) (node (lf 7584211047) (lf 1022407284896333838) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182981059645284720644) (lf 1294469) (lf 140747823890458) (lf 10182981059645284720644)) (node (lf 103915996995749) (lf 131951999451226) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107586579) (lf 100063880364086) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 1022431475360464928) (lf 1728691) (lf 1728691))) (node (node (lf 12684845197) (lf 17046757502) (lf 7010609521500759752752) (lf 12684845197)) (node (lf 101717040857256) (lf 94566053789740) (lf 101717040857256) (lf 101717040857256)) (node (lf 1576329145188270158) (lf 125351037190220) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 1153061709118554302) (lf 1022424880169648188) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1171591) (lf 3440955) (lf 1153003977508569102) (lf 1171591)) (node (lf 8486322021408760414342) (lf 1144039658738401380) (lf 140753058463838) (lf 8486322021408760414342)) (node (lf 8338874188302428700867) (lf 16107044954) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1080992019110461608) (lf 1144046255204073562) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 711647915559436422) (lf 3506533) (lf 1153049057888632852) (lf 711647915559436422)) (node (lf 8707709976289488437388) (lf 1144014371514466358) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 8855464075059188760628) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992432) (lf 1022408384810631188) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118209782210711) (lf 139648581034110) (lf 7674674284960909033504) (lf 118209782210711)) (node (lf 1499191) (lf 139648580960376) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 1026922976333365306) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523817079) (lf 1044959919126413348) (lf 8523817079) (lf 8523817079))) (node (node (lf 105014166282391) (lf 1144013270325116980) (lf 7969885249331675054128) (lf 105014166282391)) (node (lf 94905178115550791936065562) (lf 126455917625396) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 811043) (lf 1035941170838667342) (lf 811043) (lf 811043)) (node (lf 3260681) (lf 1022435875420307518) (lf 3260681) (lf 3260681)))) (node (node (node (lf 79791760605869320014184452) (lf 3293509) (lf 7674638246268285353998) (lf 79791760605869320014184452)) (node (lf 12416524455) (lf 810742501530304556) (lf 12416524455) (lf 12416524455)) (node (lf 1630279) (lf 17046683768) (lf 1630279) (lf 1630279)) (node (lf 1007659) (lf 1144040757646032998) (lf 1007659) (lf 1007659))) (node (node (lf 9731956877) (lf 3441009) (lf 7305739397988488773654) (lf 9731956877)) (node (lf 1080961228892078224) (lf 125354929586252) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 131405666967751) (lf 837769594571014198) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419117745) (lf 846759199962005526) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10268893333) (lf 1089612) (lf 1153040262600785952) (lf 10268893333)) (node (lf 105015777091751) (lf 6862999537914772619308) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 963872582892437562) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440295513) (lf 1022420481317765168) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10805829777) (lf 117656804573260) (lf 7674701319752812838968) (lf 10805829777)) (node (lf 68723570860077) (lf 139650191573046) (lf 68723570860077) (lf 68723570860077)) (node (lf 134705812644005) (lf 1080977168588996686) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195157) (lf 140752723689542) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 1153003977374351372) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 8053751815) (lf 1153040264479834172) (lf 88253503491431971867082756)) (node (lf 139650796044470) (lf 1015884) (lf 139650796044470) (lf 139650796044470)) (node (lf 9076870068535266394310) (lf 1080990361923141716) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1812062219) (lf 3424597) (lf 8560226076996030562318) (lf 1812062219)) (node (lf 1417261) (lf 15436333158) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 837768495059386420) (lf 4899528773) (lf 4899528773)) (node (lf 7584194637) (lf 1022421578413490188) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161191059) (lf 3473789) (lf 7231916395095520575514) (lf 14161191059)) (node (lf 31339638579221) (lf 10604183636) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178595529) (lf 963870381587464246) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007267) (lf 124804905287706) (lf 2007267) (lf 2007267))) (node (node (lf 12550660251) (lf 16107217008) (lf 7674737338654227218470) (lf 12550660251)) (node (lf 66524279136309) (lf 1035922479140929580) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311374549144) (lf 117653516222540) (lf 119311374549144) (lf 119311374549144)) (node (lf 69826975096895) (lf 891813887933464632) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 106501) (lf 3309873) (lf 7231952416195958210572) (lf 106501)) (node (lf 56628540153895) (lf 8053800965) (lf 8560226107782356140102) (lf 56628540153895)) (node (lf 1441185969645944864) (lf 983124) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 66527500738633) (lf 9371972927815693402198) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017446539126980612) (lf 3490139) (lf 7010555462912068419604) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 1144013272002838580) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638012101) (lf 1035926877187506228) (lf 15638012101) (lf 15638012101)) (node (lf 7449927759) (lf 846754801915494414) (lf 7449927759) (lf 7449927759))) (node (node (lf 810731505810817156) (lf 100066161770503) (lf 6789194540624220913696) (lf 810731505810817156)) (node (lf 134702859493557) (lf 1035953269224816740) (lf 134702859493557) (lf 134702859493557)) (node (lf 48933972369429) (lf 8855473083357955145782) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131109) (lf 140748226584608) (lf 8121131109) (lf 8121131109))) (node (node (lf 12684894357) (lf 98964972601396) (lf 846773493277622320) (lf 12684894357)) (node (lf 101716906541208) (lf 1035922480617537580) (lf 101716906541208) (lf 101716906541208)) (node (lf 2105553) (lf 1080989262411497548) (lf 2105553) (lf 2105553)) (node (lf 3162371) (lf 1022431477239513148) (lf 3162371) (lf 3162371)))) (node (node (node (lf 139271) (lf 3350935) (lf 720654012013346830) (lf 139271)) (node (lf 2751782949) (lf 1144040758250029158) (lf 2751782949) (lf 2751782949)) (node (lf 46734412161093) (lf 126459138850916) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080992018976014504) (lf 1035953266674679908) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 927828394254614662) (lf 3457383) (lf 1153009475603660822) (lf 927828394254614662)) (node (lf 3288702993) (lf 963872585442574394) (lf 3288702993) (lf 3288702993)) (node (lf 12249124497688531337228) (lf 8855473082258443518004) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 141303419363561) (lf 1022420479438716948) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7896026205551489900678) (lf 94566321848325) (lf 7010609512704666730528) (lf 7896026205551489900678)) (node (lf 34638441930775) (lf 102266124582956) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232641470535) (lf 7896134307331279798330) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800679) (lf 846767996055027750) (lf 8523800679) (lf 8523800679))) (node (node (lf 105014032031887) (lf 100063880069125) (lf 936845485825196080) (lf 105014032031887)) (node (lf 105015911211163) (lf 139650057355316) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859747) (lf 963883575995449422) (lf 1859747) (lf 1859747)) (node (lf 3195149) (lf 140752723623998) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646727) (lf 3227975) (lf 6936804512115580141582) (lf 1646727)) (node (lf 15637749925) (lf 963864888861179948) (lf 15637749925) (lf 15637749925)) (node (lf 98531217785703672605851654) (lf 7600878312461798129716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941731) (lf 138001326563388) (lf 1941731) (lf 1941731))) (node (node (lf 10805715085) (lf 3391859) (lf 8560117995003019984918) (lf 10805715085)) (node (lf 3557187619) (lf 10604216396) (lf 3557187619) (lf 3557187619)) (node (lf 131405532684431) (lf 963870381587398710) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464107209818288) (lf 1022431474689376278) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10805780629) (lf 13825531982) (lf 6936768495413189017636) (lf 10805780629)) (node (lf 135802102669479) (lf 9371756731943835041836) (lf 135802102669479) (lf 135802102669479)) (node (lf 972895731106496662) (lf 1144016568389943354) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 13872496543863466033208) (lf 1022424879364341808) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2617548835) (lf 139646433067015) (lf 7674737348549831868472) (lf 2617548835)) (node (lf 68723570810925) (lf 117660227125306) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074085041039229092) (lf 117653784674388) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326229) (lf 140751447810128) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 286725) (lf 3326231) (lf 140751984681048) (lf 286725)) (node (lf 11476967587) (lf 113258758340686) (lf 1153035866164822072) (lf 11476967587)) (node (lf 103916332548268) (lf 12483231802) (lf 103916332548268) (lf 103916332548268)) (node (lf 65427989127239) (lf 117656066375764) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1253521) (lf 3457357) (lf 1153024868229808142) (lf 1253521)) (node (lf 3020251171) (lf 94568604205100) (lf 3020251171) (lf 3020251171)) (node (lf 127007486189767) (lf 8855256909476329340980) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056431) (lf 1022399588180606988) (lf 2056431) (lf 2056431))) (node (node (lf 14027202705) (lf 3375481) (lf 7674737329858134196246) (lf 14027202705)) (node (lf 92484965266054652776169490) (lf 1026933975342153806) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1071970524325265550) (lf 100063880249398) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958547) (lf 1022405086678351898) (lf 958547) (lf 958547))) (node (node (lf 14564139161) (lf 14362001415) (lf 1153024869706203172) (lf 14564139161)) (node (lf 135802505322647) (lf 9371765739143089799212) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 1080966173472718906) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 138000521216048) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1138823) (lf 3162407) (lf 1153011673955860492) (lf 1138823)) (node (lf 125906229436579) (lf 117656804606038) (lf 1153040264614051902) (lf 125906229436579)) (node (lf 4228358193) (lf 125358150811726) (lf 4228358193) (lf 4228358193)) (node (lf 62129454243941) (lf 131949717749844) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11476770955) (lf 3424599) (lf 140747018584078) (lf 11476770955)) (node (lf 33538393350157) (lf 819754098831573044) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973286981) (lf 1026919677798481972) (lf 5973286981) (lf 5973286981)) (node (lf 8389501005) (lf 124803965763596) (lf 8389501005) (lf 8389501005))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 1153018271965249562) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 1035945572643422294) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948497) (lf 963870381855916086) (lf 16174948497) (lf 16174948497)) (node (lf 2023635) (lf 828750299010629664) (lf 2023635) (lf 2023635))) (node (node (lf 10805797013) (lf 1106040) (lf 7010591507102250238000) (lf 10805797013)) (node (lf 8120639541) (lf 927836089560449068) (lf 8120639541) (lf 8120639541)) (node (lf 52232909938767) (lf 139646433132620) (lf 52232909938767) (lf 52232909938767)) (node (lf 14093884496544365527102) (lf 1044959920468590648) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1220741) (lf 3522869) (lf 8560172032700990390284) (lf 1220741)) (node (lf 10847144912192639614982) (lf 139646433181703) (lf 140750776680518) (lf 10847144912192639614982)) (node (lf 97322144410151951708749891) (lf 126458199326806) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 108807751456828358694338600) (lf 1144031961552978006) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 774698310208405636) (lf 3318163) (lf 1153018271562596372) (lf 774698310208405636)) (node (lf 130303739076749) (lf 963870386419318838) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 963869284357554228) (lf 5302231115) (lf 5302231115)) (node (lf 17114718439) (lf 1022435872199081998) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256777044238889312262) (lf 117658348478550) (lf 7674638256163890004000) (lf 10256777044238889312262)) (node (lf 134702322458773) (lf 126454441377894) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308436063486623764) (lf 9372026953419035902006) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389566517) (lf 846766896543399972) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684796045) (lf 1035926879268028468) (lf 855780692532379696) (lf 12684796045)) (node (lf 33539064422427) (lf 102266661453876) (lf 33539064422427) (lf 33539064422427)) (node (lf 17248755873) (lf 1144040757645852748) (lf 17248755873) (lf 17248755873)) (node (lf 3416479) (lf 1044959920737026108) (lf 3416479) (lf 3416479)))) (node (node (node (lf 204805) (lf 3547567) (lf 7674593210272011567118) (lf 204805)) (node (lf 3825541157) (lf 139646433427463) (lf 3825541157) (lf 3825541157)) (node (lf 97926681115941660810297348) (lf 15436021862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 892971) (lf 125352648048740) (lf 892971) (lf 892971))) (node (node (lf 5435957263) (lf 3342697) (lf 6936768487716607623190) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 102265185566778) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 61029271347279) (lf 98964368982068) (lf 61029271347279) (lf 61029271347279)) (node (lf 132507057856721) (lf 1022435872601735188) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5972893719) (lf 12080685108) (lf 855771896439357472) (lf 5972893719)) (node (lf 93694038668630720082395158) (lf 11543461932) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151174) (lf 9371873833230728282170) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 1022435873809694758) (lf 7986667575) (lf 7986667575))) (node (node (lf 855771900802154638) (lf 1144014369970962486) (lf 1153049059767681072) (lf 855771900802154638)) (node (lf 9224227823600260169882) (lf 117659958689846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731139018789) (lf 113258019897422) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162383) (lf 1044959921273897028) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286727) (lf 3277083) (lf 17181925470) (lf 286727)) (node (lf 8338730055520019054755) (lf 117653516222469) (lf 1153049060304551992) (lf 8338730055520019054755)) (node (lf 8523341879) (lf 688204) (lf 8523341879) (lf 8523341879)) (node (lf 131407277777095) (lf 8322236500) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1646745) (lf 3178833) (lf 882783598598979598) (lf 1646745)) (node (lf 10994520700901422022666) (lf 12483543098) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 127008023109831) (lf 7600896326860307644468) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859755) (lf 1022408384273760268) (lf 1859755) (lf 1859755))) (node (node (lf 1812111379) (lf 3473785) (lf 1153040261929697302) (lf 1812111379)) (node (lf 12148170899) (lf 113260301877326) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434513) (lf 927841584836886582) (lf 62127843434513) (lf 62127843434513)) (node (lf 974899) (lf 828747000475746330) (lf 974899) (lf 974899))) (node (node (lf 50031738707979) (lf 737287) (lf 8560081975002093977638) (lf 50031738707979)) (node (lf 9076653869361651925142) (lf 837764096744439852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865737) (lf 1144016568390221882) (lf 66526426865737) (lf 66526426865737)) (node (lf 1711436586065756268) (lf 140749300523056) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1204363) (lf 3309863) (lf 7231916387398939181068) (lf 1204363)) (node (lf 125906229502117) (lf 1035945568885194759) (lf 891820484667686980) (lf 125906229502117)) (node (lf 4228259873) (lf 13825441870) (lf 4228259873) (lf 4228259873)) (node (lf 62129454243913) (lf 139646433460308) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624270987) (lf 3277145) (lf 7969669061156398088212) (lf 13624270987)) (node (lf 97318390292645) (lf 98966650388532) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047159881) (lf 7896134304032744914996) (lf 7047159881) (lf 7047159881)) (node (lf 16175177901) (lf 1022398488803180558) (lf 16175177901) (lf 16175177901))) (node (node (lf 10182836929063844724740) (lf 3539327) (lf 1153024869035114522) (lf 10182836929063844724740)) (node (lf 93091568007182266614972436) (lf 1144031963700510806) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6107603027) (lf 9371909859828724056118) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 1022421579755667488) (lf 2056371) (lf 2056371))) (node (node (lf 10403094669) (lf 1106044) (lf 828759094768107568) (lf 10403094669)) (node (lf 101717107974313) (lf 1144008871808499756) (lf 101717107974313) (lf 101717107974313)) (node (lf 12913288357382577635406) (lf 117655797940300) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 1153061709118619886) (lf 855787289937690684) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 188423) (lf 3277113) (lf 7305586271203111387150) (lf 188423)) (node (lf 127005875298467) (lf 125352379449351) (lf 140751447769168) (lf 127005875298467)) (node (lf 13624729795) (lf 139652339056726) (lf 13624729795) (lf 13624729795)) (node (lf 132506789388489) (lf 126452159529050) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 87420906365067) (lf 3391845) (lf 1153035863748902932) (lf 87420906365067)) (node (lf 8707655931444491223180) (lf 1080963976731164726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893197963) (lf 98964368736308) (lf 13893197963) (lf 13893197963)) (node (lf 62129856913489) (lf 140754333843470) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985488019) (lf 10604306556) (lf 1153018272367902752) (lf 100615985488019)) (node (lf 9002839869819446395028) (lf 131951999549552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775721043) (lf 927843783054819386) (lf 52232775721043) (lf 52232775721043)) (node (lf 16443547829) (lf 1022425978070679588) (lf 16443547829) (lf 16443547829))) (node (node (lf 846764701211852940) (lf 98964972994612) (lf 882802290296651824) (lf 846764701211852940)) (node (lf 94905178124558541550665770) (lf 117659824472116) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 827491) (lf 139646433427532) (lf 827491) (lf 827491)) (node (lf 3178761) (lf 140754334220348) (lf 3178761) (lf 3178761)))) (node (node (node (lf 335897) (lf 3195205) (lf 7010555459613533536270) (lf 335897)) (node (lf 7046897705) (lf 139646433460231) (lf 7046897705) (lf 7046897705)) (node (lf 1026930679425286276) (lf 16107143280) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909355) (lf 9372026979807314968678) (lf 909355) (lf 909355))) (node (node (lf 3288604689) (lf 3285391) (lf 7969786155846221561878) (lf 3288604689)) (node (lf 131953275011240) (lf 10603888716) (lf 131953275011240) (lf 131953275011240)) (node (lf 100949364581849158054887438) (lf 7896044233139708969014) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 141303419314385) (lf 140754333892628) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3825475609) (lf 12214919222) (lf 891800693458386976) (lf 3825475609)) (node (lf 93696104730988573316399126) (lf 11543707692) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748119) (lf 102262903570490) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 828759095103651888) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805829777) (lf 1144016568389681157) (lf 7969840217733447778360) (lf 10805829777)) (node (lf 8389107771) (lf 131953610063926) (lf 8389107771) (lf 8389107771)) (node (lf 107598678076771388835266596) (lf 1035941172046774350) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293455) (lf 1022435875957178438) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548875) (lf 3277089) (lf 7231790286609372577804) (lf 548875)) (node (lf 55528357437477) (lf 125351037140999) (lf 7969930291925018607676) (lf 55528357437477)) (node (lf 140200551866527) (lf 15435874380) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108608413863) (lf 125352379449428) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1006739467) (lf 3342673) (lf 8560181040999756775438) (lf 1006739467)) (node (lf 12550758563) (lf 14362591318) (lf 12550758563) (lf 12550758563)) (node (lf 8486466157489772093574) (lf 8412553066105004310580) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941613) (lf 1022418279878557708) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3391869) (lf 6789122479731647971354) (lf 10134659219)) (node (lf 12550824099) (lf 125354929586260) (lf 12550824099) (lf 12550824099)) (node (lf 12396716465226540187664) (lf 927841586850152502) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 111830139851395718072385586) (lf 1022424877887946778) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1270064576834265098) (lf 15436128358) (lf 8560136018197622521894) (lf 1270064576834265098)) (node (lf 1515577) (lf 963864884029259820) (lf 1515577) (lf 1515577)) (node (lf 12691900403601361141784) (lf 1080977167783411788) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 14020088513050675347516) (lf 855785090914435128) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597587) (lf 3457325) (lf 792710506539778060) (lf 1597587)) (node (lf 8412526040113556504708) (lf 1144031961552699399) (lf 140750642462788) (lf 8412526040113556504708)) (node (lf 3825606689) (lf 15301640276) (lf 3825606689) (lf 3825606689)) (node (lf 66528037642341) (lf 1144031961552732246) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42334217707533) (lf 3391835) (lf 1153009475469443092) (lf 42334217707533)) (node (lf 103915460059277) (lf 1080962877219536948) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638012103) (lf 9371873829932193398836) (lf 15638012103) (lf 15638012103)) (node (lf 8523751535) (lf 1022408384407977998) (lf 8523751535) (lf 8523751535))) (node (node (lf 99516071190675) (lf 1294343) (lf 1153049058291286042) (lf 99516071190675)) (node (lf 99517816152213) (lf 10604183642) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134467) (lf 1144014369366687798) (lf 14430134467) (lf 14430134467)) (node (lf 9224480056518695862450) (lf 1022435873407041568) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269901) (lf 819754097153851444) (lf 7305757426680649449520) (lf 1269901)) (node (lf 101717040857240) (lf 94566322225196) (lf 101717040857240) (lf 101717040857240)) (node (lf 1777873) (lf 126450683035724) (lf 1777873) (lf 1777873)) (node (lf 1148555360443678910) (lf 891816086956720188) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1237127) (lf 3473723) (lf 6493974567954688507918) (lf 1237127)) (node (lf 1035927981128999046) (lf 1144040757645852677) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1613893) (lf 983130) (lf 1613893) (lf 1613893)) (node (lf 8855486620552901755048) (lf 8322482266) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7600770206283894702214) (lf 3359079) (lf 6493974572352735019030) (lf 7600770206283894702214)) (node (lf 1450033) (lf 102265185206330) (lf 1450033) (lf 1450033)) (node (lf 12249124497688531386436) (lf 1026919679140855860) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488510795824) (lf 1022413882368851988) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6715326495144419672198) (lf 11543814188) (lf 7969822190140798730272) (lf 6715326495144419672198)) (node (lf 34638441930803) (lf 139648580960380) (lf 34638441930803) (lf 34638441930803)) (node (lf 65427317923927) (lf 1080966172667117626) (lf 65427317923927) (lf 65427317923927)) (node (lf 8121147495) (lf 140752723410980) (lf 8121147495) (lf 8121147495))) (node (node (lf 105014166282383) (lf 1144013269854748679) (lf 891809489551409200) (lf 105014166282383)) (node (lf 94905178124557991190806554) (lf 131953475846196) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876195) (lf 113257751412814) (lf 1876195) (lf 1876195)) (node (lf 3293449) (lf 124807321206846) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1187975) (lf 3342661) (lf 7969786151448175050766) (lf 1187975)) (node (lf 15637749927) (lf 837764099294576684) (lf 15637749927) (lf 15637749927)) (node (lf 56630151028807) (lf 17046683772) (lf 56630151028807) (lf 56630151028807)) (node (lf 614443) (lf 131949717815408) (lf 614443) (lf 614443))) (node (node (lf 10805715087) (lf 3457393) (lf 7674674279463350894614) (lf 10805715087)) (node (lf 1466419) (lf 126454441230412) (lf 1466419) (lf 1466419)) (node (lf 114912858267791) (lf 9371783759039157452854) (lf 114912858267791) (lf 114912858267791)) (node (lf 9445818464107210014928) (lf 1022420479572934678) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10805780631) (lf 13825064965) (lf 140748226543648) (lf 10805780631)) (node (lf 105015777091735) (lf 810742496027377708) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 963872583160873018) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 1130506872374657072) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1319065) (lf 125353251864652) (lf 855785090578890808) (lf 1319065)) (node (lf 4094074925) (lf 12482871354) (lf 4094074925) (lf 4094074925)) (node (lf 128108474179749) (lf 113258020143182) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227925) (lf 1022435876628267088) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 6493947545257412608012) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 9060712532) (lf 140750105591868) (lf 88255274378863047984037892)) (node (lf 1144019321196298398) (lf 17046683724) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9076870068535266394278) (lf 126451891093588) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2885902347) (lf 3473749) (lf 1153035863346249742) (lf 2885902347)) (node (lf 26941055131661) (lf 16107421808) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436416071) (lf 9371783757939645825076) (lf 5436416071) (lf 5436416071)) (node (lf 7584194605) (lf 1022424876948422668) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403111059) (lf 3506557) (lf 7305703371390492999706) (lf 10403111059)) (node (lf 33538661834773) (lf 10604216404) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948559) (lf 100061598613558) (lf 16174948559) (lf 16174948559)) (node (lf 2007251) (lf 1044959918455324698) (lf 2007251) (lf 2007251))) (node (node (lf 12550627475) (lf 16107044871) (lf 891803991993270310) (lf 12550627475)) (node (lf 3825655849) (lf 1080958476085723180) (lf 3825655849) (lf 3825655849)) (node (lf 12765696389844703002698) (lf 126450682986572) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 69826438225983) (lf 1022425979412856888) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 172037) (lf 3309875) (lf 1153022669072302092) (lf 172037)) (node (lf 10846928731713944436742) (lf 9060679770) (lf 1153035867104346182) (lf 10846928731713944436742)) (node (lf 1441185969377509408) (lf 1015892) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 66527500738601) (lf 1035945570361720918) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9887797121270329483268) (lf 3539291) (lf 7305703368091958116372) (lf 9887797121270329483268)) (node (lf 103915728511117) (lf 837769596852715574) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564335817) (lf 1080962874132299828) (lf 14564335817) (lf 14564335817)) (node (lf 8523735119) (lf 1022420479036063758) (lf 8523735119) (lf 8523735119))) (node (node (lf 1237015) (lf 113260301967438) (lf 6936768493214165762080) (lf 1237015)) (node (lf 101716973625493) (lf 125354929750116) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610181) (lf 1035927977907241014) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121131093) (lf 140752723378208) (lf 8121131093) (lf 8121131093))) (node (node (lf 1319061) (lf 98964972666932) (lf 1153024870511509552) (lf 1319061)) (node (lf 1531963) (lf 94566322470956) (lf 1531963) (lf 1531963)) (node (lf 1712289) (lf 125352379449420) (lf 1712289) (lf 1712289)) (node (lf 3195139) (lf 972880880249536572) (lf 3195139) (lf 3195139)))) (node (node (node (lf 204807) (lf 3375425) (lf 1153009475066789902) (lf 204807)) (node (lf 3288670247) (lf 8322482181) (lf 3288670247) (lf 3288670247)) (node (lf 55531042054213) (lf 15301804132) (lf 55531042054213) (lf 55531042054213)) (node (lf 909421) (lf 1035953266943115364) (lf 909421) (lf 909421))) (node (node (lf 1187857) (lf 3178857) (lf 7305658333195195957270) (lf 1187857)) (node (lf 7583703085) (lf 102265185321018) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 1035926878395613236) (lf 1695823) (lf 1695823)) (node (lf 132507192074449) (lf 1022421578950361108) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1253401) (lf 1144008871808172037) (lf 7674692299359418548256) (lf 1253401)) (node (lf 31339772698647) (lf 11543347244) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641470487) (lf 927843783860142138) (lf 52232641470487) (lf 52232641470487)) (node (lf 8523800663) (lf 1022420480646676518) (lf 8523800663) (lf 8523800663))) (node (node (lf 105014031999119) (lf 100063880069127) (lf 1153035865627951152) (lf 105014031999119)) (node (lf 9224227824150620029098) (lf 102266795671606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 963883578008715342) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 1022425980218163268) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1187973) (lf 3260743) (lf 7305739393590442262542) (lf 1187973)) (node (lf 12416589993) (lf 94568603926572) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821732469624815622) (lf 819754093865517108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056429) (lf 124807724097604) (lf 2056429) (lf 2056429))) (node (node (lf 11879456909) (lf 3424627) (lf 1153022669743390742) (lf 11879456909)) (node (lf 3959873587) (lf 139648580960332) (lf 3959873587) (lf 3959873587)) (node (lf 1071971074416656582) (lf 100061598548022) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9445818464106941382832) (lf 1022435872735952918) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12416393365) (lf 688133) (lf 7231916400593078714404) (lf 12416393365)) (node (lf 135802102669463) (lf 819749695282135084) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108004270019068054) (lf 8486529196882861523002) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13872496543862660726840) (lf 1130511270421233712) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2885984291) (lf 139647037456460) (lf 7969885253729721565240) (lf 2885984291)) (node (lf 103916399665325) (lf 12482986042) (lf 103916399665325) (lf 103916399665325)) (node (lf 8707908163813707907236) (lf 1026938369496236116) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162391) (lf 140752723771472) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 548869) (lf 3162395) (lf 140752723837016) (lf 548869)) (node (lf 12013838499) (lf 113258758373454) (lf 972878680890736696) (lf 12013838499)) (node (lf 1564735) (lf 12483264570) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 1144031961552699476) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1384593) (lf 3490125) (lf 1153025967741452302) (lf 1384593)) (node (lf 3959791659) (lf 1144008873956327468) (lf 3959791659) (lf 3959791659)) (node (lf 127008023060679) (lf 819754096549871668) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958091) (lf 1022401787203895308) (lf 1958091) (lf 1958091))) (node (node (lf 7674638256168252850316) (lf 3408249) (lf 891795195900248086) (lf 7674638256168252850316)) (node (lf 12282405043) (lf 1035941174596911182) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 1144014369366573110) (lf 1712209) (lf 1712209)) (node (lf 958515) (lf 1022407285701640218) (lf 958515) (lf 958515))) (node (node (lf 7969822190145161576596) (lf 14362402902) (lf 6789194543922755797030) (lf 7969822190145161576596)) (node (lf 135801968320663) (lf 837764093791649836) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882133) (lf 9372026955618059157562) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007675) (lf 1044959919931719728) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1204359) (lf 3211559) (lf 6789194529629104635916) (lf 1204359)) (node (lf 99517413531813) (lf 1026938371710943318) (lf 140750239809598) (lf 99517413531813)) (node (lf 4228358177) (lf 126457662455886) (lf 4228358177) (lf 4228358177)) (node (lf 66527500755045) (lf 1144046255204073556) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13624254603) (lf 3178841) (lf 1153049057485979662) (lf 13624254603)) (node (lf 33538124849165) (lf 837768497341087796) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028805) (lf 98964100186164) (lf 7047028805) (lf 7047028805)) (node (lf 8389500973) (lf 1044959917515800588) (lf 8389500973) (lf 8389500973))) (node (node (lf 1220629) (lf 3441023) (lf 7010591495007622332442) (lf 1220629)) (node (lf 33538661720085) (lf 1080981568917209174) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080978823360086160) (lf 8855401025763917086774) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023603) (lf 1022418281220735008) (lf 2023603) (lf 2023603))) (node (node (lf 10805797005) (lf 1015813) (lf 7305739412282139934768) (lf 10805797005)) (node (lf 8120639529) (lf 94564040474668) (lf 8120639529) (lf 8120639529)) (node (lf 69825364451415) (lf 1026938369496236108) (lf 69825364451415) (lf 69825364451415)) (node (lf 115457101795695841518534718) (lf 140749837197368) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1351813) (lf 3408183) (lf 1153035863212032012) (lf 1351813)) (node (lf 100616656707747) (lf 139647037456474) (lf 1153049061244076102) (lf 100616656707747)) (node (lf 13356277955) (lf 131955757547606) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404901) (lf 1144031961553010774) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1215980696489771014) (lf 3342687) (lf 6936804515414115024916) (lf 1215980696489771014)) (node (lf 130304812884109) (lf 100066162065462) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107537483) (lf 963869284625989684) (lf 6107537483) (lf 6107537483)) (node (lf 16040911055) (lf 124804099981326) (lf 16040911055) (lf 16040911055))) (node (node (lf 100615985504407) (lf 10604306522) (lf 7969786161343779700768) (lf 100615985504407)) (node (lf 6936804533563976614036) (lf 126454441410662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308434414017740820) (lf 100063880609846) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852564565) (lf 1022420480512458788) (lf 7852564565) (lf 7852564565))) (node (node (lf 1220749) (lf 98964972961844) (lf 1153025970023153712) (lf 1220749)) (node (lf 34638576115739) (lf 12080218164) (lf 34638576115739) (lf 34638576115739)) (node (lf 17248690337) (lf 131949449314380) (lf 17248690337) (lf 17248690337)) (node (lf 3514795) (lf 140750105632828) (lf 3514795) (lf 3514795)))) (node (node (node (lf 204817) (lf 3359043) (lf 747675609777618958) (lf 204817)) (node (lf 7046766629) (lf 139647037456504) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115943860034904068) (lf 15436054630) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 909411) (lf 1144039658134372452) (lf 909411) (lf 909411))) (node (node (lf 2214731789) (lf 3359083) (lf 7231916392896497319958) (lf 2214731789)) (node (lf 132503030833321) (lf 102265185599546) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232238784527) (lf 1144013269855305780) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507057856689) (lf 124804502634516) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214797333) (lf 12080701492) (lf 1153025968949411872) (lf 2214797333)) (node (lf 93696104730989123407855654) (lf 125355869110316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 963872580610719802) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783975) (lf 124805710594086) (lf 17114783975) (lf 17114783975))) (node (node (lf 1318945) (lf 927843783054671879) (lf 7010609525898806263864) (lf 1318945)) (node (lf 1548349) (lf 12214550582) (lf 1548349) (lf 1548349)) (node (lf 64328208785445) (lf 1144027563506221134) (lf 64328208785445) (lf 64328208785445)) (node (lf 3211535) (lf 140752723673156) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548871) (lf 3178785) (lf 140753059471464) (lf 548871)) (node (lf 1351717) (lf 117656670355540) (lf 1153025970828460092) (lf 1351717)) (node (lf 69823216705591) (lf 14362001484) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407277777063) (lf 139646433181780) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1646761) (lf 3211601) (lf 1153029266276384782) (lf 1646761)) (node (lf 11611234467) (lf 1294412) (lf 11611234467) (lf 11611234467)) (node (lf 7896134315035445444742) (lf 837768492375031860) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056363) (lf 1022413881831981068) (lf 2056363) (lf 2056363))) (node (node (lf 5570207763) (lf 3187075) (lf 1044917583902130198) (lf 5570207763)) (node (lf 12550856883) (lf 1144027565653999694) (lf 12550856883) (lf 12550856883)) (node (lf 62127843418185) (lf 8412643139197063512118) (lf 62127843418185) (lf 62127843418185)) (node (lf 811091) (lf 1022418280818081818) (lf 811091) (lf 811091))) (node (node (lf 1270046982567772170) (lf 1106010) (lf 1153018272770555942) (lf 1270046982567772170)) (node (lf 9076626847213796245654) (lf 837764097012875308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865689) (lf 113255335444556) (lf 66526426865689) (lf 66526426865689)) (node (lf 14020088513050675347516) (lf 140754334122032) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1335435) (lf 3326247) (lf 7305703363693911605260) (lf 1335435)) (node (lf 6641602578041397330052) (lf 1080981567373705302) (lf 8560181070686570725444) (lf 6641602578041397330052)) (node (lf 4094107697) (lf 139651802185806) (lf 4094107697) (lf 4094107697)) (node (lf 62129454243881) (lf 1035945568885227606) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624369291) (lf 3293529) (lf 6493974571253223391252) (lf 13624369291)) (node (lf 103915728511147) (lf 963869286907691060) (lf 103915728511147) (lf 103915728511147)) (node (lf 13490512069) (lf 927840485325258804) (lf 13490512069) (lf 13490512069)) (node (lf 15906676909) (lf 1022399588314824718) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182981044251920580612) (lf 8926461959) (lf 1153035864151556122) (lf 10182981044251920580612)) (node (lf 101716973740197) (lf 125354929586266) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933395) (lf 1035927976699183158) (lf 5704933395) (lf 5704933395)) (node (lf 1859795) (lf 1022424878290599968) (lf 1859795) (lf 1859795))) (node (node (lf 12684845205) (lf 17046741118) (lf 8560118009296671146032) (lf 12684845205)) (node (lf 101717107974297) (lf 963864886579478572) (lf 101717107974297) (lf 101717107974297)) (node (lf 1576312102422495310) (lf 117656066375756) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 9445881521099734106302) (lf 1022421581634715708) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 319495) (lf 3359035) (lf 7674521152677973508110) (lf 319495)) (node (lf 819747502366670982) (lf 125352647884805) (lf 1153049061915164752) (lf 819747502366670982)) (node (lf 14161600707) (lf 15301640282) (lf 14161600707) (lf 14161600707)) (node (lf 132506789388457) (lf 1144040757645852762) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 113810124972175) (lf 3424613) (lf 1153040261795479572) (lf 113810124972175)) (node (lf 8707709976289488486540) (lf 100066162311222) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 113263322349706) (lf 1144013269855060020) (lf 113263322349706) (lf 113263322349706)) (node (lf 62129454063665) (lf 1022405086275698708) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118208171532435) (lf 139648581017726) (lf 6936804522011184791584) (lf 118208171532435)) (node (lf 9002857884217955877012) (lf 1144046257351671920) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587207) (lf 102260219150394) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443539636) (lf 1022431475628900388) (lf 16443539636) (lf 16443539636))) (node (node (lf 88521357615255) (lf 98965107212340) (lf 1153029268558086192) (lf 88521357615255)) (node (lf 94905178124558541550665754) (lf 12080332852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843875) (lf 139646433460300) (lf 843875) (lf 843875)) (node (lf 3211529) (lf 1022424880303865918) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598041) (lf 3227973) (lf 7231916388498450808846) (lf 598041)) (node (lf 11342766245) (lf 139647037456508) (lf 11342766245) (lf 11342766245)) (node (lf 125357547602052) (lf 139654083887216) (lf 125357547602052) (lf 125357547602052)) (node (lf 811083) (lf 126452159676518) (lf 811083) (lf 811083))) (node (node (lf 5436088337) (lf 3375473) (lf 792716004097916950) (lf 5436088337)) (node (lf 131953275011216) (lf 117658348077132) (lf 131953275011216) (lf 131953275011216)) (node (lf 114912858300615) (lf 837769592289312822) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419314353) (lf 1022405086409916438) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5972959257) (lf 12483338298) (lf 936836689732173856) (lf 5972959257)) (node (lf 105015777091763) (lf 11543740460) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804250415303) (lf 1144016568389894202) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 1022418282294476848) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319071) (lf 1144016568389681159) (lf 846777891324133432) (lf 1319071)) (node (lf 33539064504365) (lf 12214796342) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307766132933) (lf 1035941172315209806) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326223) (lf 124807858077766) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286739) (lf 3326241) (lf 1153002877862707212) (lf 286739)) (node (lf 55528894308389) (lf 126452897726548) (lf 936852082894962748) (lf 55528894308389)) (node (lf 140200551833759) (lf 16107044940) (lf 140200551833759) (lf 140200551833759)) (node (lf 131407143297191) (lf 125352647884884) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812045835) (lf 3375445) (lf 1153030365788028942) (lf 1812045835)) (node (lf 12550758539) (lf 1294426) (lf 12550758539) (lf 12550758539)) (node (lf 8486466157489704943750) (lf 8855274923874838855732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194661) (lf 846753702403866636) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403094675) (lf 3416479) (lf 6789194537325686030362) (lf 10403094675)) (node (lf 12550824083) (lf 126454441230420) (lf 12550824083) (lf 12550824083)) (node (lf 12396716465226405969936) (lf 927841587118587958) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023669) (lf 1022425977399590938) (lf 2023669) (lf 2023669))) (node (node (lf 10671579283) (lf 15435874311) (lf 1153024869840420902) (lf 10671579283)) (node (lf 3825655861) (lf 94564040409132) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 113257751363660) (lf 14564384969) (lf 14564384969)) (node (lf 1711436585663037500) (lf 1022421581366280248) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1597603) (lf 3522861) (lf 1153018271025725452) (lf 1597603)) (node (lf 8412526040113757855876) (lf 1144031962157006934) (lf 7969930297422576746566) (lf 8412526040113757855876)) (node (lf 1441185969646010416) (lf 15435874388) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 62129454227529) (lf 8486529212276024311894) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9887652990688889487364) (lf 3440987) (lf 6789194534027151147028) (lf 9887652990688889487364)) (node (lf 103915728511141) (lf 98966650683444) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399365) (lf 963869282075836468) (lf 14027399365) (lf 14027399365)) (node (lf 7584211023) (lf 828740403405979662) (lf 7584211023) (lf 7584211023))) (node (node (lf 12147925139) (lf 1294471) (lf 1153011675298037792) (lf 12147925139)) (node (lf 103916265447589) (lf 10604216410) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 8486529194683838267446) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 124805307940896) (lf 2007157) (lf 2007157))) (node (node (lf 1548443) (lf 837768495663366196) (lf 7674692308155511570480) (lf 1548443)) (node (lf 833265998702641304) (lf 1144008871808548908) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2105561) (lf 139646433181772) (lf 2105561) (lf 2105561)) (node (lf 17249067249) (lf 1022425979681292348) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1368199) (lf 3506491) (lf 7305631307199385174030) (lf 1368199)) (node (lf 1035927981061849222) (lf 1144040758115811430) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412128323) (lf 1015898) (lf 46734412128323) (lf 46734412128323)) (node (lf 1049465172316979368) (lf 139646433427546) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 927820697673220230) (lf 3408231) (lf 6789122477532624715798) (lf 927820697673220230)) (node (lf 3288703017) (lf 927843788423544890) (lf 3288703017) (lf 3288703017)) (node (lf 12249124497688531386380) (lf 1026919679409291316) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312605488242360368) (lf 1022418280415428628) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7895918115861830975622) (lf 11543830572) (lf 828750298675085344) (lf 7895918115861830975622)) (node (lf 31339772796967) (lf 98967589650476) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232775720983) (lf 102262903504954) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 1022413883576811558) (lf 8121147479) (lf 8121147479))) (node (node (lf 87421577519247) (lf 1144013270459334708) (lf 1153030368069730352) (lf 87421577519247)) (node (lf 105016045559963) (lf 12080578612) (lf 105016045559963) (lf 105016045559963)) (node (lf 1892579) (lf 113258019848270) (lf 1892579) (lf 1892579)) (node (lf 3326217) (lf 1044959920871243838) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1253511) (lf 3162439) (lf 792711606051405838) (lf 1253511)) (node (lf 11879653541) (lf 94568603811884) (lf 11879653541) (lf 11879653541)) (node (lf 56630687948871) (lf 6863008549512073887796) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 1144046255204171888) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879456911) (lf 3482023) (lf 7969822184643240591382) (lf 11879456911)) (node (lf 3691421747) (lf 131951999451212) (lf 3691421747) (lf 3691421747)) (node (lf 131405666967695) (lf 927841584031563830) (lf 131405666967695) (lf 131405666967695)) (node (lf 9445818464107210014896) (lf 1022424877619511318) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12416393367) (lf 13825515598) (lf 1153049058693939232) (lf 12416393367)) (node (lf 135802505339063) (lf 8855247897879028072492) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 102262635184186) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164312) (lf 855780692867924016) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1319057) (lf 8053686277) (lf 1153025970560024632) (lf 1319057)) (node (lf 8389107765) (lf 113262180548666) (lf 8389107765) (lf 8389107765)) (node (lf 134705543946405) (lf 1144027563506466894) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277077) (lf 124808529166416) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 6493974566855176880140) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 139646903238740) (lf 1153049060572987452) (lf 88255274414891845003001860)) (node (lf 139650796044446) (lf 13825114190) (lf 139650796044446) (lf 139650796044446)) (node (lf 9076843046387410583718) (lf 126452159529044) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5033385995) (lf 3490133) (lf 972855591146553358) (lf 5033385995)) (node (lf 24741897609229) (lf 1294456) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973286983) (lf 927840484519936052) (lf 5973286983) (lf 5973286983)) (node (lf 8389501029) (lf 1022425976460066828) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013723795) (lf 3539325) (lf 7674638252865355120666) (lf 12013723795)) (node (lf 29140480991253) (lf 139648580960340) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448465) (lf 100063611879478) (lf 14027448465) (lf 14027448465)) (node (lf 2007219) (lf 1022407286104293408) (lf 2007219) (lf 2007219))) (node (node (lf 12550627467) (lf 16107233392) (lf 936839988267057190) (lf 12550627467)) (node (lf 3825655833) (lf 94566053675052) (lf 3825655833) (lf 3825655833)) (node (lf 12765696389844703002650) (lf 131948912214092) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544902529118) (lf 936849884207251512) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 303109) (lf 3375413) (lf 1153024868095590412) (lf 303109)) (node (lf 10847144904496058220550) (lf 8322236421) (lf 972886377472131142) (lf 10847144904496058220550)) (node (lf 1441184869865881632) (lf 17046683732) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 66528037642313) (lf 9371981935014948159574) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9731940491) (lf 3162463) (lf 7674638249566820237332) (lf 9731940491)) (node (lf 130304812916909) (lf 100066161950774) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638077641) (lf 98964100251700) (lf 15638077641) (lf 15638077641)) (node (lf 16175194343) (lf 1022424877082640398) (lf 16175194343) (lf 16175194343))) (node (node (lf 10256632912558071889926) (lf 10603888645) (lf 7010555469509138186272) (lf 10256632912558071889926)) (node (lf 134702591025317) (lf 125354929782884) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 1035927978175676470) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131061) (lf 1022408385884373028) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684894349) (lf 98961684070407) (lf 7305766433879904206896) (lf 12684894349)) (node (lf 34638710399027) (lf 1144008871808794668) (lf 34638710399027) (lf 34638710399027)) (node (lf 2105505) (lf 1080990361923141708) (lf 2105505) (lf 2105505)) (node (lf 3227907) (lf 1022435875286089788) (lf 3227907) (lf 3227907)))) (node (node (node (lf 335879) (lf 3408193) (lf 1153011674090078222) (lf 335879)) (node (lf 3825541159) (lf 9060712568) (lf 3825541159) (lf 3825541159)) (node (lf 55531042086981) (lf 15301836900) (lf 55531042086981) (lf 55531042086981)) (node (lf 893027) (lf 9371981942711529554020) (lf 893027) (lf 893027))) (node (node (lf 1140973581) (lf 3211625) (lf 747680007824130070) (lf 1140973581)) (node (lf 62125695672337) (lf 1026922980225876026) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535523139655) (lf 1035926878664048692) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507192074417) (lf 1022424877485293588) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1677910037) (lf 1144008872278605868) (lf 7969840204539308245024) (lf 1677910037)) (node (lf 65424767508519) (lf 113261241024556) (lf 65424767508519) (lf 65424767508519)) (node (lf 65427317907527) (lf 8486430117691059191866) (lf 65427317907527) (lf 65427317907527)) (node (lf 8523800631) (lf 1022424878693253158) (lf 8523800631) (lf 8523800631))) (node (node (lf 720663361889681550) (lf 1144014369366392837) (lf 972874282844225584) (lf 720663361889681550)) (node (lf 9224227824150620029082) (lf 12214435894) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930430971973) (lf 963883578277150798) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260685) (lf 1022431477776384068) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1253509) (lf 3293511) (lf 7674674275065304383502) (lf 1253509)) (node (lf 15637815465) (lf 1035922482899238956) (lf 15637815465) (lf 15637815465)) (node (lf 98531217821735768226848774) (lf 7896026217641687826484) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941707) (lf 127558583541864) (lf 1941707) (lf 1941707))) (node (node (lf 14026940557) (lf 3473779) (lf 1153024868766679062) (lf 14026940557)) (node (lf 3691405347) (lf 113260301549646) (lf 3691405347) (lf 3691405347)) (node (lf 936862535504150670) (lf 1026920777310109750) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9445818463007429755056) (lf 124804636852246) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14563877013) (lf 1089620) (lf 8560081973902582349860) (lf 14563877013)) (node (lf 105015642841239) (lf 7600878308063751618604) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076770979996205891734) (lf 1026922977944174650) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496542763149099064) (lf 1022431476434206768) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2886000675) (lf 113258758045774) (lf 891813887597920312) (lf 2886000675)) (node (lf 12685107381) (lf 125356808634426) (lf 12685107381) (lf 12685107381)) (node (lf 9003056068993060733092) (lf 1035945568885194836) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211543) (lf 140754334384208) (lf 3211543) (lf 3211543)))))))
set_option maxRecDepth 524288 in
private def p37725 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x213e3c0884e8f2b1d0434f878112261e529dec7410d3e1e3e3c0878e906b23dc41a53bb8992496a9dcc6c30a3a140a92cd25908714ede403818e8f231e043c842af855e1a4a9dac6c30a3a1bea9d9c41327254b2e29885a70b3d213e3c792cb109d222e47b888aa763102c4b753af8b4e1e7a9d6c91f0f9210da97fc78125fe1e3a9bec53f26f94eae2b58734a7530be419453978086011c9cb48d1808a011c18483ff069d210e19488d111ee210a9d3c28707d64b429d2c83f06514e8e17b839706cd4e8634486faa73f08647a3539d84b63da29bcd37900e54e6e039937901794e66361851d0de94e5e1488ffea72b01f404082eaa7271b043d753918d7e18729c7d20d230617948fc538da50e21727ffc40105a13fa647b88d09d573ffc7f484d31d554e2e35c86088fa3240c3e88072a71322540f4885b102d4d5628a935500e54d5e039935704354e1e3a0869f0b9a0d341a5820f07ce17ac3c79385919e242c48c538382ee02429c0c8a70ffb243c3fe537f83024d7a47dc91711f61c523e9c7d300e54dae0f4936b10014df69be812f11521fce48887f2a6fb12942ca537b80e602dc9bcd3650f9d4dde08581408fb705e40aa4195832a1f6a9bac52501214dce2058c74a6e30da449388499216212247ec90b11fa1c52455c90311554dbe40787e5921e1f929b6c8ab26d7240c4094ddfa6d6377c719536b8b4e16ac6f25369881610346795367911e4d9648887daa6c7054c1c7536183064d7e0808090a6bb040c048535b81860b3a64ac3f707da32529acc073043a4d5e40d87ce8fa71f4c09788ed0fed4b1603992c511594d563e8890311214d4e13e82ea903b240c40e535194a2294c048534f8f121e2c20f534d81f202429a5d259086d4d260c280909bbf16a46ef5347850e0fcc1e85345a4b61d0c331878ca687066c930c40124c1216642c886511794d063c487670d8a1eba99fc787081e4c3a452c90b11494cf608280909243219442c48db91ee236a427c921109e1e863c187a10e1a0f3299dd28712254ce633e8679082e194a968c78708124b4299bc75b0d721e7a99ac4770c114cce13e83baa66312ec048532f83d2063c4078807921e201a996c81526574b1403953298766482a993c5310acd4c9630a865691d71ad43cf467791d619da991c6c10f594c863b487aca63f11dc92249158f021d743d147c58f8a245298ec5090da94c6e18792d8a5c31e1426386a525c14c660cd930c9167248c45947a58f061e9298bc6bd0f494c5636087b2a62710ec988c915122e217a987c75f0f454b4e3c5830f25a54c363c5830f08220f7a985c78b082a1ed2177c27f05d50bb6177808705d94c263b8815307254c1e3a185818d4a4c022bdc5810e4a15ea982c6c30d254c0e26684cb00714c063c1878d25ff4b5c97ec7830eb61ae43d052fb8bae1b1c246876d0c41239e3a18cbe8f2f1a943a187968f971f2c47386769177175c2ed82508f8f1f1c45d52f98d4a4bde2d4878325ea1e3448987cb1166248443152f58b52132435e87830e021c143cf92850b394bce48b88b4a5e31e7c942d2851169048e0578451024600e2977c2dd0da54bb62ec85db00714bae3ae85ab0f3d221647b8884a5d306840d18038a5cf1b4c972c915122e23c2971d25711dd4b8649287c5116a24843e589130f1a1c142ce52df8d6a4b763c187a0a5b7175435792a8a5b31dc40a9838ca5af4b2c49052d58e66160a46cc90b11b14b4e20883dca5a30bf41e6479f8f061e7a967c18507754b3645992cb9246244a964c0db01b200b40428156a58f045409d424f80ae093a962c8ed0fa54b0e189873502420e32960c4470921183e02b860f04a10d46023826f040608ca1a3c3470e3e0d4295fc05704e2093a95ec37707714aee3f98195922220420c9c1950022064a95cc0090016063a95bc30907b94ad60aa877102ad4ace183838ca5631c9c3998578a55f01140be8090a54b185425a92a48c2f175c30b8692a55b080c11852ab80ae0a3c12852a98f160a4434952a580ae4a92953c05704e60242952c253006e124a951c059096a02428bbd1770d9e45c2950c2bd05e54a7e2eb87890ece1cd294ec1a503520d3a94dc1b9037e0d3a94cc6ef0772023432c5297897e1bb432c481b9222206a949c26f25254a56009800104361a8c10f529380ae080c129529180ae09c412a4877921e21da947c4bf01214a3694487952517244c3e5884f11f20f343388714a513197c3328715079a23f44858852a50f248c42752858f8a2492941c22d059949a62e687490d4649a2940c397087149fe0a9857ca4fb0c241a7527b916614b422f87cb112e150a2fcc5d50bf149e640089030fd149de3b88734a4eb083c16a82a890c71e0c35e84c90f3e1c2c2ce47c98f92218a939c7930cca0f32938c7450d4e0fec3c7526b8f0649c2428c78324d61f2c489926710a21f1449292718f461e94380865d0f1d499e1e7870724cd49be492926d922e2142935c783109e24841e7870d0f4549a610c85eca4cf0f44332878ea4cb12ec32c52638f0622cc45a87cb0f8a244c492878d0cba1e7a930c29107c123a61878420876b19dc492891711d10ece1da808b0765497e39c86a50f1d497639f83a50ef5496e3c2852d0b39496642e92579246248292ac6a707f21e4a329c76b0f691946328808f0ca5) (ReplayFast.packedGroup 6 0x1674a29c66b0f3d5146900855921f9513e31185850eed513696b878ea897081c1175449913e2472a23c447091d51163c7933b079d510e22f854309aa5106442889ca87f1cec2988587271550f60da8106a87709d41275439a5e61672a1bc46110ea01caa1ac90b28671ddca18c8c9120950be1ca8348a717117c9c5542d8152034aa15c7c5120d50a639d86270ef1509e14883e2a84b0a0432c5423918a22daa10c3ff07c5507e3e7882d047915962b288a5116d507613087d0a8370be41e754198152036a9e5d3cb23c5505e31393478d424d1a9c5d38b24fd50561168348a8272494979927ea5934b249295411a59a1e3aa07c6a70f1d244697987c51221503601880d2a817050c3fe87c2a81302a406a54078bd250162a19403913e234aa00c6a50f194ffe39c93faa7fb161c92853fb8d4a4fcc966878ca7f303e406c53f78d924c829fac27f01214fce29893eb898e16729ebc4730c114ece13f8654a73713242ce538b8a86226c45b5387806a05529bfc11d02a94dde2bd85790a6e05529a3c45f0bd14d162ea85f90bfa1c643a682770d260ab4117533584fe1962987c6c90f59222644488a50ac94b2e07b80d889ff1a1c27f51a1a342181c92052c9a4161dd492852a1888e124a94cc7bb0f854a262c38776a4ff131c92d527380764e6a933c781270d49563c0928c92471e04939491780a64faa488c781268919863309288921f1e04933490b8ec24cd2484c27d2531218e2d488629207173c9eb49018ee249fa47fc789276523e6026937691ef173c9c548f584fa4dfa476c783259523963c3934691c71e0492a48e180aa4b2246ac783261d233e07e92a087a31e1c1e845e98b9a17a2096c03d025918262e78608843b00fc10e421f807e087a10dc03f0435118e020846288c3010423044658082119205dc03b017502de01d80b6817300ec05c40bd807602f20a1c04d028505060268140828b01340a2413f809a04fa098c03d0261031e02580c68193012c06440cb8096032a11fc04f047d09060278240847b013c11e4245809e0912099c03d0265119e02084668487013c121412f807a04ba23dc05108f511f6028847c88f3014423c448180a2120223fc05108fd1e8e3c187a28c17173c3054899922e2262466c91711991f5e49187d68fab248c3ea48c992462352451c92311451f0647687c090e323b4438482b91da20aa40fc8ed103d1f7e47687de907323b441c47eb91da1faa449c8ed112521f6476887c8f7f240c3df487b92062382437c90310dd20a648188289003240c40047f592061fd2432c90310f521164328844906f219441b44459192111244fc8c9113d221e46488868cef23dc33b48c791ee23d2462c90b1211210648588409137242c44d48bf9216233a42dc85b118d21d642d88749163216c472489590b622c2440c85b112921b642d8880860b23141824869918a238a41dc8c5107520b6462882c9043231441047bd92221ef2433c91110d920264888808851b243c14647bb921e1eea41ec90f117d209648788248e2b240438a483191fe1c523ebc8f90e29111643484448fab219c2224305907a0c12146c831051901ce3eb80728f9f1f5403947cd8f9e01ca3e1c7cd00e5006e3e1801a8f831f0400d47bf8f7e006a3dec7bd00354fc622f86a10e8e136405982d1041e17b245ac925122e22d42d153178f064c5a1e6c78707990f563c383d4879f1e1c1e743d38f0e0f4a3c6c7810f191e4e3c08792a4bf1e0492f47a78f061e9a2d1c7850b4516763c2859c8b3f1e142cf45a18f0a16822f5c5cd0bd517b62e685ec89df016427747db80aa1f6a9c9c78927254e462eb9390a4c31e2c93053438f164d0a98ac78926294c8e3c49322a6431e2499052b580aa4ad2307c2710c1d4fbe137824ea58f011496352c180b24b02975c6bd25d54ade3c592b6a55b09bc95652a584ea4a9294bc281252d094602b825084a7015c129425780ae095a249c0590925125e02c849689230164248448f80b2123a24ac05909291ec63c487b08f5f1e243d747b38f121eca3d6c7890f591ed63c487b48ca71e24329425580ae0952118c04704610f963c583e4841b176c10644538bb2114a06bc05301ad036e02980da8c43175c310415780aa055a0acc05502b1056e02a815a81b3014c06c40d380a6034a06ac05301a9031602180c48277011409d415580aa05522fdc5d50bf517fe2ea85fe8c3f175c30f461d8bae187230dc5d70c3508be023822e846f011c11b4233808e08ca11ac047046911ae024846a88df0124237446d809211b2238c04908e10f763c583dc87bf1e2c1ef43e18f160f821f1c78b07c549c63c092708bfb17542fe46018baa18029eac78127a94f463c093d0a787011c9e148bb80ae22ea9f6c2a5054240923ddc7bb00354fae06980ab27d302b434953e780e604b43f987cea41b18ac1d0920ca7cb31b416e8b6ea7c7124c2ec844f0e694f8639a812527b54f7e3468297052a1cd49eec5350a6e00e29edc68d27b54df60b5804126f94f6e34580b125d94f668b091f1086a46f29ebc6b90c1513be277844d09214f563c287871af14f4e187841126114f463c287831cb14f3e02c857aa79b17342e78e5ca797482c21a9174a7931ae463353c7899a034405853c5830a0ec29e1c079005208ca9e0c05500ae0e4a9dfd2571195)) (q (ReplayFast.packedGroup 6 0x5354b1085830c421f6c13a8033049d458e1339358a2a745148b1842922a550d635b85cf0c5650d2b13c17702b55896a15877a9193232448956239236231c3685621891a1db42bc561f8c561b429d7c75d275d587635782ceac3718d43bb54d98f165362b0cc40d25b9585e13b82eaac2b054c2bd56138eee50c43045611a5ba19b41e6560f9082231447e832b0a761deab06d2ef2c171de4b04c8c511e54ea61d293a8ac0f0c3c1ee52ef8d3a4bbab02c671079623eab01c6470d7e1bd2b00c1f10b321722affc6c1264157f63ba8542abf719dc41855f9aa264b72a45d54905ee522aafbd45f08d6111c2bc55f59fd222e2af9d5ef09b157c62f484d52bdf221c46955ed897611c2af5c2f70fad4e361d08409274e4e3421b55e9860e1cd2af3c2dd086d579614383ccabc71dbc39a542f9252249c7f488c50bd61de4107942eabc31c9c1a448cd919a23c2aefd51d124d577631a85eb2bb21de2aedc6350bd157664668906abaf495c96e55d5861a04dc1a555d38e8a57461f8878ea93f1abca4f55cf8e861e32ae6c157082e0562ae5c325043557260ac95c78242047c39a55c588f21fbe43687eeab8700bcae0c0f52b7f074406955bd82f215c40ab55bb821604c2adcc0ef2712144aadbc315052a0f8aadac607047d56ce35785faab6305dc1398379076d56be3fe813eab5b00ec07587c28bdf17bc23655ab830203d499855a9867a04eaad3c4c10cae180432c95a58d56195aad1c5b70b6a1beaad0c74d0c01140e436880489ff13fc281559f8d8a1ed241dc7cf10760b929acc04f007e07ec9ac823f104a20643e18637043955f6abe8818ab3b1184acdc8750fc556660479516a9e3022ca785597827e005c11e559585360bb2ac7d58f025d564e25a8494ab2349042b0910cab1f21d43fd558d90ba10e29acc03f0c5a18949ac558b90360872aa6c6992a99562625087d0ab0f023c1785281a5024c44ac2c6992b071d1496ac3f70f1d0e463b8815325aa4c221c4c3910e4e0e22ac0c16b021615640a1557f80560242abec825047d55060799540aaf7042c0975579840e08ca3fcc5f304651f86037806b00e2086c41087f90fc255de0968011016d55d640f821caae70df41b88734aae320743ee80b6aadf17d4236556d821a04baab5c0ab01ad55a63ff87f3025d559e085812f0fe21ff447c5565843e558e12088251031558641087f8aabf0d740fd8240aaaf0254aab555da6ca1f9aaadc12d2a020502aabc0c92aae1f9aaacc11103220504400880aaaaf4d9405c40d5814203cc06a47a1a4ae4a1c3d055558e621c8c1c748558f0e554c33b885512521e82aa9c7090e22554696e926fa4de0f32aa7c27704655536973878caa9709e4118554985ee0e5c194533180924cc2aa3c4a901de4d52aa2c78b16e61e2caa28b7999360fac5bc55458f16550e1fa83e9171d550605080c4aa7f150c44c8906aa3b23143bc546d8b4e51b25c6d51d171954f6298852b1c1954ee32e92dcaa731f5c482553785fa4952a9ad3850bd154ce38683ccaa63044409f552f81c603848a2552d82fa0ce41dd552b81360322a94c0ef01ca4152a93c4a90946472aa92c17d069d548e1a983b8a69f03dc9a78916aa430dd40ad551f82ee0ee25c6c3ed171954761fc83eb1b11546e04280d2aa334f742be5517811a0ee2950c4af254154563ad92fd2852544e4628926aa2307ec10d550f857208c2a86c0f705d52dce1fc83ed07ee2dcaa85c29107c154260ba815aaa0f03d406c55058d8e09343105503825a54063f987fea9ff210419554fd85ee5272a7dc7390f2153e61ef83e10e4e1a243d754f7861e104c1ef54f58d425312a79c7df0fed53c604282f0a9df113c29c54ed898e1362a75c7530f4553a60c483e2a9cf03ac28b9367017553963528792a9c704740ab54e1872e0bdc1b454df852210041ee54dd925624743d287a30cba1c043c654db8d120f92a6cc30f0e69535e3a994b4a9ab1b1c3b6848d0c35534e260865aa9a308643a485eaa99f0bdc47e54cd8e861e42a65c75511f95326332878ea98f1d3439a54ad88260c3c3b594ad0f5d2e763528b9ca98b117c2f654c3845a0d3aa60c421293552fe1ff92b6a9370ffca4d528187ee4a02a5ec27705e152ee1d0877aa97337cc2468e6aa96f4c0c34954158e9a5052a5ac78d25ae1e8aa59d3df07c5521e3d887b30e4e521aa30c6c728c152c63a685f8a95f19bc2ce54ad8d1252ae1f281b707b952a60508038a94f1db431054a58b0e150aa51c6a5282152860b98154a93f08b42fd4b9d8d4e2e72a4ec5cf0ec623f2a4dc30907bd5266462877aa92f1ce43a18e22a92b1f5c48954938fa21fa2a48c691059d3806298852d1c01523e17e83cea91b05e40ad548b908a1c52a44c27304a9521e34483dca90b06041dc548386120d2aa13c401284d520609381cca8ff05d40aa547d8fe61f32a3dc22d0d5e1802a3cc6630f1951de1f5828707a151d64628852a8e714ac2a1547186121cd218dc89b118a23f42a2831b0ef551be3e3892b0f4551b63a9873924c551ae49294698f8a1e32a33c69f0e821e32a32c291256d518e2969452a8c3123427e545f889611aaa2ec7670d8a1eb2a2dc6a707f21e3a931d2630b3a198c335878d25ae1e7aa2cc74b11f9514e3a1891124c616744929452a8af21944485455a4ae) (q (ReplayFast.packedGroup 6 0x9e42fd556782be559ab60c0850112166a003c87d2656001c23c56bf83d24aec097528f820a4a3ab5ec4b708d55aee04d80c6ad7310b42138f72ad6f5adc7b984351f255ade21884331edd5ad605492ecad571a34b5556b380aa015caaa56b1ad622ba42048ad2ad63102c2068abcad5f3b447a18f93064e3b5ab56c0e11d855aae1688ce3059d5aa6767816b1e6938463158e10ad4f134c07580bcad370c8c0b4812cacf7057c6e0c10b027d334e2eb8cd32cf6117c6e38cd58c4a3702669c6350c4e36fc22f8e1a99a317542eb8cd119aa18ac6695697ad2e3f942518ff8a73b5a6c9ce8f52ad4b0c9ca8856a38dde1942772c16f02ce3b92b50c0a101a55a7e023804305a15a76073954f812e02da671c5d50bb6553a66ecce319b93b46b4e8edb06423b42b4ec323064a3d1a4e4c443139154961d9952507715a6e13382611e7d5a66020803f1e955a5e25584a71fbd4d5e0fd9356ad2b039c0778ea0ad271f443e687dd2aef1fccabb4dfd9bfa380ab48c03d00823b7ab47c0f705e159f6391872f0af21a0c34584fd1d9e3ccc7988f352caa59f479b568d867a547ab45c04f00963ad2b44c0a101ad5a1e367883aad0b200c0a05683821a4df2b40c087010a0eeab3fc08d011e0eeab3ec4e10aa6374276ecedd0a7e3f3ab3dc5d50bae388c70ece150c4a3872b3cc1650aae59de0a093810b2127262a989c899c71894671567581ce025c05b8195832a07a2b39c5d50bae0a0432b808d0775547e2ea85db2a3d59c6943883eacdf3e847cc84d31d2959b627a8490acd71794797566982c20502b33c87110055996028804d1df1598e0bb96609bfb17542eb8dff0c4e37f2b30c7230e5e15f2b2fd00f200e1dd47d4565d8982195ab2dc0cf0a0159662ea85db04f608caa03c6a108be501ab2bcfe70a7e401ab2acf2f0a7e3cd2b29c5d50bb211b2b28c8690f9d417e022905eac9f3d4c77483251f4959362ea85d71c32389c3128e20ab633e9421a8f86aa3f09e4119549f8e92179419453259e4e3c7c1928ecea58b3cf47d484351f154b0e7f790010ab23bfa834c27104a1417e08b80a325d941763648652a0a71ad43a992dc9d9b1d34a4f4a1b896a4b0a030c04d00c2414a50ad2c50b21272625484e108f217c6a2b8512868b1abc2fc420b82f215c40ac4061809e41a40289097041601841bc90830be21d3451490a1139212d425790a7068a423a4e4c74d009e41a40289097210e423c96190a7068b1dd45268a1b20be14fc1a2904a8be3014484b85f1145242822f8d2c72096013c834806106f2420c1058051212e272429f908f095e17c24e4c04f20d226fc192905f06a217cc8538775143517c6963904b0416014484b84470be2421a030c20b00a2425c50a857121424174992904b00c2423c22390870e9a17c62f889c9214d0186992904b00a2425c50a85712142152c02790690a7e01844df8ecd0bba0d4482f83252b62420a030c53f0a96002c02e8061063204c49afc7fb112a1642992d05d00a2425c50a85712142082c0279069258e0d141a0874d20be420c843908f149a429c961c275264929363ba85e51499421e223846ca0bb014484b8a150ae242842a5804f20d2121c25a84b1095e4a4c853908f20be1794766853f209606f42e44ecd801e0174030859108ca21c44564a15809e41a40289097254a429c76690a1142a023404784af02b2423c08a904b0a7e286c3ba83b92105285676690a100a2425c0279069254a429c50a815902e605dc82590830eea286c29f908f088e11aa50ac20b006a045482589c90e9a11b4847853f143628543ba85e521060cfc82f49c98416013c83495b121061dd450d89c90a7e0c94847905f0bee11b2766c051212e05e430c420b80a2425c1058a2982f224be2b886198966166a105ca2920ba05d4850804f20d2014484b80551d9a3b2c961820b0c2a186485395c702b2055424381d3210e547ca42908308521dd483c892f26bd082e027906900a2425c7668ecb041600d4019811f04a615dc0478492841705d4027906900a2425c7668ecb02b205542bb81d30416421c129951f84e209cc83c842921054b0e027906900a2425c7668ecb07060e1c1c0837925861cd42bb94eea5431b0c1784a29809e41a402890971d9a3b2c0f3951f0aee28a4950838306f2421c2159082a543014484b8ecb2a3e3b3402790690c321cd422795c70aee079c95081592106023421a848f0b9241e428e94f08aef15d42bb8734aa3f013c834964d0702082cb27951f2105593e21a92bf20f15936138827320f210d4841564b90221fcc09652a182ee56c40ac830d02421cd2514d0a1009e41a402890971d9a4a84847964b25264a9482f85ff214e179450a8a290b0e2932b25c055070e0e049f184b10b9159261398252a58f05cc9635647840608ba5e8c7450e822f421eec315052a0f72a1dc6212876186ab22c60104f617e2aedc73b2bb5590e07a942c8b47062429885a2a933103446a83a12932249ab20c4130ca558fe22f95f0a8a714b42d49452ac7b1d7c96e54a384f208da9f9d4a327e51bfea26879e8dfb1bfc33c86fc9217173c485563b82ea055ab1cd2cd0b4158de3c692cd273558d6364930aac67516c97292eeac631e34b17d42b0eed58b617b87650fad58ae8e28427237558a6304877708e616142bc5359891a) (ReplayFast.packedGroup 6 0x1f2c47757b98d5a1beaaf0c7172bc15ede06784feaf6b04540ab57b38ebe495c94392dd0cda4b42bd8d3bd12264a1c92b87410d3e51141e8870d0cda4b72bd7c7530ebe347abd6c69f0e8217aabd5c6352f0d5ea63a9873910be21743e292572a761e3a1b2c43906ca0d9c3b296f6af0f1d64bc357a7808e0204022807f07720d1abd2c22104195e8e210841b2f43066cbcfc309284d5e76356829105955e6e31a95dfabbe414abccc73b0e8238a2b38c3e904325794b3893a8af2f0fb43c78913250e102c3af92d10cda5132bc2c9130cda5e12bcac2912c0d123e25a848eac17582c3694837906e247aa26d44d25b94dd62919374abcb0be41f795e49c2318d4708579387361d643bc559b861e566aa59c78b29650ed63c183b4a8d71a64a3557898d325e22abfc0492afd0cc60be8330800f014400354998ea65262b5fc1672d7d551e0b79546a7bf1e2c9ef53e380b24f8a05ec4a3017951ce3a19472ae8f1a64ba356d587d65b52b7bc1112ded578e45d95e2accf127cb33523f8ea648fa451c587114558160b081e88ce719ccb0255a78502569aaa9c6672aa54e2e3a3938aaf171b14bc5563d8d6a58f2bbac49f2ee94d7602a935cad9f05a4b6756df81ca5b7ab70c0e52dc15b7625396dca98f1754a6356d182ca5b4205dc0e501755a9612d96a4af230584b3a578f82ce04baaabc0df2aad56ae14095aaab6b0984ada55cb84ca572aa14c75528511f562e887d4888b1744222577b82f25dea233c27b08cd5dae25a976aaecb09ecbb245ef897e17ba279c4b509e51fe613d87f8adc709e4b71437782e60dda9e2c28127895c4613a9710af1b12e4235551184b65442aedc6972bb55aae33d96aaab5305f4ad4490b8d76242ab01c6ab2c0554163b79504aa1f09dca87552f81ca54baa94c0f12a5154860bb9520973b1a645ce49038eb6240a47cc15f11f123de3ad88f6919f09f446748ff8ed623faab5c0f72ad501860258060a10f12bc843568981e65a2282ec41720b9567e3b3959ea8f71d34a3d5447895e511a277c4b109dd4fbe10193eea58312bc96052ad808e4ab2bc5c76728750ed62e783b525f95d5e2099606a8d751acb1e430d861a5d5abc4d44d2c795e1e1d08778a7531cfc9d4535f82d64d7a0f5c1ed03d60242bc2d28707992166b80861a87a721641e955518cba1994aa857838ede18829a4c27d26915e06236803101895dfe13b822eaefb12fc378827f0cb55dee2b98158aef323ec4238366aeef12a407887c2ae2712f42cd559ba84e0baa233c4bb2e2502f607584d308ce566c05e57758aa6138423c57738eda187abb8c04d02ca1f42a58c22f296208c2bb7c2610bca5db60fd821ca7d303dc06b956b27d15dae30a8490aed31b0c37c97678cfe1402bb2c5f5046555fe292957f08d55d8e35686f8aec3010443787d1001e1182bafc0f728595d7633c8689059520e641c8814aeb703e406b528f81fe0312306c27f251d13ce30684f309215d6640d9718aeaf0c2c01c5755806e08c2ba9c4472d795d4635284c709a94d760ba935ca8e31e2ca38538d87d64e32ba7d42725525d360cf819d25d95d2e07b8916ae93131426a574785ba516cba2d2e50da95d0e2ec85d70e5e1c8c2bc974189621242b9fcb2d161e169459c573d8d921b14613573b8822526ab9cc5cf0d661f2a847c92d0f49412e847904b0a7e4282a1ac223041949263b08587286948fe39c86fea13f427c92484e3247d45ee10c917a9b83042c6e057378946110c27096eaaaf7057cabd5735a65622b42c9573388d65c0422484fcae631aac2fd572f812a037c05c42b385661a4ab96c4432df15cae27096f8ae5307ec11e57278082128c995572589660242b6fc09b2dbd5c7e01d80ef02c25c7a0cac19501715c8e25884f5091d5c864368072ae3f0134b8ed32b2e3720540f442d3901e07a2164c2c90d020b4ab8cc81103d15c5e281847cae2b1dbc32b56678a7e110cac0966708c9578e019824f04a20c4caf157138bea195ab88c61504a5592eb2581e8ae1f0614ac4570d897611b2b85c4b509250d16117834504655c2625c859aae0f0614b82c4c10b35531e18394c6ae0700d422081570a9611e2b80c447095e11aab7fc0eb09a602e2b7ec09701715bee3b496daadf3127423c56f782c24dac0a05569850202426e0c15f2ad23702b7ac0df09a6139caab56f3839e538ab78c09501be0322b77c18507715bb6259848eadd7158423c4377822a07740ab436f86ee0dbc39a56e984f64a8a93cd2792a55254e3b587b0929f254c4a78090adcf1b243d9558985020eea19fc0512b11007600e802501210cbe19f832f0e6955de9b29576adcb112423656e3865e08ca1a0c2810cad0cc609d833106821cd2ab6c6c70c39029e0b3956c814b02940538692adc3139c064556f897655bab23c26f2c8d5b7e27180c88fa700f43e956dd8886181c23d44f783b650b205dc09509a602ea278c4f109ee1a4ab6dc6c90f69228e3ab852b0e7a1dec48288a30ad15b6620b824eadaf1ce43c756d588160a1c3d056d38ebe10341cb934b25b913ee355939889f313e427d8692ada315640a056cf821a0c94096536d83d24db42c856cd8be60d42b65c1fb009e507ab64c16102224dac09f535fa6be04bab63c11d0fb5125e24a8497011200c406b56c584b607ec10f56c38502)))) (q (q (ReplayFast.packedGroup 6 0x1cf4c0f44598d2e17343c38fe90cee576c144828b08ba116494c58218d6e360ac09c45f2bb55f9e3ab8778af770fa49d455f3904a08f2a12d5a1069a4f5e22a81270a8d4a263ab9288a71b03bcb7b526588be57ccaed48438d3a086431a91e70bd61c3442152498e7a117caed94030a8d360e28486d0919b1adc31a869708be1424aed88cd0da123ce183947b1d9a531ca0a96c30ede49921e9c3d3234922f645e88530b4219bc47e48a3917a4692339c6232f0d0e4645187b7154219cc6c18c7118da0e441d98b8311e610145c78c9b07ea0b7417691a29b0731c46369249082e41746c186532b3e1ac463387870b9e18ac5b78c2d0d3a0a1cbdd84c918ad492660388f3a7ca2fc49c68b6e8ce719cc63848618ec223f2339c7b718da228c55094250ce60e4620b905d0ca6567c3588c670e7a18ac3aa8bd9185a0e9492488f30ef20e44625467391462a84a128b83180e0a6c5ec8bf107d2218442992d10ce614b462b4391847224341c888db27ad5096603942518e15f4ea3d8449051e5c04a1d548b945213faa12c7b718da509420b959f060e417439e8c2d18ce4924a458c4aaf1708e41ca838aa84b1edcbf38bf118da0bf43ac83a10e7a100c60d981318be51ec76698112e0211a431180372f165094bc38f912fa6241abf3d7e717e1607e2e7875525815f9e3db8c6d303e0f1462b873d0f0e14b4bf38c5f28f63b34c0897010c46306c01b978b2f0e1a6c2638c672e722412c0fd821303d5e9618597a4b04310245f8581f97e2315c3ac82fd0e7a14b445e91a518356076362981b8ece18726c1c73d082e4174183959f1ac6360c9248d7529174c2496c8239072a23ca8b1c5870a89218620483e910c210dc17182f90e7a606a339c40907d2218421b82e3303a1d6417c87870e7a19c433987152916211c483884522c560761f482f90e7a1024430948f086e214c171981b9082212446293a922c70cac0959162917b1e1c45b88bd11fa248433883d490c31d641f482f9074a1e1c430885f2c1e49b433892d0ac1f1cf4b0751638eb25e1c8b193a2b03318e4255851102d65cd2c0bc4c90b415e9614797a488931754357947b08926042c0ac2dd2719604e39e845f2f565764aed57e78b9a1e1c17e97e689a3134436a580fab42603c2fd54c7a8f63b34a63844b301d6046a3d8ecd301f12ec235580d95ce0fac54254c38e9a530ac05d4b10bf9602633f86f8b00f16fc8a75805b0024ccaa67c759299d600e3b69390b003022c04282eaafff139c8e248a391461edc63a57fd81fa0312bfdc347069609dc3a68230aff306b416857f78b0e391abfac6a90ced42ee1ff83090f6e1084bf7819b03de0f8c3408689052e4d4cbf785bb0df2031414081cd02720ee2451c8a321761ee2bf6c30f29bd42eebf690bb26862a82bf9c3fd28c942ee9f290baa63b1adc98e50bba176066c55057f196a2161c59557ef810e02141dc50bba1765fb620a8aa0afd718ac3694b83970633941cb8d4697070e845c150bba1760f841ef86890e4e1ed285dc2ed15424464a4d83bd03de078489f92c7217604340b385bb039647048158e7581de025c9974e619cea39843138e6aafd318d473757df8e8e117cbef91a58a5a4692aeecfe9110a4fc28f3c6972bb9469626385a0a2a3479c8d2843322a15f9e3ac95392f555f960f4936f2dc15f8e46686d2afc31f5c46557dfabea17b2224c4490d255f7613e83b8afb71d1c34b86350a5a117c26385e92bea1682becc22500715f2e224846aac1310841ef451380e6220428951fd8eae161c3bd514ba3fa2dc25d2d7cb19ce0e5c6a448a3880e228c8a58c7515425824a32979517495f5e0bf813aa2f70fd48bd57d584e609428a5c8a318ea10048a54ba5880e567c9e68c6718e231b43aa862b0d661cf45d2890d120e236c3058c5725820d861b08bf0afa74b0462b514b880e452c5509431833650c4bdf514b87fe0ecc20393e5154231c463682ed03de567c3288c670c56452c21591aeafa31894739415782f2055abe7c2dd16e1481e13f82f2a3fb0b7463750f7a40e43dc2b091fcaf9b18ac72f57cb874a0e8464457c98a5a1682be3c05500a6079229cd7010bf212d4be3445188a214e2722ce571bee16947225681ad02035abe3d6450cb217e2be2c59b02f206141c457c18b0e477a451c40715424d0c4518aa12c13101c3dc959f2c1a31b46388c670e7a1d54be0960916dd5f06203830903360f7ab06d60728631a2432948a38802228a479c7550d6618ac30594310ef1228e45187b9080e2d4439e8b4d2c1a2a14acf8b470d6618ac97788f3118a5e1c56856358d3a0aaab06c7b90ed60c3c20387b50d1206dc1f256098d6618acbe38ba49147100445152c18f0a14b447d4ba5af0e1de45c1c3a5190d228e3dc84072b3e5f141ff819b03de07849f28c6718da04f45c18ba50b6e228c3b487b50cf21a241f2871f062a4ac496097c09147319c6388bd918960e9423b88a297071acc20396fb2c6a1d445c18b6f18e21a7439e83a10c56582a5c1c6b31a8e2e0c695873d0c561a742c386d32c121dda5d2cd171bea1d645d252498e7a49225d2cba51a2e37cc6fa8def07421cf4359862b2c195f1eb0492eeaf8b590434497c383365efabe0c6012c8a08babdfc30f08220f92bdec40d2c7950e69d785310b4e50e449257bba5de) (ReplayFast.packedGroup 6 0x2ec63a186990f1a2ec448c852d0f022f5c17b949d1c5e567c6324e2f882a2a7a5d8c91311665fccbcf841511e706248d28af889b70e444798bb109b5357e10182508c171acc31587550c152ec65fe86991abe573c48d83a1118e2ec46dac6b30c564bbc5b24d5f87420e945e78be708265fca5d8cc510d8a59045f34a2da8b64c44af344db91e60e4426d8bfd0d321d0c51695cf1232247c46287c91b262ec4203959f1b6a101cacf8beb2c822da4358973d0a125d1a5d8d5e716b2104cacf8bb0945b1a643a195cf123223146c98a2d17be104cacf8c14945b1a64ae7891b1fd2604c3a18919118a364c44d88c71c5e28b45f396410d62360cb9e4a2d8ea21c2c3a186230ee6150c22a8a2d0d8a1874b2093ef1abd38be6c987790c4628b436287670c3a186cb2093ef2e02357e5f486af0bf928b65f5830f0b5b104ca6f44db89b60e4434c87430b5a5e9cae745b18afa08e409e836a8b5b0e442d683910e861a643c6891910921d64bc386232f56364c8fe8d5e8b5b1a643a19469120d136e479875907221a643a185ad0f1a246448f88c50f9247f46c997870ef618fc320858f09b616c4af38b9689b71a643c6891f0f92246c46388852252101cacf8bb107f20b7421f980703d2204c717974709b61ac43e887b50ed228b2717d59f0a125cf43da87691c5d44a6af38b648b5b23cc3ac83910d321d0c3c68919118a47f46c997ab2f0e1dec31f86410b1e16b460845b1880e567c6da45ad8722188c90b87430d321e3448f87c91236231c44283530b5a10dc21f84072fe60eccc0381e9101e201c41e81930b6244a40db91eeb00f144407386d50cd6135a90bc3f7179e3b3462745ad8c460e4434c82e30d9e0d4c2d68407084a10b4bf983b30802601a2d6c3910e861e3448d888509b60b5448c884906a6611c90b85ad098a135c059840105220b2416793ef0cf21abcc0d8c5aa42f612c21984010b76485ac25c5bf0b7645ba26dc0410076136ac23c8c31182611c995584981924dbe9b781e8b08f5dc4027836a832b025c0738194af4f247c3e48919118a364cbd35503aa0604fac22c10d0259592e08681672c954aee95d81e8a9ef00f402085469edb188c6524d938c561d543bc4d5f97f630045ff87690d8a1874acf8ecd0472101c9d18bc49a0316cc41e888c994b2fdc5fd94d518012e562eb8c5a92af0bd41f248f3872223cc4ab8b95194a612c0c483911eda46ac3a186990f1a247c3e4891b118e357c5be86b71b264bbcacf862b1a013db60c482ed1eda46ae187841329b659027b6c3b316b23db41d28bc29edb0b741c883f90e861a643c68913116649fc48f87c9123223148fe843f0b6e16ec8d591a90b1e144428481e90b66216c40b4d93880e1054af383a5154932964798957172a1d0c34c878d12322314bc3862b06a60ecc1d0891f0f9214b43c082ed194a0b74af38f6d080e533cacf8bd2994b1d0c34c878d12322314bc386412f5614b4c238b56972b1d0c34c878d123e1f2448988b31236231c29691a50b4219ac2648b951abe1dac6528c8b170e35341d296db080e579a6afc91f0f9224644628c7916fa33dc1d291fd2bce33ec20396fa994b104c3b5959f2db62e4cc228d9292af23cc652895729ee357ac22c62b25dd357e5ee8bf50ed61d0c34c878d1236231c5ad98450ca6567cb6d86b12e8e4bbc284862b1abd611620b8a8ca9ef06241ff949b29ee105454549578e861a643c68919118a0d4c1d097ab2f0e47f431589570e861a643c6891f0f925e9e5ad95e7080e567c600495783121d0c34c878d123e1f241ff949b2f4e101c3d489572bcf0fe4af349578612255c5b38b630e9a52ca652c7430d321e3448988b30a5a46942d0866b09922e545fa83ff17be2e6e209960c972b247c3e48919118a1d0c1d087592f0e47f43bd86230c7e18ac2c78b9507f20b74ba395b9087d2e565c98b9529aa2e6a479c29b11e63294c22984930972f740c487430d321e3448f87c9123223145e283f7074a47f45fd984b0872101c54681ef3051612e0c481e7151a105cc1458498e861a643c68919118a14b41a997ab2f0e0ecc3208bc5308f0e8442087430f020fdca678f912a92174c0e5821d0b7e3a4c40e8f250fba5a72c22c1890e861a643c68913123214b414884012eae4984a1383b3080e1ea43d5841505ea2a2c46288490f020e843ac9787293a1f5c1b386231f2208e41fb861d156532963a186990f1a244c45989190a5a46942d084c30cde13245fa878105221004bab8bdf118a5eaca678ca5193e1b2496d48f388061d0c34c878d1232231448d8fe90f1261140c4979f17ea604c5ff874d1d9a1abc31188f32f0e2f72c22c7430d321e3448988b3234a2fd448c88c50f120a44bf997570f5611245ef97ab1825610e35b86d290c3173c43058418a0e1352c1fc5092e91500ea0185ecafc71d1c34d97e3268d60f62a394ed3077049c05981ccb073117c3a385cd098e1a6c7f488850cee4d1c36684d4830f051c0c358378812523aaf7d5ef29d960d61d781390296061ac19c83d0b6560c62e786bb0ced60be2c2890087230e4463a582d8d761f2ac15c4030e9a51ec766822d29865054b6184bb0592030c957582982a60782c13c31300714a2639e9288b04b5d6410f58238ede187ac0fc5a10cea0f428fec73d23f9529629594a4abb7)) (q (ReplayFast.packedGroup 6 0x10241f687430f021e4448c89131166314c203959f0a5a2fb43b596db18c630a42e787552c820f1c47e436586ca31aa1e4d33b28b50d9662983ed0e861e4448988b306ca2a7420b905d03de30a49dd96410b4a0624c148c4686cb1d0c1f6852d15022fb2181c39109b60fb418183650812101c3a186990f1e244cacf8bef0ed65b6c6158c6518aa22cc34c87812c8213241e4973888931384304436586ca31543a183ed0d321e3c48988b3153e105c82e8c2b03de4eecb2085a5031260a4624436586ca31543a183ed0d321e3c48c852d17de567c3c082fd28d10d961b28c5488771d9492a43658f561d0c1f686990f1e244c296891b250e247c3e489191092210444d88851fd21e045f782fd274e60dc968949d24aa2db414182890eca10ec5eb9281072e0cac0b3843705c20b8c1b281e9047e20ac40a443b93461d0c29694f70f12112460c8c5d08be4d1cba885473032150a181c3910e86136c1f686990f1e247c3e48913250e2464462884908b210ec18184071232231448d88c70d321d0c46084070ca6567c3588c510c56364c21486d29183246444d891b118e236c3a1852d29ee50c448988b30ca6567cb9e8a9b2c824eec0f781890b4a562cc148c0e860710ec26d839107da1d0c34c878f123221244628913250e247c3e484591236231c18188c11eee567c6da8c509eef1d0c1f686990f1e246444d891b118e236c3c0852d29ee50c417686532b3e1ac4b9e8b6909920a1c16e8f770ced23061f687430d321e3c48d88c70ca6567c358947718221dacb6d8c2311823142a3bc6532b3e1dac1f687430d321e3c48c8849118a244c943891f0f921164459889b1236231c46d87890a5a51dca7b81ef28625cf460a958ba34a49fc0c498290b4a3112a18c60b009e50c2181c43b09b60e441f687430d321e3c4899287123e1f2448d8835082e562c1818a70ab1710ec20b876b09b60e443c49476aab3015c02c8620a97f08f44158802a8ef1d0c1f686990f1e247c3e48913250e2464420891b1fd251dcc098a8ea8ef0a6c54c94c715120e9417c93a9065610e421b83cd02ce0b8417182892eb20872a18c8c50d321e042e786b30c561d546c9860b11fa1ddcaa686d1074e0ea490bc2012be65dda3d4c6b32fd511661d0875905fa1024c1b91fd087210dc1b482e32ded10ee21d839109b61164204874307da1a643c78919118a567c3d487b50d622fac3158d93085255323d4c4090e860fb434c878f1232231490b44598722136c22c874307da1a643d4878e88b310ec1c8874309b60fb42968a8108b22f7a90bc76917d62f94315928888b3567c3a183ed0a5a2a0434c878f122622cc48d88c7234a131c22c86b10d922f845f588c18a12587a22cd59f0d321e043da875124aa0f2c90b443b87221d0c26d83ed0d321e3c20384590f52101c3a183ed0d321e3c48f87c912264a1c48d88350a5a2a045ac8303850e0b745169635060651dc21d83a903290c0e3a183ed0d321e3c48992872bca246c7f4981307da1a643c7891f0f92244c943891b118e20d4442828705ba28b41e6843b0552601c1d383a90606609222cc39109b611643a183ed0d321e3c20387a997ce0a2e48992871232231442483a10eb20bf4c1b92d123fa1dec1b4828b0b1e556222cc29b0f561ea420383910e860fb434c878f123e1f24489928711662464420889b12361e243c0852d29ee2a0446086b7099259040c5896b286211645e15431a8622fa44668bde91831d0c1f6852d15021a643c78919122622cc943829b123e1f24462884112363fa43c08bdf3026131c93f8be9286223045e1543188925f4c1419217ae722faa22cc3a505f24ea421c8437079a0cac17082e30512059c0f484592b162042460c3a505f24ea48fe8437079a16cc17082891182207410e4a818eb254da26dc4db18d6136c5408c029ceb023c1284a8189b60e4490b8a8097ab0e848fe4a81abce1e0454094cd1232247c3e494bf153a50c40cd81ef076607849638bd5074a0e846424bd585da5e545ea843f2346445c85b85bb039604340b391a91cea409a5eacbd5085a3c94b0657959f2a2f54b06c8f317d952fea668919118a52fca4d83ff0d12066cb0687b5159a1da41d097a695030fe4bca949b03362a02bd3d1fd164d5e561fb83f916ed579e20a8a9ca42f136c1c892172bce5fcc1a983b32fe610049a197a712325e52bd3c3a10f022ad41fb8f9111e55e563a18ab507ee1e42b20c52d302d579e20093432f2a2b32479c75911e54bbe076883aa42f105426d8a9c9c5f131c26b48f385ee583a26dc39109b623ca541c17f0c3123ce6028a830d3223cc71795cf122622cc90b8c550a5a4bba90bc6992b9e246462a87430a5a2ec4acf83970f02485c1aa9468a42f2db41fc82ed17ae0ffc8d94bb185ba2db2479ca8311e6485c1cb97f326862ada479ca8308261054567839711e52e060c4979e91e7105434c87430f1a244c4598b35156e23ccbcf4a8398aa1a643a1852d0f1a244c5d88a83170222cc977cbef0ed646acb6d8189302e30aa5c0c407082628b45c04a838e861a643c689190a5a1e04541959f25de0bdca34d49d18c94bbe54187430d321e34489878117ae567c18488b31832319426391a52e720624894c28307c92a0e3a18407082a28b45414bb1976244a490bd7ed26862b3a894c41317dd) (q (ReplayFast.packedGroup 6 0x2a0418187b7183a0c6429683910e860d941f68791122622cc48c88c51136246c44283030f6e1e0435284c7234a062455181ef2c1a1aac3a686ed176e101cc148c4d1eef161c9448fd30a851bb635585070dda3ddcba84bb792264a1ca4e874d0d560c1c48c88c51136246c41a8b71050e0f3433b870d0d622edc1ca9425041e08ac11282a905aa1be4311864725120944626877126c558363a183ed0f22244c45991a50a5a246c7f489192c1a0f1cb0e8c60ac1b1a943a183ed0f22246444d852d29ee247c3e4891b110a3fa463094c5268e117cb06863b04ce53b4ba885470a862584075858f2d25457e1c8874306061edc1b283ed0f22246444d852d15020c1c3568403242a0c64b0f915f18394f5e070964aa2bf0e443a183ed0f22244c29688b3098e46942dd818903de0e443a183ed0f22246444d83030f6e16dc8af858727ae5946203982918994f5e1f6965118c1485611695a127ae530a8afc54522be4854077964aaca31ab43a187911232226c48d88851fd24d1c22f93f12c3a150c344870d0eea2edab0fc3030f6e2a8a540c3030f6e31cc18187b707222a041b2561d91361d0c3c085cd268e117c47e87730a852ede48f87c91232231421b8bb70ef1583629694c5268e117ca76854305461dd421b55e787da5832540c3ed0e8614b4af38a8117e558362048a80a93710440f7819b30514f7e391830f08225efc0d193c103424bb29a2c77127bd4a0602c93dd0aee04926dbcbdb074a31ca521c19b08410d9618187b7183a0c0c3db836518b127e60bb933286cb0c0c3db8c0913f20d9418187b718e60e443a186a50f1a244c45991a503120c3c18187b71486101c1f28297052a24644628bdb136626bc55183a51b6e3a4e8fe8c4c948731cc18787430d4a1e3448988b3234a0624a139281123e1f2448c88c514860e945ed4db78ee260a40a993dd0b8a15f2521d1a5031210e48fe8aa303ce3134208982893f30c0c3db8c1d06061edc62c839106061edc1b28c090e861a943c68913116646940c483ff261a2a8a460cecd0dde60aa1b2c3030f6e0d945d283b307221d0c3c089f90f22246448988c5116623046e68db71a0e32ac3ac88f30ef62bf43378f910b1e07bcbe481cb1e4a065474948c187221d0c18187b706ca27e43c88919118a210448d8885174a0ecc46087810d4a4d1472b8a43148a34d46678b390eb25e1c47982f72a9207bc3bd866f1e4a0cac1338bb90a7e039c26c534587221a943a1879112322314420889b1236221418187b7174a0ecc3c0852d29ee4d146c589ef19ea327457487592f0e23cc17b954903de1dec792832b04ce2ee429f80e729d94d1618187b7268a2fca5dcc58d17714d1618187b718e6101c1c887430f22244c45991a50312498448c889b0a5a53dc18187b7174a0ecc36587810b7e4d12997c10d012e039c9975345918a1d643bd858f2f0e12b4420840716e22a8c5ed89b103c623ccaa495410b9a173c74982130c8602d4b28436591820c0c3db836529364d1460e549b880e35ec59c94658336526a9a2c3910e861e4448988b3080e0c0c3db91a50312526c604532d816a592a786c2a329d90d9618187b706ca3022460c3030f6e23045d283910e861e044fc87911232244c48f8849118a22cc3e48439086e03b47868dcd1b6e341c655875923fa23cc17b866f06d25bdcbe44f0d86061edc5d283b317e60e443a18791123e1f2421c843701da2464462884906061edc3c0932d1cae333c3ac91fd11e60bdc1b48f912dee06dc786532d87221d0c3c8891f0f9210e421b891311662464462884911360c0c3db852d234a53dc63990bb81da1d648fe87790ef65bdc256826b0b1e0dac0f4804f265927e65d2874307ce0fdc9408ce7193a32246678cab0d5a0a443ac84c70d4a1e3448d891912263fa444288c511664fc48fe87790ef6469466c8cc90c4616140c494270e3e4ac4b8085f891830e4418187b70e8623046c589ef13da35ec6ac8cf50d4a0e843ac878d1236246448f8885113623143e497870ef612b42c789f907f210e421b80ed13f709acb8e49f98c461a9429689ed13de0c643a18b911d9a360422f863d29da5d442a380eb2d2523061c883030f6e1d0c1b287911232247c46287c91182373468389f913f60e843ac9787087210dc3bd84ad01da09ac5dcc58f2e3923061c8874306061edc1b28791123e1f2448c88c51182066ca108c7317e616ec344868107425e1c21b8bb78c460b5437c48c187221d0c18187b706ca1e4448988b307fe0c24a32960886cb0e4418187b711820e441fc83ff06120c0c3db87430d4a1e3448c89131136231445983652f3e526ca1095b7177e2edc5c286810d121a4429697872176188c2dd86f92ff6049c2a3845508be4d145dc4365831246941b2528d87da1e0420482fd0eca4a3221dc2fd0e8610ea287c45b0a1d57ce363861aa82b100ca0a55e788122fcaac5c16f2ce9143e28784d490c31d0c3c0852b10c152763388711079910ee295843aa8ef1eec3ec54698b4a4eeaa32c189234a2ce2a10c309284150c622f9748a5030fdc1fc8b7a9fa7188c7bbc4550bf13b7676e8fd2945b0e5c5164db5880258724d1c1690a8923061fb83f919562e84415d7a32fe5136e22f983c86070c0c3dc436587ce0fdc1fc8ccf176e5e8ca3243038722136c181836518d6) (ReplayFast.packedGroup 6 0xe841b483d523fa62cc66043d586da331caa988ae86db62c417e8759081e249c424836d124a49b446289291fd228fc2a583a1274e0da41b3813d0472293c18c857f0e7a4b04bc38db70ce2197c2e885d30c46163c1ea818d031605043ff87bd0082272c4ad457f87421d641a98bab1f2a1cdc39d8e17045a3b34a3d86af0c466044b80877d089616142bf87272c1a57827cac3a12f0e188c7668e172f5650a471298031c3d293e20782fd0eb20e84c5889250f320ef41a983b3149e1cf4960841b1f29293e2a588af998224949368927118a2124420840f0eb20bf41cd873f2bca5e4c1b483670ef612b413081650b2222bc45487f32af6293c19658b1924e2314c588e33074247f470658b3881e1d6417e873f07d236dc2a89816b16324949368927118a2124207875905fa0e849d38367176a08e4706873d2aa65e1c66686231d9a392cbd594291ca2600c72658af8d6a1b42c56c6bd2fe962aea6a8b22adb71afcb6d553b920e24143e292572a7552de36194b6acef0594b3b436d809e01341b658a98d7a308ac53c6ad2769629639f979290472254411561b8e76586aa53c8c510a5504e11c94a68f4f504c3d3560fb13e16a4b0758a3aa825ff42668500949f07ec527589d87420da251fca3f07ce30f4a3ec759313904c6a3e8130b13b1ce4c0d557d83f655f410f4a4f905a208411f9429043928fe1f3840f0eb20bf439e989d07425eccc0b885310ba24142968849087210dc6db836906ce0974076804d147e2ee24e5c03f139617b47668a4eb14312342c154a7891a529ac4fc6bd0b521e9ac4ec7593035626e35e85ab0f4d606e17e840f303562667668e3885770ab415d8692b12f1af461658958c921db435f84870c35624e54894d515352b8656b94d515c1053e0cb814f03c10bfe2e982ff0fad62460b981589eef1cf47bb588f85220baac46c6ab26c71d349b1588baaa25132c44c52d2bad621e35f876d0c8e186ac42d2d728cd620e35686f6b0e70f3499d878eb0e31afcc3855d7b0e6197c33395d70f195e2635a978889af1cf426b58818d321e32c3fc27d255d19be979852d0b4219bc96054958b9a5254a33587d8912114aa7fd4ff123161eeaed89071b2508ae11594b0b0f3500496b92ea86ab0d543bc5877a4da1f14a6483ccb0e31aacc38546b8d6a51aabfac4c52fe9505e39e9416b0eb09d412a58738f0223ec47e8925123254eac1dc6b5275d60963c2879f124e609449257db8bae194480755f38ede57ca7bbc52b1eed499647e88b70b39492634d84c70a5a5f6c9249265031260eac38c6470ded61be34482ceb0db1aac2fc586b8d5a0b32c34c91911361512a9dd53b0f19584692b92872c21619e3138902a89f5354a279620b0cb1ab4167582d8b9e60b2a3cd2f30f8a51e4be443dd87ba0942c31d2c70399609e17c94952ba50c461889826b0c303840f4485188162142c2fd21b243e1dd48f854c58d425312419d6d51065616e2c39172a7171aa4c2d5363a7164d8ac2ec047008a0d3ac2dc6bd098a2152c2cc6a72f2d53161ca845f0e7a22fc44d94c5268e083c3ba8347024e1522bdac1732f69615e3cc882ab0ab0da409e857cb0a712343b686c728756146a0987a2b09f2474a0048598d7e2162c26c76d296553a629687851232244c47e88b305ea53a48d252f1a5e249fac09c6af24294efe82993bf3025612e32394d4a87f169ca1f48598c8e21642fc50bb85fa10241d087590e7a5274423885f120e42eac1eca43284d60de2d493bab04b23f4a57d2f3295d5d2629683a10ea61e0c39e92c12ef2241c11c97492f0d605e3c19816b0375544bcb428b85161e42b61c73d2d8552763c3926d293951be2d3946291db169ca3788ecb0331dbc9c8580f8d6a1a64a2655d7abae244ab07d2852735554e20587530f060e9417c83e92aa6583c429c853301d605eaa9871511fa2484c07c9272c215fee97e95db1249554e3389552afdb07940f080a901ad5fae90d92110a7e432abecc6a707f25132b9dc19b2e755f4e2be857b0a6a1242bd3c27105d55e562e784c930595d663b487b0ab0f0224ac357578b0e4822ba4c62327211ebe3b587aeae7b1dac20b9392a93b527447d56db8c8e1be2b61c52d2bcd4c2e3b4930aaa7f1cf4a9f8db6ac3f04f4b0f5651896e11c285dc439217610da329c4170ca5587e1ca92b2aa07042c0af9502ac1b5b0ca9248bd8f0e1d6420482fd117a60daaf5d5eb1b6d210e1d28842abfb0a44bab55eb920a532e3ac95eaa9771e1c17e87592a7236daa12c30702720ebc1a553a9897211c2451c52d11454e2e02480470c01210e1fa8842a6c75f64c075275882a51928b1c1e70399457e20a93429d27188ca6a4db78eb252ea540c52d27151bb603a803889af14ac8b1439182a214dc0924365a68e117cafe430386061edc62c83030f6e31cc3768a8107220d9418187b709ae1d0c1f68791122622cc55181ef1b6e469460e4db78e860fb43c88913250e2464462818917b60e945b891fd2ca2579226bcc1d0e860fb43c88913116646940c486a51232231455181ef09ae101cc148db71d25135e48988b3234a131c14d891f0f922464420891b110a2f6c9d482f9074a0cac4d88439086e04acb3a80ed03d2098ca7684d72e4e2052376c3030f6e1bb46394fd38b9e532a5dbc6ab0df249d42fd46eda2be))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0422f98391c7a37bca7685470a8607f431c8637053e05ac10d88230b2536466f793850f1d30d661a8c729aa707bc3384c35986a31761818c3a986b0cec3a687370e2e4c3c70e945d0f5a57ec32886b1185631ac6388697180a2fbc63287632492189446b88f124a6112622486d089b714b426d433b86761d3462e4b998ebe606a19dc74d186a2e64489925712322314bcc875306761d346a992dd0f461af46128cff1886169c6274d53881a102cb184cff8e6e1c74a2746218c42186ca1d824b0cb52e665cc8d532f32385c3a9833b0e9a1c74c1e946328a6169c5798cff1b22369cc20c15307a960f63a68c4e9733354c70b874d17325e7c0cd8af297331cdc3a68d531c2e516c5cc58158312601abccc33b2f326046181945ca6b31b1c9ac5807a34a5f6e9668e16af331d3463057958dce1a4abc9c42f0da52a66a158e1686771d3419d8c6106065e4c5f495fb15315e4e3a6871700c62ffc70e8a989827100c90f43dd87425ea421c433b9aa61d3462d83dd080e0cea1eec73726021a94609433b8e9a354cbc98c4f0b4e310c54c833b081a2fa219dc74d0e3e4b6498483ad06760f742058bfeaf271d4ca318c4eac632fa45ff973b1531240e3aa94331205587e3aa86990c5658c2464c6990c1623243c645678e6e1c5c45288c50ace587c3bd560d8d7a16a43cf4e238992583270ec4150f61354e3a68c5e99ff354c0318cfe9c37384c71186271c3538467088e1cae9718ac3128e64ae9335e46b68d7f1502355ab71c29f09b15b6e93f95f51c795b2e36484fcad8712cc249535b8d5a4d6a179c10105e55a761d28436aad312fcab45619874a1cfc3bc560d8d7a50e2affc2dd078957ee20b8952a7f716949fd55db8ea61e7a47dc2f70e9623eaaecc7a512222492ad5c75f2c31565e24184feaafb4a1446a535784b64d5aaadc8011052565aa9fc095018d54e6073971ca54303dcba592a101b153d68f090c50a7e473aa74d16922e614fc85a54d191e6330aa64c42d23ed04c60b5810d02614cb62b784fe9f5737bc22f95ee91e70c0c7d583e70e7a0d4c1d983a1279a31d43c08fa7265a23cc64e532d87423e9c3c083e70e7a4cb4479c8f312321e42996c40107422dec0db81cb0392070c895903d219245649968caa8ce3161429f86709f570c0c39e835307660e849e687591f5647c47d394c905ee0fdc1fa8d8d1782396429692c1299e57ac42388b70b0a161c7238dcf234a0624a1392610e4e1ccc2039854a99333a49e68c9d0e7a0d4c1d983a10eb20c0c8f88fa7199e0fe45bd8291195653a470b54bb8f8220340c7547db07a537aa20c7c7309d4e6e29885a5273550bebd6938528cd504e25284a92ea14de69bc969ca7bf16949f953cd86da018c61f53478c466292924c3ed24910f261e493a6a67f131c33b531d8a624a32968c7391b6e241c924d26d0f8a53249685215aa8e10e285dc25b2af93fee2ea97da9f2b1e14bca4e6b8d565b6a729c75d313538f63a394f49c2f1d0ca004df38d1a4f7a6f7c747268d368e3a3979899bf1a8ca684cc780a656aa103c2072dc52eee951809100a613fa5d7c73b285d0c6e39f831a94d300fcb654a4fabb250a251fc1670fa5272ebf680f703c9228e04688a292b703b4c0348cda882136245ec89b118a3dda457c6470bf9228e042852691331edcaff467189aa11a628385c886d31734a9c961a8517057c22c4063851611a41f583ed07d20da4031836d060657fc1d0873d199a2ed4719953d0b0e52ec2e68fa7200a392cb838ecc88d314b41f583ed07d20da4031836d060657fc1d0873d05fa517462591fd0b0e241ca5d953f2bb64f3422a8cdf28f62eea22cc10b2ab5018e22c806306da316222cc36d07da31d21b4c3690517018c204873d0516315a1b4c3ed06da0c0c1b483a105fa31b462b845928ba319a22cc73d30f50f1634d931c86d3102439e836d05fa0da472c8e5307da1e44c3b8913108e217c483928708b10da63dc836908120e8439e836d0eb20bf43c383532d8614b40318e771bf20fa41f586b7099233a45e08dcf1146233434d8509078a39a4afd981128f63e9c7fd84692fde149a32fc57b09625f4a031c52d08120e8439e875905fa018a1b4c36908121cf432f83ed0515197e1b683030e7a39649fb945d1c663934a9e85870b9e52ea1b4c40907421cf43ac82fd0a5a0da429696c306da0c0c1d0873d0eb20bf41a9867127ee5174987865f0e4e241c93688992582576c9d393cd1f4e2eec3579215076519c629684090eb21cf4b61836d06060bf45348e7716aa60540f78bc11b9e492445184c70d3639a485d83e919d251ec76684550c4654fcbc38585121a172444298408cbf0e8439e91fd2f0e39043158e3c86d30f9c031d49d117a211c42f890721760da421c91fd00c65bda1eac76d31410db61ea865f0e7a103c3ac836d25ba1af4358866725fa4cfc82982fd074219c4457840f05fa1e1c7288e6b0a5a169cbbc94131c8122be17e840f06da4cfc97e875925ba199c32f8c6718ae169cba4876d189519c66f28ddf1bde37cc3b697488cbf0f5461e457f87d20ca21b6c36d07ab0fb4a3e436d924a49b49798927118a0bf4c58836d07aa0e849d3857f0a62169c8fe93eb1b4515fe49388c5124a1d645d78e050e7a4b04bc385cd0c4662621eac927118a2124207875905fa) (ReplayFast.packedGroup 6 0x169c295813518a61ad4b0d8369120e24143e29257277a0efc96e41358d8618dc6e485670a56169c2c3836b06761a7c1aa836d0ea61cdc38f871d0e2e2f9c4c6898b1312263c20583ed2f62605c9de92ff0312044c48c8c51114a231494491fd0c4618ec31e83a90c364e442398485091609341258569027a04fc401932b01ba02440f881df01a200e409a8124a5b318dc1b583551b920cec39b840b1882137434f852d2866519c33586b5123624644c089851fd2221444d8c0f08be37bcba884d90a8618ec31e80eb0b1e4d521b5c56718ae169c6258c5706d6159c2d48c2c92071d4c96c436b8c6e0dac0a9931708e61c74c17833b0e6e0f543a993c918ce235e313961286d718dc1aa836d17e10d561b58c5706d6306c1b585670b5230b446b8dc906aa0dac296833b2e92319a46bc36b0ace0d862d38c4a86ab0dac60385670b4e312c1aa833b0c6e189c6e487530b9a1cdc3bb8903120e241411c92c124ae4f4c1b092fc86ab1ae419d86370c4e37243a985cd0e6e1c7438b8585305e15e4239860911ae236446d92c1124e24345f8875306aa4bf2ba4c7370e3a5354b1086230b0a501aa2acc41098716ac611436ba8aa5e4cb9d86370676519c48c88c50ace169c2d4875309860dac5f28cff17c10dae26186370676611c31e863b0c46372439b852d28ce246444d94f7123e1f2448988b3118a21243a98783292a159c2d3871d0e2e10341d08db7060250cc2c2858f0cd61ac4be4861d031208e4bcf836b027a01340a0857d10062d8c99583f905b610da261c6370676611c31e86271b921cdc29694671232226ca7b891f0f92244c45988c5123622142b385a92e921a7c38d8beb184e318c4cb840d074236dc36184c328662da43358c1507f2117c90a84d4b08f18dc19d8dc928ce2464462891b1fd21cdc6f7978717bd5e4e31b833b28ce246446285670b4e16a43a987370e3a2fdc5fd8cff1802189c3bb9787305e2f72a2acbfd2e765152ba4c69f0c6a519ca5cc6b50ea6246c48c8913118e231492b86d30ef210a482954b5a70a385aa2ac63706761a7c6e485670e6e304422f8e1712363fa46f78e3d0c7618f401f8be71c2e244c92b8919118a212448d88850ea610341d08db725ba47f42c7866b0d7a135426c85af01d6611aa19c753310a4b7296cc627286623da6c1c6351b05372661e8dc907da0fe45fc8b612f3e066c5494dc99b920cec61e869f0c6e159c3a98737277a24644628c330b4e30c467f8c370c4e4bfcbc384072f162f8a6e4c5671b92307a728d2f915fd390658985a71621389636184fc9b9316a46194d57918e5e4a155c0f101d60aaa682c1ef03c533f639b871f0e3a37223cfcd6306da345a2d8c8b328a9159e67e85670b62619c3cf973b1a411e7e31b85670b621d4c19d879f1a0a34cc93f943f25e222dc69586b90d7a231469f8cff1a2d1e7e3cf8cfd8ace16c4c33863706761d3438e8cfd1c4a33cc6ab8d792e9250fc2c289011ae938962b3863719fa102c60d87533161372696c8395305e1dea67ecc3d0acf16c42b38be31b921e7eb9d98668acf372431b85b130ce1d4ca3185672e7633f22b3c6370ea6518c39b833b31661a7c70b94b51236246448984071fd2495c6f7879f0c461af45f3856718a23104a6a8c229b930cec31b8e250d3e1d4c39b8dc928c62ff2712c753315937263a994b51503102c5fc45b18c6e372461e8e250c6e1d4c19d87370e3a1c5c20683a1293253acbcd85850b0e249c5408849118a5e1ca1486231c8261446e185b11b5d390638e87171c9a38cc2d8c5b12721389631b8dc986761cdc3a9869f081a52d2688c36d1a212a0631b875306761c7438b8e511c4a3724540943f25e2161472086b90d7a52e42bc5867b0ce2a82c5bc189298162d62068a8ab167621499b4489891213f2c33ca930c6e1d4ca318a96af17231446c863706761c7c38b98672f1650a22b3c5670c6d62c6c288c568acf161c2958566b15b0fb49de891324ae62b2c49d893152962b620587a2b143103446a589b881654cac4cd2d70f495b8e44284c52dc662b2c3dc6752dc518de19d8c71310a18dabcbc7c528cd18debcb86371809610620692fd180118de31b8a9ea9bb0f5424694612a0a0544981525ba4b61f1ca6e46378c6e5cec5f7463798aa61043af840d11aa627c97e85a7189218dc38e89a11856319428e9621091a53542cc85972f6e192c5dd5877895603ac9aa44c38d5a5e7c954818909865f22c20d87718e55e5ec3b833b18e21a7c39b83ed2f2e38ac1818e570f1e246c48c888511362d4c29681ef1b9a131c22f95ef0ce2150abcbcc7107da0cec34f87370e3a102cbcb92ff277a244c92b92872a6631545f78c65187651bc2d48c49153e610461555338f4a1e8c3369532b0ef18dc38b984eb0ab50449dd584f8f6e4c8ac1ec6570df957be296845f0a8d4c5e38e87170b05494e2d493169b8f117caf78e3c9aa718945a24c358ca2494a31bc63718a92d2e1f68c008c6f31c461a87990f720cec18c87370d3e30eca33946f169618dc60c4b4b9232226c48d88850a5a371c5a5845f098e151c6a98542a8df1d74a3746218d8e1d3438e87172c4212342cb95050c415e6635a87a4ac630c0c9874c35986a2a7aa27c71728770c0c3d64da78a5a58da411c5312c6d18de48c889b123622147f4852d0d3e)) (q (ReplayFast.packedGroup 6 0x18dc2f483cb0ace0a7c09a87370e2e613c181945d131211722f5c5e9053e04d42f545678bd20a7c09a85670bd70c0cafd45678e2e18dc09a829f0bd258c4c2783cb06761d3439b83031c3a51742f585670c6a018c51a8d330b4a345a2b3c5871802235c6b1445d8eae161c944961b1b6e189c69d43cb853e1c5c2b393230ace0f2c22e829f0bd218dc38b8bed00c6300c70e8c348acf159c2f44a4580c62ff2486cadd00c62b1a289c5131a5517ae6a180631b090f2e1e5863708ba17a414f81350e2e0c0c5f8806315423874603451380c635d21e5c7370c6e0cec31a829f0bd20f2c09a83030a261adcb19869708ba1c5ca1d8be716ca1d6403183a117fa479cb0583fd041e2432289c717261e308a1e5c5e9026a0c0c19d85e928ce244c4598919118a14b43c086370c6a1a5c22e829f0e6e1c5c98797870a263874a2e8be117d62f74b208f9507963f4a289c33b28ce246446286370c6a1cdcbc38a8b08bb17a414f81350c6e0cec3a6873706a62914209841714aa1a7c289830319fe1b2c31a86b72c66304c2969467289e1314aa6891b12321b1422e82e305c23fa446d889b118a2a6c2f5860b0c4229a2609cbfd16ca0fb4a2e8651182533fe2f4813506060a7c5228417186b0a7c38b93231539296602793568a2717a4522829f082e295428981350e2e0c0c9878b008a2717a414f81350e2e2264181930f16121c5c09a829f0bd250ec3588303261e18dc19d8737184618d42969467123624647f488c7113623144bc86210a25295614f8a45082e2a82522c5e9026a0c0c38b87b1053d28263db939293470fb4968490b8c4e242a2f4c9a30c6e30f419d8a09053e1c5c5fc85e9309e30e22f4c69f07da5b5c48d88c70bd230324d1ca0917f230f414f863706761cdc38b8c1f261e1edc34f8a93187241741f689a32dad28d6a2e8c3491af1d5c23b86bb11ad282614f92751525268e48c88c52f562f8a486c2d52eb90a7e09a829f187d17a635b8d828a271a7c36986d101e25eb413185e908ba00fc4c685128c43163c4d1877e898b1a7ca9a9466877f1d54b14429f826a2a8c09a83bf1cb2188409a83bf1a960a7c19d87370e3a14b46e784c5280e60bc72343bf877e188409a890d2e76341a486c29f131a0cea1dfc621053e04d419d83bf121a2636a5a8dee921b0fb46ac43bf86761a7c14f81350c6e1cdc38e8d91077e341c6e296d70eaa246446292890eee60bc6d84621853e04d419d898d121a241c7f487c51bde18824c6c637053e1cdcbc34989af2e241a310d4671b9d131614f833b0c6e1cdc2c3852b280d0dae17f94ba853f0dac2628737067618dc09a898d077e0c64310869f0f0218f431d86230b9a14b422f8e1706d2601c48d891912263fa4442889b116638f4b0e975129da57bc2a194f724fe044c075809702d626240968a350fee53543ef8a09016e139414f97f4931b18f4313863b0632371452c8a551c42262622f852d0d3e385cc03891b12323fa4442889b2c3a5d44a7695ef0a86044c075816b27cd0dae19d86370c4e04d47278621077e131431181350c6e0cec1b594d506d238d21b5c621098a0efc09a836b1bcd250e1f68d6e92070c0c61f4621826a30fa2b4c71d0e2e16640a4857c8a9336340318d4a8a5f03dcbd344c5826a31d21b5c63706761a7ca33891b110a50c4262845f09b203ac7f48e3d007e37bc31e863b1232231444d813506321cdc2b485850a861524385852d0a5e0dac52293e68ad30cec34f946712362214a188507026a0c0c2e4833b0c6e0da409a830308be137434f874d0e6e1c7438b81f7037a07bc2b48579210e48d427380d9209515a626e973f1b4e38d22b3c13506050efe09a8c1d181a1b1409a944e86d7163c3bd81690a910d561269802826b0cec2b494671226495c09a835525fa2a6c1df85670b4e04d454a833b0c6e0efc2b4875328ce246446285670b5204d467f8a9086ab0efc2b385a70b520dac09a871f0e2e101c9e0862112662a541aa8a908c430cec2b4946712320dac203978b026a2a6a2b4c13515410efe09a8a9686d704d41b58a9686d3161c1b4436b826a2a2c09a8aa1081a0cec31b83a106da37242b385a9026a1e64a339433122619ac45997c903120daca608ad686d70cec6e4863728ce244c45994330cd65f240c487370ea654ec34f93012f36159c2d385a9026a1e6438f836b12862b6cb048aef07ce15a21b5c1350c6e1d4c3cc8cff298230021aac71d0c421474a6e413586aa0dac19d869f0c6e04d41df89890e6e1c74c17871702a6160c2398903131a1d4c1f6840b315251324c6c71d02a60f546284989877e04d431b836b06761a7c1aa836d0ea61cdc1f6840b25fe4ef4a268d2f12321af44628cff1a190efe09a836b077e0d522b4c52d28ce246444d94f7123e1f2448d88851fd21a7c22f8d912ea20d942a1863d24290efe6e4852d077e0cec31b8dc90a5a519c48c889b0ace16a41b687370e3a2f84c17854308be302a1dfc6370676519c48c88c511361a7c1b68dc90ea61cdc38e8cff077e60bc2a1877708be189c60a43bf97d60fb420592fe826b159c09a83bf0ad2186e2d48c208ad304d41df863706d60cec34f83550ea61cdc6ed86bd09870fb4205944c877f159c2d384c286d3117c70b944928e504d631b836b06aa37242b387530f060cec39b92d90b0e) (q (ReplayFast.packedGroup 6 0x26bc72f41afb08e298cb5987230e621c6c1eb84050ace0d340d78137038a4f6c297982f07150f5e9ca984714c65acc528868d0baa175c1ff83d72f7e598c175950d011203f49ed81150cae56c2b31c27f258e56c6b278aba87af5acc391873107ae5d341c5807d2f4d566e2eb85db2b6241a4acd562983760d32b0fcfc50dde3f22768c5d517823b44674559bab62611c0808a632d66294439186830d161a34398867b0716074cb0f959b083e0bacb4f974eab37611c0e981010352566c20f561f8d1a1cc4040827f083e5d341f194210376593c5ed425184ea0942ad8c9032c361a0c33d85bd0df54e7e7b78f4305463a529a8c26504d23d02768cd8d2f1660aa531ca512c36298c67196591da1298e02396b30e461a0c34587310baa19ec2ed9351308e09dc11888bb0716298c0a9975ca6a31cc438d93510696294434685d50cf6176c9cf972518254e7e7d28f87085e3f129a8ca512c3617542ed96e90806304c768d5b11e721a0c33d86f70b8e1be2670c0470d1a19ec167822701fe0242533c5d70bb215c42494a638bae176c83498472d661c8c39885d50e36338cb74950f06960454bda83771c5e4f6a52bc5d70bb641a2528ca510baa3182528c5d718d2294453198470bae295cb5986232c361a0c398867b0e36299c67196e904ee0d2c0b99375310a1bd2533ca670bae612452887310baa1c6c76883491e8e0fdc6704ed194a2298c2eb8a572c361cc438d8ed10c4e175c52b8df316a5299e52886272d661cc438d820f14ce58a42eb8a570d061a2c39885d50cf6338410c974f177d299e107984914a2298c31385d7308e295cb59961b0e621c6c6c583ed14ce3b4672f840503920d3272fd6b30e461cc417382bd11765d241c54a67841e175c52b868d0e62175433d871b06923e4c67082191da22efc08a961f05a1298e533961a94af295c3138a6294cf188c33d868331161bda528c6232c361a0c33d85d714a21bdcc428a6687f70fec9cf4a678c4619ecb0d868314a21bdc2ea978494a36124c568a510bae299cb0d86230cf61a0c37a827d26a2397c7e45351add23d542f28fe7096e594a72fd61b0c4619ec34186f50e6217542eb871b07ce0fdc67083af30ba4dd2528d61b0c4619ec34198ad0dea09f42ea85d70bb6397c5288ff30c0e09447b54a518baa294c528810504fa1c8c39887290bae1c6c25893512692598c9f158ad8baa622cbc258a98baa294c52886830d161cc433d83ed2e9e3602c45c5d7310b0c0cc394a6794b6189c53358739c42189c71553ada75a4ef2c33d74d07c561262ea85d71cd239cc3138e78b08f175c2ed90692aa960be0ee841eacd759ac78f57498e461a34398867b059a60bc173838f083e5d240a681dd27b560be346867b059a0b9c45d57d1afa239a2c15c3ef1e8d5e2e73482191781586eb0d87b92f155fd61818e2aaf9b3b5429f8f7a9ccf586c733900eaf633d547c582a31d515eae7aa8fa9064a3baabcdc5d50bae02240438654af2f0c0c7105793860638b2bc5cffb1ccf175c733578586063862bc1d6531fc939c6ad88f389ccf399c31a86251ce1399e2ea85d72f9a399abbcc6cf1f155d9e7038dd90b4a383abaed74f083d5d2639187310bae176c128838b1c5e107ab92c2cf03725adeb5b8f2b1e4e10bc79156e98baa176c15b96b584ee08c2b26cfa908623cf2b14c3ff0691586eb1496230baa398c2eb961b1cd958a62ea85d70ca1588e1818e26a6f33cbc74e8f1501ce059c9bc561f81824bb2b0ec11d2d69586e6358627201d3de6181964c9e5b3e5c7bc84351e59584e363848d2f05104e3b884130f61582e25f8db099c3339c66c862719c1576e34086890ded2d3e5a98b4f0c562d22a9ac29703465efaa92c10126a54d3625e934caa3b547448c54ff8d324bdaa5cc6a72dad4f4e33c9766a63701fc9e98411263609ccb9d83baa96b0b744cd54a189765ccaa42d4ff0f1d49de1f6879286730ce41d84311862249daa36c53128d951ce35287390c56588ca005459a13a13a491e544f8e72587aa19c62330d94916926924509c642929f3c6bd2bb54f0636287672ab14e8e03b807b0b354b6625984bd09f9355e39c86990d6a1d4c96c8d5708461094b054d57a5b21ce434c86b50ea6414caef8d5712514b6634c873929725b5a968c0472dd149be3af840d2745498e02a80590b0548d604a9848a42b10cc216920ea3cf0d741205087822a5282825c0592e493e5620595e49c9f0bdc3a583972ef10ed635c82870d520ed2717c38b03b20e3a429c84110a5379e25884929b930be43a298729b8b1c1c3c747118a561d74c0b470f849a5e0a384c52d28b11c0e38787030e121c4492a4db18bae175432b4d858d4a38ba6c1ce17270a38f2427c28707e6102c4278d830e0e49ba6c1d2dd0e02213a6a1c40f2c7933fe34c878e986b1a843a0878e982709ec1184a69862a0a541f24a55924a1d2c9604a35869209cca924989826a0d3c1a582792909235e1518e888e9b14c42d3875d24c51cde1fb91f08e0b028c01c46378e261c2c38283ed0bd7102c2f4d55131165e143c74567826a011c022834c88bb066ca1043cb9582018c56b433b95b6018c562429f8d5e60aa09ac7170e6e0cec09a829f0c6e0f2c2f4845d0eae161c2b39467123223143bb961b0c4e613cc088b428acf2a8422ec5eb0676) (ReplayFast.packedGroup 6 0xe5c5ed83c908062dc24d9c07d0baa176c11a89b31e8627c4630821916e127c6a688ce693af5e6c90349b3835e2e9211dc5d70bb609d412941a384763ebc0d181af0835068e11d807d1f2626cc0d781a3072e274c9cf41a38e621a341f18f931366175c38d856706920d2c0d1929313e126ce02a8057136508ee03e85d5143e08ec01380772786275c09d96ae8477287c11d8a6b19d20fa49cf8d8c84770fdc11d4a538d661b4a50fc7310d1a287c1f18c7507da302250fc71b00fa1cc40d8834a93e3421c4d9cef506ba3d722a4c5491c59258e4b18f3080fb01f40d795992ca5258e79086071e71250e25384ad1fc10ce67a596c51ebd0a862eb85db2c9108ee4e983f907da294a0e2ce9d1d4614fc741407d80fa62b40e2807d13e24e540d786830cf61bdcbee817d1be617542eb98731c3107164f89395035e1a0c33d818504760614341867b038908eebee86f680fb27c49ca81af0d0619ec807807d030a0716bee85c10df101f60d781c52a2e01f20e2d3950d1a19ec13c827d1ea63e1c0e28fc505960a845b841c5a72a09cc7b4804f04fa3e1c13c8f5304b23f9480184a5008217540e281c91dd214fc70c8bad04320b6c15181311d4e06cc78e41c5a72a400c7f2868d0cf609f413c82cd272a296c0e28ee880fb4e547f29003094a01044f886cb035e175c2ed82531ed2013c03e829b1366250c1f3823b07620ce418c83371dd23d4c0b5853f26ae287c06e80908477013c2528041272a0e540d785d50bae05740c0817d02ee3ce47748f010a7e38647108d231c5a08ec1b192ef2759250e0d7939513661a3433d8fc52d3e258c0be8ee90a7e38b49cf894292c70ec405fc67b0d1a5a7c341809105d25d8c67082ca80fb4e540d78e6d02fa0ce41d88fc5008a176c2ea823100fa02444b18a6e80fb011403a939f026e01f405f959a9cdb4e548018fe51dd2296e29f8c3e93e34e544f887b9201d27c62ed85d513e209e4118951f066e011c2eb8e6d1ef2582c7e483ed3152189452d939f1801582e2ea85d72fa139b62ea85d71cda398c3138c6a93e31ee44f855b1acaa3b3aad3d00f1fce17947aa4f0facd63ce24f8d3950baa403c7f38f550bca31820d1c1a103464bb24b1c3e70d1a19ec1fc83ed12c627c4ad38f0f05a1258e34687310cf60f8c0d689629b231d1c6c8552daf9a3e0a9cfc68d0e62619a974c1af0d1a1cc42ed85d9135e2fcc4d9840918124ba41f253958bae06bc14085d52a2e195a768cd071b4a37340318d589b6313044af4a518d0619ec37b86fb258a0a04b05495f84fe36c2233c5d50bb65ad20d7c95f2f2606bc528900e835f257c23381af2c3617542eb82810cae3b4426093952d46071c6f98e2ca72b0a04b0586830cf65e4c37d4a4f87d236324afc467035e2944b0d8a4f12bd3cb61fb83ed1939293e1ca85d50bae3cb414096730cae582ca96807b1e1e56c4341867b149e1bea796c7230d061cbc33d85d70bb23cb4047827d0df21bdc18185c10a3a12442bc976720113cb60be868d0e6254b41dd8fc507da3c3c4f881ad07c53c3e021868d0e62417c1f195a7018204dc9764ed18baa175c140939e92bf257c76883e714a206bc1ca8a4f201d3b46233804314a2586c34187310baa19ec2ed871b1f8a0fdc1f683f914a60d3ca8786f70df23e1c2e384331e71294e341868b0e6219ec64e89d72e9e2dea4afc4670396257a527c5d50bae0c0c796495f835e119c528961b05020e5434187310baa19ec2eb85db0e3659ccb05834f041e543c37d83031c3238845278e2a88cf06bc34685d50cf6175c2ed895f14a60eb4768833d04620cdc167939508ce3c3a9cacc750bb617540d7895f14a60eb47688231066e083c1ca8a510bae3f141f698a91802293c6c54f0f8baa175c32b960b2d4613047874ed1835e257c52983ad14a217542eb8ed1272a54b4acd86572c1612ecb0f8bc11b1a373c1f596579d323ecc2698fbaac3f17542eb95a71e8e3a647d98fbb09a62e841518f732b635a8c7e455a787da0fe45c8559b9d4e3d4c7e282a717820fb45c85395835e257c5298a510e621c6c1a793950b6e175c38d959b2b4e403aacdc5d50bae12e41a0900ea72b11bc9ca539f8976195a237c5d50bb211ba9cac3e7035e0e542ea85d7272a0c0cbc98f2d9c3238847158f2d27794e564af8a53035e0eb45288f0f2c16403a787cffd1d523f9c6f98f0e9da3257c529868d0cf6100c1684d918d3e36426f9d6571dd5294e0d78a5106a61a3433d951f2ce659fc52982d1059a09f4999952d030a05dc77490031e02370429f978294a710147688b731f89257e0d783950baa175c4af8c610d4631d46348c7307f24e524afc68d0cf6294c0238fff12bd294e6f98a8714a21a342ea867b273e0ff4bcf82d1041e294cba64a4f949e5eb2529ca53285e29ba9cfc4012d554e56b6b8f2da85650a2787c4d31b491bb67448f2305463c7a03ec5db0bb201f4376496385a2258c4af974c87af3c2c78784351e0906beacd81af2d6e072c1eb4a6386062c7a1ebca630e621c6cacd81af11ae0d34b5b868d0cf60b342029395273e0f5c7918f411daa10ac1928f2d08222aea9cac95f1be62a1a72fc3031759235e0e496b687af10d446b8f1e835f566c528961b035e0f5c79c86ef1e790f5eb0f84311f4a1bbc7d441af835e1004b0d81af14c6)))) (q (q (ReplayFast.packedGroup 6 0x6ee24c81ba817f1ffc05f8339054102fe05f8ef70ffe23e41af8fe2837717542eb8594817f02fc0dd8f7a873f037ca9f40bf87623f3c05f80dd01d203b40718e9d1e5e3afc05081d301a502fe7af825d07623f3c05f8f5f009e00f42ea85d710961f3424c839e90971a340b3816b1e5e3f840e996c7083250841d9459586825a5a1d8c407017e1c8c341867b03763dec1d88fdf0c521ed42ca807d0df21a8e2068bec8c5317542eb86cb0d9e19447f243b19fce3d7c0dd8f7b04ba013c01e85d7252e3f941fd86290f9a03b41d8462982ce0ec62e38f2e83773f9c13e8177017e3d7c027803d0bae24243148fe507625bbc1308fe102d61f3406e81bb1fbe090e37982f083771cc42ea85db0e3603bc0758f2f1d3a543c94d40bf9ebe013c413803d0e461a0c2ea867b0bb60d4c0dd805506ea05dc3da8fe70b2a3f941fd82610486181c7ee823d03f63d2c023951f04f208c419b87b9017e4dd42598fdf0df23f84a87816b1d3a03ac3e645e381de07a22cacfe30e461a0c7f3868b0e5e17542eb929706823f7c25a84c11fba13f42bc8fe10aa61384610439f87f60d047f241bb86a61ffc0dd435f8a96175c2ec85570ac23f84b618fdc86730de41a981bbacf63bda058c04f04c21f32002cfe7000a05b40b88f2f0b8a3f82002c1bb000a0d7c12f804f0baa176c05884672a1e0a6c74e803b0f9a1f0c9b28825047a004c05b40b1809e3d2cb4c81fb283d00161af8005008a097c027868b0d1a17542ed835306ba0d6477b8fcf00aa045484392ed19be07740ec80b11e5e3afc78a950f02da0ce4b5d969929250d7e2ea85d709323f9c4f08fe52d2e17044a1433981c2039c75f8e9d03ba028406e80d2800b0014797839507560e7c1ae8ef706be0d5c76f8f4b064a07ec0b4969104be08e40278e7d0b9606ec1d08fe70c521f343e887c300e64d5c40d8891104a225414d8339047e275c3518fe50c0e18942f18fdd109612c42598fdf1fc21654aa397350a2e14ac18196e31061212e2eb85d90926299c2a597351fc118a62ea85d709320fec4f08fe487f712644a184a1004f299c7ee4005872a0eac1cf835d1dee3b7c7a5832503f605a4b48825f0472013c66f801f004e04240ba884d025a1fc43fb8825103e08fc19c81bb000a4cac30686291fc90eae398871b2dd20d2c671439f9dbe05a4b48825f0472013c7a581fb064a08f441388251036212c19c83ab03760fec3e1863b1fc9001608081bb073e0012426c3fb1fca1dd47f085c51fcd0fee2ea85d72d463f9a002cfdf04be013c1d5884b109a209411e800503f64cac7a59697093a011c13b92a31fb90e7e080825f009e0d741cf8cdf1dee007c0138109022a3b7cb48812d0fee4cac24c93f52d2d06ee12f806b00ce294c7a581fb14b63dec53581bb1e5e20941fd823d1dee0d4c1ac83970742337c0ba8fcf022a04740e98edf1e2a056c2a596cf0fee1fec40f88952a22164c14d8fe1175a170c75f80e51fbd06ee0dd8ebf01ca27947ef4cdf86a60d741ac8ef71f9e05d40e9815493cb29ac190cf2f0b8e3f9a0ddca6b1e5e20645298f4b03f6279414d95112b960c8476f81bb1f6527965358f2f103227944258a531e96019c12f8bad1f9e0d6421183ab1f660c940dd8ede975b19ec0ea950d25960bb413f85bf273129ae21880ef01ce3ecc7f38fdf1d3a1bcc15e82ec93cb294c7a580dd074a2794a888ef705360b6c7bd8a6b1e5e10ac07080e71f9e3afc74e81dd2d4129ae1ca85d514d63afc0728fdf2efa3f943ba85c31fc129ae2ea95411d3a03ac7ef977d0b86171cb2f4a5394a63dec52dc0ed01d210bc7978e9d037e3eca529c5d50bb65ba4a878fb31d3a10c40758f2f1fce171c7ef49e5872a08e409e955507420e947a583392a220a6c16d8f7b13ca3f7c0758e9d2a82039475f49e58baa175cbbe8fe50c4e18d47f386f31a75278613f86ef0ca926ce0b3812c91af119c14d80b68def10d47bd43fb84be0d7411e43c983324bb210cc40d17b906be313862518d501f603e840725d22a8a0d1c6d325ca33fa03ec07d035e068c1fd86f704323f2496285d51a721cc438d8d4b0792188c7d493bd12363fa4bd6820f2c522e9237bc1af034627844f283e70dee352a10cc3fb1f920fec0d785d5034634e4b748fdb1eaa086420d43fb835e175c0d18d410baa34e44d9862307f60f9c6a5869f277a246c46388d705aa1bbc5298d44943f3b5c21a8ed491af1a3433d81af0baa068c69c8d4b1366188c1fd83e7277a246c7f497ad041e235c0e582cc91af06bc2ea81a31a72352c4d9862307f60f9c9de891b1fd25eb4107807d0e621c6c5c289d719be32241a681bb11ad275e37789d687f726cc0d781a31a96188c0d785d71a82175469c8741285e083c1fd82d50dde3514359954c936706bc2eb81a31a82175469c89b30c4e35224d9c1af0346352c0d781a30baa34e44d983e7277a246c7f497ad041e07240d785d51a7201f4398871b2c9e499c644421987fe100410c49b3835e068c4f089e51f8a1bde1f6939f19e90fee0d785d51a7201f434687310cf61c6c1658349170a0fec6444219970a086464442538bae176c138825287931a0c33d86f71ccd045e02285db0bb202a408b80388347068c1e48a1f07fe26ca50fc3c90802068a1e4cc750baa31843a081af034601f420d8c091f2e) (q (ReplayFast.packedGroup 6 0x2eb639889e114ae016c00280410d1a17542eb8f671ea23c6c77f8fef201207ec22185e50c0e5b7459d8e4910f207743de83e5031a35f21afc4bf06bd29ae050805300864bb43978731027a2792529ca530281296e2218478827f52fc09f4a53900621f423c49e181da03bc4f08f7e93cb071c09249e18b763e2a4d9c0e7014e53ccb7e48d7821a5afa45dc49d265522567d084311f75213607b84f68fa71bdc150966488df04343e9400588de00123f6c2812661028e02a80a28fc3096c7ab470582de058477e46f780a2013c7b043b5898e102c1da4655805a0534069462982da3e8a2cac0ef2d590fee341868b09fa5a220d7c5d719a20fec0d7863519b51316088967688b30a0495743fb8bae337466843c9881e01f20cbc19707910ec641687ec86bf17542eb86f127650a861bc82a086a3403cbbc8ffc847708ec7fb84e31fdd0ce63a084c486434b0c19085530aae3be2190cfed0ac23bf2161c1752de508ee27384e91fd5050eaae80b68017138caab4005800a3b7c0de8f2f001605bc7f085b71fcd002e0028edf037a3cbc0e38e9d03623c540e48fb3001659d208bc0e72ded02c602994a881470454976402780a6045a00bc5d70bb2379a006d3652a9d002e14d82a7054a3d2c2338f7a800b00140518f99024e09a41328f7b07563d2a002c0051fbe028c7cc816900163bdc08580171d3a009c09687f7001a207c07885951ef63d7cc238252804f028c7cc85d50bb60c6419283231e963ecc1618234802f002c77b810b009a00147ef80a31f3205a4093803d0baa176c075800d025a0c641928f4b0756596411a8f7b1fca5a5c058400d821601347ef80a31f3205a401e85d70bb21fc43fb87fd26561264b4b849d1fba124c2a5814306a60d7411d8f5e801700147ef80a31f3205a401e8055004e00343fb832100163afc02587cd10360ce47a583252d9e04b478a8109002e086c1a88e9d054e06dc7d943518bb617640218704867300147ef8321004e028c7cc816900163afc00687f7024e1cc438d833906320d2c096810d036e3c5219cc0a3024e0eac7bd804b1f3205a401e85d50bb6596411a8fe501630a6cb43400b800a3f7c190800d0fee009c02a80a31f3205a401e85d50bb60ce47bd800b1e96011cb0e8f15021a04b418c832306a2596411a8fb31ebe3f9414d82c301623a749b2833e801700343fb83391ef600147ef8321004e01540518f9902d200f419296cf025a3c5400580172c3a1f34021881b1d3a0a8c10d433981463e6409383ab1e965b3c78a81d72ebd0c8606e80e501d603bc75f8e9d1e5e06ce05095be801b00147ef881f001a03c42ca8f7b14ae3d7a006c0051fbe009c0518f9902d200f4995804f1ebe003404788ba801b00f40028fdf004e028c7cc8169265601447ee800d0012207c3ef8893024e175c2ec849109ba14540d995cb016e3d2c74e83ab0382072cb5b41b380963afc0278f5f05360b742978f7a804f1264254849d004e3f82002c0a3024e1cc438d8005069a0eac7bd8f99086a0c82002c0a31f32001479786f703663c5408680a31f3205a419c812d0fee207c09383ab1e96175c2ed8fe70de641a41768f5f05365442002c0a31f32175c2ed835f000a41a47af435f87623d2c0d98f15021a028c7cc8169067204b43fb87df1ef60d7c74e82a3067d0d7e7bd80a31f3206fc1af43b183663c5408680a31f3205a419c812d0fee1f7c09385d50bb60eac11a8f7b05360cfc74e82c306bf10bc7d9433f812e03a405b433983663c540518f99067205a4093803d0e461cbc39887290baa175c2ed85d90e360c941918f4b1f66011c1d582332cb24f0c11a835105863dec0478fe505363d7c74e80e9009e553c3ee87d1067e0fec7ee966d27c106ce0d981ab1e5d06ce0518f9902d2049c1d880ed01ce03847bd8e9d1d7e0eac02181b300a65874b578fe31dee0d7c22c43b181463e640b4803d0bae176c21884351fce3ecc7bd86f32dd206cc8348f4b1d3a3d7c19281fb05da0a6c3f08a58867317542eb825904da09a47f28f7b0de212fc32a41bb8d4257c2051cfe70b76028a05fc2cd0809028e05f881b007a0ce47af804f0b2a028c7bd825d109a3cbc0b38fdf0c5206ec3e887e9107610cc14d83b11f663a740d995411e2a5aec75f484d81463dec05f881b06723d7c2ca9365109a070474e484d8762553c0d58f14876317542ed829b0546552c7a540a3817e206c19c8f5f0b2a4d941d88ebf01463a7404a88951e5e02dc14d8467109a3d2a44ac3b11d7e028c74e8095017e206c19c8f5f0b2a013c0dd9365007a059c46b8f4b04b65c72051c27d01fa028c15e82ea8147176c2ea950f1e960ce47af80bf10361fcc7d983272d4a0a6cbfe80a31e2a043409681672a4a3cba425c10d13650ec605f881b06723d7c2ca87f300a622547a583b11e5e059c425804301424bb408481cb1f66275e193812c909700f419c8f5f017e206c2ca88951e96096c0dd804f07623a744258fb312860a6c0db9378928703dc9a9489580a609f405f93650baa176c023951f0462543c18c829b1d3a55dcaa7815f1e2a587477b43b1817e206c19c8f5f1e960ec474e884d83863ecc425c2a72d490ec60df954107623eca2cacfdf0baa176c07880e501d603bc7bd8ebf1d3a3cbc0df950f2a823ecc7a583b185365a9219cc2731175) (ReplayFast.packedGroup 6 0x543c1af82531e3e3c3c79081cb1e560c9c09695612d8902c60e08026802f009c05881c10036019c0028f351d9e3ac429f810b01ca04bc79987f12cc2005c3fe96d11e6102c6013804301ba1cbc3988053014604940cb942c8147010c2ed85d90161027629f8dc0804f027401385b501d6006c79985c51ff9009e391872f0afa027400d8027014607ec0c885bd1ddd07ee2de8f34832303a400d806700d600142ea85d70b7a3c8c798835f14ae110c2ac896308fa36a471b887708be229c2c840a3804e027406f80eb00361a0c3458f331df63b0c7fa81ef1fee13f403580dd0322502478c4027813a037c075801b00d600142eb85d9002e5c2c7998efb1d863fd47fc8ff70aae07bc0c88f19004e3b8c29f8dfc813b006c744809d1d3e028c75080e51d0207bc0fd40a38b86028a0fdc09d1d3e006c744806b03f6171475441fb800a11547528e850e461cbc2eb85d91d4615f42ab970b1d4e06447438027038a37f20c8c557000a175408896771646117c57740a3acc2005a04ece85013a3a942b08e8302160014221801b1d1211542e584e11d42170c0e29566813b006c0de8e88803701ac00280e701c2278404e96951d020d7c52b8ea71d1a0f1c74f84430c0e006c74280a31d0e04440c8847d0a0659a20c8c3c71d3e158475240a3800a0f1c74f8443004e3a0c752856100b75c5c47c401b81ce02744f0969506be3a9c0708e8114ae3a341e38e9f0c0e016c029961d0035016e00285d50bae011c0518a488037027407389e101c23a0452b8e8d2d2a0d7c75383c71d3e181c02980050e461cbc34687310baa175c743801b008a05cc02d8e9907c630041e08e9b03ba0ddc2bc934d04ee2cec051c5e51d15016e04e80e713c203847408a571d1a5a541af8ea7078e3a7c30380052dd23a2c2f285d51729006e073809d1d0e27840708e8114ae3a34b4a835f1d4e0f1c74f860700a6037400287230d061a3439885d50bae458cb748e8b0bca006c5248cdb25da3a6c1f28c01167605343da83c91a6d006e04e80e713c203847408a571d1a3a2c0fd80052d2a0d7c7538e83021a0f1c74f86070886016c03580410126006c3e0886d101a5b7423e81910b4a3a9204ec9e101de037404e85950396014c0508a571f763d8c05183fb0486336c27b43fb8bb61754a878f4f20be3b8c2f396a4848703bc04e89e1000a176c2ea950f1e9e090c2f28ff90b2a014c02180a125da0374397873107f6049227bc4271fa10fee13f80430e461cbc2eb85d907f65c2c951817f0af9028e077809d000a176c4f085d52a1e3d3c12185e51ff2165452b8f6300a6010c05092ed0212072c03380dd0e461a3439885d71032207c3fb80a31df656bc44a835306ba3f447d0890909ee035c98783e30835028e7dd80430145090e07785db13c21754a87809d1e9e165452b8f6300a6010c05092ed0212072c7dd806704863f443cd8819103e1fdc44a8efb0147028c4eb8ee2912b019c1b195ae8f3707ec03480dd043a179e14d80c484872784121827d01de176c2ea950f013a3d3c2ca8a571ec607ec029804301424bb4084806700d20374397873119b6543427b83fb1df6049414d92af043a3fdc25988191fea1ff42adc5570281090e04e80ef0396225204ec5db13c2175c83480e1013a179c2ad8ec1000a27841af8ec90bb61754a878eb30bca037475a86070f3609f41218eca8f373b1476485d50bae3ae43ba8e5a8bcf038404e855b1d8200144f0835f1d92176c2ea950f1d66179402180dd0bae12f42f38eaf04a63ad43038a4b2692611c75c835d1a6d179e25e85e7000a038404e855b1d82110c4f0835f1d92176c2ea950f1d661794021806b01ba1c8c2eb805502f24d240488eb904e23ad43038de90de6149cc27887f1d8e01f42d5847c8de707ec0358069105a208443482412d8a0e6c32245e7813a156c341868b0a09094e02b82532692611a2e5c06700d6294a2adc7230e5e005c2ad85b50af9156e07089e1013a00141af8ec90bb61754a878eb30bca12c404f8a671d8a3b24002855b0a7e071c756455b8baa175c28e8e111c250f1e27a809e813b06d405080dd013a035a04fc5d70bb25d0204eca6b00a6010c05092ed0212278452b835f0bb61754a87805b00ce01ac03480dd000a010439186830b96137427a8bad13ca3fc47808f691e3a3d4c73f84430146336c0fd8ee90f6a3f5c03e879b0f3a403c37988cf025a1fc43fb8877100e1eec40f8479013e027494a96c50ab6169c33b85e703260f1c41848cf9dd2176c2ea950f1ea60c9cb2788cf1f8927962ed89e10baa543c26e84f513ca295c0028f091e0e3c5cb6e81fb10fe20b4ada49e58142014c02192ed01ba279466d8cd101a5336e0ee80d293cb1cbc39889e499a3176c4f085d52a1e0d7c050805300864bb40848a6b09ba13d45d687310e46295c0f380670d061a343da81e107ca01f4051814d19a23b847b08f4d1fe61bcc66d881f0fee04b4b6783271f3a233c7db4cdb800a5654bb74cd180a6010c05092ed0212278452b85db0baa543c02d806700d600142218cd11da63dac3798cdb0fe221dc23c85530b823d9266dca570bb61754a878f3f00a6010c05092ed021204b4b6783271eb2233c7ae4cd1800a110c2eb86072dba300443c8cd11e92103c5f54cd1800a01042ea85d703f617943de818d1c91))) (q (ReplayFast.packedGroup 6 0x1d64c4e4da78e86369a524c7411491090e02582429c171cf4a524dfd8e8e57ba6f3c6a11f55371e3508dc691931ce44644dc18e8651e26d4c6a12fbd35f609a929c8087057c0214cf5821a5a6a52dc49b14b5338e1fc94b8809312cc0244cdf84b65ca21c8c53530f90c4e189839099bb04d4a124cd3826a520a668c13528e1323e09a95d4869304d41a4434f826a0d3a1a5c13506951d3e09a874e8ff304d43fc47198e321c6c38e871706612ebe09a8bae86cb1cec1b24a758e7e57aa524c7812929289e3a1988891831aac4604a0f8eda4d624fac13524cd15fe17c857e90b31aac42c48438e7e210a4ebc73f2995274e39c95e6939b1cfca6749c78f0a60e24e2c7532bbd270e20697b29383148cabf49bd99a600124ddc69b307d02e600f84c104fe4d82021c10b0259002626997610fba02e400480150085112e225970c936f26d430a93e2936b04d4b6648bb81de22ea34ac4d30d2926be0af810b0ac2196cb4249a988be323a4d0d80d07da0fe453a499ba2c210ac8f849958f8a49b417c95d30cca0f322f5c75d0bd526460b7816d0ef525fe88384e3221125de02c805322de416c271916c92e749fcafa8dee869b04d41a6496f826a4b1a152c2a5067d25a600f956892cb1584b7b495981c2235a32dc7eb10fa032400a8478865f09e439a832f0ff217cc32d83410d7e1c3a4aac03b01d61f3a49cc17f2e1124ce07380ef208d239e04480870cb1234639c87431c1522be39c874511cd215e2d58b208dcb10d421591be8d2b039cb7e4627894612ac91745678ace459c21491588acf10d4a64454d839e590a0a0c165028113d642b89210f8e247c2d086630f25020600f8055270501fe07284e3019501262b8820b006a124a023c74328225f22021c04109a6128ca1b40218cf21a24168401f803e264402389a0803f26844d48741003e25a40408021049e010c4b78ce32492241cbc3401f8dca26a4021896f07da01fc00f83070ace26841ca8739008e26449de8919122623149439429132a01243138cdf079a1c343bc862319ea24ca024c9a9008625bc1f6801f060e159c1ca89a10dca011c4c893ad09ea100c4aa404793521b94021896f07da007c02380492b4251ec34a86ab12aa337c2a696d68dcb010c4b7807f003e011c024840912d224cc372899126725682372c9a9003e010c4b7840912d226841838567072a01fc20383ed277a246446294292b3e2652313ccdd003d153600f8913123e4a1c3e483cd086e0bd41ca85668087234400fc973008625dc03f854d2b3e007c4cd85090d6e26a4352896500420204313891b118e1b44311981d2db224ca313c6a52b05153600f899b0a121adc4ca89a928e62682041c4e923a101fe4bf89ae808725fc4d789a112ca1cfc021802101020e944d49585123223146c98995126641741278969268e6072021c99b003f007c4e3801f00fe26dc4e683ed01065b5c4de801f00862464462897f13a64a2444c89c08107007c4e686a5137501fe00f89cd0e72010c4bf89d300fe24644629787136a1edc47f407f803e2734a2d8cd112b1010e00f89c7003e188c02189c312fe274c31389c519ea24e200fc97f003e26ba022c5310b41010e02380491491007e040807f077626a44d080810106007c2ee88af003e0e9402380490f6e4e3a00fc0470092007c524801f074a0fdc3a28781008a010c02380490f6e22648c191f91f4e40f48648a2713ea0c7c3ab84d324be481448c88c511fa16d492e854d2591007e1d2808101061b943db8899003e22be32b80238ece613a00fc045219201248fc807f003e008c0238083115e18042cd84930e2e48249c9853f2b9a514450746e58086012435586e30dca27d48fc89d7207934de462873f074a5f9a67ac7670d82008404093910ca6093a671c97f135e188c313981d132933868de9037054e46024aad4b512a9337e1438954804f009c845908d09c2422266dc13524f925fe4bf89a893071d4ca26497f930625fa4c5c7430b526152457c6ab115d260e4c5896919b626849d887430ea6338418384f50ace0f9c66f839512aa1a9ca2d97d925fe246435e8995118a25dc3bc91fd0c4653544c14ce192de554c4b24cdf92de554c201896499bb100c27a4cdb861e33742b3839519b6268266ec9a112ca0e9466dc9731c2e246446291fd12664c6c4c14cd18d5a4e5a457c047009222ba4c5ccd1131610343af874331120bdc4b24cd199a225bc468c13511a133463a18a66975b5f6c93f4b958e861a94a08927e94a7117c5294a6b8a5a583a533c75f07da606a369c6b50da5294e938938524d1292635585fc93cb1034a3549e18d6a1a6437f49d789a648124b1c5a727e524f6263943892130134a0548cf8d56180244ac6990f251ed6269972e8f37025406f81432a7d179ea15877e8b971d1ca03459583de07822c8ca99251113de34c930089eb04d4183985c87f74b5ca6643c9927a16a44a343c781f20f1a055c0d7006200bc05580ad0c2e39d424843c7896213d42934253aac25b3a121c0e52e4d07ee3b5930e83231a84b1f4027804e48c4271922c804f13a4273922a802f006c013801703823bba058c00508aa37ca051c36d191d005e01381c7004e06d400b80270086006c03380dd000a115439787310baa176c09280a301623b3c758810b01ca038c7998f23097a) (q (ReplayFast.packedGroup 6 0xec80a4345868a55e492c4f879fae3e1a86bd23b093648ca858d0d72152058c858504181ee034c06c8031015a124e24996caa05b3a1427e5021a1ea05840b690e30d9e43ea809d04120593f5e07690129f0f404c07880e920413c3e27f84b323f51bb678786ed16cd354e00282c91d1e3dcc7c38fd71e812cf66a98b3d0c562cea6a9c6351aa543d60b0816d21e9499e0928e80a36f46dc21391c0a4cb03bc02681612e4e5c6a8fdc6c91177140427f84cb0925189e07781e9102620543e888bb0c4d437602690dca30f13a48fd50ad81da461a822d045230d42ae0b390aaa08b03c48565041a08a1b3c82052598bb61cd2927c0310925491e0279272a1bb014402790dca463015c1388090a45f0adc176522da1ce134c8755207a40a10ac91151af812a5b8286bc16902ce057c86b4fe380a63f8a8d4d14d237a10c48d85031a062493c250923ca06312ac24e9246a027404c07380ef2061404e80f80eb2289404680991a901d6039480851a9a042037c82c501381ce03bc0709012a32346a421591c0a15705b40b090aaa31b014c0798090a30f54bca949072a30709dc13e834c803b12dc00e511783ea07dc04846d98856445a36bc6d90cba1b5a0d1c6990e72068a8b4d1b1229a10ac8e35163a0f245348628959224944d616e8b64803b03fc00e512f85ba2d7a884c2d527b210cc2179158a1b3481421a917090e3059c43850ad81c6416284bc65927820242846c059095e0242845c1112cf1422616e8a70a0b705dc82d505f82ce4aec099505b81020eb40ac487182d6057c86c446f82c205bc856401d803a4a3a230c11d02b1003e0b380a708de1fdc007887108c11c863958721098212d42bc4335826a0cd439a45f78bee11c2825c2b92ff9410e821904b04d609748c8504ba086461c13091aea087097c136826923193d2e0bc8ebe8a071564b68850308fd3ac631598a5179539d61878eb08bcf1ce41fb83a50bce5b5a008d37d0a7e004400c8f4a935f13a44d74dc5a48a139c27090968013128c0044ce199c24fb473a45658a6215949cd43f387e60a1c3538dc5079940eea6a8c36a0470b745b04f639ec64b724b4c181020625a2761c0531d8526be06f89aea0371274b75500989c65b7c3f7847aa00700f4b494ff382de4db2103c5f5040e112c39a4ff181f2014c0c289688a4f041437884bf0a4d183e101860f097617d495696e505753fbe08596689fd71e04c1345eb85f20fa43a285ea9fcf2314b0c4fe58b4e49fa5ddd7b717753f8e07b80909fc3015c13a809096d71ad45b54fdf8e8e49ec8d24fdd8d6e1acc613451f8a3e14640484fdb8e8e1d2c66c4fd7854e17945b34fd18aae3d4a7e7d125225e1b3c89a43678ebe0d9a7ddc7532c313ece888952124153eae28e85c891df0be41f483cc91b308e497d454f8eae23644628fd30c12153c3bb41a1862e06841ef4855841e0e541a4439b87361d643bd483388be501471e44d18d6a0a1c16e840b07d65b54419885511de13427d4c40d0ebe0fb417e8f9d9386554448992768e231d2c17c87109f33442c269901a9f2f408c8b484d322e13dee13d828106993de635c87069ecf191cc364f638d721ad46314f61866e08ba7afc28f28693d5e04b818e9ea705942c9938102813d46206925931413d3e1f195b70e620c5c75a499587e226527a6c66b0cce49927a5d6ff09a656727a4c307069104fe01e816701da1f0a009c25d2ab61fa40638011002604fa2adc1110ab5032e27380ca9e5f037c9b7839e9e3f106c0f04f1984ee0d221e7c713079d20ce14386b505ba20ccb1a431d8b9a0c9c18e97e10bd93c5e77f85a918d13c1e0c480469dff3c1c77f95fb0f323c561818c369e0f2a6c77fd45d0d8a194c77ec7991df70c0c5494ef9898e58e4a004ef78a8a1dec75cc127072a0d2a357c26f1abd050eb7880950285141609c834c818b1484b2d40a5814a0312125c24b0c9660621fec199278d0f56a6a961304ea0934246876f0d8e556475c857907aa05440bc8e851d861412116c3fd2f3e0a4418494c30d5e08b4bfc4ee38c264a4a770c785267d297601d8041208a40ec3ba904292471d0c762944931011c1e1f6840b25ba249493687c50f221c1c4914a3b8e863b1250cc415262927de51d8a5d1432207c4fb48cd80760104263869b119a3b1276fc40d2c1d3b5629282e90df93b2e20692fc865b00fc01e839705ee1d2c1964ec98e8a258a762c52d29ed2226966939a903f1d0c29694f7113a221401d80410d4a53b235dc3f707da322a275d6a5064e207c3fb8042832f1d8423b86bb0b4a1324298888909d5007e00f81969d87007c9a64ec1803e4e7a0f5c01f03d53afe00f904a8623007c1884eb9803e53725ddc01f17753ad600f94b69d67007cc264eb1803e4d12757c01f25013a8e00f93749d43007c9ae430d803e0c3274fc01f2691183600f860c9d3b007ca594e9b803e5462746c01f27b93a2e00f93da8247007c0914e87803e4d8247ac01f11e93a1600f93029d03007c9764e7f803e4a9a73ec01f254500e600f80388123007c0484e75a07e0a8c8c240af815e133a736d8a513ae2412733c01f0e5a0c5c18a8291296d396e00f84bd2679256e34d895a9177014445d47098f0a1c22724c0e72c0937261f88dc894b300fc52c4e378d4250c2710c66530f538663cc943a9c27) (ReplayFast.packedGroup 6 0x1ccc123532d89763f8298dc3070695456e8b29762a0971a0434486f8825b05ac0964429a0960ae4017977e8847108c8ad8429229d485690a91bd084e471a982d21d0866478a981c0ef01da47625d7c635175d4bbe09a95e8a40f2c4419d8b289cbb1a9c9034d3f80c634fa6e1ce1f1b8638f472e52ed8186041a974c73929ad35ee6bd8b50a5cf1ad497852e385f20fa4a4e4adf95b22b7c22f8ad4909f1a6435a884e97572eac1f58d6ca5972b9c1f48ab8a5871ae4212c6a7109d0fce93687c507e5108e9618425084644ea961d151085e44fa95dd3890a294abe070936f2a552ba65a98ae915a6018c58f52ad8d5a4c12953ca931516018c54652a38cfe1a1c37d4d7b95ce0db45684d359a6a4f346bd4d8798d6361c9e68d4496eb0c941518b74a1af4cb486b529d9fee60f294dc75308160be4a53925ca52706149994ff7898212f437e4ea5800a3a9479b8ee71e363fdc4d9c4d3136549f61d083a518f515262a48e78a4b71cfc39e8cc08017134c00552598ebe103417b8a269223496c488866b124a1e92926c6b92fb1423e490908ea48b014c02c84fe849b093401c523d862e0f6475a523582a6106a173c2e705d20242919c40b15193b7e3af8edea45b1b0cc0484fc90c74bd43c889131166495c4314f51872e3d42903c69f16cd3c0600284552d2e3ce47fc8ea72e3e3c02199c277066547d69039170a0af139c27090569c5f1a6497388948b071dc42c187331c5e077a8f9c6992e8a22528f2c6b50d662d22804c49d201144e604d91aca26f110c24d847ca1b748b480c50b5a16a456486d913722720c94a8146398c72118a733c7311ccd00260758008a35b03bcbf250a782ce429a507c3d5141d095ea448256a3531e64b1840c58d860312065c0e50195156e0b7855aa2ef0404b0b44d18d36134242bc5a910ad45be12d955e9c331da470c516982be56ea237c16708dd3d8612d976c899709e47b0439189960e4226dc6a109b53abe0198eae8c431cf43104131807a04c28abc7452909429e0739234a0931acca394f03a14e1e6c8244247848e0e3a776ceed05163c0a887c7930e8661a2883d45f2e02160a86fc4b92e65159e2b39168a1af13fc9d5868b0d061402001c0032cd13916883910f0c0e437a6dcc40b17e92e465c893cd17092e3e5c791ad23ea10b48ab4cd59b7233526eece4521ae16a42d38ddca1af378c2d58e30a1a74b7c97186d2a13303bc076911ea043408407780ed23b540868a480f122dd404e857810d2225254e16e8b62861703bc070909884af4fbc12b830b069109562db902112a605fc2cd945d0d924b6426697131e1e5b040698953038e16dc2dc817f0b3612e430c97130d965174919922b23e6404c7c38254a08f03e4a164dbdab0a50ac92e4cd599aa36f2810d1a920414106bda95fb24d140864a981c70b6e254c0bf85b90b0a517436592332e2635fc915859b0972404c7c382552d8203648694255a2ee5174afd825524d243741dc90212086435a7e7cd6307d232ca4a9c953208216dca2e86cb23ca16d47e7501589824cd24a9d04712a616dc0e591e5261e1dac9159014a3cb16d44a990410b6e51742c28d7f01aa434e91e8dc59b8a516492250478382254a820c5b72bf6254c36581ef039648ac8f99015adde44227e7cf0f2b0e41024a9d1a90b6a16dc7e78953202a5174b609047281a5b0a823d30f0e461b243c491e509f940567e789532d8203624a9c5b91f0e3f3c2db945d0d963c3c6bf904702f25234b84895306ea3f5c1c19015246645dc86990432525411e2db945d0d9648cc2db945d1e1e35fc7e78585208e371491ecb0d1616513c58351e58cfe245a866c0e901d647723d9c7b30f613f3e2db945d2bf648ac12a86cb246647cc0f796ef1f9e073423085b5215649f47c3917703d2204c866803b215616dca2e8d7f24b13f3e2db86cb28ba48cc8f981ef0b6a49f48698f8722ee06dc0b38fcf021a440eb25831923c94336b7381db1e1d3e667cc91029c3b105470e87b38f661c9ca6d5047a062442c82390cd247a49344d7909ca037138480d529783b65062023c4c7008d4a560b3816d2191479604b967503d20a6c40791e508094a4e0b390d6a4b340c492c50d78c4e5c748a990d6a273456486d835d227147961de93b6a15b42b48f2528f8d662a6a856d18f0c0e475a822d0ad20894a061b1835d23ed438688090e106b243f28d4c6cb23e5465612f9194a21344248d4527da06e41243679046a1a7431486986cf219949ee86c91dca2ef45dc8a643338666512a009c1630025020e0419072885310a489e52678e621cbc9335273861a0d2a934c1153121004e1ae801289271b2496c8492a2a7189c8a9971ca457023c91547ab8f561b24bf65259a08643743e85013808200ec809523389821964915c08b0b3547ee1818e10a3e7561ca78859a88c305e423042af857e0aba8c8c27f1fc545ee13b8fe285a319ec34682d0a2d719fca4851658cf261ba858c41503c936e631a862b1b7142ae85590b09aff12cc24a477f872e34523bec77d0e021dfa5c7cb8f085210d48b24b8fa38a10ac8a442c596e60fa46bf917b171d0ace16282b2a2a7129c250922aa1f7454c8c88435085a47ca82cd16f20b213a48b550f5ae965fa472e50e3980235d46b181971af14056028804f0096418a7ebc03d0082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a0c2ea867b0bae1bec1a886511e093b7600284550baa175cb2b8fa51f8a3a6666a8dba9c373c9c795801b1db92d9e2ea85d71c3500260028ffd1d523d0c00449f3800a01045b38f3c86a31a0c2ea867b0bae1bec32883512cbe31aa190c32113e5272626989c899af00142ea8cc11952117c66b4b758e620d2cb55800508aa3dcc76d8f471d32595c5ba8f929f4b00147a385e51f893e8e7d1826d04c23d627d1cfa504be3da27aac00508aa17547e48eeb1eaa569c64a832719ad3e2e5b98fc89e373c6c79e4f05945626fa5b3cf432e3926fe346867b059a001422a85d516cd1bde52b86f682633cd47678f0527b626fc0984ed7a7b600221a2ca111fea001422a83d7086a3b5c7d1966f0a7e003a19bc00508aa1c8c39787290baa1c6c13c833706893c6e78d8f8a9e475ae42198fae9e3710cc7e44ee79dce3c6a515c00508aa19ec2ed82792961284600d8f3301e23c8a05fc68d0cf6547c05f49f3800a17544f98a1108be28aa7eac1df12893b9e00290012d063b9a7b5cfed00092de6346873107c64b1c5b987051eb92dce5b9954316f13d7600284551e56595c74c81951e253d0e7aa825b1ed53c2e40893ab26ca3a3c7bf86951e153c9e795816f1f7d3bbe7aa8a591ed53b767a38a591eb9071600284551faa3b7472041338fe6001422a9577038a04ca162c731069e1a342ea867b05962dcc5bc8bab058a10cc9ed4ec79d8e4d441318f428e0b1c1477746299e4e18a479a53ed9fea4f8600280412e394f762ea85db2cb2100c6094ff5800a128c2528ff49dcb3b94b5453db800a1154ad84f6f84f60d22793c17102de3c9a763d3511edd08ee11d88571d8d3bbe79a81651ddd3bc6027804d1de14eae131825d1e7d4ace15c96169abf2c2c9d58ac096cf569cbd88b6687130c1c9598d5f07112e465c88bbe9b7336e460e53d98d824e7a8b4d603273d43866a484091b151b7ea80916886c71b7cbca435ba1c20d6c1b153ab95ae0db45874d5f8ede357c1a653a1826a1c9c18395c89a4334846b652dba1122a728b5d165059245ac96d8232a70b4d5c55283a1156d0e369c2838ca503127423d94570a2944068cc928122014e7e37e95a50df53fb624d84a51fd91afe37d86fd0d7e195a9cac7532bf21dea8c9c16b02de42ba535cc6b1a8a23cc71348718eb221c21b1c3632325230e5d292d70efe29ac65f47eb8b661fac46141af9ff65eac0d7527d8d024e828cac6c327a61bea8c4c4e92a5545e61369194a16718541284ded98ea37b460348718eaa3502237c26304d209748bc42c788de21c215ac2b5058e1a4a5d8cbb118d53a6e2bd80591d3542a638b871d0af94166072905789ce54aa65fd395273e32fa665cbc3074a2fba658ccb125ad15be2b793aa8007013440788130ffa000c3e84cb18efe16a45d2477f996249f43bf4c819902332a52ed05720b121c643890b302ca42a24fbca5d13ed242608589089acb013c8c445518aa23592838c4e709c241c29b8c40d0ebe4dc4ad553c78606330a9e1c27b045d08662058218a76f30f45f88063180d4ece6018c3900c62fb250ac4a914294ec62548592a73f0e8463e51e9a072134c8f44cc598fe0e846624cb1a4fa32c29cbc1752b914e561cb83a51a3d1fae3f596f0a7270e5c1d28d289c87390cc1b511b881a2f0a65dc753074a0be420596112b19320e65d8c0100c6320a640ccb91926018c6404e09850e1e1cc164d2f9c12018c697439b8e7e0e6a88ac7392c5d40768c885008db31b6488a461ba8aa169c30d439387260e34b3f8e7e9fbf407488d84d3223d398e7138dcb1fbe398a707c3031c1d4b5e96b8c810742332a9c7c40d17cd40b60c48ef88d6f147c816424d8ede57ccab6848b0499112635b862b08914b9e39c9880a5af0e9496b4e31860636926ecc3031bb137ee3ae85a725cd34966928dfb00c638c296bcccb072e34c2730c76108ee16942b285871809390e3e38df792564f9a686c40d19d52e7e6f180631a192df65cf836d16f933de6cb836d19ed2dfe5d1836d16fd37d672185131c09366e87a8e6099f7366c0318cfa88eb102423a464997ca018c62444858c921212487c7390eed13d60bb95c888eb1ce423a43cf8c6e102c27a890f259a0f3a672cc8706da3392690ce2906da34826f6cbf106da31c23cfc79f1be9182e09a8f668c131d6c38345519bee37640318d188a1b4f9c96b94fa89bf5124705447585fa15444d141a38b9e1e0434c87390c561d5467f81a31236246446d88c7118a182c30486d11b261ddc12e84750a1a137c0b887cf0cee2854416828900c608f2688cd111bd94a363a987068aa34a349248551108e384a057c44d015d0f3e1e7981e86af364c1ab854ea713249c49294af0e114e16bea8392a7071d143a65381a43643fc2ab921ca6fb4ef43c786a716cd4de631581a29fd71d147f54485890a57ca9bac73927e54dbe39c962f29f54b8e3a592e2a2e310b48b8536d8f8e247444a499b9336483a9b0c9c3072e5632009c0e300254d7633f86870de942ce237887121654d6615782eaa6af0e941cb8acea69b2a342048a8aa69309e411753478e62119c1a752cba5960fb41fb8aa6a68b4a9c54f533f87d6553a99ec64f0c9a0242102c2052d69449e25b945ea23312dcbe546d9a23210b436c5119a23210d489353398cfe1a1c37c42478e4a) (ReplayFast.packedGroup 6 0x1e04359862b289e232482487a91b265ce4b198171009e097c0ff828d2eed12f60b88a1488cf2d4c57e93ff16590f5e57c8aef15d61ce441143cf96524bac58543ab89ee414c5a2438d8606381a1bbd4fb15f10d7e82992fd2c7a34f21a8c30319f10d16972982086832b642c38ada866f30fc639928918990cce5a98afd16aa2cb42c88b1e86431d4c3ae8b28863b1d4ca8e42d19cf25fdc71642cf8432240a166c45f004d003e251800e85974e4c66242c587d232ea0a1c3ed079d037e06f814285430fb4428423b87d24a6a11ac6ad1ccd08163a98870838b1ce492d41af855a081209bc2b7066504ce97088eb0e02131c38594410b3904c63a384da817f1d2418e40b180fa609204fc78b1e9d01f63348f4c803f12d44db401b893e140a00bc5a50ac900463a38832801f134c07596ff26ce145a002c00500b20154391872f24c64e8c1904009820a12f474f4005802e003c0048011020a0d7c34185bb0e461eb42da85bd0cf60014291939930fe5d0cb2f80b0800b00142ea85d70bb63cf48038fc9201e006c252816f2c9a366cb46906907ee0fe477740178392003e00485bb0cf6005c2da801106be003c9cc97430d06148c08287230f5a16f4398809f1d82073400f807d07560d347aa407d9d8201f413e823501225aac66e841f2d62071204fc0090b7619ec00b85b500220d7c0079399013e3dac2de81b50d75005e00896e9001216ec1af8683001e16d433d93992e86027c29181050e461eb42de81b7002e597c6ee8ee6802f1bdc7b58ee504fa295c040801713e5004600480110b7616f40e48f1a816337748054011801216ec2de8a51001f16d42dd81328013003c34180090b6e00142ea867b0bae00446d886f5201e3ff475489bd09a63a62008c00f0d0600242db85b90cf6568c78d92c50bae175419b400f838e00242db86830cf6072c00785d50bb6543c398834f1b621bd494981ae801f00242db81cb0b723c6a004c6830e6219ec00485bf038606f40e081f503ee07bc760800f02661bd4008834b2d563e2a008c27f2fba1a0c39187ad00fa1a2c39787310bae176c73e857909fa107c1c688e1016208ec57f400f8d1a19ec1678f048013003c00481b103920b2c7fa8005002202fc31481370536295c7d181311e663a2479080eb09a6491a098c2cb001207240d8800f017e04dc3148ff502623d7209bc73108ce0d245bc41318bb6176414d96ab05a204dc13b80391d16024c00284552d1e10c43658fa12cde539c74a40bfad1a05f499982d1026e250c74540118baa175cb5180110c5259347ae401192be0224b4682d126a5003e00481c905961a3433d82cf03622de409b8e8b001e0044b4696b6802319ec34186f90d1a0b3c00284550baa354c37684331db9003e346867b059e28447fa80050e461cbc39885d50bae176c6098349068212d42bc87d32faa003c0088f331e6a3cdc74489c91e61004600280412e3a1c140b783771e463e0a007d3ab0fc23d02004c2cb00123b04007800508aa1cc4008834b07565aac5b996af1f7e595c76d853f1941004616580091d82073400f800f1dca3fd40028131046a0a6cb5580bf0632295cbaf8f331e6a3a2476793db1e724044b458011200618f405e4235800a1c8c39787310e52175c38d934708ce27e4b3f83b316e63e942be93e306a63efc76d8fb72cce3bd205fc01b05365aac18c975f017e5c62099c00508aa37cc1668ffa826317542eb96a32ce60c64baf90111dd502fe09980bf1d06025475640bfa6ca04cc05b8e82801f1a3433d82cf0e6217542ed800f069608d45b98b74801f1a3433d82cf0d06003c37c8a2b058a3b72007c7310baa176c609834f2ce5002600796e91dca0b2c00285d50bae176c00496a3017e41a47d1834502620a821a2c0050baa013c7b48f591e7e29347b2413180363b949f640bf8bae175400782cb036e0024b5196e91dca3fd40028a57273a02fcc02831902620a867998ed71d1104c600d8131009e3b4cb258f088263006c9f040bfadd2295c9ce8ee5000a010422a87230e5e1cc439485d70e36100c4fc967f002e15f47788f0127c6454cb3e4009add23b94004400f836e0b2c341867b06a202fc4d48a111fea4f74763800f0e620d349928130801f0f5c5088ff5000a115450f83452a5a3dfc74784d3001d02fe1a880bf000a115434185d50cf6176c26582a10df21bb43dc8799060600141668ff91dd23a9c4d98f1c859b17542eb86fa854317542eb8651068212d43db959900fa001422a967d0e461cbc2bc89bf05420dcc0f081c5059a10b4a9649bf8fa6001422a967d14223b947fa804103d23c2cb8e42cd9c823a9205fc6830d1a1cc433d942708060b34b2c80bf13531be43dc87990baa175c73883030df738445b343518d06175433d85d70df60d4419bc651066e26fa165cff50396071c0da82cb0d771cc42ea85db2a1e0d3c76086bb2a822dcc75e46bb8e6217542ed950f069e3b0400285d70536030493389f92d5e335c8348e1b0d7632541f689a88597072c0e381b51d821cc42ea85db0596550475e82c516e6304c515834a85973b04346867b0182030c1658e8124ce5adc00285d502ee09e41dc814d0caa2a8475e83ed15bd3af60028f2b1f7e3b6c7898ebd12b314fc4ac4eeb800a115479e8eeb1be6417a004ca57000a11546f980089e0b)) (q (ReplayFast.packedGroup 6 0x1724203850726861b5416e8668854b2f8c4f2873918750a7637d98811232231461f8bf318e623cc1d08bd5026a0c241ff8d93189a3acc63440e98e86620448d88c7110a244c48c89230d6a14b41de8699098e3be420e85c90a0e1b546c29751315e03a404b845b08be09ac32288dd11be22c44039365031e4ae4152833f021a01cc14e910f02de3cec77041a396f231ca099c1a3166e068c099870116661e6443888c9860630ca438c1fb184630442848c55209251746284701834604cc3cc8b1306062c4c5638af10e022c8470b8919118a2f5459a4723973e3572368cbe7148a31520d1c1a315411346246946126ee13fc33f808510e1068e0998efd03450f5e5cd81b723550d5e1ff8cd2834704cc0d18a9c84032bdc6358b2715322f520d1c357295a07ec1eb854b2642172435893f903462a3c3a1852d06a61e1440f80611dfe080454f41a3a7f251740308ad9127e2c6c57f81a3162d0f5e0fd86990e46134457783d70b4a2baa268c1fb175a3bfc59c88c90b910d5e38086d111462e843a1852d0f0a207c903945d06ae4c7449d84d1159d2326283904891472b645888ac308ea2c6a368c8a30e861b44c408919118a2be45778bd5157d1b4634c8e17123651742e48885118e4a3c2838d850daa1b4405982d521122cf41488db4914751743bc4729941a380c25e8dfe8e472b6457f8b1107da4db49cd470f8b4a369a380c76927ee51742e488a326ee12c4ba093872fa514f66a88d4d1cc230021cec06315490d9e1ce826106cd04ce0998a968a331c043a187071ad113461008aca82671ee4099441da4ae173c3ad92fd2e7223f4203828312ad0eae36394612c42123438785371d090806a008919118a226c31588c9289e3f4c6c990490c42080412f858d0a22507a0ddc3ff122d04ce0998aa307562bec58e8b4d15ce1ad434d8dfb09a22cac542841d0ee21cbc5a881bb2aa6172459f8ab90a3257dca3d441d95ce102c20e872315a2459c9128fd9125224943af82fd02de221497992c1234a14f4b3a94ec8d071ca493f43ab951e2a745498e17123622142e485072ea2117c22a891324ae231ca3786a525ee1d0c35a86d10daa188c3418ca7170e2b6c65c840b2aa60eaca6a8b0a99730c842614ca78c462c14c558b3c970f51ec8444adb956e2abc555904929aa2aca341cadb15c241245724133954604cc547868315411ca63e3892b2f311a0e18786a50b92141c54998071c2e062448d9427118e2a7435a90890da904ce551813315f62bb457b8abf081a2e1a099caa302662a842e485070b4e131c3528683300e385c0c4891b298222141d993851b0a456490480e72dee19c487e908721911a0e58c8ac3163610343414133954604cc93f87c712561ca45518bad02672c740998b1896a72d4c4798ad2992b6054a604b878e8651ac55f4917826a0c2448b8e9d0a5240b23d3d13518a5065e2c381968e23102c1f48710822f045c81b407d8e96103417b852d00fa1e9a52bcb870a5a32543f08a56992b340c76f8d96970f353c6d093cd19f12df65be8b8688d32f845f2985317d506ee39e84c708be18d423481ba98f333ec6d64c1398f2018c6534ba195aa2afc0318af896f330fc604806317e52dd617b938896cf0fb421d41a387da068a1abcabd18020d5c5724b39961616945944b2d910a19c2586c2830d252b7e4799787026a50ca3a0c7430e82385252bccf71a99294642b8b02949b117c58f4a2b918e10cc36a4a1f81f250221b1c5a9161900160028362942b00149d0456f800a15ba15ac00505692846002939689eb001427a49f3800a4d6219ac0050669272600292ac937f001497749bd800a48f2157c005055d0ace00282b28c1f00143074207800a081a052c00501490aee00282ba865f001419749b7800a55ca188c005062126ce00292a09353001475a495f800a3aba4a1c00527d1245e0028cd089e3001427844f9800a13e21b7c00506dd0cc600283308aef00142bb490d800a571a475c00529b12386002934e90e3001448b4851800a4aa2349c0050d251cd6002873490671a9c3528ba0904716a49dd928524a51f862d48e428fa7243459a47a99a4a35c23bccb1116362c645618357162d1cc65fb8c2b17c2018c60f472f96a21cbc58687c70b5237da397cb1d306e2c32394cb4d0d6a1c8ead58ad082a3054474d471b826a0894467470598d651b459346fb8e721d0c71546f7b10256143a18cb88ddb340428a46bb8d021a2437a468d8c522a3a26fcafd16a62c7c59684df1c2d1a2e69a8e568d071ce4a35467b95f22adc59a8ec916510ddea7283768cd310345ac463d95fa2d5459c8b2d26ea2d4a319c8930a2918a654f8a9727fe2a522edc3f11b21176635e95aa8baf53eca6694e51b41175610c92fd17d5162e7d49840898b1aac37c43a78eaa0e9c319877887f7384c2628db6879f2d4458d83fb079d15e631185908acb2d4c58f85871659153e3568291013d140e59585a7166d13de19087a288cf2d542338b3889b71af435c8c26897b1ce4c408919118a246c4638699289e232482487a91b26013c12e85110979132e1ab873931022464462891b118e1a643c086b30c56513c46490490f52364c2a7858b04be485a1abc7393102246446287810d6618ac1ab88c8851b1ad4c4c889483ff1ce4c408919118a246c46389130d32) (q (ReplayFast.packedGroup 6 0x62497f858e8c170b3c3a18a5725f2299c68a42ab82664f44155860b059e192656c93cd1585182e95385388bb32af43398ae08a731d0c5728a67159d0aae15582cf08af2fe49e68be2859f347c7d48d6a85570c0429c82ab1f560b3c3a185d91226495c4598919118a1f84a36875325fa4b7433597c90312115c9e6858f9e3e106c5f58be503c6535497d8149312a033c7f04457a5fa1d0c1b5cca50ce62f72155c7e10556102c68642ab94ae1a943f087430bb2246444d8a3b123e1f244899257118a246c41a88851fd251b43a9852d0d964bf496e866d06d60aac5bf93cd2aa634441f68d0b18f61db409a88591a1e0d9422f93ad1e1a360a155c74313ce33ac5c49787074236dc1fc82ab095610dc2c782d726a90daec038753144e044c92b92fd0a5a1d0cba88d8508aa117c22b809706d64f34aa98d111a1e182c63d436b93ce0dac67546418ebe0bf451345398e8614e22ecd45b28022df229ccb6d180a61645f743018da20c0228ccd2f180113b63f08fab1abd10265f984091811132e352869f1b6512f65f385d91845122ec3181e087af4be460f4337881a2b1a168c6a70d4a2e5a11ac23528f904ce09982d10f3207fcafd83d7119257ec3cc8337060630f219bc4172b3e57ec82e8799060630e434c8c0d09162fe493b8889183d07fe0ff8337067f1b4461943378f32066c20a915f24ea38740f181e105da1e9caa083b325ae4b1c19b41ff83fe0cfc20ecc3d180e2fc40318c70867f1e640cd841522be49d470e81e303c20bb49f2954107664b1c5c183378b760c0c7c390b72276235c36c41ff83fe31ac9d98799033638741818c3883ff0cdc0ff8c0d17ea2f7c0318c1883ff10743b486990f32131c25e8743103e0c0c70c91a91c2e601ca2e85c92eb21ac4398891b0a0e101c442888b118e3614ba886d52e8e025c3cd833f08ae07fc27687dd07da062c02887bf0e060a2477044bd8a961a64245959f080e2fe41f69277123624644898be31876221442488c5250e0bf44d1948f0e72504c1fd448b987630dc4be84bc883b10746068743181e2fd498e8bde883b1e641e39811103e1d0c26383030b92385cc038507123622146c2809703fe192498e896b17d6132c5f741ff980a07fc60043c798622fe41a8cbe308ea30ea19bc6990f32066c20a915f24ea38740f181e12b3e0bb4aa088af0b764b1c7c39881039a246c48c83e7118e23141a8833726165bec33c86890d620f9438f92b10a7247ec7179821225d0d461a883031b423ac46ce4337882a078496382ed2b3e1e6418184c7115e620448988b307661ca48118cbf008a44ec46b90b685a303a462b80e918da03a460d813301d20b4419b8c3d0a5a1ad4263869b1bf61ee4625890102a617242bd8507224e0f1c0ef8189036e06c42d094e92fd628ac45c433781d231d2168c2d101d237b217fcdaf1c463662168c0e918ae03a4636813301d20bfcbe1949b05220bb49f282d118361ad4263943918950b46bc982d123c10bfe0748c1b01d231d461e82ff0a5a2fc4bde8edf124e30b44628c710e7a0e846c997871d26319a17fcdfb189503a60748c5301d20bfc62c8bfd066e1d4c62a435f8eba310219bc6b50e0d0bfe17f80e90266066cbe1829118b24c341f387a70d6a0d7a17fc0e902660bfc34586b50a3262044899257066e350c5f34337af7a33ba180cd1d1f5235a217fc19b18b20bfc3a1938f28d62f9a17fcd1d2f7a24943e286f711c65e7c5d340e9826603a417f830118de0cdc6cf8d550e8651bc1f6840b1b561e444318153122636542bd9257091a4bf46df43378d4a30e43a1833702a615ec97b9807031260a40ef8407078e4c0461483ab18c50cdea378c4686030bfc0748133066e0c04606946f29fe303c0a9857b17ea10742468c0a883b1ad43048c14860304cc07482ff066e1074c0381890916054c2bd81df078e0c02245c6b5127a2fec9468c48883b1ad449e94ff1862054c2bd8bf90e0e1d6c60f848d186d0cde60e80e9026630fc40f8743300e385c0c4891b1232221446388c5083a31343dc85c90a0e5d4422d89b1066e31cc320985b0eae256c4c8971c883b054c0ef857b078e0c0c2e442ff81d204cc0cd97c329364c3414883e703922e7417f8e01083a1e4c48988b30916367ca378daa89174fac2d38c46883b0bb47138dcb2c46452c3cb891b110a1724283975108aa53d217fc0e902665f0c148819b261a0f9ca4d82ff0d6a225448992573076254c1afd1f30a0e0c063dc85c885ff03a409997c305220bb45ce819b261a072c0e483e7052a1a4434482832a6a10449e8914b03c2078c0a6814700720bfc28385bb2eb60f1c28f8259187e1d0c3c7891b1232231c44d8a3b206e47848a686d723ae039c256919300a25c7217fc5c91c625394263891b1226231cb9c83c51bb213f4245979681d31ee407482ff1b0e2fb47d48c0285ff03a49e88c6f292e0ef461c85c90a0e305c296881f1c2e601c48d8913110a3614ba8809708ae2fb4351875f2bae0bfc4ce830129750a96864912b207a4cbc8ac429d8b66216c3f140e98d324f4409980e903460864a7f829d0e8651bcc40946b1236244c2e488c724ae141c829835f315e34547498d28853b1ad4bd7870717f103a60cd829d054a1d0c07489e517bd03a63a198811226495c48d88c70d6a066c34c80e920a6) (ReplayFast.packedGroup 6 0xd8e155836305564ff45d6853d16ce340a1b1cbad18f214f2155c7a90e460aac2c3924108ee14620cbc133032e01f219fcb1b15da4ffc588433ba10e589c1a54305975a2e82167c6ad10a10aae6988b671aed08963148af0816304cc03e80b10f6e4c5455084150839065e3db85c8816304cc03e80b1016b1edc7d540b1832e02c405a87b71132084c65f932884272bfc2d28b10832f02c405a88af0f6e2264a2e85c9309e4c54283851d0a461d4424a819704262afc56293df1581065e2038507076622bc9fc82250d1a2a3c3cb891b12322214ba88d8508b6065c424884105ee0e5c38494e106563adc4d78f9a844b141c109c3f7032f2acc55b8aab032e2aba089c3f914e502d645787b71132613c7d5945d0b924c543a88407082a02d40898cf91a36342410993de822702d45fc88af05fa044c92a8531186102d6457852d016a084c112925505f2304c63d93df18fd089629e8ced19d616945ca421387ee0fb463b40b58a5a22bc08980b52a6e2f12089c3b307ce0fdc88483ed0a4e32446468c990b4a4b2205ac52d0f020bdc92a853d18021e5ca7e8918816302c458980b125ae0ecc3db889916425d5c59a40b18f6e4c5420a833e813f2ce490385a5079501f604f8c75013e30f404f80b115a202c404f93d1026602d403e82130b76044c1b18afb0a0635ec36183ff298206240d8819d033e336c0d1820f044a36a459f4213a7a201f40898fab06c5044e206852d1af653040c4957d0b3d01f6296840d0ebe0ecc03e851d02262ae49ab850316a20bdc16797fb0cce2d1c46c8e4e822714b43af985111aa2dd4654407d881a0d8c296875f2c1e366403e8cb2816b02c404f8b368163027c5f8809f026602d405881130a3a1b0c6f6819b2f420ffc22e83090d22115c28080c509fa550425a81cd02721164968834883473a142448038822714b43af811328ca101c10940b1816a027c09981a30b764f441558bd9081a0ecc296875f0e960bdc05885a717060b3c33393c91c9e236462542cf8ebe0bdc296874b0162169c96e9371124e2494384866f1e4a4e347cf42ab8a5a1d7c2068213ac1e30b20d1cfab076614b43af9897081a583c4618cb305ee4b747d38a5482273b7c3cf40b598ae027e04f8c3f013e0aac0998303016a044c5a9882b15d1044e5698afd16a6601c0c494c10b92147416740b5813e0c0c15593d10266084c05a97a1034502d609a83191f5614b437d88330676278c68389df1a9234645c284c719c6601c48d891912261724442889b118a141cba88d851c6e115422d80b51a723d9c35585f91a82188c70483a730623f4c31087cf050a044c182433b90663eac37d82cf06120ffc22e86810d1231cc3c68919118a5e1c31195db0dea04149a98f19311d0b3e37d8ed10aa22e441fc8797123624644898885118a4a1c2e493a70a0e362cba88e3708aa2b7c6c0421386060ecc5d281a304261004a3e82f5059e23cc39b8c88859f373467384c70d4a0fdc8ab879723da2cb448d4213974a0ecc18186fb1066084c6838d4919122e1426383f719c647c4904891b0392221433890c8842720cc29688f31b9a29845328ce7177e131c1fb82f722ae49c4095891b1232221444d88410b9219c419485070a8645541098d8508b654e2155cc59013f027cc5a809f059e0aacbd78b1b0e7254ec576833b0c465e1c561433b8e721a9497c92e92602390458b94d515fd0aae04f82cf05561e2c0998743067651b43f0836b158a2b0455f851d0d861a949808acb0eda13421b5c7430fc251b43a9953b2f0e188c54786a52602624a19dcacf0ebe289c57c82f7300e62dc55b409f859e0aac099809f067610345f1433b867651b43a9840728ca066c53493430f161f840f1954109160f9ca7d891328c61e7420393d10cd21a9c206911b17be2f845f2846914a6131c361814f0b9e2fa43e58e850d562c3219dc40d17dd027e155819b059e04cc04f833b07ae0dac5f143d7af3e08d41eb8ca11b1e0fdc431436ba8da30c439c87532a762d8460697870d4e0f5c311930120750cee3f0833b0e721d4ca9d946d17be2f845f286a526022fac3b694d50376188cb0c8bc28677066c3a98a2705ea518c3f0873928da0bdc19d851d0336509c39c87532a765e1c311845716ae49341b544578336509c1ff845d0d22412c06293531e320baa1b5cbcd29aa2f4a19dd4270c362d7c5e486a7026a0ffc9808eb3184d027e0cd833b0d5a0a44200809f18561af42d492f92bb2368219dc36b067630ea1b5c75f17dd0ceea3787430336289c5f782f505ee2db46248bd70d4e04d41ff93011d663192167ca9702660aac4688c55271e066c16782352f3e0cec489925709790ceea7d940106030fdc65142cf8ea654ec16893010f1a244c92b92dd0d7a2f9c6198c2318a25e1c5ea862329aa3102155c13306020aac167836b2d620dac39c87530c9213b4513833b17420bd49e682f92802601c552891b1232062420188c1110a226c0988ac886771ce43a9953b28da514c19d8ba10b0217621b5c21908ae1ce4a36875328a6289c17a836b279a0be429c8bdf0d4a601c98081890b1d14e62968a5718f65004c038403123624640c48885113604c4c098d0e86d71d4ca29946d17ea1ce43a9953b0d4a4c041b542cf859e14e410c82cf0e863014a37860b0c82340c0a183ed0d4a)))) (q (q (ReplayFast.packedGroup 6 0x1fcc407957b03d26184a7a806b01ce41e425b970108d63d4c81b805323ae11041d281cb00fa04cc02d91b1242a0dcc0be86dd2159045e0d881c7022e44922a8c551038e40dc2a8858f229a03bc0b081e910224d942b196ff239e5c048eb91e312ca15722b1c0970abb06c489245518b1e453407781611f1a3e24862810b0aa240dc0f496bf101e204440a87e50ffa4d943f98867112659a4b3d80430a560d4c3b282f711f61d2c3eb88f1112e0e7c83c805300fa16142a184a309a64994b7f96a72b72145c00a869d0c72610a2a8d0c50216163c8a680ef1f1a3e242ec91e123c6167cb02964b101e5bdc4b296c92d7e1f942ae856323ae0bdc3a584b30fae225c2a1926504b20e648d88185231a15422ecc58f0a0e16142e4459f836a44922c7c5bd0356449408885b923c647842ab81410ffe4d9440481bd218a163c0e090368b1f044486680972a9e063c14583ef038646f22a8d05720f114f627391e289d73cbc83c4471a88e475a1a3c33d19c10ad68de8319064e45ac9a4918085673e3c0b7816d02c2059c8f091b121e24314128d087022a5ed41be83710e3215b439a417d82fa03fc7c784b70a7a030488c975b20f2453407082b323020ad48de86ad0d26620c14d90c5064e059cb28970130e2193c8eb92ab1382463c2758a5921e2127c0bc91e082fb12dcbe584b708e23e3c07f84b70a7a272414782b323020ad48de84dd31060a6c2ee98710c9e09448c78f6110321f940be9331231a015483c90f109d643140dc81ad229a4494070952a82fb3e3c07f84b70a7a0ad48de86ad10a20acc03b817d02f606040f58347259505f67c782b323020ad48de829b02fa431427590f102ee44220becf8f056a05f4884453d814a1aacbc04539850239f2293c5272102480c27191fe8a4f149c83e84e120fd149e273918686670ccc87b431792fe41420cec317033a509a28cc9f119110b3658782cd168114363528bd10f1d140607e92b289db026c0c744dfa67e3d5a268d3b318d512f648687da875326441d4843889271d4c7ca94752c31122624e84d30be2296a23bc4e7214d119e36f88f885531a9ca0788370551115e88a8ce288a301549e74419a84e23a4930440983920d321e7c1e3246a077a1e5c6b326f10936af9805904990ec639c8753301d0e9e3a98baf20a50e2648f87c9123620d41548855086d0dde1d8839e86d70fe4a2d82dd2625086610c840886770394271865a866715642ab91fe815b16a4913409f813e02b40fd83330266095463583a7164e2bdc9ff8b328667027c056828d8ed6613a056c0ad02665b04915833322ea0bc48f18467085a10cc146847686672a8c1b58e410e86620448988b3151e2a5c7f28a94815f101ca6f8a70815b02b404f83530b9214742928523044a4fe4233925122ea42940b780e103d2203c3f280af243a4c141fb8431084e482c913987f02330c847d940af87ce06dc1e791330a1a54aa056c09f06a616d4b60922b015a0c3c19980af044a48748ba81190862109c1fb82eb244e509c7d981b10643540c86840af861e48acb6086c3015e0a942cd818506420bac356942729be21440ce833b08a2580c3b7874f11d50cce187922b2d8210041ff82eb259e3fdc2cd81790642089408c4321a5461bf43618e2522d24e7c50d876f071d02b62da809f083e02b4190841f0d860a942cd8cdd030a4b2c4cd40ad883e16d40e480ad06430894913923308cd02b61f383771232231420f922b0b0a1b0c05782a50b3606141c48405151e1ab40569399064219ec311890e854b13049ae92d8840305e4514859b1c4a13049ae41198dfa5c1c9e540afad8228a40ab865509fd02b6199863d015a188c11284fb168102b652684de813f027c08c945d04aa02b43bc8201159902b6a2e922b2dde5b042da948d0d82613c21d8727054a0bac05686ad284e214478781b1015e0d5c9c28dc5241643f4900856116010a9620c93148233027c91596ef291a115c15281c9036205fcb0494c1023204ea152c3bd21560d5c9c2920b079647c40db81cb0549115e451920708ae2ba223bc7051665115ea3787d281b3601c71540ad81b2034c01880ad092510ee7fb93d887af45c491143cb87ee2ac455d83c78b4e2aba1d3cb2716661694584436b964e169c59943638d4a1a7c6dd433f8a8a0624a40433b8d860c1447080f70cfe034c9278e24860b1b0c45d42ab8e3e0e2a00bc477002d0896b9f8a512e7e215c2d38b00832f0a442009427036a619203ec13300fa1edca2e809f026601f405a87b71132065c2838523262a12541128e0d1c0a375c70f85a5263d089655084151bea084c638858721c6018c68b85a524a1084e6998e5500c635e204fc13300fa1edca2e80b1026601f405a87b71132065c291984f262a12543938751013e08945898213067d089620a83c6813f101c1b18225013e0ffc12b868d152a169459c8b0715d6161c1eb409f813e0c12112c2ab07fe0cec1128b21166a161cac843638e86101c18c8415055614b41b1836b0806095c1d383cb1ae634a41f69536874f16941d3858724360fb429e8c0107af46842c843a79ac22d9c68a436b8a5a10543a1840706d60e9c1e5cbfb13a62f921d3cd731a522e34a9b436b882a101c2d2836b0b0e45cc9208561221a41040ec81dd219e44c49eb90a086d72e346b0843b1a29) (ReplayFast.packedGroup 6 0x1d4029805500f201ec4a781df148e0624c0389fc879301dc03a807900f607bc4a743178d4213b2185c41703fd0a864cc807700f201ec32c89a507724832001c00300b2014c27f897a80af17342e78a4a8007000c02980591b89009e3e296d680070a843cc93c100060c0c50b400380a6016427f82a1061601dc03a80790f6e01ec84b8317000617e402b80590c024674130802703de2524315894a804f016491c802b00a601ec8b6926508d6009a001c07700ea01e415087b700f6425c029805909fe0c2c18b8057079213a4273919b0be209842d1858308a2171452e80e102c2618400186310c5a31aa2d1c0590a9616942ab8621246d0f2603b807500f20a843db807b212e014c02c84ff06160c5c1e484e10b46152c2d285572126188612a8a388b47015c029805909fe0a84185807700ea01e43db807b212e0f242709063212a098425583170b0611442e28a5d01de058400181e88b0728bc3158a308793016402b80530be241943039090862f016402b805300aa391418b84e909c2413a18bc05900a6015488284e720990c2e3cc830313fd0a86150830b07920c5c2c185b708a1160e51b92f9181d0c5e150830b0792147c2d284c900a60154a3792eb124a250497981ef0b46077a185c3c914de16a450e852d0b06014c02c80550b520c5c264854b08a2171452f897727ce0c2cb7b88b485430a8452045839466287403b805900a601ec52f859b0b0e427a150ca130e860f2402c805700a6015452386bd128e07bcbe381df080e06240cd89eb054228942288a3d0b0a4e541b683950b062762150c5ab05410f26029805909fe281c501805300b213fc50583c9140251bc4ff43c9940a1d4c029805508a217144ff94630792077c0c4819b028627a2300c05700a6181c83384e3233d17e602c80532486428c271924a8be30164029923b09d2426a2cfc30523a9147e1818a2287f71af421243d58eda1b1c97d94d52ab209d4260859907aa147c04893b909fa03dc33f95a287ab0f54a6a84c125f609d43b686c72ab21664a69851f177613f4a50867f141e4fbc38e860087ab535497d82750eda1b1caac950507aa14dc2cc86b686a3535497d827508a2052c28f83aa860b41dc27191da855b0bb48a5805a83d70e841cb8bd683b710dc988925e824b0e9439c875707da265442f8907075210dc21c961924ba03b425689fa816b0d4482e87890f6e5174987931527ee1c5c3938725024a4fdc1a8945d0d92076c0f780b483b71474b60922b253a0a9432b82eb0d5a4e62092c51d248a1aac27d93b50c9e1934c3a81eb060a01f40ed81dd232254340bf8f5f024a26a474282ad1c4a5c04467435186a2167c82e84d086a317e42f8905d0f320d4420383fb27ee09540ff43fb86062f8c1fd8c3a86a31e64b7d96e706060d4461843fb85fa0fb434c873908ea4924a228847120e5e1c31f83fa8be3417431082550be2167c9db45f1a0ba297c2f841ff83de07fa314c135061a1cd2310c6c91c3230f2305cbb1091117e62cf905d0f322fe418193f704aa25c42f8c1ef00f9176629885cf1fd5167e0f7841520ba49d4b7397c7016316dc058440988120d222c7cce90ac73cb4527455d9e5a33a22a8c9cf07da26e229ec9b50e6913b629684c7288513ae0cd8e1c89bf22bc3c744bd85ba1226176805a88e312f42b9948c808f1a940234467823a51fa225c5f508960cd2060c11502b25dec06043efa7ca016a1a3c6e113e50c8e19e9646856b4d7471242b3809e5072145c17f2f6a421c08a92c7256a15b44df417dab8a54aa093c35d022f0584a9840db8632119a061c16f095a5c72060c56d066102a625f8fe080b7016c8a685bd0b7206ac0f781c1037a070c8f09037218a43340b59125021a46f481b80a90fea611467a8319064e46c4965918104f256dc15a40a98fba202c26f405b822e0acc0609125036a40dc27581170566030489281b5206e039c0f4880f10ee079c02d90f10152546ca71854b01b6411ca1684dd23ba02242e48a2923ae12742449703068d030608b82b3024e59d481b81c7218a05f406180c10516034c83c428b822e0acc0939675206e071c862817d018604340e591bd03ce016c878805501c2026cb2581e906460c9c40791b12302201c0bb8279031e02441e091c72a420dd42cb807c82fb40dc53c8a7d150a29dcaa08e17175a41e448d806b110a3612093c189022e016c87880550536049c862896f039204540b990872f6a4b1c8de92b5060e3a744d04127853605f408b82b3024e592a0bec0e701c240dcaa09078824f043414d81e9101e201c0939037039655048de907907de13b2093c1e9101e201c0868319024e0a6c0c481e70166025c23881cc822f016c878811703ae44940be90c502ce043414581cb206e039c8814471831e0ef4202434788d6473a145c05b21e2045c0ee921482fb016c878811703ba072490a411783ce016c878805520f2045c892817d03920a2c8ee85b503c601f41ba91088517071c81b805b21e24b1c0e4809b23c646b4273816d01be0d1c8d8417da0f2045c89280e103ce43148b1816703d2203c3f2952b02fa14f48ee417d89ba016c87880550b6a478c03e94f509d2054c238411780b643c40db81d9242901ae0b3913880b7163c2a891dd0b6a47848f18557229a058408b90c502163fbc14587ff0ffa)) (q (ReplayFast.packedGroup 6 0x6440758def119622cc8d28509054e0a74aa742a7987e07f402f88430a5a25cc2e58749098e06442548def11a6227c31f85090b2660cc453428587aa588210dc4012f39017e61f805f03fa1d246e7869f04360fdc6e6878f074a24648ab88c50e1a586210dc1fd1b9e1a7c10d853f0671086e2f38dcc80bf07f46f788d3113e37f40948de7119622cc8d2809708be14b43a4863f117e24644b985cb098e064425480eb00761a842e6878500be0a9c9388a6d04364d544068284854f37bc469889f1bfa04a46f388cb1166469404b852d0e9218fc2e584c7032212a4075803b2a9e1f743ec87d1100e29b42ed818e80bf07f46f788d3113e37f40948de7119622cc8d2809708be14b44b985cb098e1d240c884a901d600ec35085cd0f0a017c10d880d054e553c3ee87e31102145427284e1031e1f2c22282890f7d0a9e3c285cd0a5a131c22f86a11bce25cc0fe8749032237bc46588d30b9612a444f88b3234a025c6fe812900be086c40688bf123203ac9388285095239e42c386ec850b22cc8d284c70f0a0b6210dc0eb0076224c3ef8515016e139427087cb088a0a143e041fd8bba17343c28cab13aa274466184c708be1a847ed852d043607f46f38def0b96064407588cb11a6161425488b3113e46946fe863f012e0434c2287f10fee201c44987df265602dc12c829b042a08dc153851505b313940c782870f950a9e14d82590d960b6409982f322fe57b48be41fd9956330c0fe891b1c2e33a20feccc30d42117c2638fe9110a38f426a94ed04ce03ac25582a701323884ab881fc854f330c22f86a1110a53b426384d501d63fa471e821b0bba3f6c4e889d50b9a3b844e384e50a2a4d544478ce926ca18fc44b889b11662464be4878f054e553a31fc52d08be37f40b585428437330c93f87c7123a519c67441fd83fa388410d45798e725894a2d444997fa2fe40f98bfb08923024a378c0688932fe43cc8303180a1cf40f98bfb180e11245ad945b1232244c46288b317aa51a45ee81fb17ed112622481f317f6301431f8bff1d9a15e45fa463f83e62fec602836917e911265fc8c05178a0e940f98bfb23fa241c3e28449180656146034449980a07cc5fd8bc5074a47f4482844906063024360863f28ba300231fcc0503e62fec224830317fa14c43c28c09178a173c4eb8bdd0ed61eb2224cbfd180a2f141d281f317f62fd45fc83bfa3fa508c7f241f3980e30141df875303e6300c2a58d570c4618ac6528bf928a62ff21dfcbf918121da48d48bf7060630140f98c030e7251746009881180a1d540f98c030d32246c46d88c70892369c5fe41f383e618fc5ff41f397ea226460481f317ee4be45fe41f391323024c258c010d721b0c28e8bf50d4a07cc60287530e725004980891b1232101c10c923311b623143b88901077e437c3118cfd30d907ce602889918121ce438e873317f22ff43f08bf7151a18fc5ff984b18022fd444c86a5300e4c040c48407043260a498481f103e61abc28f97308c7f2ff4602889918122fe43f0854b28ce246c7f48bf5282e3db44c6463d8e8e500c2a1463b86e63d2231cc00d115118c603b86288c5b0a040404227875a089c7a446298ee226fa244c6cb20461222310c73b0ea6102c1f482f9074a0b1411d96712c2215fc0b7885d120a085c21b961901da18ec41d460daf4a01da300d27d0aa2576a2bfc2f908160fa4429857e8bf310449a14351891a0f541a8857a8be305849b5814487ab12341ea45e9915e33fa2e3c4fd01ad168e0bc83c88b0716fc2db8132897b1b2c25e4003800618a2058c003016103a600180e88377000c0dd41a38006068a1d5c003075504ce001813280fb000c03e4235800608d204fc003013d153e001854e8013000c0044551800625a228fc003267913b600189bc85cf000c1734459800649ca228c003222d0f4600187ec8793000c72d40b9800602e21aec00308b10c460018310868f000c4d4430d8006623215dc00326c50a860018e74853f000c460429980060a7a118c0031d45050e001830c8247000c74f40918006183203dc003266101e60018e9c80ef000c74640558006048a029c0031d0d00e600188f48057000c01c40258122000e012802b0006014c0f7894480a7014c02a8fd480b31af4aec40038006016402a85b50af500960158025000616f4029805503be25344a0946f128d01d63a985e8805706ac49b819b12e25f1c0c48407004a000c02c8055131e16d42bd802b00af1d74476402b828628ca012c0250a3e01d4012802b0006170402c80550af6171c49b87ab0ca625b44d68971134a11d44c3402b80aa014c01280030b8e42c41818940804b0f24012802b133e4f04150896c805757ec49b4029a32e0d748f84025a7821e24001807700ea0094015805300aa01e428e86c1113224dcb9e84eb309e07bc0ef93d507721c5c3a89315099e062420380290d5a1a4c141807b0de20d1c15d95e12b66015c4d6823112ce25c43a283d1131e0be449087150a62261a118c3f70aa101ee49b984f0e4e00a403c973d00ee0ee403d93c10d82620c32b941500a607bc02a81df036e1142014c0030a3a00940158937099e613c39380792e7a01dc1dc805303de01540ef84eb0d821e2403a802905d60a6434986ab046206dc204845180ee01e41dd9108879329bc1e48a2300ee) (q (ReplayFast.packedGroup 6 0x3bc0768fb91ee209c41e440679cf6097c13682651eb63f0c7a28381070e14f2032c5d10b9e152c2b88fb5094211f200fc25d04c23dc405c8fc28017002c0338f291cf607bc145400b80ca3e440bc8e7b04b209a412f826d04ca3dc47ad8fc31e8a0f241c08387258e112c26083351f723ec40128fe30ada03f475d801f1d2e002c7da4067a58e01947c883530ba6173c033882504823d6c1c1842b1f59019e0328f491f2205e402e880f086a3dc413b83c90bc63ee2032c17900ba39ec128837902a64b1c7ad8939075a0cf402796c11f623afc7a297072e26010412d81ef1f72189c794405d8ba6173c036805d1e52059c0b681611db23e44779806706a60de49638f5b2ac60192033c05d1e52058477981671db205b47c8816f1f7a057473d80c080bb0174033806f1de6057c0d28ed880df073c233406780ba019c03785d11e2207f47c8817102d2058c7de8ed91de6421c9348fc103a2152c2b88ebb1f6a13a40be41fd837a3b640af8ef302d63ef402e8e7b03fa04d40f7847083fb01741d940658ba61734032405d80ba3ef40b581fc80cb0c6419e806480bb0174779815f03fb06f476c419183723a5a032c21f1e8901760f7835300ca017403685d30ba2173c0c88ebb03fa042408e81151e223b6404d81690f7a3e44413837904823d6a0fec35300de01b40ae8e7b0ba617442e7963b2b7a4ad42a5856d1f6a26fc23e887f105a09040fe419180de01b40ae8e7b0ba2173c07a86552c7656f495a854b0ada3ed44df847d10fe20b40c881fd9eb60de47c892c702d23b620c8c5d30b9e09041a980d3005a1f6a0c5c69b068a385a095d71d02de0584993412982223f4205fc73f08160e944e240b788160a1c1f5938a81670fdcb0c942b24bd017e2b1855c802304a400880991ade017c2fc8b1e80bf026460680111ade04a402f81fd1a460bdc71686a1098e28843a483f7072e455c61a891b1232244c48f8885108222cc3e48329293e0bcc107821709b2135425580eb0166389c3678a3f087d02ce05982910d5a3ffa04cc1290536017c0fe87490a5a0264263845f02560a44200818b1d8a150c2c280bf016e46940c49427061e08440c8818d12a108465aa818d83de01f205bc45f117202dc44295dd13761ab473b40bf825204ac0ce840105220264263852d00be188c0fe85dd017e0c3ca138189033e469445c80b72bba37e4356824d2fa239da05fc1fd0e920264296845f00be04a4095818b0a86151c20082910d42131c3c282110c6a1dcc05f818d1fd2577471e86ad063e292473b42119cf207f43a4809900be04a4095818b1d8a0a6c5328190831b1d242ee85cd123620c428682f71a95062e200829108be1a84263852d0c461d242e68785113a225c44d8fe9110a577445989191c7a53b433c86ad234a083c05981890592509cadb82f50e4e0c3c3eb92bf0c3a062c31287631a89062e70b8e72825702640fe81290022363402f89ed053627bc0c840b788be1d242ee88b9116e1f1c7f4889b123a38f42a383270a190266008812900be07f46ac80990bca177c6e7874907ee1e3c48c88412a92341c2fc8afc8133017c0fe87490132226c48c80b725aa373a05bc69f1b9d02663a48dcf0d3e02642f688bf12324b5204ccdcf0d3e14b43a485470a861734193831f0f1e246414e87088023017c0fe8749002217840958913013257446e740998256244c44b888300be00442f281fd042e178401f82f902520a6c3a485dd098e0a9c61f852d29da37f431f854309aa03ac19384ad14da1f349b2954f016e02641e9412b987e07f402f812900220b6426388b30bca08442f0803f05f20a6c3a485dd0b9a1e14296927f234a1f5c0c5818d0256157c2aa87d5062e150c44e889b110a2464a7682a701d6553c5369476825707f402f812900220b6445991a5031a062c17c87490b9a1e1429687d724fe131c2f282110bc200fc14d85dd02560c5c2a184ab113a226c442891929da0a9c075954f14da1f7443287bf0faa1384302847e825707f402f82f9002217842f282d9116649fc3a485cd0f0a14b43eb84c70bba1dcc09584d5110a246c1538e788257017c25681fd0022085c01f82f9077a1d242ee82fb025618fc0b888a11136211448c832b054e163a17dc593114e20f42d9850b14ca5cd216cc7490b9a369429685e50bc2373c1f8878f1232226c2a182f90f0a14b43eb829d8ee63732008cc1d053a004433a866503fa0be4094829b00be1d2416c8c3e85e7043c08685a085b317343c2852d08be36a471e8dc72db61f5c31e88d30aaa1dcc443889f09aa18fc075863927610046008852d187d00460fe82f90e9217343c2829d00221f5a14ec1fd11960a7471e8c3e854f0fc4286429d9b9e0fc43ca401183fa0be494380111b9e0fc414e83cc8023017c2e68785098e1a843e58c3f08be38f46e396db0022234c2568555110e135407586cd09ca1bb214ec3bd1b71003600687cc8253307461f805f03fa04a44ae89611782064622f86a1098e1d241fb878f008e246c48c8fe9110a226c71e84d92ea218fc10b8097095603ac9bd412983fa294c63a405f983a017c0fe87490b9a1e142638c3f0a5a233422f8de712e637bc2e588cb11a622cc44f91a51bfa025c09481910b0e154c2aa84450fae0be417d8a65297506460fe805f187e379c4b98749098e) (ReplayFast.packedGroup 6 0xfc0ac80352d7900fe0bc85d10b9e152c032847d09023f0c03884e902ba3aec7ad82751d85000625b80531ee202047948087007e0004061817702a9030e0059087004a4dfc07f81cc807f00f401d8ed91d2e05cc07f8024800300047e184ad00a63dc4135808701023ca407684b7039e3ed4223803f0292009407c8ebb0096030a01fc05d2e463aec025971c8003020479480531ee2002c73d816900023d6c0b18fb5007e073c13482631f223d1410187f91dc6081a01fce7b0b9e00f401f899303663b647a28613006e112cbb241cf80a203b402e85d10b9e1f0c43b847d0aa63f020d9c03f2ade3d120b1c44709e617bc0b1400184ba00020b4c0531ee2020479480ed0016017473d8071093e3ed422384f30bde058c7ad815d104a0b4a0b1d7110c2a0824277869282bb174c2e7823e810f014c7b880811e52021c0ae8fc3050205520aec259095a00047ad827302ab10d47c8400181da0174000813f9d76077408fc42d1f59000602785d30b9e08fc41288290f861fa400080c6810f0964045808701023ca425b80531ee2002c2e985d126fe05540ad90871e2200b4084811f1db2057401e8f9107a239fc7e18f5b095a013c069813f1d76026c3dd4081896e014c7b8800b00ba174c2e881751d4201bc08182591e220204a84947f210e00b4084811f1db200f40ae8f9107a239fc7e18f5b095a013c0698ebb01c6026c94c415d9db209642e785cd02ba3f0c13d80a91e8a06cc7ad415d9db200b42a584b71cf617442e784ad039e237446f8877103611f410f8fb51e8a17dc4af4081801601bc788825902ea014c7b885d30b9e074475d80e32d761fa4414887b047e3d6c139932d1f22073c7e140538016174c2e78053096e04140408f9102ba3ca40ba8ea1012248c412c82771f863d6c7a285c31f7a073c46e88df104a206c120821f06b23b647d681d3210d057602980811f22002c0b492691db2058c7de85a308c2096413b8f1102ba3d120b8c1e700f505a602980811f2212dc0b481631f7905a608281790b460244918825904ee3f0c7ad81711e89020613e808082c7079c005807b8b0a01f2029c05300f60356005807c80f7014c79480d51f223ee40bc84b902c63f0c13f919100f63aec07e8e970b3617442a585711f823ed48d787ef2e55058e0bc80ef001601742e985d104da12ac0b48f4504ee00947f180fd1d763a5c025803b2b5a02540b187bb021205620b4c26d001600fc0b1846124d23c4476c815d84a6087a029c0d51f22002c2e785cd02ba3ef425c80b900a605a47e1917904ee3d6c7a2817124d23b640d9c325217505c601f85cf0b9a01940b186f310fd0576080817501aa3e447dc805d0952057491880251eb6096413f8277009e3f0c7a281cf007e22c4434807312aa039474b81b31d7505762e884bb095e3f0c7da81cf11ba21dcbba8fc081ab002c0bb97dc803b28a47da400b80ba05747ad821702ee05c47d8800b04b2098412e8fc31ee201ec08080f701fa3ca475d8f2f1d2d002e1088ed9007a05c47d8821702ee05747ad804f00163ef41a9805d0ba617442e78241105e2094416886d003a09e41228f7101023ee425495ad0f9e3a5c06e80ef01ca42347948ebb1f6a074406a84dd08f5020625b81050101091610b801d04f20d4c2e985cf02ba3d6c120882504223b6401e81711f620dd47d6804f00163ef402e97771f7212dc750842d1e5100761a985d30b9e05747ad8241104e206c0b88fb1042e05dc0058fbd0b9a3d147b0829b048a12a42568fb91f8602441408f71003a0a8c74b424586a6174c2e7815d1eb60904413881b0b9a3d147b0821706e208441a7882f116220b476c803d02e23ec40bb804f00ba1f3c06e83d11f86190c16f89f91ee1084610b815d1eb60d4c2e985cf0b9a045496395a906323d1412d956482e3085c0ae8f5b02e23b6408a821104b656a47a2417180163ef4252815d1eb60d4c2e985cf02e221cc4168244842f05747ad800b1f7a0d4c2e985cf1f22097c120882710ce085c76c82511f6209c6252817084a33e440ae8f5b04be0d4c2e985cf0482209c40d82171db2087c7a2931b00163ef441788b1039e3f0c126c4bb0bea5d9401b846c843f174c2e68325043d085e0058fbd1f220d4c2e985cf02ba3d6c12f8241105e22c40e78fc31cf608447d892c709763d24225827b0bea5c52108c3530ba6173c0ae8f5b04822094027800b1f7a017402084a50f8606f40e38f2903fb039c74b41cf8b9e17343ba826d095a19120b8c5d10b9a14fc232415d87063eb41bc8f9108563ca4033c5bf1f8d002e0bc800b02ba3d6c1bc8f9100ce09b42b697051f8505760058e7b04be096c130815d1f223d147e187710ada15c41b884c1065d057612f82611f225c1c7e1400b801605c479483530ba6173c0ae8f5b04822094407817900ba178cb898fb8801705c41a985d30b9e05747ad8241105e21b400585d10a96054c2b88fc11f6a5cac2408fb909ba13a475d80d5143e07320b8c3530ba6173c0ae8f5b048220bc43685d102e2152c0a985711f823ed4b9584811f72137427493f91d7505c61a985d30b9e05747ad8241104e013c0058ed9007a17441618f11021a1ef4049809b2b823aea0aec15d1e5217147e3416984e2014a0b1c5711f6a014402e806509425c820aec3831f5a0de42158f9080db))))) (q (q (q (ReplayFast.packedGroup 6 0xfc908406daf6a01b48434071826a1e6c1cf829b0fd220a466f918529464d242f981f9243e098411e406f853612f2032d1f104ca01948c2406d8c524b1a034c0a101e6034c0f780672a8203cc05080d7314e16d40994067aa823f3415882c109e25a22032d1f11f9a097c134826d232e46f4307921e80bb0994b8e4053835644b201fc9b508aa09dc7e681010172486c02990cb2fd600fc8f881810a72484c02e890d21fe156406d83ba80bb0dec7714053936a09dc7e6811b2bc500fe05c8395005a00d422a827708b25facb2382b9007e012e2de9218807f40fc10182330bba591c14d80bc806f05ec0124013aee6608c934400b841242ca004c27b0bea5d54ab7400180ce3ef401b80011de6004c76c810b00123ec40a088052e02002c24f8fb48027019c009403780023bcc2ab8fc0801700247d880011de621b4005401f86a617c2005c03f0ba2173c2ac847c8013002c7de800904e23b64009c0011de606c478881bd1e5201f41a981c703fa5b22005c065001217442e684a308c6134c74b800b036a3c42005c0090ba21734251846300163b642698e9703823ca407780131f220004779964b2d920e6493240138ba2173400484a308c6134c74b801303823ca2009c5d10b9a0024251846309a63a5c0058ed9008203bc0c280011de6013402e81b51e22004c3f9884b063207a440788130ffa1f4408b825906a60eda009c04d0ffe1f3408b82592a45002e00485d10b9a002c7e184a708c6014c00f400b80ca17342e880090016004c231401f9f72004e26981c71d2d002e0bf85d30b9a01c4251849b1f723ed40488f7100163ca40378103104e4b4440d8f45043a0a8c0c8400b82fe02447b8800b1d763fc40aa400b82fe02447b884c100023bcc005835d1fc23e440098f5a8017174c2e780ff1d2e002c7ad8377047d002e30a80370a42239a004c87310d621d441687e50ff6002424c8071094a128c2538fbd1f723f0c0058ed9003e03e407f8ebb073e3a5a01bd76b006e42ca005c7fd0015007e0008ef30ba6173c0bf835d1fc23e448f38f5a80170004779967b00860d4c18c8397278a3e42004c00b1e5221ac3fe80011de6007c7de80691db205fc03980ed01de01b40258f711f723d6c7888009024e3e42039c0691db2010443a801f1f7a0004779804d00ba01cc12c807f1ee209a41318f911e8a0cf4967407f80023bcc026805d10ea01040398259003e3ef40348ed902fe21ac43b83c91f7201fc75d80f71d7e020203fc01f1f7a01a476c817f10de1f7443588770082021c7da807f01fa1ed474b40878ba2173c04a406980163ca400f8fbd10ce20440348086812b138c23d406980163ca443a87fb10e620840008ef300d203b407380ef1ee23a5c7dc800900863e4418c821f08523d12043c0012c0a3bca00fc00b1e5221d43fd80011de6007c76c810b0a7e5e3a025c0e7035a3a5a00fc86b00163ca400f8f1100163ca4433881100023bcc0d68e491d2d007e3fe80011de6156c7e0400b90d60104025801f1f7a14fc0058ed8803f21cc416806f10de1f7443a886b00820004779804d00ba174c2e885c31f72021c06e810101ea03ec0398f711d763a5c00f826904c602ec04a8f5b1f223d1414d87bb0646042c76c40878b863ee40c18873105a01bc435887700820004779807f01033ed4b9b8fc080ff21d443980011de6013402e85cf0b9a12cc75f825900e603940788ebb1ee24644918812304ee3f0c7ad8f910de63d12037c0011de6173c25284a3094e126c7de8fb91f863ed40c18103015215449688f5b1f2245bc7a2404b90ea1fec0008ef3009655ec76c404b90d60104005c0011de601342e985d10372069474b8f11012e04443dd400180023b640de807e8003002c03f806f1e2200047d880410ba61744086808103a23aec025809b0f7621ac13885b91f790206005807f00de3c4408680011f6201742e795090a96020443c91371f6a15c47de853f2b1e09c2040c00b00fe01bc788810d00023ec402085d30ba2219c1388fbd0ae23ed402887bd012e070474b407f81aa019e2db8fc680cb3ee4029c5c11f8d007607091888003019c0328f11001600748438ed900a63dc479480010fee212c21a831907663e42000c01d00023ee400585d110fa01fca46854b0ae23f04b958fb480ff21f4005801d1e5200047dc80531ee217442e78fbd09525c047da843508fa3e442a5962680cb002c00e806f2d8e01ec7de401d80a63dc4005801d00de0764032401d803a3f02032c11f1e510076788801d007f5c047da401d80023ee400e8fbd0952014c7b880f100161744270855302fa3aec0e8807c803b014c7b8800b1cf605e401f8f2900ca3c4400e8ed901820552032c0011f72002c2e8811d08c2075c7e0820b0a963aec7da972b0fde01fa00ec03f1e52014c7b8801d013604fa00ec10d007e3ca401e80011f7201742e985d10bc6203c3dd8051003900fe0008fb90016174c2e885cf00de07447888fc11d764024025809b1f6a032c10587e7021204543de803d1db100060298f71001612dc0008fbd007e3ca4750806f04b23c4404081d11d76038c04d80c70fd2219440e882902ba3d6c139826f04ea3e447a28fc3043e01949348ed8810312dc3ed803508d500feba98fb500a63dc407680011f7a05e4005805d03d2203c43b88251f82) (ReplayFast.packedGroup 6 0x16d43b5807c811f613c3b583091312069409c83e32b6e038c1ef979f0d021804aed808f1ede114202ac309026a0b3c02a8221146a5e92075c78b0c520c241f192b70c7608340cf8076811f023c25f84b729624af41a440e5834a35f413c834a81c70c24082988f01c309f478c40db86960d3c13c96ee80570c241a48411082a51f401581d5221200d613b950c8057066c22e8295052e1a44344868119a604e41848415082251f46478349026a1e2c07082ed2d6a45dc06d86f50bea077c01581590aee00d2070c1ef2211036e082961681ab0eb41d7802481a73b341e8947a81970b9cbdc40c9a02e0c9481240c7874a32d2014c029151502ee05d8afc818734842a440c18a062d5205ec4d30a8502ee60785a715e102e658f82cd15f902c62188000806700b4019877102a102a65438a7d0b4e29ea050c40f05fa1d7c7ce409b8eba14c42d889130f2619743319438812b12341ea857a810f1edc2c1408183de04ca03fc5b50b7a04ca039c2ed07dd01c659a93e7160501b617f8c4b098e625ca1c406980d22bac60687e115f101a65d68e5080cf10145b9800080cb254c6234061827a0cca02ec40d06cd014e1f6989a80a31cb4276404b8b7e02c2021c69906c500fe3968a14807739a40088e58806b01dc229402986b6440200fd1f7244a1dd491440138e2e0aaa006d3690a91001e2608fe080030004003805d22c1001e00081c1207e03ac0254001803e486c00390ff001a432c085815f007a3f2c0008029006a150429d803b2426127c00987f5100222acbb8812d2b02164c17b8e6d13ae0e8c13393a480270034865800721fe057c4098891002607a48b040138096014c00f921b0076484c24f800d005200d4bf5800721fe432c085815f007a013490e801309c204a484285150282006c401862b2656487c6638064807700a4006801f006a5c04bf54035800e43fc0069567219500a600f80072701007e00390ff001a432c085815f1f9600042dc916100ba007cb5f81e9101e20443fe87f311f259ec021854b0a561d2c17b83992c5a47c441f97070652099c90f401f8b72458402e800721fe0034865815f007a0134b8e801f0b6a486200fc5b922c2017400390ff001a432c0af849d0956484c90f81e9101e1ff447c967b0a96007a009d21b000e43fc088921d2702139c93c8140801b06f400680130a96487400390ff0ac22a0c909401f86a6001c87f9707254a00a2009c00721fe458402e96f7036244b2006c00721fe45849c0807d00ba007a003c007243628a4006916100ba001c90d8179007600fc909805100ce486424e801324d211840ac8069219644b401a81e92b7200f4957880f102a5c74842887711265e3412c85152422110c269847b207e18bc8c684c1243d004e909849d00a200348b0805d02f200ec01f859b2e121304908921f0082110c030971d02da059c8f890cb06f204544b791970026071cad48607207e17fc94084d319a90186136826100c1019e003921b02f200ecb894061a3e20de48cb405d81de019c90c4007807600fc0069161243a16140b785c900fa04cc03385250a46147403f8073028e07a424a8025102a484c12c849f0aa6001a01dc00d22c200ec865816700c217242b892132432152c01f800d22c2178c40788772e5a5be490884412f1900ee0309219001a17242b89213093a01442b6857322c203bc7e6811505160cc496381c702a647c419a903f00d2461401d805c80c300348b080670b6a486c03e813302de054c3b8814b0a46147411895f704b2484402084a527f20184b8e406982f200348b08fcd02da059c8f880c12195019e07680e701c246f481f8067210900fe03885b5001a458426e807100da00fc034854b243601f409987710a4657dc90897eb094a3fca034c4dd001a4874034807f02ae16d401a92192dda1384909407f80fa04cc146822480d3003426e921d00d2075c84284e709d2486490984b1092a16d4039c07d0266051c125823080d300348b0803f2196137490e912d021a01c403696bf0b6a5fac0e6944700d2484c274908480e3003490e92190b921384514921280db039c070903f2d12421201fc03f02e6045426e800d258e01b403e800d243a054cafd85c90266377429285230462416c7a4827b30bd01b6963803f02e6003490e8fcd1452484c27084e9243242140ee8ec313360eb4060403f9f9a5ed426e921d007e48649fc908509d2484c2ba806c807f5ed4006921d0a0e138490985710b9100360de90cb0b72486c2de9219095200fc2a581ab225a04349af97eb03de070481f85bd243203ac08680711016025c006818e80e348742de92190b72486c254970124261384028816b007a05d443287f50fa25c0cc22806508d60c64b3f400d83ce16e490d803f0a9616f490c84a9243a5c04038921309c20144075816b007a0ef4a8393f700e6483cb58840b07561bb45aa86cb001a47945a78e2e80e700fc9fb841e80e3487490c921309c2025c086816b095242143f5833b0fee22b440698450b260b140c7403f8b7a16e490d81ef2f6a432c0b5803d2a120d4cb1d8121058644b490e8fcd243212a40398061210a026c07284e701921fa43e881c1007e40fc4db837900e2465a039c1ef2c7601cca84400d85c20b74006407381ea195201fd1f104be09a4136826500ca465c8de921f230a)) (q (ReplayFast.packedGroup 6 0x548ed912323aa12a428a8517060a07748e280190326102c707401980325e4cbfa93ff0719006626e92f900d9005603881ef00360274060816f03d2205444981170d96005488f911d0952138428a401580e205bc0f488151126203c4038813003607bc03e8153022e1724365810b002a12a428a84dd09c2020c6ee81dd237e1b9421391a7236a0de40e481cb231642f4817803d021a235cb25958b012e0acc1818493031d00563f28071003607bc03e81530b92042c8e8849f003a154c839838d03ba4704205880710ee064c2d48479002a00640c740c181de411405dcf8703ba072c8db409d80e2006c0f7807d02a6172408b86cb021645248a39145222612a404e91412e02450c2708553071a02ec28a90451f0e07740e5913f263244f41e081271ab502eeb809143228a4524448888d10ca1f94403977520b2005400c9055031e0774205913e813b444c8a2809d0182071c05d901e818312a48579013232614fc619812f26be1fdc2d28632813b054c8228f8703ba072c0e3913f263244f485783c10a7e30cc6b385a71add006e03881ef022e1b2c08d807d06a604740ef809d2292451c8a290d50aae059425481451006224c00d857b2e02048c06081c71f0e145a00dc07103de045c08d807d06a604740ef81e1013a43548a381652292155c0a2880510b6200c43e88930ffe20248899145095204a48458111080e1724365810b181e0e3406097012286138480d801b0a2a16bc00a97fb1f0e063c0e583c32279030609181c71f0e030204ec6cb023e04840968f87038e0272096d6c90be2448c2ab9120813b03bc98191c9013a42fa090d70102423e1cb4481278d8652849164121ad9217c489185612239047e87790eb21da03bc254816f03d2205444985170a2a1374270968921d25c0486d411d8d9606c40db81b503360b1c7c3811d02420c645b9829b0592456c126812303d2203c40887fd26ca047c87590192d4e439a08fc5f12cf6047a091d14721aa42bc04e914082433e1c163812121aa540c857412183d22054449812121de43ac87684a90a2e145486d84e12e0243a2090d5030be2047e8608557218504768dd913d237243942ab85f08183436c7ef96c9228a407c26991408177025c0074071821601c405d80c1023716dc02d40c180b6046c06091df2fe22c7208dc11b181a2c6c5318b111c824ffa08dc74302365fd43a68b2882372a54a368a62817701c408b810b1866016c2dd85b702362c8408e822501762cd4361859106d2188c2628b2e823b477c2c38b348237030471997c11ca901c6038805a823340d426991cc80e3045c038851d09ba042c9e886cb0b7e16dc03e835102322a5c5318aa10236047457c8b45260e2c6a08ec7530e72047c08e870715aa1604600411d8e721d4c336865d0d721e3458b8af51802246c48c852d144e554c1f68fe911360bd455981db072a0d942048b3b041e0a64154811c823f1ce41878197023a1a9c9808a9a823b29fc2c08a7682371e7454f811b0b9e2a6a08dd233080e0c3c0578a8f15261aa467184c7300e246c0c491290ced04668a491db2042477c254816f257501c62a5810b00b616fc2dd85b700fa1dc408c8f8523b6477c25480710236376471897930df61a945d696370a5214cc314857d26be4b1c861411b80d21cba038c1191f0a16fc2db807d1c1e2cdc619807111a224943e29401299a1e34a338db30602531c1684119952e298c2d48a908107167c8388082822f160c02d411595c6018c58c410b810e016a00bc761002d042636582ec804352f40104105881a0e849ca41039286077a07fc4bf02060092032c06500b503f61f687390f0e198494596d681f7188c31a8ecd17d103e65d583ed07f22e2a07ac3ed089103ce1ca83e70862108a078c3a519990396bff906c81c30ffc0d280e080c3018487b90f90aa643ca071c42322a2109c21691a281c30c244c440b99df2368c39c8e148113100c1754079807a242202ac351091a0f54c2984ff0af6570c03e40378db61b8c3494005806e00147fb8309005649f41f192b70dfa4a8c09a878b03620d2cb83856f1c4a3decb7780d5252e50f2002c0050612038409a803703625e7c1f18055311e5b0444c8079054215cc0ef960880ab0c24070950c800b0c241a580e1005604d400286c111fe02241dc9599300208b435680550dea4a7c32b408986120d2c070979f30020ee2002c309069e001428081cc800b0c241a7834b01c200ac09a80052fe64adcc0082eb035e0224b0183b90d5e0a84be285c8800b00ac2e48005148502961909110800b0c241a58373014a526c3c5813501c2023c29a85370e4a00ac42690d70ade0f6c20383950b2e00ac3c5819f099e11ac18680050c3e371405c8b0b160e545458240a586120d2c42683db072a03840158319006e06141dc861906a64b4c27f82250231023e1b796ee806f1724015c3090b6a00dc015810501c2023c1a585230149023e09c8230805700dc01585bb011e038caed92b72212149429180d50841038e2dd8037221216d425f8525014b035403e40378b760c24291845101c203941f195db0c023dba015c5bb06125cec22e80e32bb612fc01581030c02262401b83488057117407185bb2bb60a4434486812e7612fc3c5819b28ca00acbf7835d014a073201bc27b006d023e3db984f011e) (q (ReplayFast.packedGroup 6 0x5d6412a8121268200fc09380d303ee07d40df958705da0bc4917803900de0afc13f8a9f1e06007c59e934d0bf61dac091403f804204a401f4021824e069c0104129810e5d6412a8133010e4d04bac80d308062a842248a9515362a5c54486990ec21762069c08729f200040fb89a12596021cbac825526822a7c00b82f12b0e4cd4113827d269a007a010c08726825d6408a8127021a07dc0d480012596268401087af04ae4d340694127810e5d6412a8132824704d438f958724624ccc1c5402180424592090d507026500fe043975904aa0204043803e821b04840868041010e4c3c27581230d322a545488a970e1e2a4a091c08709d62a72090c10d0082021c2758413264201843628585002e0bb4200800107ee0484599949715ee06ec55a4121953e513c39c8b3115ea06ec559410d810e13ac5504061814601f2020c029082a1da40438041013e2a82020c041005210543b587692a1204343b381210a3a148c2e1849500c20ffc015406187664e140304121835607dc02080870e4e509c08f81c307c5047e93e82ef0d7501060d58029082a021c3939427008100a63b5811f00520eccbf797f326a500a63b58767023e4a44393810f010e1da4a6f980102b600a208fc0870242159c08f87b28243021c02d810f0ed60eccbf9931525b5047e0d49486823b160c305400587fe001208dd3430233160c0394115810e5b9a086c10d021f066c0438e1c821b1da454a40658b060192085d453181904061de840b21c1028e0f78087264222640e181c1002e0bb40808020809f2f5c051810b009e04345e5810f00c631fc643984f0e2e041c609404f97962f5c086810f00c6028c0858c8504aa07fc027410f821e325c5eb80a30216043412a81ff154d043e0868c9119362f2c5eb80a30216613c38b8107191504360868aa7009e04365eb80a302162f2c44c80bb0102320c2c2810d00c61122086cc87289e3212051cbd7021a028c63e410d821e326c08a810d192104560f9810f809e043c5eb8ce506da1d4c640945318f607bc0888f79190504461ea807c821f2f5c672836d18fe0436a378c808217327464480631985005e54f8a9301e6005c54e8aa1010e517454a93f715362a44315818b151d005e550808728ba161c02d80f3002e513c54d40179666021ca2e8b430b9e161c2958781002e2c240fd8acd022a2f5453a8907156a4b6c5c08dc081e72a8408680f302162b6444c8b11010e4c8c3b58475158503ce086810b021a226404393230e2e1dac903810701e5043644c808716522c6c57c8e1712325174991810d168a1dac572886105fa2b3a086caa1153e042e043889915264c8c38b88ff151e2a54083ce171232231444d859106d2382c5ea862308aa61b45f440f397423032077c1eb1995034e0699587092a4cd476680ee81a7016c1f39215085e459c8fb81812b32125407797ef01a503be3289199245248846cd8607169501665c192d700b21dfa072ce6f1a7e3002071c19f284d037e294862880cb0bb40324003800614dc15d40c18022336205fc42301c603cc2158435236502ee3628087264102763658582812f161408240838b9e1ae47704071ac22605c41f885d065610dc08780ed2d7d01b63108635017d013e5eb839d15590106176803fa5b6016a01ecdd11ab6018c685403785da1e9c02d401d810e240a00dc40b089100669a587a2802b00542dd805a802b046c00d807103de045c365810b0b9201f40a98015036206dc0da81d903ae3e1c00e80192e0213fc0418dd9006e452489e901f20aa377c1fc80de806f58ac6ef803d006e40a4213902a807b41ac213906c806f11dc06f83f9217100768db9144803300648a4901f20aa5bd48a04019aa4e0064440881703d205bc0b390c08033145428b80e50232139c213906a802b01c400d81ef00fa045c365809d002a5c0400c816f006e447c84c85e30952205400e88931fbe145a01bc071003607bc03e8153029a0054a77809d022e1b2cb808019028e00dc7c091c9007a26fc09d90bf0a7e256446b80bb20e500f61c2837d21f500de038801b03de01f40a9814d002a53bc04e81170d965c0400c816f028e172407784a903d2204440a93651126145426e801d007a0774020804f006e1dbc24b403789ba054c0a694ef137e122c036848f2b26113430a803707160f6401f406d82a60534a7789bf0916412c99c97c3007e1014356986b0c2e1aba027c37906fa26fcb3f958927221252020cf7d0d2a3a4201fc14702a60e2c01f848b080a0a6cb3a902b0856409a01ec0ef0d9607a440a88930a2a13740a38153020e078c1ba8383007a564c1258e7c807b03bc4fb90432e3a00f46b2401d81de1b2c0f488151126145426e9701028e054c0e581c72d12078c1ba838506fe0e0c98d801d208600f483784e7239900f607781e9102a0104b8e8243009e418200ec4b5091e564c2278e6b04961d3c012873525da55147ba4019a3be476498191cb2242549c00e85150a2e139c2699075206607740e5801923850076447888126ca205c34a81e92066059c0e390c0802b027403881ef0036045c36580c1002a477c8ec912123a6138424e8515111a22043f2881720b207a483a816703ba43048e181c90033109c8dc401580e207bc00d807d013a03040a981170b921b2c085816f03d2203c40a88071126) (ReplayFast.packedGroup 6 0xee1d98b83007604b48fb40fb87962aca079d373089103ae0e1809e81b316a49f34023810e008c44c88ff153e021c02180010f025b5c48c83ff270a0ecc54a8fa70a622a244e68a8a8073338c013402381b22a845788a9f01f62a440118b11007203cc58f40398d4a1af42d580ea8047008c07d8a9101b22bc45508a9f1642385c48c88c511361aac39c87810eae161c29598791eee1c5c09a80390636613c55d403980724012011c02301f62a4406c8a9f15421ce4578874f16462c54c3c8b41051a041a011caf101b22a8454f802306d22a52011c0fb152203645788aa1153e2c44011804324bd008e48d891311b6495c48592eb162e008c58f40fb81b22a7c5508af118662c842c883690c4613ec59740f580860002075c043247d03665508899017a2a8a053c2f9074a506c21c80a7065502f607580bd01b203d40748afe81eb03ac05e80d900861e64a66886312262b0445992571386103492c875f25ba2b5c555866b316e5f2206cc043066e2b1c6198b030ebe1d0c35e80d9289902f607580430f3203ec07a8337158e02f461989250e861f145cc940f2f122b7453e8235166503d607d80eb008603d40898ac302163b2a089c043299a244c92b8ecb151503ee091807f00a903d607580430f322b2c58b92590e862acc5cc8c01192a2bd2075c0fb01ea03aa07dca9701d22a4207ac0f50892010c07d92fd021724943e285d681f70c3c35c85cf152e010c3c18407151e539426386a512261f2c14194aa81eb1ae430440eb86a22a6a074c04310c5038eb068a9081b7191c1aa40d98d4a2bc205ecb311d962b1a05cc40100de29c2054c583008600040548a6b07fe361a054c6fb008633fc48c889b0b0600042c186fb0392072c0db81c3219240f48959159252a4564073807f01d2065446b8c59240a161429680bc812f5c043b8857b0972441a034c0691cbe009c1568069804e29c400f808709d6105c1858b590b0a182c4d18448804f025c0348e5f004d01a65b68a7100d202e4489925716ca010c3a9960d03de1ce45ae86a5098e258c5b1815301522d8478381e08173010ca668b6080d31ce453881ef00862d64034807d2dae161432e810480d3247c3e48919118a2d641d08db7081a05c421c4027812e2dc40138b6d16ca1d4c39c8043000229c403481ef16c25334a29891324ae02a40db98288153101c97e8b5f06a22da2034c04316c651bc4b18c0c804f2db404b8b59028a02a43ac83a10e72010c3bd858500fa079c03484391066009c42f40af80861bf416a843f262253ea054c7390086241c48287c524ae1e3c32e95ab16e1025e53880872e7a28645ac81ef00fa161422489a316d901a602183dc80af105c00f404380860fe45b2805707f2010c0a88e5f00ae0fe4021815107ee2dec07a82ad000a07bc543404180824c3a02bc0f500ae066c02183f914e1015e02183f900ae01a45ac840d0ebe025cc4f8b5e812f01a41fc804316b21d7c02b89250f8a02a404b945316c102a603483f900862d643af80570d4a3034a298b92812f2e8c03bc7390f1901a602180f507ce4c64187806907c5015e07a83e700ae0c3c1f183e701ea4c64021806982260fe407a83e726320c3c0578799008604d415080a9122213dc9708c0c80af1e6402180f50f160fdc1fc805717ae04d4184942129821a440f7802918d62ea428e946f1c4a01f42b78c4880af1e6407a878b07ce015c28e8069026a0c24a1094c10d2207bc712807d0ade186409c80da80d30fe402183f716ad015e39c83f900862d643cc80f500ae53040f78b6b012e01f202bc739081a010c1fb83f928d62dda021c04307ee01dc5eb87530e7201a406c805701ea0f9c05c942724c2153c17a8407144e31f4a358cbc81730fdc03b8bd701b2010c07a829107ce06240cd813d01722aa2034c0d9008603d4071979f2f42062403485a915d6601c57f40e381b2010c1fb8bd701c61d4c0858c9e81c70fdc06c804325f22f2206cc3f7179e01de07a805730ae010a02bc0f507ce0c3c071805701b208b4619807701c331546088c4f06d2310203bc2910f1618a4075822100ed03661fb8057179d02e639c86a525f23be497493010a520f1c55982851555015e02b80f507ce010c3cc9319083206241fb8aa9300e2ab202bc0f507ce010c3cc9319083206241fc830f015e1e2c1168057151e601c05c80df1621010e07a83e7008657f498c84190312036437d8c590f162bf4c038ef90a5214c43148e0681b331641fb8cab300e330a021c0f507ee054402183030a325e8458f404381ea054462c83e702aa5e7c11686fb0312038400280430f1a246446281330b0a398c06c8db701f634e468394c51a45036606c8dcc81f736dc07d877c82ab0fdc28c415181ea0104c27810c829b04d41b783730c1905265ac8145881a2dc20a0c51b2b2d04fe174935a827b101c20696071549044e1fb8112827707bc097c351022104b62068bf129362a8205fca1102b2600405f412983ba522a093c69b0a1d026e2d3809a8247147402a412189ae3ae48fe411d932a24941f89533267649aa08ac02d2a6a0562069c35118c900fe9388bd680531b2c08e4021842630ca00fc08700421ec401493152bf6007c2684021810e008436087af141200a49a240398b72027a010ca9d003f021cbac8255010204340108087022a)))) (q (q (ReplayFast.packedGroup 6 0x1c0354141828201aa09fc13f00d501ce3658072831b1b2cb4740378d9600da0c5c6bf00d504ce3658132805700ac03540cb819601aa040c6cb0101060e35d806a80ff1b2c03f4181843601aa0bec6cb055905ee15a806a82ef10ec03540cd819a01aa0bacfab00d505ce38d806a82e34654035416fa4fa01aa0b6d35d00d505ae825806a82d34a8c0354167939201aa0b2c8cf00d5058ebdc806a82bf1b2c80a415d9daa01aa0adc24b00d505667b3806a82af61b40354155b09e01aa0a8c34700d5052644c806a828f600c0354145b10e01aa09ec30d00d504de14f806a825b2edc035412b846201aa094d76900d5047ebb1806a823713ec0354119a73201aa08ad39100d5044e323806a82231bbc035410f8dd201aa07bc6e700d50386361806a81af1b0403540c58d5a01aa041c6ab00d5019628e806a80a31be403540498dea01aa01fc6fd00d50056630801118b1002e032800b0822001a009cce3007d002e009800b03de066c08797c32ad6078a009d34300ca002cc0081ef03361b0c28e859503c603dc175827f00761bac009807d002a01441f28691125e13f2009c00b00ca4d0c0f7819b03c603dc175827f007614bca329801266629a4bbf80c5004e010c35397c32936004c12582832e622f449be891b17a2020c00e874d0092303a041c0e1186501263a68083188900ee28e819b0d7600ea005c19b00ca002c024851d24fa00ea024c065001607bc0cd81e3000e5f0ca9a975b24f9002e03280d702220074032800b033600eebdf8006801707bc0cd81e300ca14742ca801528ca033c08980d10d8603149a180430d22412c1ec85c7001600ec03e8f4b0c96012201dc4730c4600d40a3838b0a3e18445e8937d1236246401d88db118a23dcb0c8bd282270eccb3f97c30c5a412a088c01d28ca07bc0cd861b03c2078c5c78177022a5a02002d7a108ba00140f6811e818b03145b793430822043e0038064818b0314032973b000d031662b80c5021e31d2062cc711356269c07f8c4b17b204445f897c30d2210440cd806502264bac9d78c2d2792165406284850496051c012411397b20e9407f8c4b124e23148fe8c3c8223169c39f83a50eae0fd420698a11ea2526400c89270b120b5c07688a5025503fe03280d7a936001a032c0d726860464032949b01ae4d0c086806b0086044c5b8814902222d62032c0d72686043407f8065003a0ab207fc0d70235019606b819b24c2019406b80ff03364984021806b0d321ad43ae88af0dfe044c2d38b64822701ac2c1806e81ff519406bc0d707fe044c07f4111af121d0c5b040ff81ae5e8408c40d780d6035c208840701fe2fc403586b5010231c42c281c5020903fe02186990d6a04445e18be717be1d1449e92f9260203fc5f24111af1258f43a28925178e1f14a7240d7821a1044203806b18ea044406b84010227160c07a4111821a31d41ff801d01e9035e63a8bf316e2035c5ed40ff97c2152c5f5846925f653540978055049207c407f410b8216044405e8aa082230434551410b821a2a5c06ecaa30b4e2a5206bc745145902361f4808c80f3057c03c40cd8d860a9205fc0870719026604393c680a30c54028409380863f3a048c01f082e0632046c40d26c101ae61c8a9d00d60234048809318da010c04c8c53131630a204ccc6d0e8602fc04c8c46817f31b4021949b06a2006c97f8c62813331b4a378c528127024454e806b011a31b4352865d0cca010c5ce94cd0bf2244c6aa840b0f4102460358c6e811b31b40218c5303de02346a2886328de53346898d271226044492b86a325fa34ea046cc6d0086314c0f78c6f299a218ca37840d0ebe244c6148c4724ae04447b1406b953a043404395fb09a10166172883903d101060728e1e8077312460c896318a900d63a9875d189100c66748ce5193500be7038e35013238ea016c09120390056adb878b03ba034498681a107be542c1f0871f0e4e1a240d184f5017d003e0438040800f066c0f7807d0b6a16dc00284eb0076001c11a86c30252437c0ef954100fa16d436185b7054a0ecc007859b0a9603bc8ac89330059003e03e85b50d8616dc15283b3011616640bf98012546005437e91691c4a08dc50d846f216a003c87e920524ca47e2007cba517064b5c65f946f0595001e0f7807d0b6a16dc01d80050766066c36580352d120774003808d011602140bf80d7039a00c40178093080211ac127822f2a1a003c00a40358766077c9638a291b8a1dfc895920b22b24324902806b2105001e0f7807d0b6a16dc01d8407000a13ac0cd968903ba042c2a5800701ae03741d9802d174a32c402c8cbe805b44ac8ac96f721f9001e0f7807d033616dc2da803b2d12042c2cb81dd000a0ecc3658031005e00b404980cd08d65f5c01281cd04b2100401a80150dfa001c9e1800fa16a49ec21a800e806b11ac7eb83b3257e464401a98030922437485590b5206224ccb8e410b800a48acb60859b01ae3fdc01682eb2fae10040e6403b83de066c0f181e102f200ecb608201022a035a01dc1ef000a066c9a181e32a82122c0f0817914d213ac0a785730ada041c01d871f07ca55ac93e403b8f1600ec39a41078d8603440d1403b8b2e0ecc2b3954107661b2c09b80f7232247d406b973101264ea401d8e5d001e2e9496b92f70efd003e81e800f23f1) (q (ReplayFast.packedGroup 6 0x1cc16a8307053201cc20183070052006c08b937318be1a5c1d38c708027004c00d841c80e7027400d807280df19ac33a82f907d2102c84783cc80d3377c6fc8e470b4a316201bcc3d0037010c05080d319fe244c92b806f002601a401b8c330036494a01bc0a1008601a434c898b013a01bc07a8403006d01a6037804301a633fc48d88c7014201e418180f5080601a4aff808680f300a461f406f829200a461f80a906a600a40a48c590086034c67f891b118e2214050830300de1a64387852d0992010c0f781330b0a443c0438509078a361409382e305c21e6c03f8079213a0f5c0ee910a815300a40a48ba5076602a20a4c0d30142010c67f891324ae04941d8925318a9034e05088d10e8600a404392f9187d028601480a118b2034c02181250762378a069c0290142316446881250d324c04069813b18a10496005801a81a7010c35a869906be5132050c00b0141004ebd08012814300a40508c2f005207bc34c809d18e603d4099817d080616145ed8dbd0bce1d543ab862318d2535462640a18086006c1d886b5022e30ac043893d01421c1c3ad8bef01a6312208bc00b0891004e0099464821b526c07940878056021c60e402b803e00a60868029089100160158004810f003c005800f022e303c60684491836010c2058c11299a218c4898c0b24ae04ec043411798363034a378c10821f054c77640298052007a085c00b16e5040e1a682b7069503e64e1844881e31a3c149828f0c61038e062816f2506038a064c043013502ee064903c816b02d42c387570e7a14ac05d87770c46035c4948927124a3fa444d92f306ca150c7f28e4b08aa03c4041947b02e608ac2fe40d78eae003c00580f318ae169c3d140bb920e4bcc7f28c56816b0efc62b40778eae243ca158076814703e40004091a3063dec01f4087a5fa3052031c6231d9a43d2030c10f27a5015e22f84d4805300a412a8091001d00a600780bb0052043402b80610b0a4edc031944f186d018e031944f17d500a6014800e80c3015c030402981ae040c05a8fdd00ae021c63880a3185601fc0148509183100a6014804301ea47cc20183b321b1040e05d80d784aa0242047c8af0f21007e06b8789003e021c0a4800f02aa063c20b80b50e2e1c9c392876703de02446bf85b52d8248ac047817705d6031402489432cba5c14a0a817902fe03bc0818527036a06dc04991ef20f647ac863914f08ee40e2084c2af080903ee39c874081d307bc00740e3818a062a06ec00b001d02f69788cc081730a44057d7c3001d0146343816901965ff2015c3ff0055008e0f0800e802f102c00e40138026027403940138026005c81197cf0d32101c0149053124a1f14ae740178212045a009c407063200a404e80730e72122400780b50212016c89782e30f3200dc29692e71232244c048889b116616142a296412c960dac034400f815e2a2405c800f018a005c148878b1542010c009830f033a537c2038a9f074a008c070806502a202f4bd4843705aa060402882230c460644a158fba817b2a84021800f002e10040b540238026008c00780171542010c2008a9700022a440748a628047005c18785ad001d004e057800f002e2a84021840100960002007ca9f14e202e401180fb001e2a8c30183a5154202bc009891324ae24644628fbb0c4602f426e989323fa2a4a05ec75301c62a5a011caa114e21a9c00b80b900462a8205cc0bd002e043458f83031542010c00080b9002d02f6550804301ba03ec3a289e10eba02f207dc0af151103760858016815f005c1ff8a971542010c0578000802f112454b80171542010c057c0af1df6026c54a40178326005c00f84071542037454a8931126a049454f40dd81ba29c455080430002100c544401781ba29c455080430002100c0c98aa10086052400f840728ba2a7c2f48017123e0b543e48437074a03ea0c9caa31542037453880430002100c5508a9f00ea2a2205ec0bd152901d617c87450086102c03a41919542010c9de925f15e505ae77d800081d71c4c17a870d1ded037606e80871542010c0b5814901d600020b5c0dd010e01ba06ecaa101ba213c77d806e81bb2a8406e8a9107f62a8a06ecaa302d62a8454f8ce312264a1c92b804331362a5c09180dc82d72a8454f816b169202f4592946d166105ae55092c31545003e54f8aa114e249c448c88c5074a003c0b58b2523fa2c5a0b5caa1029202f45a44129841e020c2fe400f874a2a84538927112264a1c18c87550af2003c03380af1df63e541a040af83222a82007c0af154229c49388755074a15e448992570d4e2a5c0948a91001e159406e933682532a84011960d0ac902be3aa8aa114e249c448992570d4e02bc5488023152e583455140af954229c49388919118a1d54b0c8623074a15e42c2831900ca04a403e81e7009602ba094caa114e249c448f87c906321dc418780651542010c0c981e703ee07d421c843f080e0b541c9812902d615341f24193954217240c8c0bd1df5017634d875f081a4b7c49388491252231c35a843302c21b5486984ab0a220174b8e406b8d4a1e3a01dc03b00d50016002806a82171b2c085410d8d960432011c02300d5009e013806a81531b2c0544123824601aa0c7ca1900d5041e083806a815f02bc03541178d96045a01cc03900d5036e06d806a800f) (ReplayFast.packedGroup 6 0x4d403d8195012a5cec468804300a60694353945b1236244c41a925718aa1d4c0d581a700ca016c2249301050e3144091812d03663102029c01300f62344619809500a60c1c0ca813718aa132c043801300861e443a9891911360c1c4628121123622147f480c51882016c62780f1289a19ac9f8409580f630cc00586d080f7007400981ef00a601ec06e80270086026c2eb8863010e246c48c8885113602543a198070b6e062403e8131060e04dc6218013060e04dc029822719ba021c35280c503de24043b8815301e2064c395805b0af604fc27c80ab260239f408a8de8812b004c0218863010e1a9404d81ef0b6e01f41838cdd044e04dc07d8c3102a603c4540857b027e4c0401284870906374a03dc00b0026014c021816508924b0c03d8095027a019402a8c6480f7004c20583f3120e217c961863707f60a1c0b2804305361a9c0f787390ea600e407e83a912320bd444d838905b60b5c03d806500aa265c61b899301d616345dc935522b901ee009840b07e60a6c01c8919113618dc3a980fd02fa1ce448383fb0086036c684807b01d5059622480430536102c1fd83f3124a06ec624816501b600f20b2c013006a102c1f98925053606ec6248039123620d44428043120e217c39c83a9084a1ac433592c307f60a1c353813500ca05946224053803a004c0d683ff0806009c02981b90892025620583fb2586003c1f98925037631240a98c2b012a31920ddc5a7122906e600781ef0b6e01f209ec13d035f218c6b0413d87f63454c2c87431ba9014e0098403004e06b41ff8ce31226495c06c813d0e62338c4899257001e07bc9438919118a1ce403e85851b6e004c22485d500a6048c2d38be4827b004c3a981ad0806009c671891324ae003c06c891f0f924a1c48c88c5123620d444287390d4e0ffc1f38135036a0384032844900b60a1c21292c300a623941d4866b0b4e062409e812302cb04b40098c43130a26043538c31035e021a09ec01307fe07bc3538c451326265c0a98193186e03440438097072204f40d78c5a827b004c09a8165027a0d0c18941b58892036e0098753004e338c489925701b2247c3e492871232231448d88850e721a9c212840b00a619ac1d485a7184225e426d8975183e021c06d8c25035f360c10a898d08be015cc3b84d8835b004c0d6806501c2100c0d286a7032a0ffc1f3813518aa11240d78ce3050e4b0c620891b18a220d40d9812d8026044c09641b3989e30cc1b48086835f0ffc2248013035a019402a8403034a06549618c50835b100c0d283ff0357065422483fb184506a60ca93e729d6102c6ae41a7832a1ac402d92dc834b004c01341a3832a35dc5d983fb1bc506865de8e551b120ed4737419f8eaa05ca0cec5310b4e02720a2c739063a497a06dc0130106056c0a2811301b65c04c054197a936003a0a4d53d0a5a3812087c10f27f6049a060c0c1029101a602d801e805700ac034410d8056043206bc02b01ad031e01580c6802b00ac00a40f3805603ca018c02b006100be015802e832b00ac62c410180560402060c02b01810036015800c818700ac06140118056004202fc02b00bd064e01583ce832300ac37d418f805608120c6c02b1bb9062e0158218830300acbb3417d80564f320bbc02b13a905ce0158e3e82e300ac626416b805633220b4c02b1be1057e0158c2e82ab00ac639415180562f6a0a6c02b1a5905260158cce826700ac65a412f80563602093c02b1c75043e0158dea820700ac63040d38056330a05ac02b1add02b60158e06815300ac61f40a78056106a050c31900cd0276a7292cd27d5020691585c30b8a114400980cc80c7018c00fc013003e31d203fc03500fe312472a8d470b4e1034c28407f80fe003c0058021077e37d203fc01301de0e8409a8d331a5650fc7f28be9116e01e604188bc80c7021c0318c4b002601ce00f80b480c700d46248e550b4e614402dc125001d012633e8685009101360628066806f0384aa098a302e1004e009800e80531cfcbdd88ef014e0a24aba87f680372f5c1f48d88802700a4009801b18e9004e06e804d00362f6402d801300e600dc00d8063081601e471980870eba1a6c86986231d9a392c9df8e5480f307bc20580871bf601e48298c4880f31a6c2018929124e249444288c711364bcc36991a50c46062476681311c71018e6ba8d791bf6021a02dc04d002601cc01b801b00b6326c6bc81ef024a01e46b1812f010e3004031869b0eb6434a03cc5a90141016e00d804d17b201e4205801b009a01cc014809d00b60084bd180ad0f3d016e039801300b6100c0f7854b044e0c1c0a9818d1396077c0d881990206043c0a6407983de102c35a801300e600dc00d812f010e1a6c04e806300b60204bf190d302be1d4c7668e64809b01cc02685f9006e006c03c8d792aa6395203cc037003601e403f8711189501fe02680730bf2112203cc07f006e01cc02685f90052006c03c8d630b520434050c683010d01fe01b852d00e601342fc80130052006c043869b1bf6312c07981ef025e319c3ad92fd21a6249431592e31b11013602680370036037402eccf32aa6351a026c6b5002600dcbde840d072e0bdcb698927125a4dc442087c9009a0cb421e805d010d004e0098029006e006c08b8c7517b201e6aa98c70802700a400d8c750026))) (q (ReplayFast.packedGroup 6 0x4c00c8bd7003e1d4c0fa85c900ca021c6598ccd0b521af405e4019802207d409c83af030e003a008c01103ea01f2008c00d002203740274011800605fc0c2835702f207d400881b7014e008a00bc01300f100460bf818506ae166400080870086007c03f80c2801b004c00780170032037400d802d003e1d140ca831900be021c0358919108200bc0088153012e00340aa810302525eea016c013032a0c64017801102a6025c006812f00ce020c2fe815702ba08a498b85691d7e42a200dc01902e2004c00c831901ba017c00f8745032a005c006808727be006c0708065007e01240b681090059006e0af80198026005c007802f001a0064be195350822066c01d81832eb6341200cc0170036006462b804d0e8a0184043804b8d4a308c35e898318a9006600c80170096003c0288c2d01e6208c61e4051802607bc017800d01c201940ba811b023205ec01f8049030616143a793a9018a628c1fe8053072215ac188404b802e006c0268863001e012c08b404d8026003418c804d0231006e009800f005e003418c83e726322dcc06281190086003c18c802f07ce4c64028809307d2006c3f08d6c8033004c00b800f005e003418c875d00320f9c98c8b73018a0464028853100ba03ccb07809280bb003c18c802f07ce4c649c18051808601746bc40198026005c006831901ba01440308067018a046462b808f1226495c00c40518026169c06e8017001a014406281190136388cc4b8d6300de50e2028c0dd0142005e028805b00a2003c005801680a3003c08b8013001e00a418c80510216023c48992872bca009a028c051032a003c014811700ea3152030c05b0329014606e805100c2005e18180170169018602d80518026037400780290e8a003402880e100ca047c04382d50d4a5004030930112261d3492b80710ea64b7408b866d1b9101c60078c4902763192030c0290632317402f94fb123e1f24b4e4051801e00a4043801d25f2045c014804b80ea30aa017c013005e001c007402f8632012c07783b3014e062c8fb40199ca6308a00ac5310b39003600a8155002a31c406e801518aa00540068019081604742d48c2a8033010c0d74015801a188c00a801f0ea63eec482925701ba007cc4b80f325b9005600a807500c100560068195003200bc022801302260c6400a40458eaa063c78b8168805f188c0574019832a188c043804301661c2c04e400d810e003431180190e8a00bc02294010e9a246469b8c5c808b003400c862301ba06543ae85eb016635da017c01300ca01c4006854b01020c64b8784c1001a006431180dd00261a943a2854b00ca038418c859b02fe05e486f80670536058c07a83e7057a0adc3c78913116600bc263804501763e5cbc88f98805f30cc2c88c54805b1d1418c874d00be000200cc00d003e00642d385310eba152c31193eb00c622dc7f38e2880330034311801f0eba3954b0c951301ad0036016808d00260c6400c802d010e003403280e1076603bc00794a103de580403e80070982032c5b98037080a47a48f5402d810e004c35287450032188c18c802d1892048c02184df1226495c06e81550b1634f46788101260100b60218013063203bc35284df028a246446280b3314a063c091814c8033004c03280e106a60064088827f005e021ca5080b90b9213042cc802d1fc6133402884ff145202fe8088f970be23e6205cc01301ee09fc0f784510e4226cc0a0402f805e02360318e0480e303a42e4402f8026188c18c8087189201c401780b30226067a038c0b91891006600c808d032e00a43118070817300d4057c0b3010d0236009806502de02ba00cc0b90632019c3118013010e023409180188173004c03280e10c4602e40b1808d0026048c05c80870c46006600c8319115e500448992571232231405f8fbb00b64bf463240bf98ba3c543aa80b2811b0064038c319115e021ca008919118a31247dd80be80db625c00f405d87d23332002c013000901660e381cb06950106014800300b606ec97e8bcd06a22f4a018c003179d00a606e80198892000c5ec801f08160fa417c8c710ea61cfc1629553074a01c2006c013003e000c07780dd00420034018804100521d7cc508927124a212493694e124de01746c4801b274e023400c816101da097402c405d8026007c077800d006200a4c508927109249bc11c88c505ee0e6cc5286230186161c28997fb028e0392014c01f1a8e27744ed8cf30ea653ac39f806d07d20be42bf95532c22249400c8263107e217493695e50051010600f85a7001e07bc03e858500a6010402e80c280a7007c624823b1ae9010600982f7003e1d7c2d4879f001a048c02080c30b9e295497e400380a6000c62b407b8026007c35e86b91bca048c7264061822e003a02ac1ef032500ce00f80c310461e7a001c00f00a6000ca3280f300f600cc2db81b9120214a404a8c2c8067004c03281ef029e16dc0dc8901306a58540a9848301560792001c013001e07bc029840700f616dc2dd81b9010e2404c1a8033060e5cec3b88153098e14a439585350af602546168055090602ac0c98061031206dc0cc81b100060d3c10785a1003e22e43e38fe912564bf46e140ab8026054c0678107004a03541234095803e208cb0787531c5101ee0298087187a014c00f803506c26142029c00f0026) (q (ReplayFast.packedGroup 5 0x2c0088863002e000c002800101f2100c61581b517c1005e0068bc8802b016c009800d0016048c02186a50f26244c92b92fd17a6004c005812300ca038402186a50f26244c92b800f03de00240018005000205d42c581b70392072c06690df00aa3aac5f58629062602aa008c01300861a943c9891324ae016c97e801102463142008c0430095002e0078087001a005400c88d11866002400580170062004200bc00d1c2e244c92b86a5032a00d400b8bd7195e00bc0d440178026385c48992571232010c0ca81350006000420181a3004e06a400d8ddb06d2005c6f0401b8b5602dc6b84019802a30cc04380131caa38cc0398194802b00540148087003e002401a800f003201a4c28801100550066006800f002a00a40438149003e33047028e29000a169c6b6840b29d6249497993ea802b003c0068043002a00641818001010e2eb402394cd1232226c51d88c5123622142968743001207bc008818d0392072c00d85c90b0a5c242a280239f2e24ccb25401b802600345d684c70d4a1d0c28385b5025613546c2805700fa09640ad845508b6043c02294e9010659144c880e72e3a04d40bb4019810e003c97c80150192010ca66891324ae0024624800b0032000400d8403002206d401e40118026004200dc00d17990066006800b000632b4020804e802b021c00680130086002400a80c925f232dc6e8800f0006004200ac00d0026539448988b3098e034c0568003002a003c0c0801183de01940ba80cd0b3500260048c3d003216640318009802600642cc858500220214045801b19ba000c2018027001200d401684570c46008a016c0090032166462480c918a9002600d801119ba006418381550026100c01386a7030a141409a817f0b32161401c8919118a00b4311800913ea243c03b81270eaa05640b9402d8026000c042808b004716d4044803e803700340098043003216642c28bd7115e006c04c819502d603040698757299a2464489936f118a22cc311877b28d2046c063401b810e00345eb80430022497c4899257003600b40208bce8037004c00681f500220d4c00c817902fe16d45eb80430ea616149b786230092060c0b686a5115e166404f800b014a019c017816717910066009800d03ea00645eb801b0086008c2e48065010e497c4899257005a0034009801917ae006c02181f50046021c92f891b110a17240328507115e00440ca813327f65d440b584550ee2052c060865f21520562017c00d0b521af42618c92805b00345e780d91791008e006801917ae006c021808724be244c92b80110132016c5e792fd01b206745e98bc906a22f3200dc029001a) (ReplayFast.packedGroup 4 0x260004005800f00ca002400a40018026002c00781ef000200a407f80030b92165c00480e1019600dc86f8391010e3e5c03380110146004c0f780290b92165c00480e1019601a40918585010e007c002801103424f2439e80b12729000e00680130016003c0f78001005217242cb8585010e007c2a58009000630cc6668e5500f6379402d80050e7a04149ca80211af20e543b88153060e02dc1c78059012e10245da80bf04de45ec0714003801a003c00580010052007c0018cc11bae001409285a90186025480680de8007002c0078001000601b4616801f0b5260dc3e3892b021a1e92001c0130002003c003806900650006007800b0012000c0008013002b04ac2da801303de01f43b8815302b6197a000c017001e000400e81ef010e06440ca80f50396005200bc0010151005600685c90b0a010c03589191136011c29685430a8a115401140038026003c000801d000600140ca800b0322010c0f7808700d6246444d800901c201940ba85850b2e437c0658391006e004405180470a5a0cfa008c01300ca07bc0ba8597000a00240db81c900aa033c068802502860242001c00d02a20006043801500021d0c39c88d125ea3752000c01500861a943c98913001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37725 : (runProg 6 (evenMask 217) (s37725,get4 s37725 0) p37725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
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
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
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
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h64 h78 h87 h96 h106 h110 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37725 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3425,(R Z6678 u111 111),(R u1 Z4 1)⟩,⟨(R u1 Z825 1),Z4520,(R Z7717 u64 64),(R u1 Z825 1)⟩,⟨(R u78 Z1534 78),(R (R Z5230 u23 23) u87 87),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2611,(R Z5757 u106 106),Z2611,Z2611⟩⟩,⟨⟨(R u68 Z166 68),Z3651,(R Z6989 u111 111),(R u68 Z166 68)⟩,⟨(R u68 Z1016 68),(R Z4917 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1791,(R Z5319 u109 109),Z1791,Z1791⟩,⟨(R u117 Z2741 117),Z5954,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3841,(R Z7264 u64 64),(R u68 Z377 68)⟩,⟨(R u57 Z1251 57),(R Z5003 u15 15),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2027 u111 111),(R Z5449 u102 102),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2914 57),Z6226,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4217 u23 23) u87 87),(R Z7511 u64 64),(R u68 Z589 68)⟩,⟨Z1381,(R Z5099 u124 124),Z1381,Z1381⟩,⟨(R Z2240 u111 111),Z5576,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6472,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3495,Z6787,(R u65 Z22 65)⟩,⟨Z895,(R Z4587 u106 106),(R Z7781 u64 64),Z895⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z5259 u23 23) u87 87),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2665,(R Z5782 u106 106),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z202 65),Z3715,(R Z7030 u64 64),(R u65 Z202 65)⟩,⟨Z1087,(R (R (R (R Z4935 u15 15) u23 23) u87 87) u126 126),Z1087,Z1087⟩,⟨(R u4 Z1828 4),(R (R Z5353 u102 102) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2759 53),Z6006,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3880,Z7338,(R u65 Z428 65)⟩,⟨Z1299,(R (R Z5021 u15 15) u109 109),Z1299,Z1299⟩,⟨Z2066,(R (R Z5471 u106 106) u126 126),Z2066,Z2066⟩,⟨(R u121 Z2935 121),Z6298,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z637,(R (R (R Z4242 u23 23) u87 87) u124 124),(R Z7626 u64 64),Z637⟩,⟨(R u32 Z1401 32),(R Z5137 u102 102),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2320 u46 46),(R (R (R Z5669 u102 102) u106 106) u124 124),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3233 u64 64),Z6510,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3566,Z6857,(R u4 (R u1 Z39 1) 4)⟩,⟨Z941,(R (R Z4644 u109 109) u126 126),(R Z7826 u64 64),Z941⟩,⟨Z1659,(R (R (R Z5277 u23 23) u87 87) u109 109),Z1659,Z1659⟩,⟨Z2684,(R Z5812 u126 126),Z2684,Z2684⟩⟩,⟨⟨(R u78 Z262 78),Z3753,Z7113,(R u78 Z262 78)⟩,⟨Z1118,(R Z4955 u15 15),Z1118,Z1118⟩,⟨(R u68 Z1864 68),(R (R Z5380 u106 106) u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2834 117),Z6074,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4084 u15 15) u106 106),Z7426,(R Z515 u15 15)⟩,⟨Z1330,(R Z5046 u15 15),Z1330,Z1330⟩,⟨Z2152,Z5502,Z2152,Z2152⟩,⟨(R u57 Z2951 57),Z6354,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4278,Z7654,(R u110 (R u78 Z693 78) 110)⟩,⟨Z1450,(R Z5192 u126 126),Z1450,Z1450⟩,⟨(R u112 Z2497 112),(R (R Z5699 u102 102) u124 124),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3323,(R Z6557 u111 111),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3616,Z6959,(R u4 Z147 4)⟩,⟨(R u4 Z980 4),(R Z4725 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1734,(R (R Z5302 u23 23) u87 87),Z1734,Z1734⟩,⟨(R u53 Z2723 53),(R Z5858 u126 126),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3795,(R Z7226 u64 64),(R u4 Z339 4)⟩,⟨(R u32 Z1200 32),(R Z4974 u15 15),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1982,Z5411,Z1982,Z1982⟩,⟨Z2895,Z6142,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z551 4),Z4187,(R Z7452 u64 64),(R u4 Z551 4)⟩,⟨Z1352,(R (R (R Z5063 u23 23) u87 87) u106 106),Z1352,Z1352⟩,⟨Z2207,(R Z5539 u124 124),Z2207,Z2207⟩,⟨(R u57 Z3013 57),Z6422,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z754 u111 111),Z4366,(R Z7681 u64 64),(R Z754 u111 111)⟩,⟨Z1497,(R (R Z5211 u23 23) u87 87),Z1497,Z1497⟩,⟨Z2573,(R Z5726 u109 109),Z2573,Z2573⟩,⟨Z3378,Z6610,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3443,(R Z6702 u111 111),(R u1 Z8 1)⟩,⟨(R u65 Z849 65),Z4551,(R Z7726 u64 64),(R u65 Z849 65)⟩,⟨(R u32 Z1554 32),(R (R Z5234 u23 23) u87 87),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2634,(R (R Z5763 u106 106) u109 109),Z2634,Z2634⟩⟩,⟨⟨(R u68 Z170 68),Z3683,Z7009,(R u68 Z170 68)⟩,⟨(R u53 Z1041 53),(R (R (R Z4921 u15 15) u23 23) u87 87),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1802,Z5326,Z1802,Z1802⟩,⟨(R u117 Z2745 117),Z5970,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z387,Z3860,(R Z7280 u111 111),Z387⟩,⟨(R u121 Z1268 121),(R Z5008 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2033,(R Z5454 u106 106),Z2033,Z2033⟩,⟨(R u57 Z2920 57),Z6242,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z599,(R (R (R Z4221 u23 23) u87 87) u109 109),Z7570,Z599⟩,⟨Z1388,Z5104,Z1388,Z1388⟩,⟨Z2250,(R (R Z5584 u124 124) u126 126),Z2250,Z2250⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6489 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3501,Z6819,(R u65 Z26 65)⟩,⟨Z903,Z4599,(R Z7796 u64 64),Z903⟩,⟨(R u32 Z1611 32),(R (R Z5264 u23 23) u87 87),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2669,(R (R (R Z5786 u106 106) u124 124) u126 126),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z212 65),Z3726,Z7038,(R u65 Z212 65)⟩,⟨Z1098,(R (R Z4940 u15 15) u102 102),Z1098,Z1098⟩,⟨(R u4 Z1836 4),(R (R Z5361 u102 102) u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2763 53),(R Z6026 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z450,Z3884,(R Z7350 u111 111),Z450⟩,⟨Z1310,(R (R Z5026 u15 15) u124 124),Z1310,Z1310⟩,⟨Z2083,(R Z5478 u124 124),Z2083,Z2083⟩,⟨(R u121 Z2939 121),Z6309,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z681 78),(R (R (R Z4246 u23 23) u87 87) u126 126),Z7637,(R u78 Z681 78)⟩,⟨(R u32 Z1413 32),(R (R Z5154 u106 106) u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2415,(R Z5675 u102 102),Z2415,Z2415⟩,⟨Z3244,(R Z6530 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3575,(R Z6883 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z947,Z4674,(R Z7834 u111 111),Z947⟩,⟨(R u65 Z1692 65),(R (R (R Z5282 u23 23) u87 87) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2698,(R Z5823 u109 109),Z2698,Z2698⟩⟩,⟨⟨(R Z303 u15 15),Z3763,(R Z7127 u64 64),(R Z303 u15 15)⟩,⟨Z1123,(R Z4960 u15 15),Z1123,Z1123⟩,⟨(R u53 Z1885 53),Z5389,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2846 117),Z6094,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z526,(R Z4108 u15 15),(R Z7431 u111 111),Z526⟩,⟨Z1336,(R Z5050 u15 15),Z1336,Z1336⟩,⟨(R Z2162 u46 46),(R Z5507 u124 124),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2955 57),Z6366,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z4303 u124 124),Z7661,(R u110 (R u78 Z697 78) 110)⟩,⟨Z1461,(R (R Z5197 u23 23) u87 87),Z1461,Z1461⟩,⟨(R u112 (R Z2505 u111 111) 112),(R (R Z5703 u102 102) u126 126),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3339,(R Z6566 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3629,(R Z6970 u64 64),(R u4 Z153 4)⟩,⟨(R u4 Z987 4),(R Z4729 u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1741,(R (R Z5306 u23 23) u87 87),Z1741,Z1741⟩,⟨(R u53 Z2727 53),(R Z5862 u126 126),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3803,Z7231,(R u4 Z346 4)⟩,⟨Z1224,(R Z4978 u15 15),Z1224,Z1224⟩,⟨Z1995,(R Z5417 u126 126),Z1995,Z1995⟩,⟨Z2899,Z6162,Z2899,Z2899⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4194 u23 23) u87 87),(R Z7467 u64 64),(R u4 Z560 4)⟩,⟨Z1364,(R (R Z5068 u23 23) u87 87),Z1364,Z1364⟩,⟨Z2213,(R (R Z5543 u106 106) u109 109),Z2213,Z2213⟩,⟨(R u121 Z3037 121),Z6442,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4380,Z7689,(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u32 Z1501 32),(R (R Z5216 u23 23) u87 87),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2581,Z5738,Z2581,Z2581⟩,⟨Z3385,(R Z6628 u64 64),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3470,Z6716,(R u1 Z12 1)⟩,⟨Z873,(R Z4556 u106 106),(R Z7747 u64 64),Z873⟩,⟨Z1591,(R (R (R (R Z5250 u23 23) u87 87) u102 102) u109 109),Z1591,Z1591⟩,⟨Z2647,(R Z5774 u106 106),Z2647,Z2647⟩⟩,⟨⟨(R u68 Z174 68),Z3691,Z7016,(R u68 Z174 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z4926 u15 15) u23 23) u87 87),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1814,Z5331,Z1814,Z1814⟩,⟨(R u117 Z2751 117),Z5984,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3868,(R (R Z7291 u64 64) u111 111),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R (R Z5012 u15 15) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2046,Z5459,Z2046,Z2046⟩,⟨(R u57 Z2927 57),Z6253,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4230 u23 23) u87 87),Z7586,(R (R Z621 u14 14) u15 15)⟩,⟨Z1392,Z5114,Z1392,Z1392⟩,⟨(R Z2264 u48 48),(R Z5657 u102 102),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6493,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,Z6823,(R u65 Z30 65)⟩,⟨Z913,(R Z4612 u124 124),(R Z7805 u111 111),Z913⟩,⟨(R u32 Z1618 32),(R (R (R Z5268 u23 23) u87 87) u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2674,(R (R Z5793 u109 109) u124 124),Z2674,Z2674⟩⟩,⟨⟨Z225,Z3732,Z7071,Z225⟩,⟨Z1105,(R (R Z4944 u15 15) u109 109),Z1105,Z1105⟩,⟨(R u68 Z1851 68),(R Z5370 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2806,Z6042,Z2806,Z2806⟩⟩,⟨⟨Z464,(R (R (R Z4053 u15 15) u23 23) u87 87),(R Z7391 u64 64),Z464⟩,⟨Z1317,(R (R Z5031 u15 15) u109 109),Z1317,Z1317⟩,⟨(R u57 Z2095 57),(R (R Z5485 u109 109) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2943 121),Z6322,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z4251 u23 23) u87 87),(R Z7642 u64 64),(R u110 (R u78 Z685 78) 110)⟩,⟨(R Z1441 u96 96),(R Z5167 u109 109),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2424 u15 15) u48 48),(R Z5679 u102 102),(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,⟨(R Z3260 u111 111),Z6537,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3591,(R Z6914 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z966 u87 87),Z4690,(R (R Z7847 u64 64) u111 111),(R Z966 u87 87)⟩,⟨(R u65 Z1703 65),(R (R (R Z5287 u23 23) u87 87) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2713 u124 124),(R (R Z5833 u109 109) u126 126),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z322,Z3780,(R (R Z7171 u64 64) u111 111),Z322⟩,⟨Z1127,(R (R Z4964 u15 15) u126 126),Z1127,Z1127⟩,⟨Z1928,Z5403,Z1928,Z1928⟩,⟨(R Z2880 u64 64),Z6114,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z535,(R Z4119 u15 15),Z7435,Z535⟩,⟨Z1340,(R (R (R Z5054 u15 15) u124 124) u126 126),Z1340,Z1340⟩,⟨Z2193,(R Z5523 u102 102),Z2193,Z2193⟩,⟨Z2999,(R Z6390 u111 111),Z2999,Z2999⟩⟩,⟨⟨Z736,Z4309,Z7667,Z736⟩,⟨Z1471,(R (R Z5202 u23 23) u87 87),Z1471,Z1471⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5708 u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3353,Z6578,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3637,Z6975,(R u4 Z157 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z4904 u15 15) u23 23) u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R (R (R Z5310 u23 23) u87 87) u124 124) u126 126),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u53 Z2732 53),(R Z5867 u124 124),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3827,(R Z7237 u64 64),(R u4 Z353 4)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R (R Z4994 u15 15) u102 102) u109 109),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2007,(R Z5428 u124 124),Z2007,Z2007⟩,⟨Z2904,Z6182,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4200 u23 23) u87 87),(R Z7478 u64 64),(R u4 Z566 4)⟩,⟨Z1370,(R (R Z5072 u23 23) u87 87),Z1370,Z1370⟩,⟨Z2224,(R Z5551 u109 109),Z2224,Z2224⟩,⟨(R u121 Z3041 121),Z6453,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u112 Z791 112),Z4420,(R Z7696 u64 64),(R u112 Z791 112)⟩,⟨Z1507,(R (R (R Z5220 u23 23) u87 87) u126 126),Z1507,Z1507⟩,⟨Z2600,Z5746,Z2600,Z2600⟩,⟨Z3412,Z6646,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,Z6752,(R u1 Z16 1)⟩,⟨Z882,(R (R Z4577 u106 106) u124 124),(R Z7758 u64 64),Z882⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R (R (R Z5255 u23 23) u87 87) u102 102) u124 124),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2659,(R Z5778 u106 106),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z181 1),Z3708,(R Z7024 u111 111),(R u1 Z181 1)⟩,⟨(R Z1070 u87 87),(R (R (R Z4931 u15 15) u23 23) u87 87),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1818,(R Z5337 u124 124),Z1818,Z1818⟩,⟨(R u53 Z2755 53),Z5990,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3876,Z7334,(R u65 Z421 65)⟩,⟨Z1288,(R (R Z5017 u15 15) u106 106),Z1288,Z1288⟩,⟨(R u112 Z2061 112),Z5463,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2931 121),Z6270,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4236 u23 23) u87 87),(R Z7604 u64 64),(R u78 Z627 78)⟩,⟨Z1396,(R Z5132 u102 102),Z1396,Z1396⟩,⟨(R u112 Z2275 112),(R (R Z5661 u102 102) u126 126),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3211,Z6502,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3548,Z6829,(R u65 Z34 65)⟩,⟨Z917,(R Z4636 u109 109),(R Z7820 u111 111),Z917⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R (R Z5273 u23 23) u87 87) u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2679,(R Z5805 u126 126),Z2679,Z2679⟩⟩,⟨⟨(R Z250 u14 14),Z3738,Z7108,(R Z250 u14 14)⟩,⟨Z1114,(R (R Z4950 u15 15) u126 126),Z1114,Z1114⟩,⟨(R u68 Z1859 68),(R (R Z5374 u106 106) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2817 53),Z6058,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4058 u15 15),(R Z7422 u64 64),(R u78 Z478 78)⟩,⟨Z1326,(R (R Z5035 u15 15) u109 109),Z1326,Z1326⟩,⟨(R (R Z2131 u106 106) u109 109),Z5498,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2947 57),Z6342,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4260,Z7647,(R u78 Z689 78)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5182,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u112 (R u110 Z2493 110) 112),(R Z5693 u102 102),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u126 126),Z6545,(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R (R Z3312 u96 96) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3596,Z6940,(R u68 (R u65 Z118 65) 68)⟩,⟨Z970,Z4707,Z970,Z970⟩,⟨Z1720,(R (R (R Z5291 u23 23) u87 87) u109 109),Z1720,Z1720⟩,⟨(R Z2717 u124 124),(R (R Z5837 u109 109) u126 126),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z332 u87 87),Z3787,Z7197,(R Z332 u87 87)⟩,⟨Z1195,(R (R Z4969 u15 15) u106 106),Z1195,Z1195⟩,⟨(R Z1949 u46 46),Z5407,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2885 u64 64),Z6129,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z543,Z4126,(R Z7443 u64 64),Z543⟩,⟨Z1346,(R (R Z5058 u23 23) u87 87),Z1346,Z1346⟩,⟨Z2198,(R Z5531 u102 102),Z2198,Z2198⟩,⟨(R u57 Z3003 57),Z6406,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z743,(R Z4340 u109 109),Z7673,Z743⟩,⟨Z1478,(R (R (R Z5206 u23 23) u87 87) u126 126),Z1478,Z1478⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5716 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3372,(R Z6597 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3644,(R Z6981 u64 64),(R u68 Z162 68)⟩,⟨(R u68 Z1010 68),(R (R Z4911 u15 15) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1787,(R Z5315 u102 102),Z1787,Z1787⟩,⟨(R u117 Z2737 117),(R (R Z5872 u124 124) u126 126),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3833,(R Z7245 u111 111),(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z4999 u15 15) u102 102) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2016,(R (R Z5444 u102 102) u106 106),Z2016,Z2016⟩,⟨Z2908,Z6206,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4211 u23 23) u87 87),Z7490,(R u68 Z581 68)⟩,⟨Z1375,(R Z5086 u126 126),Z1375,Z1375⟩,⟨(R Z2236 u111 111),(R (R Z5564 u109 109) u126 126),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3074 u64 64),Z6458,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z811,(R Z4509 u102 102),(R Z7711 u64 64),Z811⟩,⟨(R u32 Z1515 32),(R (R (R Z5225 u23 23) u87 87) u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2607,(R Z5752 u126 126),Z2607,Z2607⟩,⟨Z3418,Z6666,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,Z6682,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z4524 u109 109),(R Z7720 u111 111),(R u65 Z840 65)⟩,⟨(R u78 Z1543 78),(R (R Z5231 u23 23) u87 87),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2613,(R (R Z5758 u106 106) u124 124),Z2613,Z2613⟩⟩,⟨⟨(R u68 Z167 68),Z3671,(R Z6991 u64 64),(R u68 Z167 68)⟩,⟨Z1023,(R (R Z4918 u15 15) u124 124),Z1023,Z1023⟩,⟨Z1796,Z5322,Z1796,Z1796⟩,⟨(R u117 Z2742 117),Z5958,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3854,(R Z7271 u64 64),(R u68 Z378 68)⟩,⟨(R u57 Z1253 57),(R (R Z5004 u15 15) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2028 u111 111),(R (R Z5451 u102 102) u124 124),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2916 57),(R Z6232 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4218 u23 23) u87 87),(R Z7521 u64 64),(R u68 Z590 68)⟩,⟨Z1384,(R Z5100 u126 126),Z1384,Z1384⟩,⟨(R Z2241 u111 111),(R Z5579 u126 126),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6474,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3496,(R Z6792 u64 64),(R u65 Z23 65)⟩,⟨Z897,(R Z4588 u106 106),(R Z7786 u64 64),Z897⟩,⟨(R u32 Z1607 32),(R (R (R Z5260 u23 23) u87 87) u109 109),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2666,(R (R Z5783 u106 106) u124 124),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z206 65),Z3716,(R Z7034 u111 111),(R u65 Z206 65)⟩,⟨Z1088,(R (R (R Z4936 u15 15) u23 23) u87 87),Z1088,Z1088⟩,⟨(R u4 Z1831 4),(R (R Z5355 u102 102) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2760 53),Z6010,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3881,(R Z7340 u111 111),(R u65 Z431 65)⟩,⟨Z1300,(R Z5023 u15 15),Z1300,Z1300⟩,⟨(R u112 Z2073 112),(R Z5472 u106 106),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2936 121),Z6302,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z639,(R (R (R Z4243 u23 23) u87 87) u124 124),Z7633,Z639⟩,⟨Z1403,(R Z5145 u124 124),Z1403,Z1403⟩,⟨Z2321,(R (R (R Z5670 u102 102) u106 106) u126 126),Z2321,Z2321⟩,⟨(R Z3234 u64 64),Z6514,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3568,Z6858,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z942 u23 23),(R Z4645 u109 109),(R Z7830 u111 111),(R Z942 u23 23)⟩,⟨(R u1 Z1663 1),(R (R Z5279 u23 23) u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2689,(R (R Z5814 u124 124) u126 126),Z2689,Z2689⟩⟩,⟨⟨(R u78 Z268 78),Z3754,(R Z7115 u111 111),(R u78 Z268 78)⟩,⟨Z1119,(R (R Z4956 u15 15) u106 106),Z1119,Z1119⟩,⟨Z1871,(R Z5381 u106 106),Z1871,Z1871⟩,⟨(R u117 Z2835 117),Z6078,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z517,(R Z4087 u15 15),Z7427,Z517⟩,⟨Z1331,(R Z5047 u15 15),Z1331,Z1331⟩,⟨(R Z2157 u46 46),(R Z5504 u126 126),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2952 57),Z6358,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z4290,Z7655,(R u110 (R u78 Z694 78) 110)⟩,⟨Z1453,(R (R Z5193 u23 23) u87 87),Z1453,Z1453⟩,⟨(R u112 Z2498 112),(R (R Z5700 u102 102) u126 126),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3327,Z6561,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3619,Z6964,(R u4 Z148 4)⟩,⟨(R u4 Z982 4),(R Z4726 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1735,(R (R Z5303 u23 23) u87 87),Z1735,Z1735⟩,⟨(R u53 Z2724 53),Z5859,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3799,Z7227,(R u4 Z340 4)⟩,⟨(R u32 Z1202 32),(R Z4975 u15 15),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1984,(R Z5412 u124 124),Z1984,Z1984⟩,⟨Z2896,Z6146,Z2896,Z2896⟩⟩,⟨⟨(R u4 Z554 4),Z4188,Z7455,(R u4 Z554 4)⟩,⟨Z1358,(R (R Z5064 u23 23) u87 87),Z1358,Z1358⟩,⟨Z2208,(R Z5540 u126 126),Z2208,Z2208⟩,⟨(R u57 Z3014 57),Z6426,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z755 u111 111),Z4367,(R (R Z7686 u64 64) u111 111),(R Z755 u111 111)⟩,⟨Z1498,(R (R (R Z5212 u23 23) u87 87) u106 106),Z1498,Z1498⟩,⟨Z2575,(R (R Z5729 u109 109) u124 124),Z2575,Z2575⟩,⟨Z3380,(R Z6618 u111 111),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3445,(R (R Z6706 u64 64) u111 111),(R u1 Z9 1)⟩,⟨(R u65 Z851 65),Z4552,(R (R Z7731 u64 64) u111 111),(R u65 Z851 65)⟩,⟨(R u32 Z1557 32),(R (R (R Z5247 u23 23) u87 87) u102 102),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2635,(R (R (R Z5765 u106 106) u109 109) u124 124),Z2635,Z2635⟩⟩,⟨⟨(R u68 Z171 68),Z3684,Z7010,(R u68 Z171 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z4922 u15 15) u23 23) u87 87),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1803,(R Z5328 u102 102),Z1803,Z1803⟩,⟨(R u117 Z2747 117),Z5974,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3861,(R Z7282 u64 64),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R (R Z5009 u15 15) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2034,Z5455,Z2034,Z2034⟩,⟨(R u57 Z2921 57),Z6246,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z618,(R (R (R Z4222 u23 23) u87 87) u109 109),Z7571,Z618⟩,⟨Z1389,(R Z5105 u106 106),Z1389,Z1389⟩,⟨Z2252,(R Z5585 u124 124),Z2252,Z2252⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6490 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3503,Z6820,(R u65 Z27 65)⟩,⟨Z905,Z4600,Z7797,Z905⟩,⟨(R u32 Z1612 32),(R (R (R Z5265 u23 23) u87 87) u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2671,(R (R Z5787 u106 106) u124 124),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z213 65),Z3727,Z7042,(R u65 Z213 65)⟩,⟨Z1100,(R Z4941 u15 15),Z1100,Z1100⟩,⟨(R u4 Z1837 4),(R Z5362 u102 102),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2780 117),(R Z6028 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z456,Z3885,(R Z7352 u64 64),Z456⟩,⟨Z1311,(R (R Z5027 u15 15) u126 126),Z1311,Z1311⟩,⟨(R u57 Z2086 57),(R Z5479 u126 126),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2940 121),Z6310,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R (R Z4247 u23 23) u87 87) u126 126),Z7638,(R u110 (R u78 Z682 78) 110)⟩,⟨Z1418,(R (R Z5155 u106 106) u126 126),Z1418,Z1418⟩,⟨Z2418,(R Z5676 u102 102),Z2418,Z2418⟩,⟨Z3246,(R Z6531 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3581,(R Z6900 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z952,Z4676,(R Z7840 u111 111),Z952⟩,⟨(R u65 Z1694 65),(R (R (R Z5283 u23 23) u87 87) u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2699,(R (R Z5826 u109 109) u126 126),Z2699,Z2699⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3775,(R Z7136 u64 64),(R (R Z306 u15 15) u23 23)⟩,⟨Z1124,(R Z4961 u15 15),Z1124,Z1124⟩,⟨(R u117 Z1909 117),(R (R Z5394 u109 109) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2859,(R Z6098 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z529,(R (R Z4112 u15 15) u124 124),Z7432,Z529⟩,⟨Z1337,(R (R Z5051 u15 15) u124 124),Z1337,Z1337⟩,⟨Z2189,(R Z5508 u126 126),Z2189,Z2189⟩,⟨(R u57 Z2956 57),Z6370,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4305 u126 126),Z7662,(R u110 (R u78 Z698 78) 110)⟩,⟨Z1464,(R (R (R Z5198 u23 23) u87 87) u106 106),Z1464,Z1464⟩,⟨Z2507,(R Z5704 u102 102),Z2507,Z2507⟩,⟨Z3341,(R Z6567 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3632,Z6972,(R u4 Z154 4)⟩,⟨(R u4 Z989 4),(R Z4730 u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z5307 u23 23) u87 87) u124 124),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u53 Z2728 53),(R Z5864 u126 126),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3806,Z7232,(R u4 Z347 4)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z4991 u15 15) u102 102),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z1998,Z5420,Z1998,Z1998⟩,⟨Z2900,(R Z6166 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4195 u23 23) u87 87),Z7468,(R u4 Z561 4)⟩,⟨Z1366,(R (R Z5069 u23 23) u87 87),Z1366,Z1366⟩,⟨Z2217,(R (R Z5548 u106 106) u124 124),Z2217,Z2217⟩,⟨(R u121 Z3038 121),(R Z6446 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z785 78),(R Z4392 u109 109),Z7691,(R u78 Z785 78)⟩,⟨(R u32 Z1502 32),(R (R Z5217 u23 23) u87 87),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2582,Z5742,Z2582,Z2582⟩,⟨Z3386,Z6630,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3471,Z6725,(R u1 Z13 1)⟩,⟨Z875,(R (R Z4560 u106 106) u109 109),(R Z7753 u64 64),Z875⟩,⟨Z1592,(R (R (R Z5252 u23 23) u87 87) u102 102),Z1592,Z1592⟩,⟨Z2648,(R Z5775 u106 106),Z2648,Z2648⟩⟩,⟨⟨Z175,Z3692,Z7017,Z175⟩,⟨(R u117 Z1059 117),(R (R (R (R Z4927 u15 15) u23 23) u87 87) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1815,(R Z5332 u109 109),Z1815,Z1815⟩,⟨(R u117 Z2752 117),Z5985,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3873,Z7295,(R u1 Z404 1)⟩,⟨(R u121 Z1277 121),(R (R (R Z5013 u15 15) u106 106) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2052 u48 48),Z5460,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2928 57),Z6254,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4233 u23 23) u87 87),(R Z7587 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨Z1393,(R Z5127 u102 102),Z1393,Z1393⟩,⟨(R Z2267 u48 48),(R Z5658 u102 102),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6494,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3527,Z6824,(R u65 Z31 65)⟩,⟨Z914,(R Z4616 u126 126),Z7806,Z914⟩,⟨(R u32 Z1620 32),(R (R (R (R Z5269 u23 23) u87 87) u106 106) u109 109),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2675,(R (R Z5794 u109 109) u126 126),Z2675,Z2675⟩⟩,⟨⟨Z228,Z3733,Z7077,Z228⟩,⟨Z1108,(R Z4947 u15 15),Z1108,Z1108⟩,⟨(R u68 Z1853 68),(R Z5371 u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2807 53),Z6046,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z466 u14 14),(R (R (R Z4054 u15 15) u23 23) u87 87),(R (R Z7396 u64 64) u111 111),(R Z466 u14 14)⟩,⟨Z1319,(R (R Z5032 u15 15) u109 109),Z1319,Z1319⟩,⟨(R u57 Z2102 57),(R (R Z5486 u109 109) u126 126),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2944 121),Z6326,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4252 u23 23) u87 87),Z7643,(R u78 Z686 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5169 u109 109) u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R (R Z2426 u15 15) u48 48),(R (R Z5681 u102 102) u109 109),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨(R Z3261 u111 111),Z6538,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3593,(R Z6916 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z967,Z4692,(R (R Z7852 u64 64) u111 111),Z967⟩,⟨Z1706,(R (R (R Z5288 u23 23) u87 87) u109 109),Z1706,Z1706⟩,⟨(R Z2714 u124 124),(R Z5834 u109 109),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R Z328 u87 87),Z3782,(R Z7172 u64 64),(R Z328 u87 87)⟩,⟨Z1128,(R Z4965 u15 15),Z1128,Z1128⟩,⟨Z1937,Z5404,Z1937,Z1937⟩,⟨(R Z2881 u64 64),Z6118,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z538,(R Z4120 u15 15),Z7438,Z538⟩,⟨Z1341,(R (R Z5055 u15 15) u124 124),Z1341,Z1341⟩,⟨Z2194,(R Z5526 u102 102),Z2194,Z2194⟩,⟨(R u57 Z3000 57),Z6394,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z737,Z4310,Z7668,Z737⟩,⟨Z1472,(R (R Z5203 u23 23) u87 87),Z1472,Z1472⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5712 u106 106),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3355,Z6582,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3639,Z6976,(R u4 Z158 4)⟩,⟨(R u68 Z1004 68),(R Z4905 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1765,(R (R (R Z5311 u23 23) u87 87) u124 124),Z1765,Z1765⟩,⟨(R u53 Z2734 53),(R Z5868 u126 126),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3828,Z7241,(R u68 Z361 68)⟩,⟨(R Z1234 u96 96),(R (R Z4996 u15 15) u102 102),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2009,(R Z5429 u126 126),Z2009,Z2009⟩,⟨Z2905,Z6193,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4206 u23 23) u87 87) u102 102),(R Z7482 u64 64),(R u68 Z574 68)⟩,⟨Z1372,Z5074,Z1372,Z1372⟩,⟨Z2225,(R Z5556 u124 124),Z2225,Z2225⟩,⟨Z3060,Z6454,Z3060,Z3060⟩⟩,⟨⟨(R u112 Z793 112),(R Z4480 u102 102),Z7699,(R u112 Z793 112)⟩,⟨Z1509,(R (R Z5221 u23 23) u87 87),Z1509,Z1509⟩,⟨Z2601,(R Z5748 u126 126),Z2601,Z2601⟩,⟨Z3413,(R Z6650 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R Z6763 u64 64),(R u1 Z18 1)⟩,⟨Z885,(R (R Z4579 u106 106) u124 124),(R Z7762 u64 64),Z885⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R (R (R Z5256 u23 23) u87 87) u102 102) u126 126),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2660,(R Z5779 u106 106),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z186 1),Z3710,Z7025,(R u1 Z186 1)⟩,⟨Z1076,(R (R (R Z4932 u15 15) u23 23) u87 87),Z1076,Z1076⟩,⟨(R u4 Z1822 4),(R Z5338 u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2756 53),Z5994,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3877,Z7335,(R u65 Z422 65)⟩,⟨Z1291,(R (R (R Z5018 u15 15) u106 106) u124 124),Z1291,Z1291⟩,⟨Z2062,(R Z5464 u106 106),Z2062,Z2062⟩,⟨(R u121 Z2932 121),(R Z6282 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4238 u23 23) u87 87),Z7612,(R u78 Z628 78)⟩,⟨Z1398,(R Z5133 u102 102),Z1398,Z1398⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z5663 u102 102) u106 106),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3230,Z6505,Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3550,Z6831,(R u4 (R u1 Z36 1) 4)⟩,⟨Z926,(R (R Z4637 u109 109) u124 124),Z7821,Z926⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R (R (R Z5274 u23 23) u87 87) u106 106) u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2680,Z5806,Z2680,Z2680⟩⟩,⟨⟨Z251,Z3739,Z7109,Z251⟩,⟨Z1115,(R Z4951 u15 15),Z1115,Z1115⟩,⟨(R u68 Z1860 68),(R Z5377 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2818 53),Z6061,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4063 u15 15),Z7423,(R Z490 u106 106)⟩,⟨Z1327,(R Z5042 u15 15),Z1327,Z1327⟩,⟨Z2140,Z5499,Z2140,Z2140⟩,⟨(R u57 Z2948 57),(R Z6345 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4266 u102 102),(R Z7649 u111 111),(R u78 Z690 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5185 u126 126),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 (R u110 Z2494 110) 112),(R Z5694 u102 102),(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,⟨Z3317,Z6546,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3613,(R Z6943 u111 111),(R u4 Z144 4)⟩,⟨(R u4 Z973 4),Z4708,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1723,(R (R Z5298 u23 23) u87 87),Z1723,Z1723⟩,⟨(R Z2718 u124 124),(R Z5854 u124 124),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R Z333 u87 87),Z3789,(R Z7201 u64 64),(R Z333 u87 87)⟩,⟨(R u32 Z1196 32),(R Z4970 u15 15),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z1950 u46 46),Z5408,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2890,Z6130,Z2890,Z2890⟩⟩,⟨⟨Z544,(R Z4181 u126 126),Z7444,Z544⟩,⟨Z1347,(R (R Z5059 u23 23) u87 87),Z1347,Z1347⟩,⟨Z2200,Z5533,Z2200,Z2200⟩,⟨(R u57 Z3010 57),Z6409,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z745,(R Z4361 u126 126),(R Z7675 u111 111),Z745⟩,⟨Z1487,(R (R Z5207 u23 23) u87 87),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5717 u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3373,(R Z6598 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3645,Z6982,(R u68 Z163 68)⟩,⟨(R u68 Z1012 68),(R Z4912 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1788,Z5316,Z1788,Z1788⟩,⟨(R u117 Z2738 117),Z5914,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3835,Z7246,(R u68 Z371 68)⟩,⟨(R u57 Z1244 57),(R (R (R Z5000 u15 15) u102 102) u126 126),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2022,(R Z5445 u102 102),Z2022,Z2022⟩,⟨Z2909,Z6210,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4212 u23 23) u87 87),Z7502,(R u68 Z583 68)⟩,⟨Z1376,Z5087,Z1376,Z1376⟩,⟨(R Z2237 u111 111),(R Z5565 u109 109),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3075 u64 64),Z6462,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4511 u102 102),Z7712,(R u1 Z814 1)⟩,⟨Z1518,(R (R Z5226 u23 23) u87 87),Z1518,Z1518⟩,⟨Z2608,(R (R Z5753 u106 106) u109 109),Z2608,Z2608⟩,⟨Z3420,(R Z6669 u64 64),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3430,(R Z6685 u64 64),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z4544 u124 124),(R Z7722 u64 64),(R u65 Z843 65)⟩,⟨(R (R Z1548 u96 96) u126 126),(R (R (R Z5232 u23 23) u87 87) u124 124),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2621,(R (R Z5759 u106 106) u126 126),Z2621,Z2621⟩⟩,⟨⟨(R u68 Z168 68),Z3675,(R Z7000 u64 64),(R u68 Z168 68)⟩,⟨(R u53 Z1030 53),(R (R Z4919 u15 15) u126 126),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1797,Z5323,Z1797,Z1797⟩,⟨(R u117 Z2743 117),Z5962,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3858,Z7272,(R u68 Z379 68)⟩,⟨Z1256,(R Z5006 u15 15),Z1256,Z1256⟩,⟨(R Z2029 u111 111),(R (R Z5452 u102 102) u126 126),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2917 57),Z6234,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4219 u23 23) u87 87),(R Z7530 u64 64),(R u68 Z592 68)⟩,⟨Z1386,Z5101,Z1386,Z1386⟩,⟨Z2242,(R Z5582 u126 126),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6484 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3498,(R Z6805 u64 64),(R u65 Z24 65)⟩,⟨Z899,(R Z4592 u109 109),(R Z7790 u64 64),Z899⟩,⟨(R u32 Z1608 32),(R (R Z5262 u23 23) u87 87),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2667,(R (R Z5784 u106 106) u126 126),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z207 65),Z3719,(R (R Z7035 u64 64) u111 111),(R u65 Z207 65)⟩,⟨Z1090,(R Z4937 u15 15),Z1090,Z1090⟩,⟨(R u4 Z1833 4),(R Z5357 u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2761 53),(R Z6018 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z436,Z3882,(R Z7342 u64 64),Z436⟩,⟨Z1302,(R Z5024 u15 15),Z1302,Z1302⟩,⟨(R u112 Z2076 112),(R Z5473 u109 109),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2937 121),Z6305,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z4244 u23 23) u87 87) u124 124),Z7634,(R u78 Z679 78)⟩,⟨(R u32 Z1407 32),(R Z5146 u126 126),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2412,(R (R Z5671 u102 102) u106 106),Z2412,Z2412⟩,⟨(R Z3235 u64 64),Z6526,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3570,Z6861,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z943 u23 23),(R Z4647 u109 109),(R (R Z7831 u64 64) u111 111),(R Z943 u23 23)⟩,⟨Z1680,(R (R Z5280 u23 23) u87 87),Z1680,Z1680⟩,⟨Z2690,(R Z5815 u124 124),Z2690,Z2690⟩⟩,⟨⟨(R Z277 u102 102),Z3756,(R Z7117 u64 64),(R Z277 u102 102)⟩,⟨Z1121,(R Z4957 u15 15),Z1121,Z1121⟩,⟨(R u53 Z1874 53),(R Z5387 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2843 117),Z6082,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4088 u15 15),Z7428,(R Z518 u15 15)⟩,⟨Z1334,(R (R Z5048 u15 15) u124 124),Z1334,Z1334⟩,⟨(R Z2159 u46 46),Z5505,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2953 57),Z6361,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4294,(R Z7657 u111 111),(R u78 Z695 78)⟩,⟨Z1455,(R (R Z5194 u23 23) u87 87),Z1455,Z1455⟩,⟨(R u112 Z2499 112),(R Z5701 u102 102),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3331,Z6562,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3620,Z6965,(R u4 Z149 4)⟩,⟨(R u4 Z984 4),(R Z4727 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1736,(R (R (R Z5304 u23 23) u87 87) u124 124),Z1736,Z1736⟩,⟨(R u53 Z2725 53),(R (R Z5860 u124 124) u126 126),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3800,Z7228,(R u4 Z341 4)⟩,⟨(R Z1205 u23 23),(R (R Z4976 u15 15) u124 124),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z1985,(R (R Z5415 u124 124) u126 126),Z1985,Z1985⟩,⟨Z2897,Z6150,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4190 u23 23) u87 87),(R Z7458 u111 111),(R u4 Z555 4)⟩,⟨Z1362,(R (R (R Z5065 u23 23) u87 87) u109 109),Z1362,Z1362⟩,⟨Z2210,Z5541,Z2210,Z2210⟩,⟨(R u57 Z3015 57),Z6430,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z756 u111 111),Z4368,(R Z7687 u64 64),(R Z756 u111 111)⟩,⟨Z1499,(R (R Z5213 u23 23) u87 87),Z1499,Z1499⟩,⟨Z2576,(R (R Z5730 u109 109) u126 126),Z2576,Z2576⟩,⟨Z3382,Z6622,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3446,(R (R Z6708 u64 64) u111 111),(R u1 Z10 1)⟩,⟨Z859,(R Z4553 u106 106),(R Z7732 u64 64),Z859⟩,⟨(R u32 Z1560 32),(R (R (R (R Z5248 u23 23) u87 87) u102 102) u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2645,(R (R (R Z5766 u106 106) u109 109) u126 126),Z2645,Z2645⟩⟩,⟨⟨(R u68 Z172 68),Z3689,(R Z7013 u111 111),(R u68 Z172 68)⟩,⟨(R Z1044 u23 23),(R (R (R Z4923 u15 15) u23 23) u87 87),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1808,Z5329,Z1808,Z1808⟩,⟨(R u117 Z2748 117),Z5978,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3862,(R Z7286 u64 64),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R (R Z5010 u15 15) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2040,(R Z5456 u109 109),Z2040,Z2040⟩,⟨(R u57 Z2922 57),Z6249,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z619,(R (R (R Z4223 u23 23) u87 87) u109 109),Z7576,Z619⟩,⟨Z1390,(R Z5112 u124 124),Z1390,Z1390⟩,⟨Z2256,(R Z5586 u126 126),Z2256,Z2256⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6491 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,Z6821,(R u65 Z28 65)⟩,⟨Z908,Z4603,(R Z7800 u111 111),Z908⟩,⟨(R u32 Z1614 32),(R (R (R Z5266 u23 23) u87 87) u126 126),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2672,(R (R Z5788 u106 106) u126 126),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z214 65),Z3729,Z7048,(R u65 Z214 65)⟩,⟨Z1103,(R (R Z4942 u15 15) u106 106),Z1103,Z1103⟩,⟨(R u4 Z1838 4),Z5364,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2783 117),Z6030,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3886,(R Z7361 u64 64),(R Z461 u14 14)⟩,⟨Z1312,(R Z5028 u15 15),Z1312,Z1312⟩,⟨(R u57 Z2089 57),Z5480,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2941 121),Z6314,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z4248 u23 23) u87 87) u126 126),(R Z7640 u111 111),(R u78 Z683 78)⟩,⟨Z1422,(R Z5156 u106 106),Z1422,Z1422⟩,⟨(R Z2422 u48 48),(R (R Z5677 u102 102) u124 124),(R Z2422 u48 48),(R Z2422 u48 48)⟩,⟨(R Z3258 u111 111),Z6533,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3585,Z6910,(R u4 (R u1 Z90 1) 4)⟩,⟨Z958,(R Z4683 u124 124),(R (R Z7841 u64 64) u111 111),Z958⟩,⟨(R u65 Z1698 65),(R (R Z5284 u23 23) u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2704,(R (R Z5830 u109 109) u126 126),Z2704,Z2704⟩⟩,⟨⟨Z309,Z3776,(R Z7162 u64 64),Z309⟩,⟨Z1125,(R Z4962 u15 15),Z1125,Z1125⟩,⟨(R u117 Z1913 117),(R (R Z5395 u109 109) u126 126),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2865,(R Z6100 u64 64),Z2865,Z2865⟩⟩,⟨⟨Z531,(R (R Z4116 u15 15) u126 126),(R Z7433 u64 64),Z531⟩,⟨Z1338,(R (R Z5052 u15 15) u126 126),Z1338,Z1338⟩,⟨Z2190,(R Z5521 u102 102),Z2190,Z2190⟩,⟨(R u121 Z2981 121),Z6374,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4306 u126 126),(R Z7664 u111 111),(R u78 Z699 78)⟩,⟨Z1469,(R (R Z5199 u23 23) u87 87),Z1469,Z1469⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5706 u102 102) u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3351,(R Z6568 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3633,Z6973,(R u4 Z155 4)⟩,⟨(R u4 Z990 4),(R Z4731 u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1762 u106 106),(R (R (R Z5308 u23 23) u87 87) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2729 53),Z5865,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3823,Z7233,(R u4 Z351 4)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R (R Z4992 u15 15) u102 102) u106 106),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2000,Z5422,Z2000,Z2000⟩,⟨Z2902,(R Z6168 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4196 u23 23) u87 87),(R Z7471 u111 111),(R u4 Z563 4)⟩,⟨Z1367,(R (R (R Z5070 u23 23) u87 87) u124 124),Z1367,Z1367⟩,⟨Z2219,(R (R Z5549 u106 106) u126 126),Z2219,Z2219⟩,⟨(R u121 Z3039 121),Z6449,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z786 78),Z4417,Z7692,(R u78 Z786 78)⟩,⟨(R u32 Z1504 32),(R (R Z5218 u23 23) u87 87),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2585,(R Z5744 u124 124),Z2585,Z2585⟩,⟨Z3388,Z6634,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3472,Z6740,(R u1 Z14 1)⟩,⟨Z877,(R Z4567 u106 106),Z7754,Z877⟩,⟨Z1595,(R (R (R Z5253 u23 23) u87 87) u102 102),Z1595,Z1595⟩,⟨Z2649,(R (R Z5776 u106 106) u124 124),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z176 1),Z3696,Z7020,(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z4928 u15 15) u23 23) u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1816,Z5334,Z1816,Z1816⟩,⟨Z2753,Z5986,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z415 65),Z3874,Z7296,(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R (R Z5015 u15 15) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2055 u48 48),(R Z5461 u124 124),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2929 57),Z6262,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4234 u23 23) u87 87),Z7595,(R (R Z623 u14 14) u15 15)⟩,⟨Z1394,(R Z5129 u102 102),Z1394,Z1394⟩,⟨(R Z2268 u48 48),(R Z5659 u102 102),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R Z3183 u46 46),Z6497,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R Z6826 u111 111),(R u65 Z32 65)⟩,⟨Z915,Z4619,(R (R Z7816 u64 64) u111 111),Z915⟩,⟨(R u32 Z1623 32),(R (R (R Z5271 u23 23) u87 87) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2677,(R Z5795 u109 109),Z2677,Z2677⟩⟩,⟨⟨Z244,Z3735,(R Z7081 u64 64),Z244⟩,⟨Z1110,(R Z4948 u15 15),Z1110,Z1110⟩,⟨(R u68 Z1854 68),Z5372,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2808 53),Z6050,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z469,(R (R (R Z4055 u15 15) u23 23) u87 87),(R Z7397 u64 64),Z469⟩,⟨Z1322,(R (R (R Z5033 u15 15) u109 109) u124 124),Z1322,Z1322⟩,⟨(R u121 Z2123 121),(R Z5487 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2945 121),Z6330,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z4254,Z7645,(R u110 (R u78 Z687 78) 110)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5170 u109 109) u126 126),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u112 (R u110 Z2491 110) 112),(R (R Z5682 u102 102) u109 109),(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨(R Z3263 u111 111),Z6541,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3594,Z6934,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z968 u87 87),Z4705,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1712,(R (R (R (R Z5289 u23 23) u87 87) u109 109) u124 124),Z1712,Z1712⟩,⟨Z2715,(R (R (R Z5835 u109 109) u124 124) u126 126),Z2715,Z2715⟩⟩,⟨⟨Z329,Z3784,Z7190,Z329⟩,⟨Z1182,(R (R Z4967 u15 15) u102 102),Z1182,Z1182⟩,⟨(R Z1945 u46 46),(R Z5405 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2883 u64 64),Z6122,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z540,(R (R Z4122 u23 23) u87 87),Z7439,Z540⟩,⟨Z1342,(R (R Z5056 u15 15) u126 126),Z1342,Z1342⟩,⟨Z2195,(R Z5528 u102 102),Z2195,Z2195⟩,⟨(R u57 Z3001 57),(R Z6398 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z739,Z4311,(R Z7670 u111 111),Z739⟩,⟨Z1473,(R (R Z5204 u23 23) u87 87),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5714 u106 106) u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3357,(R Z6590 u111 111),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3641,Z6977,(R u68 Z160 68)⟩,⟨(R u68 Z1006 68),(R Z4907 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1771,(R (R (R Z5312 u23 23) u87 87) u126 126),Z1771,Z1771⟩,⟨(R u53 Z2735 53),(R (R Z5869 u124 124) u126 126),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3829,Z7242,(R u68 Z365 68)⟩,⟨Z1235,(R (R Z4997 u15 15) u102 102),Z1235,Z1235⟩,⟨Z2010,Z5430,Z2010,Z2010⟩,⟨Z2906,Z6194,Z2906,Z2906⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4209 u23 23) u87 87),(R (R Z7487 u64 64) u111 111),(R u68 Z577 68)⟩,⟨Z1373,(R Z5076 u102 102),Z1373,Z1373⟩,⟨Z2230,(R Z5557 u126 126),Z2230,Z2230⟩,⟨Z3072,Z6456,Z3072,Z3072⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4490 u102 102),(R Z7702 u111 111),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u32 Z1511 32),(R (R (R Z5223 u23 23) u87 87) u102 102),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2602,(R (R Z5750 u124 124) u126 126),Z2602,Z2602⟩,⟨Z3415,Z6654,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,Z6767,(R u65 Z20 65)⟩,⟨Z887,(R (R Z4584 u106 106) u126 126),(R (R Z7767 u64 64) u111 111),Z887⟩,⟨(R Z1602 u96 96),(R (R (R Z5257 u23 23) u87 87) u102 102),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2661,(R (R Z5780 u106 106) u124 124),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z192 1),Z3712,(R Z7026 u64 64),(R u1 Z192 1)⟩,⟨Z1079,(R (R (R Z4933 u15 15) u23 23) u87 87),Z1079,Z1079⟩,⟨(R u4 Z1825 4),Z5339,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2757 53),Z5998,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3878,Z7336,(R u65 Z424 65)⟩,⟨Z1294,(R (R (R Z5019 u15 15) u106 106) u126 126),Z1294,Z1294⟩,⟨(R u112 Z2064 112),(R (R Z5465 u106 106) u109 109),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2933 121),Z6286,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4239 u23 23) u87 87),(R Z7615 u111 111),(R u78 Z631 78)⟩,⟨(R u32 Z1399 32),(R Z5134 u102 102),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2316 u46 46),(R (R Z5667 u102 102) u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3231,Z6506,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3560,(R Z6838 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z938 u23 23),(R (R Z4640 u109 109) u124 124),(R Z7822 u64 64),(R Z938 u23 23)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R (R (R Z5275 u23 23) u87 87) u106 106) u126 126),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2681,(R Z5809 u126 126),Z2681,Z2681⟩⟩,⟨⟨(R Z254 u14 14),Z3741,Z7111,(R Z254 u14 14)⟩,⟨Z1116,(R Z4952 u15 15),Z1116,Z1116⟩,⟨(R u68 Z1862 68),(R Z5378 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2820 53),Z6062,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z493,(R Z4080 u15 15),Z7424,Z493⟩,⟨Z1328,(R (R Z5044 u15 15) u124 124),Z1328,Z1328⟩,⟨Z2150,(R Z5500 u124 124),Z2150,Z2150⟩,⟨(R u57 Z2949 57),(R Z6346 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4274 u106 106),(R Z7651 u64 64),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1447,(R (R Z5190 u124 124) u126 126),Z1447,Z1447⟩,⟨(R u112 (R u110 Z2495 110) 112),(R (R Z5695 u102 102) u124 124),(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,⟨Z3319,Z6549,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3614,(R Z6945 u64 64),(R u4 Z145 4)⟩,⟨(R u4 Z976 4),(R (R Z4721 u124 124) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1726,(R (R (R Z5300 u23 23) u87 87) u124 124),Z1726,Z1726⟩,⟨(R u53 Z2721 53),(R Z5855 u126 126),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z334,Z3793,Z7220,Z334⟩,⟨(R u32 Z1197 32),(R (R Z4971 u15 15) u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1977,(R Z5409 u124 124),Z1977,Z1977⟩,⟨Z2891,Z6134,Z2891,Z2891⟩⟩,⟨⟨Z546,Z4185,Z7447,Z546⟩,⟨Z1349,(R (R (R Z5061 u23 23) u87 87) u102 102),Z1349,Z1349⟩,⟨Z2202,(R Z5534 u109 109),Z2202,Z2202⟩,⟨(R u57 Z3011 57),Z6410,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z748,(R Z4363 u126 126),(R Z7677 u64 64),Z748⟩,⟨Z1495,(R (R Z5208 u23 23) u87 87),Z1495,Z1495⟩,⟨Z2560,(R Z5722 u124 124),Z2560,Z2560⟩,⟨Z3375,Z6602,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3647,Z6985,(R u68 Z164 68)⟩,⟨(R u68 Z1013 68),(R (R Z4913 u15 15) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1789,(R Z5317 u106 106),Z1789,Z1789⟩,⟨(R u117 Z2739 117),Z5923,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3837,(R Z7247 u64 64),(R u68 Z372 68)⟩,⟨(R u57 Z1248 57),(R (R Z5001 u15 15) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2024 u111 111),(R (R Z5446 u102 102) u109 109),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2910,Z6214,Z2910,Z2910⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4213 u23 23) u87 87) u106 106),Z7504,(R u68 Z586 68)⟩,⟨Z1377,(R Z5090 u102 102),Z1377,Z1377⟩,⟨(R Z2238 u111 111),Z5572,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3077 u64 64),Z6464,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4512 u102 102),Z7713,(R u1 Z817 1)⟩,⟨Z1531,(R (R (R Z5227 u23 23) u87 87) u109 109),Z1531,Z1531⟩,⟨Z2609,(R Z5755 u106 106),Z2609,Z2609⟩,⟨Z3422,(R Z6670 u64 64),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3441,(R Z6686 u64 64),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z4548 u126 126),(R Z7724 u111 111),(R u65 Z845 65)⟩,⟨Z1553,(R (R (R Z5233 u23 23) u87 87) u126 126),Z1553,Z1553⟩,⟨Z2623,(R Z5760 u106 106),Z2623,Z2623⟩⟩,⟨⟨(R u68 Z169 68),Z3677,(R Z7008 u64 64),(R u68 Z169 68)⟩,⟨(R u53 Z1032 53),(R Z4920 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1799,(R Z5325 u126 126),Z1799,Z1799⟩,⟨(R u117 Z2744 117),Z5966,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z384,Z3859,(R Z7275 u111 111),Z384⟩,⟨(R u121 Z1265 121),(R Z5007 u15 15),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2030,(R Z5453 u102 102),Z2030,Z2030⟩,⟨(R u57 Z2918 57),Z6238,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z595,(R (R Z4220 u23 23) u87 87),Z7567,Z595⟩,⟨Z1387,(R Z5103 u102 102),Z1387,Z1387⟩,⟨Z2245,Z5583,Z2245,Z2245⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6486,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3500,Z6818,(R u65 Z25 65)⟩,⟨Z901,Z4598,(R (R Z7795 u64 64) u111 111),Z901⟩,⟨(R u32 Z1609 32),(R (R Z5263 u23 23) u87 87),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2668,(R Z5785 u106 106),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z208 65),Z3725,(R Z7036 u64 64),(R u65 Z208 65)⟩,⟨Z1093,(R Z4938 u15 15),Z1093,Z1093⟩,⟨(R u4 Z1834 4),(R (R Z5360 u102 102) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2762 53),Z6022,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z440,Z3883,Z7344,Z440⟩,⟨Z1305,(R Z5025 u15 15),Z1305,Z1305⟩,⟨(R Z2079 u102 102),Z5477,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2938 121),Z6306,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R Z4245 u23 23) u87 87) u126 126),Z7636,(R u78 Z680 78)⟩,⟨(R u32 Z1412 32),(R (R Z5149 u106 106) u109 109),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2413,(R Z5674 u102 102),Z2413,Z2413⟩,⟨Z3237,(R Z6529 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3574,(R Z6873 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z945,(R Z4648 u109 109),(R Z7832 u64 64),Z945⟩,⟨(R u65 Z1689 65),(R (R Z5281 u23 23) u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2693,(R Z5816 u126 126),Z2693,Z2693⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3757,Z7118,(R (R Z302 u15 15) u23 23)⟩,⟨Z1122,(R (R Z4958 u15 15) u109 109),Z1122,Z1122⟩,⟨(R u53 Z1879 53),(R Z5388 u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2844 117),(R Z6090 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z525,(R (R Z4092 u15 15) u109 109),Z7429,Z525⟩,⟨Z1335,(R (R Z5049 u15 15) u126 126),Z1335,Z1335⟩,⟨(R Z2161 u46 46),(R (R Z5506 u124 124) u126 126),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2954 57),Z6362,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4302 u124 124),(R Z7659 u64 64),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1459,(R (R (R Z5196 u23 23) u87 87) u102 102),Z1459,Z1459⟩,⟨(R u112 Z2500 112),(R (R Z5702 u102 102) u124 124),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3337,(R Z6565 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3621,(R Z6968 u111 111),(R u4 Z152 4)⟩,⟨(R u4 Z986 4),(R Z4728 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1738,(R (R (R Z5305 u23 23) u87 87) u126 126),Z1738,Z1738⟩,⟨(R u53 Z2726 53),(R Z5861 u124 124),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3801,Z7230,(R u4 Z345 4)⟩,⟨Z1221,(R (R Z4977 u15 15) u126 126),Z1221,Z1221⟩,⟨Z1986,(R Z5416 u124 124),Z1986,Z1986⟩,⟨Z2898,(R Z6158 u111 111),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4192 u23 23) u87 87),(R Z7460 u64 64),(R u4 Z557 4)⟩,⟨Z1363,(R (R Z5067 u23 23) u87 87),Z1363,Z1363⟩,⟨Z2212,(R Z5542 u106 106),Z2212,Z2212⟩,⟨(R u121 Z3036 121),(R Z6438 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z758,Z4379,Z7688,Z758⟩,⟨Z1500,(R (R (R Z5214 u23 23) u87 87) u109 109),Z1500,Z1500⟩,⟨Z2580,(R Z5731 u109 109),Z2580,Z2580⟩,⟨Z3384,(R Z6626 u64 64),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3469,(R Z6710 u64 64),(R u1 Z11 1)⟩,⟨Z864,(R Z4554 u106 106),(R Z7740 u64 64),Z864⟩,⟨Z1566,(R (R (R Z5249 u23 23) u87 87) u102 102),Z1566,Z1566⟩,⟨Z2646,(R (R Z5767 u106 106) u109 109),Z2646,Z2646⟩⟩,⟨⟨(R u68 Z173 68),Z3690,(R Z7015 u64 64),(R u68 Z173 68)⟩,⟨(R u117 Z1056 117),(R (R (R (R Z4925 u15 15) u23 23) u87 87) u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1813,(R Z5330 u106 106),Z1813,Z1813⟩,⟨(R u117 Z2750 117),Z5982,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3866,(R Z7290 u111 111),(R u1 Z396 1)⟩,⟨(R u121 Z1274 121),(R Z5011 u15 15),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2042,Z5458,Z2042,Z2042⟩,⟨(R u57 Z2926 57),Z6250,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R (R Z4224 u23 23) u87 87) u109 109),(R Z7577 u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨Z1391,(R Z5113 u126 126),Z1391,Z1391⟩,⟨Z2258,(R (R Z5653 u102 102) u106 106),Z2258,Z2258⟩,⟨(R Z3180 u64 64),(R Z6492 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,Z6822,(R u65 Z29 65)⟩,⟨Z911,Z4608,Z7801,Z911⟩,⟨(R u32 Z1617 32),(R (R Z5267 u23 23) u87 87),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2673,(R Z5791 u109 109),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z219 65),Z3730,Z7070,(R u65 Z219 65)⟩,⟨Z1104,(R Z4943 u15 15),Z1104,Z1104⟩,⟨(R u68 Z1848 68),(R Z5365 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2786 117),Z6034,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z462 u14 14),(R Z3963 u124 124),(R Z7387 u64 64),(R Z462 u14 14)⟩,⟨Z1316,(R (R Z5030 u15 15) u109 109),Z1316,Z1316⟩,⟨(R u57 Z2093 57),(R Z5483 u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2942 121),Z6318,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4250 u23 23) u87 87),Z7641,(R u78 Z684 78)⟩,⟨Z1423,(R Z5163 u126 126),Z1423,Z1423⟩,⟨(R (R Z2423 u15 15) u48 48),(R (R Z5678 u102 102) u126 126),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3259,Z6534,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3589,Z6911,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z964 u87 87),(R Z4685 u126 126),(R Z7842 u64 64),(R Z964 u87 87)⟩,⟨(R u65 Z1700 65),(R (R (R Z5286 u23 23) u87 87) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2705,(R Z5831 u109 109),Z2705,Z2705⟩⟩,⟨⟨Z316,Z3778,(R Z7166 u64 64),Z316⟩,⟨Z1126,(R (R Z4963 u15 15) u124 124),Z1126,Z1126⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5396 u109 109),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨Z2878,Z6110,Z2878,Z2878⟩⟩,⟨⟨Z532,(R Z4118 u15 15),Z7434,Z532⟩,⟨Z1339,(R Z5053 u15 15),Z1339,Z1339⟩,⟨Z2191,(R (R Z5522 u102 102) u106 106),Z2191,Z2191⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6378,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z732,(R Z4308 u126 126),(R Z7666 u64 64),Z732⟩,⟨Z1470,(R (R (R Z5200 u23 23) u87 87) u109 109),Z1470,Z1470⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5707 u102 102) u126 126),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3352,Z6570,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3635,Z6974,(R u4 Z156 4)⟩,⟨(R u68 Z999 68),(R Z4732 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5309 u23 23) u87 87),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u53 Z2731 53),(R (R Z5866 u124 124) u126 126),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3826,(R Z7235 u111 111),(R u4 Z352 4)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z4993 u15 15) u102 102),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2004,(R Z5423 u109 109),Z2004,Z2004⟩,⟨Z2903,Z6174,Z2903,Z2903⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4198 u23 23) u87 87),(R Z7476 u111 111),(R u4 Z564 4)⟩,⟨Z1368,(R (R (R Z5071 u23 23) u87 87) u126 126),Z1368,Z1368⟩,⟨Z2223,(R Z5550 u106 106),Z2223,Z2223⟩,⟨(R u121 Z3040 121),Z6450,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),Z4419,(R Z7694 u111 111),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1505,(R (R (R Z5219 u23 23) u87 87) u124 124),Z1505,Z1505⟩,⟨Z2598,(R Z5745 u126 126),Z2598,Z2598⟩,⟨Z3390,(R Z6642 u111 111),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3475,(R Z6747 u64 64),(R u1 Z15 1)⟩,⟨Z879,(R Z4572 u106 106),(R Z7756 u111 111),Z879⟩,⟨Z1598,(R (R (R Z5254 u23 23) u87 87) u102 102),Z1598,Z1598⟩,⟨Z2658,(R (R Z5777 u106 106) u126 126),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z180 1),Z3707,(R Z7021 u64 64),(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),(R (R (R (R Z4929 u15 15) u23 23) u87 87) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1817,Z5336,Z1817,Z1817⟩,⟨(R u53 Z2754 53),Z5989,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3875,Z7332,(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R (R Z5016 u15 15) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2056 u48 48),(R Z5462 u126 126),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2930 121),Z6266,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4235 u23 23) u87 87),(R Z7596 u64 64),(R u78 Z626 78)⟩,⟨(R u32 Z1395 32),(R (R Z5130 u102 102) u109 109),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u112 Z2273 112),(R (R Z5660 u102 102) u124 124),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3184 u46 46) u64 64),Z6498,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3534,(R Z6828 u64 64),(R u65 Z33 65)⟩,⟨Z916,Z4620,Z7818,Z916⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R (R Z5272 u23 23) u87 87) u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2678,Z5802,Z2678,Z2678⟩⟩,⟨⟨(R Z249 u14 14),Z3737,Z7107,(R Z249 u14 14)⟩,⟨Z1113,(R (R Z4949 u15 15) u124 124),Z1113,Z1113⟩,⟨(R u68 Z1857 68),(R Z5373 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2809 53),Z6057,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4056 u15 15) u23 23) u87 87),(R Z7410 u64 64),(R u78 Z472 78)⟩,⟨Z1325,(R (R (R Z5034 u15 15) u109 109) u126 126),Z1325,Z1325⟩,⟨(R u121 Z2125 121),Z5494,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2946,(R Z6338 u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z4258,Z7646,(R u110 (R u78 Z688 78) 110)⟩,⟨(R Z1444 u124 124),(R Z5171 u109 109),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u112 (R u110 Z2492 110) 112),(R (R Z5686 u102 102) u109 109),(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨(R u112 Z3298 112),Z6542,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3595,Z6939,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z969 u87 87),Z4706,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1717,(R (R (R (R Z5290 u23 23) u87 87) u109 109) u126 126),Z1717,Z1717⟩,⟨(R Z2716 u124 124),(R (R Z5836 u109 109) u124 124),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z330 u87 87),Z3786,Z7191,(R Z330 u87 87)⟩,⟨(R u32 Z1193 32),(R Z4968 u15 15),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z1948 u46 46),(R Z5406 u126 126),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2884 u64 64),Z6126,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z541,(R (R Z4124 u23 23) u87 87),(R Z7441 u111 111),Z541⟩,⟨Z1343,(R (R Z5057 u23 23) u87 87),Z1343,Z1343⟩,⟨Z2196,(R (R Z5530 u102 102) u126 126),Z2196,Z2196⟩,⟨(R u57 Z3002 57),Z6402,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z742,Z4312,(R Z7672 u64 64),Z742⟩,⟨Z1476,(R (R (R Z5205 u23 23) u87 87) u124 124),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5715 u106 106) u126 126),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3359,Z6594,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3642,(R Z6979 u111 111),(R u68 Z161 68)⟩,⟨(R u68 Z1008 68),(R (R Z4909 u15 15) u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1782,Z5313,Z1782,Z1782⟩,⟨(R u53 Z2736 53),(R Z5871 u126 126),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3830,Z7243,(R u68 Z366 68)⟩,⟨(R u57 Z1239 57),(R (R Z4998 u15 15) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2013,(R Z5443 u102 102),Z2013,Z2013⟩,⟨Z2907,Z6202,Z2907,Z2907⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4210 u23 23) u87 87),(R Z7488 u64 64),(R u68 Z580 68)⟩,⟨Z1374,Z5084,Z1374,Z1374⟩,⟨Z2235,(R (R Z5563 u109 109) u124 124),Z2235,Z2235⟩,⟨(R Z3073 u64 64),Z6457,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z4501 u102 102) u124 124),(R Z7704 u64 64),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u32 Z1513 32),(R (R Z5224 u23 23) u87 87),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2606,(R Z5751 u124 124),Z2606,Z2606⟩,⟨Z3417,(R Z6662 u111 111),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,Z6781,(R u65 Z21 65)⟩,⟨Z888,(R Z4586 u106 106),(R Z7768 u64 64),Z888⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R (R Z5258 u23 23) u87 87) u106 106),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2663,(R (R Z5781 u106 106) u126 126),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z193 1),Z3713,(R Z7028 u111 111),(R u1 Z193 1)⟩,⟨Z1082,(R (R (R (R Z4934 u15 15) u23 23) u87 87) u124 124),Z1082,Z1082⟩,⟨(R u4 Z1827 4),(R Z5352 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2758 53),Z6002,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3879,Z7337,(R u65 Z427 65)⟩,⟨Z1296,(R (R Z5020 u15 15) u106 106),Z1296,Z1296⟩,⟨(R u112 Z2065 112),(R (R Z5470 u106 106) u124 124),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2934 121),Z6294,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4240 u23 23) u87 87),(R Z7620 u111 111),(R u78 Z633 78)⟩,⟨(R u32 Z1400 32),(R (R Z5135 u102 102) u124 124),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2318 u46 46),(R (R Z5668 u102 102) u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3232 u64 64),Z6509,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3563,(R Z6847 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z940 u23 23),(R (R Z4641 u109 109) u126 126),(R Z7824 u111 111),(R Z940 u23 23)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R (R Z5276 u23 23) u87 87) u106 106),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2683,Z5810,Z2683,Z2683⟩⟩,⟨⟨(R u78 Z256 78),Z3750,Z7112,(R u78 Z256 78)⟩,⟨Z1117,(R (R Z4954 u15 15) u102 102),Z1117,Z1117⟩,⟨(R u68 Z1863 68),(R (R Z5379 u106 106) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2833 117),Z6070,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4081 u15 15) u106 106),Z7425,(R Z514 u15 15)⟩,⟨Z1329,(R (R Z5045 u15 15) u126 126),Z1329,Z1329⟩,⟨Z2151,(R Z5501 u126 126),Z2151,Z2151⟩,⟨(R u57 Z2950 57),Z6350,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4275 u106 106),Z7653,(R u78 Z692 78)⟩,⟨Z1448,(R Z5191 u124 124),Z1448,Z1448⟩,⟨(R u112 (R u110 Z2496 110) 112),(R Z5698 u102 102),(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,⟨Z3321,Z6550,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3615,(R Z6958 u64 64),(R u4 Z146 4)⟩,⟨(R u4 Z978 4),(R (R Z4724 u124 124) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1729,(R (R (R Z5301 u23 23) u87 87) u126 126),Z1729,Z1729⟩,⟨(R u53 Z2722 53),Z5856,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3794,(R Z7224 u111 111),(R u4 Z335 4)⟩,⟨Z1198,(R Z4973 u15 15),Z1198,Z1198⟩,⟨Z1978,(R Z5410 u126 126),Z1978,Z1978⟩,⟨Z2892,Z6138,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z548 4),Z4186,Z7448,(R u4 Z548 4)⟩,⟨Z1350,(R (R Z5062 u23 23) u87 87),Z1350,Z1350⟩,⟨Z2206,Z5537,Z2206,Z2206⟩,⟨(R u57 Z3012 57),Z6418,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z753 u111 111),Z4365,(R Z7679 u111 111),(R Z753 u111 111)⟩,⟨Z1496,(R (R (R Z5210 u23 23) u87 87) u102 102),Z1496,Z1496⟩,⟨Z2572,(R Z5723 u126 126),Z2572,Z2572⟩,⟨Z3376,Z6606,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3649,Z6986,(R u68 Z165 68)⟩,⟨(R u68 Z1015 68),(R Z4916 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1790,Z5318,Z1790,Z1790⟩,⟨(R u117 Z2740 117),Z5947,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3839,(R Z7256 u64 64),(R u68 Z373 68)⟩,⟨(R u57 Z1250 57),(R (R Z5002 u15 15) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2025 u111 111),(R Z5448 u102 102),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2911,(R Z6222 u111 111),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4214 u23 23) u87 87) u106 106),Z7510,(R u68 Z587 68)⟩,⟨Z1379,Z5091,Z1379,Z1379⟩,⟨Z2239,(R Z5575 u126 126),Z2239,Z2239⟩,⟨(R Z3078 u64 64),Z6470,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4516 u106 106),(R Z7715 u111 111),(R u1 Z823 1)⟩,⟨(R u78 Z1532 78),(R (R Z5229 u23 23) u87 87),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2610,(R Z5756 u106 106),Z2610,Z2610⟩,⟨Z3424,(R Z6672 u64 64),Z3424,Z3424⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37725 ok37725)
