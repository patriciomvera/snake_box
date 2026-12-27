import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s9785 : Store4 := (node (node (node (node (node (lf 1204363) (lf 843875) (lf 1144026463994544204) (lf 1204363)) (node (lf 1946378261) (lf 8523817079) (lf 1946378261) (lf 1946378261)) (node (lf 31339638464533) (lf 3391859) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071971074416656582) (lf 112162266251316) (lf 1071971074416656582) (lf 1071971074416656582))) (node (node (lf 1187975) (lf 892971) (lf 1022424878290599968) (lf 1187975)) (node (lf 53328528793629) (lf 1007707) (lf 53328528793629) (lf 53328528793629)) (node (lf 1126003273486450858) (lf 1089564) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 48934106587159) (lf 12483035194) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 1171471) (lf 15906676941) (lf 76972122390540) (lf 1171471)) (node (lf 15637749927) (lf 1148555360443678910) (lf 15637749927) (lf 15637749927)) (node (lf 69823216705567) (lf 12482723868) (lf 69823216705567) (lf 69823216705567)) (node (lf 137453652033738) (lf 14362001492) (lf 137453652033738) (lf 137453652033738))) (node (node (lf 98966248267908) (lf 111830139851395718072385586) (lf 720658405899059222) (lf 98966248267908)) (node (lf 1417261) (lf 3522869) (lf 1417261) (lf 1417261)) (node (lf 5973352521) (lf 119857371365406) (lf 5973352521) (lf 5973352521)) (node (lf 8389304397) (lf 136354072559706) (lf 8389304397) (lf 8389304397)))) (node (node (node (lf 303109) (lf 9003074085041039229124) (lf 138546787385428) (lf 303109)) (node (lf 1302559) (lf 8523800679) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123407855638) (lf 3449251) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1071971074416623758) (lf 12080382004) (lf 1071971074416623758) (lf 1071971074416623758))) (node (node (lf 1384581) (lf 811051) (lf 137999447474208) (lf 1384581)) (node (lf 10805772432) (lf 2056411) (lf 10805772432) (lf 10805772432)) (node (lf 33539064504349) (lf 1089620) (lf 33539064504349) (lf 33539064504349)) (node (lf 66526426882133) (lf 13690896460) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 7600770206283894702214) (lf 1957999) (lf 5903624714399380570126) (lf 7600770206283894702214)) (node (lf 1400875) (lf 2072825) (lf 1400875) (lf 1400875)) (node (lf 140200551866543) (lf 14362001436) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510305309) (lf 15435874388) (lf 6510305309) (lf 6510305309))) (node (node (lf 1677910037) (lf 2023603) (lf 828750298675085344) (lf 1677910037)) (node (lf 8781505959783715651726) (lf 3391803) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15638077641) (lf 102266124582956) (lf 15638077641) (lf 15638077641)) (node (lf 69825498701915) (lf 15435874400) (lf 69825498701915) (lf 69825498701915)))) (node (node (node (lf 1613957) (lf 9076870067985174806694) (lf 1144052852273938528) (lf 1613957)) (node (lf 18144022421519) (lf 16712130775) (lf 18144022421519) (lf 18144022421519)) (node (lf 1116994424494424216) (lf 3375485) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 5839167571) (lf 688182) (lf 5839167571) (lf 5839167571))) (node (node (lf 1384601) (lf 1859787) (lf 855785090914435128) (lf 1384601)) (node (lf 6641602578041397330052) (lf 1139548161054703804) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139100906021037) (lf 786439) (lf 139100906021037) (lf 139100906021037)) (node (lf 136354006221000) (lf 138552156323916) (lf 136354006221000) (lf 136354006221000))) (node (node (lf 11879587985) (lf 1958119) (lf 675618015739559950) (lf 11879587985)) (node (lf 11611234467) (lf 3162391) (lf 11611234467) (lf 11611234467)) (node (lf 13356277955) (lf 16912449564) (lf 13356277955) (lf 13356277955)) (node (lf 8389353549) (lf 119861129461846) (lf 8389353549) (lf 8389353549))) (node (node (lf 10805780629) (lf 2007157) (lf 10805780629) (lf 10805780629)) (node (lf 3959857203) (lf 3178841) (lf 3959857203) (lf 3959857203)) (node (lf 14698537163) (lf 119858310889516) (lf 14698537163) (lf 14698537163)) (node (lf 69825498701855) (lf 136354877866086) (lf 69825498701855) (lf 69825498701855)))) (node (node (node (lf 1237127) (lf 16712016101) (lf 16845094938) (lf 1237127)) (node (lf 52228882915351) (lf 13872496543863466164280) (lf 52228882915351) (lf 52228882915351)) (node (lf 94905178124558541550600218) (lf 3408255) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14698569875) (lf 17046683702) (lf 14698569875) (lf 14698569875))) (node (node (lf 42334217805837) (lf 2072813) (lf 1044959920468590648) (lf 42334217805837)) (node (lf 88859811084653856798556166) (lf 14093884496544902398014) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576148527) (lf 10603446300) (lf 34638576148527) (lf 34638576148527)) (node (lf 137453652033738) (lf 119860592590926) (lf 137453652033738) (lf 137453652033738))) (node (node (lf 46732801187861) (lf 16040714415) (lf 720657306387431444) (lf 46732801187861)) (node (lf 12550791339) (lf 3457327) (lf 12550791339) (lf 12550791339)) (node (lf 1026930679425286276) (lf 10603642910) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6510256157) (lf 138552827412566) (lf 6510256157) (lf 6510256157))) (node (node (lf 50029859676187) (lf 8121131061) (lf 50029859676187) (lf 50029859676187)) (node (lf 12148170899) (lf 3539291) (lf 12148170899) (lf 12148170899)) (node (lf 1062963875027697860) (lf 119858445107246) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69825364418639) (lf 963882476215369804) (lf 69825364418639) (lf 69825364418639))))) (node (node (node (node (lf 1597603) (lf 1876195) (lf 9298140910026889052236) (lf 1597603)) (node (lf 1946378253) (lf 8121147495) (lf 1946378253) (lf 1946378253)) (node (lf 93091568025198314593337380) (lf 3424627) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 936862535504150670) (lf 12080283700) (lf 936862535504150670) (lf 936862535504150670))) (node (node (lf 1253511) (lf 909411) (lf 1022431475360464928) (lf 1253511)) (node (lf 88521290481808) (lf 1007675) (lf 88521290481808) (lf 88521290481808)) (node (lf 1126004372998078634) (lf 10604306462) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1108004270019068102) (lf 136351925076026) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 113810124955787) (lf 16980484301) (lf 720652912501719052) (lf 113810124955787)) (node (lf 15637749925) (lf 17114833145) (lf 15637749925) (lf 15637749925)) (node (lf 69823216672815) (lf 13690830876) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510305365) (lf 14630469716) (lf 6510305365) (lf 6510305365))) (node (node (lf 84023517438318590189256710) (lf 2007267) (lf 82469680529430) (lf 84023517438318590189256710)) (node (lf 8707655931444491223180) (lf 3359031) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7047159881) (lf 10603986974) (lf 7047159881) (lf 7047159881)) (node (lf 5704884253) (lf 138553095848026) (lf 5704884253) (lf 5704884253)))) (node (node (node (lf 1155205) (lf 9003074083391570215076) (lf 139646433230932) (lf 1155205)) (node (lf 18144022454295) (lf 8523800663) (lf 18144022454295) (lf 18144022454295)) (node (lf 66524279136309) (lf 3539321) (lf 66524279136309) (lf 66524279136309)) (node (lf 1071970524325265550) (lf 136351522422836) (lf 1071970524325265550) (lf 1071970524325265550))) (node (node (lf 1646725) (lf 614443) (lf 1044959918857977888) (lf 1646725)) (node (lf 2617548835) (lf 2056379) (lf 2617548835) (lf 2617548835)) (node (lf 33539064438813) (lf 1106004) (lf 33539064438813) (lf 33539064438813)) (node (lf 66526963769431) (lf 117661435084876) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 3288604689) (lf 8523735143) (lf 666610816484802574) (lf 3288604689)) (node (lf 3959791659) (lf 17047716088) (lf 3959791659) (lf 3959791659)) (node (lf 140200551866527) (lf 14630469660) (lf 140200551866527) (lf 140200551866527)) (node (lf 6107603021) (lf 16643981396) (lf 6107603021) (lf 6107603021))) (node (node (lf 5972893717) (lf 1859795) (lf 855771896439357472) (lf 5972893717)) (node (lf 1369121227708629008) (lf 3440955) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 15638143177) (lf 113261241024556) (lf 15638143177) (lf 15638143177)) (node (lf 69825498701911) (lf 16643981408) (lf 69825498701911) (lf 69825498701911)))) (node (node (node (lf 188423) (lf 1908841) (lf 1022405086275698708) (lf 188423)) (node (lf 52229017165847) (lf 16577781975) (lf 52229017165847) (lf 52229017165847)) (node (lf 1531963) (lf 3416479) (lf 1531963) (lf 1531963)) (node (lf 6107603027) (lf 14362001462) (lf 6107603027) (lf 6107603027))) (node (node (lf 1646745) (lf 1859755) (lf 1022431476971077688) (lf 1646745)) (node (lf 8412526037914533249156) (lf 2089087) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139100905971885) (lf 1106016) (lf 139100905971885) (lf 139100905971885)) (node (lf 136354006220952) (lf 139651667968076) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 1543675923) (lf 1958095) (lf 720654007852548110) (lf 1543675923)) (node (lf 12550774955) (lf 3293463) (lf 12550774955) (lf 12550774955)) (node (lf 13624729795) (lf 17046683676) (lf 13624729795) (lf 13624729795)) (node (lf 8389353501) (lf 14362083414) (lf 8389353501) (lf 8389353501))) (node (node (lf 14563877013) (lf 8389599349) (lf 14563877013) (lf 14563877013)) (node (lf 3959873587) (lf 3211609) (lf 3959873587) (lf 3959873587)) (node (lf 14698504387) (lf 11543511084) (lf 14698504387) (lf 14698504387)) (node (lf 69825364451415) (lf 139654620758136) (lf 69825364451415) (lf 69825364451415)))) (node (node (node (lf 1368199) (lf 15638241481) (lf 127558583386138) (lf 1368199)) (node (lf 52228882915343) (lf 13872496543863466033208) (lf 52228882915343) (lf 52228882915343)) (node (lf 94905178124557991190806554) (lf 3441023) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 5973385299) (lf 12482936890) (lf 5973385299) (lf 5973385299))) (node (node (lf 774698310208405636) (lf 1941709) (lf 972881979761164350) (lf 774698310208405636)) (node (lf 783718705347707014) (lf 115457101795695841518534718) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 34638576148511) (lf 11543085084) (lf 34638576148511) (lf 34638576148511)) (node (lf 16779010258) (lf 13825212494) (lf 16779010258) (lf 16779010258))) (node (node (lf 83418980732527781374738436) (lf 1908945) (lf 81370168901652) (lf 83418980732527781374738436)) (node (lf 11745452171) (lf 3309873) (lf 11745452171) (lf 11745452171)) (node (lf 127008023109831) (lf 102265185058846) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389402701) (lf 139652339056726) (lf 8389402701) (lf 8389402701))) (node (node (lf 50031738724379) (lf 16712114405) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824099) (lf 3318163) (lf 12550824099) (lf 12550824099)) (node (lf 8707800064226900869260) (lf 11677728814) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69825364418591) (lf 981896874993287244) (lf 69825364418591) (lf 69825364418591))))) (node (node (node (node (lf 7158066364012550996100) (lf 1892579) (lf 1135019264605683788) (lf 7158066364012550996100)) (node (lf 2214830101) (lf 8121147479) (lf 2214830101) (lf 2214830101)) (node (lf 93091568025198314593337364) (lf 3539315) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8781587041621250719886) (lf 117659824472116) (lf 8781587041621250719886) (lf 8781587041621250719886))) (node (node (lf 1187973) (lf 909355) (lf 1022435873407041568) (lf 1187973)) (node (lf 10805821592) (lf 2072827) (lf 10805821592) (lf 10805821592)) (node (lf 1548349) (lf 13825515598) (lf 1548349) (lf 1548349)) (node (lf 1108003719927611542) (lf 139650460008506) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 113811198828687) (lf 16980484269) (lf 7969840193544191967244) (lf 113811198828687)) (node (lf 15637815465) (lf 2089213) (lf 15637815465) (lf 15637815465)) (node (lf 69823216672799) (lf 13825064988) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510305357) (lf 786516) (lf 6510305357) (lf 6510305357))) (node (node (lf 118208171548823) (lf 2007251) (lf 720658410059857942) (lf 118208171548823)) (node (lf 8707709976289488486540) (lf 3424567) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13490512069) (lf 139648580960286) (lf 13490512069) (lf 13490512069)) (node (lf 8389304349) (lf 139652607492186) (lf 8389304349) (lf 8389304349)))) (node (node (node (lf 1220741) (lf 9076870068535266394310) (lf 1144052852273938516) (lf 1220741)) (node (lf 18144022454287) (lf 8523800631) (lf 18144022454287) (lf 18144022454287)) (node (lf 136351858458792) (lf 3187075) (lf 136351858458792) (lf 136351858458792)) (node (lf 14027448525) (lf 139650057355316) (lf 14027448525) (lf 14027448525))) (node (node (lf 1253521) (lf 1958091) (lf 1044959919126413348) (lf 1253521)) (node (lf 11476983971) (lf 2072701) (lf 11476983971) (lf 11476983971)) (node (lf 33538661785629) (lf 786437) (lf 33538661785629) (lf 33538661785629)) (node (lf 66526963769429) (lf 119860458373196) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 9731956877) (lf 8523735119) (lf 675618011176157198) (lf 9731956877)) (node (lf 3959808043) (lf 3293449) (lf 3959808043) (lf 3959808043)) (node (lf 139650796044446) (lf 786460) (lf 139650796044446) (lf 139650796044446)) (node (lf 8389353557) (lf 16912449620) (lf 8389353557) (lf 8389353557))) (node (node (lf 5972959257) (lf 1728691) (lf 7969849224932702535736) (lf 5972959257)) (node (lf 11879702701) (lf 3522875) (lf 11879702701) (lf 11879702701)) (node (lf 13893214411) (lf 11543412780) (lf 13893214411) (lf 13893214411)) (node (lf 69825498701903) (lf 16912449632) (lf 69825498701903) (lf 69825498701903)))) (node (node (node (lf 319495) (lf 66527500755045) (lf 1044959918052671508) (lf 319495)) (node (lf 52229017165839) (lf 2039929) (lf 52229017165839) (lf 52229017165839)) (node (lf 94905178124558541550665770) (lf 3359103) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14698602707) (lf 786486) (lf 14698602707) (lf 14698602707))) (node (node (lf 7379454317793767374980) (lf 1663147) (lf 972878681226281016) (lf 7379454317793767374980)) (node (lf 1368103) (lf 14093884496544902529118) (lf 1368103) (lf 1368103)) (node (lf 103916332548268) (lf 17046741118) (lf 103916332548268) (lf 103916332548268)) (node (lf 136354006106264) (lf 13825114190) (lf 136354006106264) (lf 136354006106264))) (node (node (lf 10134659219) (lf 1958063) (lf 78071634018318) (lf 10134659219)) (node (lf 11611234443) (lf 3309861) (lf 11611234443) (lf 11611234443)) (node (lf 125907840311491) (lf 981896874993221660) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510256205) (lf 126458199326806) (lf 6510256205) (lf 6510256205))) (node (node (lf 12416458905) (lf 8121131109) (lf 12416458905) (lf 12416458905)) (node (lf 12550840499) (lf 3293529) (lf 12550840499) (lf 12550840499)) (node (lf 14698504331) (lf 11677630510) (lf 14698504331) (lf 14698504331)) (node (lf 69825364451407) (lf 139654889193596) (lf 69825364451407) (lf 69825364451407)))) (node (node (node (lf 1630343) (lf 9150634525732254580904) (lf 1022407286104293408) (lf 1630343)) (node (lf 52228882882575) (lf 1024123) (lf 52228882882575) (lf 52228882882575)) (node (lf 105016045559979) (lf 3473791) (lf 105016045559979) (lf 105016045559979)) (node (lf 48933972369429) (lf 117660227125306) (lf 48933972369429) (lf 48933972369429))) (node (node (lf 918813498284261508) (lf 1941677) (lf 1022435875420307518) (lf 918813498284261508)) (node (lf 1384489) (lf 17114783935) (lf 1384489) (lf 1384489)) (node (lf 69823216705591) (lf 12080021532) (lf 69823216705591) (lf 69823216705591)) (node (lf 16779010250) (lf 126457662455886) (lf 16779010250) (lf 16779010250))) (node (node (lf 83572884127876) (lf 974947) (lf 720657310548230164) (lf 83572884127876)) (node (lf 12550758563) (lf 3375413) (lf 12550758563) (lf 12550758563)) (node (lf 7896134315035445444742) (lf 113260301500446) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6510190621) (lf 14630518874) (lf 6510190621) (lf 6510190621))) (node (node (lf 50031738740763) (lf 16980549861) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824083) (lf 3482023) (lf 12550824083) (lf 12550824083)) (node (lf 1062963875027697804) (lf 12080037940) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69825364353055) (lf 112156629172300) (lf 69825364353055) (lf 69825364353055))))) (node (node (node (node (lf 172037) (lf 1859747) (lf 1135026961187029076) (lf 172037)) (node (lf 2214830093) (lf 8121147447) (lf 2214830093) (lf 2214830093)) (node (lf 93696104730989123407855654) (lf 3424633) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1071971074416656526) (lf 119858847760436) (lf 1071971074416656526) (lf 1071971074416656526))) (node (node (lf 1253509) (lf 811083) (lf 124805307940896) (lf 1253509)) (node (lf 10805821584) (lf 2089211) (lf 10805821584) (lf 10805821584)) (node (lf 33539064504365) (lf 13825531982) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332287348821) (lf 113263388508236) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 6420178585566483398790) (lf 15906480301) (lf 666610811921399822) (lf 6420178585566483398790)) (node (lf 15637881001) (lf 2089209) (lf 15637881001) (lf 15637881001)) (node (lf 105015911243935) (lf 688156) (lf 105015911243935) (lf 105015911243935)) (node (lf 8389402715) (lf 15301640276) (lf 8389402715) (lf 8389402715))) (node (node (lf 711652314142883974) (lf 2023635) (lf 87967238717466) (lf 711652314142883974)) (node (lf 91277957943849737030778894) (lf 3359035) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15638012101) (lf 98967589650476) (lf 15638012101) (lf 15638012101)) (node (lf 8389238813) (lf 15301640288) (lf 8389238813) (lf 8389238813)))) (node (node (node (lf 1351813) (lf 9076870068535266394278) (lf 1135026961187078234) (lf 1351813)) (node (lf 52229017165851) (lf 16712130791) (lf 52229017165851) (lf 52229017165851)) (node (lf 136351858458776) (lf 3219847) (lf 136351858458776) (lf 136351858458776)) (node (lf 1728595) (lf 12482723894) (lf 1728595) (lf 1728595))) (node (node (lf 1384593) (lf 1958059) (lf 1022418282294476848) (lf 1384593)) (node (lf 88255274378863047984037892) (lf 14020088513050675347516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100906021045) (lf 1089632) (lf 139100906021045) (lf 139100906021045)) (node (lf 103971162662587912732344344) (lf 13690994764) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 10805715085) (lf 8523735087) (lf 5903633721598635327502) (lf 10805715085)) (node (lf 11745468587) (lf 3195157) (lf 11745468587) (lf 11745468587)) (node (lf 139650795946142) (lf 16643981340) (lf 139650795946142) (lf 139650795946142)) (node (lf 6107602973) (lf 17046683732) (lf 6107602973) (lf 6107602973))) (node (node (lf 10268893333) (lf 9224480056518695862450) (lf 972880879913992252) (lf 10268893333)) (node (lf 3691421747) (lf 3547567) (lf 3691421747) (lf 3691421747)) (node (lf 14698520779) (lf 117659287601196) (lf 14698520779) (lf 14698520779)) (node (lf 53332689936415) (lf 17046683744) (lf 53332689936415) (lf 53332689936415)))) (node (node (node (lf 1171591) (lf 15638257893) (lf 15234482202) (lf 1171591)) (node (lf 17044242358287) (lf 13872496543863466164312) (lf 17044242358287) (lf 17044242358287)) (node (lf 94905178124558541550665754) (lf 3383707) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14698569923) (lf 16643981366) (lf 14698569923) (lf 14698569923))) (node (node (lf 9597722763) (lf 9224444023323630321834) (lf 1022435875017654328) (lf 9597722763)) (node (lf 56628540203047) (lf 14093884496544902529086) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564735) (lf 17046757502) (lf 1564735) (lf 1564735)) (node (lf 104576584825607806998102042) (lf 117661569302606) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 1220629) (lf 16040911055) (lf 720654012013346830) (lf 1220629)) (node (lf 11745452195) (lf 3309863) (lf 11745452195) (lf 11745452195)) (node (lf 125907840344261) (lf 119852807913500) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389402709) (lf 136353804124246) (lf 8389402709) (lf 8389402709))) (node (node (lf 32437673631771) (lf 8121131093) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148170915) (lf 3440987) (lf 12148170915) (lf 12148170915)) (node (lf 5436448837) (lf 117659421818926) (lf 5436448837) (lf 5436448837)) (node (lf 69825364451359) (lf 927853679062138956) (lf 69825364451359) (lf 69825364451359)))) (node (node (node (lf 79791760605869320014184452) (lf 909421) (lf 1022418281220735008) (lf 79791760605869320014184452)) (node (lf 87971601760398) (lf 1040507) (lf 87971601760398) (lf 87971601760398)) (node (lf 1126004373065261234) (lf 3539327) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973385285) (lf 119859250413626) (lf 5973385285) (lf 5973385285))) (node (node (lf 918828891447050372) (lf 16980484325) (lf 124809066037336) (lf 918828891447050372)) (node (lf 7046766631) (lf 17114718399) (lf 7046766631) (lf 7046766631)) (node (lf 69823216705583) (lf 442396) (lf 69823216705583) (lf 69823216705583)) (node (lf 137453652033738) (lf 139651802185806) (lf 137453652033738) (lf 137453652033738))) (node (node (lf 98966046916740) (lf 811059) (lf 7010591491709087449108) (lf 98966046916740)) (node (lf 12550758539) (lf 3424565) (lf 12550758539) (lf 12550758539)) (node (lf 8486466154191170060422) (lf 10603888670) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389402653) (lf 126458467762266) (lf 8389402653) (lf 8389402653))) (node (node (lf 2214830107) (lf 16980549813) (lf 2214830107) (lf 2214830107)) (node (lf 1482805) (lf 3359091) (lf 1482805) (lf 1482805)) (node (lf 1695823) (lf 102266661453876) (lf 1695823) (lf 1695823)) (node (lf 827491) (lf 1135019264605585484) (lf 827491) (lf 827491))))))
set_option maxRecDepth 524288 in
private def p9785 : Prog := (q (ReplayFast.packedGroup 6 0x39401e80e8806f0a840c982ce801f082c104800e802308ec129816d041e060401b801102f5044612c848c81b303640a3805e820305b411d820f006e05f207cc16f0375001609181bb033205d400240f7832e05cc01f40d3847a05c406940c181820c52071c0f102520702061c10b050e0a62033c28d0185015602a8066818f088c12e407181e601c2062c1270259018e0f88062815f0a0c0d9401380d2004a01dc2a3015d00de01b803a8023059400840c3827a0abc2384071819604f408a406b81f201c2003c06b000d02f610d81568167087c110814e80e303dc002406f847e054202ec15d00ba057a026c16b036900f601b804d007901b6148828f02bd017612b81588077013401d405182660c02027c1cb038e013c0f281e106a9013e0e3835703ce0fea003c00703a206ba025c04b074a0e6409d836480970bcc09e814106b100ce037805500b9007e122801f04c608ca018c07f082d00be085833e803f04cc1188203040a0914098829504fa007c025804f005e10ac018821d02d605a40b38425084610840bc8177033e0ff2018c1330062018400f8245026604c413e804b009e00bc21580c300a20e22017c295040608141038117005e02a4019803100e202cc10e81010711013e13e81310406081403683e8809709f410283e9003e0914099804f02620a54025842b04fa080c036c21507cd012e1018205018e08740198110803f007c13e8131040608141a683e707d20854071401f84fa04c414a8203040a091400f821d02d2059c1188179069a0ebc0f183c4803f031406380bd009604c413e813301c2096c19683310712007c0858394803f10dc219842f00da058400f404b82620a54102820302d60b6c10e401f8096007a13ec26b046200fc13e82e383b207241e1427d868e070c1a540c38406081c06180b2826304c416482c5069e04941cb823104d608141f883f3074604f4144831905d20b0403d803f07c104062168415020210e208bc025004e02a203ac31905d2045a027c04f00ea009405440e380fe106a028c41f083a0404209404f85c600be0178051009e038a0a8c27d046500460a88010830f05c40c3401b841a006c05842098416030c10440df84da037a16fc2df0635037e06f803e855f0bb418f831484bf0c541128114833b0b3416a8303020a067414d424781de0aba0a9c15f02ba054c17f4047806e013401d803d04be011c0c4c16d04b2091a0c1c18303110b8e03a80a8848f091c1714301848a09fc119425f806e0134024425d84ba097c0a7c31508ea0452096c12b06790486090812702520cea090c369025a0d0207ac0f50242053c08f407380e6018217fc257046d0a9e12782a685fb016408242fb84ae0a4c0ad80b080c7051403142ef81de0c0a074c0cf01d10b8e067823684df0a4c137406780de019a170c0f5023d0b7e16a829a85b700c40da42c181e6045a0e0c077022d053e06c814e81830bf414e401b8182006a0abc24102ae08220d9c275042a0a62075c31b01e20c0a00fc01f058203aa0c1c22d0305038e10180e2814f0aa40534139854611da05cc2a30381004e00983fe815f04e418e4063853e06ca004c009015d016e0098062802b005405c4007800e016a15cc29f05710abe18b82ae85b30c5c17142d785de0b8216ac309060d0b3618482de85830bec16d42bb85f60b5a158c2fb05a909861828260855f0bfc130401f859a007a08ac2a30229046e151811a822f0a8c08b42a7853e0aea0dbc2a1036d08461028300841f063415741bf849a122205dc2a90905006e00d80ba82bf00740af415d803a05720dec2a7058106ee15481bc82470aa40dd405f8556048a01fc2a9037d002e005803e807b002c01e400d801a017a02ec00d00b908361028210808f005c0234049802e0122033c01900cd0186006806082b3081410740b1840a0832007c00f016102ce00780b2802300440ac411f8556047a090c2ab0241082e101820a84670a9415840e785b2039a071c207046602cc07142af84a605b40c3429d853a0aba0e0c0cd03810c3623e82608603094410742f386b605141c742d1861a0b42167c313060209820e8c2f3061e0b3a0e3c1c703a207341fe43ff80a6018a0f9c1f307a5072e20183ff080a072c20443ff838607141ff4403881e100c0ea840685cb0c24172430386120c0c1304485854604f40d942ed85de0bb2238c2a3027a12120c2c18d030903ee15580dd024211c406fc0fb01fa122a06ec2ab046a037406f80a6891f08f40b882b6891b01140c340d384a6034a0d9c28d057106c60d8803303650ade129823685130a7c144824b056d122e0ba81730009122614581f90569121e12380d2862b0a7c15b42fd85fa0c52242c0f302290c7606680f302350ad614f82b485fb0c5c18842d985b20bf418e4483832a06ea0a9c01d02a605b40ae40d38556034c11b4481819e091c23fc16f046d00ee005803a88fb0c0c18482ea83730aa40dc4119853e050408c8475057511ee12c818a85cf0c5c17342098406082223cc2a902de06fa132c2a5048605bc1588265037d046614f814100ee04ac065811888ef01f408d41b982e206e2087c2a9021d11d618c82e986260ba20e0c0f10229043e0b88195038104360878031021911ce18b831488e306fc1368120814f06fc0cb819900090296052802d014d) (q (ReplayFast.packedGroup 6 0xf7c1bc83d1008a03b2005c0070012121409e8287062a09341dc81e90775001e03780070012121413282a5027a0a1c18a824900ee0a5400a803f02e200dc0d681eb0472014410282370036043c0d8834906de0ddc1d5812b0072036c00584448037033c068801b06ed01460048485002a04f401f803703d60a2408783d4807f04f41438009062a0934037800704ca0e9c00a81d5006d00560048485027a0a1c18a824d04920a2414a83b507920f140f881eb06be00541e04009807e0c64174800904ee0142004c06f001209fc003815c80a30d1c032836c801300fc18c82e900a20cec004836680a30314038403f80de001c122803f04e208ca01fc06f00a200fc01d803f050e0c6c16a81ad0536042c03e404d878607241e2403f80de03841a38009070609fc00383c501ce00f60ee83a880130c6c16a82e5027a0a1c079810b0186042408380bf0011004e1fb810f07f1002618d82d505360c6417482cd0252038c066810302a2041400481a105a6004a004c0ab001100560ad804c800f001c01e8125079a0a1c139806a800f005401e8069007a001c13c8382802b001c13a803d024a01c4176831f090a032c033824d04960f140f583c707920ed40ab83c080130aec1588015015e0022003c125050e014c003803d007e016c112847100ea01ca02dc13d062a0c6417482c1068e01ec1e1403f824a00f4029810b027a03cc1438147059a04140a8818f007e04f418a831905d20b04040834680a7049401e805b00e2014c176831f016312141e2807583d20f0a02dc03d00b601a6099836c80b700f41c14053824a0a1c09e80f302a2063c065812500ce00fe126803d007e05c41da4007824a0a1c09e80f302a2051c16a82e5059a033401e810b01860414081829b0212041c05f805300d2058c0d080ab035e001c17a82f105760b4400a805b049601d2039c2ed063e121201ec03d00df0acc060403d824a01bc099803d00e609dc09e828701e600dc0d68151028e064c0c882d506e20f4414b80cb0426019c17d824b07bd01ce01e817104ee049409e828701e605440c7803e807b01bc0998277024a04f414380f3006e05440c78193032200f41dc807306e100f6099827f054a049401e824d00ce032c0ec833a807b0dac1928327076e032c033803f049608c40ba8173007a0ef2037c125006e01bc03ec1d9067901ce065824d00cd01ae079813d01660a7403e80b0807b01ac039403b872a00de01b8287007604dc13b803d024a031c097834d0712042c0778059020a0b7416b847305b20c2c08380c301d202d410983d30192052415f82bd06f6056405b83e881930fbc144811507d1031e1f680c703c20eba063c03700760a5416582bf07da00f408e82ab018e07341ee40c7824605bc135803e807b010401b8333065e03ea01bc12d058a0e8401d814d0182031c09283ef050e00ec09b8277006e01bc1ee838902660d3401e8372818f030401b80c707b900f6079803c818f09941d781e3069900f609580cb02a2019c0c8803d07a5030614a82ca816302cc060407d86220894173847080ef050c0aa4073832a09ba037c10b027a03cc14082a3028e031c0934065825601c2026c293032a06940d180b100ca013201dc04100760e54199832f00de03ac1f7814502860d8c1bd80df01b101be14a812d00760d341ca827701d60fbc14f806f024a04bc1c4810d021603bc02c845f0862041403982dd08da066c098406f852a00ec1a6839505c20e24086810b00b2117c00680fd023d01061ee81cf069900f6127824b049a0dec1f483bb008a056c0b8847a807700ec1ee83a1072a03ac1f7813d01e60a8c09682a5050e0ccc1978277052a08e401e804103620f4c0c881a903f210ec21e83bb060605c4129831b046e0c5412780d706f5010601d80bb07b900f614a80eb00760f741d0839507de04f407982a3050e09dc242831b017606c41e98191035210ec181403b80760e84075812d006f064c1ca83ef027a03cc1438277006e0fa401e81f5077607cc128829302b60bec106825b016a01040c1403d827a03cc0a8812500dd00ee1d0839501d60fbc143827706c601f41ee803b03f607f41e9810f077500ee1b18277072a0a1c1d080eb07de01f41ee813d01e604b4242831905d20d3401d8077044a046a01dc48506320ba411c813d01e60a941a6807700ea046408d812506e6032400f803d00760dea01ec255090200f203ec1f700f903ae162812c80fb04ec07982a3032601f407581b70456089c1868138825b0fb40f2834c81d704ec079807d025900460c6801081cf090c11940cd827e093c066814e80eb01dc0a08075062901be14f815d00de09fc1f3838903fe03ac15c4041808201141bd813f049e0334073831481af036c06b80a68037056c14982570035057611c823282af085c17d40ed82b60bec12d8182807b03b401e4151853e05420aac24f0629051e175814682a3031c130830305da051e18d825e806f0a2401b8318818f08a4063405f8296017a080c18d020104c61438246824f0a1c0778126822305c40dd400f82e20442001c00302aa003a074c27701d100de13b8201050600da096c2a305ee0be418182ed0452046a093c2770339048e11d847e822f0a1c17741158526084202fc05f045e08d40de8267007d03a614281a905350396116803e807b) (ReplayFast.packedGroup 6 0x6000403f4003869a000600d8003000a0a5400082e30075001616483eb00020f840e48003808e000616480010226026400482b3000d0006000800306820004001809903b20e6a001c003000900261628066800b0b2401d80f90002021401d8009058a029407c8017000a0054050846b003a0532004c03b02220b1401340058012001400640098016003409782c5002e0024022400d858a012a005c2c3009604bc1618017001200041c64009828a00041be4003802204bc0024001801a0b1416483f307d603fc1a78003002e07c405080a50002003416482c507d60fcc1a780ff0006005c050800b07c10006000800908b90036162800f01fe00340018046801f02ec00780ff001a000c1a9800d01fe000c1a48295068e06c400981110689004e0c881eb03560a7c07f800d0006014c009831a801f03fc007800d852a003401d4013852a03fc086808b067e10d4014400d858a00fc009801703e200bc052800c8027005c0f8829501fe029400980a1003d004e00b83470072018c19f400b811202940054007800e0764009401786be0d8c0ec8338801b00c404080570019001602880050042008c0518017003201ac1914005802e0064002809e803f0434234401d825e03d2006c06b00aa0032008c0030679003e001834c801b003422e844901361162006c00d0896023422d400d812a023c223400b83ee016a003c34f0682001c19f400180660184006802d000206640dc804900d500261e580590715000e00180bb00820132002c02100d1000e04e800f0006001416383d6800b003c001800500560092002c00f0011000e007800b012e003c1ed8003076e0e1414a807106360b5404180050725003e007809d002207641c14013879602a41cd4011813a0044009829503620b8c0d58295007a11e40ec8045021a063c0568391053e06fc21a80aa8027027400981d90795004e164800a8023000c04e81d90769000e001800f858a002a002c27900ed000e04e81c9013a00441298005000602740bf8171003a010c11c81b10106003c080803503d6004a007c2a9087e08dc03a813508de0484043837e800b010c00f82a5001e094c001809d009e05b40c48487000a00dc0b6801f04a6121c152818905160724053839e800b017c00f8004809f02740498043003e05c403e801d01aa01ea021c003059500de1eb8385050201ba009c1d903ba004a01ac1d903ba1002007c04500070274027800f000500960e483d0802307641e1400380060b2401240038476063402f816d055201e401b80110086080c13d80bd0006086401a806d00b9003e0278065013a0b24007802583be07241f1400f831a003c04880250782079416483d8804b07ac14581d90049013e1648111009d01be1ce807306ed0096012839a80cb0b24032401d802e007403740ad87060f2c0858390815700a418d40a9800e0e42012c375004a0e0a053c38700e60de2012c129004901fe04c807f07d90246069826b0371009609f8025017101ee1548171012201ea04ec00b01330b2401d409785920f5a049c093038a07541e14093875a070c1d4408381060f040d683d6810f04840628366810b0e0c0ea8380807b076401e400980120f02041c1ab034e0f2a002c2a902e2001403d407f83ca0f1200dc01b03be07641e6401b812e0d42005c00b01f2006a03ec2a9091d01ee11e82b680df094c0c54063850209e4031810b05bd009623a802480d701bc035807b012601f201dc3eb00760f1201bc253006d005600a834680bb054c056805c808f01041a34031806201fc04c804680ff020c03f80870881020e233808308850206042846701021172042c07f010a116a018c031084d0266214807f0831025e0eb8346800b0344002409181a200d200dc091075e006c1d4409181220fb40f083c4812307540ed83cc81170d3c017833c80fb0254226406f80d601bc045808f08a101ae03e806f00d501f62298461013a119a037c08d00dd01ee231809108a901e6129818680e704a4039407782160a1c14d4025827e0a9a002c025000901d601280dc80a3009407d4035804a029a015c14b00a100a613c8116804f009c1b281ef077d009e0f881ed06b900961978027004a00a4015832103b200d2039c0f1019901c60f6805280df026c04b846480d7115c04c844e80d3008c054406785920112032c06508160794208406583be07642064045807e0fca020c0450081017e129801d002e05b40c24053849a014a002c0f70009014602f826904da014201ac329065600d201bc16d006d00261ce80090725014607281bc807f01441cc400b80160f341a381d30785002e005803e80b701e4233405385020ad2028c05300a20cdc19a800701f60e92029c35300a60f3a028c3cf06a60144029c1cf07c901461e7835300a2078c1d94051824a0f3c00383a500a60fd4097838d04ee0d4c02880ef05fa0b5c1858479032a03a41ed4053855a0302003c00700120f3a001c24100050146085838c806f06340c0400b83ca07341a540098012075c01d4009801200dc0ec800a808b070c0ec834a807f0f8c0e78350807306b401d401b83ae0ec200ac1d903aa0d0a005c2c506a10026004800706a500260ec803a800f002c0048485003600dc003828700ee04f414480148037001c00480b0802b07c40f481eb06c2)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9785 : (runProg 5 (evenMask 217) (s9785,get4 s9785 0) p9785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  intro h32 h46 h64 h77 h78 h91 h96 h106 h111 h112 h120 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s9785 := ⟨⟨⟨⟨⟨(R u65 Z28 65),(R u57 (R u53 Z2518 53) 57),(R Z5671 u106 106),(R u65 Z28 65)⟩,⟨(R u46 Z659 46),(R u57 Z3000 57),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1302,Z3835,Z1302,Z1302⟩,⟨(R Z2024 u111 111),(R (R Z5340 u32 32) u96 96),(R Z2024 u111 111),(R Z2024 u111 111)⟩⟩,⟨⟨(R u68 Z160 68),(R u53 Z2725 53),Z6318,(R u68 Z160 68)⟩,⟨Z762,(R u57 (R u53 Z3122 53) 57),Z762,Z762⟩,⟨(R Z1498 u77 77),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2193,(R (R (R Z5514 u32 32) u96 96) u112 112),Z2193,Z2193⟩⟩,⟨⟨Z281,(R u117 Z2785 117),(R (R Z6776 u77 77) u111 111),Z281⟩,⟨(R u68 Z1006 68),(R Z3263 u111 111),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1569,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1569,Z1569⟩,⟨(R (R Z2347 u77 77) u111 111),(R (R (R Z5608 u32 32) u96 96) u106 106),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R u57 Z2929 57),(R Z7173 u77 77),(R (R Z492 u78 78) u106 106)⟩,⟨Z1076,Z3570,Z1076,Z1076⟩,⟨(R u4 Z1836 4),(R (R Z4983 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u46 Z2365 46),(R (R Z5629 u32 32) u96 96),(R u46 Z2365 46),(R u46 Z2365 46)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z2607,(R (R Z5772 u106 106) u112 112),(R u4 (R u1 Z38 1) 4)⟩,⟨Z705,(R u57 Z3010 57),Z705,Z705⟩,⟨Z1364,Z3861,Z1364,Z1364⟩,⟨(R Z2028 u111 111),(R (R (R Z5345 u32 32) u96 96) u112 112),(R Z2028 u111 111),(R Z2028 u111 111)⟩⟩,⟨⟨(R u68 Z166 68),(R u53 Z2732 53),(R Z6340 u111 111),(R u68 Z166 68)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R u121 (R u117 Z3148 117) 121),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1506,(R (R (R Z4430 u32 32) u96 96) u106 106),Z1506,Z1506⟩,⟨Z2245,(R (R (R Z5588 u32 32) u96 96) u106 106),Z2245,Z2245⟩⟩,⟨⟨Z329,Z2806,Z6886,Z329⟩,⟨Z1023,(R u128 (R u120 Z3301 120) 128),Z1023,Z1023⟩,⟨Z1594,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1594,Z1594⟩,⟨(R u46 Z2352 46),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u46 Z2352 46),(R u46 Z2352 46)⟩⟩,⟨⟨(R u4 Z548 4),(R u121 Z2938 121),(R Z7441 u111 111),(R u4 Z548 4)⟩,⟨Z1179,Z3591,Z1179,Z1179⟩,⟨(R u68 Z1863 68),(R (R Z5102 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2404,(R (R (R Z5633 u32 32) u96 96) u112 112),Z2404,Z2404⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z2665,(R Z5852 u112 112),(R u68 (R u65 Z65 65) 68)⟩,⟨Z710,(R u121 Z3028 121),Z710,Z710⟩,⟨(R Z1446 u96 96),Z3873,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u57 Z2086 57),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩,⟨⟨(R u68 Z171 68),(R u117 Z2747 117),Z6497,(R u68 Z171 68)⟩,⟨Z911,(R Z3209 u110 110),Z911,Z911⟩,⟨Z1535,(R (R (R Z4443 u32 32) u96 96) u112 112),Z1535,Z1535⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z5596 u32 32) u96 96),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩⟩,⟨⟨(R u68 Z377 68),(R u120 (R u117 Z2833 117) 120),(R Z6914 u111 111),(R u68 Z377 68)⟩,⟨(R u117 Z1056 117),Z3422,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u65 Z1689 65),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u46 Z2356 46),(R (R Z5617 u32 32) u96 96),(R u46 Z2356 46),(R u46 Z2356 46)⟩⟩,⟨⟨(R u68 Z583 68),Z2946,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u57 Z1242 57),Z3725,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u117 Z1911 117),(R (R Z5119 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2411,(R (R Z5644 u32 32) u96 96),Z2411,Z2411⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u120 Z2703 120),(R (R Z6284 u77 77) u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨Z718,(R Z3074 u64 64),Z718,Z718⟩,⟨Z1471,Z3882,Z1471,Z1471⟩,⟨(R u121 Z2128 121),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩⟩,⟨⟨Z248,(R u120 (R u117 Z2781 117) 120),Z6526,Z248⟩,⟨Z940,(R Z3234 u64 64),Z940,Z940⟩,⟨Z1564,(R (R (R Z4738 u32 32) u78 78) u96 96),Z1564,Z1564⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z5600 u32 32) u96 96),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩⟩,⟨⟨Z459,(R u117 Z2848 117),(R Z7053 u77 77),Z459⟩,⟨(R u117 Z1064 117),Z3540,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1762 u106 106),(R (R (R Z4953 u32 32) u91 91) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u46 Z2361 46),(R (R Z5623 u32 32) u96 96),(R u46 Z2361 46),(R u46 Z2361 46)⟩⟩,⟨⟨Z603,(R u57 Z2950 57),Z603,Z603⟩,⟨(R u121 Z1271 121),Z3741,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z1971 u110 110),(R (R Z5239 u32 32) u96 96),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2418,(R Z5663 u106 106),Z2418,Z2418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 (R u117 Z2538 117) 121),Z5685,(R u65 Z33 65)⟩,⟨(R u46 Z661 46),(R u57 Z3001 57),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1310,Z3837,Z1310,Z1310⟩,⟨(R Z2025 u111 111),(R (R (R Z5342 u32 32) u96 96) u106 106),(R Z2025 u111 111),(R Z2025 u111 111)⟩⟩,⟨⟨(R u68 Z161 68),(R u53 Z2726 53),Z6326,(R u68 Z161 68)⟩,⟨(R (R Z805 u78 78) u96 96),(R u57 (R u53 Z3123 53) 57),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1499 u77 77),(R (R Z4072 u32 32) u96 96),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R Z2236 u111 111),(R (R Z5518 u32 32) u96 96),(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z322,(R u117 Z2787 117),(R Z6790 u111 111),Z322⟩,⟨(R u68 Z1012 68),(R u128 Z3291 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1571,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1571,Z1571⟩,⟨(R u46 Z2349 46),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u46 Z2349 46),(R u46 Z2349 46)⟩⟩,⟨⟨Z515,(R u121 Z2932 121),(R (R Z7185 u77 77) u111 111),Z515⟩,⟨Z1125,Z3572,Z1125,Z1125⟩,⟨(R u4 Z1838 4),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u46 Z2366 46),(R (R Z5630 u32 32) u96 96),(R u46 Z2366 46),(R u46 Z2366 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z2611,(R (R Z5773 u106 106) u112 112),(R u68 (R u65 Z62 65) 68)⟩,⟨Z706,(R u57 Z3011 57),Z706,Z706⟩,⟨Z1398,Z3864,Z1398,Z1398⟩,⟨(R Z2029 u111 111),(R (R Z5349 u32 32) u96 96),(R Z2029 u111 111),(R Z2029 u111 111)⟩⟩,⟨⟨(R u68 Z167 68),(R u53 Z2735 53),Z6342,(R u68 Z167 68)⟩,⟨(R u1 Z814 1),(R u121 (R u117 Z3149 117) 121),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1508,(R (R (R Z4432 u32 32) u96 96) u106 106),Z1508,Z1508⟩,⟨Z2248,(R (R Z5589 u32 32) u96 96),Z2248,Z2248⟩⟩,⟨⟨(R u4 Z351 4),(R u53 Z2817 53),(R Z6898 u111 111),(R u4 Z351 4)⟩,⟨(R u53 Z1032 53),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1595,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1595,Z1595⟩,⟨(R u46 Z2353 46),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u46 Z2353 46),(R u46 Z2353 46)⟩⟩,⟨⟨(R u4 Z561 4),(R u121 Z2942 121),(R Z7458 u111 111),(R u4 Z561 4)⟩,⟨(R (R Z1208 u32 32) u56 56),Z3593,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u68 Z1864 68),(R (R Z5116 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2407,(R (R (R Z5635 u32 32) u96 96) u112 112),Z2407,Z2407⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z2666,Z6110,(R u4 (R u1 Z90 1) 4)⟩,⟨Z712,(R u121 Z3039 121),Z712,Z712⟩,⟨Z1447,Z3875,Z1447,Z1447⟩,⟨(R u57 Z2089 57),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨(R u68 Z172 68),(R u117 Z2748 117),Z6510,(R u68 Z172 68)⟩,⟨Z914,Z3211,Z914,Z914⟩,⟨Z1544,(R (R (R Z4444 u32 32) u96 96) u112 112),Z1544,Z1544⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R Z5597 u32 32) u96 96),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩⟩,⟨⟨(R u1 Z389 1),(R u120 (R u117 Z2835 117) 120),(R Z6917 u77 77),(R u1 Z389 1)⟩,⟨(R u117 Z1058 117),Z3428,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u65 Z1698 65),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u46 Z2358 46),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u46 Z2358 46),(R u46 Z2358 46)⟩⟩,⟨⟨(R u68 Z587 68),(R u57 Z2947 57),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u57 Z1248 57),Z3726,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u117 Z1914 117),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2413,(R (R Z5651 u32 32) u96 96),Z2413,Z2413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u120 Z2704 120),(R Z6286 u77 77),(R u68 (R u65 Z117 65) 68)⟩,⟨Z720,(R Z3075 u64 64),Z720,Z720⟩,⟨Z1473,Z3883,Z1473,Z1473⟩,⟨(R u46 Z2137 46),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u46 Z2137 46),(R u46 Z2137 46)⟩⟩,⟨⟨(R Z275 u78 78),(R u120 (R u117 Z2782 117) 120),Z6581,(R Z275 u78 78)⟩,⟨(R Z964 u91 91),Z3237,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1565,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1565,Z1565⟩,⟨(R (R (R Z2344 u77 77) u110 110) u111 111),(R (R (R Z5601 u32 32) u96 96) u112 112),(R (R (R Z2344 u77 77) u110 110) u111 111),(R (R (R Z2344 u77 77) u110 110) u111 111)⟩⟩,⟨⟨Z462,(R u128 (R u120 Z2902 120) 128),(R (R Z7065 u77 77) u111 111),Z462⟩,⟨(R u117 Z1065 117),Z3550,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1808,(R (R Z4966 u32 32) u96 96),Z1808,Z1808⟩,⟨(R u46 Z2362 46),(R (R Z5624 u32 32) u96 96),(R u46 Z2362 46),(R u46 Z2362 46)⟩⟩,⟨⟨Z609,(R u121 Z2974 121),Z609,Z609⟩,⟨(R u121 Z1279 121),Z3756,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1973,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1973,Z1973⟩,⟨Z2420,(R Z5664 u106 106),Z2420,Z2420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R u121 (R u117 Z2544 117) 121),(R Z5691 u112 112),(R u65 Z34 65)⟩,⟨(R u46 Z665 46),(R u57 Z3002 57),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1311,Z3841,Z1311,Z1311⟩,⟨Z2026,(R (R Z5343 u32 32) u96 96),Z2026,Z2026⟩⟩,⟨⟨(R u68 Z164 68),(R u53 Z2729 53),Z6330,(R u68 Z164 68)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R u121 (R u117 Z3136 117) 121),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1500,(R (R Z4426 u32 32) u96 96),Z1500,Z1500⟩,⟨(R Z2241 u111 111),(R (R Z5520 u32 32) u96 96),(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z327,(R u117 Z2788 117),Z6843,Z327⟩,⟨(R u68 Z1015 68),(R u128 (R u120 Z3292 120) 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1572,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1572,Z1572⟩,⟨(R u46 Z2350 46),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R u46 Z2350 46),(R u46 Z2350 46)⟩⟩,⟨⟨Z526,(R u121 Z2933 121),(R Z7199 u111 111),Z526⟩,⟨Z1126,Z3575,Z1126,Z1126⟩,⟨(R u68 Z1848 68),(R (R Z4990 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u46 Z2367 46),(R (R Z5631 u32 32) u96 96),(R u46 Z2367 46),(R u46 Z2367 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z2660,(R Z5788 u106 106),(R u68 (R u65 Z63 65) 68)⟩,⟨Z707,(R u57 Z3012 57),Z707,Z707⟩,⟨(R (R Z1442 u91 91) u96 96),Z3866,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u120 Z2059 120),(R (R Z5351 u32 32) u96 96),(R u120 Z2059 120),(R u120 Z2059 120)⟩⟩,⟨⟨(R u68 Z168 68),(R u117 Z2744 117),Z6394,(R u68 Z168 68)⟩,⟨(R u65 Z849 65),Z3158,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1517,(R (R (R Z4441 u32 32) u96 96) u112 112),Z1517,Z1517⟩,⟨Z2254,(R (R Z5590 u32 32) u96 96),Z2254,Z2254⟩⟩,⟨⟨(R u68 Z361 68),(R u53 Z2820 53),(R Z6901 u77 77),(R u68 Z361 68)⟩,⟨(R u53 Z1038 53),Z3357,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u46 Z2354 46),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u46 Z2354 46),(R u46 Z2354 46)⟩⟩,⟨⟨(R u4 Z564 4),(R u121 Z2944 121),Z7700,(R u4 Z564 4)⟩,⟨(R u120 Z1212 120),Z3596,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u117 Z1900 117),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2409,(R (R (R Z5636 u32 32) u96 96) u112 112),Z2409,Z2409⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z2668,Z6162,(R u4 (R u1 Z91 1) 4)⟩,⟨Z714,Z3052,Z714,Z714⟩,⟨Z1469,Z3880,Z1469,Z1469⟩,⟨(R u121 Z2121 121),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩⟩,⟨⟨(R u68 Z174 68),(R u117 Z2751 117),Z6513,(R u68 Z174 68)⟩,⟨Z917,(R Z3232 u64 64),Z917,Z917⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z4466 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R Z2294 u106 106) u112 112),(R (R (R Z5598 u32 32) u96 96) u106 106),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩⟩,⟨⟨(R u65 Z415 65),(R u120 (R u117 Z2836 117) 120),(R (R Z6929 u77 77) u111 111),(R u65 Z415 65)⟩,⟨(R u117 Z1059 117),Z3495,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1744,(R Z4841 u78 78),Z1744,Z1744⟩,⟨(R u46 Z2359 46),(R (R Z5620 u32 32) u96 96),(R u46 Z2359 46),(R u46 Z2359 46)⟩⟩,⟨⟨(R u68 Z589 68),(R u57 Z2948 57),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u121 Z1268 121),Z3730,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u117 Z1917 117),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2415,(R (R Z5652 u32 32) u96 96),Z2415,Z2415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z2716,Z6294,(R u68 (R u65 Z118 65) 68)⟩,⟨Z723,(R u57 (R u53 Z3110 53) 57),Z723,Z723⟩,⟨Z1475,Z3884,Z1475,Z1475⟩,⟨Z2140,(R (R Z5512 u32 32) u96 96),Z2140,Z2140⟩⟩,⟨⟨(R Z276 u78 78),(R u120 (R u117 Z2783 117) 120),Z6582,(R Z276 u78 78)⟩,⟨Z970,(R u128 Z3244 128),Z970,Z970⟩,⟨Z1566,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1566,Z1566⟩,⟨(R (R (R Z2345 u77 77) u110 110) u111 111),(R (R Z5603 u32 32) u96 96),(R (R (R Z2345 u77 77) u110 110) u111 111),(R (R (R Z2345 u77 77) u110 110) u111 111)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R u57 Z2920 57),(R Z7079 u111 111),(R (R Z488 u78 78) u106 106)⟩,⟨(R u117 Z1067 117),Z3563,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1813,(R (R Z4980 u32 32) u96 96),Z1813,Z1813⟩,⟨(R u46 Z2363 46),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u46 Z2363 46),(R u46 Z2363 46)⟩⟩,⟨⟨Z615,(R u121 Z2977 121),Z615,Z615⟩,⟨(R u121 Z1280 121),Z3830,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z1974 u110 110),(R (R (R Z5314 u32 32) u91 91) u96 96),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2421,(R (R Z5665 u106 106) u112 112),Z2421,Z2421⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u121 (R u117 Z2551 117) 121),(R Z5766 u106 106),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u46 Z667 46),(R u57 Z3003 57),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1363,Z3860,Z1363,Z1363⟩,⟨(R Z2027 u111 111),(R (R Z5344 u32 32) u96 96),(R Z2027 u111 111),(R Z2027 u111 111)⟩⟩,⟨⟨(R u68 Z165 68),(R u53 Z2731 53),(R Z6338 u111 111),(R u68 Z165 68)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R u121 (R u117 Z3142 117) 121),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1505,(R (R Z4428 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2243,(R (R Z5587 u32 32) u96 96),Z2243,Z2243⟩⟩,⟨⟨Z328,(R u117 Z2789 117),(R Z6885 u77 77),Z328⟩,⟨(R u68 Z1016 68),(R u128 (R u120 Z3295 120) 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1593,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1593,Z1593⟩,⟨(R u46 Z2351 46),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u46 Z2351 46),(R u46 Z2351 46)⟩⟩,⟨⟨(R Z540 u91 91),(R u121 Z2937 121),(R (R Z7304 u77 77) u111 111),(R Z540 u91 91)⟩,⟨Z1155,Z3589,Z1155,Z1155⟩,⟨(R u68 Z1860 68),(R (R Z5075 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u46 Z2368 46),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u46 Z2368 46),(R u46 Z2368 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z2661,(R Z5821 u112 112),(R u68 (R u65 Z64 65) 68)⟩,⟨Z709,(R u121 Z3027 121),Z709,Z709⟩,⟨(R (R Z1443 u91 91) u96 96),Z3868,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2083,(R (R (R Z5418 u32 32) u91 91) u96 96),Z2083,Z2083⟩⟩,⟨⟨(R u68 Z169 68),(R u117 Z2745 117),Z6450,(R u68 Z169 68)⟩,⟨Z887,(R Z3180 u64 64),Z887,Z887⟩,⟨Z1533,(R (R (R Z4442 u32 32) u96 96) u112 112),Z1533,Z1533⟩,⟨Z2264,(R (R (R Z5591 u32 32) u96 96) u112 112),Z2264,Z2264⟩⟩,⟨⟨(R u68 Z371 68),(R u53 Z2821 53),Z6902,(R u68 Z371 68)⟩,⟨(R u117 Z1053 117),Z3413,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R (R Z4835 u32 32) u78 78) u96 96),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u46 Z2355 46),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u46 Z2355 46),(R u46 Z2355 46)⟩⟩,⟨⟨(R u68 Z574 68),(R u121 Z2945 121),(R Z7760 u111 111),(R u68 Z574 68)⟩,⟨(R u57 Z1239 57),Z3620,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u117 Z1905 117),(R (R Z5118 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2410,(R (R (R Z5637 u32 32) u96 96) u112 112),Z2410,Z2410⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u120 Z2693 120),(R (R Z6282 u77 77) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨Z716,(R Z3073 u64 64),Z716,Z716⟩,⟨Z1470,Z3881,Z1470,Z1470⟩,⟨(R u121 Z2126 121),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩⟩,⟨⟨(R u65 Z202 65),(R u117 Z2752 117),Z6514,(R u65 Z202 65)⟩,⟨Z935,(R Z3233 u64 64),Z935,Z935⟩,⟨Z1553,(R (R Z4468 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2321,(R (R Z5599 u32 32) u96 96),Z2321,Z2321⟩⟩,⟨⟨Z440,(R u117 Z2844 117),(R Z6943 u111 111),Z440⟩,⟨(R u117 Z1062 117),Z3505,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1750,(R (R Z4860 u78 78) u106 106),Z1750,Z1750⟩,⟨(R u46 Z2360 46),(R (R Z5622 u32 32) u96 96),(R u46 Z2360 46),(R u46 Z2360 46)⟩⟩,⟨⟨Z602,(R u57 Z2949 57),Z602,Z602⟩,⟨(R u121 Z1270 121),Z3737,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z1935 46),(R (R Z5238 u32 32) u96 96),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2417,(R Z5653 u106 106),Z2417,Z2417⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u53 Z2721 53),Z6306,(R u4 Z158 4)⟩,⟨(R (R Z753 u77 77) u111 111),(R u57 (R u53 Z3116 53) 57),(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨(R Z1496 u77 77),Z3886,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u46 Z2147 46),(R (R Z5513 u32 32) u96 96),(R u46 Z2147 46),(R u46 Z2147 46)⟩⟩,⟨⟨(R Z279 u78 78),(R u117 Z2784 117),(R Z6678 u111 111),(R Z279 u78 78)⟩,⟨(R u4 Z980 4),(R u128 Z3246 128),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1568,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z1568,Z1568⟩,⟨(R (R Z2346 u77 77) u110 110),(R (R Z5607 u32 32) u96 96),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R u57 Z2927 57),Z7119,(R (R Z491 u78 78) u106 106)⟩,⟨(R u117 Z1069 117),Z3566,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1815,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1815,Z1815⟩,⟨(R u46 Z2364 46),(R (R Z5627 u32 32) u96 96),(R u46 Z2364 46),(R u46 Z2364 46)⟩⟩,⟨⟨(R u46 Z656 46),(R u121 Z2979 121),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1288,Z3833,Z1288,Z1288⟩,⟨Z1977,(R (R Z5327 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5670 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9785 ok9785)
