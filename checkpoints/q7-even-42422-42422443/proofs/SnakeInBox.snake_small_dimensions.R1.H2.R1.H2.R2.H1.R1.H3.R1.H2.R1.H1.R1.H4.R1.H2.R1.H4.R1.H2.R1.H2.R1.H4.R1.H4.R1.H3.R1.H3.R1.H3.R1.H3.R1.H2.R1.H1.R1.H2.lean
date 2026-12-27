import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s28813 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309929) (lf 8191210156016643063868) (lf 90117)) (node (lf 15637881001) (lf 138552827412566) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644900102929465358) (lf 1135033558256894036) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 614443) (lf 7010609506107596963860) (lf 614443) (lf 614443))) (node (node (lf 13624254603) (lf 917509) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 9371954890327439704108) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967054551) (lf 846761398985261082) (lf 14967054551) (lf 14967054551)) (node (lf 2089209) (lf 7010591492808599076886) (lf 2089209) (lf 2089209))) (node (node (lf 810731505810817156) (lf 1117010363385823237) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139100905971885) (lf 9371864822732938641460) (lf 139100905971885) (lf 139100905971885)) (node (lf 1135030266232520908) (lf 8560181039900245147660) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3178761) (lf 8560226083593100328986) (lf 3178761) (lf 3178761))) (node (node (lf 10551960982613844508686) (lf 12080513076) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 4899528773) (lf 9150566947541339553850) (lf 4899528773) (lf 4899528773)) (node (lf 1013431976446263456) (lf 7010555459613533536270) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178821) (lf 7010609516003201613862) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3539315) (lf 8560280145480326545468) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 15301738596) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297862) (lf 1035945569556414550) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315693613) (lf 8560226080294565445652) (lf 7315693613) (lf 7315693613))) (node (node (lf 918828891648401540) (lf 918828890909671468) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101717107859607) (lf 102260219002926) (lf 101717107859607) (lf 101717107859607)) (node (lf 103972048137830297449857048) (lf 972881979761164350) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 13872496542763149099064) (lf 8560145016600784257046) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3825410071) (lf 1117019160485757030) (lf 3825410071) (lf 3825410071)) (node (lf 139650796044470) (lf 1008905280094470196) (lf 139650796044470) (lf 139650796044470)) (node (lf 6376054863) (lf 5903633721598635327502) (lf 6376054863) (lf 6376054863)) (node (lf 3408159) (lf 6936804522011184791584) (lf 3408159) (lf 3408159))) (node (node (lf 88253503491431971867082756) (lf 139650191573046) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012101) (lf 9371909871923351961676) (lf 15638012101) (lf 15638012101)) (node (lf 129757943210148) (lf 7969849201842958352398) (lf 129757943210148) (lf 129757943210148)) (node (lf 3408207) (lf 8191183127821809025072) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1630343) (lf 3359103) (lf 8191345265104976052286) (lf 1630343)) (node (lf 8707709976289488486540) (lf 918828887084220460) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573321) (lf 1135026961187209306) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449927727) (lf 6493974572352735019030) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731789) (lf 138547391594542) (lf 2214731789) (lf 2214731789)) (node (lf 136901614280857) (lf 1135024762163740718) (lf 136901614280857) (lf 136901614280857)) (node (lf 104576584825608357357961290) (lf 5903633720499123699724) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980476124) (lf 6936696432321592819738) (lf 16980476124) (lf 16980476124))) (node (node (lf 14563942553) (lf 123156845821996) (lf 14563942553) (lf 14563942553)) (node (lf 4765294659) (lf 9371864823832450269238) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 6936669404126758780942) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 8117540257918819696672) (lf 3440941) (lf 3440941))) (node (node (lf 1368103) (lf 123158993305676) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 963883575726997582) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243941) (lf 8560280120191559106574) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490135) (lf 7674737344151785357360) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1646725) (lf 12482723845) (lf 8191345279398627213400) (lf 1646725)) (node (lf 11879686289) (lf 918828889500385324) (lf 11879686289) (lf 11879686289)) (node (lf 48933972254741) (lf 9298194966416557129828) (lf 48933972254741) (lf 48933972254741)) (node (lf 958515) (lf 6789149499130388987926) (lf 958515) (lf 958515))) (node (node (lf 1204243) (lf 1026932871938015237) (lf 1204243) (lf 1204243)) (node (lf 103366643761306) (lf 7527091336166825705524) (lf 103366643761306) (lf 103366643761306)) (node (lf 68725987057755) (lf 8560009903114404757516) (lf 68725987057755) (lf 68725987057755)) (node (lf 8523751521) (lf 8117396139432208695322) (lf 8523751521) (lf 8523751521))) (node (node (lf 4228128791) (lf 15301640238) (lf 4228128791) (lf 4228128791)) (node (lf 1630279) (lf 9371954895824997842998) (lf 1630279) (lf 1630279)) (node (lf 6510288929) (lf 8117288046444081840142) (lf 6510288929) (lf 6510288929)) (node (lf 3473719) (lf 8191201135623248773156) (lf 3473719) (lf 3473719))) (node (node (lf 7046766631) (lf 139651802185806) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301325) (lf 1144027563506401358) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835899561) (lf 7674566191972782178324) (lf 136904835899561) (lf 136904835899561)) (node (lf 3514795) (lf 8191210153817619808312) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3441003) (lf 8117450201319434911804) (lf 1138821)) (node (lf 3959791659) (lf 126458467762266) (lf 3959791659) (lf 3959791659)) (node (lf 122609573945543) (lf 1144050653250650196) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941675) (lf 8117414150532183326740) (lf 1941675) (lf 1941675))) (node (node (lf 11476885643) (lf 16643981317) (lf 11476885643) (lf 11476885643)) (node (lf 101167217803412) (lf 9372080991117006307372) (lf 101167217803412) (lf 101167217803412)) (node (lf 14564384919) (lf 846773493613166640) (lf 14564384919) (lf 14564384919)) (node (lf 2089191) (lf 8560117995003019984918) (lf 2089191) (lf 2089191))) (node (node (lf 5838675991) (lf 119855693824090) (lf 5838675991) (lf 5838675991)) (node (lf 4228341815) (lf 98963563380788) (lf 4228341815) (lf 4228341815)) (node (lf 69825498701915) (lf 8191327223218675843084) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293449) (lf 8560280126788628873242) (lf 3293449) (lf 3293449))) (node (node (lf 1297089471455625232) (lf 102266795671606) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5436416069) (lf 1135009369001164858) (lf 5436416069) (lf 5436416069)) (node (lf 811075) (lf 8560081961807954444302) (lf 811075) (lf 811075)) (node (lf 3293509) (lf 8117423167627042734118) (lf 3293509) (lf 3293509)))) (node (node (node (lf 565253) (lf 3424633) (lf 8117450202418946539582) (lf 565253)) (node (lf 103915728511147) (lf 15435956326) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781650092566125265038) (lf 1144031961552912470) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484325) (lf 5903651740395191353366) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301723147) (lf 1026915279751708679) (lf 5301723147) (lf 5301723147)) (node (lf 855785096552431766) (lf 1144016568389681198) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 136903762043033) (lf 5534662810227242549260) (lf 136903762043033) (lf 136903762043033)) (node (lf 136904835801273) (lf 7969930271034297679894) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5972893717) (lf 138546787516423) (lf 5972893717) (lf 5972893717)) (node (lf 12819308721) (lf 1026919678603984948) (lf 12819308721) (lf 12819308721)) (node (lf 123710025195727) (lf 6789077437138304417806) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 7674692299359418548256) (lf 3244321) (lf 3244321))) (node (node (lf 125905424130211) (lf 117660227125306) (lf 125905424130211) (lf 125905424130211)) (node (lf 1663051) (lf 1008918474234003532) (lf 1663051) (lf 1663051)) (node (lf 57731273252903) (lf 7305793436785970806798) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539279) (lf 8560136023695180660784) (lf 3539279) (lf 3539279)))) (node (node (node (lf 335889) (lf 3473791) (lf 8191291225207982391364) (lf 335889)) (node (lf 26941189316623) (lf 7896017206044386557996) (lf 26941189316623) (lf 26941189316623)) (node (lf 1008921229322191048) (lf 9372081016405773746266) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16040911055) (lf 7231844335302459260950) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436088337) (lf 100064484524086) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 123152819290158) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 8191029985643268849676) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139104060407996) (lf 7969714100451206758426) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 6107389979) (lf 136350985551916) (lf 6107389979) (lf 6107389979)) (node (lf 13624729795) (lf 9298086854736732602422) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 7969687072256372719630) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440943) (lf 7010510435711887654948) (lf 3440943) (lf 3440943))) (node (node (lf 88859811084653856798556166) (lf 136353133035596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 1144027563506171982) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642341) (lf 6124994653782087483412) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227993) (lf 8191291214212866113584) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1384601) (lf 13691297868) (lf 1384601) (lf 1384601)) (node (lf 3959873587) (lf 9150512896649229615148) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632852) (lf 9298276032309361573990) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 679987) (lf 7674593214670058078230) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 1144026463994478597) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860085) (lf 9297978767246163886132) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555767885) (lf 6936768482219049484300) (lf 53332555767885) (lf 53332555767885)) (node (lf 8121098337) (lf 8191201130125690634266) (lf 8121098337) (lf 8121098337))) (node (node (lf 6375858209) (lf 16912449582) (lf 6375858209) (lf 6375858209)) (node (lf 98531217821732469624815622) (lf 9298276005921082507318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025212065) (lf 7010501416418004992014) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227961) (lf 8560181053094384680996) (lf 3227961) (lf 3227961))) (node (node (lf 3825606697) (lf 15301640276) (lf 3825606697) (lf 3825606697)) (node (lf 8117504253868195217548) (lf 117655261069396) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150634525732254580904) (lf 8191093040436098662420) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457381) (lf 7969930289725995352120) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 8191246184813662093372) (lf 1138823)) (node (lf 12550758563) (lf 139652607492186) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945487) (lf 9298140915524447191126) (lf 122609573945487) (lf 122609573945487)) (node (lf 130857723052202) (lf 7969849205141493235732) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 9887652990688889487364) (lf 16912449543) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34638441930775) (lf 100061195714606) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777753) (lf 855787289937690684) (lf 1777753) (lf 1777753)) (node (lf 1892535) (lf 7969840199041750106134) (lf 1892535) (lf 1892535))) (node (node (lf 819738705199775878) (lf 1144037459110920199) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8523341883) (lf 8412679166894570913844) (lf 8523341883) (lf 8523341883)) (node (lf 8523620447) (lf 5682263785514463297550) (lf 8523620447) (lf 8523620447)) (node (lf 3244301) (lf 8117306070738196004896) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 117659958689846) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 927853680941187148) (lf 7047094345) (lf 7047094345)) (node (lf 57731139018789) (lf 7674674275065304383502) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260743) (lf 8191327237512327004198) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1613957) (lf 3219847) (lf 8191246185913173721150) (lf 1613957)) (node (lf 130304007577765) (lf 16643981424) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434573) (lf 8412724223781565628506) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484269) (lf 7010456384819777716246) (lf 16980484269) (lf 16980484269))) (node (node (lf 927820697673220230) (lf 1144008871808172037) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11511308765289750265880) (lf 1035941170838618158) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1008925627905540248) (lf 7305550241306580729868) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007707) (lf 8117540252421261557782) (lf 1007707) (lf 1007707))) (node (node (lf 10268893333) (lf 98967589650476) (lf 10268893333) (lf 10268893333)) (node (lf 12685090977) (lf 1135006070466281524) (lf 12685090977) (lf 12685090977)) (node (lf 140202833862863) (lf 7305586271203111387150) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195173) (lf 7674701306558673305632) (lf 3195173) (lf 3195173))) (node (node (lf 125905692598437) (lf 126456320278586) (lf 125905692598437) (lf 125905692598437)) (node (lf 6107521035) (lf 9150621000632472748108) (lf 6107521035) (lf 6107521035)) (node (lf 131407277777095) (lf 8191246159524894654478) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342673) (lf 7969849220534656024624) (lf 3342673) (lf 3342673)))) (node (node (node (lf 598057) (lf 3309953) (lf 8560280149878373056580) (lf 598057)) (node (lf 91277957943850287122169870) (lf 810742498443296812) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1008921229322158224) (lf 1035951067114553440) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 62129856913457) (lf 8191075027137100775446) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879456911) (lf 918836583665713157) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124558541550600218) (lf 1117019159478976558) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122060556427466) (lf 7674539165976971395084) (lf 122060556427466) (lf 122060556427466)) (node (lf 14093884496544365527102) (lf 8191093043734633545754) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 119857170497674) (lf 12214255662) (lf 119857170497674) (lf 119857170497674)) (node (lf 97926681079912863791333380) (lf 8265105215404137693238) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332555800657) (lf 6125039686479826386958) (lf 53332555800657) (lf 53332555800657)) (node (lf 3309873) (lf 7231916400593078714404) (lf 3309873) (lf 3309873))) (node (node (lf 819747502366670982) (lf 117661569302606) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100344827939109294114947084) (lf 9371909873022863589454) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807456308923179341512744) (lf 7010438369321756573716) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359067) (lf 8560289146082511536176) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138699) (lf 1089620) (lf 1138699) (lf 1138699)) (node (lf 29140480991253) (lf 1144008871808499756) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232775721031) (lf 1144052852273938544) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131093) (lf 6789194535126662774806) (lf 8121131093) (lf 8121131093))) (node (node (lf 1220629) (lf 1117005966212005966) (lf 1220629) (lf 1220629)) (node (lf 12685107373) (lf 837768494254080052) (lf 12685107373) (lf 12685107373)) (node (lf 12839366271999406669900) (lf 8191147079233580695564) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3162371) (lf 8117423161029972967450) (lf 3162371) (lf 3162371))) (node (node (lf 4228079631) (lf 112162266251316) (lf 4228079631) (lf 4228079631)) (node (lf 118211393151171) (lf 927843785336537146) (lf 118211393151171) (lf 118211393151171)) (node (lf 123709890961617) (lf 6789149494732342476814) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391803) (lf 6936768496512700645414) (lf 3391803) (lf 3391803))) (node (node (lf 11879653543) (lf 16912449620) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898083468) (lf 1035947767908483156) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 893003) (lf 6789194534027151147028) (lf 893003) (lf 893003)) (node (lf 3408231) (lf 8191345261806441168952) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1597579) (lf 3391859) (lf 8117540273311982485564) (lf 1597579)) (node (lf 33538124898317) (lf 136354475212896) (lf 33538124898317) (lf 33538124898317)) (node (lf 131406606491847) (lf 9298167937122211463254) (lf 131406606491847) (lf 131406606491847)) (node (lf 7584194637) (lf 8191246162823429537812) (lf 7584194637) (lf 7584194637))) (node (node (lf 774698310208405636) (lf 17046683655) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11437260579666835947542) (lf 100063074762798) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 66526963769429) (lf 972880880249536572) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121032793) (lf 7674701301061115166742) (lf 8121032793) (lf 8121032793))) (node (node (lf 963870385950048390) (lf 1117018060839911524) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341871) (lf 981883682330198068) (lf 8523341871) (lf 8523341871)) (node (lf 69825364451407) (lf 7674512145478718750734) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277077) (lf 7674638256163890004000) (lf 3277077) (lf 3277077))) (node (node (lf 93469629776035) (lf 126456051843126) (lf 93469629776035) (lf 93469629776035)) (node (lf 14564270279) (lf 1135019264605585484) (lf 14564270279) (lf 14564270279)) (node (lf 130307766132933) (lf 8117414147233648443406) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391821) (lf 6936804530807277813808) (lf 3391821) (lf 3391821)))) (node (node (node (lf 581639) (lf 3441021) (lf 8560226103384309628990) (lf 581639)) (node (lf 130303739076749) (lf 139654620758136) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553310987325458780586000) (lf 9371954915616207143002) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584211023) (lf 7969687076654419230742) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973581) (lf 8926396462) (lf 1140973581) (lf 1140973581)) (node (lf 16711622839) (lf 119852807913518) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454455960) (lf 6936642381429482881036) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8389566525) (lf 8560280124589605617686) (lf 8389566525) (lf 8389566525))) (node (node (lf 10805780629) (lf 113261241024556) (lf 10805780629) (lf 10805780629)) (node (lf 104466222612640) (lf 9150422830154240180278) (lf 104466222612640) (lf 104466222612640)) (node (lf 140202699579599) (lf 8191029986742780477454) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162407) (lf 7969930276531855818784) (lf 3162407) (lf 3162407))) (node (node (lf 8412490009117514285188) (lf 139650460008506) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980235) (lf 1144026463994773580) (lf 13758980235) (lf 13758980235)) (node (lf 128108608413863) (lf 8191291195521168441358) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490133) (lf 7674728336952530599984) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1646727) (lf 12080685108) (lf 8191327260602071187536) (lf 1646727)) (node (lf 62125695688749) (lf 7527091331768779194412) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107619411) (lf 1135030259722092640) (lf 6107619411) (lf 6107619411)) (node (lf 7583965233) (lf 6936714444521079078934) (lf 7583965233) (lf 7583965233))) (node (node (lf 14026940557) (lf 1135009369605242938) (lf 14026940557) (lf 14026940557)) (node (lf 105015911211163) (lf 139646433361966) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060489179290) (lf 6936696424625011425292) (lf 122060489179290) (lf 122060489179290)) (node (lf 8523849841) (lf 8117360110635189665818) (lf 8523849841) (lf 8523849841))) (node (node (lf 2214813711) (lf 688174) (lf 2214813711) (lf 2214813711)) (node (lf 8412634141899923931268) (lf 9150566945342316298294) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332555735073) (lf 7010483402019495477262) (lf 53332555735073) (lf 53332555735073)) (node (lf 3506485) (lf 6936804524210208047140) (lf 3506485) (lf 3506485))) (node (node (lf 1384489) (lf 126457662455886) (lf 1384489) (lf 1384489)) (node (lf 121510062301381) (lf 1008919573745631310) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108608659657) (lf 8191048004439824875540) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490139) (lf 8560136028093227171896) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1812062219) (lf 15033475168) (lf 1812062219) (lf 1812062219)) (node (lf 33538661720085) (lf 9298140892434703007788) (lf 33538661720085) (lf 33538661720085)) (node (lf 12617996333166656897094) (lf 846758100450377748) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 8389566517) (lf 8117360108436166410262) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182981044251920580612) (lf 138546787287045) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 139100906021037) (lf 7896125296833490157620) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103053766861) (lf 8191201122429109239820) (lf 139103053766861) (lf 139103053766861)) (node (lf 3416479) (lf 8191246166121964421146) (lf 3416479) (lf 3416479))) (node (node (lf 6375530511) (lf 119858847760436) (lf 6375530511) (lf 6375530511)) (node (lf 8486466154191170060422) (lf 963872582355566650) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013431976714764496) (lf 8117315068041846112270) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522875) (lf 7010591501604692099110) (lf 3522875) (lf 3522875))) (node (node (lf 12416524453) (lf 125358687682646) (lf 12416524453) (lf 12416524453)) (node (lf 61029271347279) (lf 1135030259721961556) (lf 61029271347279) (lf 61029271347279)) (node (lf 909387) (lf 8117360107336654782484) (lf 909387) (lf 909387)) (node (lf 3539303) (lf 7305766440476973973564) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 155659) (lf 3342697) (lf 8560145037491505184828) (lf 155659)) (node (lf 1400875) (lf 139652339056726) (lf 1400875) (lf 1400875)) (node (lf 100949364644899552838074382) (lf 138546787516500) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 109412288176133264657432618) (lf 7231970434992514236436) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403045515) (lf 1089648) (lf 10403045515) (lf 10403045515)) (node (lf 846777897163456660) (lf 1026915280557473836) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122610110881943) (lf 846764697520144416) (lf 122610110881943) (lf 122610110881943)) (node (lf 2040039) (lf 7674674279463350894614) (lf 2040039) (lf 2040039))) (node (node (lf 98966046916740) (lf 1135024762163740677) (lf 98966046916740) (lf 98966046916740)) (node (lf 1135011022429913260) (lf 963869282075836468) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 138553297944780) (lf 7969930265536739541004) (lf 138553297944780) (lf 138553297944780)) (node (lf 3211529) (lf 8117540254620284813338) (lf 3211529) (lf 3211529))) (node (node (lf 10551960982613844475918) (lf 136351522422836) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 5436416071) (lf 1008908578629353530) (lf 5436416071) (lf 5436416071)) (node (lf 1013430876934635680) (lf 7674638246268285353998) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3195205) (lf 8560136018197622521894) (lf 3195205) (lf 3195205)))) (node (node (node (lf 106501) (lf 3252619) (lf 7305793463174249873470) (lf 106501)) (node (lf 90673421238059478307651620) (lf 136354743648356) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8191291231262545068174) (lf 9150621006130030886998) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389501005) (lf 8191327227616722354196) (lf 8389501005) (lf 8389501005))) (node (node (lf 1171471) (lf 918828887084204039) (lf 1171471) (lf 1171471)) (node (lf 12416639143) (lf 102262098051118) (lf 12416639143) (lf 12416639143)) (node (lf 123709622509769) (lf 936856481277018180) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712016089) (lf 7674728322658879438870) (lf 16712016089) (lf 16712016089))) (node (node (lf 5972893719) (lf 1135033558861054054) (lf 5972893719) (lf 5972893719)) (node (lf 12819341497) (lf 9298167918430513791028) (lf 12819341497) (lf 12819341497)) (node (lf 8523604055) (lf 6051207674188580175886) (lf 8523604055) (lf 8523604055)) (node (lf 3490079) (lf 8191183119025716002848) (lf 3490079) (lf 3490079))) (node (node (lf 88255274378863047984037892) (lf 112162668904506) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564335817) (lf 8265123241897275113548) (lf 14564335817) (lf 14564335817)) (node (lf 127558718357668) (lf 8117423154432903200782) (lf 127558718357668) (lf 127558718357668)) (node (lf 3440975) (lf 7010609521500759752752) (lf 3440975) (lf 3440975)))) (node (node (node (lf 204807) (lf 3383707) (lf 8560280146579838173246) (lf 204807)) (node (lf 8707709974640019669132) (lf 94565516558380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573265) (lf 1144034160576168026) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523735119) (lf 6789122477532624715798) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473613) (lf 918833285130780677) (lf 3288473613) (lf 3288473613)) (node (lf 16711622825) (lf 119854284357678) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357961242) (lf 6936651388628737638412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980476092) (lf 7010483408616565243930) (lf 16980476092) (lf 16980476092))) (node (node (lf 14564139161) (lf 125355869110316) (lf 14564139161) (lf 14564139161)) (node (lf 97322144410151951708749891) (lf 8043708257722201391158) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6510338141) (lf 7010456380421731205134) (lf 6510338141) (lf 6510338141)) (node (lf 3457325) (lf 8191327234213792120864) (lf 3457325) (lf 3457325))) (node (node (lf 30239724216359) (lf 125358016593996) (lf 30239724216359) (lf 30239724216359)) (node (lf 8043708269824413548682) (lf 113257214541902) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500755045) (lf 8560289127390813863950) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539287) (lf 8191246178216592326704) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1253521) (lf 12483338298) (lf 8560289168072744091736) (lf 1253521)) (node (lf 97318323159184) (lf 9150503889449974857772) (lf 97318323159184) (lf 97318323159184)) (node (lf 51132995510293) (lf 1135032458745348196) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007667) (lf 6936723451720333836310) (lf 1007667) (lf 1007667))) (node (node (lf 1543675923) (lf 112159112429644) (lf 1543675923) (lf 1543675923)) (node (lf 104466155389082) (lf 819754093865517108) (lf 104466155389082) (lf 104466155389082)) (node (lf 51133398294605) (lf 6936714439023520940044) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389599345) (lf 8191183115727181119514) (lf 8389599345) (lf 8389599345))) (node (node (lf 6375612439) (lf 15435874350) (lf 6375612439) (lf 6375612439)) (node (lf 56630687948871) (lf 9150620988537844842550) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510223393) (lf 8191075022739054264334) (lf 6510223393) (lf 6510223393)) (node (lf 3522871) (lf 8560136017098110894116) (lf 3522871) (lf 3522871))) (node (node (lf 3288670245) (lf 14362001492) (lf 3288670245) (lf 3288670245)) (node (lf 121509793800333) (lf 9298276019115222040654) (lf 121509793800333) (lf 121509793800333)) (node (lf 1117020816129425608) (lf 6493992585651732906004) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375461) (lf 8560145035292481929272) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 8191237177614407335996) (lf 1204357)) (node (lf 3959808043) (lf 14630649946) (lf 3959808043) (lf 3959808043)) (node (lf 131405666967751) (lf 1144052852273938516) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958091) (lf 8191201126827155750932) (lf 1958091) (lf 1958091))) (node (node (lf 13624369291) (lf 16644087928) (lf 13624369291) (lf 13624369291)) (node (lf 103366241058964) (lf 819754091852234798) (lf 103366241058964) (lf 103366241058964)) (node (lf 122609976533143) (lf 936845486160740400) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089175) (lf 7010609507207108591638) (lf 2089175) (lf 2089175))) (node (node (lf 5838921751) (lf 1135026961791287386) (lf 5838921751) (lf 5838921751)) (node (lf 69823216705591) (lf 1116991671688134708) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338139) (lf 8191345237617185357836) (lf 6510338139) (lf 6510338139)) (node (lf 3326217) (lf 8560289133987883630618) (lf 3326217) (lf 3326217))) (node (node (lf 15100813465) (lf 112162400469046) (lf 15100813465) (lf 15100813465)) (node (lf 5973286981) (lf 1144016568390123578) (lf 5973286981) (lf 5973286981)) (node (lf 811043) (lf 6936804512115580141582) (lf 811043) (lf 811043)) (node (lf 3342661) (lf 8191210143922015158310) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1155205) (lf 3449251) (lf 8191237178713918963774) (lf 1155205)) (node (lf 97318390292621) (lf 136354877866086) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092016033906830) (lf 9298276023513268551766) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676941) (lf 6051225692985136201750) (lf 15906676941) (lf 15906676941))) (node (node (lf 43433863536651) (lf 94565516541959) (lf 43433863536651) (lf 43433863536651)) (node (lf 1515577) (lf 1117004865827602478) (lf 1515577) (lf 1515577)) (node (lf 136904298930377) (lf 5682236762817187397644) (lf 136904298930377) (lf 136904298930377)) (node (lf 136904768684216) (lf 8117504223624242528278) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 3825475609) (lf 1135043454465704056) (lf 3825475609) (lf 3825475609)) (node (lf 12819308705) (lf 9371972909123995729972) (lf 12819308705) (lf 12819308705)) (node (lf 140202833862875) (lf 6936651389728249266190) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277089) (lf 8117414157129253093408) (lf 3277089) (lf 3277089))) (node (node (lf 99517413499043) (lf 119859250413626) (lf 99517413499043) (lf 99517413499043)) (node (lf 5302231115) (lf 9298167931624653324364) (lf 5302231115) (lf 5302231115)) (node (lf 13208364209916567371846) (lf 7674728318260832927758) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3178833) (lf 7231979457584931782704) (lf 3178833) (lf 3178833)))) (node (node (node (lf 598033) (lf 3506559) (lf 8560226106682844512324) (lf 598033)) (node (lf 34637904994319) (lf 8043591158634331406380) (lf 34637904994319) (lf 34637904994319)) (node (lf 8265082710607389065360) (lf 8486529217773582450784) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114718415) (lf 7674566193072293806102) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219409) (lf 1116992772072472630) (lf 5436219409) (lf 5436219409)) (node (lf 34638710399003) (lf 1135030259721961518) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610379350219) (lf 8559964867118130970636) (lf 122610379350219) (lf 122610379350219)) (node (lf 2089087) (lf 8117288053041151606810) (lf 2089087) (lf 2089087))) (node (node (lf 120409073868947) (lf 138550008840236) (lf 120409073868947) (lf 120409073868947)) (node (lf 1613893) (lf 963870381587464246) (lf 1613893) (lf 1613893)) (node (lf 6510338129) (lf 8117261024846317568014) (lf 6510338129) (lf 6510338129)) (node (lf 3457327) (lf 6789194542823244169252) (lf 3457327) (lf 3457327))) (node (node (lf 88859811120682653817520134) (lf 138552156323916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140365) (lf 8043744299713359953998) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454227529) (lf 6493929535256949604372) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277145) (lf 8191327243009885143088) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1646745) (lf 13690830855) (lf 1646745) (lf 1646745)) (node (lf 1482805) (lf 981879282807242796) (lf 1482805) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 9372081023002843512934) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13651140117477859147826) (lf 8117315072439892623382) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 10403094675) (lf 1144026463994478599) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860077) (lf 9371765743541136310324) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057749) (lf 7231916387398939181068) (lf 68725987057749) (lf 68725987057749)) (node (lf 1729451534465302624) (lf 7231979445490303877146) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 1812127759) (lf 17046683694) (lf 1812127759) (lf 1812127759)) (node (lf 98531217821735768159698950) (lf 9372062982216054931510) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025179345) (lf 7674584203072756809742) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277113) (lf 8191291207615796346916) (lf 3277113) (lf 3277113))) (node (node (lf 7046832169) (lf 15435874388) (lf 7046832169) (lf 7046832169)) (node (lf 8707800064226900869260) (lf 1135024762163740756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1117020816129196200) (lf 6789149498030877360148) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3506533) (lf 8191291218610912624696) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 7969930291925018607676) (lf 1204359)) (node (lf 12550758539) (lf 125359358771296) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967695) (lf 9371927891819419615318) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 8117423157731438084116) (lf 1941613) (lf 1941613))) (node (node (lf 9887797105876965343236) (lf 16912539772) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339772698647) (lf 963870381587218478) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 882808887701962812) (lf 53332287348821) (lf 53332287348821)) (node (lf 1761463) (lf 8117414151631694954518) (lf 1761463) (lf 1761463))) (node (node (lf 963853893275631750) (lf 1035953267547095140) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228309039) (lf 9150548929844295155764) (lf 4228309039) (lf 4228309039)) (node (lf 52232909938767) (lf 5903624714399380570126) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260685) (lf 8191093047033168429088) (lf 3260685) (lf 3260685))) (node (node (lf 11208532131) (lf 119858981978166) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 9298086866831360507980) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076773038304280644) (lf 8191183109130111352846) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293511) (lf 8560262118987189125158) (lf 3293511) (lf 3293511)))) (node (node (node (lf 122887) (lf 3375485) (lf 7969930293024530235454) (lf 122887)) (node (lf 103915728511117) (lf 16912449648) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192783) (lf 8486511200076538052698) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906480301) (lf 7231817313704694988822) (lf 15906480301) (lf 15906480301))) (node (node (lf 113259362508934) (lf 1144008871808172039) (lf 113259362508934) (lf 113259362508934)) (node (lf 11511308765289616048152) (lf 113257214492718) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117015867454570648) (lf 7674485122781442850828) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1007675) (lf 8191327228716233981974) (lf 1007675) (lf 1007675))) (node (node (lf 10805780631) (lf 100067101294636) (lf 10805780631) (lf 10805780631)) (node (lf 12685025441) (lf 1144013269855240244) (lf 12685025441) (lf 12685025441)) (node (lf 122610245099727) (lf 7674521152677973508110) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260709) (lf 7969849211738563002400) (lf 3260709) (lf 3260709))) (node (node (lf 125906229469349) (lf 12483166266) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893214411) (lf 9298194953222417596492) (lf 13893214411) (lf 13893214411)) (node (lf 131407277777063) (lf 8560181040999756775438) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375445) (lf 8117423173124600873008) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760605869320014184452) (lf 11543085061) (lf 8117504250012521594950) (lf 79791760605869320014184452)) (node (lf 91277957943850287122137102) (lf 9297969755648862617644) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1008921229187940496) (lf 9298194964217533874272) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7584161873) (lf 8560009908611962896406) (lf 7584161873) (lf 7584161873))) (node (node (lf 14026940559) (lf 918836587491065914) (lf 14026940559) (lf 14026940559)) (node (lf 94905178115550791936065562) (lf 1135033558256893998) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122060556427418) (lf 8191048000041778364428) (lf 122060556427418) (lf 122060556427418)) (node (lf 17114587327) (lf 6789149501329412243482) (lf 17114587327) (lf 17114587327))) (node (node (lf 119859250946194) (lf 12482723886) (lf 119859250946194) (lf 119859250946194)) (node (lf 97926681115941660810297348) (lf 9150548930943806783542) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510321753) (lf 6493974567954688507918) (lf 6510321753) (lf 6510321753)) (node (lf 3375413) (lf 8117360116132747804708) (lf 3375413) (lf 3375413))) (node (node (lf 1035920284480454790) (lf 119860592590926) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939107644646129676) (lf 981897975981359182) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108807751456828358694338600) (lf 7674521155976508391444) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391835) (lf 7010609525898806263864) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1006739467) (lf 688135) (lf 1006739467) (lf 1006739467)) (node (lf 33538930286629) (lf 8265105209906579554348) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775720983) (lf 9372081032898448162936) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121131061) (lf 6936768487716607623190) (lf 8121131061) (lf 8121131061))) (node (node (lf 46732801122323) (lf 1135020364721520718) (lf 46732801122323) (lf 46732801122323)) (node (lf 16980091067) (lf 9297996781644673400884) (lf 16980091067) (lf 16980091067)) (node (lf 12839492374438441812044) (lf 8560081960708442816524) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 3195139) (lf 8191210137324945391642) (lf 3195139) (lf 3195139))) (node (node (lf 6375563279) (lf 113261777895476) (lf 6375563279) (lf 6375563279)) (node (lf 127008023109831) (lf 9150512904345811009594) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709890961569) (lf 6936723447322287325198) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440955) (lf 8117360117232259432486) (lf 3440955) (lf 3440955))) (node (node (lf 12416524455) (lf 17046683732) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 119854284357716) (lf 1695823) (lf 1695823)) (node (lf 892971) (lf 6936768486617095995412) (lf 892971) (lf 892971)) (node (lf 3424615) (lf 8560280143281303289912) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335443) (lf 3424627) (lf 8191327249606954909756) (lf 1335443)) (node (lf 33538393350181) (lf 138553498501216) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609439662223) (lf 9371954913417183887446) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584194605) (lf 8560181044298291658772) (lf 7584194605) (lf 7584194605))) (node (node (lf 918813498284261508) (lf 17046757502) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11437260579116744491030) (lf 1116992771199516718) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103971162662587912732344344) (lf 990895278759051324) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121032761) (lf 7969849206241004863510) (lf 8121032761) (lf 8121032761))) (node (node (lf 1253401) (lf 1135032459349426276) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 9371927873127721943092) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 8191020979543525720078) (lf 6376087631) (lf 6376087631)) (node (lf 3293461) (lf 8117360113933724549152) (lf 3293461) (lf 3293461))) (node (node (lf 1351717) (lf 12214730806) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 1144026463994544204) (lf 15638012103) (lf 15638012103)) (node (lf 130307766132901) (lf 8191201123528620867598) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440973) (lf 7010591507102250238000) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1171591) (lf 3473789) (lf 8117540274411494113342) (lf 1171591)) (node (lf 6936768500368374268044) (lf 139654889193596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553901350691461298454544) (lf 1035947768579670106) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584210991) (lf 8117261029244364079126) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731791) (lf 136348368306222) (lf 2214731791) (lf 2214731791)) (node (lf 12416622761) (lf 138546787287086) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 7231790286609372577804) (lf 1794139) (lf 1794139)) (node (lf 8389369917) (lf 8560289131788860375062) (lf 8389369917) (lf 8389369917))) (node (node (lf 12416393365) (lf 11543412780) (lf 12416393365) (lf 12416393365)) (node (lf 104466222547104) (lf 9371783759039157452854) (lf 104466222547104) (lf 104466222547104)) (node (lf 1008928926708973774) (lf 8559964868217642598414) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211559) (lf 8117504229121800667168) (lf 3211559) (lf 3211559))) (node (node (lf 8412526037914533249156) (lf 13690896460) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893198019) (lf 9298276018015710412876) (lf 13893198019) (lf 13893198019)) (node (lf 131407143297191) (lf 8560226076996030562318) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408215) (lf 7969876242132420296752) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1187973) (lf 12080701492) (lf 8191345275000580702288) (lf 1187973)) (node (lf 11215841098488869093392) (lf 9150404810258172526636) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51132995624981) (lf 1144037459111051360) (lf 51132995624981) (lf 51132995624981)) (node (lf 111225344864161882050265136) (lf 7010501420816051503126) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 11879587985) (lf 927853682350473292) (lf 11879587985) (lf 11879587985)) (node (lf 104466222637226) (lf 1135043453861691438) (lf 104466222637226) (lf 104466222637226)) (node (lf 1810525) (lf 7305631306099873546252) (lf 1810525) (lf 1810525)) (node (lf 8523849825) (lf 8191147086930162090010) (lf 8523849825) (lf 8523849825))) (node (node (lf 4228128795) (lf 14362001454) (lf 4228128795) (lf 4228128795)) (node (lf 1026930679425286276) (lf 9298140897932261146678) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6510321697) (lf 7231844330904412749838) (lf 6510321697) (lf 6510321697)) (node (lf 3522869) (lf 7010591500505180471332) (lf 3522869) (lf 3522869))) (node (node (lf 2751782949) (lf 13825343566) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323589) (lf 9150621001731984375886) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835915977) (lf 6051252713483388846100) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539291) (lf 7674701319752812838968) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9597722763) (lf 15301640197) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 9371927868729675431980) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12617996333166656897046) (lf 936830092997951508) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 7852564565) (lf 8191147084731138834454) (lf 7852564565) (lf 7852564565))) (node (node (lf 10182981059645284720644) (lf 138547391594580) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12685058221) (lf 8043699249423435006004) (lf 12685058221) (lf 12685058221)) (node (lf 139103322218701) (lf 8117423153333391573004) (lf 139103322218701) (lf 139103322218701)) (node (lf 3514795) (lf 7969930273233320935450) (lf 3514795) (lf 3514795))) (node (node (lf 6375858199) (lf 123157382692916) (lf 6375858199) (lf 6375858199)) (node (lf 8486466157489772093574) (lf 9150548933142830039098) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8302034753247350751392) (lf 8191102044336818536462) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3350935) (lf 7674674288259443916838) (lf 3350935) (lf 3350935))) (node (node (lf 15637749925) (lf 126458199326806) (lf 15637749925) (lf 15637749925)) (node (lf 52232238784527) (lf 1144037459110920276) (lf 52232238784527) (lf 52232238784527)) (node (lf 909355) (lf 8191147083631627206676) (lf 909355) (lf 909355)) (node (lf 3178857) (lf 7674701321951836094524) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 286731) (lf 3359083) (lf 7674728343549600366652) (lf 286731)) (node (lf 3154485291) (lf 123159932829786) (lf 3154485291) (lf 3154485291)) (node (lf 122609573945547) (lf 139646433362004) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958125) (lf 7674692292762348781588) (lf 1958125) (lf 1958125))) (node (node (lf 11476787339) (lf 917511) (lf 11476787339) (lf 11476787339)) (node (lf 103366442524836) (lf 1144008871808729132) (lf 103366442524836) (lf 103366442524836)) (node (lf 14564384967) (lf 846766896543399972) (lf 14564384967) (lf 14564384967)) (node (lf 2040023) (lf 8117396137233185439766) (lf 2040023) (lf 2040023))) (node (node (lf 98966248267908) (lf 1135024762768031830) (lf 98966248267908) (lf 98966248267908)) (node (lf 1564735) (lf 981883680853753908) (lf 1564735) (lf 1564735)) (node (lf 138553499295948) (lf 8191291194421656813580) (lf 138553499295948) (lf 138553499295948)) (node (lf 3227913) (lf 8191327230915257237530) (lf 3227913) (lf 3227913))) (node (node (lf 10551960982613441822734) (lf 138550545711156) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 5973286983) (lf 9371954898024021098554) (lf 5973286983) (lf 5973286983)) (node (lf 827491) (lf 8117360104038119899150) (lf 827491) (lf 827491)) (node (lf 3227973) (lf 7674701309857208188966) (lf 3227973) (lf 3227973)))) (node (node (node (lf 172037) (lf 3375481) (lf 7674728344649111994430) (lf 172037)) (node (lf 90673421238057828838834188) (lf 138553766936676) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781587041621250719886) (lf 9298194958719975735382) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389500973) (lf 8191345242015231868948) (lf 8389500973) (lf 8389500973))) (node (node (lf 3154255887) (lf 981879282806915079) (lf 3154255887) (lf 3154255887)) (node (lf 12416639127) (lf 1116994970222805038) (lf 12416639127) (lf 12416639127)) (node (lf 136904298930391) (lf 972891875365814352) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712016057) (lf 8191237156723686408214) (lf 16712016057) (lf 16712016057))) (node (node (lf 2214797333) (lf 138546787516421) (lf 2214797333) (lf 2214797333)) (node (lf 12819341489) (lf 9371954894725486215220) (lf 12819341489) (lf 12819341489)) (node (lf 8523604047) (lf 6124994650483552600078) (lf 8523604047) (lf 8523604047)) (node (lf 3522847) (lf 8560118000500578123808) (lf 3522847) (lf 3522847))) (node (node (lf 88255274414891845003001860) (lf 113262180548666) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638077641) (lf 9298140910026889052236) (lf 15638077641) (lf 15638077641)) (node (lf 129757741613220) (lf 8191210130727875624974) (lf 129757741613220) (lf 129757741613220)) (node (lf 3457359) (lf 7674692308155511570480) (lf 3457359) (lf 3457359)))) (node (node (node (lf 204805) (lf 3408255) (lf 7674737355146901635140) (lf 204805)) (node (lf 8707709976289488437388) (lf 1116987273641312300) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556937) (lf 9298276025712291807322) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735087) (lf 6936696430122569564182) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957261) (lf 1135006070465789957) (lf 5435957261) (lf 5435957261)) (node (lf 16711622809) (lf 1117012562409111598) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357895706) (lf 7010438364923710062604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980345020) (lf 7231844337501482516506) (lf 16980345020) (lf 16980345020))) (node (node (lf 7969822190145161576596) (lf 126455380754476) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13356277955) (lf 8265069186607118663734) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 7231817309306648477710) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 8191345248612301635616) (lf 3522861) (lf 3522861))) (node (node (lf 56628003282983) (lf 126457528238156) (lf 56628003282983) (lf 56628003282983)) (node (lf 1679437) (lf 1117005965339295822) (lf 1679437) (lf 1679437)) (node (lf 66528037642343) (lf 5682272796012252938260) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178841) (lf 7969930285327948841008) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1384593) (lf 12483354682) (lf 8560289170271767347292) (lf 1384593)) (node (lf 3691421747) (lf 9371864818334892130348) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632900) (lf 9298276031209849946212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811091) (lf 7010510428015306260502) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 112157702848519) (lf 1812111379) (lf 1812111379)) (node (lf 1548349) (lf 8264961099116549947444) (lf 1548349) (lf 1548349)) (node (lf 68725718605909) (lf 8191093036038052151308) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389599329) (lf 8560117997202043240474) (lf 8389599329) (lf 8389599329))) (node (node (lf 4228128783) (lf 917550) (lf 4228128783) (lf 4228128783)) (node (lf 98530627489893313900199942) (lf 9298194941127789690934) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025212121) (lf 8560009904213916385294) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178809) (lf 8191210142822503530532) (lf 3178809) (lf 3178809))) (node (node (lf 3825541157) (lf 14630469716) (lf 3825541157) (lf 3825541157)) (node (lf 130305886822541) (lf 9372062995410194464846) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117020816129425576) (lf 6936714443421567451156) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3391845) (lf 7674737348549831868472) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1335429) (lf 3506539) (lf 8560172059089269456956) (lf 1335429)) (node (lf 11611234467) (lf 136354072559706) (lf 11611234467) (lf 11611234467)) (node (lf 114912858267791) (lf 8265123247394833252438) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958059) (lf 7231979442191768993812) (lf 1958059) (lf 1958059))) (node (node (lf 1155085) (lf 16644104312) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 1135006070465789998) (lf 1499191) (lf 1499191)) (node (lf 14430036119) (lf 846777891659677752) (lf 14430036119) (lf 14430036119)) (node (lf 2089143) (lf 7305757412386998288406) (lf 2089143) (lf 2089143))) (node (node (lf 84023517546404981246148614) (lf 123154228707424) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228341807) (lf 1144013269855010868) (lf 4228341807) (lf 4228341807)) (node (lf 6510338135) (lf 8560280119092047478796) (lf 6510338135) (lf 6510338135)) (node (lf 3178765) (lf 6789140497428692369440) (lf 3178765) (lf 3178765))) (node (node (lf 15100813457) (lf 113261912113206) (lf 15100813457) (lf 15100813457)) (node (lf 7047028805) (lf 9298276008120105762874) (lf 7047028805) (lf 7047028805)) (node (lf 1876069) (lf 7010591488410552565774) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 8560145025396877279270) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1220741) (lf 3473785) (lf 8560172060188781084734) (lf 1220741)) (node (lf 95119232770189) (lf 138553901154406) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 9372062999808240975958) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 6493947550754970746902) (lf 15906676909) (lf 15906676909))) (node (node (lf 5301985295) (lf 1116987274514333740) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136309) (lf 1135019264605519918) (lf 66524279136309) (lf 66524279136309)) (node (lf 136904298930329) (lf 5903597691702104670220) (lf 136904298930329) (lf 136904298930329)) (node (lf 1024123) (lf 8191291199919214952470) (lf 1024123) (lf 1024123))) (node (node (lf 5972959257) (lf 1144052852273938437) (lf 5972959257) (lf 5972959257)) (node (lf 12819243169) (lf 1035926877858742324) (lf 12819243169) (lf 12819243169)) (node (lf 123710025162959) (lf 7010438366023221690382) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293473) (lf 8191201133424225517600) (lf 3293473) (lf 3293473))) (node (node (lf 125905692565667) (lf 123157785346106) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107537483) (lf 9371954907919625748556) (lf 6107537483) (lf 6107537483)) (node (lf 13208364209916567371814) (lf 8191237152325639897102) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3211601) (lf 7305766433879904206896) (lf 3211601) (lf 3211601)))) (node (node (node (lf 335897) (lf 3539327) (lf 8560262135479863541828) (lf 335897)) (node (lf 34637770711055) (lf 8264952087519248678956) (lf 34637770711055) (lf 34637770711055)) (node (lf 941365585509941392) (lf 1026943867859796064) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 139654017630414) (lf 7969714098252183502870) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 9731956877) (lf 1135007169977434117) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550665770) (lf 1144037459110920238) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610379350171) (lf 5903651734897633214476) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523735103) (lf 8191075029336124031002) (lf 8523735103) (lf 8523735103))) (node (node (lf 120409073868939) (lf 139649520484396) (lf 120409073868939) (lf 120409073868939)) (node (lf 55531042086981) (lf 981884780365381686) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 8191048001141289992206) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522863) (lf 6936768495413189017636) (lf 3522863) (lf 3522863))) (node (node (lf 88859811120685952352403462) (lf 139651667968076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132458639373) (lf 9150548944137946316878) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129454227497) (lf 6789077440436839301140) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293529) (lf 8191345257408394657840) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1646761) (lf 13825515598) (lf 1646761) (lf 1646761)) (node (lf 33538661834789) (lf 94565516869676) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762974726248130400518164) (lf 1135043453861691504) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389599349) (lf 8191102048734865047574) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403111059) (lf 113258624057422) (lf 10403111059) (lf 10403111059)) (node (lf 68723570810925) (lf 7527109350565335220276) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725987057741) (lf 7674638245168773726220) (lf 68725987057741) (lf 68725987057741)) (node (lf 1729451534465237088) (lf 7674701303260138422298) (lf 1729451534465237088) (lf 1729451534465237088))) (node (node (lf 4228079639) (lf 100067638165556) (lf 4228079639) (lf 4228079639)) (node (lf 118210990497987) (lf 9372080996614564446262) (lf 118210990497987) (lf 118210990497987)) (node (lf 123710025179297) (lf 8191093037137563779086) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309881) (lf 8191327236412815376420) (lf 3309881) (lf 3309881))) (node (node (lf 7046897705) (lf 917588) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898132620) (lf 1144031961552699476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1117020815994978472) (lf 7010510426915794632724) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3539301) (lf 8191327247407931654200) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 8191291220809935880252) (lf 1204363)) (node (lf 1417261) (lf 126458870415456) (lf 1417261) (lf 1417261)) (node (lf 122609439695047) (lf 8412724221582542372950) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194661) (lf 8191210134026410508308) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000834017446539126980612) (lf 17046683653) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307581975) (lf 1008906378532012078) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 891816086956720188) (lf 66526426882133) (lf 66526426882133)) (node (lf 1144050660230742198) (lf 8191201127926667378710) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 7896026202252887867526) (lf 125353251962980) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 69823216672815) (lf 8265123228703135580212) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451415) (lf 6936642382528994508814) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178773) (lf 6789149504627947126816) (lf 3178773) (lf 3178773))) (node (node (lf 11476967587) (lf 123157516910646) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 981896874993287244) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076773038304280612) (lf 8560117990604973473806) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342663) (lf 8191345251910836518950) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 3391869) (lf 8117504245614475083838) (lf 188423)) (node (lf 130304812916909) (lf 17046683760) (lf 130304812916909) (lf 130304812916909)) (node (lf 62128917192781) (lf 1008926170815397978) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211047) (lf 7305604289999667413014) (lf 7584211047) (lf 7584211047))) (node (node (lf 113259295359110) (lf 9060384814) (lf 113259295359110) (lf 113259295359110)) (node (lf 12416639157) (lf 1117005965339246638) (lf 12416639157) (lf 12416639157)) (node (lf 1117012018962432152) (lf 8190993956846249820172) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2072701) (lf 8560262110191096102934) (lf 2072701) (lf 2072701))) (node (node (lf 12416393367) (lf 102266124582956) (lf 12416393367) (lf 12416393367)) (node (lf 12416589985) (lf 9372080995515052818484) (lf 12416589985) (lf 12416589985)) (node (lf 140202699612375) (lf 7969669057857863204878) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309861) (lf 8191210140623480274976) (lf 3309861) (lf 3309861))) (node (node (lf 125906229502117) (lf 136351925076026) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980291) (lf 9371981929517390020684) (lf 13758980291) (lf 13758980291)) (node (lf 15638257863) (lf 7969930266636251168782) (lf 15638257863) (lf 15638257863)) (node (lf 3424597) (lf 8191210149419573297200) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1187975) (lf 11543814188) (lf 8191327255104513048646) (lf 1187975)) (node (lf 91277957943849737030778894) (lf 9371756731943835041836) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5839167571) (lf 9371981940512506298464) (lf 5839167571) (lf 5839167571)) (node (lf 7584161841) (lf 6493992586751244533782) (lf 7584161841) (lf 7584161841))) (node (node (lf 10805715085) (lf 102263507779642) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124557991190806554) (lf 136347495825454) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 999920078253801626) (lf 6125039685380314759180) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 140203706269886) (lf 7010555466210603302938) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 119859250946186) (lf 13690830894) (lf 119859250946186) (lf 119859250946186)) (node (lf 125907840344261) (lf 9298122883533751631926) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332555800609) (lf 6789122473134578204686) (lf 53332555800609) (lf 53332555800609)) (node (lf 3424565) (lf 8191147092427720228900) (lf 3424565) (lf 3424565))) (node (node (lf 8486322021408760414342) (lf 123159127523406) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510062301387) (lf 9150566958536455831630) (lf 121510062301387) (lf 121510062301387)) (node (lf 108807751488355205353373736) (lf 8191029990041315360788) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440987) (lf 7969840217733447778360) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1812045835) (lf 14362386518) (lf 1812045835) (lf 1812045835)) (node (lf 33538930286613) (lf 9150548925446248644652) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106488855) (lf 846753702403866636) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 7010555464011580047382) (lf 8389566565) (lf 8389566565))) (node (node (lf 46732801155093) (lf 123154228576340) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916399665325) (lf 9371783757939645825076) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709890977997) (lf 8191183108030599725068) (lf 123709890977997) (lf 123709890977997)) (node (lf 3260675) (lf 8560145018799807512602) (lf 3260675) (lf 3260675))) (node (node (lf 6375858203) (lf 12080283700) (lf 6375858203) (lf 6375858203)) (node (lf 7896134315035445444742) (lf 102262098264122) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709890896033) (lf 7010510423617259749390) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473723) (lf 8191147093527231856678) (lf 3473723) (lf 3473723))) (node (node (lf 15637749927) (lf 119861129461846) (lf 15637749927) (lf 15637749927)) (node (lf 52232238784583) (lf 1135026961187029076) (lf 52232238784583) (lf 52232238784583)) (node (lf 909411) (lf 7010555462912068419604) (lf 909411) (lf 909411)) (node (lf 3457383) (lf 8560289150480558047288) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1597587) (lf 3473779) (lf 8560262131081817030716) (lf 1597587)) (node (lf 26941055082509) (lf 139653010145376) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405532684431) (lf 1026938370301657174) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389501029) (lf 7969930269934786052116) (lf 8389501029) (lf 8389501029))) (node (node (lf 7527046280383705464964) (lf 810742494416699397) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015777091751) (lf 1135007169977434158) (lf 105015777091751) (lf 105015777091751)) (node (lf 103972048106303450790821912) (lf 999902478013808700) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8120901689) (lf 8117423158830949711894) (lf 8120901689) (lf 8120901689))) (node (node (lf 1677910037) (lf 126452763590758) (lf 1677910037) (lf 1677910037)) (node (lf 17114325179) (lf 8412724202890844700724) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 8559955861018387841038) (lf 8523604059) (lf 8523604059)) (node (lf 3326229) (lf 8191147090228696973344) (lf 3326229) (lf 3326229))) (node (node (lf 55528894308389) (lf 136351656640566) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027399365) (lf 8265105227498765598796) (lf 14027399365) (lf 14027399365)) (node (lf 128108474179749) (lf 8560136005003482988558) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457357) (lf 7231952435987167510576) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1237127) (lf 3506557) (lf 8191327250706466537534) (lf 1237127)) (node (lf 8707709976289488486564) (lf 819749693805674540) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553901350691461164236816) (lf 9150621008329054142554) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523735143) (lf 8191048005539336503318) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473615) (lf 136348502523950) (lf 3288473615) (lf 3288473615)) (node (lf 16711622837) (lf 117655261069358) (lf 16711622837) (lf 16711622837)) (node (lf 51133398212635) (lf 8191020978444014092300) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852565098911132447113276) (lf 6493974574551758274586) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14563877013) (lf 117659287601196) (lf 14563877013) (lf 14563877013)) (node (lf 104465954111648) (lf 9150503894947532996662) (lf 104465954111648) (lf 104465954111648)) (node (lf 1144037465621479638) (lf 5903651735997144842254) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3309863) (lf 8191291205416773091360) (lf 3309863) (lf 3309863))) (node (node (lf 8412526040113556504708) (lf 117661435084876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698537163) (lf 9372062994310682837068) (lf 14698537163) (lf 14698537163)) (node (lf 15503777959) (lf 8191327224318187470862) (lf 15503777959) (lf 15503777959)) (node (lf 3424599) (lf 8117450194722365145136) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1253509) (lf 12214902838) (lf 8560280156475442823248) (lf 1253509)) (node (lf 11216124826914660876304) (lf 7527109346167288709164) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 51133264076869) (lf 9372063005305799114848) (lf 51133264076869) (lf 51133264076869)) (node (lf 958563) (lf 8191093041535610290198) (lf 958563) (lf 958563))) (node (node (lf 14027071633) (lf 112155823800325) (lf 14027071633) (lf 14027071633)) (node (lf 104466222637210) (lf 1144050653250650158) (lf 104466222637210) (lf 104466222637210)) (node (lf 53332555817045) (lf 7674566187574735667212) (lf 53332555817045) (lf 53332555817045)) (node (lf 8523817073) (lf 8560081968405024210970) (lf 8523817073) (lf 8523817073))) (node (node (lf 6375612443) (lf 14630469678) (lf 6375612443) (lf 6375612443)) (node (lf 1026932878448541828) (lf 8486511180285328752694) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6510288977) (lf 7674566188674247294990) (lf 6510288977) (lf 6510288977)) (node (lf 3408183) (lf 7010609514903689986084) (lf 3408183) (lf 3408183))) (node (node (lf 3288670247) (lf 136353267253326) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 9298194954321929224270) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835915945) (lf 6789122476433113088020) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277149) (lf 7969849224932702535736) (lf 3277149) (lf 3277149)))) (node (node (node (lf 10403029131) (lf 15301910628) (lf 10403029131) (lf 10403029131)) (node (lf 93091568025198314593337364) (lf 1008900882047959084) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12617996332616565440534) (lf 846759199962005526) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7852564533) (lf 8560081966206000955414) (lf 7852564533) (lf 7852564533))) (node (node (lf 810731505810817156) (lf 981902375437156438) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16980091061) (lf 8265060178308352278580) (lf 16980091061) (lf 16980091061)) (node (lf 123160135155916) (lf 8191210129628363997196) (lf 123160135155916) (lf 123160135155916)) (node (lf 3547567) (lf 8117504225823265783834) (lf 3547567) (lf 3547567))) (node (node (lf 6375858191) (lf 125356405981236) (lf 6375858191) (lf 6375858191)) (node (lf 8486466157489704943750) (lf 9298122885732774887482) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1013431976714764448) (lf 8560036925811680657422) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3547567) (lf 8117396146029278461990) (lf 3547567) (lf 3547567))) (node (node (lf 12416589993) (lf 14362214486) (lf 12416589993) (lf 12416589993)) (node (lf 52232104501263) (lf 1144039658134208596) (lf 52232104501263) (lf 52232104501263)) (node (lf 811083) (lf 8560081965106489327636) (lf 811083) (lf 811083)) (node (lf 3211625) (lf 7969849227131725791292) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 7969876248729490063420) (lf 77978150488493595035746308)) (node (lf 3020251171) (lf 125358956118106) (lf 3020251171) (lf 3020251171)) (node (lf 114912858300559) (lf 1135043453861691476) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941707) (lf 7969840197942238478356) (lf 1941707) (lf 1941707))) (node (node (lf 13624270987) (lf 1106032) (lf 13624270987) (lf 13624270987)) (node (lf 103366442524820) (lf 9372062976718496792620) (lf 103366442524820) (lf 103366442524820)) (node (lf 119311441649815) (lf 846767996055027750) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039991) (lf 8191183113528157863958) (lf 2039991) (lf 2039991))) (node (node (lf 1237015) (lf 1026940570734198874) (lf 1237015) (lf 1237015)) (node (lf 34638576148527) (lf 1008905279020630068) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 8560226075896518934540) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 8191345245313766752282) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 139650057355316) (lf 1318945) (lf 1318945)) (node (lf 7047028807) (lf 1116994970223247418) (lf 7047028807) (lf 7047028807)) (node (lf 843875) (lf 8191147080333092323342) (lf 843875) (lf 843875)) (node (lf 3260741) (lf 7969849215037097885734) (lf 3260741) (lf 3260741)))) (node (node (node (lf 303109) (lf 3408249) (lf 7969876249829001691198) (lf 303109)) (node (lf 97318390292645) (lf 139653278580836) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297806) (lf 1135024762163953750) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315497005) (lf 8560280123490093989908) (lf 7315497005) (lf 7315497005))) (node (node (lf 43433863553039) (lf 1026915279751708677) (lf 43433863553039) (lf 43433863553039)) (node (lf 12282290327) (lf 1135009369000722478) (lf 12282290327) (lf 12282290327)) (node (lf 136903762043081) (lf 999913473130086480) (lf 136903762043081) (lf 136903762043081)) (node (lf 16711884985) (lf 8191246163922941165590) (lf 16711884985) (lf 16711884985))) (node (node (lf 3825410069) (lf 138547391594608) (lf 3825410069) (lf 3825410069)) (node (lf 12819341473) (lf 8486529193584326639668) (lf 12819341473) (lf 12819341473)) (node (lf 123710025195735) (lf 6493929531958414721038) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211553) (lf 7231970441589584003104) (lf 3211553) (lf 3211553))) (node (node (lf 95119098552483) (lf 12482936890) (lf 95119098552483) (lf 95119098552483)) (node (lf 15638143177) (lf 8486511192379956658252) (lf 15638143177) (lf 15638143177)) (node (lf 1892455) (lf 8560145012202737745934) (lf 1892455) (lf 1892455)) (node (lf 3490127) (lf 8191201142220318539824) (lf 3490127) (lf 3490127)))) (node (node (node (lf 335877) (lf 3441023) (lf 8191246189211708604484) (lf 335877)) (node (lf 34637904994343) (lf 810742496564248620) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709085556881) (lf 9372063002007264231514) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449731119) (lf 7010483406417541988374) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288604689) (lf 1135006071070359604) (lf 3288604689) (lf 3288604689)) (node (lf 9150418326558640242840) (lf 1135026961187029038) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 104576584816600607743361050) (lf 7674521151578461880332) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 139104060407996) (lf 7674566195271317061658) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 1269787) (lf 11543642156) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 9150512902146787754038) (lf 13624713411) (lf 13624713411)) (node (lf 6510338137) (lf 7674539167076483022862) (lf 6510338137) (lf 6510338137)) (node (lf 3408175) (lf 8560289137286418513952) (lf 3408175) (lf 3408175))) (node (node (lf 56628540203047) (lf 13691125836) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132727140421) (lf 1135020364117213262) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454243913) (lf 5903633724897170210836) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211609) (lf 8117504237917893689392) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1646737) (lf 13690830853) (lf 1646737) (lf 1646737)) (node (lf 3959857203) (lf 8265069181109560524844) (lf 3959857203) (lf 3959857203)) (node (lf 102762089264516544363790356) (lf 1135033558256975974) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 811059) (lf 7305658333195195957270) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 1135019265209892940) (lf 1812127763) (lf 1812127763)) (node (lf 33539064504365) (lf 819754095744565300) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605901) (lf 7010510422517748121612) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389533793) (lf 7010609509406131847194) (lf 8389533793) (lf 8389533793))) (node (node (lf 6375612431) (lf 16643981358) (lf 6375612431) (lf 6375612431)) (node (lf 98531217785703672605851654) (lf 1135007169977909302) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025212113) (lf 6936714440123032567822) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211577) (lf 8191237164420267802660) (lf 3211577) (lf 3211577))) (node (node (lf 7046766629) (lf 15033172052) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132676) (lf 9372081009808703979598) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1049465172316979368) (lf 7010501419716539875348) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3424613) (lf 8191246182614638837816) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1597573) (lf 3539307) (lf 7969885255928744820796) (lf 1597573)) (node (lf 12550774955) (lf 138553095848026) (lf 12550774955) (lf 12550774955)) (node (lf 131406606508239) (lf 981902374027870294) (lf 131406606508239) (lf 131406606508239)) (node (lf 1663147) (lf 7674701299961603538964) (lf 1663147) (lf 1663147))) (node (node (lf 42334217707533) (lf 16912523388) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638441930791) (lf 837769590141796398) (lf 34638441930791) (lf 34638441930791)) (node (lf 999917878962077846) (lf 972878681226281016) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1892567) (lf 7674692293861860409366) (lf 1892567) (lf 1892567))) (node (node (lf 118207768879251) (lf 1117015861816655968) (lf 118207768879251) (lf 118207768879251)) (node (lf 69823216705583) (lf 8265105214304626065460) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338127) (lf 5534689832924518449166) (lf 6510338127) (lf 6510338127)) (node (lf 3195149) (lf 6936714450018637217824) (lf 3195149) (lf 3195149))) (node (node (lf 123156108083344) (lf 12214501430) (lf 123156108083344) (lf 123156108083344)) (node (lf 5973352521) (lf 9372080998813587701818) (lf 5973352521) (lf 5973352521)) (node (lf 59930430971941) (lf 7305739393590442262542) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211591) (lf 8191291208715307974694) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1351813) (lf 3187075) (lf 8117459209618201296958) (lf 1351813)) (node (lf 97318390243469) (lf 139653412798566) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412365) (lf 9372081014206750490710) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484301) (lf 6936669408524805292054) (lf 16980484301) (lf 16980484301))) (node (node (lf 79174434898054) (lf 1135001673023848492) (lf 79174434898054) (lf 79174434898054)) (node (lf 11511025036863824265240) (lf 1144026463994478638) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1117015867454570696) (lf 6936615359831718608908) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1040507) (lf 8560226081394077073430) (lf 1040507) (lf 1040507))) (node (node (lf 5973155865) (lf 11543101484) (lf 5973155865) (lf 5973155865)) (node (lf 12685090993) (lf 9298194940028278063156) (lf 12685090993) (lf 12685090993)) (node (lf 140202833862871) (lf 7231799294908138962958) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178789) (lf 8560136014899087638560) (lf 3178789) (lf 3178789))) (node (node (lf 99517413531813) (lf 125356808634426) (lf 99517413531813) (lf 99517413531813)) (node (lf 6107553867) (lf 9371972922318135263308) (lf 6107553867) (lf 6107553867)) (node (lf 13208364209366475784230) (lf 8117459183229922230286) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3260753) (lf 7674701315354766327856) (lf 3260753) (lf 3260753)))) (node (node (node (lf 598041) (lf 3277185) (lf 8191345268403510935620) (lf 598041)) (node (lf 91277957943850287122169894) (lf 8486313016404165951532) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1008921229322190992) (lf 9371972933313251541088) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 62129856913489) (lf 8117288050842128351254) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805715087) (lf 1135007170581987382) (lf 10805715087) (lf 10805715087)) (node (lf 94905178124558541550665754) (lf 126451354222638) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245001371) (lf 6936669403027247153164) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523604031) (lf 8560009910810986151962) (lf 8523604031) (lf 8523604031))) (node (node (lf 102264984453258) (lf 12080021550) (lf 102264984453258) (lf 102264984453258)) (node (lf 97926090784102505085681668) (lf 1116992771199762486) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338081) (lf 8559982882616152113166) (lf 6510338081) (lf 6510338081)) (node (lf 3211569) (lf 7010555471708161441828) (lf 3211569) (lf 3211569))) (node (node (lf 127005875298467) (lf 13825114190) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114947140) (lf 9298122896727891165262) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642313) (lf 6936651393026784149524) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342681) (lf 8560280138883256778800) (lf 3342681) (lf 3342681)))) (node (node (node (lf 7379454317793767374980) (lf 688133) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538661834773) (lf 1135001672419541036) (lf 33538661834773) (lf 33538661834773)) (node (lf 1761367) (lf 1144050653250650224) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 8560036930209727168534) (lf 8121131109) (lf 8121131109))) (node (node (lf 84672462880915) (lf 113258758275150) (lf 84672462880915) (lf 84672462880915)) (node (lf 12685107381) (lf 8264979113515059462196) (lf 12685107381) (lf 12685107381)) (node (lf 68725718556749) (lf 8117360102938608271372) (lf 68725718556749) (lf 68725718556749)) (node (lf 1729451534196801632) (lf 7969849208440028119066) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 6375563287) (lf 102266661453876) (lf 6375563287) (lf 6375563287)) (node (lf 118211393167559) (lf 9371864826031473524794) (lf 118211393167559) (lf 118211393167559)) (node (lf 123710025113761) (lf 8560027918612425900046) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359035) (lf 8560280132286187012132) (lf 3359035) (lf 3359035))) (node (node (lf 11342766245) (lf 16643981396) (lf 11342766245) (lf 11342766245)) (node (lf 8707854107422429315212) (lf 1008926169741606996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893027) (lf 8560036929110215540756) (lf 893027) (lf 893027)) (node (lf 3359079) (lf 8560262128882793775160) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1335435) (lf 3359091) (lf 8560226102284798001212) (lf 1335435)) (node (lf 24741897609229) (lf 15033303136) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813078204559) (lf 1008923971792142422) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389533805) (lf 8560145015501272629268) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887797121270329483268) (lf 17046741118) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11437260579666835947558) (lf 1026920777309929518) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 66526963769431) (lf 936852083230507068) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 7231979443291280621590) (lf 2039929) (lf 2039929))) (node (node (lf 963870386017198214) (lf 125351842578439) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8523341879) (lf 8486484157588052852788) (lf 8523341879) (lf 8523341879)) (node (lf 6376087639) (lf 7010429358823966933006) (lf 6376087639) (lf 6376087639)) (node (lf 3195157) (lf 8560036935707285307424) (lf 3195157) (lf 3195157))) (node (node (lf 11476983971) (lf 125356540198966) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 1008918473160163404) (lf 14027399367) (lf 14027399367)) (node (lf 107598678076771388835266596) (lf 7010609502809062080526) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375437) (lf 8560280133385698639910) (lf 3375437) (lf 3375437)))) (node (node (node (lf 319495) (lf 3416479) (lf 8191291221909447508030) (lf 319495)) (node (lf 130304007577741) (lf 138555109113976) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418129) (lf 9298167939321234718810) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523751535) (lf 7674539171474529533974) (lf 8523751535) (lf 8523751535))) (node (node (lf 1187857) (lf 123154228576302) (lf 1187857) (lf 1187857)) (node (lf 12416639145) (lf 1144027563506122798) (lf 12416639145) (lf 12416639145)) (node (lf 9150593986187843141784) (lf 6051198665889813790732) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8389566557) (lf 8191345243114743496726) (lf 8389566557) (lf 8389566557))) (node (node (lf 14563877015) (lf 112161729380396) (lf 14563877015) (lf 14563877015)) (node (lf 104466222612656) (lf 8264979114614571089974) (lf 104466222612656) (lf 104466222612656)) (node (lf 140202699612367) (lf 8117243010447808053262) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326245) (lf 8560145022098342395936) (lf 3326245) (lf 3326245))) (node (node (lf 6641602578041397330052) (lf 138550948364346) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698520779) (lf 1135019264605814860) (lf 14698520779) (lf 14698520779)) (node (lf 15638257831) (lf 8117504219226196017166) (lf 15638257831) (lf 15638257831)) (node (lf 3473749) (lf 8560145030894435418160) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1253511) (lf 12080021509) (lf 8191345269503022563398) (lf 1253511)) (node (lf 1450033) (lf 6863008545114027376684) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1117015860944175200) (lf 6107603027) (lf 6107603027)) (node (lf 62129454063665) (lf 6789140491931134230550) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456909) (lf 1116994971095728186) (lf 11879456909) (lf 11879456909)) (node (lf 105016045559963) (lf 138546787516462) (lf 105016045559963) (lf 105016045559963)) (node (lf 120960977551514) (lf 6493974566855176880140) (lf 120960977551514) (lf 120960977551514)) (node (lf 8523849849) (lf 7674638252865355120666) (lf 8523849849) (lf 8523849849))) (node (node (lf 2214813719) (lf 13825065006) (lf 2214813719) (lf 2214813719)) (node (lf 918844288368394372) (lf 9371909859828724056118) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6510321745) (lf 6936696425724523053070) (lf 6510321745) (lf 6510321745)) (node (lf 3473717) (lf 8560081973902582349860) (lf 3473717) (lf 3473717))) (node (node (lf 1035927981128999046) (lf 125358150811726) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 114912724082829) (lf 9371927887421373104206) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835916005) (lf 5903651739295679725588) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473755) (lf 8191201146618365050936) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2885787659) (lf 14630469637) (lf 2885787659) (lf 2885787659)) (node (lf 31339638464533) (lf 981879284283686956) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641372183) (lf 846754801915494414) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566549) (lf 7674638250666331865110) (lf 8389566549) (lf 8389566549))) (node (node (lf 10182836929063844724740) (lf 126452897726548) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 139100906021045) (lf 918833285667848244) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103322218715) (lf 8560117989505461846028) (lf 139103322218715) (lf 139103322218715)) (node (lf 3293443) (lf 8191237158922709663770) (lf 3293443) (lf 3293443))) (node (node (lf 4228046863) (lf 117659824472116) (lf 4228046863) (lf 4228046863)) (node (lf 8486430125394151096454) (lf 1144016568389894202) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709622460577) (lf 7305658328797149446158) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506491) (lf 6936804525309719674918) (lf 3506491) (lf 3506491))) (node (node (lf 11879653541) (lf 123159664394326) (lf 11879653541) (lf 11879653541)) (node (lf 44535523106831) (lf 123152819290196) (lf 44535523106831) (lf 44535523106831)) (node (lf 1007727) (lf 7674638249566820237332) (lf 1007727) (lf 1007727)) (node (lf 3506535) (lf 7231979464182001549372) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 1597603) (lf 3506547) (lf 8191345264005464424508) (lf 1597603)) (node (lf 33538393350157) (lf 126459138850916) (lf 33538393350157) (lf 33538393350157)) (node (lf 131406606491791) (lf 9150611998930776129622) (lf 131406606491791) (lf 131406606491791)) (node (lf 7315693645) (lf 8191291198819703324692) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891447050372) (lf 837764092583575557) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015777091735) (lf 1144014369366392878) (lf 105015777091735) (lf 105015777091735)) (node (lf 103972048137830297584074776) (lf 1044938474623098940) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 66527500640313) (lf 8191210135125922136086) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214797335) (lf 1117019160351539302) (lf 2214797335) (lf 2214797335)) (node (lf 17114325175) (lf 8486511179185817124916) (lf 17114325175) (lf 17114325175)) (node (lf 69825364418639) (lf 5682272792713718054926) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293463) (lf 8560081971703559094304) (lf 3293463) (lf 3293463))) (node (node (lf 55528894341157) (lf 138550679928886) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270277) (lf 963882477960216652) (lf 14564270277) (lf 14564270277)) (node (lf 129757943210180) (lf 7674701296663068655630) (lf 129757943210180) (lf 129757943210180)) (node (lf 3490125) (lf 8117396151526836600880) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1368199) (lf 3539325) (lf 8560262132181328658494) (lf 1368199)) (node (lf 8707655931444491223180) (lf 837764092583591980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573325) (lf 9298194960918998990938) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449927759) (lf 8559982887014198624278) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957263) (lf 138546786975749) (lf 5435957263) (lf 5435957263)) (node (lf 136901614280873) (lf 1117010363385823278) (lf 136901614280873) (lf 136901614280873)) (node (lf 52232909840411) (lf 5682272791614206427148) (lf 52232909840411) (lf 52232909840411)) (node (lf 139104127525053) (lf 6789122479731647971354) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12416458905) (lf 119858310889516) (lf 12416458905) (lf 12416458905)) (node (lf 103366442483872) (lf 9298077847537477845046) (lf 103366442483872) (lf 103366442483872)) (node (lf 1144036915530088654) (lf 6493947546356924235790) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3326247) (lf 8560226086891635212320) (lf 3326247) (lf 3326247))) (node (node (lf 8412526040113757855876) (lf 119860458373196) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13893197963) (lf 9372081008709192351820) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 8191345238716696985614) (lf 1908841) (lf 1908841)) (node (lf 3473751) (lf 8191237171017337569328) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1384581) (lf 12214919222) (lf 8560289163674697580624) (lf 1384581)) (node (lf 11879686313) (lf 9371783753541599313964) (lf 11879686313) (lf 11879686313)) (node (lf 51133264076821) (lf 9372081019704308629600) (lf 51133264076821) (lf 51133264076821)) (node (lf 958547) (lf 6494001593950499291158) (lf 958547) (lf 958547))) (node (node (lf 14027202705) (lf 981896874993221637) (lf 14027202705) (lf 14027202705)) (node (lf 855787295844155546) (lf 1144052852273938478) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332555817037) (lf 8191075021639542636556) (lf 53332555817037) (lf 53332555817037)) (node (lf 8523817057) (lf 7010591495007622332442) (lf 8523817057) (lf 8523817057))) (node (node (lf 2214780943) (lf 15033172014) (lf 2214780943) (lf 2214780943)) (node (lf 1026932878649892996) (lf 9298167919530025418806) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332287299617) (lf 7969714093854136991758) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424567) (lf 7231970443788607258660) (lf 3424567) (lf 3424567))) (node (node (lf 3825541159) (lf 138552290541646) (lf 3825541159) (lf 3825541159)) (node (lf 130306960662733) (lf 1135020364117442638) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835899593) (lf 6936696429023057936404) (lf 136904835899593) (lf 136904835899593)) (node (lf 3318163) (lf 8117423177522647384120) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476770955) (lf 15435874309) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025196665124454420) (lf 9298167914032467279916) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881991) (lf 999881587292880918) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852433461) (lf 6936804516513626652694) (lf 7852433461) (lf 7852433461))) (node (node (lf 83572884127876) (lf 117656670568534) (lf 83572884127876) (lf 83572884127876)) (node (lf 16980091053) (lf 918833287546896436) (lf 16980091053) (lf 16980091053)) (node (lf 138553499295962) (lf 8191237151226128269324) (lf 138553499295962) (lf 138553499295962)) (node (lf 3383707) (lf 8191291202118238208026) (lf 3383707) (lf 3383707))) (node (node (lf 10551960982613844508694) (lf 126455917625396) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1646665) (lf 981886980865081402) (lf 1646665) (lf 1646665)) (node (lf 1013431976714698912) (lf 6936768483318561112078) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490115) (lf 8560118003799113007142) (lf 3490115) (lf 3490115))) (node (node (lf 15637815465) (lf 136353804124246) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644900102929465414) (lf 126451354222676) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 811051) (lf 7010591491709087449108) (lf 811051) (lf 811051)) (node (lf 3260777) (lf 8117423179721670639676) (lf 3260777) (lf 3260777)))))))
set_option maxRecDepth 524288 in
private def p28813 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc0ea437980820de21bbc04106ed0dd6020837486f701041bd437d80820df20ebc03f03ad06e601781b8813f00ac04f409b8056026a081c02d020503fe01680fe816b00ec05a5095805a4252089c03d0225045601e8114823300f408c4117807a045a059c03b016502be01d80ae816300ec058409d80560272050c02b014104060168100822300f40885181805a04120dbc02f036d06fe01781be837700bc0dd41bd805e06f21acc03106b10d5e018835686bb00c41ae435b80620d6a1afc03106bd45ce01d9172a2db1ab48b646f18de2001a864c0cb219145fe8aa8254a2fb02bc042917b810e18428bcc52b02a545de266815297df04a40148beea2eb10142b3844a948b18f42d647a78d5e190c20086d1148a1e9a8b9c0d3080e021c05851718c42067c111516f8a22147461b516d8d621abc6245169875610bc200514b8b063b16255914a9c9345a44e54e199c3e346c1fb8e189ab7356c724816b1d8945ae7658e4f02d635828b4c9f109c6283a141c2bd0505459e2c38641038e16b28b2c1272191458e877824e8ebf3d241248d688533042c415875f053145863ab8743902a1d0a8afc1c71ef141de1059076845308a4308515d84ae093a8adc4590a2a130a3d2c8150f492fbe2308beea2b31acc10583070599409e2bb818ea04709ec3f4c7e9102a1d5a74bd027204611d474b51578fce20ac3a051558e961dd284bd0970cd543c6296858084a719040e390f104a537be13b8deea2a720543f451518c7a16aa382c8230e0a014a89cc053227206828a7c7e7105620e28a6c13500dd452e256806e903320dc40c866a97df2fbc07c91438f8e1c5e41887168e9f450c0c4470f8e1e1d3c12e4bf994aa0ba452f4bef871612825d5c053012244fc3814ba58e5206225cbc4e1172d2e8e5f784ef17452e5e27384e5172d2e665d28b991756138c5fc4b9989ba137c5cc4ba5986e2e942748bf4a183430438751498532211c8a3c82b0ebd451633e881b9056206c33547c990461f228a1c7c910461ca28a0c7f50ee91eb63d6913f90621c3a89ec14101b601ba89dc0dd00dd44e639887028e0f128402987070f9505560a1806e82a7055400a8152a26f078c0d051358d6209a40a49083098644ce3bc877d0fb51ef641587bca2631f843d3512f81be01ba896c77d0ef144ae3b087f5902a1fd286ec6b306164372894c6b304d20c241665127a11e20ca873c58721cd449606880b0a247042c14d512186c616aa88fc31b05c5447626d86c4a2370ecc1f35119874201ba88bd11305c144563838052a227183c26b47698e52208c3b4511183f617aa887c7cd0edb1f7c3b6510d88b211ea405c80b0c05442e27b86c49617042c0568182906b19dc58546f98df220d287fd0ff0f791f4642187d0a213084c0a682e0a20f019c882c06b031d440e0858e9ea18f014c86382b2a20303b408c44b3892611ea257c4af00d612ca87fc82b108d20161df83bb004116be2c385ae8fb307d40f785a08dff1bfc40286028df71bec3ec50fd906e1f4a87dc08b02960f0401043b587720ed4010444f889e1f4a87cc01d02a143de3f988468f3b20543ce50f589f6421a859c633216543ce22b84e309811d3631690b28dfb1bf43a650f18b5a43be3a487f390561fca876c20b049d43ae1028259049d41b68368602a1d30bfc85250e786c616ba872c7f5102a1efa871c6d1219a093a870c6030fae205440550df86360b6a86ec2690599436e105826905a9436609b8110a1af435c3e848419082435e4218796a1ab19643298fd0a1a704bc86450d18fa2210c41950cf8d5e1b4486682528e9720543a550cd8e96205442450cb816a02cc00a80630225074601f81d094a7294452a86d914a543261588053218f1dac383c8110e0d16ce01f85b303a5431601781ef032606ea861c03f03e20742860c8310e4d011e024804700ea024285fc1110d26044a85ec55d0cb210ea85dc02d027601ba85cc5bb0c2142de0c981b8869301041a483b306e9083601f820d03a5105620a834906e942d61ca839707cd42ce1078610800b19241d9861080030014000821b03413c4e01f81f300dd03f607580fc9e233c4c2668f10a16303ac09d80fc8e9f20c43a750af80820e6c0374f3f8caa196479f50ad81d60a0407e48078132026c319823c813300ac04c46638cce198c30185ad100e20dc3f8473190621cc2855c1ef21553e8e195833506623e8a855c03f03260752854c03f03e2075a3c6c82f0f19429e222806e8edf1ab43b787770dfe1bec41987d90986131432f85f10d79429631486c2a1470b0c162806ea1431abc18b86d0a13f0e94037509d8cee1abc22a909ba1361af441986ff0ede205c16685ff0cd5426e2f785f3213319ac1669097903620ac3b9509581d2040a849c52920f9424603184b0a11f210c3b7444f8df22112224c44900ce113a846c20f05e20b7a83ac5850cfa188483a508b8fa2115c1a686ff0f661192844c3b709ad421e31786c6a10b0af4143508382920b52840c10b02fd41fe299907d877a134283dc53320dd41e64228771906e1dc283bc267059941d60cf8596a0e70e842f550718292082c261866905a941be1de84d8a0db20dc403506b8d62115c27284c0a0d31ac40a482d0a0cf210c4204a458df6212a1bec34906f9179610582091489178e2f1806d0bc9) (ReplayFast.packedGroup 6 0x19241b9522b8bfa130290bc6790c4a485a8fcca35133648ac8fc524ba422054c77951f98d16136c8fc522ba4620c744cd86d50d16192c915524989b6491e90884c2a48b0c7417791eda3da1b52921c59d0bcd48c651992311415490631e9215247b211c8505231a46245b427f8565133648f451a523f8cf219dc5844acf8c8a2b3a91ed23d1302486491b523d89b6486c4f65219857a1a0c3558a290b7e18f44b29219214148ee22b89eca47328d491bc6d714612ace85092350c8a2aca91ac643214148c627f852f0a6248c450552338c461af2918d22b133548be085922d892a11ea903c269240d48ae26d92030d1248943ea87bd245327f44ed92231451489e31190d0a44b13041d789daa447042c1b1847ca44304c4088521d8fb61bec896884b105217ec850521b88ae099433f921b243a130290fc1b50b4148762fc85fd236e428290dc7d50df6206c42585f5214129863128a60a43343dc8b3512ba2560a5a90bc2ed0d7948562c3881a98df1b6c3728c6ea4270c245c54c5798ae1b9436b8c5aa42305244d94c5798de1b6c62b520f84260b7a906c20905d644a2905c0ad0c8e09425c3c15702b63a6a5c1cb87170545a6056864722d1482608584b388aa12ca903c26515e148163078240a407116422b8be8a21b042c8865201875e02b43238400a3ff09a416751fd826e045a8fdc31306122a8a5c3c6e5170d47e64fe8965136620c622c820b106147de3ad866aa3eb07cc0eb51f380ca01a40c751f18b7e16828f7c60905b547b630682da95ab2b2456a86e515ad47ae0e38f80a3d31b9451851e785b218428f2c06308a5478e759815f1b7947860998110a3bf06d48eec62d0b49476e315835aa3b3083c16d51d7810a02d28eac20f23a1474e03f8098a2b70edc8ad437386e610828e8c2ef05b5473e33f881aa1ff43fc23d51cda2a6164a8e5c6fb098547261a28374a38f0d3423283cf0f3a1eda3e0c7c11019467e27d919ea38b07d40e851c380d641bc1b784a3091e470607690bea37f18a436051bd906e10928ddc62b06aa167a8dcc6af0622099c36891b7903221128dac6290b3d438e1a690e2a367020c05751b1815a36c28d7c0ed235b04d408851ab831a428a898c2010bd51fde1d784590fe21fdc87e91310f821324201816b08f946a687e906a88f311e43de87d48ea31d44381477986221de48c251a7810602d28d2c5c32197187c8654ff58d3a1a647fa5187a30e3fb2871c4e321c61ffa8d1c1b50509468642290fd0ffd434686886bca33f18bc360519d810602c28cdc43f076610828ccc849108e1fd43de881f08f216fc24886aaa32f164c8cac4650f721faa8c9c62f09f21b028c8c2f32149463e1de84f709a1463606980b2a2a30ebc8a8906aa3171e943eb51898c5e1b0a8c3c69b20c545f622c84e722eb0eb4260515b89ea13428a8c7d70f4a100289bc1ff0bcd44d622b90f3875e1302875c26104be01ba871c4650f6a1f5286dc0ed02210976381875104b9433e29384d0a1970d342c950bd81b6063a856c20b05a9426e0ff85eaa107034405944238c16108a83bc34506f141c637886f48fff0eb43ff4a458d5e438a428c30d20e1210e356909a906f00ec8be4831861244d2417c645219d201e015880684a7161c129482b871e42f2414c6b321050f561ea91749047161c52248218d6641da40fc58722a12076357915a902f009c89b48158c7643aa409c03d2195204618390da8fff1ac4879410580560412000c1e300011fbe09d90ac85a31acc16845938b0a164a07bc02501ed16ae2c385aa8347009c0d141a5804e06920d0c02703410d460148350869f00a41a7435380520d4a04ac0230129024601180908127008c04940978046025a086c0350219072601b81c8839700dc0e541cd806e073207dc02501f503e601280f886cf00e41b3436980720da21b2c03906c90dae01c836a8b5b161c2d64799906e1e623f2c8370fc91dfe421877e8fc3210c3f740079022001a3c3c8110f0d1cce40887328e27204438947af90221ffa3c8c8110f5d1e1640887908efb208c3c247638efa1d8a3adc77d0eb51d163be87448e4b1df439243438fc20d0a3e0c7e10f811ee63f087b88f3f1f843cf47238fc21c8a405c8151015200e40a88128fcf20ac414475590561d523dac82b0f691e2e41587e68ef71dec3c548018ef6200a3e7c77b0f9d1ec63bd87b08f2b1dec3ca47df8fbe20023a8c7df0ea11cf63ef873c8e6b1f7c39a480f8fbe2142379c8310de51e0e41887828de320bc3784739905e1ce2335c8210cd5203640f866a90132074335477f902e19aa301c80f0c051c2e40686028e13202430143438efe0d0a029c70b00a51c0e38480528e031c0c02946f58e02014a003c6f5000d1bde37b80068de71bcc003408d869a187c33d83d3011a090c0cd85968ef31de43be884d0da1461628e831102920b3c33486af05a218042fd86d1108a1f4e41b87d309910b3635982cc85ab1acc16a42cf8d660b3a169c6b305a51af635686bc8da31abc36844c58d621312264c6b10991130635884c089871ac426144c78d62131a2cac5850b29165e2c28596a1b300f486c51258076449283ec53720f942fe01e90be8b6707c42d9518383de0742880c03d220110560208414a16f07bc85b50b1805a42c207ec02d01f9074e01f81d283ab)) (q (ReplayFast.packedGroup 6 0x207c4b1492fa33e255430c92f512ce4bac17293010c0e18c431486bf125e25842e482f312a6082417e894f04ce067c2ca87e3211e0b4c0a384d7246e2572982c19f1012454c2ca530390162022980c6c109ee25744ac84570d624bd44b392eb26021b744b5868912c6161c40482fd05e6253c1338952a603467c4aa86c109ee25741d686b125ea4c044b189670dba1a244b553018c32161c31a880b05fe24bc10482f312a54bd64b2919f12aa4bd427b895d075a256422b84db2602130437d884b26061a1c4a853038d0225ac31b90a0a6034c04342895aa6031454340896aa5ff454c3eb52fd8b260f3c97dc79f0fd54bd68cf86c10d8a184c318862905fa25644aa8961069a161449792eb129e067c2cb92f50fc54be60fd81bea5ef0e841af52f5a5d61a04342868712d6256c4a886af08aa4bc6132877ea5d74bac97852f385fa1b12975d2f312d218a497552f38cee2562978c9610cf62562975d2eb24b6253a977c20905994bb6317925aa5d719fc4ac511b887e446a974c1fb0bcd420618b908082ff042c391817ea5cf0a2c142813b01fd4b962e48592a5c717042c9521f8c5a487a3b1d167038e1fe43b1829aa5c3112422980d30855409e06e9026a56f4adc1ab41a184ee0682945c37906ea0d2494552df80f64b7606680aea5b7181430583ea87e3179c34185ec87d30fc430383e8a5b3084417052bd87020d0407c92bd069d4b5e09c80fea5ab18b42d052d38046031437a52d18b320f6c1ac52cf8c12183c1f652cd827e033c88c52cb874a114a214c2810201108e2118428a59300e401a8ea68393072439752c78bd601a425b52c581be114a961c063096d4b061cd837aa57f181430583eca57b1dec38e52bb8d5217aa95cc7f51011072639c81c8a56f12c421f8374a56b034c20680b0a567038c07c52b18ae212c2957c6a3090a12d2956c59d0bd94aae07b800301214aa607580fea54f49cc07c52a58b3a0d6a951c3d906ad4a8607280f8a53f10242458374a53b01f404d529b810a02c294cc1cb252f1ce439752938e6a1c6a93ec2930322072a924c3450a66175c1ad523f80f603340584805900a4a2a917c1f9037144660189118a43316741af51b788b211545fa48258efe20928b4c45f01f141de14f81168a73082c1284533872a41da234c1910341070e29c84cd08d2070c27b84f90a652ace09e918094c3083c16f4533a4fe49f4179899b214a28d450b8a610a662aca585c1410962019c0c74ab38d5e27f44f689651302288422a9249250a09942c291b694c32acc42487a513b6271c8b48964838714e42668469252615042b284f50a52149c51a8a3309b6070c17282ef05e248fc53086bd1066419c9428964838749ec4cd8b0b1566211c3de9147062e220444289db13fa25944e389ed021602b41d5845508fa11ec3d3922f070a04b40648a310312486439489810e0a09940e191229617266c559884b0e460c5c4ed89fd16162592949ca1725264a5636d8a32a52711a451a529181aa0282947c133022d4a3606780b2a5171924308528980fa0542943c08302a114e629c8a0aa50b0c64941c6450da14a060b58d58a4ff0bdc914c6c30c120b82234d25f08d214d429b84cd09b61a344cd8a33063a423434482dd128e0bbc4c0921710721ef491441e783ce4452234c53908d149f6179927aa46719dc919527b86360b72234cc410d1a11a293cc455245d48a64f689fd08aa48a293ac61f249d49ce3898718a44b0eb41e9521d8c620be4361521b81da044a908c2052415461630682e296eb15741e745398a72486c91292110ad22dd43ed912d146a46141729272a30b1f6c89689b3243a266c93a923b230a49de4a382e7130149d685282b524760cfc143828503ee06e4131801b24e3018c07f523b8c620bfc3615211a44a49c426d92112476130a938d22524e1492633f9248a4e31f6c89684bb09fa18bc92d926d05ca0bfc9389273a30a26ca938cb8b16662a14937c267041248da934d269142d489626d926f09f649cc91292710a5a480a939c2f30df6212c51a92730d8529163228a44a4e70bcc30490df133642843228964a4934924584527189820eb44e3526f85e649b625d926ba31213f2934c6df1461499e179831b23dd49961d385eca4c3067c33e8594a49319ec594521b8a72486a91cc60105a92dd65ba852d2406492290dca330976486c3439238a44b48ec912524785d22082918c2f123b1290e15c83388a73497414684bb09b648c492f8a4316ea14e492381492406130a923c4db16f211649234b7589b62dd2521c28d097648c435887db225a4984184826902922044167882905ca082452192638c621b0a930c28d097648c44d9925f863a0bcc8f7d1ef0d854976346899aa4b70bf43615259861a082c414525785d2260291bc14905a52dd691b814916ea44d45b85255833e09ea530c62314c1494e25d84fe950718743128a82a4a3115c261524f869a165a926c1b50515492e1d78647080548de26184c508ae0ebc5e1521d84d20c2490e521b88d228ca8fcc1c72245208e3b1866a8c0702b41d582550dfa180a234ca0b08d2266c8fc83170d9648c4190924a88d347e491b91f90d5a136c4cd89ed0cee27b422b921b13020bbc15e8965050e191407890a11092211c3fa87b508d2124434186ab145216fc0e3882286e7) (ReplayFast.packedGroup 6 0x6da3aec8190eba0a5a2d0c3570b420d6aa17c38f01961bd2a16c0d9014150ae1d184b4a8530e5c204837aa7870e849e1436588e215141b29331a662126a1b2c47107ea0d9294dc191034545ee06880b1253645eaa13c23104c5509606984112339508e3038426a4330e8490c51698b3a06ea0d7c0e5025245a2009c0ff2302005400981af0131508606b93eaa83f03448d9541d81ba063a860d0c10311506e06c83e1253950660a0818ea82f1c4c3ee50278282409aa0ac4112319504e302860d047950460b38d2aa81f0d1c1ab40fba79203ea9f2d3e5140a27942758a0ea81b0f749d8409d81b2027284fc1ff213d502e06f81ff04c516c606e8452881716c42058376a74703649d154098fb2074aa03c3452545501626c940382960082a00c623075a139c1e7513b826644ea2d5c6010bf61e943fa83ff0ca616aa9ffc0d1106d4ff61d583ce97af0e5c1bb4bd197ae2f4428d8c1297af148428b8bd6a587019c96142518c7609425a4cb490a622d7a9fcc6290d914fce9f99080a7ef0bbc84253f38e4a213485044338866286c9f98a190d0212ca9fac31b24614fce21993e994361b8c50b52e38dae28728edd1db07d912ce9f48a1c83034fcc0c04433a7ea13ac21984b31475441630a92e289671b84519443389b64fd427593e5141e13a44e583b7030e4fdc5858a01092612cc83e89df14664414219903327f23aa40bb816d1b6a3bec9fdc0cf23394fe6099921b09ad12ce9fb8a010a1a0c1418f831d133e26dc4b4810b0d6612cc3dd87c30ee21c944088183028e02b426a853713bd4fd69fa89f0a7ef14d426853f58dce27b29f9c72310954fc600c801d029e135a9f7c2591b014fb606a93eb80fa0262882c0dd220a11429f2d3e509ba13844f853e98db2285a9f3c6d7143141566de905907ee41529f2ca1b09ca279a959c11d25654f8e88a85338f96127a1a4c4230a664ec41a48649084d02761ee809ca7c30f2c9efc07327bd33a605c8ce8a7bf02e404945a18c561682116c22d0c214eae1fa93aaa7bb0e6403753db86ce0fcc91f53d98d3212821bac397081a0dd29ebc41b247d127607c914309394f563ca8052a7a71a6424f53d18ad213348bb831d0a794f3e2b9818ea79b09dc15953cb802a02ba9e4c71b0eda0aca9e3c573028212e2122c3a7278d08ee11d8609048917a634885e8a78f050420953c5899a13fa9e1c59d0bd11aa60a186a9058d4f062dc81d4a77f0e6c1bc53bd836e4cbc0dd43e381aa0f8c04d53bb82861aa49dcc3a709694ece09a93b2a76f035404d53b58f1a0da49d9c46f022d4ec61a2839506ad4ebe1e58092a75b01d404953ab87060d929d4c20100dd0ac60ef82b0a74f0fcc21c434f878e0d3a9d2c07b019a026a9d1c3dd0135044e0748112a74307ec857539f8c961b529cec3a30aee12da9cdc07d100d4e6607593708027002c009806e80230024008806ea55744fc9555397879a024a9cac06300ce12e29c9c3a301ba112a9c8c34706b14e3e1d1840908fe0dd2242c34506ae121429983750d064e3621f84aea7170494950538980fe0204308538789062e629c2c3a3026e120c258510f8942443c15953838b3a0d62952c3a125494c960f79324a7030194036809d174700641ab409580e60f2404a4b99826e486a5cbc0cd0131104e01580d500dd101e20384130c212e563c1878e89db2e5c5cc8ba309d613b45ca4b97972e2e62724ce4927024e0c27789bea70727949c0c4e509ce26ea20bc417083a18429bfc0e504ee03da9bec06900d616e42f552ad87424ab29bdc569031d4de609b848302254dde381876d055d4dd6072812908be03e48a1849aa6e703b486c5371827a03fa848c06721214dbe0ed819103494db61ca841b2391427e06f909ea6d7074c00b80b0a5470e7495153698b2a4d9e3f287f0a6cb030404b536384ea049c07b536184f211a29afc71901f14d7603d80aea6b703049acc07501214d5e1cf835aa6ab04c407480fea273064489c52ab8e2e4aaa02ac01100aa026a9a9c80b0eea0b4a9a8c5750d814d3e09c9180a69b03ac081534b8b8a172450f53498b8617146264753a11e1d4a9a3c01501354d1600a8100a687180426351978c3e0d348cb485b90b2216c0375341944628c42e08a2aa67f04ec8c0533d942a170450b533b83f206ea99cc67d0b2209ea99bc06b00d2179a99ac7db225a0b3a999c0df08a14cc63c287caa65f18b42cf532d873212d2995c34506b54ca61de8426a64f07cc0ea5325832606da7b8c24d1ee14c8e10882daa64316940fd859ea63f18cc12152e58cde4b927d3c0dd01be0cea67cccf91ec208747d3531d819e46ca98dc3b709ea135298cc60f09b14c5e22c84c8a62b0d3497e5313876e1342983d30712c94c4600d81baa44f0bdc361517da2fa139c91351218b0e4482987c13302254c3632983fea61704d408b5307a60e25ac92f896926131b8c3408966a60f1b844af9301903e1b644b44ba58e0a2e9297ac62d0481437e17990de836b06d4975c2fb0509258e29384d292c3042c745495d8a4e456a497c969103f207c4b24825904a1a8240fd2f512ce467c4aa92eb0c3224bc85286c30d8a2584302860709b613dc2e4895912ba0d3422b83ad0b261f8c3f587d10fc21e7c3dc84c1079e1194283842d086212544ab895b08421a2c1b9836112d6))) (q (q (ReplayFast.packedGroup 6 0x7d40eb552f861209a435984570292489c26494b38c0217f484b8828a44f0c24134814929650bde17b82db0c12489a385c6210e1554b650b86dd143954ae09c818eaa530ad41439355050a0ad4154869103df064c0f751578c2a0964930915722e1549e03e93b6a3a30c6c8e85525942e1b743468a1c88a70e5c229552385fa4292a90d33f269e0ce2a8fc19f24c254763f4827e8ea7099c104819f05a61d4c13f551b8fc6423ca8cc31125dd545e28e91a12509545631886c6aa27206ca88c7d509814fce13382e725de067c9f9550f8d5e161c31e9302a97b0b4ca04d08f0fc542660a486b324b252cc3b994bd099132866509098a45f183412051d1a3aa0bbc15a91d10d224c8c16e922f0c120a1ca0493550551543630a880aaa17423c91b536b83e24daaa84c0cf0161541e06d950583e2098a619cc3529a230ca180c63106021b0aa81c9c1069a284aa80c39d084153fe3b894e320d953f62918c0ca49f187ca3d924ea10f13e484354fb8dba285a2d7c1c70b5d44d628c9134a9f343f491554f58d661dc4a7a41ef83de074a227c44f21e553de1cf84b8a9eb538c40c5133a2664942a79c14928fd47c60cd91f0a9e30e7c1af54bb88ae52eaa77c031005e1692a76c671069a4654a6350e3819e20da793c45721c5336666c8f2907923c9a916c455245953ae1db83eca94713bc4e640ef891a03ba1f7c3ed29460fba421c2690cee210aa74c39327c5539e33b86ad29cb115490a54e38bfe199c166484388aa210aa70c149142151ce2729472a9bf139450853fd869a4ff2a6ec16b1b7d536e03681d2a9b3146c89a54d789ca282aa6ac1c710291eb63d68438a9a751fc0ae87fea9a318d42e285aca99f0094014846aa91f0524a4754cd8e7a1bdaa65c7b90eb1532621893fc8c9f0d3433d8585075a138c30c91530f3a202c865864f079d4bee97d9224901b11943dc880ca44b138c91254b58ce252d2a63c34d25c953161ad83e8a987005407f54c180d601a42f64cb99be63a4c65c5437a86e51faa5fc773098e52f62fe881aa97752cca3f54b9849e43bc2d654b78f161c22a5ac58728d552ce35987d50fb6206c89685ff05a952c61cf8356a8ff138ca3f47f786c61fdc89054af8d660524870c4e3075a4382a56cf471aca05e472954878766521aa55c02f005608eaa54c149141d529e295931aa94b006400e814ea94711141ad54a1a3be487c1d08356a93f10fca4ec3b307d93cae2718f2aa1c34384a3f549b9e3a3af40b78e40a933482ca4790fd0e8d50ee72681791abd50466ab8e4502f23cb2791cf2328223a52791c16302be366a6aad43b1e46390c0bc8d54a87750ec74381671a513afe75f8f2302de390aa4bc13b2551525610782f505c1524e5198a3729231714516548f88ae146ca46c3af0991522e28d87fea913059c6935487887e109aa42d31905c131b66368c630b86319aa41c5c918d152062c381c70eb93cae33d834d1e5651fe22b947e811b454c3ce808ca8ff0eb4263547da712026a2c9c4e30b2551ee3bf87e29e574bfc2cb4e9381ae02821aec6050c160f9a1a3c34706b9164e33d86150b92115c1a683ad0b264bfc2634d999b323cac0af8e92a1f3006487c547980a61ec421c4f1b82ae3c6aa3bc13d020151d687084c6a37b183430791bca8e7115c263459fa762167c1cd9320a8e3513c1715321a64217ac2cf546f803a1682a36c63f06c61fdc2d7546b8d62115c40c5469a6320b8aa33c5a5264206daa32c7f50b5d518e91d927f289e48baa30c07d013d48bea3080eb051648bc1435461a5ce06e403481f901fe0a1aa2fc20b04d2071c14b824f28bb1d2c3b0545b810a0b82a2cd077022e04c4143545784d2052422c909723fd165630e86750b29479e1de91e6a8ab0f0426850a7888e429a96cd44f25b1458e0e3916328954d4e3599352a8a708148b8512b838e44aca28c5c322cd06063228525015a0604368544f802e006c0a84af7960a0eb457b53698c2a17049b4944a907f1d1441f544d838e44aca25c5c122cd4bbe13382e725dd4fce33e87750ee6454c3aa85950d3609ea301c6470c05443e097910e893b04a424e52b7872e4ada3fbc51b0fed4906357924090a31acc42852c78a464fca840c5232101461e1d392c68ef314743bc50e38cf6438a7facff5230d50f6134943ca89307fca13513b807a44eaa23c2b525d54dfe093937e890b0e8c2424095817e02529f8c3c127e14d860ed9360a6d703449b55445824a03e2966c201259906860f281a0a577080495d524987424922957c3a7255d070e28381c2a38714a48e14c6f8dce31baa21c39f09690d0e2c483429057032c41553c383f64f0a8b4c1fb22d14b461d292d088170e6c2055441874a426a9cec1412739044e0988112a70b15ac9c252ad83f64ab2354c2010d514e0e1d09382a78307d49e053938aee4e4a234c1db08d14b9630a92e4885304ec21451218c7e448294fc397253d41de09a90769507185c541518f8a52463a91ac525246920463598810820b04e408247ef805a1fba4a9d30712a52e5e03d8b96a87f04e4954532b872a4caa8e4c3952391460e0c99182a16f00bc85b543d84120c2c166543b82be058c6c950cda19a482a900c51b240150e628c84c4a86f44cc1695435889e1b420dac2b5036950ce1d384b882ab07f40aa543183ee) (ReplayFast.packedGroup 6 0x1acc34589f508aa125450b8a07214a46fc17282ff05fa136c49f8979055a0c2436349c588ae19c45d48a1f06e6271c22b83730ce209a43598689138a55444aa4a1fa4f228443388457143e2ea62719126943f0dcc93c89cc929f4294513482789de210a3e1c6fd0f8518be338862e8d8f19c4a7a92ef104e1dcc35087b50b7e11941a591b48c5f1614406834d0c3e47322f8c6d50c0a1b0a1b9c3730c5e1b94a7d8c8e8bdf115c272922b0d7a17bc2f8881b0faa41aa317c62f294e20943748a33104a1ba48c98a0a8c5f115c338956f0d66115c1b9867104d255ac87a84fb237e0b9440f91590ee6206c90a85850d12287a1b9d56924f228ec1b992790c5e13e4508462f8c5e253c8df86c705fe49e45d44373a4f228ec4a78457055a19c493c8269061254bc6188c15224e141c28589e11406136c647843f07660dcc8df896b145e44ac513556d8caa32224a7c94f0dca323ca7d9572929f55b44c2956d129e464c4bc5573aada55caab7d56f1049253eab6957308ae1a244a75573a4f2261a4a7c67104d21acc4bf894f0b0e1d760e392b9060e1a6c3ae557184124c0aab6d56d104a1b9437492ed146555be26e9126aadb529cab694fba9f6558c3718a0aaadb529cab4d2790dc628d2a7dc67108ae139489354a78ce2467cab4956b0d1609a43598a01141e1154a5381470d1228b4a7d8968aad719c43458c15140155a68cf92791475559e3ea87db103644b42ff82d2aacb4ae44b44c4b8c4a312aab1c52b22b555861738a88aabf14340858eb2aaa701acaa9555d83ee0cfaaadc5c50b862ca2aacc2690612055c16a555788ae115460955558c5253ba5d4ca27129a0c245d4555380c6113237bc7df0ded55462e292b8aa9f0f3caa6c42d0b01449e1849126a2b309a48ac554b84160b32618c457186155262fe84c8aa8f25341808986a473289c50b89cc86b30d141ac47dd8ee243f491c4497892e2faa3c3c7870fb948e691c84c8aa4b0ef429484d8975319bc13482ad033e4bbc1738ba90ee5538e35982090c36202aa5ac4e9138d46868d086d0889f52d428c844ea4f3549436e89ed24f21b7c36e94e30d8a13dc4128bf6aa8b148c6085543a25a21343bb86fb08b2145436885f9099155062e29120839306440e481a4a4f31b7493c89eca39b202434c91ccaa6753d44225279a4f21b7c4125279a4f2538e33886dd2a66282aa5ac6430a321b4293cc6d7296a0b9417f82fd231e13dc8df830b24f2257436e89c71302251caa08a20a4f313dc338830b04d21acc93c91ff287a4374a7181470bf6134c28386d1108e206c22a893ca4f344b44269279246a274293cc7730f7a49e2a9ac6430a3e1b42a96c5290afd549636b94b4a97f52fc0a1857caa07019403182c6a9f74854a9a54bf8afa50ac2bf4227844e08c430854b58dba28caa47c32106754ae62c392b922cd4fa63fa9166a6cf0c8419c480d8b0a0d34406534389de271a908c25924214bd610792f4a60b02b498352e782620452972c0ad0a4a3692647c8252a49285e33885852609209650b93e92322285c9f48629104a54b492d90a505ca0c8c3458697095e20941828671135a257c4bd89f70d6609a441082ad08aa12543b98c8f1035285ea7d882525ce4d0c9f4862f2a5a1a2c33889ad1426540c50b89f70d6609a42c292e508aa51ea9a4c20b18994d0ea7d882525ce4fa4a7d8825060a26b450e8a1304d2257c92d897b055a44ac3448a14a5cf0c7450e51a5a8a24d9c8d2520d8a2e4432893c2690d62052491394bf2685316e29b906e989b30cc1664c4b85d64834619d1270d7930c6913948e982b145ca974c0d820201a40dd4ba98eaa09ea412c8252a5a497c9f446038626161c3014ba783fa42ea5cec06304c52c3e14580eb25cd29ce09f818e904b54949f489ad14e654b4314925b0d161a2413486b30ce2285c4fb8a1512f6115424a85870b8a0ab44124a73935a09a4a7d86710d2e2c3caa284af14e6313c6268c150d1212542f18c4b269252d481f87f1104e551ca684a73aa8a2c3c22b89ad04d253ec35993e90ce21a5c2c2946b0efe1fc441387e3143a1a242f18b9d0c5e496c36182e505fe285c30a85c914e627dc24a86a1055a0a3ca688b1e973b1a5c2f184af0ce22ea42e494c7173a2e9c24a94d12a8e40fa587c9ad04d253ec35986710d2e316caa284af161e30e46189543181a1a242c285c9103212542f187f1104e40fc6199547851e1a82587ca1327d22c3c27c84db2a8a316c4d694fb0b92551c34483090d2e178c257903f092a27daaa3cc1b175a11549f9c49529d92c3e50993e92a8e0bf417f82e52a8a316c4d694fb0d2e18542e48a1d0d12178c1848a738d2e12bc1348b0f207e12549f98a72aa8f1b149f45545a9f61a2c50e4c5ba9f626b434b8c5b0d121a2c2f18c51095e305c9a48495061240fa982d47b298d2ea66268ba9234a3142650c5c30c424c12587c697095e1acc3388b0f149a115424a820919410a5e0e38773228e0a5aaa1c45708aa3032aa0c61f27e554fe00d814eaa7b0c5c59b52798a4649e2915c8391066206c3e8922aaa770c1c5665465a8ca1efaa9bc4d92a6e134a971d2e3143554e62e29141902245048b35537876e1412a9ac7731021315e34b86e318ad180e0e38602aa4b54944ca5343a6860b528d2c671234954ce28e952eaa63)) (q (ReplayFast.packedGroup 6 0x267aaedc6e11365531e37189b2a62b187c98a50478a0a531c27f5045a08a41241fb9046a08b0ff41fd9044abb31b3c5e855d785f64602aeac45d13e1574e09c937aaba3064402580490e7a1cd43ef81cb26de0ab42e945fb84d217eaae7c0c703115736060938b24e64eb2ae5c383222957261009118aa3f19f4a8f55c7840242eaae2c6d916bd570e2a89374ab8304cc0c755bf8d3228c2aded2e313bd56ee17586bcab73115423555b789ce274aadac133243556ce06e9418ab6301ac07f55af81aa063a5bdc9b116f60d8c5b94c8f8dbe323c4f354c3a9860262ad6c49b2b0e127aad5c0750186024297ec61f25f956a61e58096ab4f03a496b47658eca0aba234c22108d155862e185c1146131363738b60981709a41048c4c97f3261c5c7ca3b05d226e259acbf9171e558459a4c099816302460255a588ea4f8aa7dc67b29f52bae5b68aeb05d22ceaad1c94d13720bac51d55a189ee054aa04c7e728124bbaacfc0d7002202625fccbf905da0bac57a54fb8c3a53ea604c6e31811564609693e2ab03019c03285e6a2c3099c33e8209033e45c48b0827aa19307a4864556997f628628abc20522ad508e51c86e314754b8e36b956898df56046034c5798ae31bc639ca190dc228c2637c6df25c5315e6378bfb18ae1ba46384c6f943231bc6394bfb991e2feaa0bcc8f14314e862849250839f007c0e78376a34b1814a1148f5991e23d282bd05b1b7e0fdc82b47dd887e108a02cc3bd0fb9015e02b8059096930761cc83a3084123be01793a089e3117c049941709e11f663ec89b311de307451a91a50a46309a8d2d1a528bb0bcc8854c1d946a30742888bf7191e517260ec5251466463c4ed48ef8fb228d4ac88c1c91db23bc4768020ab231b5ca2ec685146146962918511182d30763ec8a350a4627f25cfc63322351f664d9831d28ba1a2c28386892b220fcc28785211842305ca34868d0daa1a048d38abd1336181451881c7062602b4ab18d75173e2fa40eb91a50fb23072ac8d59113b55176a2e868b16f151762838521273e2dc229ec4cd0a79060618c8180a7bb0a4c0e5522181d248828b2c04127b940662858511188d4026891945d04a938268048e0908c24062111c8450ee2211c3aa88490e86454c310820904ce0b9c33e819f0fce4374111827b2b1209fc2cb838d03d64592127c641049d46c617f90f4a31714848d84403875e30c48c58402a41f02bc8d9920eaa8705646d247dd8c9610aa2fdc51508b2550c3ee82d5108a17ec368548d88b25232acec39706f1543683c9534a39f115c8e751558b0a5432834c20b24164554834559b88b2426233ac61f0cea139c35e470b8b0a1acc104870aa2b3148c368424f860e45640e39155049d566610082c6ab2f07ec0dc559584220b8aac9c7d70981373e0858e7a9a2b373c0af8d149b17362c0af8e7eab23141c9cf41bda89e06f2873c63f21cd50e61d79438a92f4d34170515f8626457a926c2f5292a4934a4b91a2aa2b0bfca8a530d8c7e0d8c2c3870920da1fcc3d0930d22413176ac38c5d092630b2a4cc02f005a0a22803ce0708c6401a5bec20b029252625aacb7d16a9563e5b3837317112df61b98b7ca27300dc89c44c988b205242645319a4b219a426442d985b24c62925c0ad29b2146c925558d876e13d41f3558b8e9643b2ac4c2250186088aac3c499191d56163ff8f270fae1a648a988248ed304ac0c48769055d560e31983e6ab031b74601557f828e4942abec4d90ad2135aabdc5030af1085e3008216aaf31184700557789d255ce22a9572aaeb115c1a684e308d555ce2498464a5f70d3497d8a16aadf1ccc3b55465a8ca11f284bc6af04d2425c86e556b892630aaab4c6d91461559612c8250aaa31b9c50c54a7a94e522aaa7c0df089954be2e08824a9f713bc412914f0d79531e1db84d8a4971f5c3d2924aa96b0bbc16e54a7a316480240ec515286a207255bc6390c762ada632c5c50b823192a49cd39231a420c75686591cf54d9e15e9366842f085c1e94b758ffe1f5c3ce83ad069a187c5ba8f26a8e31ffc97f8a16a753192c21052cd88424aee1cc8378a4eb0e949d4526184ca19fc40c5239828201bc1cc83a3084548ae1b78422a3e307c40cb81d0a39b1e94201513983b644e2895c685022d44a6119942081fb04e407e50cb82de3a12835c825069a4bea811c49108c2553a1b2c38506c930c622c851321e5202e1d6880a8393076c0e44ba9842251c250bc67b24e9209633d90ca8fcf1884930475d80764b32363c3a7257518be3109261033e408a1b9c6c70c5e0dcc34486e30ce209a435989fd145211542c3875d12c91b1e345862faad20dce3178373142e19c434b82690d66280422a8689145a524cab2462f8d16285a1b9c6c7142e271441286e906e652d424c867104d218bc852862905ca0bfc17e89471302082415687e68c5f0dcc4e38a1704d21acc510862f08aa1a2c4fe4a17942e2ea23f3d1290ee61d543f3827b23e21a825d4c8250dd2287e93c8a34942f49e451d86c709ee4bcc50b86c709ee46fc1b9867124f209a435989cd146a289c4c392390c320d34a6382ad0fd61fb48c7879f0eb6278413e845b2991285e36382e522150a5e134829722b1271627b86c10a56181c26846c78d8e1b8c4e28a0a8d8f271450589c5141e0dcc4df8a1f04d2) (ReplayFast.packedGroup 6 0x2402d814f0162216c016802f1afa35bc68e824704f209dc6c48d9d065e3652015c14f00c20a0c007868900be002c02e800900b602c442d885511e6239c49182cf1236179c2e0888f115e443446c80ad061a369a007c28310aa0c7c18e8879001e24ac20b88fa801f0a0c43c831d0016003c37188d6801f002c0558879001e0c14141885b00561b8c344891e815721e4005885507b62302053c679085d00ae1749247049e1dd432a93e8801f0a0c18f800b10aa233c37186811195002e00583eb122a0a0c34488590d0228c2005c855124e0fac48a861d0b0a0034004800b029e003c47688b90506017c03088ab0a821a241bb85e7123a21e4518802b0d1623fa015c85b0cf21ab402e800900b6053c058802d005600bc89083630fe21fd46808e1b1b663da437c882d04e209e405580a704ee1a8440486bd08b213c2455c855124e0a0c486886d8d02231a217c2e926910fae02e82cf11c501760a7886d0506215402e88c111721b8c34088ba87b71b8c45d405d80b601840a783c5089a0024058885b005a00bc1ed80ad1ad6346413b8d9105061a34141805d00be1a0416343db886210bc4868855124e191c14180ad0d120f6c48e85070a5e14ac47f890906c6139c20143db80b601840a783c5089a0a0c00480b10056003c018868906ee21d41e48cb507ea32c214cc60f07d50a5e12c9452829f0a0c0a786811115053e14b83db029e0a6412b885511820964457802b005e42e20a7c85b0ce6215400580090532230446c8267061a053c3458c5b120a242c28b959a85331b8c14bc8ab0d0228c442a892711720f6c42d805d00b60024006805f015e1a340e888c9058e099415688f5063a23541749247052e1dcc14c8ea491eb36341248f78915722e4189868d11910f6e42d83db115623d445c831f063a232446a82e9049e1a2448e48f58d0222ac182885b07b619e4016800d005e00c402f80610d121a340e985eb0b461b8c45d88cb123e246413281c7289a4da4ab08dee9157192c45585310da922ae34083db1156231e37391e8916f05940bb8e4087b7215445b86810d1a0f6a45bc855124e230431d88b7060a0c7c18e88cf11b2517c3448922916f2154460805d001a017c34486810d1a074c49182c722be233a455c8f5121d093e105824e912f216446348838cfa495242ac85510f31a04141485590aa222c43c86e91105223e02d802f00be085412c819f04c63d5a141c283112d21f60e390e690eb41146d58dad07ea36a242ac283112e1a0442a48698862529a42ad55510fa222c4388283112e467c42a834d10d1215602f80612aaa17b48cf89c500ba00c434584b510ea22ac42a88fc90eb115c441886910ea138c9f948598b92170c48e4855892a4132141c883228a1b8414188c1103e22da141c283228a223a141c85910aa1b74141888a90b3016c02f923b04c52156370885922f6215242cc25910f255548cf8f5110fa067c42c4f51805e00c47a8886910fa0d34438517b85fe52aa8a7c3cb1f71451636c8882a21b00ac017820f05e24c7a85cc2f10475216e02f805d00b6018442d4f0d805a00bc177828a9d4b23fc347891c986709944544913869a13bc4894c0b805e00c48ee491786160bac6054913a42e453c83a4283805a00bc14149078a2a45f2472d33920e9231e2e28912915724242e4890685070bf414148a98b0a45123e0c4590f824432451c21f1ea91eb60b9816b1ca116f66b1816f1a4116ee78682791e41166e76192811c8d166699a84c2882f233c1b988d887b7233c46382ad12550d6633d9196859f18aca77420d84ce19fc2778623041908fe1a69074841b0ba461982ce839f0ad4a4c4197a7be0fdc3d64085806e00cc9648e6d1a7202140cb8cc9047e073c31590b7082e397475d83591cf6087445588a9041a164475683db1d490d660689504839f00cc69c92c9039e3ab406995e2839f073c75d820d1109073e0e7823f032e332404280331a7200dc73681f50b32166c7528e5d0792228c10e8e7b01a2098a0e7c23f032e332401b8e6d259242dc20b8e5d1d76083448b88e50b22073c1ac8ea4847f065c6648085006e39b496486330c5a105c75d823f072e073c756820d11c908fe042862d0c6600cc69c92c906b23a9411f8ead01a64daa11fd2c9006e39b4042862d082e3aec3198197199208341e488e4832f02140198d39006e39b4964923f081a3ab411f8633047218b472e84171d7608340cb8916882f07d41cd85b90bcd08fe0198b971a71073e1cb83951d5a0f2475241978b223a94066c39506b102160198d39010a034c75680cd1992034473d8065006e39b496481cf03a2075c8c181970b72397411f8ebb043a083445541cf810a019401b8e6d2592073c0cb85bd03a5073e0198d39010a019403380371cda4b2420b81cf03a642e404380b4883b087472e4085806634e401b8e6d2592021420e8836841b083432b8e7a810b02c400c8017010a021c85c94db06ed08360198d39006e39b496480d103e2098caf29345041a00dc73680331a724b24af285bb22f610343298eacabcb00dc73680331a7207c40688263259218cc3298ead2bc70e5c9b5c40d08994d1620b936b0b7645ea0d0c1a125274a4c9bf425b8492096a04cc06500d24d1404c55e183e20cb4154546f80d201b4a3780feabbf505c4f355dda4f2)))) (q (q (q (ReplayFast.packedGroup 6 0xbde27c925f139a0d3427b8a1d05ee19fc26d8a35243a253483a87e30fd61f843dc957314061a3c51786930b8226848b3930685ef497c51a925f05ee28744c384e989ee4bca17bcaaf05e6429417b925f09d2289c4c3834d0cf6474458793071342066c9b48a17145e1fac34787b92ae6280a557d25f13e50bde92f82f319622c045cd91d1155e2ee45a08313243a0bdc362927f214a299427b84cd175e081412c8bad11422ed43478683174212bc62e94592abd32c61799086961f0bcc587927e995701ac8f24c6f83f608041444c0b860e029a567c267115124b631e8637159d240e071936291f30f741ab48e18046030c88a48df8cb2032c21e48dd8bf217d4a8948d1911214248e548cd804a049406386f4918b0c3c94148c3866e07dc142489fa4c22112444c50910961b8436d86d10c8a2b5c44486e10d8a0bcc4d988890dc21b143608631113d229e67e82211ec9227e3bb82fd128e4bbc4c04889913e22242a0926c913f150425d889f09fe1b8417989b2913f1b843bb84bb113e229c13388bf85fa2602453c2e5059a082417f8946913f150427f48898a82494a2cbc63d0da109be2c2827904de51ec2cb44f1a65613c2405c2f321e916de2db90aa81431ac4405409f813e028400a927090f7554c2bd487786c6462a42bc67b2209214e43f8853111221dc42b888910fe214c43b863d0d0a240c43d88f908aa124434388cd113b148c08590ff10c1225606b826290f721fc429887711121a14481863d112a1a1c35588cd05560af443d88c4912b1a1448185bf0d0e233431e886110921fd48b388be90f7099418b810b2292218243bc88910ee1a0444a48778db222021e1c315078521be31e88618a46428242bc6811259214e430887710c2227444f923b10a6215ca91887a90a721bc1d680230052138c33f8c0b0f6e1e741e9862710a5227e8cf8027004a237c47091bf214a548c26d82e505e6230c46e88d104ce32aa44ec89d10c2008c013887711a621ba44ed19f10cd218691d84f7237e4bcc36086c50c260b941798861004e009444e88a7113e19f4133951d18dd2186012888110c2215c43d85c104ce0842655c4570cfe533ca65827e98df009c014867d0b2d302e22b94ce801300248b24b75801248e255bc009214d24ae004913a924f0024a02415580120552491c009213d20160048804923f00248d5491d801243aa48dc009229524660048ec4922f002489e4915801243ea1dac0090769243e0048f12921b0024857402180120082037c00900dd242e485890d1f8e0f247de490d879a453a485ccef19da0f1c67543c3838e242a045c08b0785242e87390f72a69075e0eb91f503ea1aaa484c009074644ba482c06d07ba4e040d8835e91ff51bc034806d01fe460400e81b306b517be35685ee915f548c457485b8072216a47ec6b1239d23ee18991f888530504214405f8182017a47ac625122d029e13380a691e74b8c63744038a26100a478c30d20d123b6013913891cf187c9fe45f38256062210bc5f3042d238e26e8b7491b7537c51d42118c42547a044c0890421018601c806091b30b9c8b048d78c4a56ea3fbc67b2ae918fe31f87f691ab187c83548d38c3e4bea3a9c2e70ea5233e30f8f2a90e3047443848cb81ca4d8a464c0d1015d016629b8058918318dc55b4085806a021209dc13b027a1aaa45dc6b328ad203633d880c91730c3484c48af85fa518a456c609237922ae35890e0914318d48b1462f8cfa18ba44bc31925c91d4e33e87528c9f1ac4327488f868a4ada445c619299121e600483a703fe44f2438c0e301ed218e15091ac90bb08bca10485b8192572a42cc1f7066d21561768986906b18042ff86b108ae473ca88482d82b234da3a8c6050c0e1092350c16502ee392a32fc46301c6047495e425b83ba1d4412d461d9d4e0fdc75645a382ca058469c44f1887e466c21192df257d139e3ff92ff104908460048211280506860c881a0897f120c8fe441fa106107c9ff446d843e56aa03dc07b276d119e00490a2885f002493a4061870e0182214d107096d0b5622b8637061651ac3359303108a44b436884bf05a9105e51b89c909ce28321f5c023018a1c0a1edc1f905024c442144377871200a4064812b0e010bd607f801d00ca01b40d9801329890b3ea16809b046e4e22141c06700ca17aa138c66d0cf220d2121d02f1b460fdc81a41e79c2a345c0bc8dd083a703049d641cf849609247c441959b0a35e41238da2829f3d7c97c900c81570bd41424061804e079a02fd0c126b501762e0805b8d0626c201ec46d0cbe119a018c631047609040ca81ba805f002401e914c805b40d467d83c9205100ae33b84e521a251ca007d2911d260cea006c6050c1a090a004c00d0012073c42e887110f20dcc445400d90c63c34004400b82be32aa004c855001600b4006800f0012230443c83da801b00bc01885a2801300ac016800b001a1b8c004402d85061a2402f80610d0217aa004c0090016216c0168879221a22b444782cf123100b602e814f015a236a004c00b0056053c03082830d12017c00485e7001e00343718879015a23c2007c2830d12002c44b8879123e170448c4009801e002c02e800900b6053c058805f059e302c46d88d304c62284056830d27dd0036007800900b6053c0588da7001a017c141868903a6) (ReplayFast.packedGroup 6 0x1d664eb8973127218bc4d2475793e6261c587894c8d9b145428c89d08c5f0b9c47245cd8ac6158482c4453a3121b1491d862f09fa114c2b48a3f067d114e36284db0d861814303803d0d0e1a0434286830d5618bc1cd83a5231213f42e6923b028e10840a9845305ed17360a38507084216040c38bd1125a1732317d0a50d561a0c99b923b0d0a1a1c0a3803d0d86181c30286c509b6179c89b8065067e061c9bd818f21f2054c2ba93bf05ee108449684530b9b14742928b43258e2f2a229c92d0da22124422874b21fa114c2e6881d28722f022e6cb4d17e229ac5f994d51571114e928881f127e282c90889d2862b2bdc2628b04855709a4104882883730af485286c5247609f414381b90d061aacacb81fb0bce006cad841b984fa4dc409e801b0d0a06e45da806d0ae612c201ec859007a09f615e8284807b1b148c4803d09fa0c14a908a3d0d0e216491d86c30c0a1a04304860709b6429413e82c5066a44ac15582f705be1b3c2668a5d14ae507c59b8bad062a114c3708a410862299a18ac6cf062a067c72e81611e210c5650986e114410aae01e86870d02296401e86870d022a641888aa884fb0c14852833901b6441c0c791f302821aac136c6830bcd00f61829521147a21648c4923b001e1b0c30286810c12181c85286c509ee00f419a80db0ae615d42b4818b0d561a140ff92f7121a0b6c21081532bb209b413e83150b9a11846f48cbd055637622e6c15319fe3d9c1558ef6862b054c7b68d091e0a0aae11082cb126909f68058e0b08c2406a136ca3d007a0cd436285730d0a1b0c30283050d0213dc2ba85690c0e036c0c586ab03fe243421095d90c120b6c343952110b248ec1368fd71c163d8413b827c84db24ec54789a6807b1a1c340803d131e0c5c4f9403d8d0e1b1427b86c30d02182426d90a5231200f44e183050b0a25c44c589cd137e099418586cf11fa268c3ea957f05bd00f601e83050d0e48ec36186810c1209b416d8931151e25ba136c315007a1a1c36284f70d861a0430984db24760aac2e683ad0d9a1b3c317826d28e11b364dc8a8f129918be22b86b10cf6161436686cf1069173650889ab0616264a155c30523dd00f6852803d12fa462436183050d021a1c01e860905562c04570830b05b62bb2155c6c523124294182923b001e1a1c19c82c50d0200f413e82c309ee28f459b912b05563e9c13142ab8556194c74781611e510aae41287e30fa20aac79792f719b10aaea69897884fb2b8c18b8b0c807b0c1419c82ab0d0e1b1427b85412a4228f412b8859231248ec36186810c26136c34b8315171609942e68ddf1bca32e40608027033a067c49d867d04fa1d643dc875722a624dc3fb834d104a229453b803d2b72172cac845cd860a2e2c132867d0b0a0ce415585cd0c5e0d343f4894d127e1abc36686cf08ae0eb441ac83526051fa644187e920e918be33e8585126e27344df88830d5e115c8fb45cd84ca0c1419c82ab0a82003c2e6831714e11736012819f0c5e3c3c67180c1024a27b443985cb0b9a2e925c5c98f1266264c4d0898b033e1b3ca3843158d0e42944cb8681214a289c18a881e952f09e44984a8f85ce261c185896c947f019c51f4a5d9f4e4b1451fc06d04c528f61828337147a297415c86c30d02182416d81532216296251eca5d060a0cdc15c82c50676216491d86c30d02182485286c505be44ac51f8a590ad228f4715817b1da128fe52e8305066e0ae4340923b151e28fc52f4a8f860a0cdc15c82c52256297419d8859231248ec00786810d8a2a5c52cca59151d2a5e2b4817502da39ec72e821d19912976182833705720b1419d923b0d021b141648a9709ee15a4895815314ba2e2c18894e097173ba40bd8e2e94bb0b2434082b9061a29725c2cb850cb219547804b859dae194c76e4a97860a1a04164833705722a5c1828681066e0ae454cc30d06122a62548c30b15212a7e8c48d8488a7109c2158fa708a52a6654f86e115312cee32a8fc890b30c14852923b167606fc16188589677429491d8305057a0cdc19c81f70372006c96b828688070d8c2014b3793360c5c18482f717152a2e288850d0a16304a52bc31706322a2a51fca3f062a295a54bca9715532e14a9d8b60952f54f4187830b152928f651e8313061a0c6459d4a3d951e0c245458a3d033e2a5a547caa9062e2a3a52eca5d06120c5c5544a5d951628f41738a8e94b30c34189899b16761b8459b405b955e016a520d23b1482297452c831705ed290691d830d1481296691d8a5d24ce29624e0c9c11b3b1a044e64d7d8b8250224e0cd7d1381361627e86c49afb1b844e348e584ce502497785bf0eea1dcc35591530eaa0aac4724d799c2e16447064d6fa47624ea6b5c127025e388a68ece3d02be3532680cf351d3e055c7794cfb86122682677c4e5127533ae7ae8fd304ee380265ac1c70c820c4c105826922fe20a262ec1e917492abe2e087e685ef497c557898705ee22ba5dac1b9057655722d7c6410b5d2abe17990a5155d2eb680a8e1f04f23daa557c2f724be28445578bad05e61b0c30491892476497c4a6894f028e0b825d6d25f144d2e8622b83ad069a285ca388b410fd615143cf83ce96830d348ca8a16961f289c4a7c19f119e27323f0c6b128e913e617986c485ef0bcc362925f13e60bdc92f82f3129d)) (q (ReplayFast.packedGroup 6 0xeb4ac9486b89ee46fa40ec81d10cf1a1c4cd481d807a0bcc4d9803d117e1a144fe8a35247600f4172868505e60bf4903881d08aa19fc18594f5108a1a0c42cc86f145120765368c05287a44b4426881d0d062ffa40ec86f17d11d0e22a92228b5716ac98646518a2a1ffa317c6e11359088601e82f313e608844d34107820e45ac0ab815f1a95107620e8e7a8c273b8c6ec82771da1165e068806e8a1305b472844c5951621cc60d85171871114e2ce92f8844732f467a827719c908861878a9084330c5c22741bd829250da0dcc50b029244cc91b414f807e07d4037405d84ca4ae201ed23b0d8a06e402e84f7007a053c5268a51037a1a2c3708a54837b1b1402e84f7007a229491d90a5128606e40a78a4714a2293426d8a49092611541ac85c1149e1b843448a54829f48ec852803d12861614362805d09ee229426d867d029e251c49d834d043224f40de868708aa55cc49992f10f65086634586e1129906f601e923b0d5e1acc17b8452829f48ec01e86c500ba13dc4a0403d8d8a017427b803d029e06f410c8221135a5024341933c8443053c10c819f007a1b1402e84f7231227040de822104464bbc3ba868122a60c5650b89f2844700f402e814f037a086436284f723122704110819f0cfa088c1a68a1713721fac34587b92aee26a2111c03d00ba053c0de82190d8a13dc8c489c104421a045bb4221abb6067c977877522a6285c37089ec84331b1402e84f7037208644bd86810dc2261a066c0cd2a020d7a10cc1b9130106f602e86c509ee46244e082f70d5e499c164814f0b0a01740dc803d037a086433e819f0442266c4f687d904ca285c3f190670efe165c22a8a290d1e27f2110c2f70dc206f210cc6e1130106f693382f7029e1b1402e84f7037225ec35785850cfa067c4f38995142e09943f1877f08aa1a144fb414fa14a2884362805d09ee4294284821880bb1a1402e90a5140e053c02e8223044200f42c2867d033e27944fa8a1708aa1f8c8a9908f25de1a1c4d5899305ee09943578808829f017491d893e80bb06f40a7805d043342943408a26829f017418a86b1044600f40a7826725de1dcc340868511521164501414f80ba1a044dc405d862a08841d686b1044606e436186130d8a136c85291892476131431785850cfa067c4d98637134e115c1a68a171682234c3f184910dfe0b1402e82191ec64bdc0a7462f862a131485289ae8a131b8450944c5807a088c97787770df608843618613214a13144f4851d0ffd131697787750e86454c10482e70b0a067ca0491710142285c32889ec862b00f418a851d24761b2c8c4885888a71a0452f4315a4761a044a64223844206e491d822314960c543408a54862b06e491d8a51007a18dc52386852342145452441bd837a48a2111c1b912f206f4361860905c206e44c081b9214a088c4be81b912ea161410481b90d86184c33d86870d021ac44b6898705ab09a416a4223837225ba110c22304421a1c0dc803d214a462491d8971126e271c4e189bb13161614317826513460bdc31b88fd0a3a48f2162c1bf25f20b0c3554223a31226fa110d189137e12440dc803d214a462491d86970442229425282c512e226f44d18867126e21ac4e389c30a2a088c4eb42c5a312499c4de89c71316116431b889c844346246ce41bd837200f436284db214a46240a382c5092206f411084a50d02261c18a8afb15fe207457c431592f2114c18a8b11103a2ca2229cb09103a2c0a18ac67b211651fa110c1bd028e06e436186130d8a136c85291892476088418a8a4d15fa2c8458e84530b0a18dc583947f069a233c45587d70f3a085a18ac221037a051c0dc803d0d8a136c8c484530a12222446886fb08ae0c52110c1bd03722c5458c86e108a506f6362918909fa08840de86810d8a0b1485284912476051c26d84a5098a20d433f947f08ae1f543da8465069a289c28a89f8906b27cc28a89e2898b27944fa8a07127e19fc22a819f168108860de86812476462485289bf028e14745cd8baf129e29920dec6c5058a4e64248923b231251840a3803d0d86181c30284db214a06f454f8571094a15945d68681044227344df89c7103a26f2110c221128624fc793893a8443051c110941f084e13144e98431141513161d684c50fae454c41a8f270fce194c4f6483593d2289c41a8a20903b18dc40e41bd8372429491d81bc93af18dc36842c5858a2a7a452d1891381215e31d86390c6a2ac2162c2c508a70bdc0a942c588a60b1436587578d0a14fa229c6c5058a141c85281b9247646240a3803d0d0214b48bb82f710b2114c0e189e5140e26fc4fa834d0c6e4564424915320ea215c3418b1688a7141c26d84530eae18dc0e14757a86a4942229c4db038618dc40e89e2858b1b0c3ab88a508a61b148c48609058a13f249cc0d323650b1616282c302a6229c2c088e586560b6a453c443088201ba452c6070c0a00ec020842a914719ec33f8b2a90e71474a7e47578d0242940dc923b08a60b0c0df90b1007a4624a30875710520ca442c8221844233e242cc937129a251c49d893f106b18dc8d04221906a086c1108cf0906b228c67248299c2a40047b288a7152d1fa605687a68eaf1a040a381b9007a42948c4923b0eae0bdc3acc51d0a4a274a3abc7590eae25e449f8a070c5e26aa3abc5190ead) (ReplayFast.packedGroup 6 0x2e76776903702e6367a2ddc5bb1bb637741398dde97373194a418c6097170e9c8884b43804a00a40118cba94ef29dc5a14ab19562371c0908ddc96ef2ddc0ad81571ce92dde76a81611c592d361bc93a8961f2c3c08f812b1ce2195c7444a77818e29da5a1ca770196030c66e4b37804a009c0118cb696532ca40ab815d1d752ca671f81631e150eee211839907752c5e6b28b171ca52c76757816120712c5e0bb8f36962b2c547ed8e9905263e1258acb151d060a3c7344b1585220a547bd48cf85220a547be459b919e166a52fca5f1ab92c466a38d3302de36e2587c11f02563a0a57dc03515f52c366a2815f1c652c2671e8b0782ce347a1ddc64b084e108c1dd837895fb00d457e48ab87fa3f922cdc59b115634f40bb8e28960b38b40ae8e7a9607055c0b081631de52c067168e711b9639540d08e5e94ab049452a40fb83ca09dc07d4afd807200dc7334afb806e00cc692400b82ae002a57cc03f03e201ba57bcaf71cae09e473f45bb8b7609d413b8f0e95ef09d413b8e5895db36340b08d2895c711648934ae19e323b5c0ab8e768b9b153c2e64a9f94922b6c3748aca94832a7c5204ab99c7205847774ab1824e049408e8e4295530e241a945978076165a550ccdd0ca6338254fca9f02b2055c6874a9f9b8e05ac68948cf9156233c0b281611a3d2a663298e7c952f05ac73b4a919b06194c6c44a8f99e6194c6764a7794ee03040648cec94ef335c0628f1894db29b45478a768d431a846ae4a8f818a02fc6564a7799ba02e46ae4a6d8182032405d8cb294d73b3c3298ec694cf16b45204a5f9c9605e479e46a18d423cc252ec16502be3a7466293e11d3129660af81631b0d295e69981631b712956095811f1b99294678c86531e3d293e6fe86531bed27066548d33275e34da04ec09d1382343a526c39327b100461ce801080c3348c69d80611a61292e6a98e4102f23c7245bc8b702be39d2524c6e32aa1291e7da8ed502e63602008c0d9002103ee09380fa948334446eb815f1b8928f634485ea942b0f749c14a1380820e540374a079a8e27ee0af8e3693f3332cad48eb8812f087404b49f782ce057c75d49d982ce057c6ea49d780e6059c0af8cc8813b057c0b28dd08023004404e49c381da04524e0c1611a2d265e245811892fb196468349799432231c5b449738cb23882461c2bb1185255e13a82791eb5253e0f293cc928b1b8450c43df8ace0f7c655493d88aa227249bd41717ed23466ab8ec102d63912467ce311d86057c6a148ab915605c40ad816d1a4122ae2cd815902ae34b22d6c5bd0b5a055c0ae8d388b7b22ac2d685bc915734f471481791d9922a623183cd137522961b989ce837313740dc45b3838e14841b185b291131b744dc48738dd2259a426c2bd0671207636c899e8fdb1b644d047ad861a0c244a8447988b211e4618475b8a624e7a3a2c4a521e117ee0a485fa885f04fc06e842e8987116428b84c28cd70c6418889528ca300f450c45b3815a191c89190090ec218048e6434f86820d3a1dac0df074a1132113c1930b6600fc1d0859d216e089c1da9390893b11d4071849c8c5f050425845ad82b21eb22d2c069173900f6340803c84f725cc4ec8957131a19fc02e42219a7e3af40af8e2c80b7374c6f0815f1a3100f640e868500b6194413d923b007a0bcc342881d0442213402d862f0cfe25345018a2708aa20d42c282670d6651ec557427b909a48ec01e82f30d0a2074110805b0c5e099c359867f05ca18a48df868309b61d144a68a03143a28bc10484550926161c31a9215103219ac3bf87730fe21d6c3d982cd08ca0d2c2d291b5033616fc13d86870b5a0a3c4d047458d0a207402d86518ca21b844fb46518d06213491d803d05e62074110805b0c5e099c33f82e508aa1a1c3598651242a1b8450a46518ee61b844ca943d128118be31789b880b72134110881d0d0a00f4179923b0e8a26e449a89a90d0626c42c3805b04ca1a1c4c4405b88aa1abc8cf89a30cfe206c3bf87d50fc6194402d89ab10d626ba3a2d19f0442213433f881d0d0a48ec35982670e8a253449e89370fda1a0c4a247ed88aa161c90a877f0faa1f8c328893f09ee46fca9789428e8b213413386b3233e088433f881d0d0a00f4172861b04121d1427b87ed0c6e21cc3bc89be90e71a1440e8221109a19fc8cf86b304ce186c104874509ee1fb443989f508ae0eb4a87868313f521ce342881d0442213433f919f0d66099c30d82090e8a13dc3f684550d0621cc50492150ee65462439c03d0d0a2074110884d0cfe467c35982670c3608243a284f70fda18dc17287788fdb2734aab8a11075a1fb441ac683145d1fb62c3863526051d16426919f0442207401e82e5237e20d44e68a27069a41d43f68745052e207a41ad1bf109a467c1108685106a27e44de886f833e546c50b48358d0e088422a91bf109a099c359919f0cfe20d44cb898b0b0a067c9274835903a18dc01e82e51069213640e8685007a0bf417982e524761a1c4c3863712de24c44bb896d106b50f4896884d10c1088601e82fd12ea35bc01e8835103a0bcc172822100b61fb43a282971541088634189eb106a20746be8687044120d640e8685007a0bcc91d89a71276278c4f489f30c3608248df86830c6e136c4f585870dc2279c8cf84f71376279441a84590142))) (q (q (ReplayFast.packedGroup 6 0x4e741dd80cf19f1015e3408057059612bc2a08a4b0006420c3448cb9197a32ec02dc263042a29b44fb865314be016c030812503121c9c89f809113ae295a165c0570282036c9e7800300ae0cb436a860b0d120ccc2f891ed01b6050452590830d02134465c8cbb096a098c1cf81531c924cbc5fb9051147a343416583c91345015e00186890d0232f465d80b3149e000c3408cbd016612bc3448cbb1972015c0a0939d0ae601bc4be89731a260e7c45485b31959293e45b865513ef27dca564a4b8746553a521cb2919c912de1d184b6947b36ec757816b1e010c8e5c285b306463492503c3a30ae212da4fdd1850da922de45b8a4a93f30eb401549c18ae2112245bca59291239ea2d9c6530cb2435473e81791b110cee1fe8db6846b16f44fd86531651002e11a949a8007000c9cc800a865f493497480aa81ef2a3c5e0400380061a0400580f7197a4faa07bca3d0ada14ac005800302a603dc8948143863a476207bc31d05e20cea030ccc702be32ca001ca3d001614ac2b580030aca0fa41cf81530d02018425a8143063a32f465c833d2462098a04eca071ced000e001800b22f228f2030c56d0851000e3408a3d0ada0c7403085310d122fc42b2852b0a8232ac0059387289e469c00140618d120e9c84d8a4e800729b418e85b3013a27e409288b703121c9c395913f0e2e2974030868d067207f4654826b10e203dc00189c080c3049417782f1065e50c4576806102c221c413b8d6893f3196432a8b1c916f16cc45b8a908d43194c32c8fa88b672c5c32986a08b370c4c2d943b9968a02b454a400b8da6002a110d44307d1074e37189f0801728f4298856d001648fc602859a801728f42b2856b0ada14c42a081d3078a4b3c1f4839f07721a0465e84b5016204dc0a18a6d0b3627ec11085a5064a085498f92ad0ca62eb452185f30e4e44fc4fc936500152a5e19482328bdf19dc2f74a8f99b237c41398de294ef158c0c442418c6609024fdccb714ee05644fd4a779a8e055c6994a6b83be3e0a528c5dd1c6e351c0bb8eec8bbb29442ee8d3294a305c40b58e9886470c8c54b4a439aca3b3c0b58e5292f329244bc8b5e864719540b58eae83a7074c51e85650d8a28f42b2856b0a6214ac5358e49148632f4191831f23fa02cc08343238d1232ec60283228597408478482cb20850c8e191865319e9290e51e852b1c9215942b5853114d6074c521831f23fa041c8418d10948712b42558a43067647f45284a6b8ada2c2a528c3391a46166a4aac9551483272c21889de92ab19b44aa84312b6d25564de898b134626fc4aa82691a2d242e00c92ba846729445c28157046620b632c8a988467294457086551059074e3408233027a074c25785310ada044c07f8015224a34a2191cc311e6e394c0b68a6a83a708cc09e8681195628f42a0856d0aca4ee4089813d096a0e7c0e995d7013d074e5288b8514ee074c89f872703122ddc1918b0e83a725f403a8d13272e074c4858d190caa412a4beca8f0caa25f251ec681095d281e32a8eae84671a041198565095d25e6374897884671a0451e84af0a62420c3408cab095e15b451e8cb9046634c48df926529e234bc5038137096a545451f4a0794822c344548a0719a22a840ac8cb29a631a0425785310a5628f472490831a5f12bc2b68c05020d34a6192859a947b1a0465584af0a5628f434091bf195632e49328b85095e15b45288531197a05646979379279634a46924d2f81660882694c6591a5128f665c8e491a260e9c51e4b7796ee2942655c3a30ad612de65584b6949f1a24898833c92e7293c32a897296ef2ddc32a8c309a4f292451b86e91435348e0fe85969a3319644854d1788b222e2689cd231a312c366ad8b0d02b2055c6974a0788c60f1c4dd42218442349c6898d17140d08ce1198e929a532e140ac8a909a4719646914d119a2233d667a8f3a905b20b45c24d278cb20882692cd830caa36ea691c6531f9d34667e3865520b9345e0ac81570cb234ca689c659196d08861108d1302b2055c6934d139aa605ac7204d118cb239e478d8ed899db1b9c4b44cb79c9635740b58ec6905b055c7574107996e041c416916a8bbb05b46cf41cf8bba01ba0cac1cf032a33b47d94a519e7e2942687cf0702ae3ada683c64b077620dc05786070032307495d8c3899f320dc057860700324b3267acefd02ae3aaa618cc311dea055c7504ccb9e62392c0b68ec693ef27dc6658d3a99e7515487c4cf19df2058c71a42998c120a621dcc3e900320ee48ed4ced849a3dca672ce531e8e05bc7674ce381d24b9a66ed29d09a6392266ccbc104f209d47a54cd7873e503a665c1631b8532e60368cb8997b019c03184b499770e9c2f58cb980d212d265bc1071c7532b6751904902f236aa4e1c13713852c166fc8f531db23e7c0d08f72846b2c140b181571db508a611a82289953050c1634c6583fe165a4d6c97b14360ba44d64c61946e26d417489829873192c97093a89863056c0b08e3e839f073c0ca4c139f92360c0bc8e76846f04ac863422b845608dc3084c058d1a47f25ffc60724092ac6302922e94ab29545584bf7a6964d025f8c39906f52f2e104935297833d347cc82771be52a5e76b8a971b052ed610588a0975f39fc7e982951eed08b611c822c975b3654744816b1dc92c9eaad85c9164d) (ReplayFast.packedGroup 6 0x2682587c6170c36252a42aca3b10aa2532586c98114660ba44d94b0981b24a72583d21313352c1618b899a9603118424e4afd8b52336a576c2eb05da25ba54cc9b7153228da567c31106322a9a2adc5850d66099ca3d90748a871acc56742c18a86156a15fc2c1057d156e57685470a9e3d022a1c5430ab52bb683085611e89156e2a9855b1e852b8670a8fe104ee3d92566ca310dbe28d2565cd6302ee3942547ca8f1471287e51889b3143e266a550c9ef09ba283254cd5dd14752a3e54789f2952318aca334a8f93720dcc4d04a6d9d6e53747834a6782e205dc71d4a5f827a53da020c03b0082108a52ecdbf02b23c1a52cd295146918f631e91a0857f0afc0374a578292282a52ad0791189293e4f9894d130e27344898a269497005ca9f4a4789ba3102270c4e117e50dc61b88020948705cc6ac4a3da0f613f2503c9e113ba269493c898c940b0d041c083688b7b1e341b445ad8b5a16f468e8163160d2756aef882d8dd2171e3708a3880b702741f085c71826194c02d45c78cb2171a04ec82d0139143e28789d50a362812287c50b0a1e274a4bec97d143a1474502497d8a16144450841978706065a4b9cf232821255606295a8929f47d416740978186025a2d6c1470b5917ee18585fa9217049c4a742ab86120aaa47cc2b72bc1076e0ed927c8597035416548a9873a23e23a8c1db25351b3622f902284b700dc12d4197818a065a363ce9d1de205bc820465f85ae0cf2316c62d0dc25712316cc4d16d9041e0a981068bbb05740b38d4a8b9f12dc56586d91599139622b8358896f1b843738ade88530a441478e6a882f0e9c1f3c6a309690f8686a8b3b20bd0f5e1eb86e70dc228ea1ebca1d0db2286a1dfcfcd0cb2416a191c32320b6342c1e4904e87772f4436689d30a3e27d219dd3a5173e2e5a191c32319fe0f1c682432387960f3482442cfa3060a1211ec3b30ea20f9a040c1f7010106fe30a861b1285020614381be801f42348e982de8007000c344800f027a0204340864b197a50ac25a83bb183a0efc0574235846a343c0ae81631c7508d67658e4f02de3d12119cccd198205bc66f422183f232a2040c003001e044c09e86890d0208cc0d0942b01024e64841823481031a04007813d096a0e7ca158cbd095e08cc001857301020b2c196823c8103000c11986812106003ca1f84af0ae604f4a1586890342044c110832d0666134c3628e49010108f61ae86d4810308f43298080847b370482181711e1108ce340800f027a50ac0018689197608cc9549355247e0c8a119c23d0d02003c09e84b5073e12bca15868919760fa49cc857326aa08ca165d34725ad08f6340800f027a50ac3448cbb047a4e640898232847b1a04007813d00061a2465d942b095e15cc689943f027a460426992f31c910186075928880af0cec8294055857a0cfa007cc0500ae000c344800f082e015403083e125be1a0465d8235284221dc0a984f5095d018602a805700061a240308681140e4b7c1dd406180ae015420b80d7253a003c001868921060184340823503430e9c84d4055801e000c34082cb0342000c34482cb078a015c20b800f17e2420c11e83dd07ae0b3c06b8054859f041c53385ad0b7a2c34678865f161108f6007868104790b2e3408057082e035c00780030852192c16782ca8853035c00186892106292c2bf9187253a08d2167c2cf0afd0b2e34484b70595105e00780570d024b7c001868912e506869c681a0847b000c0d0c57f095d015602a887727d501861f089c080ab13440a9400f80c2000c19686d50c161814340939d00ae05042148573001e510c1f3400f86660cb48f686d50c1615cc26881530d121a3485485f1066a4b7c06a800f00aa0854117887919ba0684040c5dd1df90186001806106561b543058689066247b43638681273a015c96f84290ae613440a9832280c301843408057000610a42b9808127da21dc989815281031a04001868919764e74272805680c3000c344868100c24e7402b92df01aa050494e809b08524a44040807f0ae60854a8a887709aa173c1d38b8b0bc6053c316823d064e1a3420b8b110bba2e740bb8e36882f19645828b01148e105c0bd89548b9f015c06a929d00061a049ce84e5a5be0c8a0d0c6531fe63dbc7138f9703423c22059c9cf13be13944e9405b8cb2435454881791cf9015e60280570d02000c34484af197a016c05980af0c96242c8cd405b8b9e1a0425785710ae6150465e8cb900061a2465d805b149d21de18e82f123d9173e00186810d12015c65d84af044252fc2bf85cf087e2fc44fb8d550d3627fc51589dd10ee259a110c141273a08822e7c57f087e46322e3c1791a49015e60280030d021a2402b939f0c961a3418e806111520ca419290a914aa0a1c4be941f01a24ffc05786070032005c60e92bb213630e42108afd0a82281c3628a4317ee18b4131943103b22cdc51e85c7174a03042e78c610dc652422e7cccf02ae330a2e3c5cf0b8e28aa51ec5bb1d7e275e34d898292fb000c02b939f11520c9419486890d02018418e83bb140e510483e86c502a627dc0838d550d36105a454c0030d121a0402b8061115212dc221897d236632ec0058655148525f6340800300ae1a2403089739976293a454c0030d121a0402b85b38c960eec65e8cf885974b0c68340618c96)) (q (ReplayFast.packedGroup 6 0xf4458689b30622322a1e8c6d9139627c44db89df1402261421884550cfe46e46518ca508c231ea02fc503099a141c26d81c324f64c1c4608b11174228ec4f08a03139a27cc4d0861708620eac0568455021610043d187a10f521ef43cc87250dfa11ec1e8818503064844096805e97431b644e589df08620eac3f44b0f8a0e136c17280a705de1a1c17d8229159f2c1c326cacf099733ec4dc4229845228ec50189cd19be26e2114c6430da221143b886f9174226dc4a5943d133d029e3528503099616fc053833d161e0c0c11486830c99337e4f9882713412c3e1728503099a0bc40e1959505c61824a339307161e293e36c8a4e961f26144a591571449029e17284db060a2c3c6458a3b139a28d44dc89870c32029c4b54c8b99161b644f689b313fa337c4c04c8b93e226dc4ef8a01130a099c22a95350cfe54ca587c3250a0e0bc40e1831b161e4c1c4608d5d1476278450189cd13e6261c4a689a10d5a10c41d584550cee099412c820519164c0a6aecb0f0d5e1b644e589df133e252c8508431075609641028845191641b25e0cd5d0db227845e089cc9abb272c4ef8bc188622f0266fc2672139190e31b864313b52e8636c89c7246627b221ec39108790cee21f833a86fb0df466f470f828e1c3a2adc67d0ab5137626e8ba097e705745f948dd8a1a4822137c67d04dd0bd603482f48bef17dc46e4ba18cf62e8245dc309117529de0648a768e8714843a1449d870a12725a0c67b168116f62de86f49ab7037c1d181549aaf1b744f74bb7a5c62eda6a9d2e30dba28da6a4c5732831351e4f68a21069a271a245c48b022d3516512834d139535065fa8bc7180218fc5f54acf8db22b3a69fc1fb050934ee15e933e9a67048c12e45b58b6a178a698d2db084934be190833c9a5747ec4cd4b6b96d61b6c36f8b6892f325e44cd4d2981b6098a692cab104762ffc3a681ba9a471954adf4d1d9a321a747ec4d198d361a647ea4d119b163c82687c06b00da0b1a686ce2f02be3502684c6990d3a3f8a683cd971d1605ac7734d05a72a506267ac1e903c63d62350c6a1202e19547d2424b849633d2018d0a5006117b610085ed00d60b1a46fc7b111bd2ebe34e849e96db083c8e949458dba25122dcc5b9175e3a2c1498f8096d72db45b586e516c12a9e6fa8f9b04ee3d3a535c1ed14d5233e34f8a188b732ebc148828f1cc510a646784291d090dc66e68deb052a37fa125c24704950d7609781271c0d0106020837108450cee1f4835d0676521a02bc05707ea0fec6d7443d8cae10f2270c4e10b720a0a254c21d0345129e25484a700dd073e2ed81ce92af255c6f382731bfd092e1258d72836f07ec0db4a9d95762a741b98aa69a07563c6014d01871e127a12dc0bd04b533fe107863115622ffc3084cf9a03611d474a4cf59ee235fa678c6dd05ed339636d8b3099ab177c8dd4bbb88e211dc7484bb7976e1b745dd45ab86c616aa636d40b0d55198e102866325712e6e32e8cd496ab30ac5aa8bea95bf2e6c636434795be2b5c36e8ada819b0d1c0664ce185f6247402a4cd58cca199c66a84c699bf42d41bd4c2da022403c2398e8c97cb1b8c6164bdf97be1b745f14be197c21b8c5f24c4798861b8c623447988b2144c1b190f308f21f5c3fa86992241337601e95de99b7211c42294f911f933662e487e699ab1accab34cd18b4a0cf2667c6990d363f722f3d5810bce24341d2842294ab09a440d4821861e29544104ccd8d4e0cf2665cfe11d3e0a4c7c54cc7849609347ba4cc3a06e19647da4cc1a006194c7fd43b78c0e182c1db947c948f3b040b78e448a13142468044eb97e63b0c0bd8e2889c30e6c9be814e893313842758a46892f125c24c956a892f125c6034cb783f206da228c06b00c611425e0cbc1199513862708c0294cf299c6d18e9d02d63bc2533ca671a9605b469b4ab995723b24799816d1c99301665b8c051d3605ac6d04c0582da05c469a45cd8b9a3302387c70f195a05b469c4bad9f923bfc80a8d051c3e2eb47f545cd8b9a3012660c5cd1e86152c79c446d818607a42364cbb9f8a404c6818efb1c3a2eb47f44b9d973a3ccc5ce8ec902e2357a659ccb31e0932de6a48eef02ee38e2387c171195911b610f870f08d932ce7e58d091c46406c7f68bad919649cc2364509975a1422656cda51de605ac74f46c79e0e3adc0b686c6995740f4759816d1e0931368d9842298730e840a74c31824604a46e84375a56a00641ba4c1d983a056caa14c1d9de605946a64bad975a2c0c71e81691c61304e06f92ca95fb008c57e887e980b15742a38f3c97e705bc0ba8e4697a315747254bc19782056c0ab8e9897833bb40b08e36960339ec7df8b011f852eb60ad81571d3d2e1e0ac81571a552ae65c38ab8973b2e7477781591b412e760ad81651a9127664ec8d1a972f369474f815f1e692cde18b9102964b2e5c7044937966e2c9401e8a192ad21b7449b4b25966e12ca4bdc6d9133512ce2598a1a9283286c4bd82ed12812c8e5918b250db22c825cbd00708ba117c7014b8b936a26e436e89b296ef293c51d45098a123b3257eccd515fa338259dc9b7130a0b9c4a542eb936628cc1758946966f1b1452c4b29862e0c444c44a5987ae2962588c7ad16212c7693b89b2962f253436e89489623254c18c8b10960f2c145834b118626) (q (ReplayFast.packedGroup 6 0x4e7c3458689063a46cc1e0837900b1017e030805f000a159c50784f513960cf44ef83ab1476149421685fd12d10cf6587868720de1a1451d899f146618dc4f886af1402440429184550216218419e8c7f0bde211232fd13113ed0f06a5283c08bfb0c643f445d785de5212260c3d10d3a355223cd18d0b59111e50189a113c221f4517432f940627cc4d08843137108369718c4680c32c3c342806083871b644c0406180be070c587805f000a159c03084470db21a1c4fe89ed08aa148c4e3888b085a266c18b810b041a190caa989db22b2227408b83ab0f4e212472880a30f3a16b436692a913b108364f689c70882110c233906f028e440419e832f130208344d944478d0e280c4f984550cee273444586ad1342042c22389e12aa614841d581171d6631fc23c8987148e09946ea881b0f361b3223cc2bd0d061aac51785bf0e49111e4d089f314062734220844308ce41bc880833d065e2fe44dc8309104d111669189f687ff034c8ce433d8882110c233832f0d561a0c19e814518de229a19ed4a525524cdca50832119a10cbe355832f269a051449182198cbe0cfa02fc4bb000a10b426d805f1476140c4f8843f088e11142fe89df14660ebc28c91350fae1bec3d2880310960ffc36e8a3708ce1a143558a010b7e54d41b18305145a0cf42eb8257144a185432d405f800a136c02f843f0432113e3428b0e84332c3c10c84c113e6113c501421989762a5c21684790d0e1b64901899b0432276a23cc9f313c228d431c930522a1100e782869d1dc50cbe35582ef0d060cfc197940a80bf12ec281400580be13d40028a0f13ca070c20189ab08f21256346899288f30dcc3408a0c8807160429789f50a62274c346868913262824983874321ca21f20e1c4f500c332945084005800a01844f884db0b0214c44ef94d90faa1ef42c0852f140214c44ef868d0d12267c3a18a2c80c300142c0852f0a62017c27a84db00c2210423c867702a6070c23c86770d1a1d14323924b015a1a243f6840313520dcc4c841c393a227740e18495102511e64e789e313de11e442bc68913d5210634080048fdb0d8c4d88c1513311d164a9895b182a25420e1c9a513a230544c640618b0214bc29884db0d121a0498381c30dc6215c4ee80ad080500160028061136e160451d84db0a0e25a4462884521fa1dc442845fd8c8a25a2030cb0f000a018434284c18db226cc4fe85fb10cd0186030844f0d0a280a227c9b90cee305434389a080c321044f9400580be00145878a3b09ea136c67d8a330c6e27c422b85810a0e1ac48508317108a113c87e89df09821d1403085fd0bdf49844c24299929a485c4c34005961e1a1c02f82990b0213d40e193070d0a1604283853f00c21fb422b86770d621b64501898704ca17bc42a8633041e001451788238b0e208c47d48418db227b214cc9f305321602409c31f173a204c55c47258e86439489043b398f6166a1a5c34106d1040e66d90a080c3040c03042998db2070a081d3f70d060bbc15e872500aa0a141d081ff248501861d993f70d060bbc02a872503fe040c87c941f00c24efc6984103a92a0b842d28a3f2b3e0a6202fcc2b00bd029e37189dc80bf140c5c78b0f09b6029c281805f15da160429486870696190c08189cb1402267c4ef8a3310822182081c6d90d0e27f44e389b3160a27b44cd86771896209c4a382e5161a040c8424aed95da280c3428693151d2bb658789f30d0e2bb202fcb0f014e017c2c0488b8c2e188c4e3405f8a061a141a5854109b6141c29481c300be190c36c89cb13be222c3cb9067214233ee343899e80bf070c26d89f3147627344f0888b0f3a20ec91982e500bd337e4c592791391329636c8a0a99470e3c250914325652106420888a8207040c39282bd05f6486414245338f5e14ca1e0c3c109b1040e0819181003a328a5c6cd031461290e5218b8c9887310c28b8c28994701ac1ab4c8b85de0a1a5dec6e31779100e4ff8403145531ee0e38668988b071ca364c2b8b0214ac28146698cd251925f9c2690b3520c64188c44978336346ba82931a592bb64dc8a3b13420c2442182e526ce2fe2498caed126a0ba44984b8d985e145c6244b699a12333c81f4b079a32347480e4b038dc62832418cb8d18562da44188ada952f2a5c501851714212a5e28e852313e9290e28e9544814f029c5214a47a6aa4604081934d00c6005483780b10b590f461e8943b02ce058c69a43d1a3c63d0a053c0a707a21c9669d86aa87a3290c053850309b61aac2c085070a56149c2948725038628d415e83d08e4b140c26686ab05724c2c54b8bc0814f029c52144eb948e05740b18e2e814f029c39242298a122fcc2758b031c61029e28193550d0a150426d85810a0e13342958529014e1a1c63d8b0726ce0b9417d8228960f0c145e08b0698f70bbc02f40a7814e017c3528339183b1a1c1904ba1841e16925c7c5270b011c963928a438a06290c587cb0f146228d436b8a32961f354ca114a438a561602460c16909d51ea63d488c102ea05a40be8d3c91831ea460e8ecd02e2358a3d4c7a91182290c76148c182ba059c6a147a9983a3cd23d0c2b5050d1c9639285808f33149429189d08e4b140c2a084db0a0e14ac2938529161e017c84283d113c2273451a89f3130e10c45c78e05200a118480943d18c86) (ReplayFast.packedGroup 6 0x1a241838663007a1a344204307860e497434588570dfa0c1c331861b0d1a000c92f898d13221ba44ca89c50eb614c40a989931066052428b825908060ca476d461b8dfa186c31a88570cc6082418385870d6600f434689912a821fc483683af0ec5215e183803d0ff31a344ce46fd860e48ec37e47639326271442146fd8d1a24ca183c83310ae198c01e830724762522183c307038e082c320826906e627b4a9c94d10b8a09563fc87630dfa05ac12a48578cc600f4419830710e60dcc4f681c710ad21ce18382091462096412788a105ca42945114857a9a243bca6a484d8b8a18fa331d25f007a26d44d9866310871ba4aef4663a4be26c43468989007a26d44d38671136648ec49a861b0b8a18d44e2919f1356268c3588457075a20cc0e38662908328ac4cc837313d506e613382e7037120ce413895f12ca21cc413895f12ca00f4676482792ca24bc980930912d5207e28b8abc868f0d1c9718ad90dc62b7240dc9311675204ea7089b88baf086434685d68fdb15940024495841a4b8c24a85088fd302bc3ee45d786061f02275c4eb1dd23a540ab8f2c84330c0c00285d70aca32f465c87c1088a491443b8ca904c608623e0c6b5161d1e9ea0f833e8baf001418192e3151e000c4cd8a3113da0dcc4d945098a12310a181c687000a12948fe85d70f4e0c0c25684ab0aca1fa43f6800313e6000c33b84910d5a204c4c38a971422280c132810b18fe1f02409c2ef00aa09f49fb81f72552165c2d647ed8fd21e9c00284a5000626823f4c6d90f4d175e00284a50f4e000c2eb86d913e5175e002856506061e9c25280030db2280c00185d7134219dc3568455260e261c13287e1904620d22ebc2bd0bae4e6464547db88aa483444e87bb0bf246a23d3c00506061a0425289ed146a27f424887a70c8a4c1a3d3c455113a266a3cdcb7f181e2f4c61d8bf31585142628e8523181d0cbe59484ca86071a0400284ad09560c0c48e84a509b60c84588879b065e1424172884c8f371ad44cd82eb136627f442189ec8a131ad4284832f8db20cba181c681060613d4002856502a612948fe83210451142636c8bf88607001425684ab0606338425284db0a12000c4cd89651116260460589b28a130c8466643038d021ad42848303291d142615e8d2e8453142446082288ccf488498582868cbf0d342ad45eba07a40ac2308e14835706ac14245678db22f22128c0ad0e961e94900865904a100ae0a4867704ce0ba435e802b10661804a85405d8b82017224ac51717c911365df8bbd17710f46636833e867b337c4d142ab8c32189c4a342719aae27b2002c005067a0f4427b82711356279401e8a0d06e61252138c4fb04e2268c4dd803d13920dcc346898a84e3136c155844d007a09c4518837324b909c6a7987db225a1f5c30c8271103d113622b86b1136600f44da8671089a26bca91896f0d1a262413282ad0ace1a243ad89b1060a520440f4567934a21a440f444d8ce20eb41a685c909ce4bf4283954c85570eb44f689a70c320524155897504ce48ec49d82e717362f2c31a885685570c0434695231276263c4f482ab0b0a1dd4a71863b103d09c631d827087a3001492f833d800a13ec27b803d067a0f442f583d1007a113428e8566867b00f427d84f705ee46442f582f7007a159c17b803d067a28c44f68a210bdf1474ac2433d85ee147419e45eb9392164e36e89c6889b00f42268567941a11e636e8a0a889b00f42268a3113da26cc18881490ce252ecac28267144222fc852444d8dba18dc01e89b513de0c448d043d1807a273451c8a11146a27cc4dc814929e6164c3ed8a27225a4294a9182e505fe261c937894c867b0bdc01e833d0ffe355a19ec2f70c6e00f43eb86fb10961b744f78a232142193c4ce820321bd09c610592590cce0282002c3d104e2017c002856709b61a3423c86810bd60cf427a868b2aa6045a19ec56709b61a3423c85eb231a1a249aa850307b211342f7833d0cbe02b428d8dbd1a9a36b468d814908c2269a32fc98d114a26922f7c95912a60dcc4a8444d92ce2774056844c8bd71a24220864b087e110c345939f18b641dc08b811900d2007400a85eb06f202bc2f783a9085517be2f78ff5067a145c32f45ef946e28c451589b512ce27fc506888b0c76161c0a4820b08b21f8223cc68108f21a34344868b18b616b4051840d089a0cf42f7865f94021b8c4fe45ef8a2e130c0a48ef91c7a11d478244c3a98e26da226ca2b133a26d44b38cb514190f4613880050ace111402f433d94161b8c507428393fe26444f18373135109c6138815309ea00142b3805f02a61a3449c868105061a2c88042838d1a1a2434583d105060cf422683a513ee1a644ff89dd145626744da8bf312cd0cf6220806084e3001402f84db0ace1e6c49c868d028e1a2418e924510ee1a2c34086d523da17bc880865f0c0a0b941ec84f52642130c541827106791e6e18e939e8e8b2d1c5ed81c715691b366168bbb19f1111618e89fa8507037c1418445116d197e92288770d1a17bc226954f2a0608622f7ca3f1a1e0862261c567231a1a2418e924510ee1a3434589fb1752440428183d91522178c56f89f6867b1af441d883322a61fd43e8833d1462130c60f8b1314ea2abc61144c389862d645628c3d10fa2f5219ec3d109821a6432f406198b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21cc2bd486590e62192224c873089114be439852e80bf21cc02f430390e60c0a002c8730009175e43985d6921321cc6ad442f90e610ba0e7c873039d129e43984a691ef21cc5d342bf90e60afa453c873114d23c643995c8811321cc04448e790e6242243cc87310f1237643995c6918321cc5ba48bf90e62ada45ec873124d05564398154882721cc209424590e6091245dc873124522e64399118900b21cc40248b790e6247a45ac873123922be439891a915721cc48c48a590e6245a450c8731229226e43990ba804321cc010406f90e601ba233c87308cd00fe01f856117a100fe01f8ea8884b18343078424912f1a9c19f48939dfe196476d488d82ee38f2445c1631ab1221e87e93168d73187c35c487d8c5653aa439c87311260c1c01e888d11361b74443487390e6226c36c888690e7221c34086e31119217e352959890af0cb498e8ab117fe109a02bc05720ad21465ef8be6906318cc945481f85f6487c8ef91a3057641ca3e9c67f29c91f0e32291588f4f18e41d58431080102d61f980b5112d1ae622b83ad238d16660a4845904d20c2457186b90b3112f62b487ec85a312f4168479b9de60c9c766476f819e54aa3accedf1d0205ac6c641038cfe115c13281028c471a2c9474489891247f213ec2ef04f9184631189f888a303b48f043dfa4420a1a1eac3a500c60f5422883df081e1842369c0e921b1106620c91c88a371d64508851b13c1191e14093248c3b09d49e489028b9b0e940a745b3a54e4f8229dc3dd2a4d14d620491c8898313340759286895f0804486434f87120d3a1fdc3fb1b263fac1fb8fe687f70fec6c783f51b210fee1fd88aa893b187469c44979fda09d4711447b88be1272224c18d031601ba201c4ef24650ee63ff87d50f6a51c413c87f6872f267c51d8a0113be0f0c51642c18aca16b2127c8751c32118482a41a188be126a083c641038e52e2030cead1fd60a4c7c7403b8d0200ea01fc5631c9900ee3458307034201840838397007e00ec18f831d065a2d5408591b7049e136c16095df092e143423d88310f760dcc54e90fd0ee221445fa42c18a621a2400285710b65093e18381a1020e00ec18f831d065a093c2978b8c849f0cb4aef84af0da60b020d0c1a1063e47f48418061020e0e5c01f831d065a095c18281530b5a141c183824e83430c1c18e806103420c7c2838107072e00fc12b8305049f28dc1b98bf516aa2a741dc8bc684332d5454e8bc70b3630020d0c32d063a0c7c03081a100762194aef41a1a106150429d81530b5a045c8fe806b26661732030c307007e0e5c083821900c214d429b95df063e0c7412b830516aa100c5f18adb180e02b432388dd0f8614e2030c2192bbe093c10c8061063e0c9401f8397020e1304224868906520cb42e6876f03420c1c51b476f8d1647f2260d087146e100e1b989f080c3192c030424fa83e316c8414219820e0c7c18e89c5171a0cb401d852b10be2192083c219020e00ec196868b00061e6c5244219872e00fc2018a3083433554260869b034227da030c05900c24ca2083c1071606282a083c03f072e09a401d832d04ae0c140a488c7020e47fc3bb86fb0d16086412786e3000614bc43285070ede1adc3d388f11a2e2f323d3cab5291a2afa127c149146219b41278abd103e1164aa488ba849f09a412787d3117211643d347d38a2e1e9e3448c20843309a450c8a490cda305c3d38ac8820f1a2c01f83970d761ae457188c700760c7c19681070432292460b4107807e0e5c35d86b915c61ad401d8325063e0c74196810721061f4c69389fc820f0ba435d86b915c6041c33389768fa714bc90191268f4f145c68b43978d02215c35a831f12f2215c18f899b0d020e5c01f803b065a095c182852f0f4d0ee6105814907711e9e3718a9b16b22d1c5be8b4e877311643e943978d0221f401d8329064a0c7c196888b072e1a2c34483b910ca000c4cd43b9a1062d7454a8a1916a22d141dc85211b261a7443943978c96316c1de87a7084e10ac030c0df072e0182445c857063e1504524899a90fb215c35a831f0a561a044bc487387e602b41b190831b7a2fc46d847d3a4160ebc3e9874690af0c1c18f899e8f3714ac43247498292146c1d793188a5f1a2c298852e807f0c7c18e803f131114be001886487a30f442c1429b894a000a01fc6810e9200ec18f831d065a095c1828689215226c429788570f36071c43281a110be28c434591fd007e1a6c14d4865800a15f242fc68b00051e6e55286e3154514be18e868913620c7c854832d00761d2442f88650a5e14c429585d70b06000c3cd4865863a215c3a4485fa82a26c442b852f0a6214aca14885f0dc61e6e5518b7116f231143cd485f93622a945bd8b73038e02b46bb485794922e0a3a4c307063a26da14dc329065a3c54129941f1cc2055c76942539e2a35c40af8e60807f071c01f403b863a00ec432403f84a63c5c0af8e6e80770ca4192831f065a0c1442f86890d0200fc01d88bd06e622d201fc92106e623da01dc20b04d2071c32088570e921d1c8a38771053642b401f803b2ab205ac6a8457b800a15ea42bc339067e0c148ae484189c60eb432782030119040e2fb81028ec7435c47346fd862e433491a41b9841206e2331c30d063226e231ec3110a3a18f230dc4e9115d100e1b989ec860f) (ReplayFast.packedGroup 6 0x896218827913c20894371868113b909e636c82258862277c112823f807a2772112c43113be1b7418389e0842f1b744f0419f99ba286a0cec45f256503d60158a1081e722ac00288ae8127521425e911680ef01dc4fe4091811e27f203bc09114020c1c01e80771405024636c8a030d1a1a04141408f80ee00f4046c6d9140101de36e89fe80bb15d4002402b93e601dc04689870056163445189b927ea115c3589307146a268402e8834811b00ac0478077007a261c046894c811f01dc01e89f30976236a046c9b9260e28d451d8855011a0a6203bc077161d023641f829680ef00ac25d81bf137100ae4f98077011a261c4a68621037200ac8cf8a1c811b27cc03b8987146a1854327802b897628ec46d802a80ef27cc03b89b9139a138c1a683ad08ae023c4c3867d041e02443eb87d50df6454c3da883d142e11ac13c8675011a28ea048c9cd01e602443ff408d85f218c4046409189762a5c3478a2f0b8228d203bc9cd01261ecc3cb80f301ea16444c3819d0b1e009c133808f042a19f41d689f308ae138c91287f7098e11941e780c504f20e4c44c8701227e4d640488077286d001e003935e81eb024c3f183151399024e4e687d129e627ca047c0f3130e19f42c286b106b227cc22b808f11d623a45328b6f0c42067c13382e7041208fc10b91712b1207ac04980f523ee09fa10bc457042d024e10482e7033e188422b87050e22024c11282178a861d02049c217012508fe2e58bb8842f0b9c03a83b1042d023e1ac89f301e6261c1fa854107a608fc44c808e847f07ac0f688d91371023e11f87eb0f7219f4263861f075a138c1a6879f079e115c0cf8b410726234c04780230fc651c402987b1068610ec2e4851729d10f4e1ac89f309c60d3430f83ad01e6261c33e88b111660fe459a8a890d7a0f4c30843f981e60fe401e8a8687f3172454243f58cfa0fd430f819f07f213745fd865087f3067c30f891309ba317a1fac4df14e22a04272854b11c50f4e41d883922a61e743da8a1707a65004263819d00ea0e440628baa86b3163425d81bf16ed03ce07989cc840f145c26440f393e6139c28b89f309c6115c4c3882506b203cc10395870cfa0eb498a849109ce141c3f186b109760fd433e85850efd0fd621682670af2140c137c2f71371081e358845709c60d6433e83ad262a10d41c788250fd61ee43fb84c7040e127c3e6880f0dd5081e1a6861504de53ea079c9f3139a115c4c3867d0b0a1ac41d6834d09c6187c46a84e7104a0d6498a87e30fd60e3c2a287d10f7251fc3fb84c700ea03cc1fa8911040e1f2c28b95ac87eb261c41287eb0f721fdc07988d50fc61f44a3f8075069a138c22b84e706b20eb433e93150a8a10b41c784910a0e187c2c286b109762264103884f2af61ad437643438fa2522a103c0c500461e44389843b01220fe41fa86ff0686081c00344c788ae138c1a687f70252119210bc4570412099c3a982d30eea1ddc8a986fb20ea118c26341bf85ee1edc0df86dd040700f44f741bf807a46444068a23101a00f4405941724761edc5068585232206fc17b8637007a209c271834d0a3a1ffca3887d70df61e74050884b0406085c85090df14b5209e22b82f7007a0bcc87a851d1556298c17b82f321ea00f49428849108e454c3fa88271762512c5578b3d23a2260a413c2f321ea0bdc357803d0d222cf4619861b1305203667887b690170bdc37087b7901a202c3db480d8f6e203417b41038a3a040a406c82713da282ca8b89c68f6f0bdc01e92688d73042c4c444df89be138c4f3457b894a15ea338c14d1179193e8d8864f007a2512327d1b1007a55a43748a388c7b193c3db87f68bdf3fbc7c982931d69170e593898289cb238c2a386b8892f125c80d411382260a9414343a9894a170c108c21105e61b1410891910c36202c17b8917094a124426d84f724760ea44c1894914462724506819f08ae2d021d4c4f7122e1b745108a0b0bde271a108c68f0422467c31e4211894a08444da86b3146228ac31a8587122e272430c867109ca136c27191bf2a2a28345118bf71292149c268882504120ea4a5b44e5922e129424884e5130619fc1338a2b0c6a161c4068a0d231e13dc4ee91bf075610c45118bf7262920363598457075a203440494e3144643a44a444e5a5e613a4a9184db141a288c5fb84e48ce312945188a370db21a2c51c463d894a170e3458b0e842312943458b0f123226cc3598a290b0e245c338821112ba13ec9768a0b237e54544c084571442251c1338ca08423246448b89b31452128c25289c70c7a4bcc8df951513020d7c2f18a21128e2c7413385c304220d34828845b0ab518f63458a35122e13dc31e8a0a92331b8c48c8a2d060e1b745174919922e1b8c48c85871242257435986710dba247c18384fb25da28448df9515130e115c513894d04ce51ec66c49218c6a161c48b86e31232124436e891d123e18641838921142213a429384f709a613444c3910b2a2a051c1d4826705ca2f2c4a64921860e186431a85870d6619c422b84e3075a53b45139523130e48ec13395711299247e3458a3a923b272c48dc307139924664db83071111245e25289ef122e27cc4f6830703a5245e2528270922b183430480d3106d21ce09b88e690430b9c41044f189e20cea25ec87309791fb643987ec8af7)) (q (ReplayFast.packedGroup 6 0x13419a8c82809b04d400890db065232040ad8c90808b12fc64e4011854e321c1ad8135053e32440e68c93002207640f081dd193e322445c80db01a205946414011808a31e401281cd19260d6c09a82a7190e00dc0268c99051a010c2c585890b0e072c39f87390e7a1e5400881f9049a32240178c97071e4b4c3818c75016e02fc5098c7727b63252017c39d01be00ba126c35b002207e4146858b0b0e0a9c64381cb0e72011463c8025039a324c14f8c91006e013464c8043285e325c1ce892b005e320c069816582ca31da008c28d0b16161c1538c8703961cec39881cd19260d6c09a804d193216146428751042a09341c78393192e327c45d82011912004410e8c74849b0a342c58587054e321c0e5858506b6011439f88010e7a31e401281cd192604d401b804d1932010c38180b711e2327c34c85d2839b07349aa8c78839b013464c838b06b60a7c64882a7190e0a34021858b0b0e118405d87890ef61cf438e81cb039a07741268c8918ee03448d992a119010d6e1538c87009a3264146858b0b0e32340ef81cb0e761e0c9aa8c7906b6324c1fec38b01750d6e1468c8d054e321c0ef858b0b0e072c39d804d19321cfc4008125193e4d5463c82870e620a9464283a10b3a45a400f835a854b162c2c2827703490a860ff88b882570e8414281fb0b3a1a1c2f441258b0e161434f81ed0726174a05dc5890b0a11841a9404d8176049464382a10099049605d869303be078464693bb193d02ee0228c79004a04dc14680430b16161c1538c87006e072c39c8125190604ac1528c7701761bd41bf84b507fa325c1c483830722324c64a9249193d0ff69c283f982ce3272152c12b051a162c2c382a7190e072c39d8037008a31e401285891732320407286f3054701d4218412d87464ac2095c28d0b16161c1538c8703961cfc3ca858902550496146858b0b0e0a9c64381cb0e7e1e542c48125025711bc2418487193a32549d5836b192e0fcc1fe918d18ed0496146858b0b0e0a9c64381cb0e7600dc0228c79004a1624ada8c8101ca10ea091c1f11149047e2438c950072010c08e838727a904762c4858708de121c64a838706d103a60ee81e1191221e464f4045808a0a94026cc8d03be0132022d095051a162c2c380450e72072c026c2a7190d0116152826b191a0a343b280438b16161c026804319060494095811f18f2323463e8045051a0a8484a8c8725320a8a022c0431906047c63e812518f204b43698c98808703a4021845118fa0474a1f8c78808703a40218c8d024e048463c922118f9010e6408043008a31e2027c4350de1011608e8c7d025232640748488808703a402785890b0e0fe43c7804318fa338c2378369091a3252021c0450086013c026811b0b1616242c2812301ce326420082a30e5e1cdc378877b00f201d463b8c75019e4e941e2835119260e7c3ae88ff00dd10061fc87fd01d2013c02685870b0a1aa43538c9f195217440fe956c87f30134398933f0547162c2c2826b05020fe2074c28d008a010c026858b0b12161c0748c7d023a048463c8c8d0546321c0e5873b0e62100464080e708771bcc21ac07900ea31dc218d2df18e910062c5858501fa1fbc20042a381d231f409082a31919100613583f9834a3212074c28d008a010c026858b0b12161c1fc8c770802038407680e9190231e403c81270de6323439d82a10396321a200c11b217d0fe608d80cf279642fa1face151bb205b46ea43d3a0023a2c0bc8d96879f3f840bc8d8c876304740128035070a56921acc69d0eb10d0e6568315862a05cc0b78d2c862b350c0bc8e3085f355e47fb429999ba12cc34095de852f3374259428385ca53ea13fc6370c722f9a108c21103a60894587427987522192112c685014f074c053823f044a20cc05687a70f461fcc3418687088d089605381d3047e084411286d9075618e4500827910921e9420080ad106509e64308cfa847f14942908a02842f166c085852106c619a20e9c2110d121a040e98a2b0dc628b20e9c681014e08440e986cb047e28dc48f8216847f084411f83c50a0a1a0405386e30d5a12f430c868d133a20cc30182050416252443b89b483a7074c13f423f847e09e413fc68113dd09e613c86e7047e1a0450c868b09de029c4ff852104fe20cc9468869015a36fc2958a0c84ff029c001857d0a562834434883284f308fc1088681146d08fe10881d3014e0844371868b042f2804344868d145a267c2e2872484230c1c050c0a1007a029c1128211147225143628a3909b613dc50689ef214a44d43b18a228423028405382250dba0eac8528a2713e619bc2e4911d2629067e183882c814300f40538639044a18641e2821709b61afc108819f09ee12f411f8a0d13de0c1c51c8519226a329c3eb80a105e60bfc2f289b4833f084401e86b5033e0c1c2e342118d6a0844374819e8423085c35f83c509ee12f411f8211000a0c1c11283310a363fac34e90588423089401e82170d7e13dc25e8307078a08fc17f8211077632f465c86dd129a20cc13182591f9108fe4e093510009085e01e80a7075618e418382f305fe0bf48df821711120eac31c86190dba1acc4a68987144e08242c294b719b1085e4da8949130628e451186b3041245543ba9518814f029c4ef823f042e029c18389de814f029c36c868113c1) (ReplayFast.packedGroup 6 0x327c64a814101ba1734217803991de00de6438c8d03b63212019c77b0e3a004463e8033256631e2019c7810052004463e80350b16162496b80e101d61bc421a8c80805f1e040088c7d006a162c2c480e7009d004601980112b4e31e2008c011006600dc64e8133005e324c0218587251e11bc01c878f0f8e281464a848719320e2c230849b0a821514a0e8c96807300440198451190203940178c930052162c2c485850f060ff464c8487192a00e41c086f306a201e403a83c518ee01ec63a4037806604cc0178c930022161c2459221251e12fc64a8c7908de32641c2834b172a02ea019cc83002200cc0768c98806700cc008922118f200bc64980430716118405d87830ef61f1c38e849b271611bc08e40338022488463c802f1926161c0198c990716152423080bb193a1e043bd878d0e3a4e2ca228c8101c244044cb846f06963252019c011097e0132017c0110066325c024802f1906157c2a68045193100be01b8c810022488463c802f191204cc94791e10036043c64f811102463234143873322d21c6408a410f80224a3c23781330092488463c8025005e32240198c97019616242c3858503d60e4432b811f0ba232643fd85450f1a32741b4848b1929012600892210066325c0178c890b0e16140248133251e478408787af0e66048c64f81eb0722195c2e84123803631e40888c8d050e07a415291691909043e008804923c2006c9478133006e32049108c790e32043c64f8111191a0a1c8b48115a6fe3212088c6a510be0a2c34793c2821f1f2c0088049251e11bc9108c79004a00bc6448033192e032c02181eb023e326434c8d00809300bc64480431906012439595ce809300cc64b80110b121e1402491fd097e11bc2438c9d27563252024c7850022488463c8c83004a00cc64b802f1912010c2c4858719320e3c0878c9500920da49d98c8c821f00cc64b8c99071e1e4401b8011244200bc644810f08de47241f9882a821f326463c8c8126ea326c077c005053100de008922118f200940178c890066325c065804308a246bc9b991011906323464c846f0abe07a41c781230f9a1f2c39a87df10b644541528125192a00dc6428c9f190e064c9e04033806632640778c830aee0e748f9892a81df00cc64c801101db4dcc25f8c8102ba3272026c54f193901260f480c700720e14088911518ba11bc38c849302320384a224033805e32241ce804d009203bc0878135191a07a464180c7008600cc63b80ed192a00e40888471282a3272076c03318ee01346418345253e4ad464e808302ba3202019c02f19120e74026804901de043c09a8c8d03d2320c00880c7008600cc076811908de044464a8345253e0fe2088c5890b0e0e142de410f9906004403790db01a632040ac8c7681df00940118c7918ea04c406c806e809307640348065009a320c1ce802f191200442c5858921b6044408b9221190200540708c790092009464688f1121e327c6438393006e02bc4668c7700f21bc2026c39d005e322400880430b161624099892b08a203740ec8c81251e4784910801501c231e40128049191a23c44878c9f190e0e4c01b80af18ee02f403c9070809331e400a85870b0a012464f81fb0b9a3214643827703920924025c0af18ed012623785890b0e0e4c09287fb0f1a0da40778c94805f0044026839d005e32340248c83026624ac45d81d903ee327c642804b193204943fe8731054a488463c404b809615dc3174049809a00bc64680110092338c63c810f193221cc4e181d903ee32040b28c84821f0134008804919c631e40c3802f0ac2043c64d845f022a0f141ee8c752b9a04768808c80822b01340178c8d002201246718c79030e15840878c9b08be0a6424880430b12161c2be869d0a6a32541c284a10f9a1f143ef878d024a0d9c64f83f30769043e2488c8d07b200146098c9f0d56233a024c04d005e32341ce804b19321584024404b81be04dc43988bb15f207640fb8c9f190e0474642402f83fa00ba024c04d073a045463c846f030e01240918393193e22ec087804a8247124402195ad0342001464d404b809a00441c28c95132e0d142058c9d25a2059c9ff8c7680931244026839d022a11bc02187cd0f8a1f2439a87df0f1a1ca40928c9f0092012c0c4404998f2061c02685890b0e072c1b48049018232541528c75068a2854642411588de037c021813111ee22ec0378af9191a327c0ec81f7190e321408e8c9901af1a7c1c98533024901360268c8d0246035c08a846f1906325c64c855f071e0324008922103973264641804318f2072c64d80052b5a1f2439485f283971d3c0d041158022048c08a8c7702320054464411580220464076cc8301da056464040d78246320c0268c8d192e04dc1cf80d7193e319463b83e709060fe206bc13701920044021858b0b1207b41c881cb190a07dc037859701ae31dc63a803300464b4c039811f0de2038408a41cb83da0044013811f1386338c6408c7902cb4a4c1524123809a3234008816519320e7c43c88a50246327c53581f7190e32148fe811d804e161c2c2811d023e57443c9416581b604cc0268c8d192e010c1c7816515f201bc64381d903fe07dc01b8c9f190a049401388010fbe014c1f580bf18ea4d7463b4165871e04cc00885890b0e0e841ca8c9f192a04949da87fa809b))) (q (q (ReplayFast.packedGroup 6 0xcc63e4051808a320c008807b18f901160148c93007232641cf8c97002231f401a80430b1616240a080451902039c0288c750046031403a86f30de21c340548c77019e01bc0ec87010706043c9d640a9802205ac63e4079802231f401a80430b16039c0128589000e01e463b80f90e2a1e34038858702de3274a8493d700a70fcc1b58c9480a300a464980391932014c64d8045190202a466b94f127f2135c276856d00a102a60148c93007232640298c9b008a32041f280510ada422436493e480a3004463e816f193901160148c93007232641cf801118fa0114237862f0ae615b464e8477192a4cac9d891c90c560d2496f949c808b00a4649803919320e7c0088c7d008a4f1c2b99419019e00f463b93c502f23272022cc97193601442ab804480a3004463e8c9d02f24c7463b40458052324c01c8c9902820e7c64b85890b0e15b431795af08fe31d464a80c507960e0c0cb836918ee1e349fd87ab274d00e60088c7d0072320c02280e301ce03a463c40458072320c0768c97071e004463e80350b161624022805118f2031c640811118ee02fc0bc8c9d0aba02ec3e287cb0de21e440548073087231d41e295268223325c01c8c83008a031c98e8c80821f0f149d88c94818f014463c80ed071e004463e816d1922031cae18c9a818f0e3c0148c93002231f401a80430b1616241958c8d0aba2ebc3e286f100e201d40634051802231f40288c9b287e32040b7816b193a31dc06795d280a303b41c780291926004463e80430aa250fc640816b18ee043c3e28d01175e0142087c01118fa00d42c5858905461bc2076c01118fa00940118c7918ea4b7c63b816b01d1011601c8c83192e00a4649801118fa11bc2398475008a327464a8c77072a472420c841502d605dc1f98c8119224f4464d810f004a03b463c410f8aa202fc1c7801118fa00d4021943f18f2117c2d98c752a4e4fb419583c5045a08aca3c8cf5191101160088c7d08e6011464e40ed8072320c0118c7501aa009c6428139092200a4649801118fa11d464a8a1311de07dc0fc8c9f0d56348c64440e9a87e3202072c029192601c403980c787c631d205dc0432b5a06842b48c9a80a31a64646875d193d00e664b838f002231f42af80bb18f201440088c7d004a061c02180390f9e057c63b80450342326c24880430f9e0014ad640bb992e157c1c7801118fa055c0af8163190231dc64e84c1283e326c64492df18ea008c1e588df007101160148c93002231f4237847526da3252017c5890b0e11d41b44029802231f42c48585005e00a464c838b07fa0d4463c83c5008a325c1e48c75274a0b2c63b815f19050116017802919320ff463c80450272013a04fc549193901160148c990b0a1624017838b06a6117464d8045009f012464140458aea5072014c02f0b1216140278c970746027c641857700520d441e285b08053013c64b83a3013e320c0a080dd00de07640148c79071a0e040228c9f192a1cec21788ef0e6232341528c84813f013c0248c96809f00a463c802f0b1216141c48aa906a2118c1e283c9193631d4029804f1905014e06a8d4880a3058c64e404f802231f49d28032805300bc01480430b12161409e804f193e0e341a883c500a2320c05d8c8d00a6325c1e480c918ea03fc559809f00360054353826b0502085404d8cbd190a23b403286930d1e07546434053802231f401a80430b0e16144848c8903d6031c029880101a719542e840bb809e327c0f68051190616142c4802f071a0d441e2813d0052004463e80350b164e6407f8c8101c202ec64b83c906ee31d437993a500f231da05dc3a3013215c42b58c9b09a61b14724409989621a1425c40518b0a1624017804f193e0e341a883c5027a0b2ca1f8c7507920f3464b8c9b0aee4e4c51e812c809f04f40278051192a026464b80290b0e105c351846f286628142bb87950072320a04cc5850b1200bc0278351078a04f40088c7d079231d416592a9012b320c03dc1571901014609e92ae809f0e9c09e858b0b0a01441c48381192e325445d8c890092320c02280dd0e7601bc4778731190a06940d1826b042a087404c8c748093004463e815702be058c6408c77284a3272017c029002231f43c487810e7a00bc641804906fe01441c58389071a0e0464c8c97193e32540278c79009a034c019404f802231f401a858b0b12038c378815f00e24ad463b404d802231f42c58587027a23740a78c8d27ba321a024c02f19061dec0148039802231f401a804302ae057c0b08c8118ee3244a0f8c89018e014c0f481dd03d6078c6468c87193e32140c9829d238900ce0af8c76805f00a401980391932118463c8139255200bc64040398f121cf4022877d0e221dec3c08029002231f401a80430b16162401c8c97009202dc06d80cf01aa014c6448c7718ea03a40f481e3012a01cc6438c8d190a0854378864701c631e2024c039192e05043c4873d008a1e043c680290b12161c0248c9506ce0fcc1fb928d18ed01263bd8789002231f401a80430b0e16141cc800903b2014c05f80cb18ee32246328af902aa07dc64f8c87191a5744642403982821e2439e80450f021e343ef801118fa161c2c280dd074615dc03784b90c5e076434b846f0ba6281464f8c95085e053c01c4045802231f42c3838b07120e341c08c99192e) (ReplayFast.packedGroup 6 0x1e6199832d2a52062c1998335012e0ccc19680790602230c6944079813e0cb4a5a8079066a0ccc1ef818b01b62c3c84280ff002a02bc567834281531254521409f865a52d403c833506660f7c0c580db0eb61a2434085f10daa420c14286050c160a1c46184d901fe098c00e881f045e01ee2f1809f0aea0d0c03d81750e1d027e1f78e4914cd01e619a833307be062c03c8097a5520a1a03cc333097a1b142b6818b01b60cd41968257296a020c04a80970d0a1aac03b8285054207fc48694491d2e107c5338c0500f2575204bc083106612f42838187151e2a64942864500f2212442580a3251a1d2c391852d0a72060c35c8076812b0ccc25e86c50ada0cd4196875b0d02420c5338d070eb2301435d869d146d01e603c86bb14cd020e41987ad06262622039ca3100e6266a03dc34314a234ac3298f0b1a9e05e471f4079865e341a03ac8331462288c4da899d14561eb45da4073962a01cc3298d2b199d01ce2f78d090d3a3dfc14a8e8880e316e4583899c80a712ac028c5df0d55013e4798c08809b1b3c7fe8ffb1c023fe47fb812905f20d041b2404b8c7618d4569404995021b6453f4045922a101a021c56d0aee4b3201cc0cf27964b5a01bcf8908523a741498fde806b0e9c0a74033819e04e4a5a93cb020100be206918c8053077c0c88273102e55bc1574027a4d613fa008c2bb2aba0a12003c029192600cc0178c79006e32640228049190600e464d845f000e31d429d80791901001e01b8c99005e31e401c8c9b08be00cc0248c8301ba01140088c7d01c6009c01a80430b1616242c3819d000e1c5403880730f1a31dc95a8053016100e6019802919260e741ec8ba3006600a4649839d0072012464183d901ba112c1f98037193201140088c7d005e31e40718027006a162c2c48587009a32541b5878f0de60394025404d806610240268c9c8073150401b8c99008a00bc63c8033002231f40218049190615bc2ba8c9d193605e40b7845f18ee32040288083256a325201bc037009e31dc8c68032806f00cc0278c770072325401b8c75002231f40178c7901c6009c01a858b0b12161c1f98411193a11dc1b5878f0de601d449c8c80809f00cc0088c7d02f232742b580492b66320a01cc01118fa00cc0148c93068a4e3c64e80390052324c1a28033271e3274026801118fa05bc1ff8c80809b004463e8033081a00e60bc8c76806f00a464980331152006401980292746324a017c029192600cc1ce858b0b0a00bc09e807b006e31d41ee80d9007222a41af806f190a00749c09477042a487c0d19297009900de0148c93005e04f4019839d002231f40218585012a013c644890901be22ec4738af903ee00dc6468c9f190e321439d873d070e0a4c398871f192a4dbc447826b08de0404070810c809f02540148c93005e00cc0278c9f070e121464a404f80f600bc09e8029192600cc1ce858b0b0a013c037804d03f61cec64287310951013e0278032812b01ec01780270052324c019839d002231f401a8043012a1ce401b8c8901861c0c3ef8097193e0134027c0dd009d025e03d85870b0a034a01bc02f027a00a46498033073a004463e85871212037c4738af903ee00da04ac07b005e009c01980291926004463e80350086161c2c287fb0dea03040618c83191215dc43c8a5f193e1a5c2e9407b8052324c017813d006607644738c8903d207ac0f18c8d193e32142ce83da805f00cc0148c93002231f40218c99008a025463a807b19360f64a0392a3192a00741c2802f25ae1e3464187c502ae320400284fd2b5a133404f4095806600a4649801118fa0f741658b09012901ee03d8c85012e01ec64280a90052324c0088c7d0b16161c64680b70176327c952859d003e0d146068c9502560e1401785b70f26321c39e93dc8177011402180d70aaa4b5c64140b7804e00a4649801118fa00d42c58589003a038407592a51902327c03a86f7024902a60148c93012e32340f681e903be327c6448c87254a0074113409785024cfa03dc029192600cc1ce807b03c607946448c8d01be23da03dc0970aaa320ca1f807b1901025e0228043012e327c1c980d7191a02a43e593d28153009c0148c9300660e740088c7d006a010c88a88e1016e23dc6444097804e00cc0148c93002231f401a858b0b12161c04b8c8d0152320c06e8139287e30e46408c8701ce01d4a6681da815301240194097806610bc027407b8066004463e816f02d63274a0a8c76808b11bc0224051870a4cc40174045806600a4649801118fa11cc23a8c9d0a6a3252013c029192600cc0128c79004e32140118c750072326406c83dd0b0e21fc1ce801118fa50344829219192a226c3478c9f08ea3234341869f120100e606c839d027a24140374033806601440228c830072326464b8029002231f42fa865d0cca05840b18c9d283e322403d8c9b0aca158c32c95df13ce025c34b84650e5a1ecc40790670da21bba04bc0451906010cae7407b806601440228c83002231f4a0f8c8902c6327403d8c75192e010c2ac83cb012e31e4ae78039193204f464b8045190603243958791087a327c2408416812f01146418c75192e0f2c2ac80c90052324c0088c7d008629dc393872b227e1c5c3c88955012e21c421e8215190a09ac2298c9e80f70144019808325b900ce0228c830022)) (q (ReplayFast.packedGroup 6 0xba403d8b1e808f011c62a86d918a5011e37086e718d500de038801f066a0cb41998fd3001a01ec043401f906601c4146800d06660cd41968257003e00dc02382692a961dd43a58097012a07048c190ed0176191431d8b32812b036c04a4097851a036c34490a9012b57042dc4047851a011c34490a923d626c2023c28d01b6011c05d81f7230616e47c08133251e071c62b89b1094e073c355404795de2bcc36d8af4803f007c006804700f609d45778af30dce2bc2023c00d01b6570403d828d008e42a4344800d010f29644d64047906601ec00f8275024e01c400680db066a0cb412b80950526021c4c189030e321c6c389876d0566242c0ec8f49012e43b43a387711022098c10a822f008e339a04bc6450c761a04599409584ea036c73280951d421a6c4c194190d5502560ef8275024e21e474d869d05661d9c38b8731119638c498e8d2d012a396c9b08469042a4fb4662409583fe34a410a822f198a02e495540878d361a747c688791f0d01ee1998335050d01e654f8ad4806f0ccc1468335065a0f7c01b85b8803f007c099804d801a42f200fc28d066a0cb400f804d00e30c4c419404da3e207c40068333066a0cb46ff8dd1024200dc8c180bb1bce079402682b313061dac3d780711c221aac14c855d0aa6151c7078e131c2a0f5445d4071914a05044738879073e0dfc7078e171af2194c2ea404d8d361a7470b88791c2100de1998335059d007e1b8801f1bda0a4c6e8401f85220a3c6e4400d865a0cd406d8333031601e404b800d0ada007c25e84f92646430c16e8451009a01ec0388429006d01ee419832d066a036c199818b00f2025c006856d003e483c25e84f92646430c2b782dd08a201348c0807b06262f0405686bb130a277c05d852903ee21740dd8e4908920d541f4407b865a0cd406d8333031601e404b800d0ada007c25e84f92646430c16e8451009a01c64cf896d05da4764499404d897a46042dc898f164a0a843558070803f025c0418097003e1a2c947800d009a025200fc01f001a15b425e8507031601e404b8333066a1b1440d88b5161a01ec35585bf0bb6021c40e8aea810f20cc5fc863b0da221243fa86d922ce28b203dc333001a12f403ac6c5161d013600684bd06661b140c5807923020cd4199832d149600340a9852b009a02ec2b784cf0a52007c2b684bd01b6206c58786ab161a0a84ac1809e809b003425e8079066a07dc0dd8449237e014c587401f801a15bc2b684bd031601e48c080970a820ccc19a832d003e3fec7ff8fd31c023ff41c7835d08be1a7425087cd0f8e1db438b890b035e3d74773918308a216e41588f80803f025c041400d831601e48c080970666036c19a832d003e00f43408075089234a4455868500a21aac94782a1117624342ed92312152013419780db0d0a4a3c00681bb002e292c0578342801b460406d88ab0d5622ec486807b0d0a4a3c69480bb01624b7c94680af010e003421040b1961a179c1a1815309ea027e112897080eb0cb400f8681007a062c03c9181012e0ccc06d833504be07dc0f881ff0d5615dc252928f00ea483c007809f162202ec41489770a46215204fcb1107a501d640d85b913361934660401f831601e48c0809706660cd4196801f00f601d412f81f703e2031c04f4075803e025c03c8333066a0cb42248d292a2a01d4251928f161e1a248f680032152266c58685b880eb007c6948449031601ec04b8333066a0cb412b8579114e0e7484180b10d161a248f686d5251e182c99784d102a601d2058cd29003e5454587407b90f222ec2bc4073875232e200fc01f017e02c496a801f018e02fc2b98575031601e48c0809706660cd4196807b161e1a2431190a900e6020c05d89830b86342481f407b8316460403d40b1803e031c05f818b00f2460404b8333066a0cb4a83809f816201ee04f832f016d007e06d81f7284e07dc22480c70aea025c06d832d003e1a2c03d91e1002a02bc9158833151e02d4503407b8d1607dc22480c7017e15cc03c818b01b6123c509836f277a420c52580d6803f0ccc196801f251a1d6c3618b0e803f025c94780c706660cb40608a4b003e027c064401f818e0304525801f012e4a3c0fb832d01ae1a2436a8d290c1608bc0d6957d00f5035e0638097065a0326197834281830ccc361807903ee06ec04b928f0892460c06380bf0ae615d40c5833301b60cd419693bd2376284c21180c9161a030458740d3a8ba06fa064cb070b721b345a940c7865a0ccc8f680c728ba2c3a063c333065a47b4062c1bf161d02fe0ff80db017e098c344923b161d01362dc86cd16ae2d2c5498319009a17aa05fc0bf0666178c8528b0e817f025c85480db03fe062c48682a10ae615d403c8333066a0cb43ad868b23da17c436a928f04c6178c8ee822f25b602fc58680c18182074c63089bb06e6268a060cb0d03a6262a05fc5b90d9a266c5aa86e316a501d6041807506b23012007d3ed001d02c640d80b10d164a3c2dc899b00062c1c4c18a9b16720c3405d40b1865e02ec7e989d72005025e3468687016201e40c58333066a0cb48c080971066198c05bc0b70177255c67540b79302260c36e89868163062c199832d23b20b7469491c111f1027e2f884bd0d89025e03c8333066a0cb434386930d221a340f782a9261e006ca189263161d) (ReplayFast.packedGroup 6 0x276c58691ad0a5a044a062c331065612f409f805501721aec198856d06563ff47d180c5161e348c3ad868b0d1214ac4ed89fd145218fc50540c5827e01542b6832b0662150434b82b9057a266c06289b3016614ac2938a35022e258404840c59ffa00dc09a8e8b1862380408f8ca281733fec35d903480eb2c3c03a80d3171501d61988b0f214a43d4018832b001a0b2450f8a8f0dba0cf41888271144608441a6807525e613a492d84bd02a6283430280cd02923baa03acd0f0bda0d7c81686551f5500c6195818d0662003415c82b5056e2c3c85280d3171600c41888a27221603d2018c2c9161e429453990f500ea017427b80b3026200c4318809b28fa005c99d941281670b240a98fa31ff63b9c32c8a56816302b44ed40a9898626d2053c95d0a520ef427a862b223610fc1f6835525be0d2203ed177099a06fc063407b862a05ec0be81751a3d01866a581791c7501562b7941c804f28c43ec8ff4803f010c107801f05c203549cd9527004e4c8c8ea80bb2676335423340278086083c02b801f05c203549cd832b0d5607eca1f908527ea460c228952725be1a0401383b7014e1344a0d80550532152c2a38ea902f236d202ac03d012e018402a849700e7157414c4055964602c42ae86591f95009e19586ab03f650fc842918308a21a14340803d25b206ec2ef8449004e1314219901f0312015405c401f841e02cc00f887723e6034c587401f80860354107939b00e6549c31993f508a2015c05d831d230650fc645807d0036052c36181bb003e577c0c58449117e0d5403d80a9018a176434a40c59fea0f84518407b891e24349de401f88a2150421984ff0a8201ec00f805480fb010c06a820f273601cc03e952701760c7402b8151210e315c053c18b117e13d42bc4073a7ea04fc19581f923aa0b1a02bd3f500860354107805700e60cac53091d504424e6a039c057008603541078073100e4e6c88480a705bd01ce02b820f00e602ce16f9485014f0c7406240738176010c96f95270472015c0a080d5063a56bc8138d4919e601cc1d480a7019256340d69356814f0eec99687dc80e7010c0a095af016603546a49515204e4fd418e92df08a2015c1f0899b00e601bc00488c10946029c08589fc816707ec12240a7893a058202bc14127ea010c06a820f007a1a0416d82e1065611448d99527273650fcad790271a92460c25284ab115633cc0fd81a703624d5c0648831173e0eec1f0899b00aa02cc43a849d1c32042c2318be880ab3adc7ca82931fe1010e1078cff0482055405380fd0086225c2b985008087010c07e805525ea044411d4043808603f402a92d923e63492021c0fd04764bd402a80a702aa050c107824119fe2ffc55884a5095653c40888577089206340fd86831c92344c170857721f20de402191b300ae0eec1918b9082230cfc96c933a81fb2ffc26880a702aa03f42b9889681fb083c5ff8cff048204da05ec5730605029e0c980a7041e2392053d1d9067e083c0aa82e1032e064411d86ab03f616fc2a086970286090467f92f5059208549fa80550316112442b818d08a2431407e81bb263a22e40e7890d06fe1a1496c8b43014e04441fd80bd0a421f645f686d917d502f657d8e1920aa35ac0b2817704ea02f438341119786159c5e340a78222067412780a713b5067605387d8822304444de8455033a1484127419d8d5a09ea0cbc15525ea08ec35581fb220e0fc20c8c15503221aac10788e50327050c0c9857d126d064e107824119fe0014282419182aa4bd411d81fb074a09b20c4ce2504ea3fc202ac15500aa52540aa8183a87e4fda0bbc165221e3acc7c88dbd1f96048412d416583d2077c7ba416190a24b8c5f041598fb214220aac14319fe2c3a033d1b3234e24e40338b4c827730a461386db182d04de28284d0826b42c416e413181da2c741738b16825b4e64160412b85e65682093cbb70899049603782bb1915048e1e78e80823f3ff422f8e00823b528c51d41158d5e227c8504111937a2e4c5df8b3f155a0f0c5d9410fa9620d5c1ce8578820300142c140f99d1e196473940ed81da261c08080f8821b261c64780f9930603e401e898482031b744c040f981da070c4c340ed8d1a25b4344883312fe260436586810626260c07685c501b625ba076c9830dc60bdc4c240e99396084451940e78422272a035c78b0eaa1f9c34d888280d301a4035826d027502f607380bd19d1039e6bf80c3195d03967c58fb504923692071c5112141036e134820b0c82071c8b38255228103663598a5481af150452c4031860200c2064c8a10ce1031e25e93c4818332c40df405d8ae2017205fc3c51c9102ee19b800d067102de35882d4812b4cdc2f3401f8a22142c80c86e518910036006801f012a02dc346830712f102e65728ae70dce2ba205bc681012b007c0068095013f00f404f40b199ca2cca04fc687012f18b44cd4095801a021e14c89d5159901ee5b58b5f27ce2d82026c8bb11ce1aaa00fc01f02720132038c6df2bbd007e196801f001a48c48f98d28806f114416e401f80e2003419980db066a0cb400f90a5007a0c1c0c794192bbe53045b4882d1461007e4198071051a0cd4196801f006e1a248548f79038e26c41968689066a0ccc7e9808700f6319c374868118d101ee17486e700f62cb2043c00d18a6)))) (q (q (q (ReplayFast.packedGroup 6 0xb5c98e8b111066079c553812304ee1d7a020c3a90d16149c069805f018a123c02d82c900ba1a140a5800f004e0e6c0c3814d028e02ec98e883305b2031c0208a35030256f2044cc8b024a0bbc1b6808911c9031e293848f0d0a112406385b5004d031e29381a9004e13840cc405b80b6181c867868b09ee113a02dc0c9018e1a14293895d019a0ea4347848f01aa01742cf85b5263a003402d40d58a4e515483f868f091e2f5c2bc40cd8a4e09e2064c52712ba5494269868b09ee0322063c52712ba031c27b80c52a4a1a2c064c21101d21b644e640c78a4e257483f896308a24dcc43d90da818b11449b9886480df0e9406e806e818309a418484592966081c22c9226805b00b407240b98e1e0d0c4468d4c816f05bc0b98d368167364c0b58e8681433b848658ff08123042c28b8e3c811f41842ae905a80e3030427f406b802e00ac04d919f191d005e00b802b0b26026a01ec3a90af9005e00b9191002e00f443580c0807b026c0158c8f013600ac01e806b08f2026c00b952301da099c33991bf09b600ac85282e50a8201c407783a90122145422c85f70ef101c625e802b030e04ac28e831102921e6a035c6cb1715005e00b807100d648ec01586cb01420f1432189db144226cc04789470a320eac38586fb0ffe27b2035c0c100e200ac365801701421abc04d84e9247603b41558b1d128e190c4ed8a21136608241d5858504ce01aa038c2f3037e442c060406b80d61c2200bc02b0d96026c01e8071002e0c04274861b05561b7451089ed128e282c50f89b30b0a1a44104892d295d01c6015809b007a01c491d80ed016628844f68947231e06fc50580b7136502ce04d86dd00570bdc0158307017226e407689f3018a280c22a923b01662534314865f144d02ce18380b3052e27cc17b89b9017203b4133802b24761b0c360894d05ca13dc1048a11102650da062c30701660a5c4f982f71372026c05c80ed04ce19cc35980c5005602848c7868f142228bc1d684570b0e18d491d880929c62532059c0b3018b0c1c51a40b9860e28d405c80c1860e00f404340b985fa09ac183802b05ee00f427490a52a8e2a3c50889b913e6289c10480b90f41019e0b18cbe80b31a2c32583bd18b60f0403393292b3a0162059c6e9013500ae183891b005602cc27d91bf144d02ce0158a27005609bc87480b30182548c01e95df13e625340dc80ec818300f4aef80b312864bb45fe81b9165502ce8c98a10805700ac183826e80570c1c35a891d146a464c05992ed005502ce04d864f14f64bb458d94e104ce336410482e72979026e05980c1007a43d404d40c1818a02cc060803d25da260c17282ff060e26d45068a39029225244da820904ce28344f782d30eee1bec8cf8a1915424e82062d193016700f405980c501a626d2062c03d013502ce06280b3007a2524506951509ee026e04d8a18818b02cc01e8307141a03142748086818b00f41838a3913de03144c180c710de288a063c03d060e28e40598a0d237e13dc63940c5807a2722059c03d016603144e48209007a548c4c18267214a0b940de89ee818b02cc852803d05fe2522059c2030166115c359803d1392288c4a485850cf60bfc18086311306099c5188841101102ce1018457016600f410483071392288c51c85850cf6425c4ce80b713060bf43d08a31017303c431e40b7869a115c2ad40b3807a288c4f782e5007a161433d80b304120b9c3108983060e272451c8a31016e18f44ce80f10f4102ce01e80b313060c044a440b3807a0c1c4e48a390a3a0ee204dc03d033e28c2047c9bf0422282a045c00310c9020e252886480cb01b40328c6f00ff01bc46e8d3e80eb0814083405583f601ba01bc405011500c600290ce805b331c6bd82471b0d008610980208037080469f40178d96021a007c031001e0cbc007802d0656063401b81f303a2005c00d8a4b015e218c1a14037906600b41958331001a04fc03a803d058600dc02e88bf114e03a49468685032a4a3c35d83d2806f22dc15e803d001e00b41958331001a1a9401b80550d4228d44d985230a4a02cc04891c313b501565fc8b0d0a3a148c29286d9141e023c8e189de806f40046618b0c801f0cc40c6832b001a00b400f800f264600dc06982c900ea0af43428135196e2c4490783d3105221540ac8523011900b6016805500622c4202ac055005a12f41958331001a1d6c344868d01064c8c16e932727f620cc0ca86bb0495015625e807f146612f403f813f00aa0cac006809b0eb61a2c344852b13be039c5008a2d141e18fc1b186530caa17142e08fc1146e289466a837a813700b425e807f006228ec18b899e805b12f403f813f00aa15b4195818d001a1504016809b206a3ecc32c8a328137026c7d780b92072195451940b9a06623c4aea9024813728cc32c86531f623edc10088f1121a3eac7d683c708ba0d3c3c384f280ff0cc4362402d827e015425e832b06621ad405c802d0d76031432c8fa2805b0cc419584bd027e015405c86b50ada06340068fff20763ecc1c7865901962214440807f005a23c482181eb1a460ae415e80ed161a0bb401b81351862097203fc881110a12bc82181eb1a460ae415e848b01da3a741768d32805b12f401683e925be090c11e89da805b12f47ff89c7005a4b7c04d929d0486005403f82df14ce) (ReplayFast.packedGroup 6 0x25e035809681af01ac06b416180d605820e9c06b072d0746035881a839b01ac42a41cb80d62c3a0e4c06b15bd070e0358346837f01ac24c41bd80d62c320ddc06b05d506e60358940836301ac2e741ad80d60f5a0d4c06b096d069e035862c834b01ac4bc41a380d6411a0d0c06b27c9067e0359536833b01ac8db419980d645ba0cbc06b22d906560358e48832701ac529419180d624920c4c06b158d05fe0358a8c82ef01ac62c416580d630da0b1c06b141d0576035894a82af01ac4cf415580d628020a9c06b136d05460358a2c829701ac4ef414980d6272a0a1c06b146504fe0358c3e826f01ac598413580d62aea098c06b183104ae0358c24824b01ac617412380d6309a08fc06b16cd044e0358c62822301ac56b410780d631c207ec06b171103de0358c4081eb01ac63340f180d624a2077c06b15d103a60358b2e81cf01ac53c40e580d6300a070c06b1801036e0358a6e80cf08cc06d815d00cd036e664815719a503560618baa81a7444c17140c78f3208fc4f040c180d627c201ac141006902f62be88e70afd026e04d802315fa1da467b409b974a4ddc792408d80d6023462f850d185d023603585110a463062045c06b086501b630082d0808b01148c64021ab2a008417140598a6e1a2402c405f864202ea02dc86d0d6a035a015c9ed042226ea00bc4bd002e00ac04d857300ba022c2a08b0f00be1a5c007818d0316073c42980c10a06016c2248685117224341bf805300da148c04689fc80db140c7e58fc91f7e02f46a38dfb0db22904954906e80b701b40ec85e106be016c7df8d470db235144f8405b8d2e148c02d868513f9016e36c889113e2289450089cb069a016c7dc8fbb1f3a0a341c7843721a5030604d808b0ae62c3c007805f0056456c06080c70a3a329450740c783f607d47d08f55018e4d546378dfb019309dc07640c79eea3e8473d8687052625ec4cf40c1813615cc0458b0f22b6062c0c6869700be15042248685117224341bf8a971f9602f46fd935525ae4aa473d80151db605ac3f495091b0d02f67df8b0117de0384987402b813615cc02e808b146a000c015805f001e06340c580bd22b61a1c34289a1022e280c54b8dce817b16fc51d89f30a062734108906f287e3134477890d051217840768a27050603da04dc08b013628d400183030121026e04d801789f6005a04dc005013601740458b0f146627c42bd863714021154248889d19f5026e05e92e2811712f434080031462022c4f6868d13360dcc4d987d9063a1a2c505939f13fa144c4ed408b80061a245148a310d1a20cc4cd81c71eea47d4a988fa10d363f4202fc00f0d55012e00180a9141628cc062899a8007039c0728a4901aa012c04d80030a2e017c060808b01a61d6a045c0d50096022c3448a2a8117039407380030a2e017c060810b051a11bc06a804b0b4e031c55a8b730e8a0c4c18e808b04ca260c177894f0cce3992045c4590d5a208c33b8bc480bf035402587f88007039452480d50096000c06485a70116036c346852f00be2d6206dc68d168d022e00180c90b4e039c23780e514920354025828d021603a4295808b001a4a3c02f8ab50626036c5b9831d10ee39d412c8a6881b70c4c31a80da80bf14ac02f40e98006032431a80e701ca292406a804b158a2f54189875b063a036c5c040c981aa012c074828d01de039452480d5009614ac045868917b6017e02f80588007039c23780e51492035402583f30a42000c074828d021603c4295808b0d124a3c0648ad081e3012c50640ef8d1230f2074c68d0d122d8a001c0e70a420fcc06a846f00060394524804b0b4e0d8c07480ef0a561a344328a9b001a4a340568d871b6219549608dc281df03a406a804b0d1a2d62074c0e706c6169c290863907e611bc0728a4901aa012c146810b01d20ecc56240e98a56022c006928f1cf63a9c32a92c11d75039e06a804b0d1627fa072c04b013628da06dc26911f6036c0e387610caa562a06ac04b01362c3a066c2f110ca003400f4091805628ea044c22f1129012e36e804b00562c3a025c68b1086012c36e802b0dc60244295853101121a2406a40898122210c025808906e614c429586dd00561b8c2d385c51a810226298852b0dba00ac37186e901121a2406a85a7019902265608bcf01123042066c52b0d1a033206acc3f15a62f74044c30d011103365b280cd1691024636e802b0dc61a344cf868d1086000c432928f030e1a2402582c90dba00ac371837304d2024402c821881230b24a54815301aa2b040488ac681ab0c241349539215a30fc61287770a2e05fa025c6dd0056012c069c31d0151022e02d852b0115012e37186dd0056210c069875b0dba00ac371804b2ac603a2025c6dd00561b8c3458a010d121d6c4ef804b01aa213451640d58a42042c61f8ac7038e0d8c334859a81a71a344cf40cd909a2d6a064c0ad2925031e1d784590c2e1ab41b185ab0f7e11f2062c51701831ab42cc86b70181022604487750fae1d22044c20b04a1017e298939f0c9654948f3907d263a01748d24041804e1a2c342805b143d009e1d485270d16034c01384d328d25214193805e804f0ea42938865004e052c1d491e101a9009e0a5852701a61a2c16483a900b6017c96b80c5001a06340c58685091e022400780ed004e0e6c0a788ef0082)) (q (ReplayFast.packedGroup 6 0x1ce09d807302621b8409240738db21b9c60d40578d96027a017c08b00ae04cc0c780cf005e068c05490411b7e05c4783402f80ae04cc88391f3082624ac9aa802f001a0cac039808f0142577c2a585471975028603980570266067c34284c50d1a045a047c07300ae04cc0c780cf220e47cc4958023090e068c26984230a1d01ce02b832b220e47cc099841312564d54017808b001a2eb4047807303461a8c0f1407380e632ca047c00d00ae4d54017910723e604cc209892b175a577c682855d1965015e0d18057065600bc045800d00c20284067876f031e506414c811b011e151c781816f1d61023e80f8fcd1d6e389483081e90d3a187202bc08b0346015c34095df09a61b1c285868b0a1a27d202bc1a301161b1c269897c805f022c19380af031e04cc017805700e2008403b405780ae27ec03b405780ee0a64a348a8b0d8d00be057818f0266015c193808b03461a1424795df011e00bc533408f8d16134c04740af80ae022c06e80af0d160412057c0dd00c6015c045810f022e1a34057410f819e022c0d18060820b068c2698299011f25f404740af8346067c262808f05310086a42832728d10066a2d80ae802b033c0578019002a008207cc66b1131028e34180468093012453e40578046001c3428d04806b079c736402d834e047a011c0071615004e1d484b4800f001c1d48076800f0ea402a80a301f2001c1938013001a015c02a818d0ada15cc2bb802302820414679802d018e31341cc83790d064cb2016d28f021e00d498e802d1065043e1f0899b146a2cdc4fe4105a51e322c0768055001a034caca8a970d8e07ac0829325036e0f844cd8a35062e332a082cae10c26088c0b6841c81f3001c193800d00ae01540c6857327d64b7c8e980d3223e2a5c947856d0171001e2b9800d00ae004c01185770ada0b2402a8c8b01760c6c9478491106603b406c80f90c8a001c06b40f9946a280c4d0810b01f1001e00386450db205644f6899b203e382c22d811481b303b40e6864501ae0bb436c894681af05540ab893d0181008e011832b034a003a06ac40d2519008e3538d048003030c10f8023000103160c385d680af0bc42b6805680ab0c740d240518d560b140288054816f23445c38d0c80031c0406a8731000101de02c8076815302a46a581751b4502a60be81731de1018653680b700c101b60368ecb1ac205cc7a2406d8bba297202fc0590d0a01da02cc05903961a1c0628059015201b4087877300be04e407640c580b202a40a880d70532031406c8157028618dc08281430c6e17ec0b1852910ca0304248893c820b061c2fd92c702c6051ca9240d980b2072c34180a902a21b644cd82691452036442394e713d903660a886d910b2266a062c0590396054405481bb01da041436c92570cf2266c4ed80c5061654d42ff884701b211544f6410584ce1acc0ab814b061654d442381050fa603020ddc06d05f601640e582bd01760c840a8c059014505262c3810480bf0af417d805e80db016403680a38d0e072a036c05900da2a3c054806d00b22684134894d0412075405182cd021e1dca051c059099501b602c81e1015201b405181490db2276c4a381bb041203144334149815205740a582090d0e055c06281d1018202a40ab830b2a6a147c0f2836302090316185950d21b9028e02c81ca80db01b40518163015201640e585fb0189028e294915b00da0574419864501520c3c06083bd0a52082402c81490c4e148c3e18821109203b43a588030286072c12c88152aca028c0f283610856108c324842d02a216a432d41e5857a11548cc81058d060542036c8330db2041432280a9061e082c35989470376282c3128515118a21143b886f929fe552c03681e4820b1b6405489ed25c6251c0f79343087e04120f7c67711ea219a082c52909b64d0c9f885790676029c9ab40c58d0e055a02cc1df0286016c14c81a5063e02a4237899b018a266c02c8689020903160628a0a815302a434089b902a726cc36c815283d724fc677815c823b04744f941e7849234e20f2c66111ad04164ed8a29020a27f20efc6810005012e6078ac317a6012c61d4079863a01e40d2c75b0d02000c0f2868d0d12266c41989db009628a203cc0790d02000c463814280f31a3434081a50d161a0450c831d0006079434686890216314403c804b0626071c0ef8bd916424e7c0f382ef129d077e18981770cda1ab462882ad04ca077ca40939f0a6e116461a41e79cca12fc9858f870d3a3de20f2c68b0d02000c4fe4139906602444dc832f248d043e4f980910d061a1c51789a104d2539a082c8330097071c32082168027004c0c69090802704e4a95804b0956043c08294c300260afc975410faa56012c2b992d7003a15b42bb84ab11564d3c0f3810f287e134c0ca800d03ca0efc14d8a9683cf0fa417a86a30b4107961f489fd138e0c8c28b85211416424c4ed404baa5615cc2b6943f09a6000c0e589fd0d1a111402541e39fe2419482d901f1e0e342c7e6865708d9078606b829883bf2f646288ac90b36305a0d4c1a902221b6c56c41dd857a02ea0bcc003041a03da035c1791115012e035804a808f01ac02340a980d602a209dc06b0275049e0358126823b01ac08e40bf80d602fa0edc06b04fd075603595a2809f01ac027407980d601e2024c06b0091) (ReplayFast.packedGroup 6 0x9c0d9844880930af417793f704fa4b640138007287e1aaca4a9596808f077c004403b9cf63b6c0b58d86806f045c08c8063279500b600180088053086c014402b82f601aa013c0270175002600489ec804f001419f40098012016c0a14009804e00dc0a194d7008e017c14c8055133600b401d802b006e142451a81430cee01243ed849100260404432853f087e110c220846700120b94177890715fd004e0c3818d0316004c0a380ed001e4fdc13e82ef292a1aac03f92d90bbe565a024cb19057a4fdc13e82ef0012001c0c6818b287e1a0c35588ef05c2012c032806f1159011e02a899b007628d401b81031415009e01d8026808314a4432403fa7ee0bbc15e8093287e002201bc833007e0b2401b403f805a00ec51a83190f860a640208529097a01244258723005605640a1803f01a6051c4ed80ad030a042c027899a807f00ec51a83190f860a640208529097a012418d899b021602c44258723108a1be401d802b02b228d418c8185028e00fc84489c68083010402382990286015c9a1803b146a00ac0ac86450532050c027804c80af13d405384f080ab00ec51a8143009f1a1c971404d828e050c4cd910102164b1c0628eb6808f00ec51a802b02b20a640a18041028e469c024804709de013c4ed40498076054c51a4047a34e051c01d8a3500560a640a1814d008e0b5c026804f172213d4024404f815a06040628dbe809b050c4ed80ad0d76366a024d1a7016236fa023c03b146a02d44ed4041807628d418c87c3108a1be414c931b138e00fe01d8a350532050c971840305ca024c0de8c1d03b900ee14c8055006f0164016c02b13f9002619f8009017500ae3458685004f28c40a186d714690076032806e8027148c84092c70e4217e4443401182aa042c0ab400580760024043868706520c9401d8027001200ac0028a3f0b4a021c182800d04ae025c1ef8011009a026434286ab0d0601cc2df8037021601d401f80488013004c02b8008802700240028027064a0ca4006831b050e169451f9221002201342cb8101025a003400480050b4a0ca41928027002201340808a3f0b2e0a1c342803b017a4e6407f868301260b8400e92bb084a14fa004c005004e0c9400680090202037c0088262801300142d28a3f0025001601d80050f8200b4130825f004e00ec1928329001a0022016c00504be009c01d832506520034043802b005a1a1434390850d561a0c039828519c6025c8d185bf266e066c02680370c82459c3f887f30fca211c2ca810b10c200fc627402d804e0c9419482870076021c013868700fa0c82002c03b00820014043868700590016130825f004e00ec1928329001a0014004c68701e60c840269085249a01a2002c041004e00ec182800d04ae000c0e1811f020e0c6ca2380fd011208c4105800910ca00142839285109221143a590fd24160584296949f0a52048c0938179033a02fc8ba40098076070c0018041023e0c6c07e820b004e0c941948287288e02240838645036a28c4078854104c2097c1358305001a095c09e80090116013c45a837f0946048c29187c3148a212442381c10e961ef43488539245a072407a80a50212071404d4041804e0c9419481ab04c2097c01d8305001a095c14682cf064202ac143924d292a083c118941f01d6010402380030386044c9cc8003020e191451888650202141c21690a110921fd4a2880f5100a058437e86010bf9011e130825f06520034079806900990106a4a8147051a0a1c910826b010e00ac3418041008e071c342893700e60234085853d1cd901f69cc94948083021c34b8afb020e06440bb86450a22038c42487f51452071c2d7916704a620bc1c385bf03da02943558237094e4b1c0394037808e28a2015c1a90081009e013803b0395009e192800d004e1a140158037016e13ac0689083282a106c45682e100ed00de015868500ee0c9418d82e11742045a015c03b03c21a14013802b0d0e4402015c325283e00344b987ed1b3200ec194934d00fa12b4255856b116a50840768077106600dc18d808128621a0c96c852910fa074c015811d0db24d0a03ec6ab028a22ec0804031894a00c2020c1b1159100de2dd8d111a2a09dc57b815f1acd009e0208057041e0c6c130825f00760c94194800d00fa1aac170808303c203cc0268037004e4404a4b8144806f083c17090f9006e10fc3ab4037874a554c01b840f0e9a0fc2041c04100ae01f401d80cd03c101f6020826104be00ec45581e080af00ec60e404183a2027c047803b064a0ca4006831b0082015c041811f026e044407280f70c8a01f2041c00d0076027c18d8041011e015c041830504ae0284077819302fe081452281c70d0603a2050c00d0076027c18d80410652023c02b8083064a0c1412b81570142039c05181888107141c0418a968147081452281c70d0604fa050c6370a3a4284424874b00fa036c09a94d50d06038203ec51d04ca19fc08184572482136c1e88491094a2274341812a80af043402b819904ca01f40bb89e702ca19fc22b9241014501f637081bf01ca040c07b4041811e050c419809f0c6e1b8418d808f00760c94194800d03720104049807d10ca124406c407d808201f41e8849101ad027e01d81cc811f00ec0e686d901da0bb44a34009827a0022045c3a7027a22d2044c1f70111))) (q (q (ReplayFast.packedGroup 5 0x4d5400380010a8205c4007804f002a565468d8d93003204a40d7845f0d3a1c7407d80bb00b6322c3e78d6d149a06dc6e1401982e2069468d8d871b7e364c01281290d3a01746dc838f162203e414690c88017007400c802f034a002c0358b10803b007c000801900c64b7c00e802f034a001c00285411d3e3ed4061800f1fc207a434e802907ea00cc0274029876240c406a8cc30011007e0068004803b33240b68cfc803300040028327003a3a540b580191b350076002832b001a00bc0c6818b010a001c24880010a82006401d80b30d3a00b400486ab0cb2073c429801d1d5a173401a8832803b04bc0b5801d00de17340fd8d7b00a635b200ec1e9025e05ac6dc838f01964f8c08590c880330014193802f031a0064027400b80ee1a4c1974007805e0014003800d1f9606340c580090caa19648319059085e0e940a7806f1fda3e440fd8f6d00164d5463780c91c45002e0068fcb19563acc1938121052600a480d40018016000400e806300720012005c02d000200740318005001a00bc003869700121a1400588931c7a3c141fa805d06ea3c1c23d8ef8801700bc00086850016069454b401d800a019400dd28f0d0a00b2005c00128d2013a000c005000200840274001800a0c9c006802f031a013c18e82e10c1218343078837005a0024342800100ba109c1dd8892800300bc002800b064e013c170860d031a182441b802d000e0c6c0c5832b0d06075c8958afb0d0a003400f80510d562db418e857900c201bc0ec8195087e0df41dd8ef91db638f47828ee31dd23b446698385024209cc000400b805e002c002832b000e062c193801d0d5600b2005c04700120014017832706560a1c006818d03162e140018893003601fc34186850776177c01c8094800b00bc432804f000a1ea42d6802f06360ea48fe400580160014017805d0079002e002802f07521602002d2df005e013c01b80450452019c02a948509d600140058043043e05740f585d70469015602d8229005e00142bf85d7001601340044045806e00bc2c0806523f900de027837500aa0b8c022831b006d01160228605005e01748b984d5009e08d403481eb000a002c4198259001101a68598194805f013c023802f00d2067c03881a100da25f47a28f0702b6410418d80370d0a021a035d11f06361824306822921c6018a034c19f005e01c40d0823480cb1a1c01640558c1a183c8eb8915084100ae02a802b1a5a059c723406380f602e202fcb970b462b2a02dc2f1009d007e178801f004d0166342800280ab00ac0b4817d1a41014e1498028809f002402f8002809b20cc12c815c80970af4177827d00a6) (ReplayFast.packedGroup 3 0x1f84419400580b201dc00181df035a012c0244001805a14a40008015001e12b41de800b006214a4027921b001a005c18180090d0e001c16b8005283e004404e4017801a002ca9640158d46003e0058040801b0174849400b809e14a4849800f0016002400680cd009a005a005c00b001f1294011400b8012002c294800100ae1a040c6818b001e0334355909300ba313448685e1149d002e29481830001001e3538026800b00ac02f40018012013c03c80050042000402c8a96800300140058001009e0c6c00d4001809e0004002800d1f6a00bc0d282e3041e20cc0048259009a1b644a64001805e0694002800b001a)) (q (ReplayFast.packedGroup 2 0x554048815703b600fc07681490182115408a400580b201dc001868703be06b4002816302aa02440ab84590c6e2274248800701da004c17782bd004d001e02c81df000a024431b815500061a1c0ab8861108e058c132814911fa0302002c05903be065c00186870db2284450189a108b20014076867904ca) (q (ReplayFast.packedGroup 1 0x1640ef8a0308aa1a1c4d082650cf21ab400587bb1032161c41a400b80b2077c501868713421d0c41a400780b201dc0ef81ad000a000406380030d0e) (ReplayFast.packedGroup 0 0x900b201dc00181df035a001400080070db200fc07689e113e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28813 : (runProg 6 (evenMask 217) (s28813,get4 s28813 0) p28813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6605 := (m.poolC false [33, 39] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h87 h96 h106 h120 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28813 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,Z7738,(R u1 Z4 1)⟩,⟨(R u68 Z1016 68),(R (R Z4874 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2001,(R Z5781 u106 106),Z2001,Z2001⟩,⟨(R u53 Z2735 53),Z7128,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4033 u14 14) u78 78) u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1328,Z5177,Z1328,Z1328⟩,⟨(R u123 Z2221 123),Z6253,(R u123 Z2221 123),(R u123 Z2221 123)⟩,⟨(R u123 (R u121 Z3026 121) 123),Z7239,(R u123 (R u121 Z3026 121) 123),(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨(R Z490 u106 106),Z4609,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1544,Z5362,Z1544,Z1544⟩,⟨(R Z2398 u78 78),Z6867,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3351,Z7386,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z729 15),(R (R (R Z4795 u14 14) u78 78) u120 120),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u4 Z1822 4),Z5563,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2505 u128 128),Z6973,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3632,Z7588,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3841,Z7764,(R u65 Z34 65)⟩,⟨Z1093,(R (R (R Z4890 u14 14) u78 78) u120 120),Z1093,Z1093⟩,⟨Z2024,(R Z5807 u120 120),Z2024,Z2024⟩,⟨(R u53 Z2760 53),Z7161,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4142,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1375,(R (R Z5225 u87 87) u106 106),Z1375,Z1375⟩,⟨Z2268,Z6581,Z2268,Z2268⟩,⟨(R Z3076 u59 59),Z7263,(R Z3076 u59 59),(R Z3076 u59 59)⟩⟩,⟨⟨(R u4 Z554 4),Z4700,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z5399 u120 120),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u15 Z2419 15),Z6902,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3462,Z7434,Z3462,Z3462⟩⟩,⟨⟨Z885,(R (R Z4812 u14 14) u78 78),Z885,Z885⟩,⟨(R u68 Z1860 68),Z5679,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2608 u113 113) u122 122),Z7004,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,⟨Z3682,Z7640,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3880,Z7791,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1126,(R Z5061 u87 87),Z1126,Z1126⟩,⟨Z2061,(R Z5833 u120 120),Z2061,Z2061⟩,⟨(R u53 Z2819 53),Z7190,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4246 u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1436,(R Z5283 u87 87),Z1436,Z1436⟩,⟨Z2316,Z6749,Z2316,Z2316⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),Z7297,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4761 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u1 Z1663 1),Z5453,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z6922,Z2454,Z2454⟩,⟨Z3530,Z7479,Z3530,Z3530⟩⟩,⟨⟨Z917,(R (R Z4842 u14 14) u78 78),Z917,Z917⟩,⟨(R u117 Z1914 117),(R Z5708 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2667,Z7032,Z2667,Z2667⟩,⟨Z3722,Z7667,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z3993 u14 14) u78 78),Z7843,(R u68 Z167 68)⟩,⟨(R u96 Z1222 96),(R Z5134 u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2151,Z5855,Z2151,Z2151⟩,⟨(R u57 Z2918 57),Z7216,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z387,Z4489,Z387,Z387⟩,⟨(R (R Z1498 u89 89) u125 125),Z5315,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2351,Z6791,Z2351,Z2351⟩,⟨(R u64 Z3272 64),Z7349,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u15 Z711 15),(R (R (R Z4778 u14 14) u78 78) u87 87),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1765,Z5493,Z1765,Z1765⟩,⟨(R u64 Z2473 64),Z6942,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3577,Z7528,Z3577,Z3577⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4858 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1965,(R Z5749 u120 120),Z1965,Z1965⟩,⟨Z2707,Z7076,Z2707,Z2707⟩,⟨Z3763,Z7702,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3805,Z7744,(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),(R (R Z4878 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2008,(R Z5787 u106 106),Z2008,Z2008⟩,⟨(R u117 Z2741 117),Z7133,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4037 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1338 u89 89) u122 122),Z5192,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R u123 Z2225 123),Z6453,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u123 (R u121 Z3036 121) 123),Z7246,(R u123 (R u121 Z3036 121) 123),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4634 u120 120),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u15 Z1565 15),(R (R Z5378 u106 106) u120 120),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2404,Z6875,Z2404,Z2404⟩,⟨Z3357,Z7393,Z3357,Z3357⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4799 u14 14) u78 78),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1831 4),(R Z5582 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6980,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3639,Z7601,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3860,Z7772,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1104,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1104,Z1104⟩,⟨Z2028,(R Z5813 u120 120),Z2028,Z2028⟩,⟨(R u117 Z2784 117),Z7173,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z296 15),Z4167,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R Z1388 u89 89),(R Z5234 u87 87),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2278,Z6714,Z2278,Z2278⟩,⟨Z3098,Z7278,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z561 4),(R Z4715 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1637 96),(R Z5404 u120 120),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2429,Z6906,Z2429,Z2429⟩,⟨Z3471,Z7447,Z3471,Z3471⟩⟩,⟨⟨Z894,(R (R Z4817 u14 14) u78 78),Z894,Z894⟩,⟨Z1871,(R Z5689 u120 120),Z1871,Z1871⟩,⟨Z2623,Z7009,Z2623,Z2623⟩,⟨Z3688,Z7650,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3884,Z7805,(R u4 Z153 4)⟩,⟨Z1135,Z5079,Z1135,Z1135⟩,⟨(R Z2077 u120 120),Z5837,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u117 Z2844 117),Z7194,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4354 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1447,(R (R Z5294 u87 87) u120 120),Z1447,Z1447⟩,⟨Z2321,Z6761,Z2321,Z2321⟩,⟨(R (R Z3209 u122 122) u125 125),Z7302,(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4765 u14 14) u78 78),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u65 Z1698 65),Z5462,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,Z6927,Z2461,Z2461⟩,⟨Z3539,Z7492,Z3539,Z3539⟩⟩,⟨⟨Z940,(R (R Z4846 u14 14) u78 78),Z940,Z940⟩,⟨Z1937,(R Z5716 u106 106),Z1937,Z1937⟩,⟨Z2677,Z7040,Z2677,Z2677⟩,⟨Z3727,Z7675,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4002 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1248 57),Z5145,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2159,Z5866,Z2159,Z2159⟩,⟨(R u57 Z2928 57),Z7221,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4509,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1507,Z5325,Z1507,Z1507⟩,⟨Z2359,Z6819,Z2359,Z2359⟩,⟨(R u64 Z3281 64),Z7359,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u15 Z715 15),(R (R (R Z4782 u14 14) u78 78) u87 87),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1789,Z5506,Z1789,Z1789⟩,⟨Z2484,Z6950,Z2484,Z2484⟩,⟨Z3583,Z7550,Z3583,Z3583⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4862 u14 14) u78 78) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1972,(R (R Z5757 u106 106) u120 120),Z1972,Z1972⟩,⟨Z2716,Z7092,Z2716,Z2716⟩,⟨Z3780,Z7718,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,Z7751,(R u65 Z24 65)⟩,⟨(R u117 Z1067 117),(R (R Z4882 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2012,Z5794,Z2012,Z2012⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7140,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4043 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1347,(R (R Z5212 u87 87) u106 106),Z1347,Z1347⟩,⟨Z2242,Z6533,Z2242,Z2242⟩,⟨(R u123 (R u121 Z3040 121) 123),Z7252,(R u123 (R u121 Z3040 121) 123),(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨(R Z540 u79 79),Z4671,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u15 Z1569 15),Z5384,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2411 15),Z6885,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3375,Z7407,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4804 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),(R Z5659 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2576,Z6986,Z2576,Z2576⟩,⟨Z3647,Z7624,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3868,Z7779,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1115,(R (R (R Z4898 u14 14) u78 78) u120 120),Z1115,Z1115⟩,⟨Z2033,Z5817,Z2033,Z2033⟩,⟨(R u117 Z2788 117),Z7179,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z329 u79 79),Z4185,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1419 u32 32),(R Z5263 u87 87),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2290 u106 106),Z6724,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7283,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4752 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1644 96),(R Z5413 u120 120),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2435,Z6910,Z2435,Z2435⟩,⟨Z3489,Z7455,Z3489,Z3489⟩⟩,⟨⟨Z903,(R (R Z4821 u14 14) u78 78),Z903,Z903⟩,⟨(R u53 Z1891 53),Z5699,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2645,Z7019,Z2645,Z2645⟩,⟨Z3696,Z7655,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3891,Z7813,(R u4 Z157 4)⟩,⟨Z1153,(R Z5084 u120 120),Z1153,Z1153⟩,⟨(R Z2081 u120 120),(R Z5843 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z2866,Z7199,Z2866,Z2866⟩⟩,⟨⟨(R u68 Z366 68),Z4373,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1471,(R Z5304 u87 87),Z1471,Z1471⟩,⟨(R (R Z2342 u105 105) u125 125),Z6773,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨(R Z3237 u59 59),Z7317,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R (R Z4769 u14 14) u78 78) u87 87),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1735,Z5474,Z1735,Z1735⟩,⟨Z2465,Z6933,Z2465,Z2465⟩,⟨Z3550,Z7504,Z3550,Z3550⟩⟩,⟨⟨(R Z964 u87 87),(R (R Z4850 u14 14) u78 78),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1948,Z5724,Z1948,Z1948⟩,⟨Z2689,Z7044,Z2689,Z2689⟩,⟨Z3733,Z7685,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z175,(R (R (R Z4010 u14 14) u78 78) u106 106),Z175,Z175⟩,⟨Z1296,(R Z5156 u106 106),Z1296,Z1296⟩,⟨Z2194,(R Z5871 u120 120),Z2194,Z2194⟩,⟨(R u57 Z2949 57),Z7227,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z440,Z4542,Z440,Z440⟩,⟨(R u96 Z1528 96),(R Z5336 u120 120),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2370 u14 14),Z6826,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3317,Z7366,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4787 u14 14) u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1802,(R Z5538 u120 120),Z1802,Z1802⟩,⟨Z2491,Z6960,Z2491,Z2491⟩,⟨Z3591,Z7568,Z3591,Z3591⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4866 u14 14) u78 78) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1976,(R Z5763 u106 106),Z1976,Z1976⟩,⟨(R u53 Z2724 53),Z7107,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3786,Z7727,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3835,Z7759,(R u65 Z30 65)⟩,⟨Z1084,(R (R Z4886 u14 14) u78 78),Z1084,Z1084⟩,⟨Z2020,Z5800,Z2020,Z2020⟩,⟨(R u53 Z2756 53),Z7155,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4047 u14 14) u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1364 u59 59),(R (R Z5218 u87 87) u120 120),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z2254,Z6549,Z2254,Z2254⟩,⟨(R u64 Z3069 64),Z7259,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R Z545 u79 79),Z4682,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u15 Z1573 15),(R Z5393 u120 120),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2415,Z6895,Z2415,Z2415⟩,⟨Z3417,Z7428,Z3417,Z3417⟩⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R Z4808 u14 14) u78 78),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u68 Z1853 68),(R Z5670 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2598,Z6997,Z2598,Z2598⟩,⟨Z3672,Z7633,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3876,Z7785,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1121,(R (R Z4902 u14 14) u78 78),Z1121,Z1121⟩,⟨Z2052,Z5822,Z2052,Z2052⟩,⟨(R u53 Z2809 53),Z7183,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4238 u87 87) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1427 96),(R (R Z5269 u87 87) u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2294 u106 106),Z6738,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u64 Z3171 64),Z7288,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4757 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5428,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2444,Z6914,Z2444,Z2444⟩,⟨Z3498,Z7474,Z3498,Z3498⟩⟩,⟨⟨Z913,(R (R Z4825 u14 14) u78 78),Z913,Z913⟩,⟨(R u117 Z1907 117),(R Z5704 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2649,Z7024,Z2649,Z2649⟩,⟨Z3713,Z7661,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z3986 u14 14) u78 78),Z7834,(R u68 Z163 68)⟩,⟨Z1186,Z5090,Z1186,Z1186⟩,⟨(R u57 Z2095 57),(R Z5848 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z2879 64),Z7205,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4414,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1487,(R (R Z5309 u87 87) u120 120),Z1487,Z1487⟩,⟨(R (R Z2347 u105 105) u125 125),Z6783,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨(R u64 Z3266 64),Z7339,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u15 Z707 15),(R (R (R (R Z4774 u14 14) u78 78) u87 87) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1761,Z5485,Z1761,Z1761⟩,⟨Z2469,Z6937,Z2469,Z2469⟩,⟨Z3569,Z7512,Z3569,Z3569⟩⟩,⟨⟨Z970,(R (R Z4854 u14 14) u78 78),Z970,Z970⟩,⟨Z1961,(R Z5734 u120 120),Z1961,Z1961⟩,⟨Z2695,Z7065,Z2695,Z2695⟩,⟨Z3739,Z7695,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4022 u14 14) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1305,Z5170,Z1305,Z1305⟩,⟨(R Z2210 u59 59),Z6129,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u57 Z2953 57),Z7234,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4581 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1535,Z5354,Z1535,Z1535⟩,⟨Z2382,Z6845,Z2382,Z2382⟩,⟨Z3331,Z7380,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4791 u14 14) u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1815,(R Z5555 u120 120),Z1815,Z1815⟩,⟨(R Z2501 u128 128),Z6967,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3596,Z7579,Z3596,Z3596⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z4870 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1985,(R Z5772 u106 106),Z1985,Z1985⟩,⟨(R u53 Z2728 53),Z7114,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3792,Z7734,Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3800,Z7739,(R u1 Z12 1)⟩,⟨Z1023,(R (R Z4875 u14 14) u78 78),Z1023,Z1023⟩,⟨Z2003,(R (R Z5784 u106 106) u120 120),Z2003,Z2003⟩,⟨(R u53 Z2736 53),Z7129,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4034 u14 14) u78 78) u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1335 u89 89),(R Z5179 u120 120),(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2222,Z6309,Z2222,Z2222⟩,⟨(R u123 (R u121 Z3027 121) 123),Z7242,(R u123 (R u121 Z3027 121) 123),(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4613,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1551 u78 78),(R Z5373 u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6869,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3352,Z7388,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4796 u14 14) u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u4 Z1825 4),(R Z5568 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2506 u128 128),Z6976,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3633,Z7595,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3854,Z7769,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1098,(R (R Z4891 u14 14) u78 78),Z1098,Z1098⟩,⟨Z2025,Z5808,Z2025,Z2025⟩,⟨(R u53 Z2761 53),Z7164,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z281,Z4143,Z281,Z281⟩,⟨(R u123 Z1376 123),(R (R Z5231 u87 87) u120 120),(R u123 Z1376 123),(R u123 Z1376 123)⟩,⟨Z2273,Z6605,Z2273,Z2273⟩,⟨(R u123 Z3086 123),Z7266,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨(R u4 Z555 4),Z4702,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1633 96),Z5401,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u15 Z2420 15),Z6903,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3465,Z7441,Z3465,Z3465⟩⟩,⟨⟨Z887,(R (R Z4814 u14 14) u78 78),Z887,Z887⟩,⟨(R u68 Z1862 68),Z5680,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2610 u113 113) u122 122),Z7005,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,⟨Z3683,Z7643,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3881,Z7792,(R u4 Z145 4)⟩,⟨Z1127,(R (R Z5069 u87 87) u120 120),Z1127,Z1127⟩,⟨Z2065,(R Z5834 u120 120),Z2065,Z2065⟩,⟨(R u53 Z2820 53),Z7191,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4265,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1438 96),(R (R Z5288 u87 87) u120 120),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2318,Z6754,Z2318,Z2318⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),Z7298,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4762 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1680,Z5456,Z1680,Z1680⟩,⟨(R u64 Z2457 64),Z6923,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3531,Z7480,Z3531,Z3531⟩⟩,⟨⟨Z922,(R (R Z4843 u14 14) u78 78),Z922,Z922⟩,⟨Z1919,(R (R Z5713 u106 106) u120 120),Z1919,Z1919⟩,⟨Z2668,Z7034,Z2668,Z2668⟩,⟨Z3724,Z7670,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z3994 u14 14) u78 78),Z7846,(R u68 Z168 68)⟩,⟨(R (R Z1231 u87 87) u120 120),Z5135,(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2154,(R Z5858 u120 120),Z2154,Z2154⟩,⟨(R u57 Z2925 57),Z7217,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4498 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5317 u106 106),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2353,Z6796,Z2353,Z2353⟩,⟨(R u64 Z3275 64),Z7350,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u15 Z712 15),(R (R (R Z4779 u14 14) u78 78) u87 87),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1782,Z5500,Z1782,Z1782⟩,⟨(R u64 Z2474 64),Z6943,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3579,Z7529,Z3579,Z3579⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1968,Z5750,Z1968,Z1968⟩,⟨(R Z2713 u120 120),Z7083,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3775,Z7703,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,Z7745,(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4879 u14 14) u78 78) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2009,(R Z5788 u106 106),Z2009,Z2009⟩,⟨(R u117 Z2744 117),Z7134,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4038 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z5193 u87 87),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2233,Z6469,Z2233,Z2233⟩,⟨(R u123 (R u121 Z3037 121) 123),Z7248,(R u123 (R u121 Z3037 121) 123),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨(R u15 Z512 15),Z4642,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1566,(R Z5379 u106 106),Z1566,Z1566⟩,⟨(R u15 Z2405 15),Z6878,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3359,Z7395,Z3359,Z3359⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4801 u14 14) u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1833 4),(R Z5583 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6982,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3641,Z7602,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3861,Z7773,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1105,(R (R Z4895 u14 14) u78 78),Z1105,Z1105⟩,⟨Z2029,Z5814,Z2029,Z2029⟩,⟨(R u117 Z2785 117),Z7174,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z297,(R Z4175 u120 120),Z297,Z297⟩,⟨Z1394,(R Z5255 u87 87),Z1394,Z1394⟩,⟨Z2285,Z6715,Z2285,Z2285⟩,⟨(R (R Z3104 u122 122) u128 128),Z7279,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4722,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1638 96),Z5407,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2430,Z6907,Z2430,Z2430⟩,⟨Z3472,Z7449,Z3472,Z3472⟩⟩,⟨⟨Z895,(R (R Z4818 u14 14) u78 78),Z895,Z895⟩,⟨(R u53 Z1874 53),Z5691,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2634 u59 59),Z7010,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3689,Z7652,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3885,Z7806,(R u4 Z154 4)⟩,⟨Z1137,Z5080,Z1137,Z1137⟩,⟨Z2078,Z5838,Z2078,Z2078⟩,⟨(R u117 Z2846 117),Z7196,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4358,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1450,(R Z5296 u87 87),Z1450,Z1450⟩,⟨Z2323,Z6762,Z2323,Z2323⟩,⟨Z3211,Z7303,Z3211,Z3211⟩⟩,⟨⟨Z644,(R (R Z4766 u14 14) u78 78),Z644,Z644⟩,⟨Z1712,(R Z5464 u106 106),Z1712,Z1712⟩,⟨(R u64 Z2462 64),Z6928,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3540,Z7501,Z3540,Z3540⟩⟩,⟨⟨Z941,(R (R Z4847 u14 14) u78 78),Z941,Z941⟩,⟨Z1939,Z5717,Z1939,Z1939⟩,⟨Z2678,Z7041,Z2678,Z2678⟩,⟨Z3729,Z7679,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4003 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1288,(R Z5149 u106 106),Z1288,Z1288⟩,⟨Z2161,Z5868,Z2161,Z2161⟩,⟨(R (R u57 Z2929 57) u59 59),Z7223,(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨(R u65 Z418 65),Z4511,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1509,Z5326,Z1509,Z1509⟩,⟨Z2360,Z6821,Z2360,Z2360⟩,⟨(R u64 (R Z3287 u32 32) 64),Z7362,(R u64 (R Z3287 u32 32) 64),(R u64 (R Z3287 u32 32) 64)⟩⟩,⟨⟨(R u15 Z716 15),(R (R (R Z4783 u14 14) u78 78) u87 87),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1791,Z5507,Z1791,Z1791⟩,⟨Z2485,Z6953,Z2485,Z2485⟩,⟨Z3585,Z7554,Z3585,Z3585⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4863 u14 14) u78 78) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1973,(R Z5759 u106 106),Z1973,Z1973⟩,⟨(R Z2717 u120 120),Z7096,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3782,Z7720,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,Z7754,(R u65 Z25 65)⟩,⟨(R u117 Z1069 117),(R (R Z4883 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2013,Z5795,Z2013,Z2013⟩,⟨Z2753,Z7141,Z2753,Z2753⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4044 u14 14) u78 78),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1349,(R Z5213 u87 87),Z1349,Z1349⟩,⟨Z2243,Z6537,Z2243,Z2243⟩,⟨(R u123 (R u121 Z3041 121) 123),Z7253,(R u123 (R u121 Z3041 121) 123),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨(R Z541 u79 79),Z4674,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u15 Z1570 15),Z5387,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2412,Z6886,Z2412,Z2412⟩,⟨Z3376,Z7408,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4805 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),Z5661,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2581,Z6989,Z2581,Z2581⟩,⟨Z3649,Z7625,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3873,Z7782,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1116,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1116,Z1116⟩,⟨Z2038,Z5818,Z2038,Z2038⟩,⟨(R u117 Z2789 117),Z7180,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z4187,(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨(R Z1420 u32 32),(R (R Z5264 u87 87) u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2291 u106 106),Z6725,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7284,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4753 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1646 96),(R Z5414 u120 120),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2438,Z6911,Z2438,Z2438⟩,⟨Z3493,Z7456,Z3493,Z3493⟩⟩,⟨⟨Z905,(R (R (R Z4822 u14 14) u78 78) u120 120),Z905,Z905⟩,⟨(R u117 Z1900 117),Z5700,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2646,Z7020,Z2646,Z2646⟩,⟨Z3707,Z7656,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z3977 u14 14) u78 78),Z7819,(R u4 Z158 4)⟩,⟨Z1154,Z5086,Z1154,Z1154⟩,⟨(R Z2082 u120 120),Z5845,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u64 Z2876 64),Z7200,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4374,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1472,(R Z5305 u87 87),Z1472,Z1472⟩,⟨(R (R Z2344 u105 105) u125 125),Z6776,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨(R u123 Z3256 123),Z7321,(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R (R Z4770 u14 14) u78 78) u87 87),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1736,Z5478,Z1736,Z1736⟩,⟨(R u64 Z2466 64),Z6934,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3563,Z7508,Z3563,Z3563⟩⟩,⟨⟨(R Z966 u87 87),(R (R Z4851 u14 14) u78 78),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1949,(R Z5728 u120 120),Z1949,Z1949⟩,⟨Z2690,Z7047,Z2690,Z2690⟩,⟨Z3735,Z7688,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4011 u14 14) u78 78) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1299,Z5158,Z1299,Z1299⟩,⟨Z2196,Z5872,Z2196,Z2196⟩,⟨(R u57 Z2950 57),Z7228,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z450,Z4546,Z450,Z450⟩,⟨(R u96 Z1530 96),Z5338,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2374 u14 14),Z6827,(R Z2374 u14 14),(R Z2374 u14 14)⟩,⟨Z3319,Z7367,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4788 u14 14) u78 78),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1808,Z5539,Z1808,Z1808⟩,⟨Z2493,Z6961,Z2493,Z2493⟩,⟨Z3593,Z7574,Z3593,Z3593⟩⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z4867 u14 14) u78 78) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1977,(R (R Z5764 u106 106) u120 120),Z1977,Z1977⟩,⟨(R u53 Z2725 53),Z7108,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3787,Z7728,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3837,Z7760,(R u65 Z31 65)⟩,⟨Z1087,(R (R Z4887 u14 14) u78 78),Z1087,Z1087⟩,⟨Z2021,Z5801,Z2021,Z2021⟩,⟨(R u53 Z2757 53),Z7156,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4048 u14 14) u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1367 u59 59),(R Z5219 u87 87),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2264,Z6553,Z2264,Z2264⟩,⟨(R u64 Z3070 64),Z7260,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z546,Z4686,Z546,Z546⟩,⟨(R u96 Z1580 96),Z5396,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u15 Z2416 15),Z6898,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3418,Z7430,Z3418,Z3418⟩⟩,⟨⟨Z864,(R (R (R Z4809 u14 14) u78 78) u120 120),Z864,Z864⟩,⟨(R u68 Z1854 68),(R Z5671 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2599,Z6998,Z2599,Z2599⟩,⟨Z3674,Z7634,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3877,Z7787,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1123,(R (R Z4903 u14 14) u78 78),Z1123,Z1123⟩,⟨Z2055,(R Z5828 u120 120),Z2055,Z2055⟩,⟨(R u53 Z2810 53),Z7184,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4242 u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1431 96),(R (R Z5275 u87 87) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2295,Z6740,Z2295,Z2295⟩,⟨(R u64 Z3174 64),Z7290,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4758 u14 14) u78 78) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5430,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R Z2449 u79 79),Z6915,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3500,Z7475,Z3500,Z3500⟩⟩,⟨⟨Z914,(R (R (R Z4839 u14 14) u78 78) u106 106),Z914,Z914⟩,⟨(R u117 Z1909 117),Z5705,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2658,Z7025,Z2658,Z2658⟩,⟨Z3718,Z7662,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z3988 u14 14) u78 78),Z7837,(R u68 Z164 68)⟩,⟨(R Z1203 u32 32),Z5099,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2143,(R Z5849 u120 120),Z2143,Z2143⟩,⟨Z2882,Z7206,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z377 68),Z4470,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z5310 u87 87),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2348,Z6786,Z2348,Z2348⟩,⟨(R u64 Z3267 64),Z7340,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u15 Z708 15),(R (R (R Z4775 u14 14) u78 78) u87 87),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1762 u106 106),Z5486,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u64 Z2470 64),Z6938,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3570,Z7513,Z3570,Z3570⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4855 u14 14) u78 78) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1962,Z5744,Z1962,Z1962⟩,⟨Z2700,Z7068,Z2700,Z2700⟩,⟨Z3741,Z7699,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4025 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1310,Z5171,Z1310,Z1310⟩,⟨(R Z2212 u59 59),Z6145,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u57 Z2954 57),Z7235,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4582 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u96 Z1537 96),Z5355,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2388,Z6852,Z2388,Z2388⟩,⟨Z3337,Z7383,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4792 u14 14) u78 78),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1816,Z5556,Z1816,Z1816⟩,⟨Z2502,Z6968,Z2502,Z2502⟩,⟨Z3613,Z7582,Z3613,Z3613⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z4871 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1986,(R Z5773 u106 106),Z1986,Z1986⟩,⟨(R u53 Z2729 53),Z7115,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3793,Z7735,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3801,Z7742,(R u1 Z13 1)⟩,⟨(R u53 Z1027 53),(R (R Z4876 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2005,(R (R Z5785 u106 106) u120 120),Z2005,Z2005⟩,⟨(R u117 Z2737 117),Z7131,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4035 u14 14) u78 78) u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z5189 u120 120),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R u123 Z2223 123),Z6361,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u123 (R u121 Z3028 121) 123),Z7244,(R u123 (R u121 Z3028 121) 123),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4614,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1553,(R Z5374 u106 106),Z1553,Z1553⟩,⟨(R (R Z2400 u78 78) u106 106),Z6871,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3353,Z7389,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4797 u14 14) u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u4 Z1827 4),Z5571,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6978,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3635,Z7599,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3858,Z7770,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1101,(R (R Z4892 u14 14) u78 78),Z1101,Z1101⟩,⟨Z2026,Z5809,Z2026,Z2026⟩,⟨(R u53 Z2762 53),Z7167,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u15 Z289 15),Z4159,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u123 Z1377 123),(R Z5232 u87 87),(R u123 Z1377 123),(R u123 Z1377 123)⟩,⟨Z2274,Z6653,Z2274,Z2274⟩,⟨(R u123 Z3087 123),Z7269,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4713 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1634 96),Z5402,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u15 Z2421 15),Z6904,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3467,Z7442,Z3467,Z3467⟩⟩,⟨⟨Z888,(R (R Z4815 u14 14) u78 78),Z888,Z888⟩,⟨(R u68 Z1863 68),Z5685,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2611 u113 113) u122 122),Z7006,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,⟨Z3684,Z7646,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3882,Z7797,(R u4 Z149 4)⟩,⟨Z1128,(R Z5070 u87 87),Z1128,Z1128⟩,⟨Z2067,Z5835,Z2067,Z2067⟩,⟨(R u53 Z2821 53),Z7192,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4305,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1439 96),(R Z5289 u87 87),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2319,Z6755,Z2319,Z2319⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),Z7299,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z595,(R (R Z4763 u14 14) u78 78),Z595,Z595⟩,⟨(R u65 Z1689 65),Z5457,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,Z6924,Z2459,Z2459⟩,⟨Z3534,Z7483,Z3534,Z3534⟩⟩,⟨⟨Z924,(R (R Z4844 u14 14) u78 78),Z924,Z924⟩,⟨Z1924,(R Z5714 u106 106),Z1924,Z1924⟩,⟨Z2671,Z7037,Z2671,Z2671⟩,⟨Z3725,Z7673,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z3996 u14 14) u78 78),Z7849,(R u68 Z169 68)⟩,⟨(R u57 Z1239 57),Z5137,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2157,Z5860,Z2157,Z2157⟩,⟨(R u57 Z2926 57),Z7218,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4499 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1500,Z5320,Z1500,Z1500⟩,⟨Z2354,Z6803,Z2354,Z2354⟩,⟨(R u64 Z3276 64),Z7351,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u15 Z713 15),(R (R (R (R Z4780 u14 14) u78 78) u87 87) u120 120),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1787,Z5501,Z1787,Z1787⟩,⟨Z2481,Z6944,Z2481,Z2481⟩,⟨Z3581,Z7536,Z3581,Z3581⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4860 u14 14) u78 78) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1969,Z5751,Z1969,Z1969⟩,⟨(R Z2714 u120 120),Z7085,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3776,Z7712,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3808,Z7746,(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),(R (R Z4880 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2010,Z5789,Z2010,Z2010⟩,⟨(R u117 Z2745 117),Z7137,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z228,(R (R Z4040 u14 14) u78 78),Z228,Z228⟩,⟨Z1341,(R Z5206 u87 87),Z1341,Z1341⟩,⟨(R u123 Z2235 123),Z6493,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u123 (R u121 Z3038 121) 123),Z7250,(R u123 (R u121 Z3038 121) 123),(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨Z517,(R Z4658 u120 120),Z517,Z517⟩,⟨(R u15 Z1567 15),(R Z5381 u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2408 15),Z6879,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3372,Z7400,Z3372,Z3372⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4802 u14 14) u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1834 4),Z5584,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2560,Z6983,Z2560,Z2560⟩,⟨Z3642,Z7603,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3862,Z7774,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1108,(R (R Z4896 u14 14) u78 78),Z1108,Z1108⟩,⟨Z2030,Z5815,Z2030,Z2030⟩,⟨(R u117 Z2786 117),Z7176,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z301 15),Z4178,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1398,(R Z5256 u87 87),Z1398,Z1398⟩,⟨Z2287,Z6716,Z2287,Z2287⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7280,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4729,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1640 96),(R Z5408 u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2432,Z6908,Z2432,Z2432⟩,⟨Z3473,Z7450,Z3473,Z3473⟩⟩,⟨⟨Z897,(R (R Z4819 u14 14) u78 78),Z897,Z897⟩,⟨(R u53 Z1879 53),Z5692,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2635 u59 59),Z7013,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3690,Z7653,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3886,Z7810,(R u4 Z155 4)⟩,⟨Z1146,Z5081,Z1146,Z1146⟩,⟨(R Z2079 u120 120),(R Z5839 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z2857 u87 87) u120 120),Z7197,(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨(R u68 Z361 68),Z4361,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1469,(R Z5297 u87 87),Z1469,Z1469⟩,⟨Z2325,Z6764,Z2325,Z2325⟩,⟨(R u64 Z3220 64),Z7304,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z645,(R (R Z4767 u14 14) u78 78),Z645,Z645⟩,⟨Z1729,(R Z5465 u106 106),Z1729,Z1729⟩,⟨Z2463,Z6929,Z2463,Z2463⟩,⟨Z3543,Z7502,Z3543,Z3543⟩⟩,⟨⟨Z943,(R (R Z4848 u14 14) u78 78),Z943,Z943⟩,⟨Z1942,Z5722,Z1942,Z1942⟩,⟨Z2679,Z7042,Z2679,Z2679⟩,⟨Z3730,Z7682,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4006 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1293,(R (R Z5153 u106 106) u120 120),Z1293,Z1293⟩,⟨Z2162,(R Z5869 u120 120),Z2162,Z2162⟩,⟨(R u57 Z2947 57),Z7224,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4538 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1518,Z5328,Z1518,Z1518⟩,⟨Z2362,Z6823,Z2362,Z2362⟩,⟨(R u64 (R Z3288 u32 32) 64),Z7364,(R u64 (R Z3288 u32 32) 64),(R u64 (R Z3288 u32 32) 64)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4784 u14 14) u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1793,Z5508,Z1793,Z1793⟩,⟨Z2487,Z6956,Z2487,Z2487⟩,⟨Z3586,Z7558,Z3586,Z3586⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R (R Z4864 u14 14) u78 78) u106 106) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1974,(R Z5760 u106 106),Z1974,Z1974⟩,⟨(R Z2718 u120 120),Z7098,(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3783,Z7724,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,Z7756,(R u65 Z28 65)⟩,⟨Z1076,(R (R Z4884 u14 14) u78 78),Z1076,Z1076⟩,⟨Z2014,Z5796,Z2014,Z2014⟩,⟨(R u53 Z2754 53),Z7142,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z251,(R (R Z4045 u14 14) u78 78),Z251,Z251⟩,⟨Z1358,(R Z5215 u87 87),Z1358,Z1358⟩,⟨Z2245,Z6541,Z2245,Z2245⟩,⟨(R u123 Z3050 123),Z7254,(R u123 Z3050 123),(R u123 Z3050 123)⟩⟩,⟨⟨Z543,(R Z4678 u120 120),Z543,Z543⟩,⟨Z1571,Z5390,Z1571,Z1571⟩,⟨Z2413,Z6891,Z2413,Z2413⟩,⟨Z3412,Z7412,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4806 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),(R Z5664 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2582,Z6990,Z2582,Z2582⟩,⟨Z3651,Z7627,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3874,Z7783,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1117,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1117,Z1117⟩,⟨Z2044,(R Z5819 u120 120),Z2044,Z2044⟩,⟨(R u53 Z2807 53),Z7181,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R (R Z4216 u87 87) u106 106),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨(R u96 Z1421 96),(R Z5265 u87 87),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2292 u106 106),Z6728,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3158,Z7285,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4754 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1649 96),Z5417,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2439,Z6912,Z2439,Z2439⟩,⟨Z3495,Z7458,Z3495,Z3495⟩⟩,⟨⟨Z908,(R (R Z4823 u14 14) u78 78),Z908,Z908⟩,⟨(R u117 Z1903 117),Z5701,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u123 Z2647 123),Z7022,(R u123 Z2647 123),(R u123 Z2647 123)⟩,⟨Z3710,Z7657,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z3978 u14 14) u78 78),Z7824,(R u68 Z160 68)⟩,⟨Z1155,Z5087,Z1155,Z1155⟩,⟨(R u57 Z2086 57),Z5846,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z2877 64),Z7203,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4406 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1473,(R (R Z5307 u87 87) u120 120),Z1473,Z1473⟩,⟨(R Z2345 u125 125),Z6780,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7334,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R (R Z4772 u14 14) u78 78) u87 87),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1750,Z5479,Z1750,Z1750⟩,⟨Z2467,Z6935,Z2467,Z2467⟩,⟨Z3566,Z7509,Z3566,Z3566⟩⟩,⟨⟨Z967,(R (R Z4852 u14 14) u78 78),Z967,Z967⟩,⟨Z1952,Z5729,Z1952,Z1952⟩,⟨Z2692,Z7050,Z2692,Z2692⟩,⟨Z3737,Z7692,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4014 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1300,Z5162,Z1300,Z1300⟩,⟨Z2198,Z5989,Z2198,Z2198⟩,⟨(R u57 Z2951 57),Z7229,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z456,(R Z4562 u106 106),Z456,Z456⟩,⟨Z1531,Z5339,Z1531,Z1531⟩,⟨Z2376,Z6836,Z2376,Z2376⟩,⟨Z3323,Z7368,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z721 15),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1813,(R (R Z5547 u106 106) u120 120),Z1813,Z1813⟩,⟨Z2495,Z6962,Z2495,Z2495⟩,⟨Z3594,Z7575,Z3594,Z3594⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4868 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1982,(R Z5766 u106 106),Z1982,Z1982⟩,⟨(R u53 Z2726 53),Z7109,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3789,Z7730,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3839,Z7761,(R u65 Z32 65)⟩,⟨Z1088,(R (R Z4888 u14 14) u78 78),Z1088,Z1088⟩,⟨Z2022,(R Z5803 u120 120),Z2022,Z2022⟩,⟨(R u53 Z2758 53),Z7158,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z277,Z4125,Z277,Z277⟩,⟨Z1372,(R Z5220 u87 87),Z1372,Z1372⟩,⟨Z2266,Z6557,Z2266,Z2266⟩,⟨(R u64 Z3071 64),Z7261,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4694 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1583 96),Z5397,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u15 Z2417 15),Z6899,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3420,Z7431,Z3420,Z3420⟩⟩,⟨⟨Z879,(R (R Z4810 u14 14) u78 78),Z879,Z879⟩,⟨(R u68 Z1857 68),Z5673,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2602,Z6999,Z2602,Z2602⟩,⟨Z3675,Z7635,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3878,Z7788,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1124,(R Z5058 u87 87),Z1124,Z1124⟩,⟨Z2056,Z5829,Z2056,Z2056⟩,⟨(R u53 Z2817 53),Z7185,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4244 u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1433 96),(R (R Z5281 u87 87) u120 120),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2304,Z6745,Z2304,Z2304⟩,⟨Z3183,Z7295,Z3183,Z3183⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4759 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5451,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2450 u79 79),Z6917,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3505,Z7476,Z3505,Z3505⟩⟩,⟨⟨Z915,(R (R Z4840 u14 14) u78 78),Z915,Z915⟩,⟨(R u117 Z1911 117),Z5706,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u123 Z2659 123),Z7028,(R u123 Z2659 123),(R u123 Z2659 123)⟩,⟨Z3719,Z7663,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3990 u14 14) u78 78),Z7838,(R u68 Z165 68)⟩,⟨(R Z1208 u32 32),Z5103,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2147,Z5851,Z2147,Z2147⟩,⟨(R u57 Z2916 57),Z7212,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4473 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z5311 u87 87),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2349,Z6787,Z2349,Z2349⟩,⟨(R u64 Z3269 64),Z7341,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u15 Z709 15),(R (R (R Z4776 u14 14) u78 78) u87 87),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1763 u106 106),Z5489,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u64 Z2471 64),Z6940,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3574,Z7522,Z3574,Z3574⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4856 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1963,Z5745,Z1963,Z1963⟩,⟨Z2701,Z7071,Z2701,Z2701⟩,⟨Z3746,Z7700,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4026 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1311,(R Z5174 u120 120),Z1311,Z1311⟩,⟨(R Z2215 u59 59),Z6193,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R u57 Z2955 57),Z7236,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4590,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1539 96),Z5356,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6853,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3339,Z7384,Z3339,Z3339⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4793 u14 14) u78 78),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1817,Z5557,Z1817,Z1817⟩,⟨(R Z2503 u128 128),Z6969,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3620,Z7584,Z3620,Z3620⟩⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z4872 u14 14) u78 78) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1995,(R Z5778 u106 106),Z1995,Z1995⟩,⟨(R u53 Z2731 53),Z7116,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3794,Z7736,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3803,Z7743,(R u1 Z18 1)⟩,⟨(R u53 Z1030 53),(R (R Z4877 u14 14) u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2007,(R Z5786 u106 106),Z2007,Z2007⟩,⟨(R u117 Z2740 117),Z7132,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4036 u14 14) u78 78) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1337 u89 89) u122 122),Z5191,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2224,Z6409,Z2224,Z2224⟩,⟨(R u123 (R u121 Z3029 121) 123),Z7245,(R u123 (R u121 Z3029 121) 123),(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨Z493,Z4626,Z493,Z493⟩,⟨Z1564,(R Z5375 u106 106),Z1564,Z1564⟩,⟨Z2401,Z6872,Z2401,Z2401⟩,⟨Z3355,Z7392,Z3355,Z3355⟩⟩,⟨⟨Z758,(R (R Z4798 u14 14) u78 78),Z758,Z758⟩,⟨(R u4 Z1828 4),(R Z5581 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6979,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3637,Z7600,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3859,Z7771,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1103,(R (R Z4893 u14 14) u78 78),Z1103,Z1103⟩,⟨Z2027,(R Z5812 u120 120),Z2027,Z2027⟩,⟨(R u53 Z2763 53),Z7168,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z291,Z4165,Z291,Z291⟩,⟨(R u123 Z1387 123),(R Z5233 u87 87),(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨Z2276,Z6661,Z2276,Z2276⟩,⟨(R u123 Z3088 123),Z7275,(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4714 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1635 96),Z5403,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2428,Z6905,Z2428,Z2428⟩,⟨Z3470,Z7445,Z3470,Z3470⟩⟩,⟨⟨Z891,(R (R (R Z4816 u14 14) u78 78) u106 106),Z891,Z891⟩,⟨(R u68 Z1864 68),Z5688,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2613,Z7007,Z2613,Z2613⟩,⟨Z3686,Z7649,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3883,Z7800,(R u4 Z150 4)⟩,⟨Z1134,(R Z5078 u106 106),Z1134,Z1134⟩,⟨Z2071,Z5836,Z2071,Z2071⟩,⟨(R u53 Z2822 53),Z7193,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4306,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1444,(R Z5290 u87 87),Z1444,Z1444⟩,⟨Z2320,Z6758,Z2320,Z2320⟩,⟨(R (R Z3208 u125 125) u128 128),Z7301,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z599,(R (R (R Z4764 u14 14) u78 78) u120 120),Z599,Z599⟩,⟨(R u65 Z1692 65),Z5461,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2460 64),Z6926,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3538,Z7486,Z3538,Z3538⟩⟩,⟨⟨Z935,(R (R (R Z4845 u14 14) u78 78) u120 120),Z935,Z935⟩,⟨Z1935,(R Z5715 u106 106),Z1935,Z1935⟩,⟨Z2672,Z7038,Z2672,Z2672⟩,⟨Z3726,Z7674,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4001 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1242 57),Z5141,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2158,(R Z5864 u120 120),Z2158,Z2158⟩,⟨(R u57 Z2927 57),Z7220,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4506,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1505,(R Z5323 u120 120),Z1505,Z1505⟩,⟨Z2356,Z6809,Z2356,Z2356⟩,⟨(R u64 Z3278 64),Z7353,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u15 Z714 15),(R (R (R Z4781 u14 14) u78 78) u87 87),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1788,(R Z5504 u120 120),Z1788,Z1788⟩,⟨Z2482,Z6949,Z2482,Z2482⟩,⟨Z3582,Z7543,Z3582,Z3582⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4861 u14 14) u78 78) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1971,Z5752,Z1971,Z1971⟩,⟨(R Z2715 u120 120),Z7086,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3778,Z7715,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3809,Z7749,(R u65 Z23 65)⟩,⟨(R u117 Z1058 117),(R (R Z4881 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2011,(R Z5792 u120 120),Z2011,Z2011⟩,⟨(R u117 Z2751 117),Z7139,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z244,(R (R Z4042 u14 14) u78 78),Z244,Z244⟩,⟨Z1346,(R Z5208 u87 87),Z1346,Z1346⟩,⟨(R Z2237 u105 105),Z6513,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R u123 (R u121 Z3039 121) 123),Z7251,(R u123 (R u121 Z3039 121) 123),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨Z523,Z4662,Z523,Z523⟩,⟨Z1568,Z5383,Z1568,Z1568⟩,⟨(R u15 Z2410 15),Z6884,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3373,Z7401,Z3373,Z3373⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z4803 u14 14) u78 78) u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1836 4),Z5586,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2573,Z6985,Z2573,Z2573⟩,⟨Z3644,Z7620,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3866,Z7778,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1114,(R (R Z4897 u14 14) u78 78),Z1114,Z1114⟩,⟨Z2032,Z5816,Z2032,Z2032⟩,⟨(R u117 Z2787 117),Z7178,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4182,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1415 u32 32),(R Z5257 u87 87),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2289 u106 106),Z6721,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7281,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4751 u14 14) u78 78) u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1643 96),Z5410,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2433,Z6909,Z2433,Z2433⟩,⟨Z3488,Z7451,Z3488,Z3488⟩⟩,⟨⟨Z901,(R (R Z4820 u14 14) u78 78),Z901,Z901⟩,⟨(R u53 Z1885 53),Z5697,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2639 u59 59),Z7018,(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3692,Z7654,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3890,Z7812,(R u4 Z156 4)⟩,⟨Z1151,Z5083,Z1151,Z1151⟩,⟨(R Z2080 u120 120),Z5842,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z2865,Z7198,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z365 68),Z4362,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1470,(R (R Z5303 u87 87) u120 120),Z1470,Z1470⟩,⟨Z2336,Z6769,Z2336,Z2336⟩,⟨(R u64 Z3221 64),Z7305,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4768 u14 14) u78 78) u87 87),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1734,(R Z5470 u106 106),Z1734,Z1734⟩,⟨(R u64 Z2464 64),Z6930,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3546,Z7503,Z3546,Z3546⟩⟩,⟨⟨Z958,(R (R (R Z4849 u14 14) u78 78) u106 106),Z958,Z958⟩,⟨Z1945,Z5723,Z1945,Z1945⟩,⟨Z2683,Z7043,Z2683,Z2683⟩,⟨Z3732,Z7683,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4009 u14 14) u78 78) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1294,(R Z5155 u106 106),Z1294,Z1294⟩,⟨Z2189,(R Z5870 u120 120),Z2189,Z2189⟩,⟨(R u57 Z2948 57),Z7225,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4540 u120 120),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u96 Z1527 96),Z5333,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2365,Z6825,Z2365,Z2365⟩,⟨(R u64 (R Z3289 u32 32) 64),Z7365,(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4785 u14 14) u78 78),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1796,Z5531,Z1796,Z1796⟩,⟨Z2489,Z6957,Z2489,Z2489⟩,⟨Z3589,Z7562,Z3589,Z3589⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4865 u14 14) u78 78) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1975,(R Z5761 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2722 53),Z7105,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3784,Z7725,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3833,Z7757,(R u65 Z29 65)⟩,⟨Z1082,(R (R (R Z4885 u14 14) u78 78) u120 120),Z1082,Z1082⟩,⟨Z2016,(R Z5798 u120 120),Z2016,Z2016⟩,⟨(R u53 Z2755 53),Z7143,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4046 u14 14) u78 78),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1363 u59 59),(R Z5216 u87 87),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2248,Z6545,Z2248,Z2248⟩,⟨Z3052,Z7257,Z3052,Z3052⟩⟩,⟨⟨(R Z544 u79 79),(R Z4679 u120 120),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u15 Z1572 15),Z5392,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u15 Z2414 15),Z6892,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3413,Z7421,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4807 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1851 68),(R Z5665 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2585,Z6992,Z2585,Z2585⟩,⟨Z3671,Z7628,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3875,Z7784,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1118,(R (R Z4901 u14 14) u78 78),Z1118,Z1118⟩,⟨Z2046,Z5821,Z2046,Z2046⟩,⟨(R u53 Z2808 53),Z7182,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z334,(R Z4226 u87 87),Z334,Z334⟩,⟨(R u96 Z1425 96),(R Z5267 u87 87),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2293,Z6734,Z2293,Z2293⟩,⟨(R u64 Z3170 64),Z7287,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4756 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5424,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2441,Z6913,Z2441,Z2441⟩,⟨Z3496,Z7459,Z3496,Z3496⟩⟩,⟨⟨Z911,(R (R Z4824 u14 14) u78 78),Z911,Z911⟩,⟨(R u117 Z1905 117),(R Z5703 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u123 Z2648 123),Z7023,(R u123 Z2648 123),(R u123 Z2648 123)⟩,⟨Z3712,Z7658,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z3985 u14 14) u78 78),Z7827,(R u68 Z161 68)⟩,⟨Z1182,Z5088,Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R Z5847 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2878,Z7204,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z372 68),Z4410,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1476,(R (R Z5308 u87 87) u120 120),Z1476,Z1476⟩,⟨(R (R Z2346 u105 105) u125 125),Z6781,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨(R u64 Z3265 64),Z7337,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u15 Z706 15),(R (R (R Z4773 u14 14) u78 78) u87 87),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1760 u106 106),Z5480,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u64 Z2468 64),Z6936,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3568,Z7510,Z3568,Z3568⟩⟩,⟨⟨(R Z968 u87 87),(R (R Z4853 u14 14) u78 78),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1954,Z5731,Z1954,Z1954⟩,⟨Z2694,Z7053,Z2694,Z2694⟩,⟨Z3738,Z7694,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4017 u14 14) u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1302,(R Z5168 u120 120),Z1302,Z1302⟩,⟨Z2207,Z6061,Z2207,Z2207⟩,⟨(R u57 Z2952 57),Z7232,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4572 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1533,(R Z5353 u106 106),Z1533,Z1533⟩,⟨Z2377,Z6837,Z2377,Z2377⟩,⟨Z3325,Z7374,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4790 u14 14) u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1814,(R Z5550 u106 106),Z1814,Z1814⟩,⟨Z2498,Z6964,Z2498,Z2498⟩,⟨Z3595,Z7578,Z3595,Z3595⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4869 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1984,(R (R Z5770 u106 106) u120 120),Z1984,Z1984⟩,⟨(R u53 Z2727 53),Z7112,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3791,Z7733,Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3840,Z7763,(R u65 Z33 65)⟩,⟨Z1090,(R (R Z4889 u14 14) u78 78),Z1090,Z1090⟩,⟨Z2023,Z5804,Z2023,Z2023⟩,⟨(R u53 Z2759 53),Z7160,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4133,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1373,(R Z5221 u87 87),Z1373,Z1373⟩,⟨Z2267,Z6561,Z2267,Z2267⟩,⟨Z3072,Z7262,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z551 4),Z4698,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1586 96),Z5398,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2418,Z6901,Z2418,Z2418⟩,⟨Z3428,Z7432,Z3428,Z3428⟩⟩,⟨⟨Z882,(R (R Z4811 u14 14) u78 78),Z882,Z882⟩,⟨(R u68 Z1859 68),(R Z5676 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2607 u113 113) u122 122),Z7003,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,⟨Z3677,Z7639,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3879,Z7789,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1125,(R Z5059 u87 87),Z1125,Z1125⟩,⟨Z2058,Z5830,Z2058,Z2058⟩,⟨(R u53 Z2818 53),Z7186,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4245 u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1435,(R Z5282 u87 87),Z1435,Z1435⟩,⟨Z2310,Z6748,Z2310,Z2310⟩,⟨Z3204,Z7296,Z3204,Z3204⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4760 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5452,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2453 u79 79),Z6920,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3506,Z7477,Z3506,Z3506⟩⟩,⟨⟨Z916,(R (R Z4841 u14 14) u78 78),Z916,Z916⟩,⟨(R u117 Z1913 117),Z5707,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2666,Z7031,Z2666,Z2666⟩,⟨Z3721,Z7664,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z3992 u14 14) u78 78),Z7840,(R u68 Z166 68)⟩,⟨(R u96 Z1219 96),Z5114,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2149,Z5852,Z2149,Z2149⟩,⟨(R u57 Z2917 57),Z7215,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4481,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1497 u125 125),(R Z5312 u87 87),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2350,Z6790,Z2350,Z2350⟩,⟨(R u64 Z3270 64),Z7344,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u15 Z710 15),(R (R (R Z4777 u14 14) u78 78) u87 87),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1764 u106 106),Z5492,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2472,Z6941,Z2472,Z2472⟩,⟨Z3575,Z7523,Z3575,Z3575⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4857 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1964,(R Z5748 u120 120),Z1964,Z1964⟩,⟨Z2706,Z7072,Z2706,Z2706⟩,⟨Z3756,Z7701,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4029 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1313,Z5176,Z1313,Z1313⟩,⟨Z2220,Z6221,Z2220,Z2220⟩,⟨(R u57 Z2956 57),Z7238,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4606 u120 120),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1541 96),(R Z5359 u120 120),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6860,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3341,Z7385,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4794 u14 14) u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1818,(R Z5562 u120 120),Z1818,Z1818⟩,⟨(R Z2504 u128 128),Z6972,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3629,Z7586,Z3629,Z3629⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z4873 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1998,(R (R Z5779 u106 106) u120 120),Z1998,Z1998⟩,⟨(R u53 Z2732 53),Z7119,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3797,Z7737,Z3797,Z3797⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28813 ok28813)
