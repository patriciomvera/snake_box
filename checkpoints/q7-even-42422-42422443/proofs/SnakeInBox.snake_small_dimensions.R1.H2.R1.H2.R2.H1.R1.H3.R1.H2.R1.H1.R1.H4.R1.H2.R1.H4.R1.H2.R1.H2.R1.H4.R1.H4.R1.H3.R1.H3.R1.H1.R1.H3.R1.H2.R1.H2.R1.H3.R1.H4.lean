import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s42407 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1040507) (lf 8191291214212866113584) (lf 90117)) (node (lf 8412526040113757855876) (lf 810742494416699397) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 516155) (lf 9150512897748741242926) (lf 516155) (lf 516155)) (node (lf 122610379350219) (lf 7010591488410552565774) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 1006739467) (lf 3277077) (lf 8191345268403510935620) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 1135019265209892940) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893165251) (lf 9150512914241415659596) (lf 13893165251) (lf 13893165251)) (node (lf 14564335777) (lf 8117414150532183326740) (lf 14564335777) (lf 14564335777))) (node (node (lf 3422773267) (lf 3293511) (lf 3422773267) (lf 3422773267)) (node (lf 7583703057) (lf 131953073193006) (lf 7583703057) (lf 7583703057)) (node (lf 8707800064226900869260) (lf 999877189246369806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958125) (lf 6493974574551758274586) (lf 1958125) (lf 1958125))) (node (node (lf 119859250946194) (lf 3375481) (lf 119859250946194) (lf 119859250946194)) (node (lf 12013854871) (lf 136355548954736) (lf 12013854871) (lf 12013854871)) (node (lf 6107586579) (lf 7231916387398939181068) (lf 6107586579) (lf 6107586579)) (node (lf 16175145169) (lf 8191210140623480274976) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 1597575) (lf 16980549821) (lf 7969849224932702535736) (lf 1597575)) (node (lf 3825541159) (lf 1080958476085460999) (lf 3825541159) (lf 3825541159)) (node (lf 4228358177) (lf 9298140893534214635566) (lf 4228358177) (lf 4228358177)) (node (lf 68725718605909) (lf 8191246159524894654478) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 81000834017446539126980612) (lf 3162407) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 125353251864660) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399367) (lf 963883575726997582) (lf 14027399367) (lf 14027399367)) (node (lf 128108474179749) (lf 7674539171474529533974) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 99516071190675) (lf 3375445) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959840787) (lf 113262180548666) (lf 3959840787) (lf 3959840787)) (node (lf 114912858300615) (lf 855780694478536752) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315693613) (lf 7969786158045244817434) (lf 7315693613) (lf 7315693613))) (node (node (lf 6375563287) (lf 3359103) (lf 6375563287) (lf 6375563287)) (node (lf 12416622745) (lf 7600896322462261133356) (lf 12416622745) (lf 12416622745)) (node (lf 102762974726246480931749908) (lf 8191291194421656813580) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007251) (lf 6936768495413189017636) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1613957) (lf 17114833145) (lf 7969849227131725791292) (lf 1613957)) (node (lf 15637815465) (lf 1116988374025961518) (lf 15637815465) (lf 15637815465)) (node (lf 13624713411) (lf 9371873829932193398836) (lf 13624713411) (lf 13624713411)) (node (lf 8523604059) (lf 7010456383720266088468) (lf 8523604059) (lf 8523604059))) (node (node (lf 927820697673220230) (lf 3277107) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 91277957943850287122137102) (lf 1117012562409111559) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980291) (lf 9372081009808703979598) (lf 13758980291) (lf 13758980291)) (node (lf 15973531814) (lf 8191102048734865047574) (lf 15973531814) (lf 15973531814))) (node (node (lf 1677910037) (lf 3490139) (lf 1677910037) (lf 1677910037)) (node (lf 29140480991253) (lf 138552156323916) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125297806) (lf 5534689831825006821388) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211023) (lf 8191291202118238208026) (lf 7584211023) (lf 7584211023))) (node (node (lf 2617548835) (lf 12483338298) (lf 2617548835) (lf 2617548835)) (node (lf 105016045559963) (lf 981879282807242796) (lf 105016045559963) (lf 105016045559963)) (node (lf 122609976631447) (lf 7969669057857863204878) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852433461) (lf 8191147093527231856678) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1106053) (lf 3178761) (lf 8560280145480326545468) (lf 1106053)) (node (lf 11611234443) (lf 963872583764852794) (lf 11611234443) (lf 11611234443)) (node (lf 125907840311491) (lf 7896134307331279798330) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967087321) (lf 6936768486617095995412) (lf 14967087321) (lf 14967087321))) (node (node (lf 10805715087) (lf 3350935) (lf 10805715087) (lf 10805715087)) (node (lf 131404458745999) (lf 11543412780) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132458639373) (lf 8855419057754612645974) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789388457) (lf 7231979443291280621590) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14563877013) (lf 3359083) (lf 14563877013) (lf 14563877013)) (node (lf 134702591025301) (lf 17046683732) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027448521) (lf 5903651734897633214476) (lf 14027448521) (lf 14027448521)) (node (lf 62129856913457) (lf 7231952427191074488352) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88253503491431971867082756) (lf 15301910628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570860077) (lf 9371756733043346669614) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711885015) (lf 7305631307199385174030) (lf 16711885015) (lf 16711885015)) (node (lf 13872496543863466164312) (lf 7231970450385677025328) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 548871) (lf 2089211) (lf 8560262124484747264048) (lf 548871)) (node (lf 1324083581899038726) (lf 837764097616855084) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1040447) (lf 1026916379263664174) (lf 1040447) (lf 1040447)) (node (lf 121510733373595) (lf 7010609502809062080526) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 10403029131) (lf 3211543) (lf 8191345269503022563398) (lf 10403029131)) (node (lf 103915728511147) (lf 963883578881130574) (lf 103915728511147) (lf 103915728511147)) (node (lf 1646665) (lf 1117004865827668044) (lf 1646665) (lf 1646665)) (node (lf 827491) (lf 8191210134026410508308) (lf 827491) (lf 827491))) (node (node (lf 14161191059) (lf 3490125) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849709) (lf 102266661453876) (lf 132503030849709) (lf 132503030849709)) (node (lf 1695823) (lf 1130491477735243802) (lf 1695823) (lf 1695823)) (node (lf 1958059) (lf 7674566195271317061658) (lf 1958059) (lf 1958059))) (node (node (lf 2214813719) (lf 3473785) (lf 2214813719) (lf 2214813719)) (node (lf 101167016493206) (lf 139654620758136) (lf 101167016493206) (lf 101167016493206)) (node (lf 14698569923) (lf 7010591487311040937996) (lf 14698569923) (lf 14698569923)) (node (lf 974965) (lf 8117450185926272122912) (lf 974965) (lf 974965)))) (node (node (node (lf 1335443) (lf 9335178535360133824700) (lf 7969876246530466807864) (lf 1335443)) (node (lf 7046766629) (lf 1144008872412823596) (lf 7046766629) (lf 7046766629)) (node (lf 4094107697) (lf 9371972905825460846638) (lf 4094107697) (lf 4094107697)) (node (lf 1567320846287667276) (lf 8191345238716696985614) (lf 1567320846287667276) (lf 1567320846287667276))) (node (node (lf 774698310208405636) (lf 3375405) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 136348368306260) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564270277) (lf 8043744299713359953998) (lf 14564270277) (lf 14564270277)) (node (lf 1099008067021611204) (lf 8559982887014198624278) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 98966046916740) (lf 3490133) (lf 98966046916740) (lf 98966046916740)) (node (lf 12148170915) (lf 125356808634426) (lf 12148170915) (lf 12148170915)) (node (lf 122609573945487) (lf 999895880944042032) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175177957) (lf 7010591495007622332442) (lf 16175177957) (lf 16175177957))) (node (node (lf 4228046863) (lf 3473791) (lf 4228046863) (lf 4228046863)) (node (lf 1116994424494424216) (lf 8412553061706957799468) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 52232775720983) (lf 5682263785514463297550) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 8117360116132747804708) (lf 1728691) (lf 1728691)))) (node (node (node (lf 319495) (lf 16980582641) (lf 7969876248729490063420) (lf 319495)) (node (lf 3020251171) (lf 918833288956182580) (lf 3020251171) (lf 3020251171)) (node (lf 14161633475) (lf 8412679166894570913844) (lf 14161633475) (lf 14161633475)) (node (lf 8523604047) (lf 6936696429023057936404) (lf 8523604047) (lf 8523604047))) (node (node (lf 1187857) (lf 3424565) (lf 1187857) (lf 1187857)) (node (lf 105015240155303) (lf 1135026961925505114) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698537163) (lf 1144031961552699476) (lf 14698537163) (lf 14698537163)) (node (lf 66527500738601) (lf 8117360108436166410262) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214797333) (lf 3277149) (lf 2214797333) (lf 2214797333)) (node (lf 33538661720085) (lf 119860592590926) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843434573) (lf 5682272791614206427148) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449731119) (lf 6789140497428692369440) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422904355) (lf 13825515598) (lf 3422904355) (lf 3422904355)) (node (lf 105015911211163) (lf 9298122878036193493036) (lf 105015911211163) (lf 105015911211163)) (node (lf 999917878962176150) (lf 5903651735997144842254) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16980549861) (lf 8191210143922015158310) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1646727) (lf 3293449) (lf 8191291221909447508030) (lf 1646727)) (node (lf 12550758563) (lf 1116994971095728186) (lf 12550758563) (lf 12550758563)) (node (lf 1026930679425286276) (lf 963872580610719802) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1827033) (lf 7969786154746709934100) (lf 1827033) (lf 1827033))) (node (node (lf 11879456909) (lf 3473729) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651726) (lf 131952938975276) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939107644646129676) (lf 9298185951520720978006) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893027) (lf 8191210135125922136086) (lf 893027) (lf 893027))) (node (node (lf 7969822190145161576596) (lf 3285391) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9002857885867424759972) (lf 136353804124246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948557) (lf 7010483400919983849484) (lf 16174948557) (lf 16174948557)) (node (lf 13577312605488510795824) (lf 8117396142730743578656) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 95119098552483) (lf 16107233392) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570810925) (lf 7896044228741662457902) (lf 68723570810925) (lf 68723570810925)) (node (lf 16711884953) (lf 8191075022739054264334) (lf 16711884953) (lf 16711884953)) (node (lf 13872496542763149099064) (lf 8117414165925346115632) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 548883) (lf 14020088513050675347548) (lf 7231970454783723536440) (lf 548883)) (node (lf 1384615) (lf 94566926155820) (lf 1384615) (lf 1384615)) (node (lf 8523341871) (lf 8043744282121173909550) (lf 8523341871) (lf 8523341871)) (node (lf 120410684874907) (lf 7674701296663068655630) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 11476787339) (lf 3359007) (lf 8191345275000580702288) (lf 11476787339)) (node (lf 103915728511141) (lf 1026933973664432206) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028807) (lf 9150548943038434689100) (lf 7047028807) (lf 7047028807)) (node (lf 57731139018789) (lf 8191291198819703324692) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 12013756563) (lf 3457359) (lf 12013756563) (lf 12013756563)) (node (lf 1080961229026328744) (lf 117659824472116) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 44535523106831) (lf 792721501991600160) (lf 44535523106831) (lf 44535523106831)) (node (lf 1126030764565676202) (lf 8560009910810986151962) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 2214780943) (lf 3219847) (lf 2214780943) (lf 2214780943)) (node (lf 3825639465) (lf 783720898799976492) (lf 3825639465) (lf 3825639465)) (node (lf 48933972369429) (lf 8191183108030599725068) (lf 48933972369429) (lf 48933972369429)) (node (lf 974947) (lf 8191246169420499304480) (lf 974947) (lf 974947)))) (node (node (node (lf 1089541) (lf 14093884496544902529086) (lf 8191246182614638837816) (lf 1089541)) (node (lf 11342766245) (lf 837765197262700590) (lf 11342766245) (lf 11342766245)) (node (lf 1441185969646010416) (lf 9372062977818008420398) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 16980353229) (lf 5903633724897170210836) (lf 16980353229) (lf 16980353229))) (node (node (lf 918828891648401540) (lf 3522861) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1433647) (lf 1080981567239487574) (lf 1433647) (lf 1433647)) (node (lf 15638143177) (lf 9371909873022863589454) (lf 15638143177) (lf 15638143177)) (node (lf 1099008066820014244) (lf 7010483406417541988374) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 5838659603) (lf 3178841) (lf 5838659603) (lf 5838659603)) (node (lf 1466515) (lf 139650460008506) (lf 1466515) (lf 1466515)) (node (lf 122609439694991) (lf 1130525565012131902) (lf 122609439694991) (lf 122609439694991)) (node (lf 15906676941) (lf 7674692296060883664922) (lf 15906676941) (lf 15906676941))) (node (node (lf 10551816850932691550222) (lf 11543814188) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 33539064422427) (lf 9150503889449974857772) (lf 33539064422427) (lf 33539064422427)) (node (lf 103367511432038939215151126) (lf 8191020979543525720078) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131109) (lf 8117396144929766834212) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1368199) (lf 139654890193136) (lf 7969885255928744820796) (lf 1368199)) (node (lf 3959808043) (lf 981883683873701940) (lf 3959808043) (lf 3959808043)) (node (lf 55531042021443) (lf 8855464075059188760628) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967038159) (lf 8191075026037589147668) (lf 14967038159) (lf 14967038159))) (node (node (lf 5435957263) (lf 3277113) (lf 5435957263) (lf 5435957263)) (node (lf 131404458762415) (lf 1135032459349426276) (lf 131404458762415) (lf 131404458762415)) (node (lf 8043708269824413548682) (lf 1144034160575987796) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175145189) (lf 8117396137233185439766) (lf 16175145189) (lf 16175145189))) (node (node (lf 5972959257) (lf 3391845) (lf 5972959257) (lf 5972959257)) (node (lf 93091568025196665124454420) (lf 138552290541646) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12396716465226540220488) (lf 6789077436038792790028) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2089199) (lf 6936768493214165762080) (lf 2089199) (lf 2089199))) (node (node (lf 12013838499) (lf 1089620) (lf 12013838499) (lf 12013838499)) (node (lf 9224218816401005428890) (lf 9298140892434703007788) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777753) (lf 7010456380421731205134) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 7010591507102250238000) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1646725) (lf 3244301) (lf 8560289153779092930622) (lf 1646725)) (node (lf 26941055131685) (lf 963882479369502796) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834057990211) (lf 8412679170193105797178) (lf 47834057990211) (lf 47834057990211)) (node (lf 1826977) (lf 7010591491709087449108) (lf 1826977) (lf 1826977))) (node (node (lf 14027202705) (lf 3195205) (lf 14027202705) (lf 14027202705)) (node (lf 3288719405) (lf 98967723868206) (lf 3288719405) (lf 3288719405)) (node (lf 121510062301381) (lf 9372081014206750490710) (lf 121510062301381) (lf 121510062301381)) (node (lf 909411) (lf 8117459187627968741398) (lf 909411) (lf 909411))) (node (node (lf 3959644171) (lf 3457393) (lf 3959644171) (lf 3959644171)) (node (lf 9002857885867424645268) (lf 131956025983066) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16174948497) (lf 8191075021639542636556) (lf 16174948497) (lf 16174948497)) (node (lf 16175194321) (lf 7674692299359418548256) (lf 16175194321) (lf 16175194321))) (node (node (lf 125906229436579) (lf 16912523388) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100905971885) (lf 9371783754641110941742) (lf 139100905971885) (lf 139100905971885)) (node (lf 52232909840411) (lf 7674584203072756809742) (lf 52232909840411) (lf 52232909840411)) (node (lf 136905641238745) (lf 7969849220534656024624) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1204357) (lf 114852565098911132447113276) (lf 8560136028093227171896) (lf 1204357)) (node (lf 1433767) (lf 1026915279751708677) (lf 1433767) (lf 1433767)) (node (lf 17114325167) (lf 9298122879135705120814) (lf 17114325167) (lf 17114325167)) (node (lf 9224362949183415074970) (lf 7305793436785970806798) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 7453250302387237781643) (lf 3178789) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812916909) (lf 1144027563976278094) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973352521) (lf 9371972922318135263308) (lf 5973352521) (lf 5973352521)) (node (lf 130307766132933) (lf 6493947550754970746902) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 46732801122323) (lf 3244369) (lf 46732801122323) (lf 46732801122323)) (node (lf 1080961228892078224) (lf 136351522422836) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 100949364644900102929465414) (lf 936839988602601510) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194637) (lf 6789194537325686030362) (lf 7584194637) (lf 7584194637))) (node (node (lf 6375612431) (lf 3441021) (lf 6375612431) (lf 6375612431)) (node (lf 8120639529) (lf 9371729710346070769708) (lf 8120639529) (lf 8120639529)) (node (lf 51132995510293) (lf 7674701295563557027852) (lf 51132995510293) (lf 51132995510293)) (node (lf 811059) (lf 8191327234213792120864) (lf 811059) (lf 811059)))) (node (node (node (lf 565253) (lf 17114718431) (lf 8191345261806441168952) (lf 565253)) (node (lf 11879653541) (lf 963865986695086126) (lf 11879653541) (lf 11879653541)) (node (lf 1441184869865881632) (lf 7896044232040197341236) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 69825364451415) (lf 8117243013746342936596) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 81605370723237347941498886) (lf 3522863) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91276186993368266130636814) (lf 1026940570734198874) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6107553867) (lf 9371927887421373104206) (lf 6107553867) (lf 6107553867)) (node (lf 16040648871) (lf 8191075027137100775446) (lf 16040648871) (lf 16040648871))) (node (node (lf 14429659287) (lf 3359067) (lf 14429659287) (lf 14429659287)) (node (lf 31339638579237) (lf 119860458373196) (lf 31339638579237) (lf 31339638579237)) (node (lf 131406606491791) (lf 6936615359831718608908) (lf 131406606491791) (lf 131406606491791)) (node (lf 15906480301) (lf 7969849208440028119066) (lf 15906480301) (lf 15906480301))) (node (node (lf 1318945) (lf 12080021509) (lf 1318945) (lf 1318945)) (node (lf 94905178124558541550600218) (lf 8043708252224643252268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610110881991) (lf 6789077437138304417806) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566549) (lf 8117450188125295378468) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 335897) (lf 3416479) (lf 8117540273311982485564) (lf 335897)) (node (lf 90067113590792198824411146) (lf 918836587491065914) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 97926090784102505085681668) (lf 8043699252721969889338) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140202699612375) (lf 8117306064141126238228) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 3288604689) (lf 3440955) (lf 3288604689) (lf 3288604689)) (node (lf 105015105904783) (lf 98967589650476) (lf 105015105904783) (lf 105015105904783)) (node (lf 42336231399437) (lf 1135039055815114836) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016073) (lf 7674692293861860409366) (lf 16712016073) (lf 16712016073))) (node (node (lf 12416393367) (lf 3539301) (lf 12416393367) (lf 12416393367)) (node (lf 103916265447573) (lf 15301640276) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716465226540187664) (lf 7969669056758351577100) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17114718383) (lf 8117360113933724549152) (lf 17114718383) (lf 17114718383))) (node (node (lf 29140078338083) (lf 14362001415) (lf 29140078338083) (lf 29140078338083)) (node (lf 4094124077) (lf 9372026947921477763116) (lf 4094124077) (lf 4094124077)) (node (lf 12691760790363645214744) (lf 6493974567954688507918) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 66528440295513) (lf 8117396151526836600880) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1384601) (lf 3162383) (lf 8191291225207982391364) (lf 1384601)) (node (lf 26941055082509) (lf 1080976069681348684) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027664488512367419398) (lf 9298239979323086733370) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1810641) (lf 8191183112428646236180) (lf 1810641) (lf 1810641))) (node (node (lf 1812111379) (lf 3162439) (lf 1812111379) (lf 1812111379)) (node (lf 7583703087) (lf 11677630510) (lf 7583703087) (lf 7583703087)) (node (lf 121509793800333) (lf 9372063002007264231514) (lf 121509793800333) (lf 121509793800333)) (node (lf 811083) (lf 8117540252421261557782) (lf 811083) (lf 811083))) (node (node (lf 120409073868947) (lf 3391859) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819308711) (lf 131956697071716) (lf 12819308711) (lf 12819308711)) (node (lf 6107603027) (lf 7674593209172499939340) (lf 6107603027) (lf 6107603027)) (node (lf 132507057856689) (lf 8560136014899087638560) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6641602578041397330052) (lf 17046741118) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 138551150198956) (lf 9371864819434403758126) (lf 138551150198956) (lf 138551150198956)) (node (lf 104576584825608357357895706) (lf 7010555459613533536270) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16711884985) (lf 8117450194722365145136) (lf 16711884985) (lf 16711884985)))))) (node (node (node (node (node (lf 155653) (lf 1007707) (lf 8560226095687728234544) (lf 155653)) (node (lf 1368103) (lf 810742499852582956) (lf 1368103) (lf 1368103)) (node (lf 8523341883) (lf 9371873826633658515502) (lf 8523341883) (lf 8523341883)) (node (lf 122610379350171) (lf 7305739393590442262542) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1812045835) (lf 3293461) (lf 8117504250012521594950) (lf 1812045835)) (node (lf 90673421238059478307651596) (lf 1135019264605519879) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430036163) (lf 963882476215369804) (lf 14430036163) (lf 14430036163)) (node (lf 1777825) (lf 8191201126827155750932) (lf 1777825) (lf 1777825))) (node (node (lf 10134659219) (lf 3342663) (lf 10134659219) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 136351119769646) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8707854109071898132620) (lf 936830092997951508) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941707) (lf 6789122479731647971354) (lf 1941707) (lf 1941707))) (node (node (lf 119859250946186) (lf 3408249) (lf 119859250946186) (lf 119859250946186)) (node (lf 12819161239) (lf 138554572243056) (lf 12819161239) (lf 12819161239)) (node (lf 14698602707) (lf 7674638245168773726220) (lf 14698602707) (lf 14698602707)) (node (lf 16175145137) (lf 8560145022098342395936) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 1204363) (lf 16980484317) (lf 8117423177522647384120) (lf 1204363)) (node (lf 7046766631) (lf 1116987274514333740) (lf 7046766631) (lf 7046766631)) (node (lf 4228325425) (lf 9371927869829187059758) (lf 4228325425) (lf 4228325425)) (node (lf 68725718605901) (lf 8117504219226196017166) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 9887797121270329483268) (lf 3309863) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 130304812884109) (lf 131948912214021) (lf 130304812884109) (lf 130304812884109)) (node (lf 14564270279) (lf 981897974504915022) (lf 14564270279) (lf 14564270279)) (node (lf 134706081079461) (lf 7969687076654419230742) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 810731505810817156) (lf 3391829) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11289668610479358230546) (lf 12482936890) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 114912858300559) (lf 936845486160740400) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389501005) (lf 8117360110635189665818) (lf 8389501005) (lf 8389501005))) (node (node (lf 4228079631) (lf 3383707) (lf 4228079631) (lf 4228079631)) (node (lf 16711622837) (lf 837764094328520748) (lf 16711622837) (lf 16711622837)) (node (lf 102762974726248130400518164) (lf 8191327223218675843084) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007219) (lf 7231916400593078714404) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1105927) (lf 2089213) (lf 8117423179721670639676) (lf 1105927)) (node (lf 15637881001) (lf 1135002772535476270) (lf 15637881001) (lf 15637881001)) (node (lf 14161584323) (lf 1026919677798547508) (lf 14161584323) (lf 14161584323)) (node (lf 69825364418639) (lf 8191048004439824875540) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 7600842263877932630150) (lf 3309875) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91277957943849737030778894) (lf 1135026961187028997) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698520779) (lf 981902372551442516) (lf 14698520779) (lf 14698520779)) (node (lf 1908841) (lf 6936768487716607623190) (lf 1908841) (lf 1908841))) (node (node (lf 2214797335) (lf 3539291) (lf 2214797335) (lf 2214797335)) (node (lf 33538930286629) (lf 139651667968076) (lf 33538930286629) (lf 33538930286629)) (node (lf 8781650092566125265038) (lf 7231790286609372577804) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584210991) (lf 8191327230915257237530) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885984291) (lf 12483354682) (lf 2885984291) (lf 2885984291)) (node (lf 103916399648923) (lf 1135001672419541036) (lf 103916399648923) (lf 103916399648923)) (node (lf 118211661586583) (lf 8117243010447808053262) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980582645) (lf 8191183122324250886182) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1187975) (lf 3211529) (lf 8191237178713918963774) (lf 1187975)) (node (lf 11745452195) (lf 963872580610506759) (lf 11745452195) (lf 11745452195)) (node (lf 125907840344261) (lf 8043708259921224646714) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827037) (lf 7010555462912068419604) (lf 1827037) (lf 1827037))) (node (node (lf 11879456911) (lf 3375425) (lf 11879456911) (lf 11879456911)) (node (lf 7010555477762724118670) (lf 117659287601196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551661581) (lf 9298140915524447191126) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899561) (lf 7674701301061115166742) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12416458905) (lf 3391851) (lf 12416458905) (lf 12416458905)) (node (lf 134702859460757) (lf 119861129461846) (lf 134702859460757) (lf 134702859460757)) (node (lf 16174948559) (lf 8191048000041778364428) (lf 16174948559) (lf 16174948559)) (node (lf 62129454063665) (lf 7305739403486046912544) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88255274378863047984037892) (lf 16107044869) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094074925) (lf 7527109347266800336942) (lf 4094074925) (lf 4094074925)) (node (lf 14564384921) (lf 7674566188674247294990) (lf 14564384921) (lf 14564384921)) (node (lf 13872496543863466164280) (lf 7305757426680649449520) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 155659) (lf 2056411) (lf 8191345257408394657840) (lf 155659)) (node (lf 11342766243) (lf 918828890909671468) (lf 11342766243) (lf 11342766243)) (node (lf 4228341807) (lf 1080959575597416494) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066955) (lf 7674692289463813898254) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 11476770955) (lf 3227927) (lf 8117540284307098763344) (lf 11476770955)) (node (lf 103915460059301) (lf 981897974504865797) (lf 103915460059301) (lf 103915460059301)) (node (lf 4899528773) (lf 1135019264605585484) (lf 4899528773) (lf 4899528773)) (node (lf 811075) (lf 7674728321559367811092) (lf 811075) (lf 811075))) (node (node (lf 10403111059) (lf 3359055) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833321) (lf 112162266251316) (lf 132503030833321) (lf 132503030833321)) (node (lf 44535523139655) (lf 792718203456716826) (lf 44535523139655) (lf 44535523139655)) (node (lf 2056395) (lf 7969714100451206758426) (lf 2056395) (lf 2056395))) (node (node (lf 2214813711) (lf 3506553) (lf 2214813711) (lf 2214813711)) (node (lf 104465954029718) (lf 139654889193596) (lf 104465954029718) (lf 104465954029718)) (node (lf 14698569875) (lf 7231952416195958210572) (lf 14698569875) (lf 14698569875)) (node (lf 958563) (lf 8191237162221244547104) (lf 958563) (lf 958563)))) (node (node (node (lf 1597587) (lf 2089087) (lf 8117450199120411656248) (lf 1597587)) (node (lf 3825606697) (lf 810743599364210734) (lf 3825606697) (lf 3825606697)) (node (lf 4094107681) (lf 9298239972726016966702) (lf 4094107681) (lf 4094107681)) (node (lf 14832853197) (lf 8560280120191559106574) (lf 14832853197) (lf 14832853197))) (node (node (lf 918813498284261508) (lf 3391789) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488486540) (lf 138547391594580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012101) (lf 8855401038958056620110) (lf 15638012101) (lf 15638012101)) (node (lf 1099008067021611172) (lf 6493974572352735019030) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 98966248267908) (lf 3359063) (lf 98966248267908) (lf 98966248267908)) (node (lf 12148170899) (lf 131953878499386) (lf 12148170899) (lf 12148170899)) (node (lf 131405666967695) (lf 1130531061630828592) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177933) (lf 8117396139432208695322) (lf 16175177933) (lf 16175177933))) (node (node (lf 6375530511) (lf 3506559) (lf 6375530511) (lf 6375530511)) (node (lf 1531963) (lf 9297996777246626889772) (lf 1531963) (lf 1531963)) (node (lf 48934106488855) (lf 5903624714399380570126) (lf 48934106488855) (lf 48934106488855)) (node (lf 137455329755314) (lf 8191147092427720228900) (lf 137455329755314) (lf 137455329755314)))) (node (node (node (lf 581639) (lf 2072825) (lf 8117450201319434911804) (lf 581639)) (node (lf 3959791659) (lf 927840488210939956) (lf 3959791659) (lf 3959791659)) (node (lf 1613893) (lf 9150548929844295155764) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 7231844334202947633172) (lf 14967070935) (lf 14967070935))) (node (node (lf 1140973581) (lf 3473717) (lf 1140973581) (lf 1140973581)) (node (lf 97318524477583) (lf 1080989263820882020) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893197963) (lf 1080983764853276756) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642313) (lf 8191147084731138834454) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3825410069) (lf 3318163) (lf 3825410069) (lf 3825410069)) (node (lf 64324987297813) (lf 125358150811726) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843434513) (lf 5903633720499123699724) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974511) (lf 6936714450018637217824) (lf 1974511) (lf 1974511))) (node (node (lf 87650737709102135901454371) (lf 13825064967) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 9224227824150620029098) (lf 9371909854331165917228) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 972895731106496662) (lf 6493947546356924235790) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980549813) (lf 8191246172719034187814) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1187973) (lf 3326217) (lf 8117540274411494113342) (lf 1187973)) (node (lf 12550758539) (lf 1135009369605242938) (lf 12550758539) (lf 12550758539)) (node (lf 1026932878448541828) (lf 1080966172667183162) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 14967054497) (lf 8117360107336654782484) (lf 14967054497) (lf 14967054497))) (node (node (lf 14026940557) (lf 3522881) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715618958) (lf 136350985551916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082885) (lf 9371972927815693402198) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007725) (lf 8560145016600784257046) (lf 1007725) (lf 1007725))) (node (node (lf 1269787) (lf 3375473) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424759956) (lf 138552827412566) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027432081) (lf 7231844329804901122060) (lf 14027432081) (lf 14027432081)) (node (lf 13577312605488242360368) (lf 8191183119025716002848) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 99517145063587) (lf 16644087928) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399665325) (lf 8043618181331607306286) (lf 103916399665325) (lf 103916399665325)) (node (lf 1117012018962432152) (lf 8560009904213916385294) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712114409) (lf 8191201142220318539824) (lf 16712114409) (lf 16712114409))))) (node (node (node (node (lf 548899) (lf 14020088513050675347516) (lf 7674692312553558081592) (lf 548899)) (node (lf 11745419427) (lf 94563637493767) (lf 11745419427) (lf 11745419427)) (node (lf 12819325103) (lf 8412679163596036030510) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675210) (lf 8117423154432903200782) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 13624270987) (lf 3490079) (lf 8560289163674697580624) (lf 13624270987)) (node (lf 97318390243469) (lf 1080977169192976462) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416069) (lf 9298122895628379537484) (lf 5436416069) (lf 5436416069)) (node (lf 107598678076773038304280644) (lf 8191327227616722354196) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 14161240211) (lf 3490127) (lf 14161240211) (lf 14161240211)) (node (lf 8855234388183685070992) (lf 119858847760436) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232238784527) (lf 1130507970812559392) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941613) (lf 8191093043734633545754) (lf 1941613) (lf 1941613))) (node (node (lf 4228128791) (lf 3375485) (lf 4228128791) (lf 4228128791)) (node (lf 3825639449) (lf 7895990184446622285868) (lf 3825639449) (lf 3825639449)) (node (lf 51133264076869) (lf 7010609501709550452748) (lf 51133264076869) (lf 51133264076869)) (node (lf 974931) (lf 8117504229121800667168) (lf 974931) (lf 974931)))) (node (node (node (lf 106501) (lf 14093884496544902398014) (lf 8117504242315940200504) (lf 106501)) (node (lf 11879653543) (lf 918829990421299246) (lf 11879653543) (lf 11879653543)) (node (lf 1441185969646010400) (lf 9372080992216517935150) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 138553297944780) (lf 6789077440436839301140) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 1171471) (lf 3359023) (lf 1171471) (lf 1171471)) (node (lf 26941189349391) (lf 1117010364258517078) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663051) (lf 8855419053356566134862) (lf 1663051) (lf 1663051)) (node (lf 16040927431) (lf 7674566193072293806102) (lf 16040927431) (lf 16040927431))) (node (node (lf 10256777027746147745798) (lf 3211609) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12550824099) (lf 113263388508236) (lf 12550824099) (lf 12550824099)) (node (lf 131406606491847) (lf 999917871176597592) (lf 131406606491847) (lf 131406606491847)) (node (lf 15906676909) (lf 7969840201240773361690) (lf 15906676909) (lf 15906676909))) (node (node (lf 10551960982613844508694) (lf 11543830572) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 32439015923739) (lf 9298077842039919706156) (lf 32439015923739) (lf 32439015923739)) (node (lf 103367511432038389123694614) (lf 5682272792713718054926) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131093) (lf 8117414159328276348964) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1630343) (lf 3162371) (lf 8191246184813662093372) (lf 1630343)) (node (lf 3154468875) (lf 1026919680013271092) (lf 3154468875) (lf 3154468875)) (node (lf 55530505183301) (lf 9298276004821570879540) (lf 55530505183301) (lf 55530505183301)) (node (lf 17114587351) (lf 6493992585651732906004) (lf 17114587351) (lf 17114587351))) (node (node (lf 2214731789) (lf 3309881) (lf 2214731789) (lf 2214731789)) (node (lf 131403519221903) (lf 1135039056419192944) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 1080989262411497556) (lf 1679437) (lf 1679437)) (node (lf 16712016101) (lf 8191183113528157863958) (lf 16712016101) (lf 16712016101))) (node (node (lf 5973155865) (lf 3424613) (lf 5973155865) (lf 5973155865)) (node (lf 101716973740197) (lf 139651802185806) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396576851988690042896) (lf 7010438364923710062604) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1958095) (lf 7010555469509138186272) (lf 1958095) (lf 1958095))) (node (node (lf 11476983971) (lf 688135) (lf 11476983971) (lf 11476983971)) (node (lf 9224227823600260169882) (lf 9371927868729675431980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526426882133) (lf 7969687072256372719630) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 7231952435987167510576) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1253521) (lf 3260685) (lf 7674737355146901635140) (lf 1253521)) (node (lf 33538124898341) (lf 981896877879017548) (lf 33538124898341) (lf 33538124898341)) (node (lf 98530627489893313900199942) (lf 9298122885732774887482) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 14832836817) (lf 7231952420594004721684) (lf 14832836817) (lf 14832836817))) (node (node (lf 7674638256168252850316) (lf 3227973) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 62125695688749) (lf 102266258800686) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306155323589) (lf 9371972930014716657754) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007727) (lf 8191246163922941165590) (lf 1007727) (lf 1007727))) (node (node (lf 6107127819) (lf 3482023) (lf 6107127819) (lf 6107127819)) (node (lf 12819308723) (lf 136354072559706) (lf 12819308723) (lf 12819308723)) (node (lf 8855378520966094717072) (lf 6493992581253686394892) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194289) (lf 7969840204539308245024) (lf 16175194289) (lf 16175194289))) (node (node (lf 99517413531813) (lf 16912449543) (lf 99517413531813) (lf 99517413531813)) (node (lf 103916332548268) (lf 918829987132964910) (lf 103916332548268) (lf 103916332548268)) (node (lf 50033349713947) (lf 6936723447322287325198) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641107641) (lf 8117423173124600873008) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 1597573) (lf 14020088509751603462204) (lf 7231979461982978293816) (lf 1597573)) (node (lf 1384489) (lf 1026915281966759980) (lf 1384489) (lf 1384489)) (node (lf 139650796044462) (lf 9371909855430677545006) (lf 139650796044462) (lf 139650796044462)) (node (lf 9224371956382669815962) (lf 7674728318260832927758) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1155085) (lf 3195173) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 1144027563506122759) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047094345) (lf 9298239989218691383372) (lf 7047094345) (lf 7047094345)) (node (lf 130307766132901) (lf 6789095455934860443670) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10182836929063844724740) (lf 3260753) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1466419) (lf 138550545711156) (lf 1466419) (lf 1466419)) (node (lf 100949364581849158054887438) (lf 846773493613166640) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584194605) (lf 6936768489915630878746) (lf 7584194605) (lf 7584194605))) (node (node (lf 6375858209) (lf 3473789) (lf 6375858209) (lf 6375858209)) (node (lf 8120639513) (lf 6862999537914772619308) (lf 8120639513) (lf 8120639513)) (node (lf 102762974726248130400632900) (lf 8191210129628363997196) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 679987) (lf 8191345248612301635616) (lf 679987) (lf 679987)))) (node (node (node (lf 1155205) (lf 17114718399) (lf 8560280143281303289912) (lf 1155205)) (node (lf 12416524453) (lf 981880385204600878) (lf 12416524453) (lf 12416524453)) (node (lf 1597507) (lf 8043618184630142189620) (lf 1597507) (lf 1597507)) (node (lf 6376087639) (lf 8191029990041315360788) (lf 6376087639) (lf 6376087639))) (node (node (lf 113811198713999) (lf 3309873) (lf 113811198713999) (lf 113811198713999)) (node (lf 91277957943850287122169894) (lf 1080983766262743130) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107521091) (lf 9371972923417646891086) (lf 6107521091) (lf 6107521091)) (node (lf 15973810374) (lf 8560009908611962896406) (lf 15973810374) (lf 15973810374))) (node (node (lf 14429642899) (lf 3391835) (lf 14429642899) (lf 14429642899)) (node (lf 31339638579221) (lf 125358016593996) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092566125297862) (lf 7010402336126691033100) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007367613317292) (lf 8117423161029972967450) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 270361) (lf 12080685108) (lf 270361) (lf 270361)) (node (lf 94905178124557991190806554) (lf 9150512896649229615148) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610110881943) (lf 6936651389728249266190) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566517) (lf 8191291207615796346916) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 598041) (lf 3514795) (lf 8191327249606954909756) (lf 598041)) (node (lf 11745468587) (lf 927843786745823290) (lf 11745468587) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 8412634134196832010298) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202699612367) (lf 8191093040436098662420) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 5436088337) (lf 3473723) (lf 5436088337) (lf 5436088337)) (node (lf 105015105872015) (lf 102266124582956) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132727140421) (lf 1135043453861691476) (lf 51132727140421) (lf 51132727140421)) (node (lf 16712016041) (lf 7969840199041750106134) (lf 16712016041) (lf 16712016041))) (node (node (lf 14563877015) (lf 3211625) (lf 14563877015) (lf 14563877015)) (node (lf 134702859493557) (lf 16107044948) (lf 134702859493557) (lf 134702859493557)) (node (lf 12396716465226405969936) (lf 8117243009348296425484) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16040714415) (lf 8191147090228696973344) (lf 16040714415) (lf 16040714415))) (node (node (lf 55528357437477) (lf 14362402902) (lf 55528357437477) (lf 55528357437477)) (node (lf 8389107771) (lf 9298276000423524368428) (lf 8389107771) (lf 8389107771)) (node (lf 103972048106303450790821912) (lf 6789122473134578204686) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 66528440295481) (lf 8191183127821809025072) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1646745) (lf 3178773) (lf 8560226106682844512324) (lf 1646745)) (node (lf 33538393350157) (lf 1080976068271767559) (lf 33538393350157) (lf 33538393350157)) (node (lf 118211393167559) (lf 9298276008120105762874) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832771233) (lf 7010609506107596963860) (lf 14832771233) (lf 14832771233))) (node (node (lf 3422724115) (lf 3211591) (lf 3422724115) (lf 3422724115)) (node (lf 3288702993) (lf 117659421818926) (lf 3288702993) (lf 3288702993)) (node (lf 130305886822541) (lf 9298276031209849946212) (lf 130305886822541) (lf 130305886822541)) (node (lf 811051) (lf 8191327228716233981974) (lf 811051) (lf 811051))) (node (node (lf 120409073868939) (lf 3424627) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819308695) (lf 136354743648356) (lf 12819308695) (lf 12819308695)) (node (lf 5704933443) (lf 8117315066942334484492) (lf 5704933443) (lf 5704933443)) (node (lf 16175177937) (lf 7674701306558673305632) (lf 16175177937) (lf 16175177937))) (node (node (lf 8412490009117514285188) (lf 17046683655) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 138551150149804) (lf 927837186387722286) (lf 138551150149804) (lf 138551150149804)) (node (lf 104576584816600607743361050) (lf 7674638246268285353998) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136904835801273) (lf 8191237171017337569328) (lf 136904835801273) (lf 136904835801273)))))) (node (node (node (node (node (lf 548869) (lf 1007675) (lf 8117540266714912718896) (lf 548869)) (node (lf 10846892702916925472774) (lf 810742494416699399) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 516143) (lf 963865983540953134) (lf 516143) (lf 516143)) (node (lf 121510733439179) (lf 7674674275065304383502) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 1812062219) (lf 3326229) (lf 8117540278809540624454) (lf 1812062219)) (node (lf 90673421238057828838834188) (lf 1135019265344110668) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430101703) (lf 1026932871938080844) (lf 14430101703) (lf 14430101703)) (node (lf 1712289) (lf 8560136008302017871892) (lf 1712289) (lf 1712289))) (node (node (lf 10403094675) (lf 3391821) (lf 10403094675) (lf 10403094675)) (node (lf 97318524526761) (lf 138550143057966) (lf 97318524526761) (lf 97318524526761)) (node (lf 8707854107422429315212) (lf 1130507970141470742) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941675) (lf 6936696432321592819738) (lf 1941675) (lf 1941675))) (node (node (lf 981886983751221386) (lf 3424633) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 104465954128038) (lf 139654083887216) (lf 104465954128038) (lf 104465954128038)) (node (lf 14430134467) (lf 8117360102938608271372) (lf 14430134467) (lf 14430134467)) (node (lf 16174948529) (lf 7674728328156437577760) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 1335435) (lf 16980484285) (lf 8191210153817619808312) (lf 1335435)) (node (lf 3288670245) (lf 1135001673023848492) (lf 3288670245) (lf 3288670245)) (node (lf 4228325409) (lf 8855464071760653877294) (lf 4228325409) (lf 4228325409)) (node (lf 68725718556749) (lf 8191291195521168441358) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 112711552835723) (lf 3326247) (lf 112711552835723) (lf 112711552835723)) (node (lf 6936768500368374268044) (lf 131950321729620) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012103) (lf 1135020364117213262) (lf 15638012103) (lf 15638012103)) (node (lf 130307497435301) (lf 8117261029244364079126) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 83572884127876) (lf 3424597) (lf 83572884127876) (lf 83572884127876)) (node (lf 1482931) (lf 117660227125306) (lf 1482931) (lf 1482931)) (node (lf 122609573945543) (lf 936845487771353136) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389500973) (lf 8191147086930162090010) (lf 8389500973) (lf 8389500973))) (node (node (lf 6375563279) (lf 3408255) (lf 6375563279) (lf 6375563279)) (node (lf 16711622825) (lf 7896044227642150830124) (lf 16711622825) (lf 16711622825)) (node (lf 1761367) (lf 8191345237617185357836) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 7674638258362913259556) (lf 2056403) (lf 2056403)))) (node (node (node (lf 122887) (lf 2089209) (lf 8191210156016643063868) (lf 122887)) (node (lf 1400875) (lf 1135002771930857479) (lf 1400875) (lf 1400875)) (node (lf 13624729795) (lf 1080962874132299828) (lf 13624729795) (lf 13624729795)) (node (lf 6376054863) (lf 6051252713483388846100) (lf 6376054863) (lf 6376054863))) (node (node (lf 927837190414786694) (lf 3375413) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 105015240155307) (lf 1135026961791287386) (lf 105015240155307) (lf 105015240155307)) (node (lf 13758980235) (lf 1080981565829988436) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642341) (lf 7010555464011580047382) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3825410071) (lf 3195229) (lf 3825410071) (lf 3825410071)) (node (lf 33538930286613) (lf 13825114190) (lf 33538930286613) (lf 33538930286613)) (node (lf 8781650092016033906830) (lf 7674512144379207122956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735119) (lf 8191345245313766752282) (lf 8523735119) (lf 8523735119))) (node (node (lf 3422855203) (lf 13691297868) (lf 3422855203) (lf 3422855203)) (node (lf 103916399583387) (lf 8043744281021662281772) (lf 103916399583387) (lf 103916399583387)) (node (lf 122609976533143) (lf 8191029986742780477454) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114405) (lf 8117414160427787976742) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1253511) (lf 3227913) (lf 8191246185913173721150) (lf 1253511)) (node (lf 12550791339) (lf 1026922978548154426) (lf 12550791339) (lf 12550791339)) (node (lf 918844288368394372) (lf 8412643141396086767674) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 14967087265) (lf 7231916391796985692180) (lf 14967087265) (lf 14967087265))) (node (node (lf 14026940559) (lf 3408193) (lf 14026940559) (lf 14026940559)) (node (lf 8781505959783715651750) (lf 119858310889516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947140) (lf 9371927891819419615318) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052578913616040) (lf 7969849206241004863510) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14563942553) (lf 3457387) (lf 14563942553) (lf 14563942553)) (node (lf 134702322458773) (lf 125358687682646) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027448465) (lf 6789122472035066576908) (lf 14027448465) (lf 14027448465)) (node (lf 13577312605488510992464) (lf 7674674284960909033504) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88255274414891845003001860) (lf 16107217008) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389107765) (lf 7600896323561772761134) (lf 8389107765) (lf 8389107765)) (node (lf 136903762043081) (lf 7969714093854136991758) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872496543863466033208) (lf 7674692308155511570480) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 286731) (lf 2056379) (lf 8560280138883256778800) (lf 286731)) (node (lf 11745435815) (lf 918828887084204039) (lf 11745435815) (lf 11745435815)) (node (lf 69823216705583) (lf 1116988373153251374) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245066907) (lf 8117414147233648443406) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 13624254603) (lf 3277079) (lf 8191327260602071187536) (lf 13624254603)) (node (lf 95119232770189) (lf 981897977390645326) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416071) (lf 1144026463994544204) (lf 5436416071) (lf 5436416071)) (node (lf 811043) (lf 8191237155624174780436) (lf 811043) (lf 811043))) (node (node (lf 12013723795) (lf 3408207) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833297) (lf 113261777895476) (lf 132503030833297) (lf 132503030833297)) (node (lf 44535523139599) (lf 1130507970409906202) (lf 44535523139599) (lf 44535523139599)) (node (lf 2056363) (lf 8117288053041151606810) (lf 2056363) (lf 2056363))) (node (node (lf 4228128795) (lf 3539321) (lf 4228128795) (lf 4228128795)) (node (lf 104465551376534) (lf 6641611587432091074604) (lf 104465551376534) (lf 104465551376534)) (node (lf 981902380672499858) (lf 7674674273965792755724) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 958547) (lf 8560172043696106668064) (lf 958547) (lf 958547)))) (node (node (node (lf 1597603) (lf 69826975227999) (lf 8191237175415384080440) (lf 1597603)) (node (lf 7046832169) (lf 837765197128482862) (lf 7046832169) (lf 7046832169)) (node (lf 4094042145) (lf 9372026949020989390894) (lf 4094042145) (lf 4094042145)) (node (lf 16980353243) (lf 8560289127390813863950) (lf 16980353243) (lf 16980353243))) (node (node (lf 7527046280383705464964) (lf 3440941) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 139646903238740) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564335817) (lf 9150548944137946316878) (lf 14564335817) (lf 14564335817)) (node (lf 1062977070777794724) (lf 6789122477532624715798) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1237015) (lf 3424599) (lf 1237015) (lf 1237015)) (node (lf 1532083) (lf 136351925076026) (lf 1532083) (lf 1532083)) (node (lf 122609439695047) (lf 936849884207251512) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175177901) (lf 8191183115727181119514) (lf 16175177901) (lf 16175177901))) (node (node (lf 6375858199) (lf 3539327) (lf 6375858199) (lf 6375858199)) (node (lf 33539064487979) (lf 8043699245025388494892) (lf 33539064487979) (lf 33539064487979)) (node (lf 52232641372183) (lf 6936642382528994508814) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007157) (lf 6936804524210208047140) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1171591) (lf 2072817) (lf 8191237177614407335996) (lf 1171591)) (node (lf 3020251147) (lf 98964972666932) (lf 3020251147) (lf 3020251147)) (node (lf 46734143692867) (lf 9371909858729212428340) (lf 46734143692867) (lf 46734143692867)) (node (lf 14967070927) (lf 7969714097152671875092) (lf 14967070927) (lf 14967070927))) (node (node (lf 2214731791) (lf 3522869) (lf 2214731791) (lf 2214731791)) (node (lf 131403519221927) (lf 1080989262411497479) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698504387) (lf 1117012562409111636) (lf 14698504387) (lf 14698504387)) (node (lf 13282160193960214593576) (lf 6936804516513626652694) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 5972893717) (lf 3514795) (lf 5972893717) (lf 5972893717)) (node (lf 93091568025198314593337380) (lf 131955220676686) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843418185) (lf 6124994649384040972300) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194319) (lf 8117306070738196004896) (lf 16175194319) (lf 16175194319))) (node (node (lf 11208532131) (lf 13825531982) (lf 11208532131) (lf 11208532131)) (node (lf 9224227824150620029082) (lf 8855419034664868462636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 999917878962077846) (lf 6789095451536813932558) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 16443547829) (lf 8191291208715307974694) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1253509) (lf 3178765) (lf 8191327250706466537534) (lf 1253509)) (node (lf 6862972516324592599178) (lf 927853682350473292) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1026932878649892996) (lf 1116994970223018042) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1827025) (lf 8191147083631627206676) (lf 1827025) (lf 1827025))) (node (node (lf 11879587985) (lf 3547567) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959233624260750) (lf 138550008840236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082829) (lf 9372026971011221946454) (lf 114912724082829) (lf 114912724082829)) (node (lf 893003) (lf 8117450180428713984022) (lf 893003) (lf 893003))) (node (node (lf 3959644179) (lf 3408241) (lf 3959644179) (lf 3959644179)) (node (lf 9002839869819446395028) (lf 139652339056726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132505178579089) (lf 7674566187574735667212) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312604388730732592) (lf 7010609512704666730528) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 99517413499043) (lf 16644104312) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100906021045) (lf 8412553062806469427246) (lf 139100906021045) (lf 139100906021045)) (node (lf 1794139) (lf 6493992582353198022670) (lf 1794139) (lf 1794139)) (node (lf 16712114393) (lf 8560136023695180660784) (lf 16712114393) (lf 16712114393))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14020088513050675216444) (lf 8117414170323392626744) (lf 77978150488493595035746308)) (node (lf 11745419427) (lf 963864887183458348) (lf 11745419427) (lf 11745419427)) (node (lf 17114325179) (lf 8855401021365870575662) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675162) (lf 8191210130727875624974) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 11476885643) (lf 3522847) (lf 8191345279398627213400) (lf 11476885643)) (node (lf 130304007577765) (lf 1117005966212005966) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973286981) (lf 9150566957436944203852) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076773038304280612) (lf 8191345242015231868948) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7748434236364146507923) (lf 3178833) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080961229026328720) (lf 125356405981236) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232104534031) (lf 1130525562998865952) (lf 52232104534031) (lf 52232104534031)) (node (lf 7584194661) (lf 8117315074638915878938) (lf 7584194661) (lf 7584194661))) (node (node (lf 6375612439) (lf 3391869) (lf 6375612439) (lf 6375612439)) (node (lf 8120639541) (lf 8043564137036567134252) (lf 8120639541) (lf 8120639541)) (node (lf 51133264076821) (lf 7969840193544191967244) (lf 51133264076821) (lf 51133264076821)) (node (lf 974899) (lf 8191291205416773091360) (lf 974899) (lf 974899)))) (node (node (node (lf 172037) (lf 14093884496544365527102) (lf 8191291218610912624696) (lf 172037)) (node (lf 12416524455) (lf 927837189676056622) (lf 12416524455) (lf 12416524455)) (node (lf 1441185969645944864) (lf 7527109350565335220276) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1826911) (lf 7010438369321756573716) (lf 1826911) (lf 1826911))) (node (node (lf 3154255887) (lf 3408175) (lf 3154255887) (lf 3154255887)) (node (lf 26941189316623) (lf 1135024762768031830) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 9150566958536455831630) (lf 5302231115) (lf 5302231115)) (node (lf 16040927399) (lf 7969714098252183502870) (lf 16040927399) (lf 16040927399))) (node (node (lf 10268893331) (lf 3277145) (lf 10268893331) (lf 10268893331)) (node (lf 12550824083) (lf 13690896460) (lf 12550824083) (lf 12550824083)) (node (lf 122609439662223) (lf 5534662810227242549260) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980484301) (lf 8191201130125690634266) (lf 16980484301) (lf 16980484301))) (node (node (lf 10551960982613844508686) (lf 11678031918) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 94905178124558541550665770) (lf 9371864818334892130348) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441748167) (lf 5903633721598635327502) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131061) (lf 8191201135623248773156) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 204817) (lf 3195139) (lf 7969930291925018607676) (lf 204817)) (node (lf 3959775267) (lf 1080962875541815348) (lf 3959775267) (lf 3959775267)) (node (lf 55531042054213) (lf 7600977394952135344186) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114587343) (lf 6789140490831622602772) (lf 17114587343) (lf 17114587343))) (node (node (lf 3288473613) (lf 3359035) (lf 3288473613) (lf 3288473613)) (node (lf 105015105904807) (lf 1135043454465704056) (lf 105015105904807) (lf 105015105904807)) (node (lf 51132727140427) (lf 1144039658134208596) (lf 51132727140427) (lf 51132727140427)) (node (lf 16712081641) (lf 7010609507207108591638) (lf 16712081641) (lf 16712081641))) (node (node (lf 10268893333) (lf 3457381) (lf 10268893333) (lf 10268893333)) (node (lf 99517816152213) (lf 14362001492) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901283135817486237712) (lf 7305586270103599759372) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1958063) (lf 7674638256163890004000) (lf 1958063) (lf 1958063))) (node (node (lf 801734203301724323) (lf 1106004) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1548349) (lf 9371972904725949218860) (lf 1548349) (lf 1548349)) (node (lf 66526426865737) (lf 8117261024846317568014) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523800663) (lf 7674674293757002055728) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1384593) (lf 3293453) (lf 8191246189211708604484) (lf 1384593)) (node (lf 33538124898317) (lf 1026932874152804428) (lf 33538124898317) (lf 33538124898317)) (node (lf 12027628456416746422278) (lf 8412697184591615311930) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1810649) (lf 7969822183543728963604) (lf 1810649) (lf 1810649))) (node (node (lf 1204243) (lf 3260741) (lf 1204243) (lf 1204243)) (node (lf 3288719401) (lf 112161863598126) (lf 3288719401) (lf 3288719401)) (node (lf 114912724033677) (lf 9372026973210245202010) (lf 114912724033677) (lf 114912724033677)) (node (lf 909387) (lf 8117504223624242528278) (lf 909387) (lf 909387))) (node (node (lf 6107389979) (lf 3539313) (lf 6107389979) (lf 6107389979)) (node (lf 12416606375) (lf 138553095848026) (lf 12416606375) (lf 12416606375)) (node (lf 1728595) (lf 7674584201973245181964) (lf 1728595) (lf 1728595)) (node (lf 16175177961) (lf 8117414157129253093408) (lf 16175177961) (lf 16175177961))) (node (node (lf 125905692598437) (lf 16912539772) (lf 125905692598437) (lf 125905692598437)) (node (lf 1135011022429913260) (lf 8043699246124900122670) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 104576584825608357357961290) (lf 6789194530728616263694) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712016089) (lf 8191210149419573297200) (lf 16712016089) (lf 16712016089))))) (node (node (node (node (lf 1138823) (lf 16980549869) (lf 7305766438277950718008) (lf 1138823)) (node (lf 2751782949) (lf 1026915279751708679) (lf 2751782949) (lf 2751782949)) (node (lf 4228358201) (lf 8855419035764380090414) (lf 4228358201) (lf 4228358201)) (node (lf 1810525) (lf 8191237152325639897102) (lf 1810525) (lf 1810525))) (node (node (lf 9887652990688889487364) (lf 3260709) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 117656670355540) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047159881) (lf 9298276018015710412876) (lf 7047159881) (lf 7047159881)) (node (lf 134705812644037) (lf 6936669408524805292054) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10182981044251920580612) (lf 3293521) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3959857203) (lf 139650057355316) (lf 3959857203) (lf 3959857203)) (node (lf 100949364644900102929465358) (lf 1130506872374657072) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389501029) (lf 7010555466210603302938) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812127759) (lf 3506557) (lf 1812127759) (lf 1812127759)) (node (lf 11511308765289616048152) (lf 9371756731943835041836) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 102762974726248130400632852) (lf 8191237151226128269324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111830139851395718072385586) (lf 8560289137286418513952) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1220741) (lf 17114587327) (lf 7231979464182001549372) (lf 1220741)) (node (lf 15637749925) (lf 1026916381478387758) (lf 15637749925) (lf 15637749925)) (node (lf 4765294659) (lf 8043699249423435006004) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451407) (lf 5903651739295679725588) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 113811198697611) (lf 3162419) (lf 113811198697611) (lf 113811198697611)) (node (lf 91277957880799342247591950) (lf 1117012562409111557) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 6107521035) (lf 9298276019115222040654) (lf 6107521035) (lf 6107521035)) (node (lf 15973810342) (lf 7674584207470803320854) (lf 15973810342) (lf 15973810342))) (node (node (lf 963853893275631750) (lf 3440987) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33538661834789) (lf 131955086458956) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191291231262545068174) (lf 7674485122781442850828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 8191210137324945391642) (lf 1957999) (lf 1957999))) (node (node (lf 270353) (lf 12080021511) (lf 270353) (lf 270353)) (node (lf 105016045559987) (lf 9298086849239174463532) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311441649815) (lf 7010438366023221690382) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564565) (lf 6936768496512700645414) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 598057) (lf 3547567) (lf 8560262131081817030716) (lf 598057)) (node (lf 11611234467) (lf 927843783054671879) (lf 11611234467) (lf 11611234467)) (node (lf 97926681115941660810297348) (lf 9298077849736501100602) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140202699579599) (lf 8191102047635353419796) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 5436219409) (lf 3506491) (lf 5436219409) (lf 5436219409)) (node (lf 131404458746023) (lf 112161729380396) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388872717) (lf 1144050653250650196) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803301) (lf 8117414151631694954518) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10805780629) (lf 3260777) (lf 10805780629) (lf 10805780629)) (node (lf 101716973625493) (lf 16643981396) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027448525) (lf 8191029985643268849676) (lf 14027448525) (lf 14027448525)) (node (lf 1974385) (lf 6936804522011184791584) (lf 1974385) (lf 1974385))) (node (node (lf 55528894308389) (lf 14630821978) (lf 55528894308389) (lf 55528894308389)) (node (lf 33539064504365) (lf 9372062976718496792620) (lf 33539064504365) (lf 33539064504365)) (node (lf 12691900403601361141784) (lf 6936696425724523053070) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 66528440164409) (lf 8560118009296671146032) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1646761) (lf 3195157) (lf 8191327254005001420868) (lf 1646761)) (node (lf 33538124849165) (lf 1117004866700378188) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893181639) (lf 927853679062138956) (lf 13893181639) (lf 13893181639)) (node (lf 1810593) (lf 7231970434992514236436) (lf 1810593) (lf 1810593))) (node (node (lf 1812127763) (lf 3227975) (lf 1812127763) (lf 1812127763)) (node (lf 7583703085) (lf 119858445107246) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898132676) (lf 9372063007504822370404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 614443) (lf 8191345243114743496726) (lf 614443) (lf 614443))) (node (node (lf 102264984453258) (lf 3539315) (lf 102264984453258) (lf 102264984453258)) (node (lf 12416508055) (lf 138553766936676) (lf 12416508055) (lf 12416508055)) (node (lf 5704933395) (lf 6789194529629104635916) (lf 5704933395) (lf 5704933395)) (node (lf 16175177905) (lf 7969849211738563002400) (lf 16175177905) (lf 16175177905))) (node (node (lf 8412526037914533249156) (lf 17046757502) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564735) (lf 7896134300734210031662) (lf 1564735) (lf 1564735)) (node (lf 104576584825607806998102042) (lf 8191147080333092323342) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1121530463204868280) (lf 8560172052492199690288) (lf 1121530463204868280) (lf 1121530463204868280)))))) (node (node (node (node (node (lf 90119) (lf 2072827) (lf 8191327243009885143088) (lf 90119)) (node (lf 1324080283297005574) (lf 837764092583575557) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 8523341871) (lf 981880382318870574) (lf 8523341871) (lf 8523341871)) (node (lf 121510733439131) (lf 8191183109130111352846) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 9597722763) (lf 3162391) (lf 8191327255104513048646) (lf 9597722763)) (node (lf 97318390292645) (lf 113258623828046) (lf 97318390292645) (lf 97318390292645)) (node (lf 7896134315035445444742) (lf 1080976068271833164) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 999920078052524192) (lf 7969849205141493235732) (lf 999920078052524192) (lf 999920078052524192))) (node (node (lf 12013707411) (lf 3457357) (lf 12013707411) (lf 12013707411)) (node (lf 97318524526737) (lf 139649654702126) (lf 97318524526737) (lf 97318524526737)) (node (lf 8707854109071898083468) (lf 1130525562327777302) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958091) (lf 7010483408616565243930) (lf 1958091) (lf 1958091))) (node (node (lf 981886983751221386) (lf 3449251) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 104465954128022) (lf 138555109113976) (lf 104465954128022) (lf 104465954128022)) (node (lf 14430134419) (lf 8191147079233580695564) (lf 14430134419) (lf 14430134419)) (node (lf 8892402629997261095088) (lf 7969876233336327274528) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1597579) (lf 16980353213) (lf 7674728341350577111096) (lf 1597579)) (node (lf 3825541157) (lf 1144008872278605868) (lf 3825541157) (lf 3825541157)) (node (lf 4228259873) (lf 9298185929530488422446) (lf 4228259873) (lf 4228259873)) (node (lf 1567303803656110156) (lf 8191327224318187470862) (lf 1567303803656110156) (lf 1567303803656110156))) (node (node (lf 112711552868493) (lf 3162411) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486564) (lf 131948912214023) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027399365) (lf 1144027563506171982) (lf 14027399365) (lf 14027399365)) (node (lf 134705543946405) (lf 8191048005539336503318) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 810731505810817156) (lf 3473749) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550840499) (lf 119859250413626) (lf 12550840499) (lf 12550840499)) (node (lf 114912858267791) (lf 990888681689284656) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315497005) (lf 6936804518712649908250) (lf 7315497005) (lf 7315497005))) (node (node (lf 6375858203) (lf 3441023) (lf 6375858203) (lf 6375858203)) (node (lf 16711622809) (lf 8043618180232095678508) (lf 16711622809) (lf 16711622809)) (node (lf 52232775721031) (lf 5534689832924518449166) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056371) (lf 7969786163542802956324) (lf 2056371) (lf 2056371)))) (node (node (node (lf 188423) (lf 2089201) (lf 7674728343549600366652) (lf 188423)) (node (lf 3154485291) (lf 837768495663366196) (lf 3154485291) (lf 3154485291)) (node (lf 14161600707) (lf 1116991671688134708) (lf 14161600707) (lf 14161600707)) (node (lf 8523604055) (lf 6789122476433113088020) (lf 8523604055) (lf 8523604055))) (node (node (lf 927837190347636870) (lf 3391797) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 97318524510351) (lf 1135026961187028999) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893198019) (lf 1135024762163740756) (lf 13893198019) (lf 13893198019)) (node (lf 66527500738633) (lf 7969786155846221561878) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5972893719) (lf 3244381) (lf 5972893719) (lf 5972893719)) (node (lf 31339638464533) (lf 117661569302606) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 8191020978444014092300) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 8560289133987883630618) (lf 8523735087) (lf 8523735087))) (node (node (lf 3422871587) (lf 13691314252) (lf 3422871587) (lf 3422871587)) (node (lf 105015911276699) (lf 8855401020266358947884) (lf 105015911276699) (lf 105015911276699)) (node (lf 999917878962176198) (lf 8559964868217642598414) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16712114357) (lf 8191201136722760400934) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1384583) (lf 3260681) (lf 8117504245614475083838) (lf 1384583)) (node (lf 11745452171) (lf 1080966174076698682) (lf 11745452171) (lf 11745452171)) (node (lf 8412634141899923931268) (lf 9298086856935755857978) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967054545) (lf 7674638249566820237332) (lf 14967054545) (lf 14967054545))) (node (node (lf 10805715085) (lf 3440961) (lf 10805715085) (lf 10805715085)) (node (lf 8781442908838841073806) (lf 125355869110316) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947084) (lf 8855464093750886432854) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909421) (lf 8117423158830949711894) (lf 909421) (lf 909421))) (node (node (lf 14564139161) (lf 3539307) (lf 14564139161) (lf 14564139161)) (node (lf 6936804533563976614036) (lf 131955757547606) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432137) (lf 6936696424625011425292) (lf 14027432137) (lf 14027432137)) (node (lf 13577312605488510992432) (lf 7969822190140798730272) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 88255274414894044227608580) (lf 16107044871) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8389107757) (lf 837765193840148526) (lf 8389107757) (lf 8389107757)) (node (lf 16711885001) (lf 8117288046444081840142) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543862660726840) (lf 7969840213335401267248) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 548875) (lf 2072701) (lf 7010609525898806263864) (lf 548875)) (node (lf 11745435815) (lf 927836090164428844) (lf 11745435815) (lf 11745435815)) (node (lf 8523341883) (lf 1135002771931168814) (lf 8523341883) (lf 8523341883)) (node (lf 122610245001371) (lf 8191201123528620867598) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 10403045515) (lf 3326231) (lf 8560262142076933308496) (lf 10403045515)) (node (lf 103915460059277) (lf 981897974504865799) (lf 103915460059277) (lf 103915460059277)) (node (lf 5973286983) (lf 8043744298613848326220) (lf 5973286983) (lf 5973286983)) (node (lf 1876069) (lf 8191246162823429537812) (lf 1876069) (lf 1876069))) (node (node (lf 14161207443) (lf 3440975) (lf 14161207443) (lf 14161207443)) (node (lf 797232803100295312) (lf 12080283700) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232238784583) (lf 1130525562596212762) (lf 52232238784583) (lf 52232238784583)) (node (lf 1663147) (lf 8191075029336124031002) (lf 1663147) (lf 1663147))) (node (node (lf 6375612443) (lf 3187075) (lf 6375612443) (lf 6375612443)) (node (lf 1515577) (lf 6862972516317008347180) (lf 1515577) (lf 1515577)) (node (lf 48933972369477) (lf 8117396131735627300876) (lf 48933972369477) (lf 48933972369477)) (node (lf 958515) (lf 7674737335355692335136) (lf 958515) (lf 958515)))) (node (node (node (lf 7158066364012550996100) (lf 14093884496544902529118) (lf 7674737348549831868472) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 837765192095219719) (lf 7046897705) (lf 7046897705)) (node (lf 3825606689) (lf 9298276001523035996206) (lf 3825606689) (lf 3825606689)) (node (lf 139103053766861) (lf 5682272796012252938260) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 918828891447050372) (lf 3457325) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709976289488437388) (lf 981902375437156438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638077641) (lf 9298122896727891165262) (lf 15638077641) (lf 15638077641)) (node (lf 1099005867796758692) (lf 6936696430122569564182) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 5838675991) (lf 3490135) (lf 5838675991) (lf 5838675991)) (node (lf 1466531) (lf 138550948364346) (lf 1466531) (lf 1466531)) (node (lf 113813078204559) (lf 936853182742134846) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484325) (lf 7010609509406131847194) (lf 16980484325) (lf 16980484325))) (node (node (lf 6375858191) (lf 95666437472263) (lf 6375858191) (lf 6375858191)) (node (lf 33539064487963) (lf 8855355984270085161004) (lf 33539064487963) (lf 33539064487963)) (node (lf 103367511432038939215151174) (lf 7674512145478718750734) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389599349) (lf 7231952429390097743908) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1237127) (lf 2040049) (lf 8560172059089269456956) (lf 1237127)) (node (lf 3154468899) (lf 981883683739484212) (lf 3154468899) (lf 3154468899)) (node (lf 46734412128323) (lf 9150566944242804670516) (lf 46734412128323) (lf 46734412128323)) (node (lf 17114587355) (lf 8117288049742616723476) (lf 17114587355) (lf 17114587355))) (node (node (lf 3288473615) (lf 3178809) (lf 3288473615) (lf 3288473615)) (node (lf 105015240155279) (lf 1117018060839911524) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698504331) (lf 1135026961187029076) (lf 14698504331) (lf 14698504331)) (node (lf 13282196222757233557544) (lf 7010591492808599076886) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 3825475609) (lf 3375461) (lf 3825475609) (lf 3825475609)) (node (lf 93091568025198314593337364) (lf 136353267253326) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843418129) (lf 6493929530858903093260) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194287) (lf 8191102054232423186464) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476967587) (lf 688133) (lf 11476967587) (lf 11476967587)) (node (lf 9224227824150619963546) (lf 9150566939844758159404) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 999917328870719638) (lf 6936669404126758780942) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1135043461982748852) (lf 6936804530807277813808) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 1384581) (lf 3195149) (lf 8191345265104976052286) (lf 1384581)) (node (lf 1417261) (lf 112159112200268) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 8043744288718243676218) (lf 1630279) (lf 1630279)) (node (lf 14966988961) (lf 6936804515414115024916) (lf 14966988961) (lf 14966988961))) (node (node (lf 14027071633) (lf 3178821) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 139649520484396) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 9298276023513268551766) (lf 112713566560397) (lf 112713566560397)) (node (lf 892971) (lf 8191237156723686408214) (lf 892971) (lf 892971))) (node (node (lf 6107127827) (lf 3441009) (lf 6107127827) (lf 6107127827)) (node (lf 9002857884217955877012) (lf 125358956118106) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16174948553) (lf 8117288045344570212364) (lf 16174948553) (lf 16174948553)) (node (lf 16175194345) (lf 7231970441589584003104) (lf 16175194345) (lf 16175194345))) (node (node (lf 125905692565667) (lf 16912449541) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100906021037) (lf 9297996778346138517550) (lf 139100906021037) (lf 139100906021037)) (node (lf 52233044189211) (lf 6936714440123032567822) (lf 52233044189211) (lf 52233044189211)) (node (lf 16712114361) (lf 7231979457584931782704) (lf 16712114361) (lf 16712114361))))) (node (node (node (node (lf 1138821) (lf 14020088513050138345532) (lf 8191201146618365050936) (lf 1138821)) (node (lf 1368227) (lf 981879285692973100) (lf 1368227) (lf 1368227)) (node (lf 140200551866543) (lf 9150548926545760272430) (lf 140200551866543) (lf 140200551866543)) (node (lf 9224371956933029609626) (lf 8560145012202737745934) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 13624369291) (lf 3457315) (lf 8560289168072744091736) (lf 13624369291)) (node (lf 103915728511117) (lf 1135020364721520718) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047028805) (lf 9371927886321861476428) (lf 7047028805) (lf 7047028805)) (node (lf 107598678076771388835266596) (lf 5903651740395191353366) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1220629) (lf 3211601) (lf 1220629) (lf 1220629)) (node (lf 1080961229026295952) (lf 131953475846196) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232104501263) (lf 936838889090973732) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389533805) (lf 8191102050933888303130) (lf 8389533805) (lf 8389533805))) (node (node (lf 4228128783) (lf 3416479) (lf 4228128783) (lf 4228128783)) (node (lf 66524279119913) (lf 9297942734051098345516) (lf 66524279119913) (lf 66524279119913)) (node (lf 48933972254741) (lf 8191201122429109239820) (lf 48933972254741) (lf 48933972254741)) (node (lf 811091) (lf 8117540257918819696672) (lf 811091) (lf 811091)))) (node (node (node (lf 303109) (lf 115457101795695841518534718) (lf 8117540271112959230008) (lf 303109)) (node (lf 15637749927) (lf 95666437783598) (lf 15637749927) (lf 15637749927)) (node (lf 1441185969377509408) (lf 7600896326860307644468) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 52232909938767) (lf 7969669061156398088212) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 5301985295) (lf 3457327) (lf 5301985295) (lf 5301985295)) (node (lf 34637904994319) (lf 1144031962022789206) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107537483) (lf 9298140911126400680014) (lf 6107537483) (lf 6107537483)) (node (lf 15637995687) (lf 8117288050842128351254) (lf 15637995687) (lf 15637995687))) (node (node (lf 118207768879251) (lf 3342681) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482805) (lf 117661435084876) (lf 1482805) (lf 1482805)) (node (lf 131405532684431) (lf 5903597691702104670220) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484269) (lf 7231979445490303877146) (lf 16980484269) (lf 16980484269))) (node (node (lf 10551960982613441822734) (lf 11678048302) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 94905178124558541550665754) (lf 7896134299634698403884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441748119) (lf 6493929531958414721038) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566565) (lf 7674728330355460833316) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 598033) (lf 3293443) (lf 8191291220809935880252) (lf 598033)) (node (lf 3959775243) (lf 1135006071070359604) (lf 3959775243) (lf 3959775243)) (node (lf 55531042086981) (lf 7896125300132025040954) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245099727) (lf 7231862348601457147924) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 5435957261) (lf 3391803) (lf 5435957261) (lf 5435957261)) (node (lf 96218744414351) (lf 95669054717996) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388921869) (lf 1117024657037197396) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175145129) (lf 7305757412386998288406) (lf 16175145129) (lf 16175145129))) (node (node (lf 10805780631) (lf 3506533) (lf 10805780631) (lf 10805780631)) (node (lf 103916265447589) (lf 14630469716) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396716465226540220432) (lf 7674521151578461880332) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 17114718415) (lf 7969786161343779700768) (lf 17114718415) (lf 17114718415))) (node (node (lf 1351717) (lf 14362386518) (lf 1351717) (lf 1351717)) (node (lf 4094124085) (lf 9298239971626505338924) (lf 4094124085) (lf 4094124085)) (node (lf 66526426865689) (lf 8191048001141289992206) (lf 66526426865689) (lf 66526426865689)) (node (lf 2039929) (lf 7969822198936891752496) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1646737) (lf 3326221) (lf 7969930296323065118788) (lf 1646737)) (node (lf 33538393350181) (lf 1026932871938015239) (lf 33538393350181) (lf 33538393350181)) (node (lf 12027664485213765386246) (lf 9298140900131284402234) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 14832836769) (lf 8117396136133673811988) (lf 14832836769) (lf 14832836769))) (node (node (lf 1543675923) (lf 3342661) (lf 1543675923) (lf 1543675923)) (node (lf 3288719377) (lf 113261375242286) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323533) (lf 9298276025712291807322) (lf 130306155323533) (lf 130306155323533)) (node (lf 909355) (lf 8191291199919214952470) (lf 909355) (lf 909355))) (node (node (lf 50031738707987) (lf 3359091) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416606359) (lf 139652607492186) (lf 12416606359) (lf 12416606359)) (node (lf 5839167571) (lf 8191093036038052151308) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856721) (lf 8191201133424225517600) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 125906229502117) (lf 17046683653) (lf 125906229502117) (lf 125906229502117)) (node (lf 138551150198964) (lf 9298077843139431333934) (lf 138551150198964) (lf 138551150198964)) (node (lf 104576584825608357357961242) (lf 6936768483318561112078) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712016057) (lf 7674728336952530599984) (lf 16712016057) (lf 16712016057))))) (node (node (node (node (lf 1204359) (lf 16980549853) (lf 7674701319752812838968) (lf 1204359)) (node (lf 3288670247) (lf 1080958477495304236) (lf 3288670247) (lf 3288670247)) (node (lf 4228358193) (lf 9150566940944269787182) (lf 4228358193) (lf 4228358193)) (node (lf 51133398294605) (lf 8117459183229922230286) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 9887797105876965343236) (lf 3309861) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304812884133) (lf 119855693643860) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512069) (lf 9372062994310682837068) (lf 13490512069) (lf 13490512069)) (node (lf 134705812644005) (lf 7010456384819777716246) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 83418980840614172431630340) (lf 3342673) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3959840803) (lf 112162668904506) (lf 3959840803) (lf 3959840803)) (node (lf 100949364644899552838074382) (lf 855780692867924016) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315693645) (lf 7674638252865355120666) (lf 7315693645) (lf 7315693645))) (node (node (lf 4228079639) (lf 3539325) (lf 4228079639) (lf 4228079639)) (node (lf 12416622761) (lf 7527109346167288709164) (lf 12416622761) (lf 12416622761)) (node (lf 102762974708232082422267924) (lf 8191246158425383026700) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056437) (lf 6789194542823244169252) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1351813) (lf 1148555359906676926) (lf 7674701321951836094524) (lf 1351813)) (node (lf 12416589993) (lf 1080959577006932014) (lf 12416589993) (lf 12416589993)) (node (lf 13356277955) (lf 8043708256622689763380) (lf 13356277955) (lf 13356277955)) (node (lf 6376087631) (lf 6789095454835348815892) (lf 6376087631) (lf 6376087631))) (node (node (lf 783705509597364358) (lf 3227955) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 91277957943850287122169870) (lf 1117012563281772634) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893214411) (lf 9372062995410194464846) (lf 13893214411) (lf 13893214411)) (node (lf 15570878630) (lf 8191093041535610290198) (lf 15570878630) (lf 15570878630))) (node (node (lf 1253401) (lf 3473755) (lf 1253401) (lf 1253401)) (node (lf 33538661834773) (lf 136353133035596) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781587041621250719886) (lf 8190993956846249820172) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523751535) (lf 8191237158922709663770) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805772432) (lf 12080701492) (lf 10805772432) (lf 10805772432)) (node (lf 105016045559979) (lf 9371873825534146887724) (lf 105016045559979) (lf 105016045559979)) (node (lf 122609976631495) (lf 7674521152677973508110) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564533) (lf 8117360117232259432486) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 79791760605869320014184452) (lf 3383707) (lf 8191345264005464424508) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 102263507550266) (lf 12550774955) (lf 12550774955)) (node (lf 97926681115943860034904068) (lf 927843783457488954) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1144036915530088654) (lf 6789194534027151147028) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 9731956877) (lf 3522875) (lf 9731956877) (lf 9731956877)) (node (lf 131403384938639) (lf 113261241024556) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132727140365) (lf 1144052852273938516) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789388489) (lf 8191201127926667378710) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12416393365) (lf 3309929) (lf 12416393365) (lf 12416393365)) (node (lf 134702591025317) (lf 16912449620) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178595533) (lf 8559964867118130970636) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913489) (lf 7010591498306157215776) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 55528894341157) (lf 14630838362) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570860085) (lf 6862999539014284247086) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564384969) (lf 7010483402019495477262) (lf 14564384969) (lf 14564384969)) (node (lf 66527500640313) (lf 7010609521500759752752) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 7379454317793767374980) (lf 3227925) (lf 8560262135479863541828) (lf 7379454317793767374980)) (node (lf 59927477723149) (lf 1135019264605519877) (lf 59927477723149) (lf 59927477723149)) (node (lf 118211393151171) (lf 7896134317226884448332) (lf 118211393151171) (lf 118211393151171)) (node (lf 1777873) (lf 7969840197942238478356) (lf 1777873) (lf 1777873))) (node (node (lf 3422740499) (lf 3260743) (lf 3422740499) (lf 3422740499)) (node (lf 7583703081) (lf 125356003328046) (lf 7583703081) (lf 7583703081)) (node (lf 8117504253868195217548) (lf 9298276037806919712880) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 109412288176133264657432618) (lf 8560289131788860375062) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 119857170497674) (lf 3252619) (lf 119857170497674) (lf 119857170497674)) (node (lf 12819259543) (lf 139653278580836) (lf 12819259543) (lf 12819259543)) (node (lf 6107619411) (lf 6936768482219049484300) (lf 6107619411) (lf 6107619411)) (node (lf 132507057660081) (lf 8117423164328507850784) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8412526040113556504708) (lf 783720902088310828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228341807) (lf 8043708253324154880046) (lf 4228341807) (lf 4228341807)) (node (lf 122610379350227) (lf 6936804512115580141582) (lf 122610379350227) (lf 122610379350227)) (node (lf 1024123) (lf 8117504237917893689392) (lf 1024123) (lf 1024123)))))))
set_option maxRecDepth 524288 in
private def p42407 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25e64cb89790f39483e905811d241b24cc43ec99110f9482e24a85dca413017c04e920790de218a902c57100fd480e0278051071948063df897b930e25ec3ce48c7932e231a43cc98f10f147fe48b886f932221ba8fec0ef00fd078e02f81e31137226c43151fb8c422dba8fcc5dd10cf017c4338934a3ef017c2ad91f590ca25fc48c51f381ca01fa8f8d0a70861060e405880d0303060c0118180a3df092c1f083b8a3db0c243a782e8a3d705140a985b0a3d342bc3dc86ed102147761dc91dd0bf9479e2c18447090d47961c683850216056409e51e390161d5c41f51e18c321c442c5858904c2097401751df8e4a0f9c40b51dd91be23b44a15167849609540f0492d930e24b24b0c6ff0eca459c4b051db91da237a4d0c2f1057d23564d088d5106320044188795076947668748992a3af1d9c17782e4a1e72014200817523aa0edc37e90f2a3ab1004855490b9346242a8e9c0e3018145e642f9178a3a342648e7c23f075147362e2838ca3970f9c8e4c2f10869471e25f84fca38b12ac03f50a1901a427c1e890a106660cd48c551c390ce017a84fc80d0e1e09a4135909e91a7252c46951c18e7e20ba4b2c9650dfd46fe39684c9234146f63ff87d51065461e40687a906660cd48c3861aa377162401751b98b2a41b24cac80d0c2a1ea41e9485990b226528dbc5490ed1458640184b70e4645828dac2650e2146ce8c28710a33f467c49651b1901a105c3ac883e9273268c49c5179900617e42fb86f522f146be2678710a1cb20340bd84cf21ca46b241ac801106946b6406826b02f60f428d5c485213546a63a28834a34f1ffc39283e705e2205c21a91a5932a265c47250b98e9a446a42fc7ff1342269442f8859132624ec85c50c1901a430285cc5f90bee1bb43c68810862b203485c4311862a01d418851a3901a105441f51a18e9a1c428cfc987134d467626584c7005d466e24286c10a8a14ec16d80e5017d46663a984850d81465e25f9164988f1ee4623481b8e461ee440d50b5a16a20ba8cac85f12c21bfa4a0c6ff1326268c4b0485b90b625028c9c7230c46464631e8801231e20444c9885f1272268486e518f8c7a12e43a288010f121e3441790e70be946364cb893aa317133c8c35189812e05e48c3c4cd005d461626284c1005d460e41790e7a1ce24ea8c0c02b02fd45fe04b8449022600ba8bec3ef0e6e0a9a164c2c9062d45ee17e8766a2f31e4c4175177901a0cb41e951758faa190c41751739336241e4b98906a2e3151c2a0516f8ece45b64ca899712d945ae852896aa2d31c6c8a887671166459e4d1896aa2cb1ce488d51638af2187c2fa5161934a216449d89a110be264c31188110f1a17d28afc73f22bb2004418515b8e621c428acc7c90e5e1aaa8abc26505d14556399911a989f44f44d048b98c42313a42ec85d1171452e400914aa2a70fbc88e5151848e0bcc15d496392c61bfa8a7c2ad229b03a418b514b848e101c1789149906e44dc15d51478dfe24fc4b98964a28b1c048a2482f900220ba8a2c7c90d55450e0b383a8a283094417c82baa27f24e489ec9a3132544ee4008837226e0b0245bc973116d44e64008251081a0b0c41b9137916e25cc4d45135818e03140118073027944ce02f88d110cf25a4433513186621eac087838686e300fc11881cd03f90d9e1b387a306e144be2c18614a25b042408387aaa2570c9c1e540a98e9e02c4054872b011a099c3885129864a0e1a893c03d0f8e04aa892c7a90b8d1ae635c8710a2471f341b55121839a07ea88fc053088a12fc243511d846608c4153452d8a5a1114243426d85aa0f240e9826ca237203412f8710a2331d4c88bc4bf0e21441e12d91068003003c000859908b14456028823500fd048e0828122a22705f40bf83c92223183c388510f820a057c091510d84b61ce4885c4c30e2116fe2df87aaa213058c0df51078eaa0b9a882c053094a01fa881c29706314406089803b024943fe40487aaa1fb04141ae8122a1f743dc0558739054d43e61e0817ca1ef00ec054489b9322226a47cc98f11f143d62b3807ea1e71e6c2fd50f1895e01fa877c99310be23544bb83b50df61e72876c6e90dde1e741da897b130e2362875c10302514346405864d21a143a64d188d4a1cf21644d250e58f52186a84ed09d0c35438e400840d0e8e094441a90c9077142fe34487bf0e4242fa870c32706dd437e40584c30c3143764008745097220bc3c985f4a1b7201c39a84c310521e8430c48eb90ba23aa86cc1750775435e19687aaa1ab205c37783b4a1a7202c2c1865721a3132430950cf9016160c32b84c90c3543363dd872507d2204a865c80d065a0f2a862c8012195235e40090c510be264c85e88d710b22694865c833106a1e243738812a17b0edc3c790bca1932694863c99711ad431640088d513420edc3ca8832a1870c741da50c1865a09941e550bf83be1a5a85ec3b90dde204a85dc801127224ec42f88591326269440886e7105d42e619683cca16f20043a38247106242d637f89a512c7265c4b150b38f5e1c8c40950b18f6a0e543f250af900615e431085f4a15b10fc24f87c508d142ae4018175077142a61788747080e10c441890a791c642964d189a0a147216c4d550a18c321ea41e8509f8c3242762c4858b005d426e3aa82190d81426603980790631) (q (ReplayFast.packedGroup 6 0x43668c6885921b14a163e3836aa50704cc4438856a5031f24354527f811e474a93ec08f018149de085817ca44f157425f853aa44b24a44ab51ef8e4620428f4c7af23cb1c8c311919b23c344fc40851df899218b430951dd81ca03128cdc57f0c4645a625b85f4a2cf18ac30951638af2454e25c85f4a2a3192c2c18612a297115c3495149925a16ba29ec0e3018904c6383853c825f04bc098913d90a6215a89dc5d30fc1257625b895ca2731d4c8cd513580664892881c80b23c143f640291dca1f720048a450d58ffe4352876c04d24ed437690191e4a1b31ffc8f450c385e645a285ec747227502a601d80a8a13b202c84e50a9807643ea375c6eb21d9268e3ff90bc932f200485449918e8e452a4c7c7472271261e31e90dc930b201486c497f901a489a4bec805218525de400913c92e700dc8b34971900a47ba4b4c7ff23bd259e3a1915092cb013c89a495f8e6e454a4aec80322c5254e0af90fc92a3022487c494d81d2440a1dcc80507711a4e3448692823700d408d41e5806e07920f0c03703c1116e01c845a88b300e422c445d80721172050c03301410276019809c813f00cc04f40a38066028a099c0470265047e01a811e8173011405c42078092081a102c0490409117e01c845e83cf00dc0f342098092082208ec035023911d6025847488ef012c23b4473809611ca23cc04b08f120ce40088329157265c4554905932e2412491c9971245252e4cb8950914f268c453492b934624aa448c9a3112123d64b488f4913b25a444e487392d221ca48dc96912b923fe4b4891a91fb25a447f486992fe21a2479c97f11e5222e4bf888a90ff25fc43f48ed92fe23f2466c8ed119922c647688b0912b23b444a492f929a24ba494c94d125124264a6890891272534449494592e625920e5c973039524de4b98970924b261c4c248c9930e232248fc987124923de4c3895291c3238447b490391c224da478c8e1123d230e470890290d7252c43548c19296257a45dc94b1175228e4a588a2913f252c44f48559322215245fc991128922f64c888f0912f263c44b4259931e0962429c98f10a522864c788a08f3b25f43ce48a792ee1e7237fc9670dfd0c8e4608322912f22f4191486b91860c8a434c8bf0645096645382588397225c0e5405f90d6017a431c86900bd2186431805e90af218402f401590ae005242ac855002949ee22b871f0f7a13a404d82ad03ae1a5a46fc8df11da26b441b52798c82103c0ba83b70f3620041dc86fd0f2a1bdc41b893b934a265c49d85fca35320048d443b5900a0ed21ddc80507750ede40283b690231ffc40848198ffe206240bc7ff102d42ce3ff90b2906f200441b45f9900617e22fec8030bf917d640185f48bef200c2fb45fb900617ea34ac6890d291a5e3448696a4d3013493451d3809a474a92dc55f24b5492e395924aa3cf014c8f351ed84b647b28f1c65b23c545f612f917ca2eb1d148ba512f901644ba895c80d225514b6029852ca24308c4890426d812a09b2887c03d221d048e01e8122890f014c243483f901220fa0fdc03f03f5185e40586168c2b202c30a43d3901a0f4a30dc80b0c35184e40586128c33202c30c50db8c5e436a057c03b015d02ae01d80aa825300f40944125807a0492061c04d0185031e02680c6a1d700f4875413d809e04f2062c04d018902fe02680be8183013406040ad807602b2058c03b0161049e01e8126825700f409541f9807e07e2100c03f040107f601f81fc83ff00fc0ff44678082119a232c04108c911ae020846a88d30104234446d808211b21e5c80d07950f3640683cc879f20341e743d1901a0f42866c7ff219920a64038828a4d70134935522f8e5a48ba856c0412159214e4298014a4ef02fc048927581261c42939c05f023621f44315271a4e20be417e8b96a4e330ac1788bd6a4df09ac13487ab24db16142c3802ea41f053401c920ea14700ac01184d0922720043a2851d106e428c489526b81ca148c934c0930181499e132841305d14996026805105cd490610c9240a4c719243238caea4c31c840ef8280a4bf014c2e6525d874e04e41c452118bce484292ad2551681496e3a684bf0a813a3e7488db10a223a3a92ccf0d1d6e06746f35257803a007c0bf525596be187c5ba5253a14a253a928c7b704a2493e206874711ab1ffc46a524d8f6e1c74409c7ff1025148629086b8915f25cc457524b807601042b48506a49312e48575247816e0b02922c74d0ac6150a921d0a7086520563ff8814a187094486152418daa487a91fc2890e2148f610182ef057544f62bf86390bed2356409913d11a924464b98910a477101c2018a2ca47318e44175237933e48d64758430a41f165c90752338b6a1eaa916c1df245948c618e834c92ab25544b988caa45f00ec01f830904b60aa2916c7bf0d121c84178824707c61a541408953130e22b2914c7c72451486e178921aa45722dc46d5229807a00fc19292289167268c459522987460db2903d20700bd489e16382cf07a5489602f92070145488e3a7826508260bb2910c06b00de0c3a90fc74b0d79487687488e2a437091c15d5219865a0e1290bc97312a947d6404880d059e106a432c97f10ca017a2acc55923ea017a44dc05f1136078290ac3710711484e4a98987133124c64988887931e221a908c5e900fd) (ReplayFast.packedGroup 6 0x51de38087070a01141e283870309fd51d6199826907a1514e245843d023a514c22c547382ba0492a38c7330d5551be003809e914b081423c88c31149445e23484650e62445aa36c8a1040a0ac405f546b8066035c42b546981a600cc02380f728cf218443e811ca8cb1c143878502a8c71fdc1d4546183ba1172a2fc7cd0d615176461888e8a87165c21e8458826304c42a1545b8096011c77948bb8ea220fa181c86311760c0aa2cc45911c221da9ccc0792731515e38087070a05515639c9350a8a72384442545191c610caa27c103024945be38b916ea89b1244432544b8e2e1eec1f28812a893126c3b182bb0582093c12980d12279511e1928384a88b1d5410c86bca88710e43b39441926e23a2a1fc7030e1e0a9aa1ec7370f9620a227bc4ed09ee1c42a1dc24309621fec3725439829a03dc2d58132a86f149c06154358aba121aa19c1110f5550c63a986bca85f03dc08e542d864a1eaaa15c1d103f950a611e8029225a0d94a13c69f03f9509635086e4a84716f409e5411a8220782a10c1050249507e1bb87aaa83b0e043d54875913e21d2a0dd39d023950663508468a82f03e408e5415811202aaa09c09502fd504644f8882a81f21ec4508206a81b221c099540b8e661c4414686aa801b0d1c08d888110e6227404f800d03c95026198802ea80f21bc04f54058d3a11a2a01c8a30411500624584930a354ffe04380df018120c685290e910614ff640293fb128a236c4d48830a7f71e443cc93f9a2ba4fde86483b4a7eb08e40fe516fa2de20429f9d19d27594fc611d81faa7df070410351c5808247129f6d1c300be22344618133002211ca9f5c5830b91248e4918982a7d324943f153e787ae25f29f2c57f0aee333a9f1c6e722b94f8690986929caf1e541da4557806a00e401b8e568aa3154402b8556a7bf1d1c12888d4923b230448e53dd8b2a04729edc0e3059e47d487653d9859e02fa9ebc7250f72204a9ead26d0b914f4e3d485c8a7a3094415f53cf810e02fa9e6c8b7057d4f2e49289a6a79307040f053c7859e038c18753c587ca20529e1c46f0b65435e40690d6a783058409553bf84be0f3a9dec7a307a14e5e1969396a77710248d453b9866a0f429dbc3e5162d4ed66278814a767038406253b18ea64ebe10b86c0a75b1d4c38853ab811205fa9d4c08f02fd4e9e0ce8ddea74b0cb41c353a38f5e2052943c7b9250d4e86196841507994e7e38f934ca73b21cc440539b863a0f5c1db539980e60c5a9cbc413272b09941e94447888e1632498c93102654e4e3e88832a723044c9c7c58d004e05fa9c6c21907194e2e2049378a713080c160538781ae156c9c2d1ff01414e0e3918816a7030e1c9bfc10b02794df6202937b848e4c72942c3a325094de64d5899d106a20cc373878910214dde0ba840113470f6c4d153758fa24cf29b4c94310b6476c4d59368a1f71d1c87d537382d609141e8537183ae1a529b7c753090a1aea9b6c1df0f7e1a529b5c41110654da6207883510661bdc3ca83baa6cf10449af53658f2a20da9b1c71d10214d861ef897ca6bf1d1c41a5285864a4a129aec7b910294d6e19283a306d14d6612d82aaa6af096c17453558f9a1eaa9a9c10b070d4d4612d8710a64f1c8c993534f8af217da9a6c4570d2d4d2e0fb836ea6930c9c937912aa68f216440c534589721d2428f534387861eaa9a0d19d0e214cfe42e86fea51b1f34946533d9022313c419533b88de02dc28f53398aba4cde25f93358ea64b5a999c7cd0d514cc637c85f4a65f1eec3dc8c44a65b174c2d8532b8ba6166a8bcc723251142ee85d9178a65307dc35553278e4a2eba992c32707994c8e42f8832a6431b0c35e531f8f76205298ec0b70e920afa98dc189031a3b9266bc7af0f72335a98cc8a713254c5e38782aaa62b12e405b87490a394c4e36186aaa6230f24388530f8dfa17f2986c2f108614c2e2d59088a6130c9c1b5530787820602982c67f26024c0e77d81911c4d4c06342867f1f314bfe14f8710a55715dc95552fd83ee4bee39986b0a5f31cc423452f78dda204297ac3ed10514bce1ec824b07714bc63ad8710a5df15dc2cd52ed84be0f2a975c3270f550cee48f892512f6167419d87e4a5d3102441952e790b626ac41952e58fa21ebc96752e38e3a1edc40852e18122031a96fc25f22554b7604590f6a5b715e496351678986459a96cc54725af121429d52d58ea61e8424286bb0fe2171a969c44308c94b4639283e710254b3e85d85f50dda1bd440892cd989e20ba963c7b90c42436485d85f5134a4b1a965c8ed12314b2685285f5258f1bd441752c58d8611bc35d52c38d8617443f052c1989e204a95fc1d103f14af6494899ca57710fc24352b9831216c295bc81323b20eda953c7b70e3a24fc42d9217133a1a5440c81d707aa0d9a94cc7af0fa64a642e990af08de24f495386baa56b1d44959c6c10d7608dc37252b187aa0f2a957d18d0be94ab622c88e100bd4aae2e985aea55343b429f52a7924a1b0c3f052a58e62118c35452a3871e0da2940c72f25014a8604780bea53f21644c1529d8a8e146294dc7e5124a24f294cc57f0ba642bc2d7892d12794a5e0af8126a52b09941e55293a51217e246fc40f11be49e2948c08f018d4a3e38f914aa51b07dc1b4528b934a46344ae5289a27e2062943c7251031))) (q (ReplayFast.packedGroup 6 0x19341d98b05297254341ea881313264294417950f29fb53f4a848afaaa1f160c3238afaaa1b2be432683b3160a52e44da89b7235a542457d94fd0b12162c017840922ba4b041f283e715e22b5ca85c1ed295d54262c190d6a9fb0ecc58294b9296e20444c990a50c8e20baa70c3b3160a52e438b94fd29c22042a7ec73f07662c144c990a524722beca7e89b7136a161ca81899b0ca224dc38b848526de1b0c3b28547266a4ec48ce5507890a171a91cc7d52471540e1d98b050e2e2bdca7e950315fa4644a82d4bd15f1540e1d98b052972160c57d9175134a2164a6dc81110262694a6d83e515e1540630690a0a9ff4b1c57c54fda9d2435aa7cc733055553a6a74863529f21f443ea8b0315f64b54a7dc64915ed53e657c83b3160a1cfca5c87170f4253a431a94b71022264c85294f788124572a79c6c326dd52de1d98b050c4a52f4a5b8af4a9d30ecc58287170e7e52e4a74882f134a216440894f3102553d636287e0a9e726941f28af129b62bf496d8af8a9d30ecc58287170fa21f545818afb0f8e2bc457c94e925aa1024a258af7189e46a2a78c85b135653be2048834a9db105445d54eb842e00baa74c64b0ca6194457e8b0715ee18848c854e788961a4aa72c64b225d53863108af8a9bf132429d54a78e420e540ef94a6a9b72164a6d94b925a22b5ca6f8afb0faa0c9c8d689b7136a1874850817929be2bec4d38925101a2be43128af509864594a7094e3a95e07b401785890f555386a5c87c70f9a2c0c57f85d30fc21b143a58b00a9bf160c57c862515ea53763259166a9b752e41f594d3a5a22b5aa5ec621287f0ecc582481d865644b41b743b3a9720ecc3e487cb0f862bfc57c8af1160652f4421884d103e20745838b010fa21cfc1ca86c50e2a1f8c4c49217126e1a4c34a87670eca45ec225845703ae0bbc2a38ad715ea50fc27e54bd90420eca9a4d15d26531bdc1da4591919224944bd834f0b221f921d9c8072972212c5818843109a2c1c58087d10e7e0ecc57e862d265220a41ea934915e60fb41f78af115ae0e54a5e94d30d8645eca6cc7e329af24944b754bd85fa0e543e894bd11ce102421854bd872a52e44648925069a1f9418d87ab0b062be42e98afaa6930f5439f87d12972100c8ae89a9134e269445788c9218e4d2436186c515fe1aac0eb923115e20fc4a5e8ad70dfa1bb4a6ac2fd050148c61ca9230a693269c49289a9126e52e48bd87e315ae0e54a6a53298e7e1c4c39b872f26522b5c57f8af305fa092c1ec86c5080620c44b587668767210c5838409109a2c04a6b8ad705fa1c6c4258b0326921b0c4218b0707662bcc994873f0fa245744d489a5135a24dc8c688eb0ed2536441483d507da10c41ca8af0a9b321345808843160e18c457c8af512ba152431c8af726de2beaa6bc84b160621345808843160e0ecc57993290e7e1f44a6b534990962c0c4218b07109a2c041d98af326521cfc3e8934922f62b5ca6bc3ef04be20a4a68861d0c62457457c8af5134a15e425b918d0c8217d2a68c3fd219545ee38d917aa6931f44a5c89b5136e25bc4b58925214a1f8c417915d072a18e41fe8af115f60fb49a453298e7e1f44a5c87050e261cdc397882515ae2bfc17e86c50ece25bc4b588f7214a1a548ae81df07fa44ac57843b3909a2c044218b070e7e212c58187d1080645744d4893707661c4c39b872f15ae2bfc17e86c50ecd0ece4218b0710962c0c3e8884d16021cfc201915d134a431c8c689a7124a26a449b880129724ca436187e3072a2bc4a6894bd105218743188af915ea15e438c85fb0ece0ecc21493fb128952f6a6b83f1297953464268b0110862c1c39f86ed096e1d9c57a82fd0c622b5c1f88828a653210c583884b16061f444268b010e7e100c8ae89a5218e4ca425b8af50c6220a41ea9278a653210c583884b16061f444268b010e7e100c8ae89a5218e269c49288c929724ca441483d529ae092c56b83f115e20e5418e834d0fc6075c36294d0a9af0f5420194cb076a1c6c18e8ad729ab0fc4578532990862c1c4258b030fa22134580873f080645744d2918d13522004a5c861d0c622be457a85790e3217ec1d994cb128a0f5c1ec868915e22b5c9948afe87671bec1d98978a9a7075c0ef94d18d562bfaa67c7df0b3553369e5915c92af485c49f49098d2613944848956a97f12ac23654b9a97e52e458254cb8e7e100c9fe54b9909652e2a64c6d30ff9531e90e8430a98b2024a1654c385fa10c2a60c24b076952fe3dc8af8a97352e458154bd84962b5aa5dc6c305de1d9aa5cc7b315f1524e39f87d10d8a524c8ae54b7a2ce2bf2a5ac55d238d4a8e4d489a7242e249434a87e303ae4a8aa59d49d135152c632585c6a95f0c9c870836902be0492a56c1f70e660a9a4a5c94b12d952ae9f489a6a9531b14a53c69529461f8aa52c6c50d25528e4a58982a943485c9b8549fa14a4572a4ec9370ecd526e1d19128a9331eec1ef8812a92f45ac41754958e664ca29a4c80d2691524e8b58764a9231ee4408548f821a043ca465435a86a1192a46c7f10f55522e0148023026e4f52a44d12d28e5521e243911f27595216087810d0f55520e04380df21ee02ac9ff80bf290312fc3ad945491db034404f887111da1444239547f8eaa0b92a3ec0e1037d508e0ad9422a8f7165ca3cc0f7023d) (q (ReplayFast.packedGroup 6 0x8c03b84a5095e12c42558fe31fca3f9c7f08597023e220447a854309a61374b05c0ab1afd58260878029290a0d4ca1356078322062c761810b1e3558162cb960388ca3f829aac32526a9580621f849f08c957fe06b84dd013d57f6041809e8cbb1974a8155fba90a04f2afcc37b1fbd57de1bf87aaabeb35fcaaf8df6abe7128c24355f19a3a0644af7d4831bed57b604380df015557ae081813cabd30dcc3d555e790de22f42708459001e027a854c0892151568608295a0a89b012ca2655e58032007c03f5127a24e04921afd12d02490d4e1af83530f55578e008800b09c2516404f55e189c2027aaefc44108cd577625685250b72121a893d1272259576e27c8464abb30d4c0fe55d7887e5756a188486a21f0524a0b408d86b2443a045c08b011a1c42ae9c6a108cd50662559418aa7f08c4a9f55d1804e1192a33c03528cd573e01a814d0932519a23ac43d08e9573614c83108143020426e80a0ab97056c9bf55c981be43da9c2c03b01ce01fa2aac49301a2137404093850aa9148e291852b0e214f3e09884bf0a76515c3ad93ceab8f0f5c1ff897cab8b1ebc40955c38806092c418543d87e250f2ae0c44308d5495692a95bd2b7e189459c55bf96ae56f63108623166914be29785370e210b1e16382d30e2156ee07c95b98b32514aadbc48900ee23bc2a184d3015556d607c8347023550962559424ab671a7c1b855b18092124443188a3040d56be03b807508d256b601681fcab5703e40a685952b530474ad3d20d0bb156962e095a3821e04f2ad0c1610249567e29a8486ab3b08740e081e4ab37090c11d86aaab3314d493e559791fa470c0028472ab2b024416380c2ab27127c29a92baab231fbc1d450f181e243c2ac7c039092a470aac6c3612ab1562e3e587c903f9562615382ad01d202aaac3c129024a0d740b087fcab0b42944195583926e24faac0c0df279d55fe01f803b055955f6069957b81060272abcc12506d555de1b58387289f0554a27489b8382226aabac15f284155ce07182cf062d55c604380c2aadf01d403983a8aadb01ec03e83a8a9271c54a49556b82ae06faab4c15d0255559e0828128aacb43a44625563804602aaab0c8f51119557e29493fe91832304431555da18e0ed24ddc9bb137e01fa4dbc9b5136e01faaadc4a708d155660af812aaaaf269486383b6aaab12a42345553847607f2aa8c7c91051553e39f87d122b952563e6949490cf219c2ec52cba596154aaa6c48f087a165c23b85db11fa24d2aa5c7330d5155260ad85bd2a8f128c2f55545887e11a2aa1c8f51269550626485408b87170c3d5553f839a07e2a9ec0e921ed54ee11982410d7d54e61998269079554de358823d0d5154d639884610d6154ce39c82aca94b1ec4a5255319b2e3ed413c8feaaa471fbc3d5550da906140aa6dc0e125414a6638782692376184a8a5d43f2296536c57e514ba972548c583840922962bec3ea86471066269442c92d115ae4a64a868b00aa57130ca89c74b22c9536e8a58afb2a462c1c3239512a96f130c3158616a30f1ea48c353c58e1e09a4135909ca6c715fc2fe490988ae24228a5d4db25322c049b18af70ac64f1457a914b15fa132499a53c5a5322c04a6d93632a562bda8a5d29916024d8c57b83b3160a52e439186231022266c90b94b926de1b0c3688aff22962be2963c5790c7a4b1a9b1d523160e0ecc582929916024d8c2ba858315fa2be4a5e863d25ca213c5815363a9b62be4a5b90d72a462c1c1d98b0526c62bc49e289932a5f42949ddc64927754d8ea918b070e8a0ecc58294b90f9a1f1c57f8b0326c61f444c990a52a5b1924417552b897e157c99a55298986184aa93c23b04014b363a292cca78b52e49e2552593025476852951188124e4aa6dd29916020ecc4278b0515f2544458394db15f618d458187d125b6192c57e5511a9b6194c57d5179a336188c8bc54ffa58220baa6dc3b3160a18d494c8b012a225474a7f864f160e1f5441794db0e3a1b4457f54ff87662c1431a8afd0afe548ca7f8b06aa474a644238b00aa3b54441d98b050c6a4a6458094b92a462bf48f28af50ad2211ca5c863515fa479457a872b0dce1b0c2d28b070cbe1f54204933d097e20cc30e84fd13521b4422592170d262bfaa88d5112a3a548e327864d160e1d1457b551daa221cf41d98b050b4a18d494c8b012972203457e91e515ea1cac2b487870cc6211c32f84bf0a064464074916504d643daa88c3b3160a18d4a888af70c9a195457e8b072a2715fca7fc7d529fd54462d2929916021424a8888470cbd54461d98b050c6a4a6458094b90c9e2c1c3ea882f134a21649688ad72a1b536c38e872315fe2bd4261874b22a9536e4d288592972536a84fc7a90bfe183484f83d2a9c344fc2fd5153902244fc8a95299aa3a0ecc58295111606544c57d950d15fa538458387510c764a6457c552190b2512aa8fd2d122da45eaa8ed4e1160e543457e84b915ee546e3ab95198caa468aa8bc41507a554567fa84211fd5544ea708b070ca65384a768b06aa2353844228b06aa1b5384583841529c253f458355038eae20faa7ec64f117553a64cd89370ec9461e30d84cf230d538639f83b3160a1c5ca74950329c22bf43268af92a2254343d494fcaa2319343e887d516062bec24285e12a1f160c2e3550d95f2) (ReplayFast.packedGroup 6 0x36c0a4805901ea008c2cb9467009601140c78fe30d4737dc3518feaa247398402e8ec302163c6c0a480a100b203d4015807700e603248918fe52b323f9c2cb9467009601140c78fe31bee3fac2e2959eab3339840a4805d1d863474a4780a11cc200d402c95490bd63f8c2d285bb00963fac42b850f285323e423c51238192052402c80f501ca37dc02294670b2e16647f386731fd1028602e8ec300561224a148fe304363f8424a84931fce3f940ad85bd2bca1594243405d805601747f184a504363f84050849509263f9c7f295dd111f3fac1b081951ea10d860b280ef2bc9028602e8fe304363f842528e610282011c01a8059003e00a41b0959900e603244328871111e51ec7a8938501de03846bf8fe51bee028413781f903f60cac891559980324414ab0c1651ea251ee252802b032a3fac2dc959f286f581c6fb436180ba3f8c10d8fe11cc200a47f3836128f607e4ab0869b0d1e165c2528141008e00d402c80f5004600ac68e959908be23bc45e888710c250dc14680ab290e169409954379afe0aac06b80cb04b63f94a1b8df6ab33008c26980ab1afe138426e8fe90cf23f92ab0c5970282011c02c80f50192519aaa6c073270a03bc6bf84dd1fc951ee1b0869f0d1e398402e8fe304363f842cb8141008e00d402c802300320cdc19581f728f60dac44088f52386117c06484d3220a02b40b18d7f01a63d421b0c05d1fc6086c7f08e610282011c096803500b203d401481fd066e0caca3d887b1102221c45091c3019255341b586b70f423ef408a8133041216a405a83611fd5553600c80c9220a00a40fe84a5005634740b18f5101b603347f28df706a6149c2c38486a8bb035c7f2405d80ba50a6245821b1fc108a607a8228911f12c4023805901ea059caf2961f01921694941405d9cc201747f3821b1fc210f40a080f50452199e2d685558cd23faa114c13328ba11da10dc02b28310176014802b2ab250e4444887d02820884a3d868f066e07f202cc029043601742aa8ec304523f3c113822f1f423fb402c84a5096212ac7f18fe71fc2199c730888f066e07f434782208ccf08a47e7822f1fda089c7d08d1d285101661148fcf045e3fb41138fa11a3a50a402c4397833a37da110c597087a50e4ab0845c80b300ac1148fcf044e3e841178fed28323f8473082211f7a155476180590d6e3f8c3338fe7111e16ac1cb954c8ccf08a47e782271f4208bc7f680290436199c0fe86d3284e15547618d1d2b3217ac0b28f512c521eac0899626ac53155476181112c4f062478d559984523f3c1178fed044e3e84014821b284e008c00f80191a3a550e93688fca8c305949c24667805608a47e782271f4208bc7f694191fc239841108fbd0aaa3b0c02e805901ea0cdc195836b0f8e1adc7f1843d111e3f9c33385a508ee23ec43e811f0b3219d47f446678bd6059433a8f511fd216640ca94531fd6136c3338fe491fb0cc43d5488f8b56017402c947b0b2e569a290d5430bb10d86acc8df6845314847d0821d04523ef47f686b71fc614847d082291fda0cc42aa8ec300ba016407a8023003e0064014802b1a3a0d84258961f0b4a49b409987ab111a501447e8fe1087a11da1b0cfe31fce03d42aa8ec300b216ac0998889117a21f42908fa1043a3ef41bc8fdf04523fb419883612c4e3f8421e888f00ba0164a3d859728c1589e2aa8ec30056347425584690d3a589c3d555b389f257f46bf43618a423e841148fed0aaa3b0c02c802b1a3a0cdc40e87cd06c23984a3d8fe12b1712ac2345559a8323f82447d5591cc1148619885551d86016410d80f500523474ad9962906a61eac0fe87c52b161a3c3538fe10a4216940999143111e240c2d28d1d0f56017402c8fe72c5a3fa42c985d88a43347419895b32c521eac014821b06a607f43538fe10d1e1f147f682231f7a0de47ef85551d86017402c80f50046450c7f3962b1fc6148409985a9032606a47f58f511bee0384351c53501811486014821b03fa1a9c7f0868f2b161a8c0fc805d0056347444488bd2c5a3fa42c9845f09b613847f28d7f09420a342908486ac5b223c4818889117a1554761805d00b2563473081150b2e117c26986330c063fac2d485d8ac5710f42d58133111222f422e85972b1a3982b14cfed04463ef41bc8fdf0aaa3b0cb13c113033e3c6ab12c1f92a9607f2b11c7f90bd5587627c80aaab675874ad95621ac2e35fab0fc1670ff6587ab0ecd1d28523984015833706a60e8c1d085870226506478d8fe12c3a3f9cb0fc4b10bd558762aa8ec300b203d4015947b10f6221c09994390b523f8c0ce8feb094a567c6fb55b39a3a0cc42aa8ec3043600a40fe869f0f56044c78d95b302c6586e0c48f50ab67086c36983a88aab086c68e85551f9e0df47de8223043a3fb4b048fa08aab155468e8221044e08bc7de8fa12b663fb2b0cc01f0032129c8fe561789a6584e07380aaab6756cca42560d8fe652122aac21b0206585c1b38029021a0dac3e681fb04de00acb098fed28323f847e782211f7a1f1c19b8e61026a0e0c7ef8555084a3d422aac2211f7a1adc7f1821b2c1a007c00c807f0dca4e1407080ef0eba35fc6fb8fe50a221552b0bd6131fda086c68e837d1f7a582410e8fa0ac2b039c87b5613844608bcb08cfbd06fa3f3ab07c0c11bed583602e805901ea)))) (q (q (ReplayFast.packedGroup 6 0xd402c9433110e3d4423b91230aa911de24e94392866011c23b9206a87350cc023803500b203d42538fe501b64a0a23bc5951fd2127401a80590056581415284d309e235fc7f280d328d6513447c8871013e003c23b52078b2a3fa424e9433008e016407a802b1fc6127cb0082a509e235fc9038fe4a867011c01a805901ea00ac2d285a90b563fac7f1849f090e223c284852510ca519c7f289192c0a22262698552910f00347f680a11fce127402a8e6101ea008c00f88871fc6127c4448d7f01ce58749c28fe902c616547e787df0bb522264438fe3093e3b0c023800d1fda02847f3849d00aa398401a805901ea00ac4448fcf02c6579406480e110c2519c6fb886f286522267f1849f093a016407a802b0fbe176cb0288890b2a3f94a1bc4f11fd1222602392068bb7047490685da910f3b0c023800d1fda02847f3849d00aa398402c80f5004600aca1b94391112221c43e811d0b2a3fa4b0e8d7f28d63f9425384f12c09230e461805ea86f127401a805901ea00ac03b80c901ce0384a2694671afe37dc4389433ac0a0204269809ea59713d40555207a81a51aa891c0db10cd23b668e84a381ae128a447c4870a4a567c7f287fb81a237da2aacfe508eb008c0ca96071fd637dc29480e501810abe3f69484814302841578ec31ea206542aa42af81423d440858f1b031e1552050c0a10cd63faa050c2af1fc602847618047001a3fb41b08fe50936059402a8e61006a016468e85ad0a1e11d42548fe1087a11cc47c85b990ae51ac251c0d12bde35fa23ac01f003201fc07081ab1bed0abe0508ec302ca007c00c84a300fe03846fb866b03563faa050c165003e00640858f1b01423f8c251807f01c237dc33581a51fd502860858f1b001a3fb41b08fe502ca0154730803500b2007c00c802b01423f84254938500fe35fc0648083289a21c404f84d308c90286025810b1e36126c01a8059014235fc04180d7240e57fa050c10b1e36008cb0b95bb01410156730813f00b605240a0814d02963d447618fe71f9e042c78d80551afe020c23a8fe10a863f8c21e82af1fca0d8625683608a87347425185bd2c1a17aa23acd1d095252143f9813b0bd50abe26e95ff10e223cc22c859901410156730814d1fce05247a8805500b604fc011801f01ce4e1425184a9095a3f8c7f08fe5026a585c9658474840f0df47de400d9cc2007c0068207029205347a882af1fcd081e006801f0032081c7f384b1055e3d442a1807f01be50da2a1c01f055e056c76195f11ea1081e0068e6100b203d4015856d023a21ec44088a111ea1fec26985b91fc212542a184591fc6004c35b82071f791fee7309123001a00ac2b6956300b203d406480eb2b9e3f922dcc0f5005615b408e88851206448c02c801f09ea3f94ae7849901a2032406d8df70bb247147a885a502ae3b0c2d485ab1fd6564c7f1456d8b2e16547f08fe90956576a006c7fb0fd639848918d7f001a1fec2dc8fe7029a23b407a811d11020164015856d111e50cca3395cf2b1e123c7f28fe11fc61a7424386e50abe119aa19d5e51fce034c06b80cb1ea23f94a198df691db016407a8489095e5174a33488f8b4a35fc00680f51cc21fec2dc8fe7029a047443d88870ada579409b81331d8515b607a814d023a2204891805900560324ae7958f1fca3f8434e86e50ada119a2dcd12300b203d400f8019005612c43f894051fc223b4761814128a601fc2f580c928ce122c2498fe31fca16e44475453828201640b295611ea23f8c245946891db12c4891805901ea007c00c815b00fe03244769467091655247f148ed82163c6c04180190962007c0ad807f00b605240a58f511f9e0d84aa680e12c3e3f946fb85a50b7a3f8c21e88ec8ff7398468e87fb0282521476147fb9afe003473080f5003e006408e87fb0192034c06b80cb1ea23f946fb84af06c201fc7f3943382ae514ca198fe2a8a73b0c43d8887287150ce01188838a4e03023fdcd7f001a03d4730912300b200aca3384890ff6134c44184952c05220e7308d7f001a1fec269912301ea0164a33848900563f9cb0184891a3a122c2498fe31fca0d84a428f5128f63b0a229c4d309121a3c22984671fc11fee07a811d110221cc68e87fa801b448c730803500b200ac68e800d1fce05342cb85951fc23fa4255846908ca1a7426984f11fca035c24c886110de1fee04f80831e3601760899432801b01747d08e6100b203d40158d1d0962514c7f485991fc2501423484650d1e00343eb948f0ff63b0c7e7814111050036269805d1f42398402c80f51a3a521476181412a8605940b38f511f9e034c00655439a3a12c4011801f003200a4aa185eaa8a712c468e94531d86042c0ad948f1e3617ac33b85bb1ea251860c78fea91070d1c08d888311a60e72a29c6771ea219840ca8fea855f12c4a3042a58b2e581427c8fe084370a9438282ae826b1424288960e80bb398409a8f5100ba00aca0c8fe10b2e16647f380a18cee3fa202ece6100ba3b0caac9123026a3d440ab80a100b203d4011801f0032086ca338fe1019201fc88284af1fc63f94a2980d709a6582aaaccd1d029658247e75123809601247f186b71f7904d6015955900ba3b0c00f8019224656647f284af026a01faaccd12301420174761810b1e36398406d95dd1fce056c2589598abbb) (q (ReplayFast.packedGroup 6 0x8ec7de8fe3290a3e840e087f30bd616942dd8feb014206946fb40a1818202fc28482b111490036002807900fa347400685a503ca05040a281471cc23f3c7f380a10bd507961b08fcf001a1694002807d00f207947f385eb0fae01d402c80231a3a117411b823d0fe23ef47d0912d00ba07047308f1b068e0e74467946d072d117600685a5000a01f40158fed08ee57541188fa108ba1a3c34884691fc1117600685a503ca3f9c1b08fed08ee0014015807d2baa08c423d805708ea3c6c7d08fcf00f217ac3eb80591a3a1b3c4ad887d08ba44b4ada8e6088f70014015807d001a169423b95d504623e8401b8fed00f207947f385eb0fae011c02c8d1d08f63c6c02e90ad1fc21a4424b88c10d9d11ee23d81a11fd511ee002802b00fa00342d2847703ca3f9cacf84751bee067478d4477801a07947f386671fc5117600685a5000a01f403c81e51fce17ac096845c88eb001403e80790bd634743f6805c88bb1e843d187c7025604521b0c00d0b4a001403e807903ca588c7f341e5801a1694023800500fa016401585ab0b523f8c7f584870a6a567c28485251bee3f9424c81e51e360414730803510ca21c448c80052c0e0d847a8422989be0156040805483cb00342d48feb0b563f8c015800500fa1694acf83968213032c6bf400d801a08a43428f50820f001403e802b0b2e1654b0294371fc10156065809e801b3f9400681471fce001403e80791a3a050473081451f9e02842f582291ea2041478d8109025a01d401180550cd6173a006c00d1cc2041478d8107000a01d4011819d2c1d041e476802b001a39840838109026e07921b2c28d0e21079628481051e36011c002807500b203d401180551fc6565c103400d806a011c002805900560d9444e88ed001a470c7f0849b1fda08dc11e82431f7a3e847e781c1068e0794347958a86cb223407a813286c319947f483611afe137c040809e86c301d444494148453011c02c80f50056050c0c48f1b022604440828e61006a11d47f280db026e4a0a103c88d0265081627b80aa801b00e424991c2800b003408281031e363b0c002961a83b3142424341378912126c7f68d1d092607647f04005801a057400281372bc90766a0287aa826f041478d81031d8603841cb40a18fe644b2002c0050d063f9a002c077001a040c76181051e36008c0028fe300ab06840ce86a2800b00340818ec3028e01547f280f50b5604dc002940d02063b0c0a38489014104de00681031d8616ac0a384890451028602380591a3a16e202ac00d02ba040c761801f00320d8407796191fce01fc7f08147091212bc2508fed1fc616ac21e80a111de01542c9867b1fd1028600681031d8603d4a064055801a042408380291a3a117434786911f4207f41b287aa801b016407a801f003239840068fed00aa02847f3849d08ee04dc23d815703b23f94077961900fe3f8425085971fc6012ca3341d988ee11ec0ab80a11fce398425185971fc2076402580451fc637dc24f80e12bc90766730847702163c6c23d80a11fce128c09b800d1fda127402a803500b200ac430886f03b201dc07396051afe134cafe41d99cc203d4011847702163c6c0508fe70946165c7f085951fd201540068fed093a016409b80352386220408d833710c221bc42b88a1005258746bf8083013a09bc0fc8fa1068e07647e795f9034637dc05f82b1040a081a251c47708f6055c09b800d1fda02847f3849d00aa398402c80f50046007c00c9467023a012c0228007001222047f18df710e623d4070807f093e3f84aff962108b111ee09b8477001a3fb40508fe7093a0154730805901ea3d4423d8fe10b2e483ca3387df0092584223dc10b1e36127402c80f508f6519c0258045031e3f8c6fb8feb0b8a564a23dc10b1e3616547f4818f0cc63faa09bc47701423f9c730802b026e165c2ca8fe11fd211ec7a880db01a63f946bf84a7054911ee064802302ae5864b0e888688bf036c06680d32bea3f9209bc1371fc6032423b800d1fda02847f3849d00aa398407a801f0032117c03f815902ae3f3c7a887df01b6033406985db1fca37dc6bf85a72abe3faa22fc45f00f604dc7f180c908ee042c78d800d1fda02847f3849d00aa398401184a71fc210f423d8d7f2b6e23e425184730a1203046fb80cd037e3d42251c0231cc201540508fe7001a3fb424e847702163c6c09b8fe3087a11ec6bf85a71fd6557c6fb80cd0cde3d4223dc0c90196505c6fb887b018223e4284852908e6169c7f5445f9a3a128c7f24137819211dc0508fe71cc2008c01584f108be04dcaf284a108f63f9406087fa89e3165c2ca8fe11fd2127cb0082a509e2221ea2e8d7e88bf015473080f5023a032423b800d1fda02847f3849d00aa007c00c88851206117c7f0849f00fe05647e785558fbe177222fc0c908ee042c78d800d1fda02847f3849d1cc200ac22f8f512bba03347f28df70aa31284293848688bf2214481888111ea23fc23b80c9001a3fb40508fe7093a015401181572bca12847f280d701a235fc6fb920b2c2e4ffc22f85090d8a154223bc00d1fda02847f3849d00aa398402c80f500563b0c02384771fc2165ca3385550b4a16a42d58feb1fc614d644784a11fca035c0688d7f1bee14d49ff4555823a503443d44779d86011c0068fed01423f9c24e80551cc2) (ReplayFast.packedGroup 6 0x51a611d95d882ab0554af55425847a5092a2ec4ab2ba5511e38a94a4a64f0e8ca2352f98e2e4c9a8efc64d23bd257e12f895e92a700f44a9494d847e2532579d14b15e5037e06f92f8810f021cae4545382ba5082a26c49f2a8950e606f9570a5fb1f3497e52bb893e4aea890c03f224150de1eb82f9281d50d60c881951c0d50ce1f282f9246e512aa17c4152195223e195888ea4631ed49185429a8aa13bc154540f87fe531cae353158c7e4c52a06d0e9076950161b6944f0711500e37386ef27f14fb605b87490822192441b89a9116e244416186fd0a3d473684d821923994cce11c82930631057e0af9332a7bb03ac05853c98e6a20a2999d58d06bd4be604393ff0eb602fa239c75b2541081e2d3850f08e5000e02585ab27da565c0018206a5df01f403b8316a5d7011c0a38864a59707e499981faa4171f1435552078e9a0c5a8fec0e30186565493a51b984ce0b7c93a512380a253aa294c0e50a5249f2878c74d0f0e3ef638185409a3b17842e64ce58d4207f265cc0f9029a4f72658c5130aa51556396878688b3054c2aa4009807223cc432800908b1312e07481e49893038c950495b8e121c3c2a249018eba15ca47fc2d90e2123ee0fd802d283123e63808709054d23be220846491db090487848cf9d5e062c6dd48c1812e025438848a581d64b2a447c329005d223601681fa91131d3425f872b0e21221e84e885582f200ba3fdc723096e188c27247f382ae47f2290c4930b26136c29084588fe3203497546a38e5612fc92d82c70cdf038c876466b8c4a4bba333c4b509c9176e17e92d10b7745b43b445b985f21d9a2b6c56d196218fc672456d8c8a18ec65c448982ba06fa175c48908c90b8e175870905c5150e3a182be8a6b1b4ca2245258f4220a227fc72f2aa113e689587cb09e31c1441444a3935a20d2245c7bb29fd1226a3291168207040c27e447b816e37e2229c15708a604f42c5861288f307bc0ea4477a5f2140a23ac4ff0a061cc4aa2445f872e06d222ec0e124f9114e0ab95a526fe18621cbc89313550d86013802b0b1205f430c42a58f460e1a118c0e703cb022487b41d98e2e52620e0c7af29fd04de052813584c20262086d1b91d11041e713908d0a22421a081c73921ee141a065c74b0d7502863a58786810b42948ba405b83be3e8202cc141285d015e0989601223e1d4c2a0400da57610fc88b40059a3a001403e8079001a3b0c04285a500ae3f9c15785ea80af02142d2805b001a3b0c0818e61006a042c78d800500fa016401580570142041cb0285951fca134c7f482a51afe035cafe887110ee2194478804b0aa607647f14057891e015c7f140a1801a3b0c04280a11fc6169c7f5805b0096040c73080f500b2519c22f86711ea1028605080050422001403e802b010a1694aea40a1801a3b0c002805b0206398402c80f5046e08f41218fbd1f423f3c0e08347281e047a042c05b001a3b0c0818e61000a03d40428fe300ae032c7f6823d048602847d08fcf1fce0d1c08695a7023d043600280cb1fda08dc7de8049010a3f8c0508fe700ae016c0068ec30206398401a810b1e3601f402c802b09e215b4b0288611afe134c066c86f2bf9032e0428fe300ae016c0068ec30206398401a810b1e36001403e805901ea00ac0658fe7019a3f84086823b04623f3c7de87df0092176c27896050b2a21842698fe910de56ca086c0cd1fc2032c7f380851fc6015c02d800d1d86040c730803502163c6c002807d00b200ac7d0810d09e258142ca84d31fd213e46bf95fd10e221fc43295b500923f3c11a8fbc821b032c7f380851fc6015c02d800d1d86040c73080f52b5103360068ec30276032c7f3800d1d86040c73085970d8602147f1800500fa00ac06695d501963f9c0068ec302063984002823504623f3c7d083670fbe0d1c62540cd810a3f8c0658fe700ae016c0068ec30206398407a87d70bb5032e36180851fc6003476181031cc2001403c807d005634742a185bd1f9e17ac2438753290a1af485687c50f8e08c47f08fa10d220d1c6244057801a3b0c086810f000a01f401581371fca015c7f6849d092e3f9c7f085bd2869015e015800d1d86043c08681371fca015c02d81031cc2042c78d800500ea016407a8023046e08f41218fbd1f423f3c1a380a11fce041c08f888110e622749e4959d04de114cafe84951afe3f8427a80ac81430034761810d021e3474a469548810b0034761800500fa00ac68e8085091612447f08fed280a5212042c00d1d86040c7308005010a3ef411a8fcf04623e8402d810b1e3656d443d88f901423fac23c800500ea008c28485172c1d02860068ec30206398401a80590096016c00280851f7a08c47d082351f9e042c78d95b51102470c03a802308be3d4405081350cde3f92050d42910f502160428df7000a01d401180c1017e0ac4284805908f2500c4804085800a01d40118085026a145c7f28feb0cde581c7a84085801a3b0c025805b0206398401a805901ea0214009847311f623e443e8857019a03447a88fe5023a041c3408fe6810b11e40068ec302163c6c042804b00b6040c7308035000a01d402c80f5004623ec47c885510ae10f406880cb1fc23f949658d7e80b7003476181031cc2042c78d800500f201d403e80590046347402d814d02963f9c7e782350a86))) (q (ReplayFast.packedGroup 6 0x17048e8922d04ca51fa171c2e505c61d6c93e522d880a0eca7ebd63b245a1f4c2028b99291a30a2732c7090e1e4aa22e0c5c1065a0ff473283870b6e435a732c80d274a44c471fc15b0279170619683fd0b82591c1c28219065a0ff41c3813b21d6480c188963d2c760e547eb8e650baa556ca268e3f0b8e05fcb2195c0ac7710145f0555ba1ae1614aad8e65a06e2bbc2ca859305fa399271fc5a507a638fc937963b008240dab23c3fd2c8e09949cb964b28fe4264b27c0ed037d592e1fe86872c9642640788319041a4dfc1c545c1865a0ff440686710b8247349cb832d07fa592c84c93808b830ff4b238387070a1704a0e547f843251fab26c2410631592eb0d96498ba62db2b23d22d0ba63f5c1ca8b1c9faf0c447eb964595de30b617e82f118595236362948cac37586c21184251ead48b66768ceb189a2f2c60d86c52459590e04b80890a0540de81b8e770b2e40aab0dcfd7084e3d9a4adc95b2c3559062bc85fa9247248c3f0563f81e20c624cac9950e1e185ab1dd5ab15de0bf472f4e3f9e56165471f563785f22e624adc7c912b613fc31683fd101a0cb486583cd00ba504a8ddc80d07a61eac02e817b237554fe38884c90986133c26691d308ca54fc35851d385ca474c1765145866653641e9495b87de0fb442583fd101a0cb44ad8265272e4514a9b495b865a0fbc1f688270e5e1f241fe880d12b658ec1e291458e5e1f243d585830c2243748a2871092b7210c42583fd2c6e0fbc19683ed104e1cbc3e4880d12b60f4ca9bd4d924ae1cbc3e4953700821eac02e917f08861c442c6963f070a4516a9f86b5228958fe3e4872f2b3607e41d4914502721ad41c6563d880a30b2982d0f701ce1a1a4adc2692a6e010413587092c7a0cb41fe880d0f56480c9378443005e5214898838d2ada55bca9f846521da43dc35586b728ca256c2b69304ac7b10146185305880a4c142e98c1aac6f0cb41f783ed104e212c421872f0f92203433696372c7618343d5563b865a0f4c387826904d61864a9b858b0b120104901802eac6f0cb439787c9101a58dc1e994d92a6e010492b94d90f5601748bf844302fe1c442c680890b82515c1c3956d25a558de196880d0e1209a4135953700821eac901926d0886197c01791312ada55bc87b82ea98670ff461988452ab258da619c3fd080a4304619563787fa2144b1b9639a1961c2441f563790a20ff433886690ca6430493883112c5e58d42e98fe708423d5ab0dd61b10a20ff419696372c5358a48d85637880a2c12b1ac405183158ce38d8282ac630ff445d4c2b880a30aab17c405185d58b63e683270fe24e441e9562b8eb20cb48d196298caa589e32995f0a71f01749c7562381c60c62b10d3c5230e0f4aa9bc6b12a6e07e2b0ec32d272e160c0bd858921ba084c017561b908a2e2ab0cc63f0bed585e8028e6b0b2e3fe2b08c4090c8e46f2b07c72b0e9a12fc92d853b010e5836a268500ac1710243208832ac1312fc395925b010e140ab03c4090c8220d2957d2390afe18e495789a4ac0b53649f85603811202baafcd17b232a25aa9e4c6312791528636287b10e2a52ccaa782ef1352528415353f1864e4fc2abcc7cb2a720c9c96f83cd27e355e408290e127e20daaabcc327295e07ec03c823b2af1090e12184a50dc948f63a58787247a487aafac32503da574aaf8c2192a8a0e341c2802b2bdf056409e55eb843251141c286c3071e1f8aaf3c6c30ecd579617c94b2abbb4a44063809107a1576e3a482f1048e565aaecc6c50b71575e261872b091d574e131821303a914b6a22909b094a479c2968618ab9349344c990e9214a1edc38e92b707721e5437b915cab871c743db8694ab77130c30b518b8f520cac8c5861aab6f1f443d788e511c6216485293e3102516e63a185b8ab6b133c01755b3842e0752ad8c589099a184aad4c4c322c915c612f872d2b2a0aac0eb86950d8615542b48571282943d62b590f4ab4f1c543629217126e511c26d8764ab3f52cc3e884292ae156663a6864d0a81565e25c933f26395656396959384be0a9aac6d4d928e955c63629565a956553aab1c2430dc952ce39f87152a9e1b14a59556187ae077c1ee95652461557e1239260a3af1d54a2282190d86475aa06c9930dee5032aacc25f2195554612d872d0e2155363208175106a20cc37b86f50f2643f2aa2d09b288a550e2528486aa0343346279366a1731cb426490b888bf1d1c32480b708be20daa6ec58329b953ae19683d0a7eb1ce4a9993f505555366012802902fd4a4e25b862325255306a6c8766a94f009412e9588a94b4f2caa753ef87d2091c17990cd24c222c44cf48f98d761afc1b888f8a40b4b048ae456f8ade48129b0d49923b24d821eec31d07ba5302988c21d27dd04be023812e891f20349884003891e000a006c49f0019523e11195b0a53309ac94c548d8f7e529a982c66d260949be406926ea81f0f5ca074cb1893232c2335c7b90cd5176e38b85da8b731c5c2dc548b87b2570a110c48f044107063e881c0a8f7034caf3546d80da522aa35c5ff2a014fee37893fa91bf190446f50c38e86430a103c48f040d116624e84588fe7013c3f95301893e575a1b0c4cd06c1436633693008d1b188486c41cb8d1a072a999c0e92665339611e8ce489f30fb427c5427847a509a09bc4c5026d) (q (ReplayFast.packedGroup 6 0x210c1fd88450caa194c8c0927d2c5a01dc24392b49cc73fbc3ac84fb23460f141e0884307f6211433486550ca658b4731909928422e0c5c38b5116d62df43a085d31f4241ac2cc8e869cc70f047318ff29fdf13ec1e0884307f60c449388ff31176398e1e283c10cd2194c8c08ff12c5a164c2ca8fef1cc611a403d942089f7210c27d8663223952a62e98b6aa23b0fec1938995882a0f4c38491a289f7210c5c1884307f60c9c7f19271062213ec3278415132913eea54911c89df13bc27d8710a953210c1fd83271fc62bb45828b750e364e5420a927aa72b200c421883d0caa347caed8b50a4f73fd42f78f1ca23b10547f94fe3882e4e520ffc5791fc503b60ff80ed171533f69cc964e81db03b45c24bd9a42e241c93d40ed8e6e0fbc42580ed0f9650f49e4861d0c5a342c5ec4c2b8e2a52a25ecc25f064e0f449b681f71856075c0b5880d0756435c02e857502fe022415582ef17b130ae3d987bd19f92f666158cfd19f2327c38a8457096e2f62615cc2b0d8a2dfa7f1c4b70bf503b61f78d0b01d9040e04580aa81db097c1f78737075603b430e8631103e18b4081816b26da3f8c1778239062e01dca6c918103fa119435486c318572ddc5798b430af21d0c38c84b718561d9a7f1c25f101a0aac044805d02fd040e12f94ea81db212c0819399239e0fbc12f873710521e8c1e884ff01da3f8c15680e901120c5c88e8389021604f49f8d4dd02fd03b61f7825f0e6e20a43d184ff2732473c1e8936d06e208e40fe8389062e00a4ac6813d00ee03c4076864b0dca1a1ca1186bea6db562404482ac9fc708e499983172b5e03c42834fa18e2a1b1447c94469cc3187c7d048f992961d9a081c3ab02060be4579410387de13fc12f873710521e8c1e88b7f055602248be87a1109639840538fe30986459c3368103289a509447c4fe386e253640bf81fd021608ec1c44e61815656bcab78e6108ae2d0a730cfd71fa52f662fd89570d2d07fe0ff8b8a8883110438848c381d202c2257c7010e0e13f21acc41323ad07fe1ac82352c4607fc6858310840f110423541ffac46212c0ff816b095e187433186750c62207c316867d0cf22f641038b848877075ca57420785fa5814ab395831cc23fac7f38fe51ea200d40a884990b2e036c7f0944d08d611b4a5f8fe3087655b47f6804b040e3f3c11788c297b32f545ec8bdd17a62ed47d0c7bd0e2a1b142bc8457096e3e8434944af83fe588c2574ffd99e6187c64c4fa192ae17ea257cfa10f964fc49e4802d004a00a423580af295e07ac5778b8510960bf45bf8b8916861b1422b8ff91ffa360437284df095e3fda7d0d56715de560c7d08d0b2c893e860028fe91cc216642ca8fe11fce19a433f84a908da11a439a96432b6205fa278c44b09f907feb11947510960eac27886310c5a07fc19383d1048a09945778b7f170a2e245a18b7715e61a2438a86c5096e200c3a195f883ff07fc5c2959b15de0bf47d08b7f03be2c72278d62326da0c9c3e584f107a14db6acd884b26d9588e42583ed07aa4db65c28aef05fa3f5c21888e9242e1c6c5bf8b89163a1b149b6533f8e861d9a8a3cb430c3e2dda37fce0d1eea064476e4359846a0d6437f8b8aa18307c40174d2988c21632688c5951cc11bfe3e484ff27921874331862d0cfa342c1888d0b2c8a0eac37f816b170a2bbc5a18b7715e612dc401857910ba24fc2fd4d0b8826430242ec8b70e361d0c12389450a8634440cc8d288dff0cb41d5939707a209145c28aef16862ddc579871b096e200c2bc87431a16451c7ad8d11034a1bfc42e82bea28f062c0c782bf1a524cfa685c8031a16451a8c0c0272301566e58e83e315dd560e1f18b1c86b30d641f68b8aa80b1c6c12389670502080c0eb9404a71f3d4c33e9453271d55e602f88f10aa50d6611a835907f5556e1c385e12b9554fe35586af093e10fc398846486b3212c7eb8358aa6f01dc03d81bea71f3fcc7318f530b2a1a0c7f84fd7963a0e545c44359865a209c425872f0f920f54406835907820f14ab38fd72b3647441d48167170a2bbc17e90ff9fe6398c2ca8ff09faf559c425872f0f92408c73885990b2a406c81086690d0612a48128f5f170a2bbc17e81991fa2380418882d32a7e54da1acc3ab272e0d62619cb8916da30b63e9895b8ba61f921accb8506b210c447488af126e2bbc579871b0e86091c3b382810d86075c3554359985a58da11ac23506b2210c6194359846a0ff4aac823512b630cc1fe90c106b1049e0b081269cd3014c241802e86b30ff4a9c957903fe0c44b1d963d080a2e6461482fd00b70f8c02d423592b608d47eb884506b20fac12f87cf07fa203419683d31176194c327938f21fd30aeac185fa86b30cb41fe962907f60ff49388311185622ec422962f0f66198c33886690ca658d43e985d3200a586c1c783590fca39a44c48599242e511c5be5147a28e17eaa46c0eb03c948b689082e505da08e4b114fd7846a2e2a2e0d44f06d90b8e2a38506846b256c41088431096209c1f683ef0b822e24a8483fd1fae09949cb817b02f248b4ab791d1291a56c41718051046a084c1d4806d005d52369cb92a98c1a435a916d5091fae4e5c0bc8265065a3f5c1fe922d213204f41c3522d87fa51fa7ebcfd72c79170642588431712210c42583ed07de209c412882107fa) (ReplayFast.packedGroup 6 0x314c5ed840107ae092c17e83dd11b643a445b88e3086a33bc1888c2f1fbe150c41e81991fd52eae421902907ea3c645d58401063a0f5c68895c707ba4e6c5cb817529462f42688c3950f66211c42188d921d22324471834f086249c478e84190cc619a4821859520812eae78c8395108640a41fa8845108e2eac63c83e305fa34447318f1b031a3c743388f5123a23d72731c16b108e210c63c8bab05fa59541888bef1cc61d0c12393cc9a233c64814884317560f8c1ca87b31a223c6c1fe8f1d2a06194c3278c6718e631dc3e985d32536566a78dc847108631e45d582fd07ea211478e84192cf247448074d11908e210c63c902917560bf41fa88452caa0c4478d8fdf1f9e59e432e956f06f64a846885029908a210c5c3884710860fdc78c83952cce10041eb8b83286e2c14814939b02d659da814c395286e2c1412d875907ae236487488c911c648c421881d705de0a9c10d87392bda10649ab4f1990862c6a2c8c7b30b2133de254846483ff187c0ff41379e3204dc8144cef88323c74a8186350ca6193c65e8cef206e33da814c84720520c4281bc4b927ca05d487e5029864a39ce20c95032c4e3c7209bc84510862e1c0768f19026e599c42184012a1a52a2120d0291ce640da09bc84510862e1cb40884710865954b338b831086202409b9675160a59b4b329668826f0bbc42188092cfe59b409b9503160a2dd45a882512c5d04de4048843108e4e64b3f966d0e720c9441e883b2d061f3497e949503ee4d549ed835f008209041b7836d026e348418b828906f2018c0ea86c124da4aeab41c2ef160a2dd4128962f0e862df45a887150d8a34843b380b312d622cc9e8567facca59fab40c02b108e210cb41968117055a0e0c0864f10121d44b305681acba59feb348b04acfb1d0cb2955038caa540ab3dcf9d1bd606ac75d54298e061c3c1564d21897e3482220c25b28521102b3bc4191e3a3cbc32796749e3321144218b8701da3c64b3b88432cce1004a54c4191e3a19a4329864f2cea52a479c54298e72096c97e81f72851110639992fd0882597247fc4bf11fe3482b3cc843108a31ec41e86690ca63fc42e98c72acef3c64076950d8302528e3278f1ca72b141c24f8474a71f00fc01d821a9e3f528ca234f1d8eb2106441f4f19908603b49c78f19160a210c1fc884724e25954b33966b04a23c6c7318b830e864f3278cc0ed271e210c5828843108a2e1c42188471706210cb2a966705f2210c78c864f2cda59a497e965d00820084013802d099a427278cc251108659d4b3b873916ea134c78e883b107a210c404962f2a1a19d433e86791e423c0478f85d50bae06f49ca855313de27cc78c891907322192a86cb510aba12fca868d20acef49543198f22aceb05d45ba56738e36346c7f389632bf21f7c4728430ace315042598944a79b3fbc7f58435034a4f34474566f89ae1da2b36c64f296d398e41e8e62acb7517cb2d86aaa71f03b442188452cda4e3c5c3566d8302193c423884324e20fe4597966b000a19747f5817d011e06646fb566b87b22bb29c7c843108e2e0c0768843160a00ac421965505f24e3cb2e96688057009c015817ca71f060432788092cc21d5c41d9291271e3a1c7fa56698e860be45a0965316f9599e4218b2eaccb4bf4a4a93552cc7110cb2d566183021ce426191670e22044c130817ca65b1f4c996565f8ace11a2b2ed2fd292a596e2558464acb31574b2bc4bf0a05061e02e8186acab10042028beea6971f349a5565388ae3e82b28c215243d592e81984dd1b1d442e395910aac8f0fac685563d87aa342ab1dd56f221103b60768847109a2e2ab1bc07900e60c3ab1acf5b1e020684755562fa63a566c8c688b489f71c9c4a24235847e0c3a076c23501da105427d562d9d6a06ac6f2562b9f3616547cc4ddd9bba3abc0d58f76a1ff137c2ad5029a06e16542cc902889f743fc177962b0eb213ec9ab92df108a4e5c047832d107e1954327817f24fa042cab78386ac5743fc4218b8305f22c1287fd0ff2c53105cb1556239bce3adc0d58f9aac0b10aca1ad4351dbe06646dd5435832a06447074e75a86a5812739ce730b2639d2b02cf6b1d5a06ac6ed5435a86a3b4c0cc8db8a1ff105487f55af9c6239440d58daa9a6f35c469b81ab1a954e0612f832707d60f4287fc4fb25be097c19683d32ace22ec42286630cd2194c86e90ff273208cc1d49380a5bf0fac96f500783123b3a7fdd00b200e164c7fd559b8af218fc25c85fca36f1d048db55978c7e2572688cd11032a560e0cc8db6aa2b080c4b35395a72a06240c7837b1d954e56792819506f63a62731c6710caa194c7a9818b031237e44b28ec489f7210c731841509f534862ae85409a233f6c6fe837b03223b2a32ecf510cfa3fa47a8868328a634447f344fb89f6342cac184fb10860c449c78aed17062c1438d87430cba2dd432796388cbb091c6908d1f1086565c9ca8b512a2a197431d8b6a879f09941e7558389f64e8288ed3c5230e0f427f7cfeb031e3c6a731caed05fa2e0a27dc8431cc6198c88e95831cc6198c27d83c1271e46c41e08ff52a064a447434e639086398c327911d1fde560e8d89270a23b46c41884fef89f60f04731864f23c605ec9c78ff52362031c743c1991bf1398e7f78759234613ec1e28fef0eb20f0473182ef05d2))))) (q (q (q (ReplayFast.packedGroup 6 0xc441a94185811206121a9c24b07b220145a18b0716ee12dc1ff87432ce5061e09b8f1903e61f5c3ae88510f96201c07683530e6a4f241ab8959030e23b226ac4690a0d0d5e26a87d7026e1d7442887cb06a64f241ea873509a63c640f98e85066e0c44458871b0b6a1a3c43a824b07aa1b0c35581d706ae0a047ec88ad11521f7c48f90e9200a4034341879b1eb210941da45b591621d7409b8f1903e63a1418884d50fae21443e5835327920f5440387b312462dfc5838c99071e16d2491c75d026e3c640f98e850622135407686c5197630a2458c1f309aa1d7409b8f191d0a0c440768cbb173116d61ff8c5308621e549f488e689ab1f5c09b875d10a21f2c1a993c90e6a3c640f9880701da248c26a818717f10bae10c8384830f092c38d83d50eba1f5c0c3835d05d6075c14088b112ea45ec3a08b53288a5094a5a42eb864a3f7a0c3c9fd13f20f54192875d071e0e7c1d08357227643d4a9a945f0d56118c361875521364d540c385b50e822d4c24282eb16da1634b0f93850ba652144a68ec68b6b1c6c3d987d722f6510c4b781b9124a30cc2da85bf0d0d2fe678c813703e60d4c491895989aa1f5c3ae88510f964f241ea8d1a92471f5c09b875d10a21f2c1a993c907aa1cd42698f1903e60cdc40388ed12b21a3c5fc88749157517c225892290eb092c38d8b0707fe1d0c861917b12da25ac45588b305060a042a1805510ea56725fcc24b0e360f5419286c30d561aa495281d706ae118414088a911662c1c1ff896704060e2435f85c32ba92566476875d026e3c640f98e8506221f5c42887cb06a64f241ea873501da2dfc3628959297a308c1b094dd279a306cac584690ba612a480449598d8a1a24125871b100a1ecc1ff87431f4257e48bd8593096625b481490c71cad23b609b8f1909ab3a145774353826e3c640f98e850fae1d7442887cb100e03b44ac83d5104a2fe487e84d51a4e2bbc125835d0e360c943ae87b313f227f45a188ed07320e6c1a9917b1e421d0484c8d8f16a50d4e4b7896d123e22ac14081d706a6596c2bc836116ed3c864fd89f70e360ac43b6854f0a9a218c10c88a304123efa6c7d09b1f1a1214ad1935491db3f6481d8d8f21324c8447686a11e41349e3eb875d10a2201c3e5882521fa0f541888fd915de092c38d8d27100a2d0c58383ff0e863f9c3b395f912da12cc25a84b7218e2d4c5bb83b90c9a05ac30b4fe78d863f9c81b86a89fcf1b0c3ef86a919ee401226ac7cb12b22fe41ea914715de0d8438d824b2cb600fc0eb81f1050222a4458897509aa0d743b687670e7a201c4fe8b430a922d4c8ef84c90b161c44133802e89ab092c38d90e9100a2d0c58383ff0e860ed43b4879909a92fe64ac83d50f961d743eb8bf91fc23f9c5774d1b9a363f9e5bf83250f663f9c0eb8fdf86da513c7c6c2190711346e3ae87d71fc132ee1ff841b1fe53266192875d0fae1b147f3929b03ae0db24acc3250f961d743eb882909fe1c043828fdf06d2075c68d835d245a0ff44ac8aef1f1a0f6411c9061063201dc372495990521c4c38184ff0f6640cc1ec824b12b20a0464c8ffd115222c4874897507721db40b585490c2e193465d4d1b90521c4c27f88050eba1ecc1888f8d20660f641258d1b050222a445889751fce30a464c87430ed2135626a91949fcf1b144ac4fdf89fe1f2c3ae87d71fbe3f86a22824321353f7e414870109fe1d741888f8d20660f647ef8fed297e50ec7f085931fcd3f7e36186c518521af41ff83791fbd3e3657783d91fd13a163eb875d10a2201ca1e86310c5a5994730cb4316fe2ddc0ba8e6097f32d0c583967d16fd061eb21818686bb1b0ca2241f385fa04dc0f98aee86a7517c1b6844b022e16820f9d3db05f20bbc19287d70eba21443e588070e6e50f41f886310c5a19f4b3294a903ae0d4c0f9836b022e513c5fc8b7f0d8a0d74615c429085e3de25fcc6e500f60d7a1aec7b318561e4c807838904322fe21a9c7cb064a0bbc17c873707e250f4318862d100e5994a5481d706ba2dfc74295c106a53a161c782f90eba1ecc3eb87150d8a1a5490b89890fd23a14ab184a521360eca742cf8d1d0a165c8274f8d885a2d0c22b8f8ca9530a9c1b7825b022e2fe46148c230af2403a9edc2fd0fae1d74428861d287a2bba491c7b30d560db4361811712454f36261850509fa19b407581e5296d44eea6e84c3073e0e841ab90f52a6a517c355850308c6587c9c295450c9a1a1a819c61d0f664f2427f8bb517aa187c36284571e362f4ca238bbf242e434c4c48bcb1eaf1f4c89d4f21a06613748154ec79d8e3d5c0c48f209b17363426d8d8aa6431ac4b00909aa01b1ecc354900d0896533a94dd00d06be01ec03c86e49b1f363c7ec903b01d259324acc71b0d2a256447b88b112de0a0437b8766a44b22bc14150fd86ae596ca2f903788864d52491c9230b3d40a636287e11312485c49b94470eda112c2a384fca01f1ecc22b9447244a16827e7c5490ec93c6e3a086c50e2a115c2a494471297252c3b24f19826e03b45984e6387ae2c72688c1f72cba009cac44cef8e8622dc49b896719de45ea67fc8b7126e0aec3b38cef84064c8263dd5490261314e12882f9298e0ed200ac89f00292f6e361949497571d4435e43f58ba6167209bc0ed026e210c81483f5108a211c5d58c7b19fe) (q (ReplayFast.packedGroup 6 0xc8c3f485d50bae21e48b185f50dea45bc3b282ff0602154c48c886514ba195444548798c7e21e2445cf1d145d21e64048b2129022bca191c7b90e2e18844088999124a23344c989390646458c0e386550ca63182191c7b90e2e18844088999124a233431a863f038d0af601a80390b41071e3618f1d1d0906c607687b90e2e18844088999124a23344c9899b126e02e44cf88eb127216e417c86c301fe18848b18b2126de2c92099c75111761af41fe938881ff069c0c784368173134c3dc87170c4220444c989391332247c4cd89370af217ec2fb86fd09661bd425c863514c60e641cd875101721f4c3ed87dd107e45bc3b2859b0602151c24985532272246205cc6210af2134c3dc87171022264c49c85fb0dfa1bd437c84bb097203ec1cd85f7097a12cc4488999124a266c49b87ff114e071c458916f0eca1f841808423085e17542a98919122a222c43c80b9036203fc09941c78c76398a07dc3950f721c5c4088999123e266c49b88b713261ffcaec85b905f21b2c3ef87db0ed2166c2ce88a708b603ec45e88f50646245c0e3855301a20af2531c7b909a618d438b88111332249448f899b126e233488387511cc645bc3b287e905fe0c042a385d50bae154c41f89192272168401a886514ba4b5c53151398e72112c01c850110ca02940218a5d2272298a731c6c31cc5441e3dc871710220be44cf88eb133622dc202843703320afa804d009220d44ee17c8431226b0f54a17510781da43f63dc87170c4220444c989390af2413e2fb863529d940ee21b843907fa4ac281bcba526de2e82819cb8f205358c478f500f8e621ab2806c6350caa194c8b18c609f7f52545944e638ea2202473194551d0b2f949b78be89cc71d448b24e6181da1ee438b86211022264c49c85ed101e18cc7308e851f7e40347fe8e62a01b18d432a916316653efe7308e850f721c5c3108811132624e44ae8635201a3c747df500d8f721c5c3108811132624e44ae86351ffb05ac4ca4e858bda203c31987b90e2e18844088993127215e40ff85f70c6a203ca768e639e3a2e7c1fc831107ce0bf47f44e619ffa39848048b1f0f721c5c3108811132624e44cd893712ba18d478e8e631d0a2bca804c16b04be0cb4a8b4e6182d61ee438b86211022264c49c899b242e39849c08b1f101216d44ae86351e3a4016b328bec9ffb1ee438b86211022264c49c857903fe17dc31a88bb082a2c7a7f3c4052865265619689949f7f1ee438b86211022264c49c899b126e257431a8fbf11760bf41f3899f11d63f7e1fe818f08693efe38b8b8f0b721b0c31d8f209eaf58c46774f21971e2e9417c874326de1da42a48ba09e3f0f9ca614f19882a58e2763c65311753a161ca96312865398e38b8bdf0b721b0c31d8c3997be30e417c874326de1da42a48c369cc305ac9c087b90e2e188440889931272266c49b95d90b720be43a186c30ed2525462d895d0a9231949b7863b18e1363e12f942e9af707bc2344d2782ea566a68dc7410ecd32ee8968128918f0cbcae941378992193430b40ed826e03b4463884b171132661338263005d314e2a48666985b01740be48f98f7a1c6447c928e8ebf115c3de8689096e187c38c9217120e2514947875f09c9308e3e3935a97f340143418f58931b10947ac495987fe09441dc49238b2e3e5a487c7210d2524161d091c481db04dc07688c711d321345c248c7826e2e2a43ac5830f550d3e325950e830f178c0b440ed8fae04dc3ae88511e32061c076861d0c5a208c4138e63069e2c741ca831d286e21d41d9434f9cc60bbc17e82f9163a0ecc1a78aee918b0864883434f84b60a9c4628b7681db3c640768137030e0d3c58e8395063a398c43ac35d080210c443a88e50dde5572458c7b31ead21d621888e911ca24dc86393290ecd0d4e1fe95ea869f061c78c87d7026e1d744288b1d072a50dc1d940ed830e3c643eb81370eba214407682fd05f221d473183b311622e741ae83f3072a0c7427f8bd5069e0d4a458c2f90766398c39a84d306020bfc17e82ef100e1ecca408b1d072a24145bb88b106ba231c4c187e90baa175c4fb89fb226a218c10c910711460824a418d7a920b0d84a6e954491630c741ca825b06ba2d4c458874109722364487909b0432441ca3f846f01660ff428f85ef2735231e12d88c72462075c10c910727fe0aa2476c5fb0dfa0ee2466c7b31859232e2bb932a91631ecc476434f8f6622c41a785950b323c7c3f448b18f66232a43ac2fd026e2bbc09b8f19030e1f5c3ae8851100e1cdc43a825b116223344568b43124624124a6c7411f9d241638c8e630f661f5c58e8fd706ba2d4c18e87410a921d944b7896d11922494482834f0fd2165c33349238e32398c3d987d706ba2c747eb8b53063a1d042a4876512de23b64648925069e16543f448cd8eba21d48a387d710a21f2439b8b77163a398c99088c583ae48c41ab88c49163096c3eb81370eba214439b8f19100e398445688b11685232e46588cd242e2634a2385930fd122c65bf8f1b16a522b63ad84c90e2121d63eb875d10a20be41d945b588ae511a1a9c7d7072a0f5c7f0901483e70f5c91841879e321f5c09b875d10a21f2c0f98e85030e187433a86310c5a208c4138e6115de0d4c5bb824b0e360f6499081d7050222a41abc93921d243ca1a9caef0eba) (ReplayFast.packedGroup 6 0xe3c38b94ed107a19c433488390caa194c3ee832d070e21ac132939726fe01cc84c927d05d121ae5ca8bf517fe0bf48db47dd871e0ac417c85b906221f7c3edd61b1fe105ce0b982598c9e53b20b9c71704be09644cd8937072a105496f88bb187a198c33886550c4a30fc0b991b68d97105496f41b1802603b43dc81b10d961f6c3ee864f29ba21ac4cc8925119a2e94b1885f090d71ee49688ada8fbb1ee45d392d10be226641fe8925119a3b1c63747db8d962c9c32791670b161e8431586f90fb6535c46647dbab62130c39c88090fb61d44388945504c209745188a2d005d1f6e38b873910120be43a195d90b721da436185470a061d44a058b288ec32c9c37cd4dd16491b2e38b87b929da20f433886690caa194c32786cb0ec21be4ae292d107aa342c2028b948ec31c5c3dc85f1178a0cb42e988cd1efa260c42c95f12b8a0c442168ff08d97193c329883d0e2e1b2a37cc999124a2334202832d2be23042365c7b92ab20f544098999124a23345b1445b88b65712345c4c30ea21c422f8d2d1234a3c7a0e5c25f0e72202426191670e221ea441d83ca8363004c07681b10396198c334866d0caa194c3278c6f18b2318c2e986250a92422a0e5c7170396079c4cd8999133e24dc49288eb119a40a438b8b9f01fe3c742dc86c31e41072eb1881cb09773c7457941cb839620243dc82f90e8650cc25d8c352cca316c3628fa10fd2164c8b744bba8661d0c17c82b10f72072c46687170c4a594c408916f13361b0c49b8fbf187106c638b94ed107a198c33686550ca6193c25d898310b206c412f8258897723346478ca9065a18942a495f120ce1014608445b87aa3c6205cc7b91022189405c444d8e661ab2191cf1d2295096689a95c483cf1ee440892d10c4a2e7a0e5c7170f72260c42c81c99022071e3128b1e83631ee440892d10c4a2eb20b7c54f01a61da437a84e681f703ec33e86791f2903ee84886851f3502e69688adc802703b438b87b90c4215e4408899b1332264c4578937123e24e473084d3057a004c0b780b907320e6c07d81c70c6a19548b185f514ba06c45d041c787360e643dc86210af21c5c4088999123e0af44cf88eb132624e44cd8937115e222c07f83e705fa06c485785fb1fbe22ea0d8c2fd07ce1bf437a84b92c66176c8bd80d70d9655e207fcf1d171d03ee1cd8399072a1ee431085790e2e20444cc891f057a134c4c98939133624dc45b87ff0b720be43a180fb0d961f7c3ed8769215e17ec2ce863501f221aa05cc16f002603b43dc87170c4220444cf88eb132624e44cc8925119a403405c8f1d206502e607686210f721c5c4088993127205bc4cc8925119a403400982b1062203b43dc87170c4220444cd89370b721b0c05c82f91332249446689931272203c07f9163206e0f9c1fc8fea81ff0be44cf88eb01fd05be00980ed0f721c5c3108811132624e42bc816f21fa3ff431a883d0cc619c433485f50dea05cc8b787df20d610947cb4173884610bc7bf40fb8e8615e431086fd0df212ec25c80fa82df03b43dc87170c4220444c98939133224942bc88cd02de413c0b589950c6a19543299163272e2ff20b7c0ed0c420ac417c831102de20f433184051fe505be0768ffd01731d0c3dc87170c4220444c989390af217ec2fb86fd220d004e73080ed0f721c5c3108811132624e480480b903620e5443c80130c6a20f432a865322c62f9461b83252be1004e05c887907360e641ca838f0f7215e438b86211022264c4cd8937133209bc269899f11d624e448f921710121ffc445875111760ff40b981c70ece1db437a86f1215e004c06d843507aa2c240e587dd114e0c6c080928d0392570c0b781c5112e22620e5c7b90b361674225811725fa0d9c0eb95c303933c745f641c78f7215e438b86211022264c4cd893713321d44445839b07320e5448f82bd09a624e449687ff0d861b1436587df0fb61aec2cd859d08de03e40e481cb22c616bc0e341cb8e2e079c3b487410395079e2a581cb8c76071a0e4c05f10c62384191845a82e70e6c1cc83950f7215e438b86211022264c4cd89371332249413784d31272247c18082591162004c8b185f509661bd4a2a876517d24b645f240138f721c5c3108811133224942bc891f057a266c49b80130baa1f842cd859d0f2a124c22a844d01f21d9437b8173023621ec44088a110a6227410481e70395004e2f887b90e2e188440889990af2247c15e899b242e264c3ff885700be470c43188f111c2220444f88bd0fba004c3a0816f03921a2c22d88910b41072645391950202072444b416f8ffe1a24ae188a7038a0782009c7b90e2e18844088999123e266c49b9217132615e43ff85530eca05bc378811b114e168444b8013038a1d8245ec7b90e2e18844088999123e15e42ce889181f2046a3b0d5c308b509663dc86210af20af438b87ff0d8a1b2c3ef876110ae017c2cd88e108b61a2c0078013097609648ca487987360e641ca87b90af21c5c31088111326266c49b8999123e0af449c892d116e1ffc2dc82f90e861b0c36587df0fb61da42ce80f90ea21aec237886b0c6a195432991630b5e3182435c6c30ea21af41018743117604cc1fe804501a2512443183238d16004c43588a6836303b43dc85790e2e18844088993133624dc4cc8925123e0af426989390362))) (q (ReplayFast.packedGroup 6 0x264c87483b50f360c8418f895902d6571c4cd921705d220245b8966d167a1ee4391826f162e59945bc928f08ae1b242cd85a10d2e175ca08811a84db09441ed8625017209b459e94b702d60ee446c91db124a267c46688b1249a20ec1ca86c316f2525458b42e987b618843dc88bd10290726076800d039210043dc83db0e2e204c4cd893713262114174883d0caa193c47a889115822af465a87410be22f3c48ac25b23ad22e6312854920cd17c61ed87171026267c475899321d2266c49b88af04960bf42f8963307ba0a042ed917b086a089c0a780d7117123d648a88f5183d24563dc83db0e2e204c4cf88eb132643a448a899a85d321143dc83db0e2e204c4cf88eb132643a44cd82e9122b22dc12c48f58f720f6c38b88e1902622f6448899291730e7424d91328393003420081c891431f842c79446839303b43dc800d07b61c5c409899f11d6264c8748999124a266c45b825911220724329864f15fa22845b141c99e3a003407683db0f721c5c409899b116e264c874899f11d609641d5880f03920fe41888ad705fa4bcca308434839303b43dc83db0e2e204c4c98891133622dc874899f11d6096478e8afd1332232490b83ab1012203c45d81c915ea16d457f87332cca0fdc5788395063a48c421883b503ae0bbc12282a6914f160c86986752a0d22861ae88b08a17142c4a2489d82d64e6a44bc16b25e52246874893907b61884879488b80a2014c360486b889a28f212cc2f90e8625649e8818b0869072e310886a801b0034595800d01da09640e5864f1e3a105441d9503133622dc25d8b0115d22d34178937a8397203c0e583fb1a16105444541cb864e20ec4c98939082a222c7f1816b236219540e5488baa062dc444584051601222e18887ff160221ec68f8ae9169a1c94aed487b85e22ba243cc653236121ae31f916290771ee49688ae88fbb2f341788c1c84b30034076841529fa096225dc40515e509b631281b084b34b7c3dc93b7017220544c9893904be0cb4a8183d302d62dc45a681e78af258620e5cb712b362d320d8cb3d29ba2d9a05cc62116e10036076800d017104ce17c874308b610da05cc845165a211405c838f0266193c20a81b104da266c45b82e905f21d0c0e541b18c9e2114174838f0e2e0be43a181b08397101419683852a06080c9238b4e836321148f181b1169e266c1968385080a02dc45b93888363193c42287b91026079c1ea81ca826702e41c78717108a096420a84bb132624e40d88133183e0cb417541338c4215e409985790c6a19548b185f718021a2e0b593968363211438b84bb133622dc1c782b105f20c440d886630ce219543458621179e4df465a47db880a4c72345c98d1fe506c638b84bb133622dc3458bcf03620cb4a8a83848d171d0c17c87170976264c49c899b116e18842bc832d070a2654101816b0bf61bf420282ba89771ee440892d10c422f3a22dc18f031617d437e82be84b3211420a8258864747fc2a942e99e3a2c0a12cd2df04b2264c49c8b730c420ba431a865522c62d3a174c9952a0605acacd8b4e84b31c5c3dc8811289622e205cc8450f7202e4327825909762bac20285f084db1ee49688aea84b302e4327825f082a556478e83d515e61ee438b8813133e23ac202913a83cf1ee440880ff8c4a2cfa05cc0b901fd06c678e8405183d03fe4228b7281731c5c42287b90c4215e44088993133e24e447580b9082a03fc31a86550bee458c0b58bbb272e17c42028c0081ff24e407f8133932a3c74a81816b2c32300207fc2f92c720f54202843081731ee438b86211022264c49c8579108a097c20a80b90c6a17dc0b5917681731ee438b86211022264c49c8579132a540c0b585fb09722d3a009c1ff031e2572006c0ed0e2e1ee400981b1071e0e5405c8133001a266cae292d107aa2c9c07f8ada82e707341c440ff8c9e459c3d487a1039255dc584400d82e6193ca6e9167296e1e840f388bb1e3a130c40487b91076096407f8be925a2266449288b10d861b145f686bd0d761cc4354826d001909661fe89372bb216e436186bd19de09b48ad8ba883cf193c45d81c98c9e52dc404883b2cc105ce49b880918760c947398beb2bb216e40b98c750d86072439887cd26aa1aa441e8653226234a20b9d5d90b722f6c63a413381720e541c787170f7204cc0b9899b2b8a4b4422d841d085620f433886690ca6193c7be85d3178905ce05c8259126e0e3c1ca813329da20f433886690caa194c3ee832d2be22e541888c1105fa174c3ed413384be1ce4404868b04be1ce4404841525be22ec5288a4f10720cb49d2871107a6042c8a2918481730e5438b80b902e6079c4cd82e90c9e12ec32788bb126e1c5c17c87430ed2151c2dc86c3116e0ff441d8cef026602cc05b954117410ba638b80b9071e0e540b981e7133624dc61d8325039220f433886690caa0e143ee821910d507265d38f1d17d61d447ab41738e2e1ee40b9864f05d2266c0e442e99012485c1748f1d17c62f7c2da900485d324dc45b871705f21d0caec85b90ed21b0c2a38751026602ccaa080b7186e525463241738e2e20243dc8c59187618944089665133631d490b85b481731c5c0b980b913360ba4327832305d2193c49b838f082a0cb41c391a3132a1c1c43c91512b96114c3ee48798cea19f43ee42e9926e) (q (ReplayFast.packedGroup 6 0xfea25ec0ed101e0034428813304460ff40bc84bd065a480c4fc961d21ae1faca2244bd897604ca21cc7c707461ff2111c0ed0f721c5c006813311ea20444cd88af07fa203c428832d087227dc1e99397079a091412f822307f653543e383a32936075c2e04439801a2ddc076880f001a21441fe832d158246040b587b90e2e23d440889931272266c49b857903fe17ec25986f5097a342c21c83fb0f8e0e8ca4d93270ffa513c08586c306da05fc8bd8765224250640448bb50a8e1cc4280443981da1ee438b800d11ea20440b5899312720ff44078851065a2b0425e81e7087218cc406859c88730ff496f956701da00344078851065a2b0425e82b110ba23d40b587b90e2e20444c989390af217ec37a84b303ce267c475899b126e203455e81b90d0a2d4c3ad91550a76513456b85410872023c1c7935302fd2b5e1fe82ef08464d5c070910904812af61fe92030d0e151c3b48423084e393c7b48f970b2e1fbc1d383a51f121eac02084a721ea4b4a25ec8f502d61ee438b8811132624e42bc85fb097a1bd437e81e703fe267c475899b126e22bc40781c9157a116cb2282230ece1da4141849b01ae154ca038916957b1bd4196880d07fa097caac83d5157a1d9c3b486c30a8e2b5c34386330e72446256bc1b908720e3c1c38a2902ae042ca83813c95831fe4aad4abd85f22c1a513c621269d22e63109640844710145cc41c9880a300a099c00d16620724334866301da1c5c407800d10a21ee41118a270266193422d88131336267c49b88eb158222e4218838f15de2d0c5a984c30e822af430c4ac18f721c5c22d8813133622dc407885111722bbc5608d0b07f61f1c9544ac196a64dec5794abda2f61b0c514c7a10ff9289e11181c90cda198c076800d0266192c3268a2689af135c7bf4a2784be1c5c40788510f7227e44fe8b4316a6130c39c84fd0a064aec052832d144e204c4cd88b714524aa41e88619053a16242c595b3005d28a63a087eb288a1afc579820305f2491a513c9fd13f20f541f2946b157a2c72099c223039203b400688f516ee1ee438b8811132624e431a934f026605ac9cb8af291eb18845bb48b985fa2bba26bc3c11ee9088e0e4863501da1ee438b86251022264c49c895d133624dc3368663001a2ddc326822308262c1c17c91b716a5088e45c8b52839300340e48b30841b115c33341c98446083407687b9001a135c5a188f50c56072457948f5865a104c901939702f227e45a1961d22cd21761ea8d0b160d135e006820d16ed088e10680ed0f721c5c47a8811133e23ac4cd880f001a21443ff8223065a289c22d8431086a0e3c26b93971a16104c5bb817907f6480c9148ac089af06e44288a2709a60c445bb8a2907f643947f480af0cf235fc7f284d715de21745834a29865a1f1c45b88af15de50145834a2785fa59145e98a2714524e5c685841302f20fec560d61d157b1f1c86b443b9fe60f047f44223841a03b43dc871711ea20444cf88eb1336485c407800d10a20cb41118abd08620e3c21d841305d510ee3dc87171022266c90b838f08760e3c26987b90e2e20444cc891f133624dc90b8b77160e2c743a185b90ed21b0c2a3854916a613245608b7f0f8a1ccc35487fd0bce4b4c86b4ac18e2e1ee422b934d068e4cd42d0857716d910ee19687c707d64e04946843a957b097c17782f915e6298e209947e94bb181c86b4a31a69a33ca517c6c308961aa221dcb7716fe05e421d934c84471ee41ea83e513ee2c745bb81790f8e52bc0eb81f7269a2dfa106c00d1662088c07688f5101e00344288a2f1462116c196880d0af21ee438b8811132624e44cd88af101e07fc2fd81e70dfa12cc5838d0b04ca104c1fd949b264e1f1c1d1944f041a084c1b681d703f653545da8bbf0e624bc2528c49b0aa528be111800d145e28c60b59397160d28be00688f501da1ee438b8811132624e411181ff03ce20345798b430b3b52045a9445b87ce2bba111c0ed0f7223d438b88111332247c2bc899f11d6264c49c899b126e22dc00682f90e8616e43b48223145e05ac4fb845b0869088e3dc87171022267c4758993127207fc0b589f7002610d2099c7b90e2e20444cd88b71332247c4c98939133e23ac17c8743126e16e43b48a2f1462126c2bc82bd22c642bc37e82bf057603441118553123221942ce8132945f126c2bc82bd269e17ec37e82bf057603441118a2f033210dc2cec15302961672518c049008a0b02517c5790bf6079c37e8553057e2464022886493ef0f941f38b1d15de4e04598498d8f461ff247ac0ed001a1ee430e86250c4207245bb8b3113f227f45a18af308264e5c8b381792c3922f62a385da90771cc490541c9901e214438b82b105f21d0c5bb95b1166227e44fe89f713f62d0c19684c329ba459ca5b87a10b1605ec44381c91026266c4cf893711d616e43b48431086a1b0c24d822f01b60e3c0a787fd10ca572c48c83870aa60f0428495dd2c0909b637e824f291e147a0e4c3d507ca0f9c58e950b15dd0036076800d039210041368845170109b6136883d0cc619a4329864f01720f6c3dc881520d6264c2e9893921d243cc670426d9e3a09b458045f1833a38a2136cf1d0be20c441d5880f07f20f6c3dc826d102a264c874895902d62ba48d382f11fdd17c63dc826d07b620544cc891f04a2) (ReplayFast.packedGroup 6 0x2bcc4488aee887712ec212842f087512ee5fc842309ae1a0c82c83c120d5072607687b9001a211c0da845b10ba2664492899b116e004c5798aef048e0bc425d931d16a6158c3a6864d2a8202cc15c8203114e487c5b686c3116106d600681b52a56004a0dac00d0e5a213c42380ed13ee3f5c0da86790cc603b400688470026213c55e8a310e5a27dc0e48a2f133e23ac4cc89251336485c12f87b913f227f45a18c33230e160c1e9861b07fa1c1c21881cb05de1e4c3ca878705062b063688b7e957b004c0da8609001a1cb43a5911a836b0034423884f002603b439689f7039228bc4cf88eb146206d47eb8a3113ee0724517899f11d6266449288cd157a53945b64abd83921ee41e08c330976192c869843320de4a440cc8e12836b1cb485c81b510da0e541968c412bba02dc70641b584be4054ab7832d219646b41fe80ab036a10c2518c625168528be8598b4293ef097c9c083eb26da34440eb87b916862dfc312872325c6484c9a648918e4a4b441788247244a266a42ed2d121662ed2009c00d108e004c5bb46a3880225c2174c7e10b261a4a009c0ed05d2004a22ac6a31639045609d85870229076e0ed845108aa0bec1cd913c8fb34a3c22b94ce8d47571c583459b8da25112296c5d3116228bc2cd4283923e1ee43ff8689251e115c4bd87d90b35072e4cf88eb13322494218852d0fc5004e006884700262dda0dac2ef0555004e0068847166203b4310800d108e1ee40da81c9102a264c49c81cb001a004c406885d01da1ee4423872b0c4206d40e4881516a62224122880f07f6342c4c98939133622bc2b48af30d4618d433190af2cb21bb4577809b05e20a0a351c72b0e9a1a8a42ec013036a03b43dc8621001a211c0e48815132624e442e825f101a22220e4c3e5163906d6009800d01da211c0da81c9270222443dc8621102a264c49c885d04d61c3c384872b0ad227dc3319659296a021ca9e853f0f0e1b44a2649f78e561c24351c80d0d46583c44ac6d10f0d224607687b90c4220544c98939101a0034423888910bb072c5a945fb810e14fa0e4c0ed0f72188440a8993127220342bc800d0e5605ac2fd84b30392079e3a791b4839303b43dc8621102a264c49c816b144e079c006889110ba0f141e48635101a15a442394130226042c44a81c926aa583a44ad0431daa19f40ca8f6c90bb05ac00680ed0c421ee440a89931272079c406884710b9224607686210f7220544c9893903ce0034423825f101a21764448b52836b18843dc83d513ee116c0b592df07fa217468581b516a61d3425f915516fe1c74971899b1326485c49c8571144e312431a925a90db2f841ca8c3085bb2e741ca8bdc836b18843dc81e70c7e02dc4a1885b112a26740da8811085a1bbcb174013801a211c5a1800d108e2ddc0068847166203b43dc800d108e0b743918811132624e40ff816b133e23ac448884f101e0cb44368a3104be0fec00983cc9463264c49c81ff02d60cb44cf88eb07a6004e1fe8fd7002610ca448c00d108e2d0c006884716ee00344238891166127ee04580ae912303b43dc800d108e0b744368815132624e40ff816b0e46266c90b8891272e12ec3dc8815132624e40ff816b272e2bbc3dc8815132624e45798013234d2246396825f27020fac9b68d1102d6075c0ff8a3090db0b743dc89f716ee2d0c0b5872323c207fa296c6c305de1e1a16ec6250c42325a0b7c5032cbe1412099c25f07f50036099800d1709008697e965d008200840b742d58652462a0f1c7530d7505be013802d06c21334331909c8267078c07687b90e2e04cc1ed8813133e23ac4c990e9133622dc407800d10a2100412c816f0a5a2244076800d101e214409981e307b610043dc87171026264c874899f11d6266c45b825910160eac91487c7064a0e8c583886d07f24a146119577289e0e2402882dd05aa084c8909355225a1624ac3802f0d3646ba436c0ed001a203c428813303c610041ed87b90e2e204c4c990e9133e23ac4cd88b704b205bc58383ab168618aca6e83612a8a04dc405864d0eb65982296c7b9256e05ac5838b430c565374a5b81370a5905be436889108021ee438b83db1026264c87483b5049605ba448c31d163905be31284010f721c5c1ed8813133e23ac4c990e9133223244cd8937120e485c95b83b502e205b437b86fd04aa27ec0b78b1c90db134c40583ab101e48a43e38325074621b4b32935507f216242c59285184655dcac3944f224e07c420d869b0712019401782dd05aa46ba436c3db08021ee438b8813132643a44cf88eb133622dc12c9217160e2dfc1ae928e90af551429695b08f331bec3cc83b4889f1b0c21c416f82de00d401b83508727132430b41e381da04cc00687b90e2e0f6c409899311222dda0b7c1e3086210d43b4816f07220e4c2a6844e83c70bfc180886d0a9a1d8c94781e30726113e432885710e2214c04e844f09d1078e219834d0376078a436c4e509ce113c04e85c190a621b225ec76320e1088e2f093ea839f009419795d30426073c38384c923a504ce099800d166104ce0998223097a192c326832d07fa57c425d44bd826612f49cb84ba8b3b513ca4d44bd81da00343dc871711ea20444c98939044618d40b58a2716ed088e09983fd01da203c006885104460cb490184bd07a60f3412f93c52452)))) (q (q (ReplayFast.packedGroup 6 0xe5420188d911ce269c9cd8433031e4e4a5ddc17526d2349a5d6c72507ce48125cfc64125b52e763a79550973308cc1874b8f918230b256bc2f922dd196e78e865b2a8904ce09983d29583162c0be4a9b8abe5822517c401077124162c4858b19321c42455c72b0abe595a448ce131dce06447bf486d8abe12fc28047d9825a1f6242bc3ef2ab11f661c791288d470da40af836e8cbb0fbc97644558e8245ea21dc41725290fd63a886ba85cb1cdc9a842dd85f24cfa140c4a908d906d63e4872f0d6103b617c87430ed102a6020803f0d610086860965a80270384876400d8026003442788471711004e009880b001a213c42380ed036a0eac1ed80210ad21cac31584c32496140c04d828106c20fd43a782dd0c32022c88580a90b16098c031802e85bb0f6ca6e862b0e5615a4261850301360a041fa874f05ba264c8748999124a05ac62587870d8622c417243f58f722bbc4488b0685bb1ee49688aee8503202c14082838e9e4432140c5690c561cac2618503014e13f422594dd07b61ee414089991326247c49290e9160e2db4619845512b215dc2e9838f064a05ac2cf8619022e1e841b5829d06d90a061ed87b92b8a49344fe8b0716da2dfc1ff85770ba61f4c375831b063a2c74a4a87cd03ee1b8448288aa8043003442380211685072e2bb83f4804303b40da800d0026211c1ed8a2f132643a44cd88af0756213c407872305060fe401081cb05ba198c33a867d0cf20a0432e8423084a10ec7a8465d8756203c1fc83db15ae3ccc4b885d317950a061c785830c36133c05785c70b925804a27865d085e2bbc12582811fae075c1b3465d9ace3dc426e8f6e85bb215c0e5c021036a0eac076880f05060fe40068013108e0f6c517899321d2266448f899b242e28c4405884f02d60b7433a867d0c0e072c21184250cba10ee7b987830fbe3de216ec021036a0eac076880f05060fe4006884707b628bc4c990e9146210ec21184251fd23dd43c1868320c21f7c82c41cb8e460f6c3dc8971256e0b743cd87d926aa2f52010c1b501da0a0c0068013108e0f6c5178021132643a44cc8925109e1ee4351886d0cc619e461985830c361004381874f132643a40e58795076a092c577486d87560d8409b94e52a891a8e00680ed108e05ac200843b92e22bba141c0ed036a003442383db145e00843a7899b242e1ee439683090d4610ec14188578042004c09b94e510ad10ee20081b4850705ac010800d01da1c8c3a781b507b6004c40587b9256e0a0c3049550850703b43dc800d108e28c40da83db145e266c90b8999123e0a0c3cd87d900260eac427836116fe59747eb4283804200343a783090e5a03b439181b50026211c1ed8a2f05622664492899b242e28c442787b908020a0c21d86a38cf21e1c361928f158110ee0b58b8e85071cb4137899f11d6264c8748999124a247c4cd891107b61d743dc843108660ee495b80d90dee1bf43cd8795057a1f943f181cb0baa175c11685470ac60c0c02580450a362a6a010c00d108e2d0c076800d108e06d41ed8a2f132643a41d58013101e10ec01083f90d460a0c33186750cfa21b456bcb6d0ba6416c0c78f7290db100456b8b068507003442381b501da0f6c5188a2f132643a401086a30756203c1fc843b002653945b685d320b219a4341905f031e3dd2010c43b05060e54076800d108e06d41ed8a2f1332247c4cd921714620eac00987b910da15dc3ec8b7f00422c72436c1b5001a211c58383ff10da198c21d8283072a03b40068847036a0f6c517899321d2266448f899b242e28c41d580130f7209441da879b0fb22b5c626802119d52b5e4c990e907b609443cc872313361ffc2c190cf0c3612cc4a2874916a521b6006843b01da0a0c42381b507b628bc4c990e91332247c4cd921714620eac009884f0f7253945b685770ba61f6443683ff15ad21b6436802118512b5e1d58959083641ac334868320de063c7bf443b81da003442381b507b628bc4c990e902d61a8a141c00d108e2d0c076800d108e06d41ed8a2f133224944cf88eb132643a45188013109e2b5c21d864b0b061a8c0b58b990c3619e4381828295af03b40068847036a0f6c5178999124a28c4009884f0f721cb456b816b1732198c33c8c33050705ac2c1861b0e0e10044cf88eb132643a44cd921713320f6c3dc843103960bbc3c987950f0e0ed414182510da230a25ccc7b9171f53946194ad781da003442381b507b628bc4c990e90d472564583445b8aee4cb221dc8cd18362f2c1ff930c85cb1a8c5e541b5801a211c598800d036a1d3c009880b04ca442c0068013036a0b94132874f1016104c9cb86090e221df4a3f42e581da00344238a3115ae116c0da82650e9e004c40589f913fa0b94209939702f610ec456871110bb474c10991888877004c00688470e061df48a8964908750b96076800d108e27f44fc87b915ae116c42e899f11d6266449281b50e9e004c4278c330c9653948a8918905ca06e45c785d10d0e1e149359266971f1fa4361965085cb0ccc132903b08660bbc1fe821305c92b5e0068013036a2af6132874f06124994917880b08264e5c1728213231255424fbc1cd055106d60068847036a2cc226bc5690e5612ee31581c98986140a0dac013001a211c07687b9036a07242b4872b0c56130c281809b08b6) (q (ReplayFast.packedGroup 6 0x16bc4d344a5894a08f4372448f8792123c9b681ed23110bae3d182ea987b30f468f5449a71a552484d5443a142199488e43afa2ba0ebc4d2529fa53e3262a1bc72b03cd50ce31590dea85f56dc21943af8c420ebaa08c993214a37e25d4cc75221a2ea23ecc7ad125a24942d887d90fc9502660d90c912b1501e3a2863d105d50160b5959aa8031f343e58b7ca7f70e3c1c453db9352269c90b892527b53e8638a86c51f414fe63e894ab1fe13e863b38fa112de164c49291269217266c49b85b8907f211c41587cb001a2d7c10ec61d107e2d5ca8187cd0f8e0cdc3d687a316b62d744e789d316b22d1445d86350ca62d543e9821d2be22be210ec4b90e821b1434487170ffe576417c80b7080a25bc4b594c11f4223dc48588b32bb60e6ca0095c30a3a0b042a5821c907f1e8432786130e0e20fa9f4c82b00194f8e19c8ff0a7b71f444cb495792ba255c95153cd8eae14ea93bc08f24ed4ede39f86470faa20ba9d0c2f9236d4e7e047817ca71310249219392a6fb4e7402c537ba2da03b29adc64923514d562b48506a6a70e543da87e2a6a31c6416e534d85fa46da9a4c7d523814d063ea8c1aa67f216497153398fa220ba998c26311594cb6475932b85f210d2994c8350d1a2692990cc4f1931481e204954e91371024598421d843a226a625c297189519be071866f240e031298cc15d02454bde0d08ed0a5e31cac2b48786a5b31dcc04552d784ca4bc25fec85b17f94b16ae1921325c545e62818c4b229145663619158a0131d3c12d830920120b9a31bc63722f143ce25b89448cb7103c87941e7901a079a32cc6590cb54436405910ca5870f6cb3548ad901622b2885c80b22154ae62b19598a563101caf24cb181a232c2952c06528d92256394889490eb202c43a52a38f7a4e7a64cc7b91931088e325822290db1cac43642e5900e0b92947c7bd251d4a6e19795b2a5170744a3452878f624a8a19dc7b50675499e2a38502a4cb2c2c30f8b12a49f2dac3128b36a48f193c8b346e98dd25262916c07b24591cbe39780a8a4631b4435648a78c96229a916c0730ae5489612883b4a36f1c648db520387b62e2a8f0c3090aa9471632593eaa36b0f5c587434d87ae0d328d7c3d71625469e1eb8b1aa34710fc23351958a8e1e1a8c5c73f0ec9460e4058755221922563a58894a2b71c8c38e8b3aa2931e1c27e86c329cd39ce4c1898110b2429473951478e9a4d028a2d495297652b289ec2a7055607b40178c3f0112186289dc6890e3e44d289cc4c90c9a186a89ac8050e8e09444a2512996924dbc5b151278f6253d2883c92511b140ee403903aa1fb1ec438f8694a1e749e4864954c8afb152465243f387560fca2bdc4850b9d0a563a2863d106d0436086906e850f0a1c14a871087771a243d989a9134e269490b897b218e4a3c9cf857d0af60eec36481c303c2095c00a50e7a522419a860c625167942e6328933891731cc48c288b9005d41c612f94f8a0d7190c5905067816e192470a48b988c213f2296c7b30a590ebe42c88b9075e2052830c0b72689413e39480218f9a0082821d403240925e62bc8978a0771d6c17246678896199a5dfc74b0da21aea4cbc7b3177d25e631089790dd21bc44cb8810a06f191c99e41cb8f66072a819c717102140a6039831286df0c9c1b78105295d2f96261862f17ca40463d08612a01b00a40be5009abda0aa2802c2511ead3ff612d94ac9fe7092c1f08d1f23b20ed227dc4b509f525e63ff897912f626944cc8e729fe31f448e0497792ee3fbe87392389fbf1cfc91c4be1900620bc4d38be11349157e2af960e9faf44841c4452d8aee14b24aac0892c250d464aa835097cb1cd45f24fbf881e0f727bfc74b0b5d3de632392b89ee710343a3825127f12286460817c86731b1438a87d10f6626a44d388a1242e249434a83390fc53dbe4bd893d0be9228636286890fa220043d989a9134e485c49288a112f53d5e3a484b523293cce1f08c3d250d3c868a489a69e3f1c2415541c18e8e070278cc7290d513b1639682a89d0b1ea463084cd0c3539ce9f188109cc756c4ada86129cc3429487493489bf31d14a964d7fa6de4b0ca834d678e5a0aaa694c3e104961c9492748b9a31a216497b88b88b5f1f4c2e98577125a24942d792c51161347e1f093d69a230c7498c949899e71c544a24ceb81c20302654c2330625326631291ee8cb3196478e4c61865e502262cc2072b82186a626c40311ad310607292a0987f1c3c26684cf2afe00ba454d48b115130f68ec897091cf0e543e888e69877010401e8240804302a40104c39923e26648f74c37a74210549549638986b1f4460d4c33807e00f41b74c29ac02404260dc40717a5300eb058641251530067a98ec5032237e25fec99d23dd2fe6178937c97eb460c4ae4899aa9e494c2da48538da24dba190c321063e214c44c81e097db05d432093690bed2fae31e916297cb18bc4144be192f64634998479d90021e725efc46f21352f76ac2898097b718e496d4bd58c724b9c4bb4bd38e8e4572482c9050c3117ee2af85fb11552f3e39f871724092f2e1ed95c8977f1b14a2385930fc1265ea4f89928507202c14148e787c6265a2c8c4030fa220042c848d991b2239a3cec6fb0f3a25ec8ed88e7934e4d222c8c395063a0f5c47385910df71bec9fd48e787ae) (ReplayFast.packedGroup 6 0xbac3e583db08064e4c4d383ab139e1f444158353066e106c58283ad16820ec45b594dd2cea06045ba8f3d177619445a843b187620baa1d6c2510e8e26a445b92170e5a4a3c1d686c316a20eee2b1923c8763174c2bb87d8875b26a490b92a3006e075c38f872d04de0f543e888010d121d1425a913b128a09141d683b1054e0eec1848a44939f0bac3e883530ae2273c64a857107b6273e4e78b22999b1ce427e4c95a49a264c8528c948ae31f2c5af44f1ab2a075c2b4872d0ae21c1c2788696816b102417583530e421f443d68747048e26444d08203016a487c36187e30fc2243c34a931102a60e6424a8862939f1f2c5af8ccd05d60d4c38e87d110021a243d6879f193e26a44d389a5242e24444928859249a0f542048cdd2b7e4b44acf8ae116ae273c5ad938104be05ac4448b450e8a12e44b1874b0ae20bbc184914b08be02dc12781bd037610ac9a290bd291e1f8a66ec35305d6327c4d28859249a0f54204861d0f5a337426989d113aa4b44acf90a115c22d6c96f872d19f31d2c2474cdd88122cd4261835305d649343d692d12b3e2b84a898b5a999b0bac3e883530f5a1c7465fc409267932d63e88ff12796449a656c46f27d931e6a228c1897df1f4463c874b0b5e1af435d944518e6080c2378bef26de4fb46334c9faa220baa64ac4031065324620188fe99031f545b44c6d989e20d2618cfe91c1a0ad47e24c0d8302505412f82aa91c3092c20783b881ff03fc5ae42eb86a651843e388e105d6269442c92e30c422d72175c8e128c24dec17587c7181a31b420486412c0e1bd44ac4c0d91c24dec3208c0c983f12142bd9335276204ec8ce4c0da8c24dec47087c708124d9cb0386f512b22ea460649598c4242bc42d937891c323843e38b7291c30bac3e38b2d26f62384a3087c716ba1894a30835325c6264c85287c7277658445a788a716d123863e38b3f28c223844d288590f5a4b44a2a87c72a562baa470c7a128c24dec3e3916708123202175d28906a6518438e87c70f5a0f6c4ac82eb19ba238467c42eba8c20f6c1a9871d0f8e1eb420193df249a264c85290e911fe18d4175865b183d23fe41a88330dee395a175d46107b61f1c175865b19990baea3083db06a6493447f8993214a1f1c31082eb186123fe3e38b5d28c20d4c1ed924d132643a4852871d0f5a1f1c175840307b623fc37b88350c8230c69dd8cb491ff23541da87450f362fb465a42eba8aa1d3ca30835307b649344cd921708061c743d687c70f3e51148d586c318ca1a4c1758c310e5623fa618cc9517b63242175c7c70f464e34175944902aa0d6c82085971cf525664ac946107b60d4c38e94550f8e1eb43d0937b08065724926816b1336264c48390a51862320430d86150c3a327c3c19444993f1d3c8ca8b5c990318d4326864b237a46a46564c31a14a1e84a1983db0806327c61887030c364eec6404c9f8f4250cc3d682450e1e235430d8745190319346404c31915a4d6c6404959a5121f1c4ac83ff080630c24acc9590f8e2c0a4acd46106a60f6c926899321d24a2438e87ff0d121f1c3d687a104a24f7c4ac816b2866327c7ab9139197d465625987030e3a115c63284e50d864652a4fc72d27020fac9b6435786ae264a944c84728a949269248621251152164d49366a623228c988546d8c7a46a29b2c8010e8a12d44a288db13524d941da54698c7a53c48b154618f961f1c5c34c758e2a189422b8c75193131c64158c70a8ab1f1c3e5937b10562142a00c993214a581a5edc7d517b54ace3a987cd0f8e1e843289507090a177c9594bbb8c7a2eea9fdc73f10694dee3e391fb801a2d728b9c5790c42454a86fd37b23dd03c697780f10ae535fe32791b09a3f18ec8cd4c75a2e6314a638c7c70f962142632c625251e484c40c43538f9a0d4c3e38b7a98b70f6c4ac91d92b890d4e1a987cd16b1263e3a7910a875f0f6c32d4353875e264c8528353001a1f443e68c1b15fd25e63d687a11afd1b96264861a875f0ebc3e694010f5a31921d7c353001a1f44a0087cd0f5a1b944c78c5b16522bfc5b78747081a0ebc4bc4c5b8e7250043e6879f04be44645a592c716dd263e64c8b3a8dcb500464c87cd16761f34a00800d0fa2326437292df07fa316c9c0816b04be0d4c3d6879f2b521ce4a6e91190e962bfc5a58b6516f2117c46687170856204a372d40119321f3459d87390f9a5004006835319322ceca6e87a122ce1934594862b21be18d4261836102de02240be810b19321f443d18aff16962d9420880b718b6263c466820327f50d4e00687d128021f343aa83530dca32643d68c65167656a45cf8b6e98cb4b445734c5b8f5a1e844c08e73214a18844198b3b16de18d48b34ba98826342c1ad82ea8dcb0d4c00687d10f5a1e8c4cc8925082657aa1a9c00d0fa21eb43d18ba90c6a1b944cc8993124a42941a988328dcb00343e89401175218d496d87550f9a326468f8c5b18ea53743268c710dca319268fd401001a32643e88ba90c6a4b6c3e687ad0f42100c1ed881511ae18740b58b3b21be2dba5d4d401001a1eb43e68d1f25a21d543e8945523f62e7c5d451fb8f421f34a00800d1a3e1eb4a2a916707b647ec40a5455a80232643e68b3a9a3f511436187d10f5a1e8c4cc8993124a4294af588b107fa45743a28b4b23562d92372d1750c86))) (q (ReplayFast.packedGroup 6 0x49347d0841f2b3d1bf639f87d1133626644c98937124a42943b387e30846553a2dac5b50bab484c64c45c58d8a3f3a104c2eb0fa20d4c3e585c50baa1bf43e38af91836269442c82088f8f1f1c37e83530baa0bac3e887a121a218749718993214a306c57c46fd8dfa1f1e05a864916891bf62ea840906a61e843e391390dfa05ac5e547c7816a46ac320864719851bf605a863509921bf499a8ba90c8e31a237ec2eb0baa10241a987a121a218749718993214a553c2b18ba918d5175605a87cb0c82191c3248ccf198e229c652455f8f9a1e7ca40855e8b8b02d431a87a122ce19045ab457d926e10a43b344f192724b22174c7d107b6325215ed5a7255d082692a92e2820315f464540b5912e13c44e78c9f134a46349a7816b0f8e1f2c1748101272e4e042bc87ad134e247c15e8925135222dc90b89f3229602d45764101993e273c278889705d2082417583530f961eb44d2918d269e15e42fa86f50dda1a243e88801134e25ec080916312ba26a449b9217066e2e0c3628cb50eca1d9c34a85d501ba154c0e28869123113c663884f1193e1bf417487cb0b8a2ea461046fd85d6273c17484f11352485c3a589a71efe228c3d0889706a61f3437e8457251e1b0c90f86bb289a237c32590810cea41f42e487df06fa40b246fc2eb139e269c7bf84f105d21f2c2e28c7891471e841a987cb0f5a1cac2b4862b29ba130ca1995a922f21c845e446fd89e20ba43e585c517522fda278c75d05d2082417589cf0fa20d4c3e58c770dfa102462e84f110651bf631586fc8b8b17141f585c505d2228c3e58b749147273c4d4921705d20d4c3e5952b0e5a097cabf938125be527c0eb92a3150a33e22e2c9a705d20bac4e787d106a61f2c4518bd111be1b0c7bf8bc9114e17145de48df934e24944d49217251e22c45d994dd1791228e4d38925135222dc90b82e90f96228c5638ac30169228e1a9868905d61f442088721216e12cc3a382e90f96091c4d488b705e2268498e80b325722d4244bc2e906a60bac4e783ad0f962e0c17587d10f8e225c41787471752452a44bc8970f8e269c49289a9116e485c30e82e905d6273c3e58b7513e227bc4f989f50e962ea42d7914b16d602d4a6e915129ca2bb438192df07d6123a44bc7cb05d2273c4f989ef0f8e17b492a89a5231a269c49289a9116e485c175874b175216bc8a58b6b016a42e45768b51280a4e023e3c2e904121f2c59746fd85d208243e582eb139e1f443d090d129ba319c6398df90df33dfc4d344f19352269c90b928f0d862fba1d6d3db1fe10c8623f853a85d310241d68321139e0bac3e892db06a61c7410487ad267a20cc30e86251352269c4d293db242e249442c924d25a20f5459382e90d862bf45b88b3915ca1d2c90f9381232e13c41018b4905de02dc85e45c58e96487c35d83b1840632b21d6c321139e0bac3e892db04122ea4593432185d60d4c38e8209139e1f443d683211752511436183ad267a20cc4d489a7242e249417443ad9056226a190c2eb06a6273c3e587ad06420eb41d8914b0e3a1f443a392b1080e53fc5d6933d07aa187431290c1249e27144e38add0e96539496f872d091d0ec617583530e3a08244e787d10f5a174c65a8af3080e306c99e89a71efe43021d6c32105d608243e883530f5a1e84a6e862b286643440b583ad0762269c60d8af287630d4c17589cf0ba632d438e82090fa21eb449283b10b5e23341fe873d0e9653fc2158af308be2d321d6c7d115e61d1c9588407175a2d9c571874b2bae4b7a190c2eb06a61c7410489cf0fa220ac3d6841b0642102499e88330c4a269c5f183b129ba2fa2190c82b08360bac1a9871d0412273c3e887ad0f42101c60d933d134e187431283b121a21be462b8c550c96439ca72420985d61f441a983ad192a082417587d1139e1f2c1d68a4510560eac46f841b11ee0d4ca2286c3124a100c19b87ad27261f8c4d28399231a431cb3a83b9076e1bbc37e879b0d2617f401c8451158e0c82104c2eb0fa2273c3d087cb148a24b441583ab11be106c84d846f255623dc1a994450d864a3c10c82b1124a100c3e387ad0f464e4c3f187e1134a0e3c1cc839b0baa431c7c682091926460ca1988971791082641594dd02721714104875d10a108265408a8314fe014c64d86d70ade4414064886310ca228c48c82090ab63f32190ca2f25e60edc377825706421a525cbc7a12961237e17587d10f96100c5cb8837134a431c3d089cf075a2914492835317760ec446f86ef0e3e0ee4b3a816b28662d0246fc2eb0f421f2c1a987d1139e0eb42018a45124a1f3446f8cdd02d62f5c89c8ce31c1b19444bc4cdd8756438c60c8c2129ba192c5fb8f3d08ae00ac235906297af05ac5a896750d1250cc5828b4104a24d925ddc2eb0fa21eb43d195ea972f0bac522892505d61f443e587ad0f4657ac3a38b04948b100c4d393928fb3132495c43ad87b6100c3d687cb06a60bac4e783ad0fb21f343e8939307b226a44d39217124a2eec3618a4508521d2c90f9445119a1aec1018b97179211bc24293ed17792eee94788b117662f24a6e8bd117762ef4328855e948b1f44361921f288a080c5cb825121f51f66201959f07b22f5a1d6c2eb06a61f2c3d683db075a100cacf8b82875b0f543cf872d075a0c2412d874f0556520c10c82e6875b) (q (ReplayFast.packedGroup 6 0x14448444bcb8aba04c237ec5832a5115f63a29338883f1d44445441d8f5e1c5c39f87d10dfa15f420e841f298115f637e87af0e2e1cfc3e8954f2aca15f44d446fd8e2e1ebc37e95c4844b0be411280ec979335e46cc83791b19268612389a0978b1f0c86b4bc195922e145e28bc08fe302d43f84bc58c92229c5a64bc3a5aa54225e0cac9177b2e143238b669777191c3248caa977318ac2ae850697671ce4a5a4ba9901602d4a714ac9a7d22d6a22fc41108bd02ae05580b10e5a022a563c26b22ed2b0e39b8828951f042c9d446f782b24dfa160d04b1d02165c82c42b985821bdc15c4a8b8e8e2352542c5610d0d2a0e39b83ef04be4ef44144a7f8c4647ba522c18b1c2928be3c4915c91b3232446c48378faa191c41b49d98f1e204a4e7c5770faa1e72010c5890b161c0c01049cb8d1233ca4e3c0e3062d25e638d95f892831a2438e8941249925c612583e10806235646a89710f1e4fda4b8d15d0f1223524a1c717102523b642d89ab1286476c64844458d821af4222954290d308f40fd483f9c123db40c88ed48f9b24e485285f90bee1bd43c988368f97209498987668f3f15fc31c87d5259d1b2e094956727711b261f59381064e4d2caba928c8d4724dc8a245d7a5ce17e2175c3eb05d517560eb92a28ae3103c3248836894b1e6c3c9878d07b6123e2019403208650344094455a4062cc21b1c0b5007e00f41b6435b816a1a8a010c4cf098600821a9d1210d82129435e42eb816a0c9c619835a844b510421a42099cfe166482440b5841202d210ec9372bb102d610e8b2308aa0bac2b883530e3a02d41ed95c5091e175417580b50ae211541ed83530e3a57144c9848f0bae0d8c34487a1248e211c64382251815175ea5185d5908e332a247c99b126e1154175857106c60d4c38e80b50f4257642e285d5091e301a2ead2470c9e1b22247c2eb0ae2266c49b83530d8a1c741b187410ece0bbc8bd8455016a2f0420c825b28fd1156175857106c60d4c38e821d0f5a2c8c1ed95c5132624e41ed84b9080205d431f843b256d0d8e05a836306a615c438e82eb0baa0f6cae2899b126e123c05a95d908aa328ca518bfa88ab0bac1a985710e3a17541ed95c5133624dcaec8af908aa02d22eac21d1645123e1a985710e3a02d417585d70d9618ec2bf87cb02ea123c5fd83db2b8a264c20c8939107e17da247c571016a0bac1a987cd0f3e1d5c32a950307fa47a42478869172217545f948699e3a02d23e5c5d7043a1f2c05a46cb8bae087405a86cb0f972f9c22a8c5e8d97175c05a86cb19422fec3298f1c8d9705d41a985710e3a02d417587ad0f3e1d5c32a950307fa123c1ed95c5256e264c3cd893921d2475447682450c461b2425f87110e723c745c846c99e3a2fca2ebc21d16460d4c2b8871d05d605d462d45d5897e157469087390a76520cb06448f87c225c48ec924c88ab195478e443b8f3617f21e4c3c92789087605a821d06c7211c5ad435b891e4e0210ec7cb16be0d6c05a875d04390d6e175835b016a35fc1a986c506c64b8c4cd8937082a1b2c8f18b9108aa2fea20bd2d1234a472a1adc35b16b6211c05a435b8f960d6c5af436385d61d0c1a986c50f5a2b5a1adc2eb06b61d0c1a986c50eba02d43d682f922de087620a821c86b70bac1a986c50eba0eac05a87a30baa2d5c5798417087608741ad8363254e175a2eac2eb06a61b1438a80b50f96303c667841723624b7c41f86551786175c65282fd0baa24fa2ebc0b50f4646c47f1863502d6194c32a85f90bee12e42bf8ca08bab1d04a4e40b5841202d45b045c58e821712112c8052009070e1128271038607822dac71d22e5168e395856909fb130c31584fc8abf476c1da44718baa4a3a097c471025d123e24792de8ab300345b044e98fa64aaa272c00d19bd082605a800c82db003459a40b5841202d431a816d0f42459c3248b33041202d431a816d0f42459c32388a7166d0826175855f06a61c7410480b50c92191c0b687d10f5a115c3128c990b6a266c4cc8993242e241c48f8925214a4a3c95186c70d9200dc2d185d70812457437a84e909ca035c2ac88a713b1175e3d682eb0fa208242af835308ae189464c8999123e24942d1899b242e4a8c94786c90d8e264c85289070b6a1c7405a864910d200dc27484e501ae272c2ac45a38bae1f940a585a29147192459948698dea53da2afc7cb016a05b4324864716a2229c5b541db8fa221a20b6c0b50c8202d431a87cb02da2b1456486470c92338c4518cb682db0d4c38e82eb041202d43e887ad0c9210244bc8747138e157c5458a8f17fe2ee45d4944507ce4b4463186c32b6e266c4cc8c3d1fe6485c492816d02e2063c18f95c30d261f8c0ed84348abf271c4bc87470e7a0bac10480b50c8e1eb41a987c70e3a18d444589cf235651146708bc50d86157c1f38c65191d271e1048353016a191c32489790e7a1d1c5a486351116273c5d489c6939f304451d88a2938f1c743d6879f23565204a228c6f191e1b0c4e3497985d6082405a84090c92191c3d683530e3a18d43e8915d240a2eb44d389a507b6249442c8c99164e273c5a489790ea6465c64749cf978a38345dc49c787b6319246fc5d30cd5228e3d092b30ac6307a44bc3db08064812335c45719324af43354869a94a449a3e3c71d0fa21cfc36286fd25c6) (ReplayFast.packedGroup 6 0x1b4035807109422a2420189b19066269c4abc925127b0d743f145a180de01b4035807109421cbc54c8801136233e44f587d10f6601b4035806f00e227844ee89bb0d12115c2bc895d0c3e255c49e891f12f60d042d04cf98efe0fb41ea89dd138223b44ae49b18c5a26c44f5806f00da01ac03884a10e5e278454c83ad109a27923bcc8270ef126c64f5884d13620c941b1872f1fc126c63978a991362096c91787790e6e22b41f78cf90b22270267cca5314aa3c6c52549b180da01ac0378071137600fc02089e108ae3ee40ef89b099c700f40208ce30b2616547464cf3944a48bc4284ce3807a010474a8cdd8b2e420266ad0cd10260f845234cd1808e4a0a667d397065a46ac10c90dc95272a4c9178a0e99971a249004cc384f63eaa65bd22f159532ae389871d0e2e02a45654ca98e2e205a651c7232525327e0d2819d1d71326e6f481a11b6930ce7a483491eb92fc61ed91a69773099400c801702fe0f4a566cf07274e3ac2491cf891246393a55bc7c525f52ab61fc877e953300344e84a89871e0e54526832506c529de1f7877893af292c31e8a4e8eef4a7c45844a1894201fc4eb8776944328843248645156d288654c864715111dde3bb86491391283605a832510e9275e8d584a100fe28344eb800c943b00ec0208bb893af191c4eb4a0d894201fc31a8f1d141a2ab43248a86941b18d478e84a100fe2ab432391ab1539279e320863b156d1cbe3e4872e938f103c18e83df20851dfe05a832518651de612d87372afd1dde31a8f1d0d73003455644a180a6426a191c051009a1c3c38382ec80ab0154288832285af0124022945b1d82371416b8ca3193e35745f884a10e561cc489086b71d7e3bfc35c8ecb04f2288450e89c70d223bdc2798eee8d73038c65444a185ae516c4f387290d72128477b80491d822fc416b89e70e52448475f8c9f1aba13745068a7704f21a4476587791dfd12860248ec117e20b5c4f3872922423afc64f8d5d28b612843bf877723463b2c77f8eef04f21a4450e49e7808a3714a2d89e71dee29ee0728c9a93cf29ec77f89c713cd29ee53d8bf1193e357465182d7008a37140248ec1046e1a6434d8eef1d7e137450682791d96038c1894a7b97e2327c6ae80491d82516c89086b71d7e3bfc4e38acd14f61a4465591a31ddd2fc664f8d5d05ae0124760945b0e721cb435b8eff17e212846558ef7138e29ea5f8c2d70e661cb439c80451b8a516c8d18eef196e3bdc0728bf0996f516c0248ec105ae1cb435b8eff0e72327c6ae89c709ba29ea64fcca305ae01146e280491d82516ca1c85271dee32dc39c82a10e5a1ccc75f86b71dfe271c64f8acc996f01140438dc49957128424f8ef709ba3bba651c04904323b0264fc6910d733bbc29bc49f23450b5e0228dc505ae038475c80e31d960124760853706f210bc7694537808a371416b80e11d72038c76584271dd10b5e0228dc500923b04a2d8d0705ae1ae429b90ec938f271c3b18eca8d73030c04880930d710b5e0228dc500923b04a2d8d0705ae46e429780c0938f1d740248ec1008a37141658233138d326e2508bf18a4e15ca5efc40908022fc23e1d3c1016a0d7a3b0c93705ba2bca19cc63d0b69071e05a8b090f862cb464a81c70c6a1d8459787c916462ca45ef8b250ca22c842be8339185321345954bdf8fa20e544668981214a24ac60d92ab17be2bca3b0c1c70c6a1f0c5968c950fa202d4584839516464b6c593864b164a58449e588cc838f1f0c5968c950fa202d458483950f5a326c64f8b2f07ca2c8c0e38999124a1f8c3618c28838f4d740e386210ec130a63e18b2d192a327c5978ca3165602d458483e507ee326c59287d1072a1eb43d087e50ba2171c2e490eb16462cb43e8936f243e2c841be92c71cde2c9c2cb94dd1851328e5968b2f016a2c241f287d10f5a1e8ca25873f0e2e2664902892507fa101caf58af2993f326c59287c3165a32543e880b516120e543d687a10f92207c5918b29193e1f943f185d10d861b142e385c916565134875921f06fa090264fc7d11302429464f8b2723be32869dd8b20993f2604852960a99371f0c5968c950fa202d458483950f42326c5978b23119a260485291751642477cb058b2699371f0c5968c95016a2c241ca87a107ca2c8c5ed88cd164e260c8b38859038e4d723e1cb23001a213c5958c9b016a2c243e18b2f2896264c8528c9f2c222c9264fd3bb25aa2c8264dc0b516121f0c597944b132642943d18635192a4fec9a483fd080e2c948e68af2992b003459149098e3e2422649cc9320f2144483a4c938a2e144c8394c8f81a6443c63cd39d2bf9319e0718c66819b03344304c7787ce0f645974c7381de06fa638c84b169d31be0ab937e98d321bcabd4c67859e4a82051c4df0145318e073910898bf03848844c5781f2315a62ec0d710c1316e07b927298af052408d4c5580f206fa61ec0e1091130860b1964e9823003466849a1916e2682605d2372499301e0068cd497ff039c2444bfb868a0d1c7d94bf7895a47ca5f9c71723212fbe39295c4826704cc1e64be98e023ef25f3c3fb1a152f8e1f489ba97af1ccc369920a974f0bc417e8a3e974b0f6c40b4ba398c21eaa5d0cba5174219245d14ba597ae2e945d34bd78c822e8e0068ba2974b434c5d18ba50c8e00325e8d0911c52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb8c1ea89b50e5f1f44171923b0f72018400c801700361d1c5e99205134a1c74391885926ba18749258a5914ea16448278a488d63213c19682e30e5e1dfc1b183eb07aa0e3c3bc8993133e429447586b11482288c203930c8d631f441718c1b0d624eec51a472f8076010439784070f02266c4c99217214a2f4c3e893bb0faa2a54559886d26de214c53e86c3251e2b3a3c0c7b9007600fc64c92d10ef20f541f28a491406097ca99477999324d7430e924b13891cbe037806d07520b8c5208a2b0fa20e541f286b1146a4eec4d389a5124a2164858935d0ba2187461d46b18fa21ee4171803b008221b45198c99133224943f188cd0d864dbc51c458f807e010491843f38e561cb450542e387e648a41714339807e010439886b085c7294c1718a0313a224f43de8a9900da01ac00b806f00e2128419c8319143e163c504840307ae0c749fd89cf134a285486383b5048a1d5410c91ab01820b9a2c7c2e300de01ac19c831914a90ce61f98a530672295c171c33905c624f4917858f0ef22b4a2d0d1f11069163e54c806f00da01ac03884a10b1e25ac85285b48b1f1c5454c806f00da01ac03884a104b6274401d803f0ef20d744f3918b05de0aa439c8a81251e15244a78a97127242944ae872f158a1f544538ab486730b8c30e8a53127a4b8c4ee85a11326429438e89d10b1e1e04a2291ab0d860ce4238918314f11e0654c806f00da01ac03884a10b6b10249fd45a1927a294c171861d25c6264c85289dd153201b4035806f00e20c6450f84a127f6100c52a8a08867327443de8a9915760ce454942e385c624f452994450e3a27443de8a990076010436184710b6a0f94409899b132624dc49c90a50b42282c283854723161e0450f45a18d862a64036806b00de01c412d922f13ae1ce453c873f0b41275e917825b13a22a6401d803f00820aa417789e714f2141426184bf13ae2aec31e8a9293cf1cfc3b349d78076010428385050986151c259876d215e2aea2dac9d10f7a2a6401d80411406292439c8505098612fc52789d70b6a292a171ca5314c624f44e88a9900da01ac037807113ce2b4c39f84a1288a1b0c17189a929dd0b8e38a803b0082485c49b928f0eca0b8c5404a6387e648bc52bc8491449294e4ee8957127a077c52989e494ab09945314a5384de2744035803d007e0104037875d05fa0c647d18e530b32165c7d486751f4d24f61f9803f008224f44f049e790960fca4eed24107e524f63e286d30d5d245639f917a921f00fc0208ab68e5f01bc036806b00e212841f98a99105e1cfc9208ad28b1f01bc036806b00e2128454c899b132624dc852858f0e7e4d249fd8a1507fa24522c7c01b2a8a0fcc920806f00da01ac03884a115322ac43ea883307fa100c6678a66889b20ac4f38647155d0fce1f989dd0e5e294c4cc8925151224f21f9c35d15320fcc397806f00da01ac03884a10fa2294c4c990a510660ff44cc89251336485c4ee87af0d121134400890f0fc2163c4bd831b2bd5294e1f9844d0e4a1cbc3d7881307aa342c3bf8cd493bb113454c83f30e5e1ebc407882b00da01ac037807125a2264c85284a1272615f41fe840313ba166c42849dd94ca333c548444d87e61cbc54c844d13630d7420e444d93ba00fc0208a1f136211349188a1a889b26c44ee8a1f089a2a641f9872f0fa201b4035801700de01c425082e925b608645048a172446099445680c09363277450f844d07e61ca439589b114160d7423849dda45e2a6441583f3101e2142226c72f07e62a6401f8041142248bc552841d0d861b142268aa0936332dc50d472f87e62aa43dc8a9900da01ac03780710e5e288c1f392d11326429487484a1136209946488a68936326c45c0874f15320fcc55487b90e5e288c968899312720f9c39289dd14fa257455f952f152a22b43948acf06ba31924eec7b900760104436910b152a492455f49b195320fcc55487b90e5e288c39f835d2a3d1cbe1f98aa90f7200ec01f825b245e2e0438b872f1932204c53e83d52a651cbe1f9922f17021c5c54c873f04b601b4035806f00e2266c4c98937214a168625093fb07fa475a1f9c9eb0b420fcc52b89b114a61cbc4ee8a771422286c52a83f3143e213452b4a55953201b4035806f00e212849f149dd94ae1cbc2d083f31362294c4e08a990b2227745504a538e5e2a6401d803f14a6280c524825b245e1ce41548a7714aa0bbc5358a469363295c39783f30efe0fb41f88a091362286a535c4032965295e54c882b19e60fce54c83f315aa2aac1378bb914d616445568a5697730fcc6718a57064e104c54c85a1150220ac02088510b462ee2671c3f304de0cdc5f343f38b42341c4f5806f00da0fcc19b83a903be00fc671839507c63eb2671c03d007e01041ca8faf1caa209c7d8859913a10fce4f583f30efe255e036806b00de01c44dd43f38f622a643e8806d00d601bc03883f314920fb452c840309420c944198363134e0e3c4ab43f380da01ac037807107e635e44dd83ed153201b4035806f00e212846718cb5109a299a6bcca4d07da297a1f9c26f07e626c61928363071e2a6420189b099c700ec02086310a0e19b467149b180de01b4035807109421ec454c87d11361341e39789e099f31dfc52445a193e216844e8493d8f622a643e8893c93bb1ec454c87d100de) (q (ReplayFast.packedGroup 6 0x10470d84e11a790ace2a487190e9212d403580710d5e089426985730672255c4cd8993122224dc3b487650d860acc28d846f07e90ace2a48719007a00fc15b82b3056a3d5c68c8d2f1a06345c1bc83471a591f1e179955e84931eec819422586721e0412482248f031abc4f2472f832e06a475542258d5e01843978ad305c6290c035806f062e1d5c4ab806d007a00ec00b803f008202fc2028655108a34841d48ad515020e5438c8fdb1f3e397c7e98d7d1bea0d2426e819904491cbe422895705c61abc3ab872f170228fc1ca940f2a32299a397c95707ca0b8ca25899f11d61cbc520839508620ff4a81472f92ae512c4c990e92b8e3f9c4ab83952a3629a235cc3f7271d1abe00c884713f1170620a9218889b0b8c5d382f913fd0f76196838c867300644fc42859926386c70e850f1c31093605a94c480c3006442186b880631d342b1864d29bd0066018884b003100c6018806113d64ac46838018806300c44f2424985f20182054c03f008202a435787132bcd076626f8ff682330c747b94031909a00664f882e300321d7439f8285089a07641f983dd146e0ce451582e313fe43344cd8937115e485c1f489af00d61d7403783130e2e00f401d8031007e0bf4a8f85db0f021b0c12682490b1e28f40ef90bf1ae6394c22895ff0232170219cc75d07e60b8c4ff80b524520ce45208a3d0d8a547a1eec1d9065a0064142844d07ba1dfc1b183d5071e250c4cf840705f248d22c7c03f0082403a1eec7c7050a010401d80190e2e1cfc1ee82f3089a1cbc30e9033133624dc3b4854728ee163c171806b002e4d9c32480bf0c6a19046908a8c8f8f0f7400c873f050a1134315872f8076010445e85068b1f1c5c01d80411352269449b88590ed240cc2a3861d0a0d0f7600c875d050a07641f98a0307ba54844d243dd80321d7414281d907e60f7450b858f142a45d450e8a0e8b1f00643ae828503b20fcc1ee94dd142d0f76320936683b3006438b81d90b1e0f744e045018e721c5c01d803f0082086ca1482ef0a0a140430e85470b7640ca2c7c1d90b1e255a1eec3df09b107663978285089a006439f82e3008228b44ff81d9147a243c97e8a4114561f444e341d985c628dc142844d0032076451592290f8e29020ecc2e3145a00640ec899321d20c741ef82850e5e27fc39c875d00d600ec01f806f08120ed412283dc8e5f006438b873f05c61cbc51683e1049648ec46a478185c600fc020876724c21b0c8078a3c8e5f0a1422680190e2e1cfc01f80411a520bcc2c78a4719aa4fbc4cd8a65126e1cc4af386ac889b1eb43dc87b706722a821f9c2e300d600ec01f806f0e72097c1eec31705510a161ee840713a20fcc142872e87e70a1422680190e2e1cfc53e87d12a9e48144d283d507e633e2397c0191932264c852954f27f6457c3ea8ab30c82192455f88a7152911363d787b915510a1600c9229050a29241f989a527f6457c3ea8a710c92190453688a714e50fcea908018850b0a144d2885919322742142c3dd003220ac9fd915f0f121f541428a9d0c4a113431a871705c601ac00b80bf14421d4caa0854721bd0a1614286350c8219241f98a9f17862a1a1f9c3f3151a4dbc36186d308e22ae21f9c285178627221eec28500320b8c5198a371932264c85284092a9e4fec8af8a410c6a1f5451c86410c9228ec5e18a34850b0b8c1f98a33146e28b464c8993214a0a14515923b063a0f7c00c82e3146e32644c990e9214a1ee41ee954f139e27fc5208a39121e28f463a847129e628d21f9c0190e2e0fcc358c3db09b10fce1f984070032297c64c8993214a266c49b915f0faa298417c85b9236e1b0c9b78a5a8b1f006438b873f05c648a43bf83d509b2297c53487b924761f4490244d9881a21b21f9c0190e2e2964206886d26c20f5467c428585c60064914923b2a9e290200cc85300321ca42c740198032018617189b480331cbc3588a1100321ac4550806d00d601bc0388be3048e1d1c1f9880100da01ac0378071249a25044cd921700c2136485f89ba80c349344cd88af07e6091c39186b1050a077c52640198e5e0fcc26980190f02203c556401980c2006400b801b209d1e0635882e3146e2784203832706c60e3c05a803d007e43841ea86b118160bc4508472f807a00fc39780b50f020fac87047818e5e010497e83f30e460b8c3c0893d145a29943a384070f6e48143e8922914d124f61f987230d620b8c91d886d146d1e061ea877e8e5f0fcc39186b10e5e1e0449e894f07b64f7a4a7c72d129e0f54abf825f07ca291a4a7c6b1127a1e043a3872f07e61c8c90287d1109e27aa49ec7bb14991e0635882e3146d1cbe358872e87e71ac43c0893d10a629bc1f9872f85c6101c51b43f387e61cbc38e858f15411cbe52687bb129e1cbc4d2885910221874925494f8fa2213c554493d8f021ac4429803f00820fcca2f8a110efe0f541f5893d0e3a2a8249ec2e3146e2a849288a5e90db094454547818d621e0405a8a6f06722a843db82e3146e0f9c17884071a52302c52f838f064e0d8a3c0c6b110a6213c3c048538d622a923c0c2e3149a43344c990a5155230d451b47798f7218f4924472f85c600ec0208bd322ba28cc3a2886d14691ac64f286b1109e27ac39787790efd1cbe3c0872f07ca0f6c523478185c628b42c88a2a8ef3) (ReplayFast.packedGroup 6 0x13746ad485387820fda268c09709a1207615891dd0ae51c7e6368942841b1c7c10645c58e2a171240cc7b922e51f3e47a8b8a8f871cb480445bf8e9a16fa2c7c70d0b1d089604a82248f031e94030477f901a4b5a222c707088915c63a285708ebf1ecc46544fb8f6213ea01dc1410075132e0728882807f132c01f475987ce2fba3a4c0e327b10cc62098cce822b0cc408a4727816a4c221b4c0b506d10dae05a836a8d7302d43e742d7808e0b5a357c0b5284d102e395914884b3102c12c4691816a4a1a31bc8c1222517ee3ea8f788b7f12fc2fd458f8e0a39921a6c31d06990dbe05a836e8ae7104483345398e0630fa298c71b29a9146e401875e8a331ec4acf45018fa2559227dc7d12ae1000e0a3800289c702d440e411b816a52ba04fc71918a500ee07b811a800f13740048871013e001c007803a891f435c616448990b2431c18e94990dde0ed223dc4190eb24d5a226c3ef09fd0fce3ea848e821f0e341c2810f2bdd0fa61f68d0a86db1cd488c4363802e05ec38384c910b90d2e0c58dc286733fc4929944686271c04381853e85e7065c0d48eb285c735bc7c984dd1f110ade1f684fe856705440a787e4855b3bcc2888ef684f3065c0c98dc484cf3e546f485111f21037e2ae92270262037ca2b4225802e09a442a421d8a7214c438841df853e0a2c2974161816a0db2077c1592b4a507a066c017226246ca061c033019902a65be8b8b17064ac4582409987ca0f9c56c4071864a0fda037c10b12a101b63d787bb188d01ae3f7805c80c305843e1405b81de1222020c08927e2505201fc267017a026201ec4872baa1acc2a0403b8072137424992ac80371c0438482ac80331954243401785c626d435789e50032006c3bf83d5245200ec05a8cab007a005c0208a0914ce29a497e95c514ca08744cd401985f20ffc01d83db04a2006c05a8cab00324934409878f0f72489446d8937154a2a843a180a8807b09bc00b801b00c22ab200cc01b1326267c87488eb076a10c418d838f06c5005e00c89f9082a540c00b82e300d602fc02d801b016a00f401f90e107d64884036806f00e226dc4e4840508f5016e00d80b5007a00fc87083eb108e0b8c5d3844d143d00ee03089f080370184171806b002e00fc03786af12ae0894061801b062e00ec361805b14862b4c54b8a810b1e0acc17c8ad1144a077c05b8dec80b7006c00c805b001a29ba02dc03b0d861abc19c858f0566016c50f8a1b0d8a2114511405b80761b0c2c782e30d5e0ce402d8a3f147a1b144228a4080b700ec361858f12ae016c1798247044a512c4cd93ef116e1f6c548405b856600ec361858f05c601ac03786af062e255c030803f15962e9c1fd805a80771abc00c803b001a2a9201dc03b12ae018400c8279001a2aaa159c2e300d601bc357831700c20fcc35c42799216512a01dc2e30d5e006c112895700c2290c51f8a3514661eec3a0951f13fe0fcc1fb85008037089400d8019001a2a1a00dc27905c61abc51f874112ae018452187bb0a92006c2ed89fe80370b8c3578279147e15243a0806114861c8c25a806b00e2089426985730672255c01d863500360adc4cd8911126e14643b2846f0d860fd200dc957007a00fc0208fb71d160d1c813801b00da01bca31401b867201044ab803f1f6e00f47458347204e2024112806d003601bc03883f51756121c1ba95910b7d00ee17186af04f228fc2a4806b00e2089426985730672255c036803d007e010403788bb00763edc7458347204e0ea43fb8379175500ee01d833911760b8c3578279147e15243a0806114861c8c0358071044a134c2b980170186255c01f82b7133624dc3b286c305662eac6f8838303563af215bc7230f76204c40884e110a50ace171803f00821b0c348886a80770b8c3578279147e15243a0806114861c8c4ab87bb00d601c411284d30ae601b401e803b007e010403790791b423a447dd84e1068e0d2440c9035133624dc1d4890f0eca1a4451e42798566138c19c89570d5e018417182790a922b4c1f490cd133e23ac45d83fd108a2e041ca8ba7086109e603586af05c601bc3c0831300e208942698573002e030c4ab803b069622f413c82b71a790d2e393824700d61abc171806f0f020c4c3a484b500e20894269857312ae018401e803f1a4a399c7d28d2306960d244b184fb12da266c3b4881315a5138e3c086350a3602dc27142b38f021abc0308a1f0566289228dc33912ae1abc030854915a6287c3dd83e90ca6193c558863715750ade01e803b007e35146ba8d83068e0adc15a8bc889c701ac35782e300de1e041898749096a01c411284d30ae6005c061895700c200f401d803f0082386c69e8df11b5e146c6fd851d09c609e41a4834b121a4d1c512478190da1e0245ec6af00d601c411284d30ae6005c17180c3007e22f2436c06b00e21abc11284d30ae6005c17180c3007e1524159886d117b02dc6f8486d8d5e21b4171806b007a01bc18b82f91ccd21b64ab86af05c601ac037834710da0c5c17c8fd490db21b4357806105c601b4035806f062e0ea417c890f15a21fdc348900290db1abc171806b008201bc18b82f91fed0ace2a4871900d601c4357822509a615cc4ab803d007e01043ff87bb0566204c408885309c23edc1a48e8a90a700f401d803f1a8a0d246ba451b8076))) (q (ReplayFast.packedGroup 6 0x2b604480ac88ef141c01384c508ed307e7f58f51032a3b0a0fdc1fb06d5302e04c8aed07c62c6a0fdc1fb06cd2fde192836a97df223c1b54be39d763e740d08f1097933d647ba84291ed12f0e0ca8e2c975701f45d54bb980ee01cc2f54bab80f217aa5d4ca4b1d492ace55b8ab3154b2a940ca81891e492e9e14c923e955b0f945974a41847229024a0c29f051607344a04aa195422ab25d1c089091d2e56942942b24292a7e54f9019085a3f725c7c703262d2e363808f1e95ab20245c74ad385164bfa3f4c7390a051f9e3f387890fd12b4604980c688472b44211842f1f012b467fa84251eb52b3e20a93a486cb0bf417c8b8c85430a841b2457b85f215ea54eca9d1c8a391c1a18e48959b052ca334acb9f2a378c28b8f8e958b066c0cc8e10957f1c5ca7487bb128500e601a80390066350a55dc1930322384255cc8bd0a7500262708008956f2adc0c4818f1dfd2ade75481951e8d2ad60d08eb295671d8c5554a6f9bd63aec0d48f8294db29bc5364a919522378a558c19f1e092aae5558189031e3bda557c1991b652a865509013085a3f52556cf551eca10a47b842f39b7e0bcc7714aab9e8206547504aa98a2e40ba536cacd14da37240d48e96954b3a640c78eca801f06240c981951e7900260048aa50072219443884e12bc2003c9564aa590e251ba550c42b085e3f9254fcc2b08563fb254cc04715312a766198345068e3d2a54ace01032636e2540ca9515012a660228db4952f3a8c0c98f38948301345204a95952a062c0c48da6952b38c40ce8daa94df29b45378197032636ca546ca8d1bc52a4e6d58e51034a38f2548ceb303563e52546c2f31ef52a2e0c881951bf91db66ec8eab03563d6a3b5c76d0dce1daa544c2fd05f22e52543d24d0f6e4f8253bc14914ed2a066d48e3d032238ba53fc19903223bfa53ec199032238ea53cc1911ab929de0a681411d69050e0a181511c6d29d60c98dc694e706440cb8eea855f0abc09e4a1989be2862354c7330f8a1aa23d3c7a7070d0d5605a83550f5529c6196890c94df3a7c78381911ba129b653681a3031a067c6da4a6d959a062c0c48dbc94a700445298189031e371250bc2d925c100460088a53193500466e48e9703563c3a005d20f0b2e002c0088a16813b4df404e4a6b8b32138459a40078926001a4ecc3e104961c944ec83b494d305d449c90e9261e42aa292d1df0c5a1492533c0b52859299643691648bef15fc31d85f694c7096c530c7330e2123ce3aa82e4828b04149d5411f828a03dc1a2811e8003136c24980d70aa6246448b88f310de0004af0428985120a642974a5f804602fa446c6a1111a517252dc2cb23f929663ff8d1092b71ed41ca895a87e70c741eb87bb07e5295e05a92f48af70ffc1eb857a8b6347ac219814302a216c2529c18b193d293e03c9028949b372c78081911d31292e0969259031206446ea4a499f0a13846b64a479e5a390c1a38f12948712642ee4a4181c601fa51fd03909be40d21c5c04f00a20e2a51ec051046e01fa51dc5b7071108362a4820c84fb15942b0807e84ef54c451d827704fa361a51dccc31aed244e05b8912947319043248b48946f18e431e8b46946b1ef434a4a038e7e280a519cea70322375a516c2d924d61c42515c7d126a507ee19481fa86af0d5c5d243b984a210341dc4a25863a0f5c1da4a23864a0e8c0b04a21820a05fa47bc7b111ee249434a87e303ae0e3c1b44a1f9d060d1c7da4a1d8e7e092c17e840307b2522c45493fd12d659ba1a0c7c1063a273a19fc75504ca104c10c93970662474c04782ec867b0cfc19e83411d050cfe72d833f1f69286e18e8cca88f3100c8ae90c9273511a612e8478851b110c234420581d60a3404582049433035cafe448987be122215ec4b70e7e48e415e89a88de31bd43788f6e942f57fc26e945886c709949cb841306460d8a50ac7c50f552846399920a8f370c941b443b78f360eda507cb4f16d246ac58148a984961cfc17e88a92c65282ea2680de941312dc53f862329c1281e12883db0e860be438b8cff11b6266c91289eb8f1e250a36bc117071e0daa108c2110dae487a2bdc435243a25f200bd36f233208dc10b84850ea6222c4f585c70af604ec0ad88bd002e15124cfc717102e266c4c9899f116e43a447582589007200c8794a03896e4aba36ec6dd29292806044817c8d2f0f6c201915d134a431c42c88150f1e43521a8c3a3064a07dc1c4944f02c1049e8968126806f00dc01a8a011432281c3df831d06a21a5a042c08512411a5e01b80390f7e1a5a00bc01717ed27fe00b8ba893f3005c5d149f1802e58821e4c017079127ae00b8c1e93cb005ca2149e1802e44f24eec017228d22e600b88b893af005c88e49d1802e31824e4c0171cc5271e00b8e84920b005c48249c5802e39a24e0c0172c3926de00b90f4936b005c8dd42d5802e0b522b7c0170add1fce00b87f2935f005c891488f802e223a443c017110d258e00b929892af005c84f4951802e461a4a7c01728d5250600b93f2927b005c9ea490f802e49b2486c01724dd242e00b917e91eb005c90848d5802e440a465c017214122f600b919c9107005c8c4486d802e4612435c0172139217600b9114805f005c017407f802e01fa0ecc85d03b23ffc26e8ff883b313840ec485d9b0a360c26d8d8090ab) (q (ReplayFast.packedGroup 6 0x75c1b44a0787fe281a75ec5a90b4e3bc275dc4c927993ae642d899d2705328e3dd8ca29d6f04b49e14323899e1334191802e889f113c16e4eb5863a1f0420189ce9d674934409872515cd3aae225809e94b31eec52c4d838faa360a754c7c52991049e40681269d470fbc5614ea18806555c41a4a1f943e405a732c3f707f20ca40f68160946f399451b4e978c5e56ea745c26906660752385c70b0a813a1e40587030e0e130c0814e559e0a06847574e3d9c7a39547c04e659cca405c2178fea9d0b396c78381ad1d2d32de1c58cb69d03050c53b8e4c959b08ac0678acc9c9f3da472783471e9939be11d81f8952f2a5c7858f7d033e3ad2370ce6f1c2a067c6e242e5900e2e3c5c682e521d91b7e37086df00fd396672c8dda9cfb129c9694e77894e23ba737c1a31c291e1e38187070f0d38f672a8e3c9c2b385479e819d1dd134367a28efd033e3432734d06d1df6067c7a144738a7611cc0984e33828e05340a98e329ccf0b1420d45518996009c2a84e65885a10ac7ed4e0f9fd6383c15a8fc69cc71e149cc4a459cc606345224e639e7a065c6eb4e559caa003c753819b1d3d397e38287090f0d396e0d081a71d61396678181a31ebd395e3f781592bf539560c681891dd1394e0c581891b7507a60f481d4952f4c6c54b4e4994fa36c253ccd7114f234fa160ce151dd206447c0420984120b026b6d05f20b616547414c358d8a1a42448cd6d186a2242235c1ed0f35082610485930b2a39f21cbc46d08d601f4ad641b3872e06ca722c0eb27ba4b7427b4e3d9e1e067c75c4e37967e2cd458593e3167538be36186ba9c471cd40e44e1d8fd61eaa70dcb1717060f7c5954e1981d65052621c7b90f6e1eec6214e119a16452a706d2d92a7907ae0f583689a631c9469842e7842a0b9a705c7af26e937ee39f8bf49be31cfc7f785fc9bd7513c6f54a1b900a286a6f6c40327f537ae19283a31fae308a5eec42b08422f743f24de38f72250a4b8c7170e7e25c26eec72512e12766863885913b126864d089a89b8f1fbcaf44a37946e3d6a6dbc23925952f262168bc89b5f100c2038af29b5709740174d99a83e1ff26c6cbf1038d362e40591be9b0b07b41ad4d838f6e53fa49dc4b912760a526c0c85b0bf935fe6f481a91d7135ce3b88d729afb1cb48d04d79880e490c60d4d778a061dc43884d758fa2100c18e910721610f7619683dd070d059e0b391ce87bb059cab7956d10ba0f722f8cefd0be23d126b9c77b0e2135be74d8dcd03223c0a6b6cd6d032606447094d6d9dce065c6e14d6b9dee064c83445458e9a1512256c4a90959358632084090de9128e8ed84a29a97013402981309a8b085c0174d439c52062c7a2495982fa29b2185c30b061a01fa37ac68d12b2269437a9606930f18844c34d3d87fe48924c3d18f102a264c49c90a5130d34c638e8ae69a53009480642c7a4d20b1a26ac4d50a050b4e169853c9a2b28341fb44d589821352689c5130a1e3782162c2c505a21c42557d6231a523bf40c88e2894a706946ef4a338c36133c4e3401194a600445198195155d342625f92689803300468a8d09034e344a67fc10b275532de4e88386956b33fc65b87631569001e06b8006903b142440e471f8e7e1c7a087c7a9021d015624680549a5f50d46ee40a381ae028a164c2330591294e0b58a52950f1c745434d2d8c7e418250ec7191439343e0a094789957044465541438292050a446c23d11191b8e2f0834e83eb1b8c0fa40cd871603323e5c7c90f95270620989c08187034c061405581ae0152482c80b120934367738f3b034241ba600cc01031e066c6864c019a620634687472f98021cbc6db81931bb134a60ca81991b8534960c781991ba92f7e68b818094eb10145ef4a6f94de29cc53a4d239a463fd264dc08b1935226e200889a9a473a1c7a94d199fb20d1c7d445cfa5a658042e74d17901a4d0a688c13724d2185a63cc0d718f1326e64d90f69297252c34a44db89b642446d284dd210128de7b584291eed108e2118fdb204a109c7b5456d8ada28dc5a4864316c5021e9ff95812bda021c25f903a9a0f0b8416c84ee9493457c8b589e6897b41a425e8ff485c729241714d03abda2ecc04344e19b16137c270902689b7340c6ce84db1b41340e26f84e120f132de7ce8f5b0ec63e52524ccb7149133fe7808f110ec63c225c9d057206a10ac7ca430785f20bf45c94305860e0c1403f4cf99d0239dc1a18e5883eb07d45084cf3a92e1da2100c7150e362b9a0fdc1fb0401311e6798c47031e06547524cf39e1a3adc0d08f9a99c735846a581a11ae1145e28b908299ab0fe41fb829d02c12f8e5a28b510c422d2253fca7f2cf52ade55b8be2999f1c5c38c8b408b771c5c2dd89428edb1db454595831d95145e28b8e22998748ac9e84aa5954a58d2256c4ad0a0d32de26f84db1ad514fe5dc81e48a6f14dcaef853e995702241e1817c993f4b0c56d83e7165d326e39c828f0e21324e39c82aa98db1ce412e82a898cb3b64705819d1e6131865a08ba98a922d42526c2cf0a790a5e14b88c294972934525818b031236da525cdd9033a3aaa1a5cba914960d2c92c4c538db601fa623cf4503123bf2093c7f1024d30fe35b838898770fec1e84c359d6e06a46f34bc3a972534c5824a7f94fe2f0c6e34c33ab624602615c2fd15c1) (ReplayFast.packedGroup 6 0x230e6548b3c8d671d1c41a915d106e2f043c48ad716d518264d489a5126e21649c19351170518163fb87eb1a050e063a9853a86cf1ee45e742df901601740be8095011e0a5e5f48e7e80e3022c33188450fee1fac319880b0c3a01c416f85832a1e088c43a85592a1257dc14b86090702123c04a808f0d660bb453a429785361f5c3618455193e18141b392fd03ae3d749628b4116a20a5c9ad460585361b0c70d8ba911861b4c9ad8f5d16a211c459944559b2639ec81e9041001640fa16fc0710cc62114361861d0ab20b7c942860513f61152302c29b0c0a226c273469b9b2e416c741904d0016415a304c80b14663872302cc0f0c110b7e3f58633053f29744eb40718cc61fac319807110ea0a2c5d18d148517254416a83f680e3022c33188450fd618cc40585590516181c5d180711c390a2e1ea87f70d8618cc405861d0d360fe41fb8e6505aa058470e829f051616242c586050e2200bc09a8c1305be27ec71e42df92ca0b7c9934c1385c2106a34dc29b13e20ff427389a50c12216460793810d361802607c8c3265e2e0a273c83522ba1f542734ba38c0e345a22ac4550536386c46189c791364fea461c9a510b21804124d0330492205e3dc8b0e8d374be440b429b8e7e1d145a6408b811618cc422880b0cc61fac3fb869b174657b45f4829b0e061c04405861b13ae1ea42c1836b002257ec03d91e70d82426c1c18a751a461564602842305f22eea34dc7f70e061c044058cab0546186c39d83fb0f521a6c0b0429b8536230a304c9a510b22054300c2971681022e319880b0116180430484cf0c0a271c70e4c0595e62bc457d83f316092ea68da8b22852f2d7c5d48b8281170a5c31987eb0cc6022c42287f7101630145d1c6071745301630d89d70f521d547ab4ba98e3226a44d2893710b21d9464c8ba893f7191c273c649168d13966418c8b1952321a045c80b13f6022c88d8c8d294e30b443542978cc61fac3198cab0c361ea443a863319561fdc331861b0f5233544058d830e120f4c1fe873d052e0f5442287eb2bda026c361861d1cfe0044afd939700e602c475483eb18fa30142728ca70e46310c40a84b51336241c2738549170930166028c0f1706304c6748c1905f223e2609c7190faa20dc52489a905f2485c9478c26981f1ee43918471193248144cd87d5126e339c16e8c12980b30146078cd9194a331c08082f90c864002602c72318862054902899b0faa24dc66282dd180931f67778c7d18fe269442c8c83a6ba2d0263fd35b106e31fa63ecc7d1906190c6424cab9016181c6558e1c9eaf106c35a8384841b4d9c38f89a916a22df45af89070419360e15189fa991b0a844fd4c85991631f46418c87190a323438e87411b053cc62498f6a9e13126c7ab4acb8c6a2b2a73bc3d71e6112be2ae84ae9be318e46f844a38e8e128a72dc7471e111b860b586e091d3210c4744e23831e396a626c3db189935d61eb8d7497fb1d0c7b748a987b222a2173c75505cd18be3178e22841f1d541074be189d639da4ffc62322c247043c484b70f262ff42fa4941864e27fa378c6f117c11bce02889408de31bcc378499f87b6267a4e0c58b13812a7e0dc8a9e9edf0ffc8a04f6b89ba035caff91ff0ab53d765be83db1651002e249800a9eb710247054f039016444276ac76f0eea022a74dcb8d04362e3c8aa81fc95a31c4410e8ad09b7336e40cf81931e0536e6756818d1d3535be6b78db91bb606747564db9831606246dc4097812e183c0bf4eaf80e63a069bf8ace95633a0476a8ab11d5d385e012801d004609844ee4a739c2e29cc7c14f598f46552c9454f538322373a76ac193031a3a72740cf6d1daa06247974e7f901613249d6490d921a0f4a718c7d1299a1f9270fc6310e6a5962690c25f25b9059e3fc816693ef26341c341d383a627da53bc72b101a13141358d768297054c0a58e7e8287050c53b42a3851e0a8c3884d03987e1ff249ec5cd00a624f2257c507095e340c6904cdd8f42172248ece9519ba425228bc91d0a2d344e25786bc923b143c2898e1e8d9b24743664acb9a262b2a53bca771d02051c7184f519ea63d44847849720ed3d5e3b1855a9ea712647a94c538932314a7aac84b0c653d4e249849b20fd1b6636c86bc9ea3125424e907a9e9b4ccc16481d498a7125482346d98db2314a6f9c049008a37ca7a5c25d121d3d26095812927824a9279dc25f0e6e2e345c787109e73416c2d58ede9dd73bac5f54d79872a1f446bc4f318fa20e5418e84031cc251421c5c06700ca0ea41c54bd3880e3bc48538bd28947103425192249e3f20043a3824721693b6e2d385ad1db5252e38a894a9be315fc6f84f138fa6174c893485d871a0e1cab6885c9e230bc45e34f09880e2f4c89b921a957309f455c4d4583c650c42408d449e031a2c2fe4ea1865a3a82779c5690e56140a778c40723913bbe0068c8c9bf71f5431c8dfa999300346644eeb90b626ac2be470b8c7a1c2a476d4cb0ed2026c25992668e1712e447642e784c60b9a36dc74d015657b4385447d88fa1b640f1420f841e1b6c35e4ed98f5e1f8276bc60714cd3a8684d8eb7271923b6476843b1d41329e0068ca69d874c848ba4ec18afa313c9d14bd78fa22f4a2d4d05320a216a476b450d880624dc45b825105f203b489a850d0a8507de0fb8bd69d7f)))) (q (q (ReplayFast.packedGroup 6 0x2c8450685911619115e9dd8b4e86772d743e887af114e1802057c63300e218742ac8663109e25440588b5f170e2dac2e985771682200432395111a66423483e89a70676137422b8b1b1b462df497e9603015d02c642780b10baa17dc30289a510b2326445146058c8e4eec5a345f78f7225442fb8b3f166e2ccc2e98ec117ba3e622fbc7b90e46326496685f68bab213c3ec803108de18142ea869b8c8e2cda2eac74d0992254464c899b1326485c85286470812306c57d84810baa02f4435821526621dd435e45d590162e74571816b011e3ccc59281e7110e1ca419995d30baa2d92302c9510c0a2cfc59b840926f224bc27446058f721c8c99e840711360cc48a540b1966a2d545ae86470161180659a8b451bf2313c8f745f7968e1f5465f44e58c822ce2266c7250e462b7225ecb2507be2c4222ad3a326ba4e0c644435f957a2f9a057d5ed015d0b1ea8e8992849320cc9b393930d65050e89f85f682573924ad7412981822db431d8b76818319043238b62811714f407182c680e31874319808b049201c459e8b5b001a2d6c5c18b81022e32644cc8993123e42940e5814316ce283406040718492022c0388633289e198c4058851018202d412683250c0e057c1af838700f20b7a060d44f025604a4ab380730046162c37280c100210b5616a962d033206546e042d5a6063e62124c08b00e210e4319944f025604a4ab380730046162c89c80c1041b198c00841438c6a19342be8b4c81631c8c7ad408b8116198c0584101801a2d7a058c8511056187478e94ed0161022e03888450ab2022c59e8b8316b632644c990a52c222d9c9dd936f1699022e03888450ab2198c319880b0c3a10e40a185830dc6088c09d8d990f461eb43e287ef05aa08341c2808b08120922045c40926de333c0808b510c92022a080c16b0e3e2f3c08086490f2a05ec95b8b20841b04ec1fe820d04934dbc1248b4116be2d445be84570c92152483c42498492264c852935b07ca2c32106c20d288a106a106c85307fa05ec68583c922964dbc10682490e3e266c4e2929b0c92485c0eb8b4516964a8c59942d58276160c867861b099a133c01782d5070a0a2c10980c685ab160c30d870707061af2106cb4116a2192410641438c66202c038861d0cc621142ac82d50c0e050c6cc84390fde1804085813d00f201cca0a84551b1a0f543b0860488ab10e43eb84bd08aa226c2038d0b180912f6204843907ee51148a592a1062e139469184bd0ec62b147bd46018c66202c3038d99021610e44298383027a01e403994150c021a6c2098d8c8d37214c18b8605946e191c5b583e5162118063eb869b0c92191ca188b4682870b5440581428aaf41ac5924143828627dc21c87d72a461fbc03583a5065a0cbc247889b07ee2804b128095011e11541608c9f0c92191c9b68be9168d050e0a184390fae3d444298dc7131a0e2450a83710aae181469782db0c01181642986052906319c10d8c0a8c0b29fc73a822f085639d454c8a91153a2c2c1ce854f22651806697948318ce1a6c60f821b0c8e0c1a16ac2d508721f5c4058e5714522634372861b0e061c1c30089f1070a0a2c44d83f714b6520c5c78c9f08a918061c1844485ab10e416a8a29074a0b7c4f8889b07ee2ac471e8e23152e2ea479b85971c810b7e55b80112ae62a945598ab485ab202c372861b1466133ca918011070e0e2416d80c68203120c4d7408b820241b2038c6330c3a1b0c03882df0cc6303c4cf8ccf011620ac0068b5f14a6266c49b82dd1e3a2be2045c6c3133e198c319880b0c3a022c4a68ed70d86513c319880b0c3a0b5430084c90c0918064cf873f12a229d43008df8929b1cfc4a88ccf0252559c5278a450b1644e4417894d14e9303ea2793ea95af39540c781951d3918160af8753187e14ea007ce3d1c463a140078e9e85bf18cc40580710fd632ec422866302be513c56b860505be303a302c4c9064e18141c486b50a752b5e319880b00e21fac65d8ed700e22b5c319880b0fd632ec4228663181f0b54405815f289e0e1c1c4821908352b5e319880b0fd60d7c0398cbb0cc6513c3f88607272e0314008494d8c86253459b4a7594ea2d1a522c96f148a25b253acb51169e2d143bb8b3294bb45b44a64101a0d23a248318597020118064d2860110b2294e81987b90f5e2d72527c9a7134a2916492885904922e1c5af88b116d5267e5c08b3d17062d6c3bb8b6692a31f44640476182f2556468593a5149e04f2359c7d5182d1826264854117d21c2473f447183363a12145c28b053e069c0cd81af1b910a7e1458a451e1e068c6f4428b85160a7c5298f06853f063c0cc8dd0851729147c0407180e21b0c30e866310a220ac0068b5d166a2d6c5af81350f5e1c6481983ab23621d844cd41359e3a214441580b1801a2be45918b5b133e2d7a057c0af0162008c039813d0021022e5c48b8b16da2d0c3bb8b6080e318cc03888a70c6601c42648663108a1fac2ac808b026a0b7c89c889b0f5215d41c086c308de1814369812d0516191c3ea8833233e16ca145cb3716aa2dac0efc47116c904d63f5829e8117022c331863300e213243fb87eb101618241fc83f71cca0b7c435828b026a05840ef83808c130f5442285590c661fac361861d174627c489c83fd09ca27048a544e58d662694304885909c9) (q (ReplayFast.packedGroup 6 0x15fc79049278c8e19245db492196e22e1432d8b2a92271ed4486c3951c61230e25c8df0917b25445b687d317111f2e29881d70f95208e9588b14903f09846d547dd89fe5132330c6610fba207c0c78de70b2a379240fce290b2a389a3eecdd50b2a374a330c661031606647a185951e891986b1581a51e1a165478544f3952613cc6d8818b1c8513ce0cc818f1b5113ae27984eb0e211756330852c88e311c42ea479f8cea14b2238c6410c8e3382007ce3d08e2003a3cbd39117bd16863a384070b411bc6396911a864322f4190802e8dc741b483185971d111ace3a993352a0e12149d7858711791a36320895d10b626ac9fd45f38e7e4ca22d4ca890fb915be20183d7068114b6038884300e2213403886310c5a201c30e82070302156444d881f0cc6212c2968b3916e22c9c5ab8b73143a164444c8ae5162659945b7452d9136190429681750cb62fb47878f3d085615d4af48f2c8a5b2c7c59185a91659081e03886310c5a187440f8663104619e42ac884b104e14b42728b3d166a2ce459f840927f615e43e887b3134e2694378892d231a0c6c9a7816b040e0f445388b368a5b1024346825f0be62dc45ab8b730fa2553ca5089a9134e2dbc483891f124a1b242968b1316c64d4c2b786c316923aac940468d881217cc5b88b5715ca2dcc38c82fd0fa2553c44c8a491352269c5b786c3126e247c492852d269a44a22f9c4090c8217cc9fd89a5231a45a42ba90d68c6747c4aa745f396b62e042d4c7d1180515be242825f100e04c489294830cba0f446338f3a847301d411c8c0c8aaf16a476d8f388163160c2e48139016113c65b48b3f16ba3b0c5a744e78822244a239d1dd05c228b21a7c8352a9e19245a7413581ca49f2038c67900e1040638b918a816308442b7407180e218ac0588b7516ae4fa43158b570c3a2ddc0808b2707b604d49ae4101820204d64c990a5277658445a490b916c504064b492e326ba2b945b783e50d922c4a058c0b11056040430e80b1069e198c423884502690d3e058951b105618743318847108a47ec3d7800d168a2d6c31f871714a6454c4cd85750afe24445aa88790b8e452c2378d2c816301c430e80b117162d7c2bc834f17da2cba1a7cb5f17161874331834f170e21443e8847316a2137631e8eea88e71cac25f874d24b61dfc8cb80b322962bb43a384071342306a1a7c84f17061cfc1a7946916a10d3e42786410af24cdc5c18b6b1fbe269c49687d509e225ac39f897702d626a42048753232e489c576846f122a33bc2d986c3229604b410782df1c7902c6038862b0c3a156405884730cc615e41a7884f09ce0a6c51c84dc89cf19045ed868d134a4cdc5b38ded1649137644d932888e701c42ac80b10c561874331847310a2137451c857925ca1a344d2845689bb1cac25f877f22961d1c2038641265111ce427847314720a6c34689a5106a101c0c9447397b61ee499b8b670e7e500481940b18c3a02c45918381894a2fb2058c61d0cc611cc5ae80b10c821ebc3e892e521761e5c2f983810e5612fc3a6877f232e452c57087251e3d11ce2368b55109e2d6c38b9191266e2d12236c7d50afe18e43cf84f10f761edc4c98b0f16b225a43648ae087032d14760919107ce0f9438e8ae1161e0d5e3648b58869f19045f692e51659081e2e985fb1f31064e19f914a81632d845ae8b5b0f5e40cc4c990a50c823fc204fc13b127901f605a8327121901c630e8071089601f441586332c02193c0808847108a228c236899b120e003475d8192810b0f6c1ab407d80e218ccb00834f0c3a01c4319807d0ab2580422582070cc6027c01880b116d62e1c5af8b51010a1d7a04fc38116822dac5c38b5f17061d7c4938929120e262c04f88b116a2103e36181e28703228c2368993214a266c483895109ba0e04239840f0aad1376264853b0e7a1d6c6d7915c87030a6c1c0882e840f01c403e820688e70a6c41a915d17761f542394207909e198c30e86330ab25804225889b040e0a6c273838193522694483885903260e045a08b51013e2e0a1c0c8a32921064e59a8b5b013e2d1203ec0712c0218cc19d807d07022544038844b0c3a198c26e8b6b170e2d7c2e9875f0c8e3e6449090a5125620cc0c9845a89bb01f41c086630c661874058885088e72cdc04f8b4688db20445298cd6870301f403896010c66112c5b08b4307020cec5b6438197121ecc5c5861d18721d7a03ec84f00e2580431986e308961874331855900fa2d045b58b830faa191c20488331352241c04f8b51040f13241c0407d80e2198c2ac96010c661b8c319880b0c3a081c96986072cc628a403e89d713e2395c1ea86b313260b7c852961116cd081e319861d1146202cb00832d21ae548c50a87ad040e3164236881100ee01ec4c9847309ba429414d93a507fa139a451c7170e462cf23cac3e516151d869cb914a8dcb12642ee920d00b11ace9c188c28c031d3c8f045f7870617322eaccf50c7633b226ec10b2a1e04f219dcb972a1102be0cb8ece80e302bc4238070815f01c431980af109e1564325861d06762d7c5a088a716a213745c38b2f141a164458d44dda77626a448884b50e8a1924a87846f0a3e02dc19f8b0486770cec45384dd167e2ccc20486491d82382c1f2915b099a4bf458544dd9932264c85284570fa2306c9dd8af7067e) (ReplayFast.packedGroup 6 0x1c600e8070903f007440f40b1803a02c2359c01d0d65081e00e82068a5b0074296479f803a1e7a03ec01d00f91b6600e86d88dbf007436f430b803a0c2a182c01d060926ce00e8bee933f0074532427d803a09f2112c01d0449250600e8940804300740104963803a27e24acc01d13e10bae00e82ea879300741e44957803a27924a7c01d13c1245600e89dc9173007445c490f803a275a485c01d13a114e600e8538920b00744e448f5803a241246ac01d14e1232e00e89c0911f00744db488b803a26d2443c01d111d220e00e888690db00749c2486b803a258a420c01d12ad209e00e894e8eff00744874657803a242a2a2c01d11e9128600e88d4883f007446543a9803a220a18cc01d10d9083600e886a805f0074017407f803a01fa0e4cd2128c901a66ae819d1a7d019e0d48ea680cb06546ef40638e7e33ca029cefb033a389a028c7351151013e3fc8a36809b1f545ea4043a91625ac48a401f8e62072200ec06500c606fc00e841f109627d200ec31907fa018c026804f00ce27b400e89c30826105404289fd0e8e1f448ae89a9116e007c4d98657061e0bc45fc92570eda19344e6401f803a270c1968043083e27d412f83d124ae15140328051009e019ca1e83a9071100761d5805307ae0f644df89b3083e27d402180b51586007c00e804d009e05f4106405380860c64026804f00a627f441e8d2e80a70eac4f683191056014c1c7841b00860194031801f003a0134027806700d212840be839b27120e2e7298f5280a70eac0218065003e00740be838b024a2fda021c319003e007487c841f13ea010c4f6877f10820c64029909b08351dfe18c841f13ea0fbc20986579366018c026804f00ce021418782f11495010e027804d00220c64021883d13f9010e20f89f507160fb44e1804f009a004431a831907fa010c9c989a9134a26b441388af126e431c475943d1366030c42689e887171f5c0328063009a013c033806913760ea41ca8d6e8633019403181bf0632007c00e804d009e256218cc41f13ea01340278a3b14da0c644f4865709f221241c54657a4ae151620f862d13e90c6620f89f510ae018c03281bf0eba0134027806713660c6417e872e883f15144f48657083e27f420493fb134a21643bf89c30ed227523bfc77f0a8a27a432b841f13fa10249fd89a510b2512c4df806300ca06fc026804f00ce4e044d9831905fa292a3bfc545083e27a432b89fd08124fec4d28859289626fc3bf80b52552495a3bfc54513d2195c20f89fd08124fec4d28859289626fc0318065037e203c028801f003a013402782c1002221440be83c707460e2232bc41f13fa18d432086470c92277c4ed89cd133e352c33990d28a8b014c02885178e961b0223fc7451bb90c8639284d9010909a6867817b02f2132432b880b0e9a1ca4388877f044a09a423f83211882151211bc51717a1005e9b79199046e1d4c44593b1002e161c2f18ab893174dbc8cc8237133e04e413e86b2928b0f6457448db9e2230523ccc2f901091e2e17c83db0e2e20143a1825107fe1e64409878b0f1e262c69e80b311b624dc4a280ed096645c23ccc2510e8620144cd8993116e24dc874854301da1e6405985472ce12af605a888f0f552aee39c825d0e21098639c871104c23d2a55bc739290d2ad65f88a9295531d1c41b4a99a8563872549cb2f11db0f941ed8b088a3b19243a280b70a39237628480c70ae5199668f86231d71175633285d4876f12e41db48a98e7e1c6c17e824b29160f64454896b11d90ede1ed8175076e10044c989a3128623743c68d80951b3c9c0d08ecc85e72a3455d82f295231314011881f014a35da544c22b045e1d9a53fc2470a6129d676f81891eed29a6af4941f001d13ce008944f09e5030e39f8403018645ea52dc4b71be1294e24c815310c514ce29992ba947328e45bb863f16a5293ea0d82288a271cb470b450f8a1e381c81a85112061143e2898e030a1e3812289c51315510ab61568dc49037189440d46ff86960f0437f463b8c762cda04cc3e301322c6a522c3770b9128ee0328063037d28ce1428e8f0b2e041a236cb6116aa11b45ab4405880a4caa4fbc5e10ff927ae2ca85d8935f479c30a48cf94ce0c9451d439b919e3a7200cc65300310ace159839b0865268632395251199267e027925e8c3f35c46b1818d1b35146e30f84b70a3609145ec45e5ac02173c2f285cc93170ffc6618d3c8a3b147448894848f9701841b540c3943a030a1dbd0e902ea10041db8a688ed30f6c6f145318e360bf445789370f95089e6fa842b1bed078e0f180531a89030e39f871b07b2092c45482fd25e614c42188769086a089c24d814f018525de37c939292c31ebc3e88bce92bb30d4aa7494d8a5a1a1a497d0c710b227ac69e46dda5c249d406343818d121b144b04085810a2c1c9f48af8810b2bcc200943f07b6021457d83b329721f54b088c05179e269c4d28b01124a21645e1924d15fe1b74a4a8b030d8622c457c4085a87e2bcc1c08afd02ea02145838641189902161c08afd287e2bcc4238b010e2e54140424381941a2bc4579943f07b62be41c08afd0c96160ca6e8af50c4a206c4c990a521d24fa45838591080623fc58185e12a0e53ea1c0caf9001a2be4a5e8af3070250fa038c8270cea01c2495c725102524a63ea92390c72))) (q (ReplayFast.packedGroup 6 0x251c36340cd87de0db40c084d30ab2212c103829f07de18c40ee873f0e6e03347a4811502921c3c12d828f103e14140428461087e101c71784bf069d052606681dd1e92045414f80a310961d7439b88070e2213042628319121605242b38185111e04e40c386bf042e558c35e4185841607a20a4c29f0e6e201c38884c50982242c06681dd1e92045418c80a3129a208491993ae819b134c2ac884b040e028c1b6829f07de18c40ee873f100e15b445e882f134e20740a486c705a6033414e84ef036a0eb458c8b7316f62cb42bc8a1a819b134c10380a30eba15640ee829f06da15b439f884b117a20bc40e8149129a1cdc403863105a61c4426084c512162eac8a18bb910420fbc1ea8507095a55542f586bf02b603341c4818505920aa4a0c8ab285a70a3ca324149934a431c4d3892d10960fbc1ea84d3100e0b4c0a4824504b6021420386fd1046128c0c486c708b62c445128b248293159c425863109a61cdc403871109d6447c479859702923d1479f85990d8d165e74a8e8d0cfe3a4c2c986c6829305248408da50cfe323c2cb9094829305246ce867f191e165483e414981f205242cc95b9191e367a479cf0f1f3643647288f8b1f2203e40a695b8903b20844038cba85a70a3c27b429f8e0e0db41f780a30c62077442584d30ab21cfc103889b069e269486388f31472060420d8085053e41bc17c897d05a649ea37ec40721c6208c584839505f218ca1b6c3ef07aa18c42698559040e3a5c37e816b06da460c20d808513f620748718b208d7f07bc94d4629903e1afa1b6c4c30c62184c2c595b1103e3a5c39b862f2c860db2051c6310e6e028c261890d1d2e184c1f786852c862b02051c63103ba212c2698559040e028c9e484ff0d0a1a0c3638629128f15b43d1873f100222f441789a9134e26948c683ad16322dcc5a78b7b0af212e450d89cb0bfa4dcc0e343ad901e2c3458a83ad09ba2c4a407c73f105e269c49293e312b62d92314c7a119ba171c09c944d037e029c28340a387de0f540dc81dd1096134c2ac820701460ff40c293fb2a9e2dcc31e8b4e830b0ff44d289ad218e23ac219811d823a49e4584839516590476589839516e5028e269820714721a0c34283ef0c62077444d84d304de203c834906f20da028cab48e88814716540a68629128e252443f8873197204740518f3d01ea06146cd46bf814a0db614e929b005d0b961b886be810f1cdc04382e4840f0db4103497d96262c9c8d7897c897f0be44d489a5126e431c4f38715162a4f9c594436d897e201c39b8e1f014e0db43a98c9a90472c64ae38b2c89474cb44d6436d86da128c2ac436d900e097c1b644a3a79218c427f855d03ba212c4039481038e021425188231631128e18e83d70946046431a9337117924368088ac2840f081c0ee8b0a840f0cdc5a1873f0eba1cdc4d183ef10ae212c29283fd166a1f0459f84e5121a38dc2e8844d0cfa081a4d1cb431346212c59f49a3963e164459a4227844e37624c1c3790f3504f69cc8f4d229a0b248e7953b0712271409e45f9a69e17e425b8b34925f2a8c5538c4519a6036463548d98efe299a12ec32d21ae0e240e6865682e709741978173054d1f9e05a95fa8d8f2cd431883590d8e1f9c570943d161d1f9e318873511522c8a363cb5d0812553c4d290c7072a1ed428086c3066e51145d4808512fa2c8a1acc3590fce2d74318873514ae2c3c3188735072a1b1c1ea83e310521e8c46c84fb16b123661fe840725da4a545c846c78f6a0e543e8873f0c66101c363820129821b145ac47e785fa0be457086c787de38421acc3591352481c5ae43598c6213fc39f844d07aa2b8436389370a62091438d873f06b20212363c73f0d8e0f5453f46c7880e26a4aa78b5c886f17844a6424fa63a34b405b854b049e523c15c4303837647ac21b40438e7e010a0eec9bf287903663d887d108060f5c18e83951cee35d4ab081191cc20d340a888e313020774218935301b21b1c18143af875e2d5a3f0c3db125d0d3618e840307ae23641a6478f8f761c8c1f2920487e3121432883f1131617322afc6c30833511404243f18ca2005a050c0a116c2211c5ad865307e22c8c42188bb0ea22d7c503841887e302845b0865329d902862f08b5d0ba21f4420480a107e2157c4c090a522ba20cc31a8745002e2d122afc7d121623b6458789db16bd0fc65ae87d10ba22c8c6ba8b0f141a2d5c4c18b5f100e01844d189a7135a24943f087e70f1e0e3c5fb83d507e22b84125855e9347306c14a808523562d124c1c7d10f5e3b644c189811ce6431c42c90a5134617bc41940a1881217845ae87d10ba21b0c4ee915d014226a44d389a5135a2d7c4578937124a431c47590b1161e276c59189d3109a2d6a4e9c9d303b6030c4eb8b5893b721345ad89c113b502862f08b5d0f5e1b0c4ee87d10bc6177c2e8915d121a2eb44d28b0f15c22164a4a8a0d16b22d5c0ed92e32b7a2d6c3958569061602824eec74526de2d124edc1db16b1275ea4a8ae0802f121400b49d580da250a4e8c7090e0a039487649cd8bc20abe0ad82ae93930fbc68549c387fa19722cec59d2509270615b89bf8cc619e633c867d0cea25324ddca0b095d106620c808484d344b494b401d803a09a24dbc01d1579098600e82608bab00742ea49b5803a2a424a6c01d1299) (q (ReplayFast.packedGroup 6 0x259c042436787ce0d9a1f4c84b00a20a7c4a8804316d2191c3618419076626445a783e3840650c21f0c7c701090a7e204829f00861b0c02882fd0e7e0fa41f1841707c20f9c3288457086a10c40dc838f086e27dc2a387ad0bb5115e39f88e511c621648528a2f25a1105e02186c300a20a7c42583e887c7010c361841900a2010c361829f07d2102439f8b45082e2c343e0884b07c20f8c31a9500882f02d41d189f687d34dbc5a743e385fa212c1f0841707ce16ec0dc8547086d0f869b78b50853f0a7c04283b3a77644dc5fc433184de0e3c1d1809908610a7e1ae80438e360bf44f3896b214a4eec204829f0e360bf40218a490faa0afc8d5833f16410afe0ef8331168d0a7e38d82fd13ce25ac852897511d622cc39f8085080e091c9b382bf053e0664778429f84de1c6c17e89e7053e01444b590a5010a101c60d90c3040622cc39f8247057e4d9c400879112f214541d9875d06220f541f183e123321b4c5868d2b08720e8c467429f92d642940428c1b0faa24dc14f43e1a3322c346f59284876725448cc8b4e80a30ecc02883d507d101461f086c50fa21cfc1ae80851836091c4df83e9135214c402843e987c21b144df84ff00a10f863ae882b0fae21421d9c7d10e360bf42048a4880a30ecc5948a1d00a22cea1d9c26f07660e3c1ca8b15065a0fb45fb879b289e3f5a1d9c7d10e360bf439f83b3162a1ed4473855f29810ece3e8873f14ae13e439a83fd167629248ae86c31352269c49b8925236e2d2c9b78b65119a2d621b6c8430ab101662ca80588673092c18242c98b1600ba125c1df16ce2134164824b16d6077c5b3882b109e254419c828316c604a41b64339964a2dac25283db03be2d9c164884f16d21ebc20189510f3a0c7458880850d621c745b283218da25252164c1df16ce2dac5928ae30e4a0f8419083f9109e2c9420186fb094a077c5b38b6912a21ebcae2879d14b2166ca22899906362c441f48b6484972dac59b82c916ca1edc59283b315c60f84495899321d242944cc824b0672021439181df16ce0fe42018ddd1f7e32441da8b11105a0c6c920944516d20fa636188f687672cdc19c808505922d940ef8b67164a0f6c926899b2482511410c921716d21b0c3e181d721f90ce639186b116490b263918b2505921ac404242c983be166c5b341df83be2c4459282c9010a0ce45b583d70232212c4a8433983be0b240428b250e2e12f426c42c983be2c4459282c916d20a3c1eb8403063a20ac38b87bb06721c7c95b90a502d6181409482e5937e04da164c2c9164a0d741728b11075b1ed420183950a010b960ef82c98fae0b241728ae286db4b6c5aa42ebab520baa1acd24f16a90ce64c9876916a90c160068b5485cb2da439f895113622dac1ae804322f62c944b783e9124a4d4c58842c996d227245b5962913622db214fc9a913362b8c0428c1b0f122544968828f90962daa11cc0b503be203419392df07d64e041fe823913524fec02e80c104e346b44a042398472077c3648b650e2a0fac193880d126e0e8c68587cb089e021211cc1df0d922d9438a92df07fa0fac193882b16d222f44ae41df84722dac38b8b25080625c41ed86b115c602141388b3712c22da45aa944503ee1b0c0ef427184722dac38b8b250d6202144b88ae307b6100c4158b550f721c7c8c1812884732c940ee8ae3143a2cdc39a86311151082e33d852c83d356340fe418798d2218209ec84d027a2d6a0c2d6372c9d04f609e83ef1b1e26fc0c3868f027a028c0c2873707de2a0c0dac25f26da563411c81fc830f04f41f789bf09fe2d620c2c1dd027b210c5b0813d10961cfc3638ae116ba2c3c38c8c2b0fa2239c1ca87b507660d74a60413d93822d6409e884316c104f65ab884b16ba1ec43638641057a1b1438a86890e7e3fc465a833927f226a424a8153242e24dc40185d90d2a1d944f38a89126a153c1388a132b1d04764df90d0819b05ec44140a3810e028ca6e863103ba212c2698559040e033458c8b73169e115c4d2918d218e047459683d724f10476318884b150650141ac40cd8c6a081c39b8ff1134a463406683ef04be215c541844d07fa05ac36394a116de566c5a540cd8c6a3fc44d688eb134a431c8c689a7124a1f4444d86c7019a4f8c09e84ff07aa04749a9843102931b0c17c8418827b2dbc5a58d27165103365898b0d1a4e2c22051c0870c6a077442584d30ab21cfc3ae80a3029206140b588bd0d8e20bc4d38925027a03344078b151e262c4209ec18502f219b431780a5014e061431881dd10961cdc0be83ef04be215c1968d0b0cda13f409e87dd22fa50941724185898618c439b943321b6162c2c4862902dd052604380a3098618c440387c9089a13fc1b0866d0c5e0294314858b091e1862066cb1908f22cb2051c08709a6081c32f40878c62077442584d30ab2081c06693c917ca13fc0a480cd030a19fc2b3856b27921e8431884ff17ca028c0ee884b09a6156410385c91e92171c09c813b0fba061c541889b0d8e28e43718597083619841828086830f0104a6c941327e906162698559109618c405180cd17ca4f243d1875d129a07740c2873709fe177c26a88072906061c541828b0022106c2de909a830f177c2f187370c621354053807f23020604020955512be042c1c4943b1a25061627f82070293) (ReplayFast.packedGroup 6 0x3361d480cc84c31e9413044bd872626ba253c0dd1e11128e4068f3a824f1e0409344858e1a2742105c6730415005e8cc8485002e17da247c81f129d12062098ea081d303a47a6447d808a2b32102c2051c8911e658b8b19163a52cc58a44619b3634ec0d58d5288af231c46c441d910e26dc6c2877e85970b2c29e44178a5628b44e88522880b1d7453d43e990165222069c07518a9001e26f80d3000e51ec48b82ff0ab5061e17f82fd030d0106073804087c7055ca3e43e1829a00d424c8c5c870331e4a0b436789a622321a7c23d0d4223ea1a1c4a709ea574445242c78bde2d5a15dce891c86067c71d429f853e0aec0ca81991aa6520c6de42bb8582520c6cd429f9f023ac46b481ab2906377a139c2cb1891091670a81f383e606940d08dbc83e737440d58e9e837739640c681971b99040616387588127024c30d40b38c422b82028c2b9048a02cc3a081bb0e3201440f98b8a80a302cc0dd829f04e6014404389a9134a24dc42c85c5020232643618b59292a088c5874051810e269442c8c9900a22b82139c29f04e60a3c5ae429f848a2d84059874103761c6415d8c98851f018c64c427384e602cc0dd829e84e70ae412281bb01661d0438c8b8b16c21ee463a8c9904e618942ed8b7f13361b0c57789070cce1aa2122c9bf048909ce38c8a5d193109161228845105647ea122c2b9037602cc269824524aa4fa41394245837602cc15c82450e82134c9f48b5f16b2193cad887af0bb62b84b2e8b0f07ca16ec0a48abe84e72d7c3d787410e320aec8f7424589a60d3c92a86c50f62202425a87410e323c6c2e2894b2b4e2d7c4b781d71312266c3ff90b307020f5412282730c9e2b841478b550fa61f8c1a18b0f11ee138c3d4832912090a3e8a8828f0e064db21a7c6c50f6212d44848b5f25c645b42e2433180862baa15fc04315c10ae605981bb06da0a7e3a0871903e7021c4d489372742157c3b241e395ca010c5bb40b381662d44638829f16a6078c14f80b316a22d4c0ee81f316190a7e0598b5110560db2059c719053e2d3c05982b916a60afc3a18f1d01090afe14f8b4f06621b1415f8b4a866306ec14f8b4f0f5e176c56f871905722d4c3b2896d10b242cc1ea83db1b1e2c8215fc1bb053e2d3c3d785db15be1c643619495161a512c15dc99b126e077a15cc7af0e7e1f4420e8043010e088c44b86c515be26a45868b2116960fac12f86a2853f0a7c3128b44853f21145a981bb045e0404361829e845f08bc4b5429f8086021c1118adf134a2c34a4a885925c62d2a059c29f0c9e0a7c15c863516a602cc9a442b98c962d1a14fc63503762d244ff8b53053e194c5a3429f8c46466c8f2893f10b61eec3db8907133a2c345a587fb08964bf44b48ade837715240dd800d16890a3e3298679225d08be85280868447018ca2541bb8a9206ec11140b3934a216405942238a922d44638854916a2088c586836d03e71f44021808715be269c464892526a61b0c3628b4b0f9251c40eb81f3164226fc75142238a922d441b6854916a207740f1c05115bd06ee03180b399322d12031c99310b24294031409997b62c8a043c087010a0264204873f22ba1f5419f83388133021c042806310b21cfc41580992896102441a915d0f12250c1ea83db1a162c2450691ab1471026620493bb010e021404c91ab16a10266aa785a5010e212c507408780c6431c021882b080e553c04c808701661f84ae381bb27762b7c5a78b0d014628347aa943c83772d4458d946d141a2dd2059c0b30132021c65040b38132021c9b3840700c6216439f882b14720d3c9dd8583141a2f14586944b16a1026660d87d5080e553c031885900862da4571823910962c44a258b6a810f1cfcb0384072a9e4d9c45386350165018e043809900c625b445a873f08120cfc04282f901da1dac37786c307c60aea043c5b500c625b439f81df0e2e1c64021882b0c6a4eec043409980c625b439f882b013206ec6508403106a18d451c93bb0b06459c0ef87191665021e56f8b33010e2d420efc76501da157a0ddc0990e7e581c39f80c3106a18d4aa788a701672dcc00b84851316347204cc73f105602ca031c73f1056018c04c80b386721f5444d915c8133151c39f80b3018620d431a8098818720ac44d40b38e7e581c05993bb169102ce41589c7277618d42a38b210806553c5a78a0d161a010c56f8223086e04e40dc81bf2c9e15ec07088c50109018e2a388e50e7e10249dd96072a9e20d441b863500c602cc5a78b49086e283419f94dd109606e4586808518c20f9420240b38e7e102441a86350a8e026600b86b280c725b445a804315c62d8c5a382bf16d2097c264875308fa39fc04295410a761c4c17c82dd0166120436182b904065752021c29f0e7e20ac204804311c6115c852915d106e0a3c45e404388120a7c02186c305fa20ac1f4806303be2dac1f3843503721e7c04c87890e3e18d409489fb072605ec0bc81e281330a7c1b38b5480c7102439f88370086014404c84090e7e20dc4d288590e360bf43ea864700c6126c1f3944b249a10d421881bb045e0e74468891b0d9d02664d290c7135224dc45b88af07d2102414f80430d86014417e826f13e62e1c0618331165e105c23087fd08721f141fd8b1b01322df468583e088c320341574417865a0e249d282030826))))) (q (q (q (ReplayFast.packedGroup 6 0x88639c84d483d351943f48c3a820f1ea452240cfa0de06ac709409f8302117404790d1022605f2027cbfb1f620d2480a402b8706432a001c25f000653aa002c0a51171000e00b80e704be20340448955290642a4631956b0e72514c0df95370e4e059433e86851866363c027817f03d2027c34784ff156e2f2c2b6802b000a0a0411581071c5211d484a82372112033c001410797c610a414282ad020e3a3c11090528503005c044817f0226203435388fc809f1ce40278d7b09f900ae81c850f17c50016736802b0009013e743849f22cd005e10d9071171e123c00b804f121e05e4872880d137e1fe43f685e10bd2184cafd84bf0f524852027c0170d06005c247804f04be41c46498d671b1e123c00b85e1095e11c4140868309ba1fe43fa867f03b22a841718763153d137633b879e802f1374838821b0a46123c00b83a303d1119e6038c11001a337c77787b71411005e291825f20e2086c26e928b07a226fc4a98c932a6e30cc233848f101a548c00b8b8f171a442407085411b1e45448f3852b0a6314c432289fb199114c64fd8ca68a57136c59a8a331665148e00b894c89bb005c247852309ba2532291c21b2a724b7c9768e9b047a263226ec4dd2702514c39344f596722d0c59988c31679137610d9071171e13740f4c0d303d113764df837112ae45441e38c6f0711128e98c83d0802f005c2478b8d20e2086c173c6bd08720dc200bc80d091e41c410d825f1ace2e3c64987eb09ba1ea41e8805d07961fdc17381ed0e4e127c9c88017245a0492173c80d091e41c410d823d04be359c6498d8f0d0a14b43f584dd0f520f4402e83cb07fa15d43fb86c309462e341b88e9b0d8200b42378a7b05ce0e2409685c302aa163403180850ab213d41ac87d50c8e16cc8cf8aa889eb1d1c61884f51782191c59b8b6516aa2f2447c44f59d2a0d1481c44dd847a20343f88a98895f1a6c31d8c96893f439444186072b61123e6c7825f1ace128c428412bab5e29f46d38195025511e65469016865706049c890d68057045c1c7834500c61c9c1b5818100561ea4195848e88eb3b2476e8c6308523b42236c46d16bd0ee65188b8a860734ec6a981911ad1027e0118029013d0af61058612823b010c5724063961e047458980630c42499458d85230a620c0c58e4063823a2c4c2bc8531163a018c586863d097213742fa8b1910b6213c4d58087162d081e0ef8b19095e04745898207162e14c458e8063161a18f429542078a96077e0ef808500c62c3408e8b130a622c743e89407134a21641038b1b057a2c5c3ac8ad90612295215ec063161a14c458e87d1023a2c4c1038b1b0f5e501c4d2885903be0214b1e8942840f14c458e8207109a1522103c531163a081c58c87d100c62c2c08e8b13161a18f43a28bf5161d081e0318b0b00a22c5c08e8b13161a14c458e919310922c6a0efc11d1626018c5868531163a077c58d820717e62c5c4278b1909ba2c3a103c1df1636047415e8b1283bf2c3c0318b0d023a2c4c2988b1d080e51b44d2918d03be187431e84b90af217f40b58a8315b2010c29141df8a622c7408e840700c62c34589946d134a46345f5813c80c726fc2988b1d03be2c5c1038b0900c62c6c0218ad90e6e113412f884b07de3a8c58a8b190f46270ca504063823a2c4c40b8063057b1884587406383be2c5c2988b1d00c640ca103c2bd03be2c5c08e8b130a622c7404389a5218e21641038b1910964ddc58d42078a622c7404389a510b2010c56c87d7040e2c6c5f889d4857b077c08e8b130a622c741dc8b1b0806212c15e84f509fd0af62988b1d16321f4458b8087135a23ac4d38925023a2c4c4dc89bd162a11e43d882bd2926076c44c851906020bfc2a682b310cd0ee60ef8b170e3214c458e811d1626188c0438c4f1749077e4268b1b109e2c645878531163a1f4408e8b9f162504761dc89bf08ea077c4df90d10b161934ad881370992202c3a687d9011e00bc08e8b0b15762a6a08ec1df0062127c58789bf21a62c442e9811d0772134c3bb866b2c021b0c78c8b14823b077c3d0811c87732c6c31681df23be1e844268b17026e05ac2648531163a010c0438ad9134a3a8c561903b218e2c241ea83b90109127e58c849f095f212c58d449f8a9e152c23acb170a622c740ef90d316224edc4d288590992202c3268b0f19322c2c2ae84af01be127c02b948308e9153e58c884f0c5a2c6c2988b1d162e18ac587828f1615077e2a78b0b03be2c6c02885228a9f077c58d8531163a15240ef884d1635152658b83038086028c56c41df86062c44a6e81df0a92152e4278b188a9314c458e8b0d0fa250445858c99161d0c0e58681df161e14c458e8643109e2c6437c857c83bf14c458e8b17161a014458594dd1622190c3ea87170e8a2c3c3dc94ff11da53745888b0f0a622c74204857722ea26b447589a7125a26a449b8911116e190c3ea87170e8a26e419f808503be0be405b85b90a964c74181826d84da42f2298c82b001a2c3a295c71710322c3a291c84d162d14565a0805117051416204938b0dea216c59a91690e461e343c9933c89eb0f5432d44ef810a1e6443d44eb816a57a45fb44e3818a1d34876410989c6033c08444e39bee035469c44c5829a27aa1dbc63f076d0c1e18388da89831df470641838306228225fc3eb1281) (q (ReplayFast.packedGroup 6 0x76e0ed8149003207741ea81c9100e100caa789a7125a1f4432d81e3141a2b8c4d08647071e090a0edc14903ba0724570414985da05240e2c84d015a2caa0a4c3d500c610243da83950c660524280403795ce08043d886c5006e1024aa794b32926076c27d89a9134a0c0417f8395242e431c5cd8a050d2a294c44f897303c207141da42ed9042072442689bf1d4610241ea8ae915b20e5431982f903250adeaa789a7124a1f4436294b326a60bbc52a8364849b1ec43da8c5084970f643e8915d134a431c97989a9116e0bc49e8818b17a50726021884d015a07240218c28848b0b248684243864a299c84d8f8d0aea3ada0e4c043109a26fc425833f010a0724473806283930cb413787d1056e295c1f684f90e021c4c1fe81c9041a1a4436186bd06a6260a106c7d118364e4c5e08641183907261378c251cb6080c1a986c10d7a090c1b441bb91960d8c30940c5818a248c7c385951c95065e014802300ba08320a2c80d065a0f4438287090e1e43b42a04105828a041404491010d9601cc25f81e482e30064428416f805e05a6261862b0e7202940b741118f520cbc0888904818b248c2c985991c9902be3a2870a815b26fc00c87d7015e214405a81dd11d22d6c3e880ad07aa0f6427f93c910522ebc3808c03179a0d4c506879b02d22f1a056c0190fae214405781dd018a02b20b4c38f134104be9dd83f11965031600c87d710a223a44df80af03ba2d6c1d58a0d15d2092c3d987d10802191c4d089cf10660e6418f89e3134e26944d6892d124a431c47584e908b622c44708491031205ac0b88435026e0bec0978b4c815f00643eb885111d21f4420183ab162e0f5c3da8395063a1644730834d125e26040eb915926a502b61d589451241025e1ed87af100a1bac87795c480cf1c745bc4019803220ac0068847137e210c5af80670caa1d5c78e80850f162d6a033cb5b168a0edc3a88a0716ae021432795b10cb10066003882b1929001e20a94fd108626fc20a8007071e3b1c567832d108e211440488bb0ea219a433680670266042c9bf91812826025c03d801907961c4495a873307f5019e4048acf289e170410c832d016a4b7c1268727226257ec84c83d500e61e5c1e9858d25ba07242219255060e13bcb0b8b3480571b8412280671bad001e003867129d9001e20a88bb000e4e5c06284150ca602b40578ddb1ebe00ac9bf81688057105405680af1ebe03146ed8839000e09941769157108e202484c802b02d306a475640af818a20e420a800704ca0bb48ab8669015a211c4048197213202bc0b4802b821606ec01540af818a105432980ad02aa02ba0ddc097174d065e05686531d01001e3368669018a02b420a8847137e06ec3278653000e3da46ed8f651ebe3d9c06881a909323ab49bf815500f604fc7238cff0b2a359426f8a4f00aa578c7b183111ec1001e3278653015e4dfc0aa807b027e4e6467f8007032e109c6fa40079c02408c80f90211ce23f4424c85951b12137c02a8007203a406c188c43f003106ee06280ad082a39640dd8f2903163802062c0ad082a0c441fa86550ca6259494880c487eb153c4ca43119e3a4e5c43c80ad0caa3abc93e40c59b723ca48038f5e815b0c44422956f065a546c05680c524fa3f8a056c31110860cb420a80ad026505b62ca9466815b0c44422884708f6474420a94ed1072455c32786530cda546c196956f2ada4374056821707e902b64df80ad03ca141a056c843015a302c0b643f590124aec95a83f50d321a7446090d700ba110c017416d908e26fc421882b02da0c1e0ec85a924e21994183447ba9da194c423884506220cb4ab7841504be0f4c37b885d08f60cfc9cc447b8ca62114a8d832d082a097c1e986f72ade49f423d855f0f321cba2afc8471591153e78e951b252102be54a8191015d0c461888415016a202445d86530c9e0174a0980b50f2e44aa188c415064e0f4c7f192df016a211c40483112a364b82188c311051629b407781bb09de3f422a6c1a1034a370a2a5ce07033a3b4a2a4d5a929b2267a295c31109de1db2294cf691e56063c81c45239e564bdc81c431789324baa0b3c1670d0d08fe11f83168a1f16dc53345038eba4bba26acaab1dee35ac0c88c671c4913163fc87ca895f21c4afe449f832a3522247cb3900a22dc20f5c32903d511d60288b8486470c8c30d4429899e00ba0f3c76f0eea1c420a0c14108510396406926b01ca079c271436f864e0dbc1e844718a5a4542231c529011e132c2e643a1901a2454135802e873f0e7c1d0807e889b10242ac4429808e00d462d4009892a0022020c10b008231ba171c73715060fbc22681b484c7232c86b4057a9ba1934264880b0c561cc4a5b9167296a037c2ae85032b6202240898463290e22e402b82632b0101e617181a100f21a143388da080f30b8c0cf81a101fa0674023867d02c605740b280790ce2351c6d28da31b2234fc6cd85950692361c11580dd2b9d0b8e33e815702c605740b2813f00f235046ac8d511ab632e42ca8881110a240c17186711aba069c6a984591abe0d246a7822b0d0a355c6a780350932037426291c30b4e01246aa86b71a990b8e69a867105c50d268fa93c72ae60b3c396866e85c706740d28d5c83e707cc0d681af034e36ca142d3d3070d0a060d781ad1b8508de6ea81ab1d49) (ReplayFast.packedGroup 6 0x8ec40587ef0c1a183c41c8ad52a461c1495f8a61251503be01e884f0fde1fe43fb89bf0276056432780ee82b3202c13440ef806e202c077866d0c9a192c3388ab50ab22ac4af4858b0c160564104813d199a07220acc03706720a6c0618837135a23ac55a8ab108360dcc1bc806310160e3c0ac9527072e1fa4683843307160e6a0accab10836030c40586a51cce23d41708a81069631945258159027a0724234800526b105662ca834120ba1d8c595413b937e1fdc30a861701361c1c0e686bc807b26fc0ac823b109e1fbc3fc841f074e342c61b90d72a1204ec95485890c220dec1bc8171184231cca9b94db010a156401e813113f60ada0b8c94d04fa223c07891dd1c32005c29541598fde0cb486b813b235a26fc2c5858906f2107c017822503a904ee19690d721960f342c482248127006401b8c010516520c049861f02760a149928337001e513c44d8f811e7a3a2462b888110e631dcabe4093806e003c600944f02760a149928093016a16745fb815914d2327c3f38585083a144c0b8413b845204ec0cd81a71e0904ee7b6818f1e5d024e00c828b001e28e404985310276160c30d81cf0645024e4b280c70b06024a142c03700c62fc460593bf155908a68228f35031a3dda04dc4490b1610a2011c037193d00060118ee71dd2341471a8001001e0a7c7588c33033236f404d81350ac2157453584651dc1026e773809b1dd234143438019045229ac67b8ee08453141ca2b9465095a555488b8731097628e2000ce351dce0b1c0008ee900321a0c1148ee50b2a2d84323828516a90b1e01b8ee71dd234140f980e11a22520c16392550b3216546848ee11dca1a042548477272a037c6754023806e3b9c7748d05060255a4a299473016a07cc01183e901c2520c67592550d0a34249ca93ce860300dc7738ee9001e3ac4a1095a1033201cc6de801924fa1a1c2ac84630aba191c1ac4001a8a638d46198ee71a0a027ca6d845d290609943ad85091aa61a1477180011dc254dc88b42c79dce3ba40f98e9f1a220b1a114cee91b7a066475886850d0619f47718ee518c63b9c6de8ee908c2137c658891710de08a217fc31d0ffe269c4d2897b10b21ba2027c04f19f10bee4df8f4485db00dc1fd42118dfe22420d9c03717c502c63b9877d118102861968413070d0076453801d0142537403fcb3300a22d3200ec4090142007405885df0bc6283442794dd0c96160c405867f042201fc0d991430b9e0bb401b87a30d720e2439488950da2085c1868db70d590bb633a80ac836700dc3a5813b28462efc36086b9283902c64278a0d0c96160c2e481b305da02c44a642ed8372018c5a783e505d906ce3ec856307c62532050ca0d29ba192c2c184090a1219243a280a10b9204b417f884f003a01b441a89a510b20bec30e912f016205ac0d942ff806e2834a6e851500c6228c1f287bb258220d20efc03702e1028601b87450c921424a6e84090142007428a40a18bc2174450694dd00da20d44d389a5124a216417d861d01fe077c0568063014216440e342fba3de1e5440a41df81fe077c3e890b083671a1c0dc81b310690bb61ca942e803b007432488a705c5007601b8a0d29ba213c2c182ed16822d7c5c385910fa2544459789a9134e435c1af8911124a1ae404290b1003a1d1c2e882e3067612d499d42ed941a018a171c03716a10b3604483c1002d0ae61c185c8830713243268182856f00dc7078003181509666f285ab1bc1084e16682130cae1c42023c04b008e16ca126c41708e501ae035817e8487195c51084ea841b53640bf810b127908061948d8483c3056cafd41b5836a2db20c1c6170c26162c0c141dd970a2cac75a8b5a83b73bcc2b493048147028c71f40d981b21b141d641c996b607160288b34836b010c571414989c2592c815411980a2046209ec2bf16b504665a1804315b900de01b836c815b539432580a3822221d201bc84b006e21345c08331109a212c01b8b8100321cdc05180ad023214940288b3e823302b400c884d109600dc5c080a3137e50f458c83ef010e2cfc59689a50572100c863889d026d02b605683ef07aa212c01b8b730cb62cb2056c019109a212c01b8b8101461cdc4df84ff010e2dcc5bd8b5d167e146c4d44037909a26fc056811915861e8c27f8037287a1cdc40381c502922a0c12f865d1a1606d409e816b07fa08344d2918d16e2566c88c8b4c8293046439b80ad0a4a05241ca884d137e2b0c3d184ff006e50f412687d1038a2a0c32e8d0b17820ff41069291134e24943f285d116b60e544668395010a2d9c5a691c50c9602dc1bd8e06829321344df8119287a00dc58b4119839200dc4268ae8806f26fc05684ff0392052408c84032a9e26a490b8ae70d8a1ec4100869503ae13ec1c783ab0f362b9c28c8036823305244df943d02320d740ed4119937e02b40a484ff0fa2077436281e107ae164408c8c0883c326fca1e806283bb26fc0a4943d03b70eb40314149937e02b40a48ac30f461cdca1e84ff0032028c0e3825f0cba0ff417194a10a4a0ae459d4149937e02b427f81c915ce05242048519056e00da0a4c9bf015a13fc0e48ae7040202d441487050fa20c9461a8ff12a9e53445d040ad839226fc412814903ba295c56d884d015a076c201954f135a23ac4d290c7135222dc1ea82590109))) (q (ReplayFast.packedGroup 6 0x18c3238a67189a0ba40b58ae70e52008447a409f96760a0c5b74099992a0c1c04c884f16550266147809f164202b419c81cf0c861f543a280990f3e071c38b80510446010c58f806315b60c9459187b917b653fc59383d510160d84946836b040244b40b7428f839e0c1c1478b2b04460e8c031428f909e0c1a056c1cf013e0c1c4278b2b038e02643cf80ad164e2c844228b3106b22fca04cc09f16420c1c0e381cf003226fc4278b311656021c4d2918d01320ce40568b27097218f48578b2281330c1c00c8b31109e2cac04389a510b226a490b81cf0446018c192804315b607dc594924d07aa026436187f71d7e570a04cc1cf060e00645988683038e0d4c04c409f860e2114598884f1656010c56d83870ce226fc147838b21a256c409b858b013e207c14b438b860e211459883f1067202640e74387870e0c1c4228b31039e0fc419c828f129a193404cc099164d0e1e1f88339051e0c1c4228b31039e13745918bdb164e193486881370c12162c9cf428f860e211459885631656073c2ae8b1f051e2c8a1acc62116450c1e1838b2b06b22cb2183c01916620c1c4df8387164e43443ec813706c2162c0478d29005d0e1e59687d1039e2e7c5914307839e2cb4590801916621f441838387164d0c1e596801916621f445908df9134a21640e78307163e32645914307992a060c59094dd0672135c261880b039e213c59687af038e45d44d389a5124a2164183892b249a2b6c5948b2311621b0c3a5940a860f060c59094dd0672213c5969175134e249448f83d507160c1a0c1c62b0e561d340c1438b864a073c3d785a308962c8c2e988cd0aee1b5c2cf4387a58e2c8a1bac489134a0f7c47f91d921890dce12f873303ea453cac940b395ca02cc0e9432386462d821b6c75d03bd0da6128840d0e8e20c21b2cb71031e188c59e436385464a441e9435f8826021214fc29f16c10d6e5c48b43109e11d21acc75d0fae077a1a9c03d0ff90d361a68ef91d7a3bf21a6c34d212a16b4842434d9d7a4c2a1a0cef510aa3bb2032c1ab00c90a8e13292e085230a4417642a185460a841ad4271864e09c219dcad714ea3cd2164c80b059226da19ac64d150900f61d1803c86631ee47594037806e119a197c03718150ca601b8850864700dc1dc431f806e11b2188c0370a290c1e01b8a92860300dc5f842d5806e498a168c037199d0b1e01b8cd4826700dc09942b7806e214a054c03701510a7e01b87ce853700dc9274285806e59d2134c03727c9098e01b9254847700dc4f74229806e0fe2109c037195d084601b8b8683fb00dc67d41e9806e32720eec0371979075601b8b7483a700dc57641d1806e2daa0e7c037165d072601b8b5e834f00dc5a0418f806e2e0a0c4c03713e505c601b8b8a82d300dc6174159806e33c209dc0371981041e01b873a814b00dc5be4095806e336a046c037194901fe01b86b8807b00f43f7813b011a01fc3068d1680ff1fbc046813b00fe20f404a407f806e202c046813b007a05a41de83bf2a46162c2c485ff0c1619b403f810707f60a74052802f06f20752083c03703d101fe03f808d02b21fbc09d803d02d20ef443a884f0c6a0f5459b8eef0faa041c585407f82b205a442783fd006e134c03f85590a2a0724990935a82d31fbc046809502750566326808d8fde202c09d803d011a0ef413488752a460dec1e087f902b2058c8848c730cfa1054a9b884f026e52dc0708617097a23bc03f81c90a6228ca0acc3c1002226fc30b8393099e232c063408d901604ec01e87ef12b2345c2c18e57078a0f0c4458ba30ff20e9c1d28263021e056400c8037039a02341fd83d50ff205a48848c2118e6039c2ac8085109e31b40e98be90ae601fa0b4c21105aa04ac2ca884f129a223c13e81c882b3536c620894c827700dc1fb803c8223338c088818f093d04466ae81891ac503c606a9208818700dc1fb409b866a00ba04ac84121ad00f600c8037137e025401e8ab510161fbc3fc87f704d2026c061867100c61564056833918de155ca9f944d04122c8c1f98b5e818700dc40587ef0136213c01e8269156a1fe4061894d01e226fc3fc83a7074a0562078c9bf10160444a9140c3806e202c3f7809b00ba00f455a860d0c961bdca91817d06e6023c061409b806e213c4df803d06c21fbc4058269012a2ad43fc87f729ca04dc04d8063067215643ea80f10c6a395c55895e90836162c463802f020e20ec0b4813d1d6a07741118b2e820f00dc14d85151146122a078c1370c2e56ec4a68be101e1026e01b89bf026e539455a86710672156430a86172b761f5414d8703013601fc28a86ab294e190c6988c4329fd03be82a905909be365204ac84f020e26fc40587ef01de017401e813b2a4621d4308823b10160e9c04a8d291402106c73781fd14c60b445c640958c1a1844405809482b309f44478e7d01e308240e44095847605f46948a0121ba025473781fd14c21ccc5c68c210426059c13e888f01e104ee01b8361156a202c3d481d112162414af4941f011e19c4061c559018620fa083c03710161fbc077823b007a2ad43fc87f70276181c3019523257e3d641ba941f020e4c042ab8338827703bc01e813b1a5239ba09dc03d01de04ec40587ef00ba0564308853903a2548a0acc1591a52554a0acd5b1103e202c3a88a608277) (q (ReplayFast.packedGroup 6 0x2be57784090c821bd457040a9a5be0ff49c0816b0d9202bc5bb8b730fa202a2057d2df07fa4e040b586c910be02bc4c992e316f64e4c5bf40afa5be0ff49c0816b12721f345138b60815b04a445e80a916ee2dfc5b6814325c502a64199323134a4cfc5b7409f87ca00141038325016a1f5c04c880d07aa56341d1859d250a308c3e587fd082a44b4a2783890d6a1adc36a86d310d24e042a4825d02fe446c143808f059a18d4336831306b6123c1318504813300141f283d5040e02649c0817904e102661f3800507ca081c04c8aef141a2b8c3ea809f0c3a18ac2668ae10f72102481b409f87ce0f940028207141a2b8c192809915de20341ea96111352269c4d29217124a216404f882714cd027e5068aef083e05e48d68c33019a027c5708c9915ba213c26184d70a7e076a04fca0d15c61f5405a880d15d204f438b811b0f7220440eb81f115ce265c34a8aeb0d8613141a94099816a0f5461b40978b0e0c64130403f8be2153411b402380463c346f381a51f35008e6928d4280431c5c38a80a4802b1edc3dc8b58800b006404c800502e2100c00a821100420ce43239393134e008c01f80850eaa16bc0e4403f8fa2100c3a38c1b0496269c4d281d3124a431cae38063007e5252033c4e90391008e10881710806191c9c989a9134e22dc4928023007f1b0c45881c8804705c43e88403288a021405482510e8e487c065824b040611bc0e993ed0e5a0eec1714021800a005410881710fa202642018021003a075432d8023060252540528519031e1d2c9b7921f288a1aec1718203195a0212010c005002a08440b88099031208ec3618021014a03640318325141a07543e884030cb6582c320828507aa269c4d2936911ee431c37786ed08762612010c0150da2077a00ac005013200644df884f02e2063c00a8311007e008419c90d30ca2098c0ea818102ea19047a24021800a00640b88087135224dc16882dd010a1d6c39f876705de069c90b804303a60084033880b0882072494780a480cf069c1318a0303a900fe4278005002a0c4400c8171031e021c4d488b701321b0c3a986bd04062ff420c40218132001400c817100c60c0475a81c8802b001400c8171109e063c02181d30132021c4d488b7134a431c00a8021007e0212010d5c717fa0084031403f8a6a0052010c20306a10056002801902e2213c0c7804303a61ce404389a9126e485c39f89bf031208ec04c80a50d121c540e487bd007e0b8c286808504b60d7468d8765146a1a4c177854703ae112c2288021199a0a9c27e833709660f540ea94cb015e095c12a81c302ee005201fc0a503921ef438a8bb30896513420786928043018c06187bf26e20a9a002c0a7007e02642018097000a018c3248374800b027c05a803f0e8a0264002802107b62d6c3dc832503ee019c3bc889716e21f5443a8338813f0264002802107b6021c4d28859249a1da40fb8b58807f026404b809f007e2d3404389a510b21da45a2403f8132027c01f806307e60fc419c403f813e025c010809907b602d419280ad10ea193419c87d5007e021426c81212812228c30e816b2b7500fe4058a670b121324192875b2bea0a84164803f0c8e05ac626412187b61d1c1b4869713261e2440a40ad813e20ac04b809907b6248432d808716ae269442c876880cf1c5c033409f800a21142ac4097909e0016010809907b602b412d8137000a029c20184a512c21f4404b831d00c6196c04f8b4d169228344c783391666584462790b2813f02641ed8137014e1f4420184a5012e0c740318961105600143d780210e8a15c490289a70e46249404f8921036205bc5ad409f826e1ebc05387d101320f6c2018745240a1c8c32482e90cb602b4010809f0042029c04c81370fa2100c2528097063a0c840314005800a029e00c8558800b04dc01080ad04b602641ed8403094a25843e8809706360c7403181830e5a0c242b18d8b0c0226fc36181c704c622ac8e380a7089612ac32d8a8716de57d41cf8ffd0dbe001409082c6838f0084056809907b604dc2018961094a1f4404b831d00c6060c3d786970dce4cf41f8825b1b1603020c1c82b12421d6c12d910d115a283459e873316b60ce446f8b78826f026400c8b89026e2e0404389a510b21da45ae413780322e2401080ad04b602641ed81371b16196c5b94137804202b404c80191712096c1ed865b16e6263c00e84f0815b00642ac8099010a0ffc01083db094a13641b487170e3a264c05687af27462f5c3e882ff00c604dc0c1862101720c845b74183875e026209bc021013202141ff83db09b20da44c080ad13264e8c30e8bd70f5e12943e882ff00c650240b5813729ca0ce40b787230e2e1c4c59a84c316b61d2c250416f8e3a1c5c45886c3292a2de45a5864312ed02b604c83db010a136438e87230e2e0ffc0108b81167e2dec2b4841b0cb62dcc405801d030618ac26184d706722d3ca418b5d0ade02dc0318e09292a0b4c0f34021803202641ed80ad15de196c572801d067258444d2885900422ba43b48ae0804302b4577889b01320f6c32d8ae5003a0ce432382290042213c8228aeb0cd241042e98ae0815b026444d89d9134a0f6c2ac865b08fe584419c801d07e22d22010c41b0e9e02641ed884f0ab2196c25289bf07fa2bac57287d1012e202c00e831d0672) (ReplayFast.packedGroup 6 0x593c0ae8726868b0deca2787268503097c40685f509660ba4171427984f235fa0d4ce07068a36c2061c0c3050238a40d48efc835f1abc02e419b80ca066c0d78db486d306940d58e9c86cb346473542bf857e2d82150c04303a5046e48888b705420954237929d06c1003608d800c86c348f4006435d8eba0dca058c0b100190d6e300800c86b3145c00643578eba33f211fc75d047d0d4e3ae84f483cf079c006435187420032072c0e500190d1e3ae848e86531d74194433989c60032199c4d700190cc69aa800c86231d7418843219d8a003218ec6f10019009e013800c86333dfc00643159de6003216fc75d05bd0c36289800c86173b5400640e98eba03a2184cd6700190c1e53b800c8197032c00643018f0e003217fce5f00190bde260800c85eb35cc00642ef9b160032174cd7d00190b4e185800c808f011c00642d18eba58fa018c03100190b363ae914c8597487c00642c9a86e0032055c0ab00190b1e922800c857b4bc400642a788160032152c91500190a865df800c851f16fc006428991560032143c7d900190a165ce800c85075654006427391120032138d0f1001909862aa800c84bb1d749cc425ba4b6003212bd1ed00190956368800c84a3213c006424b8f06003211ec77b001908de3ba800c846b1dcc00642198ee20032103c74d001908063a5800c83ef1cb400641f18e5600320f6c7290019077e186800c83b71e1400641cf8ad200320e3c5630019041e3ae810681370ccc04d41c3882a0cb409941b194de29ca0d6cecb1e4a06746fe41978c7a24ea0c7c58b0579009e39c802680e319f4038418d813216820c1c0990b7501960d68064813f0fac04f418187d609c20bbc80b032d04be04c894281730264ae240a98792130c406871080af0ac446e4027804e26d2023c72b1aed00365ad8057008e00340c787b90132584405c93b480af04bc023800d031e35846704047825e2d9c023800d031e1ee4b0889a510b24b4464c817723062cf2023c085025e2d9c00684111552269442c818f1932011c32680571679011e00c812f177a2d3405b800d08222aa44d28859031e32642bb87b9169a1f542088aa9134e24b402389ad11d626a448888b70e8e063c4f180990b6253fc37786ed263a02a42734177815a063a02bc62b00ae26ea097c00d031e358400e80990f7202e440a8993214a04ba0bacc7b0d0d05663e286d3241654fc38086ba82ab042c08987a7054a23f2095c12b1a5d050e2f0847082730d1c6f7412b9cea0d1409540bd883e175448740af8c8a0562017ce8b005d012e63380168093012416b837d0092012c16582d7015e4ecc1c18422815f0864024c04b017a4ecc024804b017a4a4478b80491e9e012c05e853d1f82063402482d7015e3f2205ec14302aa01247a780bd1f9204e40c68f1682ab01247a78049017a3f2402582d7084a109c7e18fc106ee49fc4bf40bd8092050c1678fc1009202f47a7414387c60b5a05ec04905ae02be217837b1f85012e00280af272e0b5c0a1838307c6050c05e83bf101a01240258fcb0a5e01247a782d706f63f0c0aa842f1f8105563be95cc828702f440680af0092012c0aa81431f923f2c7a78427084a3f047e180e3051208d20aac0e1158e02fa0a1c2d706fa02f40a18423101a038c1448b98828702bc0259065028605d40aa8f9082eb03842c7917682ab0b5c025842506fa40c20a1c0af065a12141e940bd815e02f42938315009601247e5838305ad02f605780bd01c2050a05ec0af0092055405e83cf05b61d247a78fc7085a3f020aac2d7015e0c540a2837b01c628da0a1d397028902be0578a8f05ad02be45380ae827349dc16b40af815e0b5c09c837d028631bc1398422828725640024139815e132416b810f0c36184c63795cb0a5902be264880b05ae012409c815506fe0dec1c1800502860f04057861707c6078429641439f860dac0a182068273433c16b837b18ce04e493b947d078228da0b7c0992745050e72e83451f8d04f611e8e8a827714c41c98128826f0b5409d41218132074a08dc0e70db5033e3ac80ac8187033c77340af816a1e8415b861a80fb01f409940ad95c200645778099015a0064057881b0f72030c4a1811b175e2cdc42786472c221be45d8411b881202640568019015e206c19887b91026030c37686ef1286130c02b8927218a26a44d388b7123e24b44928ae915c6001456f884f0b4615dca1b8aeb089602144d085d31162116c3ed851d05ea0e542cf849b01ba0502061c01d29ba2ed2057c0af00322bba057c993214a5844056801d15c502a617a82f70152147a056cae5003202ba054c48d23ed027e12f880d14ce0dbc0f6877e8133026400283e707aa02a4059809f015a363c5bb40ad813e00141f38099015202cc31083d51b1e2d8204fc0a9013e030c3108b5d01520014061864107ca081c1f3809901664b7c1fe938102d6097c40687d1015a046c28c83650e72299c88c857512762d3208dc0a90186188400283e5040e0f9c04c8357016502b61f28005040e0f9c04c80a901660f54ac69381101a02b2061c3d5000a0264ac683e5040e0f9c05480b325be0ff43649381013e20345b78b730a322dc4056ca670e96195c37840a9813e00641f28005040e0264061938125be1b240b583fd015a02a406cc3f11471030e04c83e715ca)))) (q (q (ReplayFast.packedGroup 6 0x97c40680170556324c8388b8d043619b402380f300d600dc36086bd0db21fac70e925d00ba111a01bc66907fa05ac406837114ce15d421c866d0c6a006435b8313068e0c4401b85f3038901ae1e080170cd2086c5c69071078e0004406860d1c3a0b9a023c3c11a16023c1e0821b002e41c4000880d25224a84328864d00ea01cc9bf806b0002023c1e08a21172900be1288000805309e416040278256018a006c31104462d0a000c027001a000420983fd003202c4023816b010a28e42ac8063005208445b98b4f013201b2014d367134a21643a387d100e200a41718057009607043c7931f249a1bb401740298fa24d9c4d58893134a21648c689a7124a1d1c05b845f036e05441ca8a2b093a022c0ea8099065207043c7924d031a1bb4014408b8972566c0cb93630bb2160449840718e8e244a036c98716b9011e196825f07a2009c006800108260ff400c80b106da07dc1ea80851472029c9af87471352269442c80470f121f441088b73169e204c92684b90dde046c5bd4047814e28e49af89ad11d626948c689a7124a26a44888063137e0db41ea804704760754108818905c64c5469687b521620e546bc93530566151c24685d1086206e40de822d10ca1a1c48c865f0ab61694acb8866808f4d7c4d288590e8e018c1ea806d240a4c7c926878f0dda00bc5b98b4f258e2d72017d35f135a23ac4d3892521620e549a98431093a06cc014c22d0a3a1b3425340278032029c01489bf29ca00041fe8413001a14c412489a7124a22f40588063004e08440e890b10ba60722013c0010826021400680b100c60064196825f00520f441ea89bf29ca22f405383fd0a6209244d38925134a216403880b71352244445b874706da17b40369205263e1e3c37786ed263a0b0c28e851f01ba080c246855b122e22fc3138027167e256c59b402784be203401384c3008e50cc14e85890b1600ba038cb4f168e42c42e98b4480af02641714029805254dc0dc8001078205ac209808506da07dc0068019101a26fc05386830ce21a14ad88003046a077c18e80a9020655ac30884650b9214c445e84db08be2cca014c0b12ace05e4000800d08264a441e080b100c60db40fb832d04be26fc014823503b60c7478183a9129a059c02b812a805300041e0836d040200a202bc383014611a403f404b84460b8a009c3570005003612f805706da0034338825f101a0ba400684b303ee087413985d50ca218d4009800108260ff400c8263069605ac04280a7117a4d9c2eb89a503aa2dcc42c816e802700041bd800d0cd202c4875825f101a0ba42638273040e175432886350a12104c00c8085014e4d9c4d2918d10b2012c1319117063e004c062842b0481012e0008413010a003431a80a726ce269442c918d04be203413986510a120cb403d937f07a20f54009c26308aa07440ea826905010036000841304be20341b681f704e6071c4df800d0026012c03b833902e9012e1b681c7001a2534103825f101a09cc000801302b60e0c4df81f705a600a49838263004614bc1ac4013937e0004009804104c6311a009c9bf04c62aba006c00108260db412f880d04e626fc0e3820703ee004c006804b06420c24138930704c600fc0ab83f12bf61a7c03f404b81620004209836d04be203417482730d06081c0fb80132a6e00644df84c7061a077cab5804b041a098c01f404b937e2034139820704c6445c01f8129015501061e0880d2906012a000c25f065a0f4c000817b0082064c15880c700af0db4177404186da000402082012b51010600c855906da095c0428747080e000412f82ef065a0f4c0bd80b100c6010402b82e3169e2ccc3e8878e80830db412f81f7065a0f4c00082011e05000600c832d04be0f4ca6c9181000218d42ea804106da156433686690ce207dc12b8085080e1d1c9b389a9116e01c4045865f06a2042c131889081170cb412f83d3230219442688201063901c60fb832d04be0f4ca6c90cb101a09bc2698273004e197c0bf877f02160e3417985cb04021adc1b081b104c2094c24d8c4b270e0c0a020c00106da0cb412f83d327521754a6c880d03ee044c10e808a80030cb412f83d3230202c4000963b0082023c1f18cb680830004058963b065a097c1e994d900c605ac86583d5003220341b680710ab207dc12b808502aa4e942b9817f054a01040b94001865a097c1e994d9003202c4031816b21960f5440680e506da01c42ac81f704ae021420385730002042c67f817f054a05ce1838a3916920b8c6518b3280030b04032800081cb0cb412f83d3219602c4047817f02160db403881f701ca0f74343408b8e0e07dc40694830162097c851808b06620aa467282bc8227097c40682e9050a0d8a082c05106a62cda055d56704c6247418f4029aab2097c1848283101a07dc102826101560c74082802928ea073431b8003129a536473f8359088a16f40b9410584be53ac40681f70506097c184820504c21abc18e8657101a0f1c3d540ab863a02c412f880d2ade0cb40558e8707a253640d7899e8163097c1f5836d01620c2408287272702022412f83eb225602d440695e9013e044c25f832a820b02c41f5836d101a097c1849381050604141aa40b186da07dc9c0880d046a02c418e82eb04be0fac8959381101a5364121436f87d619c41b5c0031842) (q (ReplayFast.packedGroup 6 0x30f471980d306920b5c7f584791dbe08ac07e867d06923fac06a8e830ba2417c6b6809d0012573c1378277209a415c0fd86a50499011600c800f0d06014c846800f00da00d40248da3008a54dc4df8251212a137c02d912f04c6029c283847728ae001402180b3008a01b402a8483289a42b404d81590f5607bc04b405b801e01b401a80491b46014c84680d7137e425426f95fd10ee23c402282512a6e015425e805b0aa62944249909720fa1b4ca26405b88de26fc28487412576141c2ac8b3712522ce202ac00f00da00d40248da301ae57f443b88f1210e123402a85531c4e14241f193b31cd20b6c17086c080a71a140074045801e014c02286852119014e007803500da01144df836d212a01246d1808301ae137c79895fd20fa21dc478855b091a126c8439097087e0954ac5404981a654dc436948302ae014a022c683001d00d6007805d006a1a0c7a1403580ba01b400780a3006a1a147a080d101ae375ca418d62806b02bc024800f00ba00d4022808102ba2ffc02d80911ac63d0402f88f106da43fc17d4081811602bc007805d006a0114721808123f21774499887d0122055c0b18ea71e5a343c115811f066e291c79282911e69024602e800f2c9e06fc79280e10456087c7968f1706f20df4015408180ba390c0458049008a003c342836d1e8202040ab81631d4e3cb407b87df1e8e092c792822b2b9d020602e800f00921a147a0836d05f6034ca9b81bf10da03846b18dd709be029c0e4808102024e1a045c05d011602ac05180af0126174c007805d006a513ca3980911d4e03d466840af80ba05340a38e43289e3a9a055c05d001e03240df815d0115028e02e800f09321a147a0409380ba024c048808b8116390a048c05d00da003c0ae944f187a593c0d6822b0121024e007805d006a0114036886311a6022c7219569066e0e74048c15f1e59022e2ca82fa8093003c02e8035008a01b43eb86830d0a094417d8f431e8212640458f2501ba1d8c7a387eb0fee3cb40a9822b23f21654a448e42806b00d40198e4317fe358a022c0450092375a045c05d001e1a147a086831e860bec3eb964f027e055c0ae8ea71c861654372407d826e0b5405740758b8601d202ec00f01a654dc02e815707c61fccb27886d137e006403e8005272e0cb409d8085026644bc1c18a3917d2595c1318dd51e460ad478a407d803226fc007953701a601743f983e300da01de05a8325027628342e18131147101d600c836d058e28e202ec00f0cfa003c02e80e10032344406c813a80d734249ca405d80ba019601f8019027628341318a39053e001412d86412702078a02ec00500460174000939700ca06ac007825106ae021417c8e9880cb003c1288357010a0be46e5405d85da0cbc1b48dce804700149cb81c3001e03849d983f1025219f4688400f80da003c145801100ba14b4011838300ca098c30b8393225e1112032c05d0a5a00644a68547001e008c2798661051652dc2ae8b57036612e414f851d010a0186209800480bb003c33a80230cfe004402e8005065a056c2798117272e018415780010bd62eac5dc836d05da12c418782ff07a1018600285e10b6e44bc08a800121ae098c176807f28ea0f4413588b880bb056c05a850f2bf5003e02e806100ca0174a27800f0a5a25342e6912f188e093426585270e0208f40128a4d0b92101455280970145019602e944f000a019403a806b0f021fc203ad3812781019602e944f129a14b4007824d047a49ac30b80b100ba513c4a6852d001e311c935824d0c2e1ce4131405d800a01dc03a820b225e0174623800f049a49ac38080e50cfe1734293823d149a02aa02ec07500ba1784000808a80bb01d403b926b0a8e0cb403e806500ba093417a871306da029c2e3873f0f420dec4fb86c3045e1d9203ed26b0b86132c293807d0122477416d82e105ea1af43f5836c80ef01d421b800100ee2534045c50f065a16f4176805d07a101de03a84370002520c007836d00d602d45068327129a48cc2ef8675188e098c28380df08ee0c540638077149a0c0203bc34f08ad01ae176806a80eb520c03b80050116024c007811100ea243c19d80f3154a005c13d80b3137e311a079ca4d059e038c0a24075801e00141768001137e1a1c62382510fea179c16f807503ea344411082628127022c03b800501e6243ca3a809306fe0dec03183d10e0a1c2416c825f21da0cbc00c8075025207e450f40f3800a0bb400089bf139a1a1a045c077000a082c2a8926b0c2e018c02e9177049a1c0404583d101e60dec1768ad3053203941b28e4f085e14a2079c24d0e02082c9358617000a311c17680e5a2ca098a045c32d000901de4df8005270201dc0458251016300640da80a7057e1f541508b9f023902ae6238aa501470bf4059408b937e022c34380a3001e09341b6823c814726fc0458687000a4e5c1b681c712c9022e4df80770146022a054cd090629022e03b800529062ee40458c4704c634241b683148117022c71f40a3800a4e0405a81e1188e0944059899500860a7a03bc00527020064a5b86171a220e4c935807700e625342f5811904a1022e9cb8a5e80e305341c0406d901a0012035c32f0675019619683d300bb1c2438782a304ca121429d4047833601946de81991d6100ae0f9802a806f0f1c1e0802f0002) (ReplayFast.packedGroup 6 0x56c40089537141a121c0058c6f08ca514c22e80070abe202c341805d001a0f04275400d818627ec204800f20d9001e002800b02f2001c0089537001a31bc1b6802500521a1400b803d04620604009402980a204641888b430446011c1b58062801b2834a6e8019004a018c028800c8023004400fc01d014d00460088004802f459c315801f051a141a008c9bf0016009400881bb2521004600c89bf002e00a400880330062005c00895a1002e0044ad8800502f600b44d98026805b00b401e836c8063005c0148011005a253429680312b6200441b6803d000a033401a846b03d60b443b6948d1a5e00ec13d8120806b0044ab38026806314b4ad880250782551420d402d802e00a400b880b002200b40e78e19047a08640ed88c10eda00c415b83c1016a30b2018c03b1a5e09ec002802f024100b600b80110abe00944a689bf04a256c4af9802d1a5e00c401d8005005e14c445e80a700ae04846fc88010e8a00d4156827b04ea09fc4d48a8b03221354680850b1c4100c6002802f0a7d00b60198010802f00b4030800b2b9614b400c937f2b6200944a68547005a01cc085837f06f6202c00b8e871c3207945008d2100de13dc17a80010302033439e80e91d5228dc03e808505f2310c0c140178016572c00c894d0836002c09a838326fe0f0473183450a62005c042402d804a002c37b95cb129a14b4ad88005019a00c40ed802c80630094005937f00e601ec4809167042e043a016c0190a62108a012c02d004a0db2016c053005a0b94143808f004a202c020807325424cc40f6807f0062160c4b14031850e0b9402080732542014c998823700f600b401882152ba9014e1728287011e19344df95b1048901061438031038e009432689bf28fa434caa38686804b19340058041016a0094ad085e90992014c0a1864d10164dfc19283a32936288c942817707120f043798228808326fc02c80250bd213240298143000a4dfc0bd864d2b62182401e825100aa02ec0718cb7056e01041978799183d016633f802580a614b432683932b6200940668004804b014c296864d072634a4012805900a614b4326803d099225340c7855d04a221ac25f8ea900b50176191834d0609016e0838e7e80b3014c29690d10c9a00f451487a9108a25342ae8e7d07263864264818f2b62094419a80052ace21ac06680590376097494d81cd070a0adc01b832f04120afa02cc56504fa28f409e40558a8a083c05f4053800a1934005817909921a1433e803d21a6114c43582970142536a009c005274a028415b8012808f0014021822300c60fac056404583ba02dc0b4403f8482052459a403b9a6e29e40ca81991a6900d656582668053011c014403387820012007cee920d2418c8328147087a16ac290400b804600d400481a100da003c34189bf00321a141b687d70066520c07083e3187a344409d81bf0b9a01e403585e504c638e477a8ef900163bb2019c00f0d0a26fc3418035001206840d2806d007600fc6df8dc1093200cc2d28cdd2b5652246d34033803200ca01dc023003226fc004803b00c604ec053912f0c82088c0ea403b801e00240368685003226fc03b4023801201b401180b504a200ec4df8019064a011409d8a0d00e901160048023007626fc032403b8032003c07081bf02ca0f8c0369483004600d400481a1006628342e689bf0d0a02a41319601068213942ac4033801e002433e813a8047094401a8009034206940078023000a034cb1d800105da0cbc6dd94751bfe513c0fc8dad0272018a004c00f006a0114004944f02ae593ca9b80d310da00cc01d800500a64e5c04282f1005e0122029c2f906bd012605681d2807700ec6c34017802e0cbc7074033801200d400789bf006641bc0d183e31c5100ce00786850012513c022803500563a248348cb9110221cc0028a191b360cb40738d2107a500ae00c844c80130064226800900923fd4774803500da00aca41803305ae01140078c3d18be26fc15d90251a1a0164115887d07c2014a024c035001201b4015948300660114007964f02ba0aec4df8d0d197222044398a190092067c029c68520d101263428ef6806735740cf8d9a8013011401a806d001e034c00483d50066520c0708c3d069206fc03c803b04f6048400b8004807726fc3428052806700cc0074009801e0024019c67d05ae011401a800f007e1a14024806900aa126406b84df2bfa21c443b88f110fe156c65c836d00760574b2781ad094e00cc0a981470a961fdc77f403389be126406b95fd10ee23c42ad8033030d0156712819d1ded0126022803500da003c0738bff221238cc01d854b0b2a32e4442890308b21a14024819d1c4a38b452187d7000a0db4000830b2c29012665c88851206165407c8dc51dee1264521847d0fae00140d6836d00020bda01dcdb1033a38ea004c00f00da520c01a80e1037e01e4069834918be30f40228009137e38cc16b81b90d0a012402980d5045600ec77b8e3b1dfa126407c816c80a739b480590010b2a137c038403b845600ea024ce79206a28fc291859500e100ee06a803300763a5474884df062e12ba01dc0d5010600cc01d826f01e2027424c859501f500ee11482ed077a0cdc0b0803b0282220424e8495093221cc849907906ce57f2004c00f006a01b4a4180e1037e01e4041804518be))) (q (ReplayFast.packedGroup 6 0x74400680170e0a1c3c13280850e8e4d044d488b7001e0294000801902e202143a3800304aa0d82007d2170006071c1038005101a000400a81d30d121c843d88803034e003c1444017800200640b887d103aa19044198001000a20340018273034e0754003816b004619440e8857f003205c432089a5231a098c8b4400d8002001400a81d3048e1d82003c00700c6000400c8171000a00540e982ed11ce3842003c00103aa001c00081d1000600640b887d10c820054974804d134e269430e892d231a4d8c25b81a7051e11bc0334007816a000400c81710fa207543208005101a000c97489a5231a235413982630bf100060018005005e0004053800701820014009895125d202b44d28859134e24b4006875925a22da43c68480801b000c0428251014e02b4000800701820404006400f85ee0a9a006c001014e001c060895126d6269442c8b6916e62f6c00640078132000c12880070c6a009400b826f00020014053800312a2002c97484c3134a0b2442c808527ae003a00bc049002b0014001802e8027000c1284001800609440028013014e20ac0008049003e2dcc06c81008027029c3208005000609440008049067e0fc4008808480131a2cacd4003803200240018013002e029c9db89a510b20014021812f00921b2400a401796da08e40da401380060db41d180a7000a1fc42c3804300924e041b792df2c8e0fac04f8bf70112049412e80368013001400c81710542000c3648021064e203400083eb098a0024042801902e2021c4d48937089d002600c81710006591c1504003800a00640098171002e07443ea8003010a00240ea8fdf0c7215fc4d3892d090100260098003010a00248c180250621005e0028019002605c400180850012007c04381d5134a463400b82e30c7a0b8c25c81c90af23c0200bc01f03aa2034a4081a703921a2c0ff4003800a00240008003101a018c0538223010e0be420389a9134a26b445b918d11d64cac19680170dde1bb40108543142a15d43ed819903160b8c2fe802503a9005e0318003014e088c20382f9010e26b4475843107224cac0a789a9126e244445b823b031203b416e849b01b6005c0ea824f2af21a340e44017810e26a448888b7080e0be411d8743004a001c00e804b0c6a07443ed80b70faa09b2004c0090027018c11180a680130064150817080070cbc00483d5000a203400089bf0132004c0018025000e00f405e860f00ae0c44338866d0036520c8b28ccd010a14cc17c80b7044e54ec166400387aa002400280a70132074412f801903aa000c00b8739000a203488c865e802f069c00b8a5a803758f400240038012001400080a7013207442bf863907aa021c4d3801300361f5440089bf04be018c0138003052600a466580a51a160d72014c31b09460cf2013c94d01d618e4002825f07aa20340e486cb068637ec06281a7085a10ac210873909da3fec120810d058a08fa00dc0050002029c3ea880100c619a434187f90fea1fb4093800704d2075431c8a370526284419e8ccb0149004e00480050002029c04c81d10e7e26fc12f83d500c600a400985d10cd21a0c3fc867f0bd2179c3f68127000e07240ea8dfb0c7224a40d38b930e7254ccb2c8a4100ae14440d44013800a02644df83d5002651d4ac68025000e183c188866d0fd1004e1ea8009000a0004053809903a200a44df825f003220341968d0b21960f4412e816b00361fbc01e83a52bd20754009865714b61fa40d3401b800a097c1ea800900020264031832d07a200a4685825d02464dfc1ab8c490a0626fc01383890cda08cc7548b9527ea006c54e804f0622069c215853709c100a600280a7010e26a490b825f0436324c83881d7034e029495181c880130f54002832f014e007c04c81d5010e26948c680090ca20b8c0e4825f2b36005e0b594ea8013029c04389a5231a007c0ea81c90af20fc4171863d097217f40b580088027223c13e810480230ecc1718101169d003e57083b3168900365ae80cf0391002e006800b04a20842005c00d0392001c325800b0536001c31a80a70c9609444a8840910660c644d3400d814e001c325825112a219a4338866d0c6a009440580190812026441989a7134a24b44928859001a02e406790b30e26000459a8b37163e15dc2e9845b09d222c446b812d08de1b0c0b585fb033a09641ad8a97142e304c568400d84a203fc005c0a7000e192c12889510c6a102441989a510b2002c04c84548017001c31a80a70c9609444a88025081220cc4d492170cc6202c00581e9012a003494781fd03da080412a94450dba0114715400d83ba25443618201288a0b2c35d83b102d1002e0038635014e192c1288951004a102441989a70016023418c82128017001c32581d1014e001c31a866d0ce2198c334864b04a225442048833134e247c49689250e8a072420485d30ebe072c22d88b1119a3e5c8458913092e0e6406d8140800f26fc00886850016001c008800d04a207c48b383332c86162c118800102f9003600280110016514c4aa95372b62119401c802508ba001c2af817b0136089400682510d0600bcb1d82ed065e00fc1e5820902962cd40dd84db01de0614629810903b208ac29885a50b060ae46f98866801b002c0068611004a56c40089537141a121c11280071016079c065400d804a) (q (ReplayFast.packedGroup 2 0x24005400d804a001a004c4c305920212003c001000e004c10840078002075400382e3003205c43e8801503a600ac14a89a9116e00245fc8084801300040ea800705c600ac0e48001003205c43e88295000a26948c68008800f000400c81710812000c003816b004600040ea8005003205c40e386510baa) (ReplayFast.packedGroup 0 0x200640b8800d05c619240098007000a00540e980030022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42407 : (runProg 6 (evenMask 217) (s42407,get4 s42407 0) p42407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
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
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h32 h64 h78 h79 h91 h96 h106 h112 h115 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u51 := (R u115 Z2613 115)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u91 Z3040 91) 115) 121)
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have good : Claims4 f s42407 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 (R u53 Z3116 53) 57),Z7675,(R u1 Z4 1)⟩,⟨Z916,Z4125,Z916,Z916⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5265,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2323,Z6983,Z2323,Z2323⟩⟩,⟨⟨(R u1 Z176 1),Z3417,Z7812,(R u1 Z176 1)⟩,⟨Z1098,Z4506,Z1098,Z1098⟩,⟨(R u115 Z1803 115),Z5660,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u112 Z2498 112),Z7133,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u1 Z404 1),Z3649,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u32 Z1202 32),(R (R Z4780 u14 14) u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1973,Z6089,Z1973,Z1973⟩,⟨(R u117 Z2737 117),Z7295,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z3858,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u91 Z1381 91),(R (R Z4898 u14 14) u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u57 Z2102 57),Z6821,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 Z2902 128),Z7458,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u128 Z3197 128),Z7700,(R u65 Z27 65)⟩,⟨(R u4 Z978 4),Z4175,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u32 Z1609 32),Z5290,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2354,Z7019,Z2354,Z2354⟩⟩,⟨⟨Z251,Z3498,Z251,Z251⟩,⟨Z1121,(R Z4566 u106 106),Z1121,Z1121⟩,⟨(R u68 Z1851 68),(R Z5708 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2602,Z7182,Z2602,Z2602⟩⟩,⟨⟨Z469,Z3707,Z469,Z469⟩,⟨(R u57 Z1254 57),(R (R Z4815 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2004,Z6459,Z2004,Z2004⟩,⟨(R u53 Z2760 53),Z7338,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u15 Z718 15),Z3880,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u91 Z1423 91),Z5104,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2161,Z6871,Z2161,Z2161⟩,⟨(R u121 Z2933 121),Z7502,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u128 Z3291 128),Z7736,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),Z4242,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u65 Z1692 65),Z5372,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u15 Z2417 15),Z7059,(R u15 Z2417 15),(R u15 Z2417 15)⟩⟩,⟨⟨(R Z329 u79 79),Z3559,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1154,Z4639,Z1154,Z1154⟩,⟨(R u117 Z1903 117),Z5752,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u115 (R Z2665 u113 113) 115) u123 123),Z7224,(R (R u115 (R Z2665 u113 113) 115) u123 123),(R (R u115 (R Z2665 u113 113) 115) u123 123)⟩⟩,⟨⟨(R u4 Z548 4),Z3739,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1296,(R (R Z4847 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2027,Z6731,Z2027,Z2027⟩,⟨(R u53 Z2809 53),Z7385,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z3994 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1476,(R Z5149 u106 106),Z1476,Z1476⟩,⟨Z2228,Z6912,Z2228,Z2228⟩,⟨(R u57 Z2956 57),Z7575,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3351,Z7764,(R u68 Z159 68)⟩,⟨(R u117 Z1059 117),Z4386,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1744,Z5533,Z1744,Z1744⟩,⟨(R u112 Z2481 112),Z7108,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u68 Z365 68),Z3613,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1175,(R (R (R Z4758 u14 14) u78 78) u106 106),Z1175,Z1175⟩,⟨Z1942,Z5792,Z1942,Z1942⟩,⟨Z2705,Z7257,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z587 68),Z3801,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1330,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1330,Z1330⟩,⟨(R u112 Z2061 112),Z6764,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2866,Z7436,Z2866,Z2866⟩⟩,⟨⟨Z885,(R (R Z4026 u14 14) u78 78),Z885,Z885⟩,⟨Z1509,Z5207,Z1509,Z1509⟩,⟨(R u112 Z2274 112),Z6939,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3073 u64 64),Z7644,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 (R u117 Z3142 117) 121),Z7680,(R u1 Z11 1)⟩,⟨(R (R Z942 u27 27) u51 51),Z4134,(R (R Z942 u27 27) u51 51),(R (R Z942 u27 27) u51 51)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5271 u106 106),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2330,Z6992,Z2330,Z2330⟩⟩,⟨⟨(R u65 Z206 65),Z3424,Z7827,(R u65 Z206 65)⟩,⟨Z1104,Z4518,Z1104,Z1104⟩,⟨Z1818,(R Z5669 u106 106),Z1818,Z1818⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7142,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z422 65),Z3677,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1212,(R (R Z4785 u14 14) u78 78),Z1212,Z1212⟩,⟨Z1977,Z6236,Z1977,Z1977⟩,⟨(R u117 Z2745 117),Z7301,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z706 15),Z3862,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z4902 u14 14) u78 78),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u121 Z2126 121),Z6830,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2914 57),Z7464,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3209,Z7707,(R u65 Z31 65)⟩,⟨(R u4 Z986 4),Z4188,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u32 Z1617 32),Z5302,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R Z2374 u14 14) u48 48),Z7031,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩⟩,⟨⟨(R Z275 u78 78),Z3527,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1125,(R Z4578 u106 106),Z1125,Z1125⟩,⟨(R u68 Z1859 68),Z5717,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2607 u113 113),Z7186,(R Z2607 u113 113),(R Z2607 u113 113)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3713,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1270 121),(R (R Z4820 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2012,Z6481,Z2012,Z2012⟩,⟨(R u117 Z2780 117),Z7344,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u15 Z722 15),Z3884,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1446 u96 96),Z5109,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2196,Z6885,Z2196,Z2196⟩,⟨(R u121 Z2944 121),Z7508,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u128 Z3301 128),Z7743,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1030 53),Z4266,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u65 Z1703 65),Z5384,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u15 Z2421 15),Z7072,(R u15 Z2421 15),(R u15 Z2421 15)⟩⟩,⟨⟨Z334,Z3566,Z334,Z334⟩,⟨Z1160,Z4644,Z1160,Z1160⟩,⟨(R u117 Z1911 117),(R Z5760 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2681,Z7234,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z557 4),Z3746,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1305,(R (R Z4851 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2033,Z6748,Z2033,Z2033⟩,⟨(R u53 Z2822 53),Z7400,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4006 u14 14) u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1487,Z5163,Z1487,Z1487⟩,⟨(R Z2238 u123 123),Z6917,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u121 Z2977 121),Z7602,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3357,Z7784,(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),Z4410,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1762 u106 106),(R Z5542 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u128 (R u112 Z2486 112) 128),Z7113,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩⟩,⟨⟨(R u68 Z372 68),Z3617,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1179,(R (R Z4764 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1949,Z5805,Z1949,Z1949⟩,⟨(R u53 Z2722 53),Z7262,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z595,Z3823,Z595,Z595⟩,⟨Z1336,(R (R Z4873 u14 14) u78 78),Z1336,Z1336⟩,⟨(R u112 Z2070 112),Z6784,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2883 u64 64),Z7440,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z891,(R (R Z4036 u14 14) u78 78),Z891,Z891⟩,⟨Z1518,Z5226,Z1518,Z1518⟩,⟨(R u112 Z2287 112),Z6943,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3078 u64 64),Z7648,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3179 u64 64),Z7689,(R u1 Z16 1)⟩,⟨(R u115 (R u91 Z952 91) 115),(R Z4150 u106 106),(R u115 (R u91 Z952 91) 115),(R u115 (R u91 Z952 91) 115)⟩,⟨(R u15 Z1573 15),Z5277,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2339,Z7003,Z2339,Z2339⟩⟩,⟨⟨(R u65 Z213 65),Z3460,Z7837,(R u65 Z213 65)⟩,⟨Z1113,Z4530,Z1113,Z1113⟩,⟨(R u4 Z1828 4),Z5677,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2576,Z7160,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z430 65),Z3684,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1230 u96 96),(R (R Z4790 u14 14) u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z1984,Z6301,Z1984,Z1984⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7305,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u15 Z710 15),Z3868,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u32 Z1405 32),(R Z5063 u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2140,Z6836,Z2140,Z2140⟩,⟨(R u57 Z2920 57),Z7471,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨Z35,(R Z3233 u64 64),Z7715,Z35⟩,⟨(R u68 Z999 68),Z4200,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5311,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u112 Z2388 112),Z7038,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R Z280 u78 78),Z3534,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1129,Z4606,Z1129,Z1129⟩,⟨(R u68 Z1864 68),Z5724,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2611 u113 113),Z7193,(R Z2611 u113 113),(R Z2611 u113 113)⟩⟩,⟨⟨(R u15 Z506 15),Z3725,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4825 u14 14) u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2018,Z6592,Z2018,Z2018⟩,⟨(R u117 Z2785 117),Z7356,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z3978 u14 14) u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1455,Z5135,Z1455,Z1455⟩,⟨Z2212,Z6898,Z2212,Z2212⟩,⟨(R u57 Z2948 57),Z7518,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u128 (R Z3312 u96 96) 128),Z7749,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),Z4284,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1720,Z5404,Z1720,Z1720⟩,⟨(R u112 Z2432 112),Z7079,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u4 Z341 4),Z3585,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1164,Z4686,Z1164,Z1164⟩,⟨Z1919,(R Z5767 u106 106),Z1919,Z1919⟩,⟨(R u115 Z2693 115),Z7244,(R u115 Z2693 115),(R u115 Z2693 115)⟩⟩,⟨⟨(R u4 Z564 4),Z3776,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1313,(R (R Z4857 u14 14) u78 78),Z1313,Z1313⟩,⟨(R Z2051 u48 48),Z6753,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u117 (R u115 Z2843 115) 117),Z7424,(R u117 (R u115 Z2843 115) 117),(R u117 (R u115 Z2843 115) 117)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4010 u14 14) u78 78) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1498,Z5170,Z1498,Z1498⟩,⟨Z2242,Z6923,Z2242,Z2242⟩,⟨(R u57 Z3000 57),Z7634,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3375,Z7794,(R u68 Z167 68)⟩,⟨Z1077,Z4478,Z1077,Z1077⟩,⟨Z1776,Z5553,Z1776,Z1776⟩,⟨(R u128 (R u112 Z2490 112) 128),Z7119,(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩⟩,⟨⟨(R u68 Z379 68),Z3633,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1184 32),(R (R Z4768 u14 14) u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1961,Z5816,Z1961,Z1961⟩,⟨(R u53 Z2726 53),Z7274,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u15 Z613 15),Z3829,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1340,(R (R Z4879 u14 14) u78 78),Z1340,Z1340⟩,⟨(R u112 Z2076 112),Z6790,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u128 Z2893 128),Z7447,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z899,(R (R Z4042 u14 14) u78 78),Z899,Z899⟩,⟨Z1544,Z5234,Z1544,Z1544⟩,⟨Z2310,Z6953,Z2310,Z2310⟩,⟨Z3092,Z7655,Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3183,Z7695,(R u65 Z21 65)⟩,⟨(R u115 (R u91 Z961 91) 115),Z4165,(R u115 (R u91 Z961 91) 115),(R u115 (R u91 Z961 91) 115)⟩,⟨(R u91 Z1597 91),Z5283,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2346,Z7009,Z2346,Z2346⟩⟩,⟨⟨Z225,Z3488,Z225,Z225⟩,⟨Z1117,Z4550,Z1117,Z1117⟩,⟨(R u4 Z1836 4),Z5697,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2598,Z7176,Z2598,Z2598⟩⟩,⟨⟨Z450,Z3691,Z450,Z450⟩,⟨(R Z1234 u96 96),(R (R Z4796 u14 14) u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1998,Z6425,Z1998,Z1998⟩,⟨(R u53 Z2756 53),Z7332,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u15 Z714 15),Z3876,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u32 Z1412 32),Z5072,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2154,Z6850,Z2154,Z2154⟩,⟨(R u57 Z2927 57),Z7480,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u128 Z3245 128),Z7727,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),Z4218,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5331,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2413,Z7049,Z2413,Z2413⟩⟩,⟨⟨Z304,Z3543,Z304,Z304⟩,⟨Z1150,Z4626,Z1150,Z1150⟩,⟨(R u53 Z1885 53),Z5731,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u115 Z2658 115),Z7199,(R u115 Z2658 115),(R u115 Z2658 115)⟩⟩,⟨⟨(R u91 Z529 91),Z3733,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1290,(R (R Z4841 u14 14) u78 78),Z1290,Z1290⟩,⟨Z2023,Z6721,Z2023,Z2023⟩,⟨(R u117 Z2789 117),Z7365,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z758,(R (R Z3985 u14 14) u78 78),Z758,Z758⟩,⟨Z1471,Z5140,Z1471,Z1471⟩,⟨Z2220,Z6906,Z2220,Z2220⟩,⟨(R u57 Z2952 57),Z7542,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3331,Z7759,(R u4 Z155 4)⟩,⟨Z1044,Z4374,Z1044,Z1044⟩,⟨Z1734,Z5524,Z1734,Z1734⟩,⟨Z2439,Z7091,Z2439,Z2439⟩⟩,⟨⟨(R u4 Z351 4),Z3593,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1169,(R (R Z4752 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1931,(R Z5784 u106 106),Z1931,Z1931⟩,⟨(R u115 Z2700 115),Z7251,(R u115 Z2700 115),(R u115 Z2700 115)⟩⟩,⟨⟨(R u68 Z580 68),Z3783,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1326,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1326,Z1326⟩,⟨(R Z2055 u48 48),Z6759,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2847 117),Z7430,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z869,(R (R Z4015 u14 14) u78 78),Z869,Z869⟩,⟨(R u32 Z1502 32),Z5189,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2264 u48 48),Z6934,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3060,Z7639,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3382,Z7805,(R u68 Z171 68)⟩,⟨Z1088,Z4498,Z1088,Z1088⟩,⟨(R Z1790 u51 51),Z5582,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u128 (R u112 Z2494 112) 128),Z7125,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩⟩,⟨⟨(R u1 Z392 1),Z3642,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1191 32),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1968,Z5836,Z1968,Z1968⟩,⟨(R u53 Z2731 53),Z7283,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z644,Z3835,Z644,Z644⟩,⟨(R u91 Z1372 91),(R (R Z4890 u14 14) u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u57 Z2089 57),Z6812,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2898,Z7451,Z2898,Z2898⟩⟩,⟨⟨Z911,(R (R Z4046 u14 14) u78 78),Z911,Z911⟩,⟨(R (R Z1550 u78 78) u96 96),Z5257,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2319,Z6973,Z2319,Z2319⟩,⟨(R u128 Z3097 128),Z7663,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 (R u53 Z3122 53) 57),Z7676,(R u1 Z5 1)⟩,⟨Z917,Z4126,Z917,Z917⟩,⟨(R u32 Z1557 32),Z5267,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2325,Z6985,Z2325,Z2325⟩⟩,⟨⟨(R u1 Z180 1),Z3418,Z7819,(R u1 Z180 1)⟩,⟨Z1100,Z4507,Z1100,Z1100⟩,⟨(R u115 Z1805 115),(R Z5663 u106 106),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u128 (R u112 Z2499 112) 128),Z7134,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩⟩,⟨⟨(R u65 Z415 65),Z3651,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1205,(R (R Z4781 u14 14) u78 78),Z1205,Z1205⟩,⟨Z1974,Z6145,Z1974,Z1974⟩,⟨(R u117 Z2740 117),Z7296,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z3859,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u91 Z1384 91),(R (R Z4899 u14 14) u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2121 121),Z6823,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2903 128),Z7459,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u128 Z3198 128),Z7701,(R u65 Z28 65)⟩,⟨(R u4 Z980 4),Z4178,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u32 Z1611 32),Z5291,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2356,Z7023,Z2356,Z2356⟩⟩,⟨⟨(R Z254 u14 14),Z3505,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1122,(R Z4573 u106 106),Z1122,Z1122⟩,⟨(R u68 Z1853 68),(R Z5709 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2604,Z7183,Z2604,Z2604⟩⟩,⟨⟨(R Z487 u78 78),Z3708,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1256 u27 27),(R (R (R Z4816 u14 14) u78 78) u106 106),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2007,Z6469,Z2007,Z2007⟩,⟨(R u53 Z2761 53),Z7339,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u15 Z719 15),Z3881,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u91 Z1424 91),(R Z5105 u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2162,Z6875,Z2162,Z2162⟩,⟨(R u121 Z2934 121),Z7504,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨Z88,(R u128 (R u112 Z3293 112) 128),Z7737,Z88⟩,⟨(R u68 Z1016 68),Z4246,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u65 Z1694 65),(R Z5376 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2418,Z7065,Z2418,Z2418⟩⟩,⟨⟨Z330,Z3560,Z330,Z330⟩,⟨Z1155,Z4641,Z1155,Z1155⟩,⟨(R u117 Z1905 117),(R Z5753 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2666,Z7228,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z551 4),Z3741,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1299,(R (R Z4848 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2028,Z6740,Z2028,Z2028⟩,⟨(R u53 Z2810 53),Z7389,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z3996 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1479,(R Z5155 u106 106),Z1479,Z1479⟩,⟨Z2230,Z6913,Z2230,Z2230⟩,⟨(R u121 Z2973 121),Z7585,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3352,Z7773,(R u68 Z160 68)⟩,⟨(R u117 Z1062 117),Z4387,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1750,Z5534,Z1750,Z1750⟩,⟨(R u128 (R u112 Z2483 112) 128),Z7109,(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩⟩,⟨⟨(R u68 Z366 68),Z3614,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1176,(R (R Z4759 u14 14) u78 78),Z1176,Z1176⟩,⟨Z1943,Z5794,Z1943,Z1943⟩,⟨Z2707,Z7259,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z589 68),Z3803,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1333,(R (R Z4868 u14 14) u78 78),Z1333,Z1333⟩,⟨(R u112 Z2064 112),Z6776,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2878,Z7437,Z2878,Z2878⟩⟩,⟨⟨Z887,(R (R Z4033 u14 14) u78 78),Z887,Z887⟩,⟨(R u32 Z1511 32),Z5223,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u112 Z2275 112),Z6940,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3074 u64 64),Z7645,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 (R u117 Z3148 117) 121),Z7682,(R u1 Z12 1)⟩,⟨(R u91 Z945 91),Z4142,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u15 Z1567 15),(R Z5273 u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2332,Z6995,Z2332,Z2332⟩⟩,⟨⟨(R u65 Z207 65),Z3425,Z7833,(R u65 Z207 65)⟩,⟨Z1107,Z4521,Z1107,Z1107⟩,⟨(R u4 Z1822 4),(R Z5670 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7146,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z3680,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1221,(R (R Z4787 u14 14) u78 78),Z1221,Z1221⟩,⟨Z1978,Z6245,Z1978,Z1978⟩,⟨(R u117 Z2749 117),Z7302,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u15 Z707 15),Z3863,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z4903 u14 14) u78 78),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u121 Z2128 121),Z6831,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2916 57),Z7465,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3211,Z7708,(R u65 Z32 65)⟩,⟨(R u4 Z987 4),Z4190,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u32 Z1618 32),Z5308,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u112 Z2376 112),Z7032,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R Z276 u78 78),Z3528,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1126,(R Z4582 u106 106),Z1126,Z1126⟩,⟨(R u68 Z1860 68),Z5721,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2608 u113 113),Z7190,(R Z2608 u113 113),(R Z2608 u113 113)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3716,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1271 121),(R (R Z4822 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2013,Z6488,Z2013,Z2013⟩,⟨(R u117 Z2782 117),Z7349,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u15 Z723 15),Z3885,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1447,Z5113,Z1447,Z1447⟩,⟨Z2198,Z6886,Z2198,Z2198⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u123 123),Z7509,(R (R u121 (R Z2945 u113 113) 121) u123 123),(R (R u121 (R Z2945 u113 113) 121) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u128 (R u112 Z3302 112) 128),Z7744,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),Z4270,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1712,Z5387,Z1712,Z1712⟩,⟨(R u112 Z2428 112),Z7074,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u4 Z335 4),Z3568,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1161,Z4678,Z1161,Z1161⟩,⟨(R u117 Z1913 117),(R Z5764 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2683,Z7235,Z2683,Z2683⟩⟩,⟨⟨(R u4 Z560 4),Z3756,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1308,(R (R Z4853 u14 14) u78 78),Z1308,Z1308⟩,⟨Z2040,Z6749,Z2040,Z2040⟩,⟨(R u117 (R u115 Z2833 115) 117),Z7401,(R u117 (R u115 Z2833 115) 117),(R u117 (R u115 Z2833 115) 117)⟩⟩,⟨⟨Z833,(R (R Z4007 u14 14) u78 78),Z833,Z833⟩,⟨Z1495,Z5164,Z1495,Z1495⟩,⟨(R Z2239 u123 123),Z6920,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 Z2979 121),Z7615,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3359,Z7787,(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),Z4414,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1763 u106 106),(R Z5547 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u112 Z2487 112),Z7114,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u68 Z373 68),Z3619,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1180,(R (R Z4765 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1951,Z5806,Z1951,Z1951⟩,⟨(R u53 Z2723 53),Z7263,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z599,Z3826,Z599,Z599⟩,⟨Z1337,(R (R Z4874 u14 14) u78 78),Z1337,Z1337⟩,⟨(R u112 Z2071 112),Z6785,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2884 u64 64),Z7441,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z892,(R (R Z4038 u14 14) u78 78),Z892,Z892⟩,⟨Z1531,Z5227,Z1531,Z1531⟩,⟨(R Z2292 u106 106),Z6944,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 Z3089 128),Z7649,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3180 u64 64),Z7691,(R u1 Z17 1)⟩,⟨(R u91 Z954 91),(R Z4151 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u91 Z1590 91),Z5279,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2342,Z7005,Z2342,Z2342⟩⟩,⟨⟨(R u65 Z214 65),Z3465,Z7840,(R u65 Z214 65)⟩,⟨Z1114,Z4538,Z1114,Z1114⟩,⟨(R u4 Z1831 4),Z5678,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2581,Z7164,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z431 65),Z3686,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1231,(R (R Z4791 u14 14) u78 78),Z1231,Z1231⟩,⟨Z1986,Z6316,Z1986,Z1986⟩,⟨Z2753,Z7317,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z711 15),Z3873,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u32 Z1406 32),Z5064,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2147,Z6839,Z2147,Z2147⟩,⟨(R u57 Z2921 57),Z7475,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3234 u64 64),Z7719,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),Z4206,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5312,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R (R Z2399 u78 78) u106 106),Z7042,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩⟩,⟨⟨Z281,Z3536,Z281,Z281⟩,⟨Z1132,Z4610,Z1132,Z1132⟩,⟨Z1871,Z5728,Z1871,Z1871⟩,⟨(R u115 Z2645 115),Z7196,(R u115 Z2645 115),(R u115 Z2645 115)⟩⟩,⟨⟨(R Z517 u27 27),Z3726,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 Z1279 121),(R (R Z4838 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2020,Z6677,Z2020,Z2020⟩,⟨(R u117 Z2786 117),Z7357,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z3980 u14 14) u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1464,Z5136,Z1464,Z1464⟩,⟨Z2215,Z6901,Z2215,Z2215⟩,⟨(R u57 Z2949 57),Z7527,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3317,Z7751,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1039 53),Z4290,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1724,Z5415,Z1724,Z1724⟩,⟨(R u112 Z2433 112),Z7083,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u4 Z345 4),Z3586,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1165,Z4714,Z1165,Z1165⟩,⟨Z1924,(R Z5775 u106 106),Z1924,Z1924⟩,⟨(R u115 Z2694 115),Z7245,(R u115 Z2694 115),(R u115 Z2694 115)⟩⟩,⟨⟨(R u4 Z566 4),Z3778,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1316,(R (R Z4858 u14 14) u78 78),Z1316,Z1316⟩,⟨(R Z2052 u48 48),Z6755,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 (R u115 Z2844 115) 117),Z7425,(R u117 (R u115 Z2844 115) 117),(R u117 (R u115 Z2844 115) 117)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4011 u14 14) u78 78) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1499,Z5171,Z1499,Z1499⟩,⟨Z2245,Z6927,Z2245,Z2245⟩,⟨(R u57 Z3002 57),Z7635,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3376,Z7797,(R u68 Z168 68)⟩,⟨Z1081,Z4482,Z1081,Z1081⟩,⟨Z1787,Z5557,Z1787,Z1787⟩,⟨(R u112 Z2491 112),Z7120,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨Z384,Z3635,Z384,Z384⟩,⟨Z1186,(R (R Z4770 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1962,Z5827,Z1962,Z1962⟩,⟨(R u53 Z2727 53),Z7275,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u15 Z614 15),Z3830,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u91 Z1368 91),(R (R Z4880 u14 14) u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2079,Z6794,Z2079,Z2079⟩,⟨(R u128 Z2894 128),Z7448,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z901,(R (R Z4043 u14 14) u78 78),Z901,Z901⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5248 u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2313,Z6961,Z2313,Z2313⟩,⟨Z3094,Z7656,Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3184 u64 64),Z7697,(R u65 Z23 65)⟩,⟨Z970,Z4166,Z970,Z970⟩,⟨(R (R Z1603 u79 79) u96 96),Z5284,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2347,Z7010,Z2347,Z2347⟩⟩,⟨⟨Z228,Z3489,Z228,Z228⟩,⟨Z1118,Z4551,Z1118,Z1118⟩,⟨(R u4 Z1837 4),Z5703,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2599,Z7177,Z2599,Z2599⟩⟩,⟨⟨(R Z461 u14 14),Z3692,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1235,(R (R Z4797 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2000,Z6453,Z2000,Z2000⟩,⟨(R u53 Z2757 53),Z7333,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u15 Z715 15),Z3877,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u32 Z1413 32),Z5074,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2157,Z6853,Z2157,Z2157⟩,⟨(R u57 Z2928 57),Z7483,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u128 Z3246 128),Z7728,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),Z4222,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1659,Z5332,Z1659,Z1659⟩,⟨(R u15 Z2414 15),Z7050,(R u15 Z2414 15),(R u15 Z2414 15)⟩⟩,⟨⟨Z317,Z3550,Z317,Z317⟩,⟨Z1151,Z4634,Z1151,Z1151⟩,⟨(R u53 Z1888 53),Z5742,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R (R u115 (R Z2660 u113 113) 115) u123 123),Z7200,(R (R u115 (R Z2660 u113 113) 115) u123 123),(R (R u115 (R Z2660 u113 113) 115) u123 123)⟩⟩,⟨⟨(R u91 Z535 91),Z3735,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1291,(R (R Z4843 u14 14) u78 78),Z1291,Z1291⟩,⟨Z2024,Z6722,Z2024,Z2024⟩,⟨Z2805,Z7366,Z2805,Z2805⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z3986 u14 14) u78 78),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1473,Z5145,Z1473,Z1473⟩,⟨Z2222,Z6907,Z2222,Z2222⟩,⟨(R u57 Z2953 57),Z7554,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3337,Z7760,(R u4 Z156 4)⟩,⟨(R u117 Z1053 117),Z4378,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1735,Z5526,Z1735,Z1735⟩,⟨Z2441,Z7092,Z2441,Z2441⟩⟩,⟨⟨(R u4 Z352 4),Z3594,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1172,(R (R Z4754 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1935,(R Z5786 u106 106),Z1935,Z1935⟩,⟨(R u115 Z2701 115),Z7252,(R u115 Z2701 115),(R u115 Z2701 115)⟩⟩,⟨⟨(R u68 Z581 68),Z3794,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1327,(R (R (R Z4864 u14 14) u78 78) u106 106),Z1327,Z1327⟩,⟨(R Z2056 u48 48),Z6760,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2848 117),Z7431,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z877,(R (R Z4016 u14 14) u78 78),Z877,Z877⟩,⟨(R u32 Z1504 32),Z5190,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2266,Z6935,Z2266,Z2266⟩,⟨Z3061,Z7640,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3412,Z7806,(R u68 Z172 68)⟩,⟨Z1090,Z4499,Z1090,Z1090⟩,⟨Z1796,Z5584,Z1796,Z1796⟩,⟨(R u112 Z2495 112),Z7128,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R u1 Z395 1),Z3644,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u32 Z1196 32),(R (R Z4775 u14 14) u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1969,Z5860,Z1969,Z1969⟩,⟨(R u53 Z2732 53),Z7284,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z645,Z3837,Z645,Z645⟩,⟨(R u91 Z1373 91),(R (R Z4891 u14 14) u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u57 Z2091 57),Z6814,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u128 Z2899 128),Z7455,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z913,(R (R Z4047 u14 14) u78 78),Z913,Z913⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5258 u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2320,Z6976,Z2320,Z2320⟩,⟨Z3098,Z7664,Z3098,Z3098⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 (R u53 Z3123 53) 57),Z7678,(R u1 Z7 1)⟩,⟨(R Z938 u27 27),Z4127,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5268 u106 106),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2326,Z6986,Z2326,Z2326⟩⟩,⟨⟨(R u1 Z186 1),Z3420,Z7823,(R u1 Z186 1)⟩,⟨Z1101,Z4508,Z1101,Z1101⟩,⟨(R u115 Z1808 115),(R Z5666 u106 106),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u128 (R u112 Z2500 112) 128),Z7135,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩⟩,⟨⟨(R u65 Z418 65),Z3672,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1209,(R (R Z4782 u14 14) u78 78),Z1209,Z1209⟩,⟨Z1975,Z6200,Z1975,Z1975⟩,⟨(R u117 Z2741 117),Z7297,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z650 u78 78),Z3860,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z4900 u14 14) u78 78),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u121 Z2123 121),Z6825,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z2905 128),Z7462,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 Z3199 128),Z7702,(R u65 Z29 65)⟩,⟨(R u4 Z982 4),Z4182,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u32 Z1612 32),Z5299,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2365,Z7024,Z2365,Z2365⟩⟩,⟨⟨Z264,Z3506,Z264,Z264⟩,⟨Z1123,(R Z4574 u106 106),Z1123,Z1123⟩,⟨(R u68 Z1854 68),(R Z5715 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2605,Z7184,Z2605,Z2605⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3710,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4817 u14 14) u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2008,Z6471,Z2008,Z2008⟩,⟨(R u53 Z2762 53),Z7340,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u15 Z720 15),Z3882,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u91 Z1429 91),Z5106,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2189,Z6878,Z2189,Z2189⟩,⟨(R u121 Z2940 121),Z7506,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u128 (R u112 Z3296 112) 128),Z7738,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,Z4247,Z1023,Z1023⟩,⟨(R u65 Z1698 65),(R Z5378 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u15 Z2419 15),Z7068,(R u15 Z2419 15),(R u15 Z2419 15)⟩⟩,⟨⟨(R Z332 u79 79),Z3563,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1157,Z4642,Z1157,Z1157⟩,⟨(R u117 Z1907 117),(R Z5757 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2677,Z7229,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z554 4),Z3743,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1300,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1300,Z1300⟩,⟨Z2029,Z6742,Z2029,Z2029⟩,⟨(R u53 Z2820 53),Z7392,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4002 u14 14) u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1481,Z5157,Z1481,Z1481⟩,⟨Z2233,Z6914,Z2233,Z2233⟩,⟨(R u121 Z2974 121),Z7593,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3353,Z7779,(R u68 Z161 68)⟩,⟨(R u117 Z1064 117),Z4398,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1760 u106 106),Z5536,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u112 Z2484 112),Z7110,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u68 Z367 68),Z3615,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1177,(R (R Z4760 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1945,Z5795,Z1945,Z1945⟩,⟨Z2718,Z7260,Z2718,Z2718⟩⟩,⟨⟨(R u68 Z590 68),Z3806,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1334,(R (R Z4870 u14 14) u78 78),Z1334,Z1334⟩,⟨(R u112 Z2065 112),Z6782,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2880 u64 64),Z7438,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z888,(R (R Z4034 u14 14) u78 78),Z888,Z888⟩,⟨(R u32 Z1513 32),Z5224,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2276,Z6941,Z2276,Z2276⟩,⟨(R Z3075 u64 64),Z7646,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 (R u117 Z3149 117) 121),Z7683,(R u1 Z13 1)⟩,⟨(R u91 Z948 91),Z4143,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1568,(R Z5274 u106 106),Z1568,Z1568⟩,⟨Z2334,Z6997,Z2334,Z2334⟩⟩,⟨⟨(R u65 Z208 65),Z3427,Z7834,(R u65 Z208 65)⟩,⟨Z1108,Z4522,Z1108,Z1108⟩,⟨(R u4 Z1825 4),(R Z5671 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7149,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3682,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1224,(R (R Z4788 u14 14) u78 78),Z1224,Z1224⟩,⟨Z1981,Z6260,Z1981,Z1981⟩,⟨(R u117 Z2750 117),Z7303,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u15 Z708 15),Z3864,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5057,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2131 u106 106),Z6833,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2917 57),Z7466,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3228,Z7709,(R u65 Z33 65)⟩,⟨(R u4 Z989 4),Z4198,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u32 Z1620 32),Z5309,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u112 Z2377 112),Z7034,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z277,Z3530,Z277,Z277⟩,⟨Z1127,(R Z4586 u106 106),Z1127,Z1127⟩,⟨(R u68 Z1862 68),Z5722,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2609 u113 113),Z7191,(R Z2609 u113 113),(R Z2609 u113 113)⟩⟩,⟨⟨Z493,Z3719,Z493,Z493⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4823 u14 14) u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2014,Z6509,Z2014,Z2014⟩,⟨(R u117 Z2783 117),Z7350,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u15 Z724 15),Z3886,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1452,Z5130,Z1452,Z1452⟩,⟨Z2207,Z6891,Z2207,Z2207⟩,⟨Z2946,Z7512,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u128 (R u112 Z3304 112) 128),Z7745,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1033 53),(R Z4274 u106 106),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1714,Z5389,Z1714,Z1714⟩,⟨(R u112 Z2429 112),Z7077,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u4 Z339 4),Z3570,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1162,Z4679,Z1162,Z1162⟩,⟨(R u117 Z1914 117),(R Z5765 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2689 u51 51),Z7238,(R Z2689 u51 51),(R Z2689 u51 51)⟩⟩,⟨⟨(R u4 Z561 4),Z3763,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1310,(R (R Z4855 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2042,Z6751,Z2042,Z2042⟩,⟨(R u117 Z2835 117),Z7407,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4008 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1496,Z5168,Z1496,Z1496⟩,⟨(R Z2240 u123 123),Z6921,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u121 Z2981 121),Z7620,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3372,Z7788,(R u68 Z165 68)⟩,⟨Z1070,Z4470,Z1070,Z1070⟩,⟨(R Z1764 u106 106),(R Z5548 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u128 (R u112 Z2488 112) 128),Z7115,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩⟩,⟨⟨(R u68 Z377 68),Z3620,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1181,(R (R Z4766 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1954,Z5813,Z1954,Z1954⟩,⟨(R u53 Z2724 53),Z7268,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u15 Z611 15),Z3827,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1338,(R (R Z4875 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2072,Z6787,Z2072,Z2072⟩,⟨(R Z2885 u64 64),Z7444,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z895,(R (R Z4040 u14 14) u78 78),Z895,Z895⟩,⟨Z1533,Z5229,Z1533,Z1533⟩,⟨Z2295,Z6947,Z2295,Z2295⟩,⟨(R u128 Z3090 128),Z7650,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3181 u64 64),Z7693,(R u1 Z18 1)⟩,⟨(R u115 Z956 115),Z4154,(R u115 Z956 115),(R u115 Z956 115)⟩,⟨(R u91 Z1592 91),Z5281,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2344,Z7006,Z2344,Z2344⟩⟩,⟨⟨(R u65 Z218 65),Z3467,Z7843,(R u65 Z218 65)⟩,⟨Z1115,Z4542,Z1115,Z1115⟩,⟨(R u4 Z1833 4),Z5684,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2582,Z7167,Z2582,Z2582⟩⟩,⟨⟨Z436,Z3689,Z436,Z436⟩,⟨(R Z1232 u96 96),(R (R Z4793 u14 14) u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z1992,Z6340,Z1992,Z1992⟩,⟨(R u53 Z2754 53),Z7328,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z712 15),Z3874,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u32 Z1407 32),Z5065,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2149,Z6843,Z2149,Z2149⟩,⟨(R u57 Z2922 57),Z7476,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3235 u64 64),Z7720,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),Z4210,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5328,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2401,Z7044,Z2401,Z2401⟩⟩,⟨⟨(R u15 Z289 15),Z3538,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1135,Z4614,Z1135,Z1135⟩,⟨(R u53 Z1874 53),Z5729,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u115 Z2646 115),Z7197,(R u115 Z2646 115),(R u115 Z2646 115)⟩⟩,⟨⟨(R u91 Z522 91),Z3729,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u121 Z1280 121),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2021,Z6714,Z2021,Z2021⟩,⟨(R u117 Z2787 117),Z7359,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z3982 u14 14) u78 78),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1469,Z5137,Z1469,Z1469⟩,⟨Z2217,Z6902,Z2217,Z2217⟩,⟨(R u57 Z2950 57),Z7528,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3319,Z7754,(R u4 Z152 4)⟩,⟨(R u53 Z1041 53),Z4298,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1726,Z5521,Z1726,Z1726⟩,⟨(R u112 Z2435 112),Z7084,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u4 Z346 4),Z3589,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1166,Z4722,Z1166,Z1166⟩,⟨Z1926,(R Z5778 u106 106),Z1926,Z1926⟩,⟨(R u115 Z2697 115),Z7248,(R u115 Z2697 115),(R u115 Z2697 115)⟩⟩,⟨⟨(R u68 Z574 68),Z3780,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1322,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1322,Z1322⟩,⟨Z2053,Z6757,Z2053,Z2053⟩,⟨(R u117 (R u115 Z2845 115) 117),Z7428,(R u117 (R u115 Z2845 115) 117),(R u117 (R u115 Z2845 115) 117)⟩⟩,⟨⟨(R Z859 u113 113),(R (R (R Z4012 u14 14) u78 78) u106 106),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1500,Z5182,Z1500,Z1500⟩,⟨Z2256,Z6928,Z2256,Z2256⟩,⟨(R u57 Z3011 57),Z7637,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3378,Z7800,(R u68 Z169 68)⟩,⟨Z1084,Z4490,Z1084,Z1084⟩,⟨(R Z1788 u51 51),Z5560,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u128 (R u112 Z2492 112) 128),Z7123,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩⟩,⟨⟨Z387,Z3637,Z387,Z387⟩,⟨(R u32 Z1187 32),(R (R Z4772 u14 14) u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1963,Z5834,Z1963,Z1963⟩,⟨(R u53 Z2728 53),Z7279,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u15 Z615 15),Z3832,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u91 Z1369 91),(R (R Z4881 u14 14) u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2083,Z6800,Z2083,Z2083⟩,⟨(R u128 Z2896 128),Z7449,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z903,(R (R Z4044 u14 14) u78 78),Z903,Z903⟩,⟨(R Z1548 u96 96),Z5250,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2316,Z6971,Z2316,Z2316⟩,⟨(R u128 Z3095 128),Z7657,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3195 128),Z7698,(R u65 Z24 65)⟩,⟨(R u4 Z973 4),Z4167,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u32 Z1607 32),Z5288,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2348,Z7013,Z2348,Z2348⟩⟩,⟨⟨(R Z249 u14 14),Z3493,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1119,(R Z4554 u106 106),Z1119,Z1119⟩,⟨(R u4 Z1838 4),Z5705,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2600,Z7178,Z2600,Z2600⟩⟩,⟨⟨(R Z462 u14 14),Z3694,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u57 Z1242 57),(R (R Z4798 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2001,Z6456,Z2001,Z2001⟩,⟨(R u53 Z2758 53),Z7334,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u15 Z716 15),Z3878,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1418 u27 27),Z5087,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2159,Z6860,Z2159,Z2159⟩,⟨(R u57 Z2929 57),Z7486,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u128 Z3247 128),Z7733,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),Z4230,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u1 Z1663 1),Z5355,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2415,Z7053,Z2415,Z2415⟩⟩,⟨⟨Z323,Z3553,Z323,Z323⟩,⟨Z1152,Z4637,Z1152,Z1152⟩,⟨(R u53 Z1891 53),Z5750,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R u115 (R Z2661 u113 113) 115) u123 123),Z7209,(R (R u115 (R Z2661 u113 113) 115) u123 123),(R (R u115 (R Z2661 u113 113) 115) u123 123)⟩⟩,⟨⟨(R Z541 u79 79),Z3737,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1293,(R (R Z4845 u14 14) u78 78),Z1293,Z1293⟩,⟨Z2025,Z6725,Z2025,Z2025⟩,⟨Z2806,Z7367,Z2806,Z2806⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z3987 u14 14) u78 78),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1474,Z5146,Z1474,Z1474⟩,⟨Z2224,Z6908,Z2224,Z2224⟩,⟨(R u57 Z2954 57),Z7568,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3339,Z7761,(R u4 Z157 4)⟩,⟨(R u117 Z1056 117),Z4379,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1736,Z5530,Z1736,Z1736⟩,⟨Z2444,Z7104,Z2444,Z2444⟩⟩,⟨⟨(R u4 Z353 4),Z3595,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1173,(R (R Z4756 u14 14) u78 78),Z1173,Z1173⟩,⟨Z1937,(R Z5787 u106 106),Z1937,Z1937⟩,⟨Z2703,Z7253,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z583 68),Z3797,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1328,(R (R (R Z4865 u14 14) u78 78) u106 106),Z1328,Z1328⟩,⟨(R u112 Z2058 112),Z6761,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2859,Z7434,Z2859,Z2859⟩⟩,⟨⟨Z879,(R (R Z4018 u14 14) u78 78),Z879,Z879⟩,⟨Z1505,Z5191,Z1505,Z1505⟩,⟨(R Z2268 u48 48),Z6936,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3062,Z7641,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3413,Z7809,(R u68 Z173 68)⟩,⟨Z1093,Z4502,Z1093,Z1093⟩,⟨(R u115 Z1797 115),(R Z5653 u106 106),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u128 (R u112 Z2496 112) 128),Z7129,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩⟩,⟨⟨(R u1 Z398 1),Z3645,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1197 32),(R (R Z4776 u14 14) u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1971,Z5861,Z1971,Z1971⟩,⟨(R u53 Z2735 53),Z7287,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3841,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u91 Z1375 91),(R (R Z4892 u14 14) u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u57 Z2093 57),Z6818,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u128 Z2900 128),Z7456,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z914,(R (R Z4048 u14 14) u78 78),Z914,Z914⟩,⟨Z1553,Z5259,Z1553,Z1553⟩,⟨Z2321,Z6979,Z2321,Z2321⟩,⟨(R Z3102 u123 123),Z7665,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 (R u117 Z3136 117) 121),Z7679,(R u1 Z8 1)⟩,⟨(R (R Z941 u27 27) u51 51),Z4133,(R (R Z941 u27 27) u51 51),(R (R Z941 u27 27) u51 51)⟩,⟨(R u32 Z1562 32),(R Z5269 u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2328,Z6989,Z2328,Z2328⟩⟩,⟨⟨(R u65 Z202 65),Z3422,Z7824,(R u65 Z202 65)⟩,⟨Z1103,(R Z4514 u106 106),Z1103,Z1103⟩,⟨Z1813,(R Z5668 u106 106),Z1813,Z1813⟩,⟨(R u112 Z2502 112),Z7140,(R u112 Z2502 112),(R u112 Z2502 112)⟩⟩,⟨⟨(R u65 Z421 65),Z3675,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1211,(R (R Z4783 u14 14) u78 78),Z1211,Z1211⟩,⟨Z1976,Z6224,Z1976,Z1976⟩,⟨(R u117 Z2744 117),Z7298,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z651 u79 79),Z3861,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z4901 u14 14) u78 78),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u121 Z2125 121),Z6826,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2908,Z7463,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 Z3200 128),Z7706,(R u65 Z30 65)⟩,⟨(R u4 Z984 4),Z4186,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u32 Z1614 32),Z5301,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2370 u14 14) u48 48),Z7028,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩⟩,⟨⟨Z270,Z3517,Z270,Z270⟩,⟨Z1124,(R Z4575 u106 106),Z1124,Z1124⟩,⟨(R u68 Z1857 68),(R Z5716 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2606,Z7185,Z2606,Z2606⟩⟩,⟨⟨(R Z490 u106 106),Z3712,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1268 121),(R (R Z4818 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2010,Z6477,Z2010,Z2010⟩,⟨(R u53 Z2763 53),Z7343,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u15 Z721 15),Z3883,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u91 Z1430 91),Z5107,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2194,Z6884,Z2194,Z2194⟩,⟨(R u121 Z2941 121),Z7507,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u128 (R u112 Z3298 112) 128),Z7742,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),Z4258,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u65 Z1700 65),(R Z5379 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u15 Z2420 15),Z7071,(R u15 Z2420 15),(R u15 Z2420 15)⟩⟩,⟨⟨(R Z333 u79 79),Z3564,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1158,Z4643,Z1158,Z1158⟩,⟨(R u117 Z1909 117),(R Z5759 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2680,Z7233,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z555 4),Z3745,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1302,(R (R Z4850 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2030,Z6745,Z2030,Z2030⟩,⟨(R u53 Z2821 53),Z7395,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4004 u14 14) u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1485,Z5161,Z1485,Z1485⟩,⟨(R Z2236 u123 123),Z6915,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u121 Z2976 121),Z7594,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3355,Z7783,(R u68 Z162 68)⟩,⟨(R u117 Z1065 117),Z4406,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1761,Z5540,Z1761,Z1761⟩,⟨(R u112 Z2485 112),Z7112,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u68 Z371 68),Z3616,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1178,(R (R Z4762 u14 14) u78 78),Z1178,Z1178⟩,⟨Z1948,Z5803,Z1948,Z1948⟩,⟨(R u53 Z2721 53),Z7261,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3809,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1335,(R (R Z4872 u14 14) u78 78),Z1335,Z1335⟩,⟨(R u112 Z2067 112),Z6783,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2881 u64 64),Z7439,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z890,(R (R Z4035 u14 14) u78 78),Z890,Z890⟩,⟨(R u32 Z1515 32),(R Z5225 u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u112 Z2285 112),Z6942,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3077 u64 64),Z7647,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3158,Z7688,(R u1 Z14 1)⟩,⟨(R u115 Z950 115),Z4146,(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u15 Z1569 15),(R Z5275 u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2336,Z6998,Z2336,Z2336⟩⟩,⟨⟨(R u65 Z212 65),Z3430,Z7835,(R u65 Z212 65)⟩,⟨Z1110,Z4523,Z1110,Z1110⟩,⟨(R u4 Z1827 4),Z5672,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2560,Z7155,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z428 65),Z3683,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1229 u96 96),(R (R (R Z4789 u14 14) u78 78) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1982,Z6284,Z1982,Z1982⟩,⟨(R u117 Z2751 117),Z7304,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u15 Z709 15),Z3866,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1394,Z5059,Z1394,Z1394⟩,⟨Z2138,Z6835,Z2138,Z2138⟩,⟨(R u57 Z2918 57),Z7468,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3232 u64 64),Z7712,(R u65 Z34 65)⟩,⟨(R u4 Z990 4),Z4199,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u32 Z1623 32),Z5310,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2382,Z7037,Z2382,Z2382⟩⟩,⟨⟨(R Z279 u78 78),Z3531,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1128,Z4590,Z1128,Z1128⟩,⟨(R u68 Z1863 68),Z5723,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2610 u113 113),Z7192,(R Z2610 u113 113),(R Z2610 u113 113)⟩⟩,⟨⟨(R u15 Z500 15),Z3722,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4824 u14 14) u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2016,Z6577,Z2016,Z2016⟩,⟨(R u117 Z2784 117),Z7353,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z725 15),Z3907,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1453,Z5134,Z1453,Z1453⟩,⟨Z2210,Z6895,Z2210,Z2210⟩,⟨(R u57 Z2947 57),Z7514,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u128 (R u112 Z3307 112) 128),Z7746,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1036 53),Z4282,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1717,Z5394,Z1717,Z1717⟩,⟨(R u112 Z2430 112),Z7078,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u4 Z340 4),Z3581,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1163,Z4682,Z1163,Z1163⟩,⟨(R u117 Z1917 117),(R Z5766 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2690 u51 51),Z7239,(R Z2690 u51 51),(R Z2690 u51 51)⟩⟩,⟨⟨(R u4 Z563 4),Z3775,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1311,(R (R Z4856 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2046,Z6752,Z2046,Z2046⟩,⟨(R u117 Z2836 117),Z7420,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4009 u14 14) u78 78) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1497,Z5169,Z1497,Z1497⟩,⟨(R Z2241 u123 123),Z6922,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R Z2998 u106 106),Z7633,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3373,Z7791,(R u68 Z166 68)⟩,⟨Z1076,(R Z4474 u106 106),Z1076,Z1076⟩,⟨Z1765,Z5551,Z1765,Z1765⟩,⟨(R u112 Z2489 112),Z7118,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨(R u68 Z378 68),Z3632,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1182,(R (R Z4767 u14 14) u78 78),Z1182,Z1182⟩,⟨Z1957,Z5814,Z1957,Z1957⟩,⟨(R u53 Z2725 53),Z7269,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u15 Z612 15),Z3828,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1339,(R (R Z4877 u14 14) u78 78),Z1339,Z1339⟩,⟨(R u112 Z2073 112),Z6789,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u128 Z2890 128),Z7445,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z897,(R (R Z4041 u14 14) u78 78),Z897,Z897⟩,⟨Z1535,Z5233,Z1535,Z1535⟩,⟨Z2299,Z6949,Z2299,Z2299⟩,⟨(R u128 Z3091 128),Z7652,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3182 u64 64),Z7694,(R u65 Z20 65)⟩,⟨(R u115 (R u91 Z958 91) 115),Z4158,(R u115 (R u91 Z958 91) 115),(R u115 (R u91 Z958 91) 115)⟩,⟨Z1594,Z5282,Z1594,Z1594⟩,⟨Z2345,Z7007,Z2345,Z2345⟩⟩,⟨⟨(R u65 Z219 65),Z3483,Z7846,(R u65 Z219 65)⟩,⟨Z1116,Z4546,Z1116,Z1116⟩,⟨(R u4 Z1834 4),Z5686,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2585,Z7173,Z2585,Z2585⟩⟩,⟨⟨Z440,Z3690,Z440,Z440⟩,⟨(R Z1233 u96 96),(R (R Z4795 u14 14) u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z1995,Z6377,Z1995,Z1995⟩,⟨(R u53 Z2755 53),Z7329,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u15 Z713 15),Z3875,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1409,Z5071,Z1409,Z1409⟩,⟨Z2151,Z6845,Z2151,Z2151⟩,⟨(R u57 Z2926 57),Z7479,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3237,Z7723,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4214 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5329,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2412,Z7048,Z2412,Z2412⟩⟩,⟨⟨(R u15 Z301 15),Z3540,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1137,Z4618,Z1137,Z1137⟩,⟨(R u53 Z1879 53),Z5730,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u115 Z2649 115),Z7198,(R u115 Z2649 115),(R u115 Z2649 115)⟩⟩,⟨⟨Z523,Z3732,Z523,Z523⟩,⟨Z1288,(R (R Z4840 u14 14) u78 78),Z1288,Z1288⟩,⟨Z2022,Z6716,Z2022,Z2022⟩,⟨(R u117 Z2788 117),Z7362,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z3984 u14 14) u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1470,Z5139,Z1470,Z1470⟩,⟨Z2219,Z6905,Z2219,Z2219⟩,⟨(R u57 Z2951 57),Z7540,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3325,Z7756,(R u4 Z154 4)⟩,⟨(R u53 Z1043 53),Z4306,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1729,Z5523,Z1729,Z1729⟩,⟨Z2438,Z7087,Z2438,Z2438⟩⟩,⟨⟨(R u4 Z347 4),Z3591,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1167,(R (R Z4751 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1928,(R Z5783 u106 106),Z1928,Z1928⟩,⟨(R u115 Z2699 115),Z7250,(R u115 Z2699 115),(R u115 Z2699 115)⟩⟩,⟨⟨(R u68 Z577 68),Z3782,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1325,(R (R (R Z4860 u14 14) u78 78) u106 106),Z1325,Z1325⟩,⟨(R Z2054 u48 48),Z6758,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u117 Z2846 117),Z7429,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z864,(R (R Z4014 u14 14) u78 78),Z864,Z864⟩,⟨(R u32 Z1501 32),Z5188,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2258,Z6929,Z2258,Z2258⟩,⟨Z3052,Z7638,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3380,Z7803,(R u68 Z170 68)⟩,⟨Z1087,Z4491,Z1087,Z1087⟩,⟨(R Z1789 u51 51),Z5564,(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨(R u112 Z2493 112),Z7124,(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨(R u1 Z389 1),Z3641,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1190 32),(R (R Z4773 u14 14) u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1966,Z5835,Z1966,Z1966⟩,⟨(R u53 Z2729 53),Z7280,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z618,Z3833,Z618,Z618⟩,⟨(R u91 Z1370 91),(R (R Z4882 u14 14) u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2086 57),Z6803,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2897,Z7450,Z2897,Z2897⟩⟩,⟨⟨Z908,(R (R Z4045 u14 14) u78 78),Z908,Z908⟩,⟨(R (R Z1549 u78 78) u96 96),Z5256,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2318,Z6972,Z2318,Z2318⟩,⟨(R u128 Z3096 128),Z7661,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3196 128),Z7699,(R u65 Z25 65)⟩,⟨(R u4 Z976 4),Z4174,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u32 Z1608 32),Z5289,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2353,Z7018,Z2353,Z2353⟩⟩,⟨⟨(R Z250 u14 14),Z3495,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1120,(R Z4558 u106 106),Z1120,Z1120⟩,⟨(R u68 Z1848 68),Z5706,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2601,Z7179,Z2601,Z2601⟩⟩,⟨⟨Z464,Z3696,Z464,Z464⟩,⟨(R u57 Z1253 57),(R (R Z4814 u14 14) u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2003,Z6457,Z2003,Z2003⟩,⟨(R u53 Z2759 53),Z7337,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u15 Z717 15),Z3879,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u91 Z1422 91),Z5103,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2160,Z6866,Z2160,Z2160⟩,⟨(R u121 Z2931 121),Z7501,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3263 u123 123),Z7735,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),Z4238,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u65 Z1689 65),Z5365,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u15 Z2416 15),Z7057,(R u15 Z2416 15),(R u15 Z2416 15)⟩⟩,⟨⟨(R Z328 u79 79),Z3557,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1153,Z4638,Z1153,Z1153⟩,⟨(R u117 Z1900 117),Z5751,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u115 (R Z2663 u113 113) 115) u123 123),Z7212,(R (R u115 (R Z2663 u113 113) 115) u123 123),(R (R u115 (R Z2663 u113 113) 115) u123 123)⟩⟩,⟨⟨Z546,Z3738,Z546,Z546⟩,⟨Z1294,(R (R Z4846 u14 14) u78 78),Z1294,Z1294⟩,⟨Z2026,Z6728,Z2026,Z2026⟩,⟨(R u53 Z2808 53),Z7374,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z3988 u14 14) u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1475,Z5147,Z1475,Z1475⟩,⟨Z2226,Z6911,Z2226,Z2226⟩,⟨(R u57 Z2955 57),Z7574,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3341,Z7763,(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),(R Z4382 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1738,(R Z5532 u106 106),Z1738,Z1738⟩,⟨(R Z2453 u79 79),Z7107,(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u68 Z361 68),Z3596,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1174,(R (R Z4757 u14 14) u78 78),Z1174,Z1174⟩,⟨Z1939,(R Z5788 u106 106),Z1939,Z1939⟩,⟨Z2704,Z7254,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z586 68),Z3799,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1329,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1329,Z1329⟩,⟨Z2059,Z6762,Z2059,Z2059⟩,⟨Z2865,Z7435,Z2865,Z2865⟩⟩,⟨⟨Z882,(R (R Z4020 u14 14) u78 78),Z882,Z882⟩,⟨Z1507,Z5194,Z1507,Z1507⟩,⟨(R u112 Z2273 112),Z6937,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3072,Z7643,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3415,Z7810,(R u68 Z174 68)⟩,⟨Z1096,Z4505,Z1096,Z1096⟩,⟨Z1802,Z5654,Z1802,Z1802⟩,⟨(R u128 (R u112 Z2497 112) 128),Z7132,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩⟩,⟨⟨(R u1 Z401 1),Z3647,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u32 Z1200 32),(R (R Z4778 u14 14) u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1972,Z5869,Z1972,Z1972⟩,⟨(R u53 Z2736 53),Z7290,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z3854,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u91 Z1379 91),(R (R Z4893 u14 14) u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u57 Z2095 57),Z6819,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2901,Z7457,Z2901,Z2901⟩⟩,⟨⟨Z915,Z4122,Z915,Z915⟩,⟨(R u32 Z1555 32),Z5260,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2322,Z6982,Z2322,Z2322⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7674,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42407 ok42407)
