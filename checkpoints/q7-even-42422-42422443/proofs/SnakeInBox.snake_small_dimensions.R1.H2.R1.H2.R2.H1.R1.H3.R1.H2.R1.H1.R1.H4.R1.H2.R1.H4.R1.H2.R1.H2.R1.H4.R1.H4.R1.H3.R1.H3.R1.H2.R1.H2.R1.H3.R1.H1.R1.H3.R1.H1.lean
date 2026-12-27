import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s36878 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227927) (lf 1044938478381236256) (lf 90117)) (node (lf 15637749927) (lf 963865988372807726) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 113263388508236) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394310) (lf 1022439175163199568) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11476787339) (lf 3260743) (lf 7674701309857208188966) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 102266124582956) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858267791) (lf 138553901154406) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315693645) (lf 855787292689154060) (lf 7315693645) (lf 7315693645))) (node (node (lf 10604437638) (lf 3391859) (lf 7305793459875714990136) (lf 10604437638)) (node (lf 3825639449) (lf 981880383795314734) (lf 3825639449) (lf 3825639449)) (node (lf 52232641470487) (lf 1022418280549646358) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121131109) (lf 8117504219226196017166) (lf 8121131109) (lf 8121131109))) (node (node (lf 122608365592719) (lf 9060614198) (lf 1153049061915164752) (lf 122608365592719)) (node (lf 13356277955) (lf 136347495825460) (lf 13356277955) (lf 13356277955)) (node (lf 14832853197) (lf 1022421580829409328) (lf 14832853197) (lf 14832853197)) (node (lf 14020088513050675347548) (lf 6051252716781923729434) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1597603) (lf 3309861) (lf 8560181050895361425440) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 125354929586230) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 9372081008709192351820) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642281) (lf 5903633720499123699724) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13758734477) (lf 3490135) (lf 7969822198936891752496) (lf 13758734477)) (node (lf 8781442908838841073806) (lf 119858310889516) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 1135033558256975974) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 1153040261258608652) (lf 7584210991) (lf 7584210991))) (node (node (lf 10671579275) (lf 3473789) (lf 891817192441036862) (lf 10671579275)) (node (lf 94905178124557991190806554) (lf 119852807667764) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122609976533143) (lf 124807187480602) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800679) (lf 8560009908611962896406) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013838499) (lf 112157702848519) (lf 12013838499) (lf 12013838499)) (node (lf 125907571876035) (lf 1135020364117164086) (lf 125907571876035) (lf 125907571876035)) (node (lf 122610245099679) (lf 1022431476971077688) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358953183) (lf 882808891392950298) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 598023) (lf 3522863) (lf 7674674287159932289060) (lf 598023)) (node (lf 11068532859376786292748) (lf 1035947771666677850) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912724082885) (lf 125358687682646) (lf 114912724082885) (lf 114912724082885)) (node (lf 909421) (lf 6789122472035066576908) (lf 909421) (lf 909421))) (node (node (lf 6420178585566483398790) (lf 3277151) (lf 8560145030894435418160) (lf 6420178585566483398790)) (node (lf 97318524526737) (lf 9372080991117006307372) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912791167120) (lf 103363489062924) (lf 114912791167120) (lf 114912791167120)) (node (lf 13577312605488510992464) (lf 6789122473134578204686) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1810587) (lf 918828887084204039) (lf 140751985410136) (lf 1810587)) (node (lf 4228341815) (lf 1026932871938015284) (lf 4228341815) (lf 4228341815)) (node (lf 14564384969) (lf 1022431475360464928) (lf 14564384969) (lf 14564384969)) (node (lf 13872496543863466033208) (lf 1153018271696814102) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 125355601207458) (lf 15436144742) (lf 125355601207458) (lf 125355601207458)) (node (lf 127007083520195) (lf 17046683702) (lf 127007083520195) (lf 127007083520195)) (node (lf 811043) (lf 124808529936464) (lf 811043) (lf 811043)) (node (lf 141304291885304) (lf 7674584212968361459744) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1646737) (lf 3350935) (lf 8560280132286187012132) (lf 1646737)) (node (lf 6936768500368374268044) (lf 8043564137036567134252) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523139599) (lf 14630649946) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941675) (lf 7231871351402665394188) (lf 1941675) (lf 1941675))) (node (node (lf 10805715087) (lf 3260777) (lf 8560280138883256778800) (lf 10805715087)) (node (lf 1387172460663054386) (lf 102266258800686) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1728709) (lf 1022413881966198798) (lf 1728709) (lf 1728709)) (node (lf 2023669) (lf 8117360104038119899150) (lf 2023669) (lf 2023669))) (node (node (lf 122606352326811) (lf 1035923580867362862) (lf 8560226106682844512324) (lf 122606352326811)) (node (lf 139650796044446) (lf 1144034160575987764) (lf 139650796044446) (lf 139650796044446)) (node (lf 122610245066907) (lf 140752723410980) (lf 122610245066907) (lf 122610245066907)) (node (lf 9187586568371679461560) (lf 7674701301061115166742) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1035923583082487942) (lf 783720903766032428) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436416069) (lf 963872582355566650) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041039229124) (lf 1022431477373730878) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260681) (lf 8560081971703559094304) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548871) (lf 3162395) (lf 7674701306558673305632) (lf 548871)) (node (lf 12416589993) (lf 95668115734574) (lf 12416589993) (lf 12416589993)) (node (lf 5167996939) (lf 125358016593996) (lf 5167996939) (lf 5167996939)) (node (lf 9076870067985174806694) (lf 1022439175700070488) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7453250302387237781643) (lf 3457357) (lf 1153030367398641702) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 8043699245025388494892) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609439695047) (lf 17046683760) (lf 122609439695047) (lf 122609439695047)) (node (lf 7315497005) (lf 1044938477039058956) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825410071) (lf 3252619) (lf 7674737348549831868472) (lf 3825410071)) (node (lf 94300641405253634983526424) (lf 11677859886) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103367511432038939215151126) (lf 1022425977131155478) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852564533) (lf 1153043559927758862) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191210140627843104910) (lf 12482723845) (lf 1153049062854688862) (lf 8191210140627843104910)) (node (lf 8338874188302428700867) (lf 918836583665713206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2072797) (lf 1022435874480783408) (lf 2072797) (lf 2072797)) (node (lf 141304224522429) (lf 7674566195271317061658) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 565253) (lf 3260711) (lf 1153035864554209312) (lf 565253)) (node (lf 11611234443) (lf 1144016570537721914) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 125358150811726) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608659657) (lf 7231799293808627335180) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9961593089371192508422) (lf 3277145) (lf 1153022671488221232) (lf 9961593089371192508422)) (node (lf 1450033) (lf 125355869110316) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 1135043453861691504) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735119) (lf 5903633721598635327502) (lf 8523735119) (lf 8523735119))) (node (node (lf 14698111115) (lf 3408255) (lf 140750240579646) (lf 14698111115)) (node (lf 103916399648923) (lf 136347495350324) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798002144061571222) (lf 1022438072027676698) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798647) (lf 846767999477399574) (lf 7986798647) (lf 7986798647))) (node (node (lf 8338730055520019054755) (lf 13825531982) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758963909) (lf 1035945568885194806) (lf 13758963909) (lf 13758963909)) (node (lf 140202699579599) (lf 1044959920468590648) (lf 140202699579599) (lf 140202699579599)) (node (lf 141304358756543) (lf 8560172040397571784730) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 598021) (lf 3473717) (lf 855787294299766820) (lf 598021)) (node (lf 97318390292621) (lf 1294448) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 138552827412566) (lf 114912724033677) (lf 114912724033677)) (node (lf 892971) (lf 7305631306099873546252) (lf 892971) (lf 892971))) (node (node (lf 1187857) (lf 3391845) (lf 8117450194722365145136) (lf 1187857)) (node (lf 97318457409680) (lf 11677368366) (lf 97318457409680) (lf 97318457409680)) (node (lf 5839151171) (lf 1022425976460066828) (lf 5839151171) (lf 5839151171)) (node (lf 13577312604388730732592) (lf 7674566188674247294990) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1548449) (lf 11543085063) (lf 140753059151976) (lf 1548449)) (node (lf 8523341879) (lf 13825065012) (lf 8523341879) (lf 8523341879)) (node (lf 1794139) (lf 1044959918857977888) (lf 1794139) (lf 1794139)) (node (lf 136905775456441) (lf 8117396137233185439766) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 30239724199971) (lf 16912449543) (lf 30239724199971) (lf 30239724199971)) (node (lf 127008023044291) (lf 1117019159478976566) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859747) (lf 124809335242844) (lf 1859747) (lf 1859747)) (node (lf 3162371) (lf 7010510433512864399392) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006739467) (lf 3473729) (lf 8560081975002093977638) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 9150368781461153497132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784527) (lf 9298194960918998990938) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958059) (lf 7231916387398939181068) (lf 1958059) (lf 1958059))) (node (node (lf 11879456909) (lf 3391851) (lf 1153049059767681072) (lf 11879456909)) (node (lf 34638441930775) (lf 9371783754641110941742) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777861) (lf 1022421578547707918) (lf 1777861) (lf 1777861)) (node (lf 2007219) (lf 7305739393590442262542) (lf 2007219) (lf 2007219))) (node (node (lf 105014166282383) (lf 112155286732805) (lf 1153042464039993412) (lf 105014166282383)) (node (lf 4228325425) (lf 16643981364) (lf 4228325425) (lf 4228325425)) (node (lf 9224371956933029609626) (lf 124807187578918) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1040507) (lf 8191237156723686408214) (lf 1040507) (lf 1040507))) (node (node (lf 3288670247) (lf 918828892587393068) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 981886980865081402) (lf 7047094345) (lf 7047094345)) (node (lf 9003074083391570215076) (lf 1022431477776384068) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195149) (lf 7231952427191074488352) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286739) (lf 3178785) (lf 8560145022098342395936) (lf 286739)) (node (lf 1400875) (lf 117658348077108) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 138552156323916) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642343) (lf 140752723869788) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000834017446539126980612) (lf 3457359) (lf 1153035864956862502) (lf 81000834017446539126980612)) (node (lf 131403519221903) (lf 9298077842039919706156) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532684431) (lf 9150621013826612281444) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484301) (lf 7674728317161321299980) (lf 16980484301) (lf 16980484301))) (node (node (lf 5973155865) (lf 3449251) (lf 8191291218610912624696) (lf 5973155865)) (node (lf 16644513960) (lf 8486529190285791756334) (lf 16644513960) (lf 16644513960)) (node (lf 119311441748119) (lf 1130525562327777302) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 6493974572352735019030) (lf 16980549861) (lf 16980549861))) (node (node (lf 158331889188880) (lf 102263641997370) (lf 158331889188880) (lf 158331889188880)) (node (lf 55530505150531) (lf 102262098051126) (lf 55530505150531) (lf 55530505150531)) (node (lf 69825364451415) (lf 140752723509296) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445872513899808129212) (lf 6789194537325686030362) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 319495) (lf 3391789) (lf 1153043561135718432) (lf 319495)) (node (lf 12550758563) (lf 1135019266887614540) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140365) (lf 138552290541646) (lf 51132727140365) (lf 51132727140365)) (node (lf 136904835899593) (lf 8559964867118130970636) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 87420906365067) (lf 3440987) (lf 936852088397889584) (lf 87420906365067)) (node (lf 7583703087) (lf 138550008840236) (lf 7583703087) (lf 7583703087)) (node (lf 12396576851988690042896) (lf 1022395190134030348) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040911055) (lf 7231799294908138962958) (lf 16040911055) (lf 16040911055))) (node (node (lf 120409073901723) (lf 10604306486) (lf 936857586761334854) (lf 120409073901723)) (node (lf 9224227824150619963546) (lf 981886979388424244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777753) (lf 1022413883174158368) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 8191102048734865047574) (lf 16712130775) (lf 16712130775))) (node (node (lf 55528894341157) (lf 14362402902) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878649893058) (lf 1035947767908483126) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1144036915530088654) (lf 140754334187576) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 9445881521099734106334) (lf 1153049058291286042) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 335897) (lf 3473719) (lf 140750106165284) (lf 335897)) (node (lf 97318390243469) (lf 1035953269224816740) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 1035945569556414550) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811083) (lf 8560009903114404757516) (lf 811083) (lf 811083))) (node (node (lf 5435957263) (lf 3359079) (lf 7674737344151785357360) (lf 5435957263)) (node (lf 3691421747) (lf 918829986595913774) (lf 3691421747) (lf 3691421747)) (node (lf 1794259) (lf 1022439170599796748) (lf 1794259) (lf 1794259)) (node (lf 958515) (lf 6789140487533087719438) (lf 958515) (lf 958515))) (node (node (lf 1548429) (lf 94565516541959) (lf 1153030369009254462) (lf 1548429)) (node (lf 69823216705583) (lf 14362001460) (lf 69823216705583) (lf 69823216705583)) (node (lf 52232909905947) (lf 1022413883442593828) (lf 52232909905947) (lf 52232909905947)) (node (lf 136905641107641) (lf 855787293360242710) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88859811120682653817520134) (lf 1035953267681312868) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 7600977394952135344186) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280644) (lf 127558584074344) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3416479) (lf 8560036935707285307424) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1812062219) (lf 3178821) (lf 8191183122324250886182) (lf 1812062219)) (node (lf 26941189349391) (lf 981879282806980652) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364581849158054887438) (lf 9372081016405773746266) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1663147) (lf 8560081960708442816524) (lf 1663147) (lf 1663147))) (node (node (lf 14027202705) (lf 3285391) (lf 990895284463304760) (lf 14027202705)) (node (lf 93696104730989123407855638) (lf 113261375242286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2007237) (lf 1022435872199081998) (lf 2007237) (lf 2007237)) (node (lf 2023603) (lf 8560117990604973473806) (lf 2023603) (lf 2023603))) (node (node (lf 105014032031895) (lf 425991) (lf 1153035867104346182) (lf 105014032031895)) (node (lf 175926021652528) (lf 125351842578484) (lf 175926021652528) (lf 175926021652528)) (node (lf 68725718605901) (lf 1022431475763118118) (lf 68725718605901) (lf 68725718605901)) (node (lf 2089211) (lf 1153030366324899862) (lf 2089211) (lf 2089211))) (node (node (lf 3825541157) (lf 11544018988) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 12483166266) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798886) (lf 140752723673156) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162383) (lf 8560118000500578123808) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335431) (lf 3326241) (lf 8117450185926272122912) (lf 1335431)) (node (lf 3020251147) (lf 139648580960308) (lf 3020251147) (lf 3020251147)) (node (lf 14698537163) (lf 9150611993433217990732) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642341) (lf 6493893502061884063756) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11610988683) (lf 3244369) (lf 7010591507102250238000) (lf 11610988683)) (node (lf 131403384938639) (lf 9298086849239174463532) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781587041621250719886) (lf 1144039658134306916) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1957999) (lf 1153030365653811212) (lf 1957999) (lf 1957999))) (node (node (lf 1270046982567772170) (lf 3375485) (lf 1153042463234687032) (lf 1270046982567772170)) (node (lf 11585104751532957909034) (lf 1144009971320356910) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 135804250415303) (lf 1022407285701640218) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523817079) (lf 7305631311597431685142) (lf 8523817079) (lf 8523817079))) (node (node (lf 2617548835) (lf 13690830855) (lf 2617548835) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 1117004865827602486) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1576329145188302926) (lf 124807187726392) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 14093884496544902529086) (lf 1153018271965249562) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1368199) (lf 3359023) (lf 8560081973902582349860) (lf 1368199)) (node (lf 26941055131661) (lf 14362591318) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 9371981930616901648462) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1049465172316979368) (lf 7674539165976971395084) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96217938911371) (lf 3244381) (lf 1044938479454978096) (lf 96217938911371)) (node (lf 7583703085) (lf 9298194935630231552044) (lf 7583703085) (lf 7583703085)) (node (lf 114912791199944) (lf 1022407284762116108) (lf 114912791199944) (lf 114912791199944)) (node (lf 16040714415) (lf 7231817309306648477710) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805797005) (lf 126454441500774) (lf 999913479102775376) (lf 10805797005)) (node (lf 16980091067) (lf 1135009369000722484) (lf 16980091067) (lf 16980091067)) (node (lf 1549287205854838808) (lf 1022421579755667488) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2039929) (lf 7674638250666331865110) (lf 2039929) (lf 2039929))) (node (node (lf 125905692565667) (lf 14630469639) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 15435874358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1144036915261587614) (lf 124807724630084) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 9408965512754617893054) (lf 846766900636844064) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1187975) (lf 3440955) (lf 1153030367264423972) (lf 1187975)) (node (lf 103915460010125) (lf 783720896652492844) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 1135024762163953750) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958125) (lf 7231862344203410636812) (lf 1958125) (lf 1958125))) (node (node (lf 3288604689) (lf 3506535) (lf 8191291214212866113584) (lf 3288604689)) (node (lf 12483715234) (lf 1035923578652377134) (lf 12483715234) (lf 12483715234)) (node (lf 14698569923) (lf 1022399588314824718) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 6789194530728616263694) (lf 811091) (lf 811091))) (node (node (lf 990895282853200012) (lf 95666571755566) (lf 1153049060707205182) (lf 990895282853200012)) (node (lf 140200551866527) (lf 14630469684) (lf 140200551866527) (lf 140200551866527)) (node (lf 104576584816600607743361050) (lf 1022424878559035428) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136904835801273) (lf 990895282181603350) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 127005338427555) (lf 126451354222599) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528773) (lf 113262180548666) (lf 4899528773) (lf 4899528773)) (node (lf 130307766132933) (lf 17181925564) (lf 130307766132933) (lf 130307766132933)) (node (lf 3383707) (lf 7231916398394055458848) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10403029131) (lf 3293509) (lf 936852087726800934) (lf 10403029131)) (node (lf 34637904994319) (lf 1144008871808237612) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609573945547) (lf 138553766936676) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389533805) (lf 7674674273965792755724) (lf 8389533805) (lf 8389533805))) (node (node (lf 1237015) (lf 3457393) (lf 7674701319752812838968) (lf 1237015)) (node (lf 66524279136309) (lf 8043744282121173909550) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106587159) (lf 1022405086409916438) (lf 48934106587159) (lf 48934106587159)) (node (lf 1728691) (lf 140750105985038) (lf 1728691) (lf 1728691))) (node (node (lf 122608365592731) (lf 139646432870407) (lf 1153043563685855302) (lf 122608365592731)) (node (lf 175925618933792) (lf 126451354222644) (lf 175925618933792) (lf 175925618933792)) (node (lf 191323345494092) (lf 140752723427366) (lf 191323345494092) (lf 191323345494092)) (node (lf 14020088513050675347548) (lf 1153035863883120662) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7046897705) (lf 1144008873956327468) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 9371972912422530613306) (lf 15638012101) (lf 15638012101)) (node (lf 135805324288167) (lf 1044959921408114758) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293455) (lf 891816091050360864) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 155653) (lf 3277079) (lf 140750106132512) (lf 155653)) (node (lf 11879653541) (lf 981880386882322478) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 9298086866831360507980) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266394278) (lf 1044959922079203408) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13624270987) (lf 3293511) (lf 8191210143922015158310) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 837764096207568940) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131406606508239) (lf 139653412798566) (lf 131406606508239) (lf 131406606508239)) (node (lf 7315693613) (lf 936852085981970444) (lf 7315693613) (lf 7315693613))) (node (node (lf 14362534022) (lf 3424627) (lf 7674728341350577111096) (lf 14362534022)) (node (lf 8120639541) (lf 9298140893534214635566) (lf 8120639541) (lf 8120639541)) (node (lf 52232641372183) (lf 103364160151574) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131061) (lf 1153035863346249742) (lf 8121131061) (lf 8121131061))) (node (node (lf 7010483411371519295630) (lf 136347495350279) (lf 1153043564893814872) (lf 7010483411371519295630)) (node (lf 13624713411) (lf 139646433361972) (lf 13624713411) (lf 13624713411)) (node (lf 16980353243) (lf 1022424879364341808) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719085) (lf 846764701210902554) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 106663500660870) (lf 3162407) (lf 1153030366995988512) (lf 106663500660870)) (node (lf 11745468587) (lf 918836589168787514) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 117661569302606) (lf 1679437) (lf 1679437)) (node (lf 108807751456828358694338600) (lf 6051207673089068548108) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 918828891648401546) (lf 3178841) (lf 8117396151526836600880) (lf 918828891648401546)) (node (lf 8781505959783715651726) (lf 8486484153190006341676) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523156041) (lf 9298276032309361573990) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523735143) (lf 1153042460281896972) (lf 8523735143) (lf 8523735143))) (node (node (lf 12550660251) (lf 3539325) (lf 936853188714823742) (lf 12550660251)) (node (lf 105016045559987) (lf 442420) (lf 105016045559987) (lf 105016045559987)) (node (lf 135804116066455) (lf 1022424877887946778) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 6789140491931134230550) (lf 8523800663) (lf 8523800663))) (node (node (lf 11476983971) (lf 1135019265344110668) (lf 11476983971) (lf 11476983971)) (node (lf 13758931139) (lf 981902372551442486) (lf 13758931139) (lf 13758931139)) (node (lf 140202699612367) (lf 1022435875017654328) (lf 140202699612367) (lf 140202699612367)) (node (lf 141304358953151) (lf 936852086921494554) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 139269) (lf 3375413) (lf 8117396144929766834212) (lf 139269)) (node (lf 11068532857727317475340) (lf 1117012564959494234) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724082829) (lf 126458199326806) (lf 114912724082829) (lf 114912724082829)) (node (lf 893027) (lf 846764700271378444) (lf 893027) (lf 893027))) (node (node (lf 7600770206283894702214) (lf 3318163) (lf 1153025970023153712) (lf 7600770206283894702214)) (node (lf 797232803100295312) (lf 95661135921198) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912656949392) (lf 124807187365900) (lf 114912656949392) (lf 114912656949392)) (node (lf 13577312605488510992432) (lf 846764700405596174) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12684845197) (lf 918828891043889196) (lf 1044956072446328924) (lf 12684845197)) (node (lf 4228341807) (lf 112157702848564) (lf 4228341807) (lf 4228341807)) (node (lf 16711885015) (lf 1022435873407041568) (lf 16711885015) (lf 16711885015)) (node (lf 13872496542763149099064) (lf 846777895082197014) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 125355869642914) (lf 917511) (lf 125355869642914) (lf 125355869642914)) (node (lf 127008023060679) (lf 1035953265466703926) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876195) (lf 118759873077336) (lf 1876195) (lf 1876195)) (node (lf 17249059068) (lf 8560027928508030550048) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1646761) (lf 3375425) (lf 6789194543922755797030) (lf 1646761)) (node (lf 8707709976289488486564) (lf 95669054717996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784583) (lf 136354072559706) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958115) (lf 7674593209172499939340) (lf 1958115) (lf 1958115))) (node (node (lf 11879456911) (lf 3309929) (lf 1153042462697816112) (lf 11879456911)) (node (lf 1387172460461703204) (lf 8412553062806469427246) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832836805) (lf 1022418280012775438) (lf 14832836805) (lf 14832836805)) (node (lf 2056437) (lf 8560081961807954444302) (lf 2056437) (lf 2056437))) (node (node (lf 88521357582479) (lf 95665028186119) (lf 1153035866970128452) (lf 88521357582479)) (node (lf 1144019321196232862) (lf 15301640244) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 122610245001371) (lf 1022413883576811558) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445854497302006923448) (lf 8191210135125922136086) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1035923583015338118) (lf 94568603615276) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286981) (lf 9150548933142830039098) (lf 5973286981) (lf 5973286981)) (node (lf 9003074085041039229092) (lf 1044959920871243838) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293449) (lf 1153018272367902752) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3195163) (lf 7969849211738563002400) (lf 155659)) (node (lf 15637815465) (lf 1144009973467955246) (lf 15637815465) (lf 15637815465)) (node (lf 5302214723) (lf 126457528238156) (lf 5302214723) (lf 5302214723)) (node (lf 1908841) (lf 1044959922616074328) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3359055) (lf 8117504232420335550502) (lf 1155085)) (node (lf 97318524477583) (lf 112161729380396) (lf 97318524477583) (lf 97318524477583)) (node (lf 113813078204559) (lf 138555109113976) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484325) (lf 140750105968652) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972893719) (lf 3375481) (lf 8191246182614638837816) (lf 5972893719)) (node (lf 1515688) (lf 136351119769646) (lf 1515688) (lf 1515688)) (node (lf 103367511432038389123694614) (lf 1022431474689376278) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980582645) (lf 1153049057485979662) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140627843072142) (lf 12482723847) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1613893) (lf 963872580610506806) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 1022438073504071728) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131228) (lf 8560009910810986151962) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1105927) (lf 3309863) (lf 8560280130087163756576) (lf 1105927)) (node (lf 11745452195) (lf 927853684028194892) (lf 11745452195) (lf 11745452195)) (node (lf 51132458688525) (lf 126457662455886) (lf 51132458688525) (lf 51132458688525)) (node (lf 128108608659625) (lf 7674521151578461880332) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 81605370723237347941498886) (lf 3342681) (lf 855787295105073200) (lf 81605370723237347941498886)) (node (lf 3288719405) (lf 126455380754476) (lf 3288719405) (lf 3288719405)) (node (lf 62127843434513) (lf 9372081032898448162936) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735087) (lf 6493929531958414721038) (lf 8523735087) (lf 8523735087))) (node (node (lf 14698373275) (lf 3441023) (lf 936856487249707076) (lf 14698373275)) (node (lf 105015911276699) (lf 138546787041332) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076770979996205891734) (lf 1044959918455324698) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 7231871356900223533078) (lf 7986667575) (lf 7986667575))) (node (node (lf 1351717) (lf 1035941173053407310) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 1117010363385823286) (lf 125907840344261) (lf 125907840344261)) (node (lf 122609976598687) (lf 140749837197368) (lf 122609976598687) (lf 122609976598687)) (node (lf 140204310388959) (lf 8560226083593100328986) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 204817) (lf 3522869) (lf 936852087592583204) (lf 204817)) (node (lf 103915460059301) (lf 16644292728) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301325) (lf 139652339056726) (lf 121510062301325) (lf 121510062301325)) (node (lf 909411) (lf 7674566187574735667212) (lf 909411) (lf 909411))) (node (node (lf 1140973581) (lf 3424613) (lf 8191237171017337569328) (lf 1140973581)) (node (lf 97318457376912) (lf 95665028235310) (lf 97318457376912) (lf 97318457376912)) (node (lf 6107586627) (lf 1022431474018287628) (lf 6107586627) (lf 6107586627)) (node (lf 974965) (lf 8117288046444081840142) (lf 974965) (lf 974965))) (node (node (lf 1810593) (lf 11543830572) (lf 7674728344649111994430) (lf 1810593)) (node (lf 8523341871) (lf 113257214492724) (lf 8523341871) (lf 8523341871)) (node (lf 52233044189267) (lf 140752723378208) (lf 52233044189267) (lf 52233044189267)) (node (lf 136905775325369) (lf 8191183113528157863958) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 56628540203047) (lf 16912539772) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023109831) (lf 1135033558256894006) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 122058407960670) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 7231871362397781671968) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1812045835) (lf 3522881) (lf 1153018272770555942) (lf 1812045835)) (node (lf 8707709976289488437388) (lf 9297942734051098345516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104534031) (lf 9371981937213971415130) (lf 52232104534031) (lf 52232104534031)) (node (lf 1859787) (lf 7305703363693911605260) (lf 1859787) (lf 1859787))) (node (node (lf 14026940557) (lf 3457387) (lf 855787295641944120) (lf 14026940557)) (node (lf 31339772698647) (lf 7600977388355065577518) (lf 31339772698647) (lf 31339772698647)) (node (lf 2007257) (lf 1022424877082640398) (lf 2007257) (lf 2007257)) (node (lf 2056439) (lf 7674674275065304383502) (lf 2056439) (lf 2056439))) (node (node (lf 122606352326799) (lf 112155286732807) (lf 1153043563551637572) (lf 122606352326799)) (node (lf 4228325409) (lf 16912449588) (lf 4228325409) (lf 4228325409)) (node (lf 9224362949183415074970) (lf 1022421580158320678) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1007707) (lf 8560172038198548529174) (lf 1007707) (lf 1007707))) (node (node (lf 3825541159) (lf 927836091842150444) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 9298140900131284402234) (lf 7047159881) (lf 7047159881)) (node (lf 1892455) (lf 1022438074846249028) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 7674674284960909033504) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548883) (lf 3211553) (lf 1153025968949411872) (lf 548883)) (node (lf 3154485291) (lf 119857371365428) (lf 3154485291) (lf 3154485291)) (node (lf 14698520779) (lf 139651667968076) (lf 14698520779) (lf 14698520779)) (node (lf 62129454243913) (lf 1044959923018727518) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9887797121270128132100) (lf 3490127) (lf 1153042462026727462) (lf 9887797121270128132100)) (node (lf 96218744414351) (lf 9371864818334892130348) (lf 96218744414351) (lf 96218744414351)) (node (lf 131406606491791) (lf 9298194966416557129828) (lf 131406606491791) (lf 131406606491791)) (node (lf 16980484269) (lf 8117450174931155845132) (lf 16980484269) (lf 16980484269))) (node (node (lf 1269787) (lf 3473785) (lf 8560226100085774745656) (lf 1269787)) (node (lf 16644513960) (lf 1026916380069101614) (lf 16644513960) (lf 16644513960)) (node (lf 122610110881991) (lf 1044959918186889238) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072821) (lf 846764700942467094) (lf 2072821) (lf 2072821))) (node (node (lf 10805829777) (lf 927853682484691020) (lf 10805829777) (lf 10805829777)) (node (lf 55530505183301) (lf 1135009369000722486) (lf 55530505183301) (lf 55530505183301)) (node (lf 69825364451407) (lf 140749300523056) (lf 69825364451407) (lf 69825364451407)) (node (lf 9335178535360133824700) (lf 846773497304055834) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 581639) (lf 3440941) (lf 1153049058693939232) (lf 581639)) (node (lf 12550758539) (lf 981897979068366926) (lf 12550758539) (lf 12550758539)) (node (lf 59929625468997) (lf 139651802185806) (lf 59929625468997) (lf 59929625468997)) (node (lf 136904835899561) (lf 5903651734897633214476) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 96217938927759) (lf 3473755) (lf 972880885416919088) (lf 96217938927759)) (node (lf 62125695688721) (lf 139649520484396) (lf 62125695688721) (lf 62125695688721)) (node (lf 12396716465226540187664) (lf 1022399588180606988) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16040911023) (lf 7305586271203111387150) (lf 16040911023) (lf 16040911023))) (node (node (lf 120409073868939) (lf 113260301967438) (lf 990900782289879110) (lf 120409073868939)) (node (lf 9224218816401005428890) (lf 12482723892) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526426882121) (lf 1022418281220735008) (lf 66526426882121) (lf 66526426882121)) (node (lf 17114783975) (lf 6789194535126662774806) (lf 17114783975) (lf 17114783975))) (node (node (lf 88253503491431971867082756) (lf 117655261069319) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 1117012562409111606) (lf 1630279) (lf 1630279)) (node (lf 1004422578034032798) (lf 104466221916222) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 9445881521099734106302) (lf 6125057710773940551712) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 598041) (lf 3309881) (lf 1153025969217847332) (lf 598041)) (node (lf 103915728511117) (lf 1117018062517633124) (lf 103915728511117) (lf 103915728511117)) (node (lf 8117504253868195217548) (lf 9150621006130030886998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811051) (lf 1153009474932572172) (lf 811051) (lf 811051))) (node (node (lf 2214731789) (lf 3408231) (lf 8560181059691454447664) (lf 2214731789)) (node (lf 3959857203) (lf 981880382318624814) (lf 3959857203) (lf 3959857203)) (node (lf 1728707) (lf 1044959917515800588) (lf 1728707) (lf 1728707)) (node (lf 974947) (lf 1153011674090078222) (lf 974947) (lf 974947))) (node (node (lf 1810573) (lf 94567060602924) (lf 8560226103384309628990) (lf 1810573)) (node (lf 69823216672815) (lf 117655261069364) (lf 69823216672815) (lf 69823216672815)) (node (lf 52232909840411) (lf 1022418281489170468) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303956185305) (lf 882808891124514838) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88859811120685952352403462) (lf 125351842578439) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489772093574) (lf 112162668904506) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598678076773038304280612) (lf 17181409379) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3482023) (lf 6789194540624220913696) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2885804043) (lf 3195205) (lf 8560118003799113007142) (lf 2885804043)) (node (lf 34637904994343) (lf 11543150636) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465358) (lf 126459138850916) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023323630321834) (lf 1153018271025725452) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7674638256168252850316) (lf 3375473) (lf 1044938479991849016) (lf 7674638256168252850316)) (node (lf 93696104730988573316399126) (lf 8486430111093989425198) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098999269854691524) (lf 1044959917650018318) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2056419) (lf 1153022669206519822) (lf 2056419) (lf 2056419))) (node (node (lf 122606218076311) (lf 1105972) (lf 1153040265150922822) (lf 122606218076311)) (node (lf 175926021652512) (lf 1117018059967332404) (lf 175926021652512) (lf 175926021652512)) (node (lf 191321265094732) (lf 1022435873809694758) (lf 191321265094732) (lf 191321265094732)) (node (lf 2056411) (lf 8117504223624242528278) (lf 2056411) (lf 2056411))) (node (node (lf 7046766629) (lf 1035922482899238956) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 136351925076026) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563297027211302) (lf 1022431477910601798) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211535) (lf 1153022670414479392) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 8560172043696106668064) (lf 1597575)) (node (lf 3959808043) (lf 112160789856310) (lf 3959808043) (lf 3959808043)) (node (lf 13893197963) (lf 9298185946023162839116) (lf 13893197963) (lf 13893197963)) (node (lf 62129454227529) (lf 6789041407241773760524) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13758472331) (lf 3260753) (lf 7231952435987167510576) (lf 13758472331)) (node (lf 131404458745999) (lf 117659287601196) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125297806) (lf 9298276031209849946212) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211047) (lf 8117504218126684389388) (lf 7584211047) (lf 7584211047))) (node (node (lf 1270064574753816586) (lf 3391869) (lf 1153043562746331192) (lf 1270064574753816586)) (node (lf 11585104751532957909018) (lf 9298276001523035996206) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 119311441649815) (lf 1022408385213284378) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 7674566193072293806102) (lf 8121147495) (lf 8121147495))) (node (node (lf 2886000675) (lf 13691314252) (lf 2886000675) (lf 2886000675)) (node (lf 11953940561512599404548) (lf 1144026463994478646) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1576329145188270158) (lf 1022421581366280248) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 14093884496544902398014) (lf 7231952423892539605018) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1630343) (lf 3408175) (lf 1153018272636338212) (lf 1630343)) (node (lf 26941055082509) (lf 1117010365936238678) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827885064449117683724) (lf 9298276019115222040654) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150634525732254580904) (lf 6051252709085342334988) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113810124955787) (lf 3342685) (lf 140750106263600) (lf 113810124955787)) (node (lf 7583703081) (lf 9371981911925203976236) (lf 7583703081) (lf 7583703081)) (node (lf 941365585509941392) (lf 1022408384273760268) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1144045712428351662) (lf 6051252710184853962766) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12684894363) (lf 10604118023) (lf 1044949475376562256) (lf 12684894363)) (node (lf 16980091053) (lf 1144016568389681204) (lf 16980091053) (lf 16980091053)) (node (lf 1549304248486510616) (lf 1130507970812559392) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 66527500640313) (lf 8117360108436166410262) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 125905692598437) (lf 14630838362) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 917558) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 827491) (lf 108864268427334) (lf 827491) (lf 827491)) (node (lf 141304359002361) (lf 7010501426313609642016) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1384583) (lf 3473723) (lf 8117504231320823922724) (lf 1384583)) (node (lf 130304812884133) (lf 783720896786710572) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898083468) (lf 9372081014206750490710) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941731) (lf 7674584201973245181964) (lf 1941731) (lf 1941731))) (node (node (lf 5436088337) (lf 3178857) (lf 8560226095687728234544) (lf 5436088337)) (node (lf 31339638579237) (lf 95665028251694) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564352197) (lf 1022405085873045518) (lf 14564352197) (lf 14564352197)) (node (lf 811059) (lf 846773496498749454) (lf 811059) (lf 811059))) (node (node (lf 88521357615255) (lf 11677319173) (lf 7674737355146901635140) (lf 88521357615255)) (node (lf 140200551768223) (lf 1026940568519524404) (lf 140200551768223) (lf 140200551768223)) (node (lf 104576584825607806998102042) (lf 1022425978070679588) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445854497302812360920) (lf 999902481436360726) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 783718705347707014) (lf 126452897808486) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436416071) (lf 927843785336537146) (lf 5436416071) (lf 5436416071)) (node (lf 130307766132901) (lf 1022424880303865918) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178761) (lf 7674638256163890004000) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11476770955) (lf 3342661) (lf 1044938478783889446) (lf 11476770955)) (node (lf 61026184060943) (lf 918828887084285996) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912858300559) (lf 139653278580836) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194637) (lf 8117396131735627300876) (lf 7584194637) (lf 7584194637))) (node (node (lf 10256632912558071889926) (lf 3482023) (lf 8191210153817619808312) (lf 10256632912558071889926)) (node (lf 3825655849) (lf 117659421818926) (lf 3825655849) (lf 3825655849)) (node (lf 52232775721031) (lf 1022407285433204758) (lf 52232775721031) (lf 52232775721031)) (node (lf 9224480056518695862450) (lf 1153025967741452302) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014031999119) (lf 1105974) (lf 1153049061244076102) (lf 105014031999119)) (node (lf 1597507) (lf 1117019159478976564) (lf 1597507) (lf 1597507)) (node (lf 14832853197) (lf 1022418282294476848) (lf 14832853197) (lf 14832853197)) (node (lf 1711436586065756268) (lf 8560289131788860375062) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11342766245) (lf 95668115259438) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 1144016568390123578) (lf 14564335817) (lf 14564335817)) (node (lf 128108608413863) (lf 140752723689542) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326223) (lf 936852087324147744) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 548869) (lf 3293463) (lf 7231979448788838760480) (lf 548869)) (node (lf 12416524453) (lf 11678236718) (lf 12416524453) (lf 12416524453)) (node (lf 5167996995) (lf 117661435084876) (lf 5167996995) (lf 5167996995)) (node (lf 8781695141208057757862) (lf 140751447810128) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11476885643) (lf 3342663) (lf 1153025969352065062) (lf 11476885643)) (node (lf 105015240155307) (lf 9371783753541599313964) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609573945487) (lf 16643981424) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389501005) (lf 972880883000999948) (lf 8389501005) (lf 8389501005))) (node (node (lf 117658348609670) (lf 3473779) (lf 8117450199120411656248) (lf 117658348609670)) (node (lf 66524279119897) (lf 125356003328046) (lf 66524279119897) (lf 66524279119897)) (node (lf 65427317907479) (lf 124807187447830) (lf 65427317907479) (lf 65427317907479)) (node (lf 8389566565) (lf 1153040261392826382) (lf 8389566565) (lf 8389566565))) (node (node (lf 8191075032088930599054) (lf 136348502523958) (lf 1153043565162250332) (lf 8191075032088930599054)) (node (lf 13624729795) (lf 1135043453861691444) (lf 13624729795) (lf 13624729795)) (node (lf 16980353229) (lf 1022425978875985968) (lf 16980353229) (lf 16980353229)) (node (lf 141304224653533) (lf 7010483408616565243930) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 106501) (lf 3211559) (lf 8117504229121800667168) (lf 106501)) (node (lf 11611234467) (lf 981886983952089146) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921869) (lf 119860592590926) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807751488355205353373736) (lf 6493929530858903093260) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1171471) (lf 3211609) (lf 8191183127821809025072) (lf 1171471)) (node (lf 8781505959783715618958) (lf 981879284283686956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434573) (lf 9372063008604333998182) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 1153043559793541132) (lf 7449927759) (lf 7449927759))) (node (node (lf 14698143899) (lf 3359103) (lf 972881985733853246) (lf 14698143899)) (node (lf 105016045559963) (lf 126450682740788) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076798002144061571270) (lf 1022431474957811738) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800631) (lf 7674584207470803320854) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013854883) (lf 13825064965) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 14362001462) (lf 125907840311491) (lf 125907840311491)) (node (lf 122610245034143) (lf 1022438074040942648) (lf 122610245034143) (lf 122610245034143)) (node (lf 141304358887647) (lf 1044938477978583066) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 204805) (lf 3391797) (lf 8560118002699601379364) (lf 204805)) (node (lf 11068532859376786243596) (lf 15302115428) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510062301381) (lf 14362214486) (lf 121510062301381) (lf 121510062301381)) (node (lf 1007725) (lf 7010483400919983849484) (lf 1007725) (lf 1007725))) (node (node (lf 7600842263877932630150) (lf 3514795) (lf 7305793455477668479024) (lf 7600842263877932630150)) (node (lf 97318457409704) (lf 918829986595897390) (lf 97318457409704) (lf 97318457409704)) (node (lf 1728595) (lf 1022421578413490188) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 7010483402019495477262) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14832328845) (lf 927836090298646572) (lf 140752253845596) (lf 14832328845)) (node (lf 8523341883) (lf 1144026463994478644) (lf 8523341883) (lf 8523341883)) (node (lf 16711885001) (lf 1022438072430329888) (lf 16711885001) (lf 16711885001)) (node (lf 141303956299993) (lf 7231952421693516349462) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 125355869667493) (lf 1106032) (lf 125355869667493) (lf 125355869667493)) (node (lf 118211393151171) (lf 125351842578486) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892579) (lf 124809066807384) (lf 1892579) (lf 1892579)) (node (lf 17249059064) (lf 6789149504627947126816) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 109962438246534) (lf 3408193) (lf 846773498109362214) (lf 109962438246534)) (node (lf 8707655931444491223180) (lf 8486285994806401679404) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523106831) (lf 138553095848026) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056431) (lf 6789194529629104635916) (lf 2056431) (lf 2056431))) (node (node (lf 14026940559) (lf 3342697) (lf 8560289146082511536176) (lf 14026940559)) (node (lf 31339772796967) (lf 837765195719196718) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810649) (lf 103363623280654) (lf 1810649) (lf 1810649)) (node (lf 2007267) (lf 1153018271159943182) (lf 2007267) (lf 2007267))) (node (node (lf 105014166282391) (lf 95666572230702) (lf 1153040265016705092) (lf 105014166282391)) (node (lf 139650795946142) (lf 15435874356) (lf 139650795946142) (lf 139650795946142)) (node (lf 9224371956933029675210) (lf 1022418281623388198) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854496202495295672) (lf 7674728322658879438870) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1384489) (lf 94568603631660) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 9298122885732774887482) (lf 7047028805) (lf 7047028805)) (node (lf 8707908163813707907236) (lf 140754334236734) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326217) (lf 846777895753285664) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286731) (lf 3244315) (lf 8117423164328507850784) (lf 286731)) (node (lf 15637881001) (lf 112160789856308) (lf 15637881001) (lf 15637881001)) (node (lf 6107553867) (lf 13691125836) (lf 6107553867) (lf 6107553867)) (node (lf 62129454243941) (lf 140752723837016) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9887652990688889487364) (lf 3408207) (lf 8191291208715307974694) (lf 9887652990688889487364)) (node (lf 105015240155279) (lf 8486421102795223040044) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609439694991) (lf 139654620758136) (lf 122609439694991) (lf 122609439694991)) (node (lf 15906676941) (lf 7674701295563557027852) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825475609) (lf 3408249) (lf 1153030368606601272) (lf 3825475609)) (node (lf 2031801) (lf 138550143057966) (lf 2031801) (lf 2031801)) (node (lf 122610110882003) (lf 1022435872735952918) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712114405) (lf 7231817313704694988822) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140077751713934) (lf 12483354682) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 42336097181763) (lf 981886979388424246) (lf 42336097181763) (lf 42336097181763)) (node (lf 1826911) (lf 1044959919931719728) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 7231862351899992031258) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 122887) (lf 3244331) (lf 1153042461624074272) (lf 122887)) (node (lf 12550791339) (lf 13691502668) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140421) (lf 13825343566) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835915977) (lf 8117243009348296425484) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9961593105863934074886) (lf 3359067) (lf 882808892869345328) (lf 9961593105863934074886)) (node (lf 62125695688749) (lf 11543642156) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418185) (lf 124805710831654) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449731119) (lf 6789077437138304417806) (lf 7449731119) (lf 7449731119))) (node (node (lf 102815008776331) (lf 3473791) (lf 1044942878306795588) (lf 102815008776331)) (node (lf 9224227824150620029098) (lf 139646432886836) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076798002144061472918) (lf 1022407286104293408) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114800375) (lf 7305658333195195957270) (lf 17114800375) (lf 17114800375))) (node (node (lf 29140078338083) (lf 113257214492679) (lf 29140078338083) (lf 29140078338083)) (node (lf 15369576645) (lf 1135024762163740726) (lf 15369576645) (lf 15369576645)) (node (lf 140202699579551) (lf 140752723574840) (lf 140202699579551) (lf 140202699579551)) (node (lf 140204310257855) (lf 1153035864151556122) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 335889) (lf 3408183) (lf 990895283121127460) (lf 335889)) (node (lf 95119232770189) (lf 16912728188) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 8486529212276024311894) (lf 130306155323533) (lf 130306155323533)) (node (lf 909387) (lf 8117288045344570212364) (lf 909387) (lf 909387))) (node (node (lf 2214731791) (lf 3457381) (lf 8560172052492199690288) (lf 2214731791)) (node (lf 97318323159184) (lf 1135002771930906670) (lf 97318323159184) (lf 97318323159184)) (node (lf 6107586579) (lf 1022435872064864268) (lf 6107586579) (lf 6107586579)) (node (lf 958563) (lf 8560009904213916385294) (lf 958563) (lf 958563))) (node (node (lf 12684894349) (lf 1026915279751708679) (lf 7674737351848366751806) (lf 12684894349)) (node (lf 34638576148527) (lf 1135020364117164084) (lf 34638576148527) (lf 34638576148527)) (node (lf 52233044189211) (lf 140754333990944) (lf 52233044189211) (lf 52233044189211)) (node (lf 136905641238745) (lf 8560117995003019984918) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88858040197222780681601030) (lf 17046683653) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7896134315035445444742) (lf 1135043453861691446) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 64328477483045) (lf 124809469460574) (lf 64328477483045) (lf 64328477483045)) (node (lf 3227907) (lf 7674593220167616217120) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2885787659) (lf 3547567) (lf 846777896155938854) (lf 2885787659)) (node (lf 1433647) (lf 9371729710346070769708) (lf 1433647) (lf 1433647)) (node (lf 52232104501263) (lf 1135026961187209306) (lf 52232104501263) (lf 52232104501263)) (node (lf 1859755) (lf 7674638245168773726220) (lf 1859755) (lf 1859755))) (node (node (lf 11879587985) (lf 3506539) (lf 882808893406216248) (lf 11879587985)) (node (lf 34638307581975) (lf 112161863598126) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810629) (lf 1022425976594284558) (lf 1810629) (lf 1810629)) (node (lf 2023651) (lf 8117396132835138928654) (lf 2023651) (lf 2023651))) (node (node (lf 122608365609119) (lf 112159246352436) (lf 1153049061109858372) (lf 122608365609119)) (node (lf 4228259873) (lf 17046683700) (lf 4228259873) (lf 4228259873)) (node (lf 9224371956382669815962) (lf 1022424878693253158) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007675) (lf 7674737329858134196246) (lf 1007675) (lf 1007675))) (node (node (lf 7046766631) (lf 963864888861179948) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 125356808634426) (lf 13490512069) (lf 13490512069)) (node (lf 57731273252903) (lf 1022439174357893188) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260685) (lf 8117396142730743578656) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244321) (lf 7305793446681575456800) (lf 77978150488493595035746308)) (node (lf 3020251171) (lf 1294388) (lf 3020251171) (lf 3020251171)) (node (lf 13758980235) (lf 8486529206778466173004) (lf 13758980235) (lf 13758980235)) (node (lf 62129454243881) (lf 140753059471464) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9887797121270329483268) (lf 3178833) (lf 1153049059096592422) (lf 9887797121270329483268)) (node (lf 105015105904783) (lf 113261241024556) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125297862) (lf 9371981942711529554020) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906480301) (lf 8560172032700990390284) (lf 15906480301) (lf 15906480301))) (node (node (lf 50031738707987) (lf 3187075) (lf 1153035866164822072) (lf 50031738707987)) (node (lf 1531963) (lf 9298185929530488422446) (lf 1531963) (lf 1531963)) (node (lf 135804653084887) (lf 140752723296278) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007269) (lf 7010483406417541988374) (lf 2007269) (lf 2007269))) (node (node (lf 10805821584) (lf 981896878013235276) (lf 10805821584) (lf 10805821584)) (node (lf 11953832472922519257092) (lf 13690830902) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 69825364418639) (lf 140754334122032) (lf 69825364418639) (lf 69825364418639)) (node (lf 2089087) (lf 7231916395095520575514) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1171591) (lf 3457325) (lf 6789194542823244169252) (lf 1171591)) (node (lf 6862972516324592599178) (lf 13825720398) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132458639373) (lf 9298185947122674466894) (lf 51132458639373) (lf 51132458639373)) (node (lf 1117020816129425608) (lf 6493947545257412608012) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 113810124972175) (lf 3490139) (lf 990895283926433840) (lf 113810124972175)) (node (lf 3288703017) (lf 9371972904725949218860) (lf 3288703017) (lf 3288703017)) (node (lf 12396716465226405969936) (lf 1022401787203895308) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114718415) (lf 8191029986742780477454) (lf 17114718415) (lf 17114718415))) (node (node (lf 981886983952621706) (lf 1294343) (lf 140750777450566) (lf 981886983952621706)) (node (lf 9224227823600260169882) (lf 102262098051124) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526426882073) (lf 103364831240224) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114783959) (lf 846773497035620374) (lf 17114783959) (lf 17114783959))) (node (node (lf 88255274378863047984037892) (lf 117656804786262) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834058006599) (lf 1135026961187029046) (lf 47834058006599) (lf 47834058006599)) (node (lf 1144036915530088606) (lf 124807321976894) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9445881521099733975230) (lf 6493992592248802672672) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 598057) (lf 3359035) (lf 7674728330355460833316) (lf 598057)) (node (lf 130304812916909) (lf 1144039660281905252) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707800064226900869260) (lf 9298194958719975735382) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 614443) (lf 6493992581253686394892) (lf 614443) (lf 614443))) (node (node (lf 3288473613) (lf 3424615) (lf 1153030368069730352) (lf 3288473613)) (node (lf 3959873587) (lf 11677384750) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 140752723214348) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 8191102044336818536462) (lf 974931) (lf 974931))) (node (node (lf 1810621) (lf 1116987273641295879) (lf 1153035866567475262) (lf 1810621)) (node (lf 105015911243935) (lf 1117010363385823284) (lf 105015911243935) (lf 105015911243935)) (node (lf 104576584825608357357961290) (lf 103365099675684) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956185273) (lf 936852086653059094) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 96218610196643) (lf 125353386180708) (lf 96218610196643) (lf 96218610196643)) (node (lf 8486466157489704943750) (lf 918836586081779770) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598382910851810972958756) (lf 17181728956) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3514795) (lf 846773497706709024) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2885902347) (lf 3227973) (lf 855787294433984550) (lf 2885902347)) (node (lf 26941189316623) (lf 94565516607532) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644899552838074382) (lf 15301738596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 7231952416195958210572) (lf 1941613) (lf 1941613))) (node (node (lf 1812127763) (lf 3408241) (lf 140750106329144) (lf 1812127763)) (node (lf 1515577) (lf 9298086850338686091310) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 140752723230734) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 936852086116188174) (lf 1859795) (lf 1859795))) (node (node (lf 105014032031887) (lf 9060614196) (lf 8560280150977884684358) (lf 105014032031887)) (node (lf 175926021586976) (lf 1135032458745249844) (lf 175926021586976) (lf 175926021586976)) (node (lf 191323345494106) (lf 1022439172344627238) (lf 191323345494106) (lf 191323345494106)) (node (lf 2056379) (lf 8191291199919214952470) (lf 2056379) (lf 2056379))) (node (node (lf 3825606697) (lf 94568604106796) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 138550948364346) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777095) (lf 1022435875957178438) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244303) (lf 855787294031331360) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335435) (lf 3195173) (lf 1153029267484344352) (lf 1335435)) (node (lf 3154468875) (lf 119857371365430) (lf 3154468875) (lf 3154468875)) (node (lf 14698504387) (lf 9371972922318135263308) (lf 14698504387) (lf 14698504387)) (node (lf 62129454227497) (lf 7674485122781442850828) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11611021453) (lf 3342673) (lf 7305739412282139934768) (lf 11611021453)) (node (lf 7010555477762724118670) (lf 963864885774172204) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092566125265038) (lf 9372063007504822370404) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523751535) (lf 8560226075896518934540) (lf 8523751535) (lf 8523751535))) (node (node (lf 1270064576834265106) (lf 3416479) (lf 1153049060304551992) (lf 1270064576834265106)) (node (lf 11585104751532957843482) (lf 9372080992216517935150) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 135804250415255) (lf 1022418280818081818) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147479) (lf 8117288050842128351254) (lf 8121147479) (lf 8121147479))) (node (node (lf 11208532131) (lf 1026932874287022156) (lf 11208532131) (lf 11208532131)) (node (lf 11953940561512800755716) (lf 981897974504865846) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 122610245099727) (lf 1022424879901212728) (lf 122610245099727) (lf 122610245099727)) (node (lf 14093884496544365527102) (lf 7674674281662374150170) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 204807) (lf 3440943) (lf 846777896021721124) (lf 204807)) (node (lf 11068262641749675245580) (lf 14631026778) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 100344827939109294114947084) (lf 9372081009808703979598) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117020816129196200) (lf 6125039685380314759180) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 113811198697611) (lf 3162463) (lf 7674701315354766327856) (lf 113811198697611)) (node (lf 7583703057) (lf 1135001672419770412) (lf 7583703057) (lf 7583703057)) (node (lf 941365585509941392) (lf 1022413881831981068) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 62129722695761) (lf 6125039686479826386958) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269901) (lf 10604306544) (lf 140751448539216) (lf 1269901)) (node (lf 138551150198956) (lf 927853678659469364) (lf 138551150198956) (lf 138551150198956)) (node (lf 12691900403601495359512) (lf 1022424878290599968) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 13872496543863466164312) (lf 8191147084731138834454) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 94569275629730) (lf 1035947770123173978) (lf 94569275629730) (lf 94569275629730)) (node (lf 98531217821732469624815622) (lf 16643981366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843875) (lf 124807858847814) (lf 843875) (lf 843875)) (node (lf 141304291885304) (lf 7231862355198526914592) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1646727) (lf 3506491) (lf 8560226089090658467876) (lf 1646727)) (node (lf 130303739076749) (lf 6862972516317008347180) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 125358956118106) (lf 1695823) (lf 1695823)) (node (lf 2056429) (lf 8560027917512914272268) (lf 2056429) (lf 2056429))) (node (node (lf 5436219409) (lf 3211625) (lf 1153035865627951152) (lf 5436219409)) (node (lf 64325255864357) (lf 1144009971319881774) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777875) (lf 1022407284896333838) (lf 1777875) (lf 1777875)) (node (lf 679987) (lf 7231916388498450808846) (lf 679987) (lf 679987))) (node (node (lf 88521357615247) (lf 11677319175) (lf 8560181070686570725444) (lf 88521357615247)) (node (lf 105015844126878) (lf 119854284357684) (lf 105015844126878) (lf 105015844126878)) (node (lf 122610379350227) (lf 1022431475628900388) (lf 122610379350227) (lf 122610379350227)) (node (lf 9445854497302812360888) (lf 1044938477710147606) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8486285992611741450374) (lf 1144040758250029158) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286983) (lf 9298086856935755857978) (lf 5973286983) (lf 5973286983)) (node (lf 134705812644005) (lf 1022425979815510078) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211529) (lf 8117360113933724549152) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13624254603) (lf 3162439) (lf 140750106181670) (lf 13624254603)) (node (lf 34637770711055) (lf 11543167020) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609573945543) (lf 15435956326) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584194605) (lf 8560117989505461846028) (lf 7584194605) (lf 7584194605))) (node (node (lf 10256777027746147745798) (lf 3539313) (lf 8560145035292481929272) (lf 10256777027746147745798)) (node (lf 3825655833) (lf 119858445107246) (lf 3825655833) (lf 3825655833)) (node (lf 52232775720983) (lf 1022408384944848918) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007157) (lf 1153029266276384782) (lf 2007157) (lf 2007157))) (node (node (lf 122606218043535) (lf 126452897726518) (lf 1153042464845299792) (lf 122606218043535)) (node (lf 4765294659) (lf 1135033558256894004) (lf 4765294659) (lf 4765294659)) (node (lf 16980353243) (lf 103365904982064) (lf 16980353243) (lf 16980353243)) (node (lf 1711436586065756252) (lf 1153043560464629782) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 11879653543) (lf 918829992099020846) (lf 11879653543) (lf 11879653543)) (node (lf 15638077641) (lf 9372062984415078187066) (lf 15638077641) (lf 15638077641)) (node (lf 131407143297191) (lf 1022435876628267088) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162391) (lf 972880884343177248) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 90119) (lf 3326231) (lf 7305766425083811184672) (lf 90119)) (node (lf 15637749925) (lf 1035923582410866734) (lf 15637749925) (lf 15637749925)) (node (lf 6107537483) (lf 119860458373196) (lf 6107537483) (lf 6107537483)) (node (lf 9076843046387410583718) (lf 140752723771472) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13624369291) (lf 3375437) (lf 8560172046994641551398) (lf 13624369291)) (node (lf 97318524510351) (lf 7600977387255553949740) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967695) (lf 16912449648) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389500973) (lf 990895281510514700) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214797335) (lf 3539315) (lf 8560172056890246201400) (lf 2214797335)) (node (lf 8120639513) (lf 126455514972206) (lf 8120639513) (lf 8120639513)) (node (lf 103367511432038939215151174) (lf 1022424877619511318) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566517) (lf 1153042460416114702) (lf 8389566517) (lf 8389566517))) (node (node (lf 8191210140627843104918) (lf 139647037456438) (lf 1153049062720471132) (lf 8191210140627843104918)) (node (lf 14161600707) (lf 1144052852273938484) (lf 14161600707) (lf 14161600707)) (node (lf 1810637) (lf 1022431476434206768) (lf 1810637) (lf 1810637)) (node (lf 141304224653501) (lf 7231844337501482516506) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 303109) (lf 3227943) (lf 8560226086891635212320) (lf 303109)) (node (lf 12550774955) (lf 12483543098) (lf 12550774955) (lf 12550774955)) (node (lf 51132458688581) (lf 9298140911126400680014) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835916005) (lf 6789077436038792790028) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9961448974183116652550) (lf 3227993) (lf 8560118009296671146032) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 9298140892434703007788) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523155985) (lf 9372081023002843512934) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449927727) (lf 1153049057351761932) (lf 7449927727) (lf 7449927727))) (node (node (lf 12550627467) (lf 3383707) (lf 1044939579771912254) (lf 12550627467)) (node (lf 103916399648939) (lf 7516635188) (lf 103916399648939) (lf 103916399648939)) (node (lf 8191327264458147414166) (lf 1022435873004388378) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798679) (lf 8191093041535610290198) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013887651) (lf 13825064967) (lf 12013887651) (lf 12013887651)) (node (lf 15369543875) (lf 1026938369496236086) (lf 15369543875) (lf 15369543875)) (node (lf 140202699612319) (lf 1022439173552586808) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358887615) (lf 140750106083354) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 335877) (lf 3424565) (lf 1153022670682914852) (lf 335877)) (node (lf 103915728511147) (lf 15436333158) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323589) (lf 136353804124246) (lf 130306155323589) (lf 130306155323589)) (node (lf 893003) (lf 7231844329804901122060) (lf 893003) (lf 893003))) (node (node (lf 7600842271574581174406) (lf 3375461) (lf 7674728336952530599984) (lf 7600842271574581174406)) (node (lf 797232803100295312) (lf 927837185984856110) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107619411) (lf 1022424876948422668) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488242360368) (lf 7231844330904412749838) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1319053) (lf 11543085061) (lf 140752388063326) (lf 1319053)) (node (lf 4228309039) (lf 981897974504865844) (lf 4228309039) (lf 4228309039)) (node (lf 136354006221000) (lf 1022439171941974048) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905775456473) (lf 7674674279463350894614) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1368103) (lf 16912449541) (lf 1368103) (lf 1368103)) (node (lf 127007486173379) (lf 1117018059967332406) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859779) (lf 120958896332892) (lf 1859779) (lf 1859779)) (node (lf 17249042680) (lf 846768000148488224) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 1138699) (lf 3440961) (lf 8191147093527231856678) (lf 1138699)) (node (lf 8707709976289488486540) (lf 783720900679024684) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61029271347279) (lf 139652607492186) (lf 61029271347279) (lf 61029271347279)) (node (lf 1958091) (lf 846773496364531724) (lf 1958091) (lf 1958091))) (node (node (lf 10805715085) (lf 3359083) (lf 1153043562209460272) (lf 10805715085)) (node (lf 34638441930791) (lf 9297996778346138517550) (lf 34638441930791) (lf 34638441930791)) (node (lf 16443449541) (lf 124807187382286) (lf 16443449541) (lf 16443449541)) (node (lf 2007251) (lf 7231952417295469838350) (lf 2007251) (lf 2007251))) (node (node (lf 122606352326807) (lf 1144009971924451374) (lf 8560280149878373056580) (lf 122606352326807)) (node (lf 1144019321196232862) (lf 917556) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9224371956933029675162) (lf 103365233893414) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1024123) (lf 8117450180428713984022) (lf 1024123) (lf 1024123))) (node (node (lf 2751782949) (lf 837764099294576684) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 119859250413626) (lf 5973352521) (lf 5973352521)) (node (lf 9003056068993060733092) (lf 1022425980218163268) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178765) (lf 7010591498306157215776) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548875) (lf 3277083) (lf 8191210140623480274976) (lf 548875)) (node (lf 8560118009301034123428) (lf 113260301500468) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893214411) (lf 136353133035596) (lf 13893214411) (lf 13893214411)) (node (lf 66527500755045) (lf 1044959922884509788) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9887797105876965343236) (lf 3440975) (lf 8560226090190170095654) (lf 9887797105876965343236)) (node (lf 131404458762415) (lf 918828889500385324) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609439662223) (lf 139654889193596) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906676909) (lf 1153025967607234572) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972959257) (lf 3424633) (lf 8117504242315940200504) (lf 5972959257)) (node (lf 16644513960) (lf 139649654702126) (lf 16644513960) (lf 16644513960)) (node (lf 119311441748167) (lf 1022439171270885398) (lf 119311441748167) (lf 119311441748167)) (node (lf 2040053) (lf 6051252714582900473878) (lf 2040053) (lf 2040053))) (node (node (lf 1318945) (lf 102262098051079) (lf 1318945) (lf 1318945)) (node (lf 55530236715075) (lf 12482723894) (lf 55530236715075) (lf 55530236715075)) (node (lf 52232909938767) (lf 140749300326448) (lf 52232909938767) (lf 52232909938767)) (node (lf 9445872513900345000124) (lf 7674593216869081333786) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 188423) (lf 3375405) (lf 8560289137286418513952) (lf 188423)) (node (lf 11745452171) (lf 1117004868378099788) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 136353267253326) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915945) (lf 8191029985643268849676) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961593105863866925062) (lf 3391835) (lf 891816092124102704) (lf 9961593105863866925062)) (node (lf 62125695688745) (lf 136350985551916) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843418129) (lf 16845865059) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718439) (lf 846759202847375374) (lf 17114718439) (lf 17114718439))) (node (node (lf 120407194820747) (lf 3539327) (lf 140750643232836) (lf 120407194820747)) (node (lf 9224227824150620029082) (lf 963872580610506804) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798001593970114710) (lf 1022408385615937568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 7674593214670058078230) (lf 16712130791) (lf 16712130791))) (node (node (lf 55528894308389) (lf 1135020364855738446) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369609413) (lf 14630469686) (lf 15369609413) (lf 15369609413)) (node (lf 140202699514015) (lf 140749837393976) (lf 140202699514015) (lf 140202699514015)) (node (lf 140203773386943) (lf 1153042461221421082) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 598033) (lf 3424567) (lf 999902482375884836) (lf 598033)) (node (lf 103915728511141) (lf 17046945918) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793800333) (lf 9150611998930776129622) (lf 121509793800333) (lf 121509793800333)) (node (lf 909355) (lf 8191075021639542636556) (lf 909355) (lf 909355))) (node (node (lf 3288473615) (lf 3539301) (lf 1153029268558086192) (lf 3288473615)) (node (lf 1466419) (lf 1144009971319865390) (lf 1466419) (lf 1466419)) (node (lf 1761491) (lf 1022438071088152588) (lf 1761491) (lf 1761491)) (node (lf 958547) (lf 1153009475066789902) (lf 958547) (lf 958547))) (node (node (lf 14832607393) (lf 94565516541957) (lf 8560181067388035842110) (lf 14832607393)) (node (lf 69823216705591) (lf 981902372551442484) (lf 69823216705591) (lf 69823216705591)) (node (lf 51133398278171) (lf 1022408385884373028) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905641238713) (lf 1153022669743390742) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88859811084653856798556166) (lf 17046757502) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 1144052852273938486) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731139018789) (lf 127555966140515) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326211) (lf 8191102054232423186464) (lf 3326211) (lf 3326211)))) (node (node (node (lf 5033271307) (lf 3424579) (lf 7674674288259443916838) (lf 5033271307)) (node (lf 26941189349415) (lf 918828887084269612) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465414) (lf 9298276025712291807322) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056395) (lf 8117360102938608271372) (lf 2056395) (lf 2056395))) (node (node (lf 14027071633) (lf 3539307) (lf 936852088934760504) (lf 14027071633)) (node (lf 93696104730989123407855654) (lf 9371864819434403758126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2007261) (lf 1022431474152505358) (lf 2007261) (lf 2007261)) (node (lf 2023635) (lf 8191183109130111352846) (lf 2023635) (lf 2023635))) (node (node (lf 87421577519247) (lf 425989) (lf 8560226107782356140102) (lf 87421577519247)) (node (lf 3825606689) (lf 1035953265466703924) (lf 3825606689) (lf 3825606689)) (node (lf 1810525) (lf 1022425978204897318) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 8191246163922941165590) (lf 2072827) (lf 2072827))) (node (node (lf 3288670245) (lf 981879287370694700) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 126456320278586) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798918) (lf 1044959921273897028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326221) (lf 8191183119025716002848) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138823) (lf 3277089) (lf 7674728328156437577760) (lf 1138823)) (node (lf 3959791659) (lf 10604118068) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 1026932872743518284) (lf 13893198019) (lf 13893198019)) (node (lf 66527500754985) (lf 5903597691702104670220) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9731940491) (lf 3211601) (lf 846777896827027504) (lf 9731940491)) (node (lf 105015105872015) (lf 927836088755142700) (lf 105015105872015) (lf 105015105872015)) (node (lf 8191291231262545068174) (lf 1135032458745348196) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135037413527748780) (lf 1153029266142167052) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 50031738707979) (lf 3219847) (lf 8560280143281303289912) (lf 50031738707979)) (node (lf 34638576050203) (lf 1135002771931398190) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610110881943) (lf 1022405086678351898) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 7231844335302459260950) (lf 2023543) (lf 2023543))) (node (node (lf 1335331) (lf 13690830853) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 1035940071326974006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1576312102422495310) (lf 103366441852984) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 14093884496544902529118) (lf 8560081968405024210970) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1237127) (lf 3522861) (lf 846773497975144484) (lf 1237127)) (node (lf 1417261) (lf 1117005967889727566) (lf 1417261) (lf 1417261)) (node (lf 59929625468941) (lf 9298194954321929224270) (lf 59929625468941) (lf 59929625468941)) (node (lf 1117020816129425576) (lf 7231817308207136849932) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 113811198713999) (lf 3195229) (lf 999902483181191216) (lf 113811198713999)) (node (lf 3288702993) (lf 1035922479812231212) (lf 3288702993) (lf 3288702993)) (node (lf 114912858316945) (lf 1022405085738827788) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718383) (lf 1153003977508569102) (lf 17114718383) (lf 17114718383))) (node (node (lf 1319067) (lf 1294471) (lf 990906279848018000) (lf 1319067)) (node (lf 12685107373) (lf 1116994970222805044) (lf 12685107373) (lf 12685107373)) (node (lf 1549304248486510664) (lf 124807187529760) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16577781975) (lf 7231916392896497319958) (lf 16577781975) (lf 16577781975))) (node (node (lf 88255274414891845003001860) (lf 14630469637) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687948871) (lf 15301640246) (lf 56630687948871) (lf 56630687948871)) (node (lf 1144036915530023070) (lf 107764756799556) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 9445881521099197104318) (lf 6789140497428692369440) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 79791760605869320014184452) (lf 3391803) (lf 8560172045895129923620) (lf 79791760605869320014184452)) (node (lf 130304007577741) (lf 1117019162029260902) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 1117010363386036310) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 109412288176133264657432618) (lf 6789140486433576091660) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5435957261) (lf 3457383) (lf 8117504237917893689392) (lf 5435957261)) (node (lf 12550824099) (lf 1026916379263418414) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 140754333827084) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 1153012773601722382) (lf 974899) (lf 974899))) (node (node (lf 14832607373) (lf 1144008872412823596) (lf 1153042463637340222) (lf 14832607373)) (node (lf 140200551866543) (lf 1135024762163740724) (lf 140200551866543) (lf 140200551866543)) (node (lf 104576584825608357357895706) (lf 124807187562532) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956054201) (lf 972880883672088598) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 127005338443943) (lf 1117018059967332359) (lf 127005338443943) (lf 127005338443943)) (node (lf 1646665) (lf 9371864826031473524794) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 17181409403) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 7010555469509138186272) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597722763) (lf 3260741) (lf 882808892198256678) (lf 9597722763)) (node (lf 61026184060967) (lf 1135001672419278892) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858300615) (lf 136354743648356) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194661) (lf 7305739392490930634764) (lf 7584194661) (lf 7584194661))) (node (node (lf 5570256915) (lf 3441009) (lf 7305766438277950718008) (lf 5570256915)) (node (lf 3825655861) (lf 9371873826633658515502) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587207) (lf 140754333843470) (lf 48934106587207) (lf 48934106587207)) (node (lf 1859763) (lf 1044938477173276686) (lf 1859763) (lf 1859763))) (node (node (lf 122606218076303) (lf 136347495333895) (lf 1153042464174211142) (lf 122606218076303)) (node (lf 1441185969377509408) (lf 1144039658134208564) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1567320846287716428) (lf 1044959919260631078) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 2072701) (lf 8560226081394077073430) (lf 2072701) (lf 2072701))) (node (node (lf 7046832169) (lf 1135001674701570092) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 139650460008506) (lf 14564270277) (lf 14564270277)) (node (lf 135805324288199) (lf 1022439174492110918) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260687) (lf 882808891795603488) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1597579) (lf 3227941) (lf 7674737335355692335136) (lf 1597579)) (node (lf 3959775267) (lf 1294390) (lf 3959775267) (lf 3959775267)) (node (lf 14698504331) (lf 9150621000632472748108) (lf 14698504331) (lf 14698504331)) (node (lf 66528037642313) (lf 1152999579327774732) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13758505101) (lf 3424599) (lf 7674674293757002055728) (lf 13758505101)) (node (lf 8781505959783715651750) (lf 9298122878036193493036) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092016033906830) (lf 9372081021903331885156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 1153035863212032012) (lf 7584211023) (lf 7584211023))) (node (node (lf 1270064576834265098) (lf 3441021) (lf 882809993186279486) (lf 1270064576834265098)) (node (lf 11585104749883086422042) (lf 117653515976756) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 118211661586583) (lf 103364428587034) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 8191075027137100775446) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476967587) (lf 1035940073541779532) (lf 11476967587) (lf 11476967587)) (node (lf 13490495683) (lf 13825065014) (lf 13490495683) (lf 13490495683)) (node (lf 140202699612375) (lf 1022425979412856888) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457101795695841518534718) (lf 1153022670011826202) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 335879) (lf 3457327) (lf 7231952429390097743908) (lf 335879)) (node (lf 11068532859376786292772) (lf 1026940572411920474) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100344827939107644646129676) (lf 119861129461846) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1117020815994978472) (lf 6493974566855176880140) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 113811198828687) (lf 3244383) (lf 8191210149419573297200) (lf 113811198828687)) (node (lf 97318524526761) (lf 1144008871808729132) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912791199888) (lf 1022418279878557708) (lf 114912791199888) (lf 114912791199888)) (node (lf 62129454063665) (lf 6493974567954688507918) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1548443) (lf 783720902222528556) (lf 990910677894529112) (lf 1548443)) (node (lf 1564735) (lf 13690830900) (lf 1564735) (lf 1564735)) (node (lf 1549304248486395928) (lf 1022425977802244128) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 13872496543863466164280) (lf 8560081966206000955414) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1026915284316102818) (lf 15301927012) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 98531217821735768226848774) (lf 16912449590) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811075) (lf 114361826566224) (lf 811075) (lf 811075)) (node (lf 141304291885304) (lf 7305649331493499338784) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1384593) (lf 3522875) (lf 1153035864822644772) (lf 1384593)) (node (lf 130304812884109) (lf 7527055302971760164908) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232238784587) (lf 126458467762266) (lf 52232238784587) (lf 52232238784587)) (node (lf 1941707) (lf 1153011673955860492) (lf 1941707) (lf 1941707))) (node (node (lf 9731956877) (lf 3228009) (lf 1153040263674527792) (lf 9731956877)) (node (lf 11363716797751741530148) (lf 7527109347266800336942) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1810643) (lf 1022408384407977998) (lf 1810643) (lf 1810643)) (node (lf 111830139851395718072385586) (lf 7674638246268285353998) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 105014166282395) (lf 11678048302) (lf 1153030369411907652) (lf 105014166282395)) (node (lf 139650796044462) (lf 1135026961187029044) (lf 139650796044462) (lf 139650796044462)) (node (lf 122610379350219) (lf 1044959919126413348) (lf 122610379350219) (lf 122610379350219)) (node (lf 9445854497302812229816) (lf 140750106050582) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1035920284480454790) (lf 139646433361927) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047028807) (lf 117660227125306) (lf 7047028807) (lf 7047028807)) (node (lf 128108474179749) (lf 936853182742134846) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227913) (lf 8191147090228696973344) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10403045515) (lf 3211591) (lf 7305766428382346068006) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 94565516623916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967751) (lf 136354877866086) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389501029) (lf 1153022669072302092) (lf 8389501029) (lf 8389501029))) (node (node (lf 10256777044238889312262) (lf 3359091) (lf 1153025970560024632) (lf 10256777044238889312262)) (node (lf 8120639543) (lf 8486484154289517969454) (lf 8120639543) (lf 8120639543)) (node (lf 48934106488855) (lf 1022413882503069718) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389599349) (lf 1153030365788028942) (lf 8389599349) (lf 8389599349))) (node (node (lf 122608365592727) (lf 7516635143) (lf 1153043564356943952) (lf 122608365592727)) (node (lf 97322144410151951708749891) (lf 1144040757645852724) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1810651) (lf 124807187660848) (lf 1810651) (lf 1810651)) (node (lf 1711436586065690716) (lf 1153049058022850582) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 12416524455) (lf 927837191353778222) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 9372080998813587701818) (lf 15638143177) (lf 15638143177)) (node (lf 135805189808295) (lf 1022438075651555408) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211543) (lf 990895282852692000) (lf 3211543) (lf 3211543)))))))
set_option maxRecDepth 524288 in
private def p36878 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c3f088f1115214fa971c20906154b8601a82a6903f242440f52df81ca01928cad19506e14b7610b831ca5b704240888508a5b31dbc2c4918ea5af13541c383cca5ab08a41128022a5a70e1c1c084f2a5a303bc0ca52cf8246467e19b919ea4bf1dc435b925ea59b1dc439986af0f6548563b9857d242946a63b7871323514b2e0768194a5234a443d9489f9222227a31bc4d10c6d23a634f84a50cae23a42374893918a224a964c0f100c9217e436885ea58f214446bc8fb11ad20fe32b883f10b5486e3b6834f24354b161558280924b249442a87998ed21e6436b8318a587472448c52c18eda0d0490d52bf81e2130c95ec06305994aee3ba83570d6e19cc2b1841f083a4acc19a52b99232222e493888aa44b16f491252b78e421a8c3cb52b581c6030a959c2d700454ac633586f50ad54abe1db85eea55b1ba416b92ab89e64aa61d18022a54f183436152a584120c4a951c40f08a14a861fc8064a53f104c268857b0ad54a763ba84d90666463416b9254a5370ce43ba85890e261f143c74809922a202294cd20500ad13663ba8671046208cc26c5297840e18f2474c8e9123a2232429c8c310a54a562638508a5271dd41ab87b68fb31f6441752918de20cb2947c69d0f2d23ae4758656a51b1cd43d852538eea1be416b92530ad9246e3ba85670df20cd23e8c7d112354a2e25286c4a4771dac203868524754a261168672a50f1dd411683570d6e1ee43788334a50b02fc24d5283875e1142940c775045a0d5c35b832d0de21ee293ec69524f949fe113833724fb028413348ad924e22b23cec7690f3949ee38985890f1d49e6354879ca3871dd48e152779236247443252758e4a1e6a939c337058949c62c58456a4df134c011526d8eea0d643dc42c9a41a20e2162c2c900be0b12935c0a50935492e3ba8131249514b647986c483ab075415345278a5a1bbc29352698d561da439283530f31499e20d841700451de63b4877924cb2104931c7690e421a8c3cc45f38b7a17ca930c5c50d620f2c39b8608a3d3103c8f4525f86ae1eca92ec20103f6178a92dc5c50b920772473c7d911ce195a92cc65704fe23a448e883a916b195c48c892711cd1f563ea88b4a47b1dd491e52578d0a15c48dfc5930ed2495c3bc89190fb222b449291bea4af164c20686a90ed21b2c3678797097e1552457c91d115d495620f9253883a008a208c4150822008a25fc4bf115d494615c86c2a49f48ac495524d8b8e1724011524b89aa16842b652498e4616543cb488991f62222923c4a1093549160968022a4871b0c920c91b123a23d291fd19311e547a634a91e8a47b0ce43c9523b92521f4445789250fb224642b887790d9e155291cc69d246f1da43cc523585721b12919c5c30e221a2c2f152118eea4842918c0bf045a0d54151522f845a0a8a420d20d12491f5e3eb88408fa71da43e948578ed21e7c49487d110ae086c90d522d907a48ae48888d4a453086c13f522784260ab413f519ba336195a912c3b70be5488e25086c4a44303a416547d384260d2c3e9521f8cae22cc41fc8fb11d51f4e3cf892d0fa620fc155827ea43b0284134521b85aa0c6290cc21b05aa0c823cbc7690f2d485e25086c0a42b1c4c3c5521384360ac413f521182460cd2907c8ad241b249c48c520b91f620fa904c83f11f624b2903c03903b61acc8ea520591e21f82901c381079d48060fd819d038147fe01c81fd0512076a8fec9171025047e26a8566823b047c005811ca3f71bc437c85248a1b143428a86faa3f347e47e981f91fc147e60fa81f71fe147962fd83f323c917f62e285fd0ce547de0ce81bea3eb00ec1c2840f079947ce8f486730ee604d28f8c1fd03f6098a8f6d1ed20360f848135015a02a0f6c1ec9016a02b407c1f09014a04347c481083d9203547c61ef83e5202947be2448385079947b61f483e5202d47ae8f591ed07a60f4423e838108a147b61f683ef08a147ae244918aa3d31dd41138672a3c3088c8f051e5807247928f3c03903fe01928f2c1df00420f428f1c3ef08fa13028f0c6b30541477e01d83f300c9477681986bf205140be81787a92065476e2e287710e661bea8ecc3fd0eaa18f240ec9171039475e01c8064a3ab07ec01c819d03bd474e01c81fd03c121f648a887ca3a30ff403251cf8c861e048e6c9190fb2215447f83190ca61b7a321c6430c921b7c18c8903122221628e5c6b9093d47264938854897f1f4449444b98972018425f51c7878a008a8d2c5bb0e121a0c8d251a78ede0cec8d351c5830e0a340c245e18b8617828e1c32f06621ba43308792a383200448487f4a37f1da4354840d0f2e1b542aa51bd86ea21ae3eb886aa3771dfc3248318a3731dcc26a859d083215928dbc77309aa167420c856ca36b170c1d785e8a3671c1c343877aa35b1da48d687d91232468c42b87d112521e6c3ce86cb0c821dea8d1c31b0da2468a8d8c929235f247442b51ad8ed22154492831b0dae1e6a8d5c2d3063146a62c4878aa34f16243c951a58362175a8d1c31d0c921dea8d0c3f90c79467e1138330a33b1da435582130f32195c494919b923a23a28ccc70306061d028cbc2ab0d560d2c1b88799232b218c8c9c92712494646343877ea31f1c4c3c9518d8ad61be419944d98ad61364011518b870a0f5231bc57d0ac918d631a80630c6d) (ReplayFast.packedGroup 6 0xc763b6831c8ba316ec2e845ef8b7a17ba0dac027036906de01381b68367009c0d9439b80520e6a1cbc029072d0e560148394873300a41cc4091804a0242049c02501250236012808c811f00940474095804a025207ec02f01f903fe01780fe81f700bc07d40a7805a029a055c02d015502a601680a8815f00b405740ad805a02b20e7c031039d074601881d0839b00c40e641d38062074a1cec02907390eee01983ba877b00cc1de43b980660ee21dfc033077d1e6e3b4879a8be316f42f84831923a20c2464c91d11911f9649387e491a3249c468487791e221da414c8f110511fb647887ec918b23c447047f791e21fda44dc8f11135220647888808f9b24243e648759212237a436c90910e9209e484882690032424400484b90da212a41bc86d106d228646288a091cb23ec47548e391f623e21bfc91106fd232e488890e908f244442348bb9222232a430c861117521ee430887a9187218447248ab90c222aa44ec861113922164308884917b230c471482b918620aa410c8c310411f2e48b87ca916f245c45b4873922e21ca405c91710151f2648a87c890df245445e4823922a208a36fc9070dbd20b648286de8fcb23fc36f465791de195a3f1c8ed0cad0dfe437837e844320b411040578fca015a3eec7e300ad1f6e3ee80568f9f1f6c02b40158f9e00523e6c7cd00291f2e3e58014a4f31da493c43198eda0c62190c76d06410c6e3b6831a863f1db418f47818ece1e023bfc7670efd1e7e3b4879e8aaf1dac2ab455b8ed6156a2aac76b0aa915663b585588ba716ec2e945d58b7617522ebc5bb0bad4dce01d9372a6eb00ec9ba536f806a4dba95ac035256949fe34a927ea5af00ec96b519f8eea467a967c775259d4a4e35b9292a51b1dc4946520783f6481a8c7c76f231d49ee3b7927aa4bb170c92e52038076480a918c6b9246149263549248823f1dcc08f51ef807647ba8fbc1fb23ed479610091e4a3b308348ec41db8072076a0eec03903b9077e01c81de83c700e40f143d180760f421eac03b07a90f3e01d83ce879b00ec1e643d380760f4a8c5c03b23151ed63b887b48f671dc43d947b78ee21eda3d8c7710f611ee63b887b883c300e40f045698ee615a22b3c7730acd0cd63ba83348adb1dcc2b645658ee615922b5c7730ad518de3b986368f1f1dbc3c741a98b9206a21c4c5c70711031601a80c48c1317143044103806e040a082c0370209031e01a80c6818300d406040c3806a030a080c0370201178e2e185e28bcf170c2f346078b8a181a302c5c50c09180e2e286028c031714300432d8eea0cb2197c775065d0cc63ba833086671dd419951b38ece46ca2f2c5c30bc917a62e185e88f271dbc3c947918ede1e423c6c76f0f191e2e3b7878aa6ef00d49bb536d8ece4db29b4c76726d14a7e3b9929ea5631dcc958525b8072496a3e4c7c900294e1e1b7903293f709d44fd5385818202049c1c0830ce52c5e84a86bf21212af687490df0e7642a2535cabd05620ae45354abd962e0aac55e4b1b96360ac4654538187a2171c1c386faa6ff19b411982310df6135c011537d8cda19ac044924ca6f7419484b82eb1e694de680190f506de42ea9bbc0e508f64dba9bac47726e70e141e753718dca1bb43ad536f8106030a9b6c76b0eda2faa9aec75d040a4d729b5c683036208fa9b4c76b0ed231c29b3d11b06de40c262ac7210e4631529b2cc310b2a31229b1c7310e1e4d862a1875e8ecb30c42c98c648ec71d8c3708764a6bf106c05d8088a6bb0c2c3ae535b8e1e134437d535980b600640e053578e1e15143ad49258b7a1a9c39481cb0be121563b389248fb31f6442a522da45a09fa9aac5bb118e210c2e982df0c160bd43ae53538e0a19fc3bdc7670ef54d46396925e9093212441ac8fb10694d3e10d92c08efb1d9c3be51ab843646aa9a6c4212697091c339520d8e1e1d72492c77b241a24929a4d349224d224647d8890a693173c88f53478b221e5a9a2c92310d60dc2932c76724ca1dea287c50f0df54ce60d89338a68719c422c534185a60b7a99fc2d90df54cf69639336919b0b7c46688fb10914cee10b92c0a6731c242dd86830556084c2e9823f1067232c4888832a6530aac994533785a20bdc1775335a416216a41cc92710714cce2e78e14a663079c6bb5313a626015a997c287051a0cd2996c05726260252995d1c910c54ca6109827e91ab2354488888ea64f150c292532591f62332991c02d068602b2990c7710eea0a341b147df92121f7c02b4819913a06444308818a5db015c97681b2a63f232c488891e9bcb0dac6f247f18fe2245498ec81103214c6e0718064a6330a240ee531791461ff648a87fc9203247448086dea5ff064497f8800a62b15c46095313a5ee1f72988cdb11b2a0dbc6a6530fa61e30cc2c78c4aa61f16442c98c22a5f7319c8fecc250b2a30fa3f4d1fd0fd12b9e97d8bff06962b9a97dc34525f54c363908729179d4c2e17893099256213e488884ea60f1c24481c91112061b7a422c91d1089229e48488a6a60b2044981c9150fe14c0645392ff9212205297ec8d710b54bee1a18b1ca5f3225c97bc9170fd14bd60768064a5e703bc03252f18fd2245c3ff52ef80ae06d4976c81d0fb94bae46b8848a5d346bc426520580ae481445452e787ce043c29f84b525cb229c48488988fc3)) (q (ReplayFast.packedGroup 6 0x40341f184ed200902461ee900700760f8c80283e720120fac808804f07ae04bc901845d09023b14a6f8423089212dc72292a100d20804103820b1f923eec7eb8275047602aca6b8090a9bf0f9c80483dd200e0f8c80283d7025e480c2408ec508fe11748e785230a3e13d49ba838129be403c01d83eb2022013c69c8d3b07621c542ec86fb0ce6069c0118067010a3e142a685970152539e3fb88c0a9cb08ec0e794db0369538e027805504ea01a40e794e181224bdc412412f87ba401c1f590110bee17d41eb83e720120f8c802838129be1ee401d812f29c24a8431787c5202553861f3900907ba401c2408ec507960fac80885fb1f9217d41f1900507020f5c07884b71fae0a941d882750c4e2bec2998b0a825f0f7480383eb202217dc2fa83d707ce40241f190050702537c3dc85fb1f9217ac807803b009e015426080e501d603c476282a51c8a3f5c034827515e22c3c2c98a05014e2bf40c487f5025e008c4138197039d537e23e852107995376005808ea9b7208c40d54d985d606640e854d180d25342a6bd2f70fe502ae03480aaa9a302a4a6887f2a9ab03d408d80fd10022032a69c4e92015534697b808ea99f01ac04694cd8236532e40487e6a99301dc06f80c28f33464c8e48798a98f219443191af23261e62a62c76d2986239442d892d0f31530e36986db298348dca5fd1b1063152f620c85a50ad952ee10181c0a97308140df54b785a20bdc16f54b5820e528c07a87f5100203f2a59c077014552c61af80bf06c152be06f8064a95b164462e54ab8e560b548c8531fa63e1742a54c6d70631529e07a80faa94b033c0668fdaa94701c405454a181b6034475f549f900203eaa4ec3e71c05526e6fa8d730bda382aa4cc20d0621525e071828d26421912a4ac7dd117a1892a49cc8d0c1e31eaa48c7550619523e10d8280a39f0fb48e7548d919624aaa45c1990365522612881bea90f0a34a42c0e30585520e1138330a9030384063547f8d6219caa3ec84705c151ee3308332a8f307cc94c547786ae08b492f86f1066951d619783310de219a43d9547385a60c6aa38c22d066951be94c946ca83b0d5ca0e546d915214f2a35c2cf066551a6385875aa6ff4dfc19654678d0a1dfaa32c2f705a20bc2a31c227066e0cb2a30c6690669517e358873707961802a2ec3ff0c7d516e0d887090ba5516632a8320a8af1c2c3af54558e36240aa29c223054551461118672a89f06c416f544d8d6e0d5c3dc544b84060b2aa24c2ff0e81511e19486faa88b171439b86faa7e71c349f954438ca21552a20c707287150fe3428c0ca87b1cb43da543b80ee008aa1cc6870f0150de3978608a8670b443839432a71f1a149c754358e52072c49292c7a58e0bbaa19c5bd0e52240a8f5c6ad23d550c61198330a85f182c301542d8fca2462a15c7df0fe950a60e59084a84f19c4133542585aa0c6aa11c2df2843212c36f541f881e16caa0ec6b7045a2442a0dc061032950661558370a82f0e8c27953bba7761ee29dec3372779096e12d8672a82b1a3c2f4541382564a72a08c41327f9503e349833b0f25503635c8672a817232c42c5409882616042b554078cfe1c143c054058b161e4aa01c33923855006119926ea7e71cbc9f9539b88264e6a948c62725214ffe39986af0f614ff634a80a108ad4fee343877aa7f346c43cd53f78c161d6a9fac60b076618029f9c62727d3180430386590d6649749f481daa7e3134427953ef90821dea9f6c1a103794fae34b8672a7d306742f153e787020f329d9d3b325224f961ff8546a7c71dec961831aa7c31abc39983f107fe18029efc6af0e66182430082010c7d4f7626784f2a7b740a481184651d9d4f6643f8873072d4f5e26786faa7ab08040ed53d390da0e729e8c395279f21ec02b53cd8d161c443c553cb8e0217429e4c73d278f234448543ab8d1a0eac2f053a98d164ea29e2c07f01814f0e3e8890ca783083431c53bf8e02183c39f53bd844e0cca9ddc66906614ee6387875a91630a8c152822b03bd141e283889f11614ede116832c8aaf4e3c2ab52918d1a4a429b3d36721cd4ed620c84d10afe15929d9c4d10af60ebc27953b18f961fca9d7c33906b94eb63fe87cea7571c542f053a98e221782941c68d25054e9e03f92b4a74b01fc06153a38d6e4e8639687b0a73f104c2bd8564a73b1a2c8d4539b8af613442b253998d6e4a329cbc6b70f6d4e563428780a55f1a3495753558d221c4c9aa53938dfe4e463428571265e4e3e9078780a71b0394063538b912222ca9c4c6b525194e162898546a6b71a449aac58b0f154cbe2638571265b101c2aa52718d2249c298cc20303894b9e385875ca5bb082c31c52bb881a1552957c71525230ebc2f05275841618f2913c72d243b1ad43d8488f911e227c283521981c6031a8f5c21311c9125e3338496a39f0e041e851bba336234a8d5c70926a9468e012932ca32f08b495d48e9880623a242bc35110ad46463b391cea31b1d9c8dd4645806a4e12321c6450c85249e3b391a2923b1da48cb491781b64b9a48ac727255d24463b892908fa71aac3e9490f807647aa484c7752319241e3b9935a920b1dd499748ff8eda46aa47dc039263123e610492f491e31db496e48ef8ece4642476c6a1244d23ae34a921c83ab08ac0ea48e1869a486246fc76924e9) (q (ReplayFast.packedGroup 6 0x3b5c4c185fb1e161c3c38a950724023bcc769958b09d63c12ac7d2012afe563634785e0ab0b3c2c77e8ed30bce56124c1c0311dae00cc77f8cf719ea260c0ef81a52b1a147c081558d80663bfc0188ed713063b1478291d51da61c3c38a95071de6562c78583f30c75562e38a870f2b0a13c477e498380663bfc4c195899d8a3c124c1c0311dae07fc77982011e1614c439d876312ee0bdc4c1558780663bfc01e804109ea146c29e8f04ab0b1cec2e789d690ef21dc454451f8a3e148c37d55839dca0dbc779558183fe077aabfc19d037955f60fe820b0c0d55ee0e09201040e180aabcc2d704620cb2abbc60927aa1802abac5e9040e1782ab9c69504d154a63809528aae304ac2c0929caadf03849e252538df2494aab6c4c70ab555ae3929236aad308140e255678fee203aa10d3ef0f2d24560d89420802b21ec00a45618b7a24522aec6f90aba158426c8334aacb1ad42d7926caac74fec92092508fcb0b4439587e4aac30f2caafc1010a5d53ee0f994faa0133f6c80483691fd555764688918aab7248447186c0a4a715b420f9252a68f1c8c9a3524ba49604c433883348b0b16148c752b9a5721e02aacc85f125e48da8dac7152369555e1a49236aaab183434d9250aaa71cf49e385eeaaa348dc3278318aa9f1cfcaa6c8cb11ed552e15c823eaa930c0c9a055478e6e1802928c67d24a120b6472882ca91b523491b5421a96e0b44a105545840e0712aa1c2d10fc9550634e8345298954fe1db92490b2a24b4448846eaa7b0bfc1a0933b2a774cac1b8553985720dc2a9bc217063154d630582a90d8554ce0ce81daaa3b1a7438c86192a3a48daa00c6f92a2650041995531919223d2a97c6190ba654b6a93873eaa57133c2a355298c321742a93c8c912195496346845108b2178407586330c620192a91c60d0ba1548691f8796aa3f17b48c3551da47e1b02a8dc4b90986039424f551984fa0732a3fc3d1079a47d4a3f5517881e1ae4a28551587721fee44287faa86f1964333845488b718e4a1b863e88a7116c32f84529033036c40c84b0aa270b5c1188332aa2317b40e7550f8d1e178aa86c0db2a1720540c85509800e023aa83c1ff061d541617685ed03a1540e3fe80faaa03176422383b0a9ff0384950449d910a201a24bc49709393dbe019802f1edd53f635787b8a9f700c401381990c26073c411881b0f9e186c0da54f9872a21ec3f754f7a1aa11b477254f581e2130aa79c44b098553c607584c0802303ec00881cca9df0ae404654ed859608241058762a9d713442bf81250acd53a63f5808ea8231604a0854e387e60f4aa70c6b706b61edaa6fc6590cce115aa28c69528a152ce2a694cea5df1834629500d90c60dca805c6bf2311184e01386130c1a4bba803c06300be13027ebc2cb040609a27e4c3df0fbd3e1607884c11e2b018c1654e458cf234ee383877a93f7110c22686728bef07c4013802f02124a62273c5470e1e1cbc37d412f89b6139c37d40918122402c0978fd713f603c42fb49fb825e3f5c4fd900507ca0f6480390110416477a1c9c481018904be1c9900707b640240978e4507b2401422480eb07ae130a50ec54d14390e4e048900b072617de80483e129bd0e6e06f94b287270e4c048900b07ae0e6c23e847f20261d4c2a385190f721d4c3e2439b825e391407583d709810e3e0d081c0825f04bc7dd80912016013c1eb8d391a760e6c7c2806b09d2139426e84eb200a40341f283d9086a4044803808f040e00ec3f5806510da0e3c2fb86fb034206f48cf82d88bbb17740e0439b827e3fd21c7d4e50b960e6c1bd94e107a104be4fd900507b2401c1c9823b025e538c1008fc903320244805804f0092010402a84e5201a10d404a87eb103e06d41c78ff5027e3e1403587cd01ea3c52a71c0912016477c80383d929bf13a48024f159e2a3b1628d8102825f04bc1c9d01107ca27ec802412f93f640141f0900901ca3b14034823b009e04bc02f89fb200a0f8480480e51d8a537c00883d9200e08ec02a83d7036a172c1c994e50bd617eca718fc8a9cb017c31c54df80d20f64803823b0122402c027805507ae02343f587e7103e4c0ca6f81b5032e06647e485fb03ba09b4055845d07a653862a1863ca9bf0f64803804900820f5c2e5838f0f9206647e494d38bf618e24fdc09129a520163ac830e825f207c3f5808c8123014c027805507ae0fac1f383dd07c640448049007200a0e040488f15100a039407580f11d8a39147eb806913f60ec409785cb0bbe117423e8fbb201e08ec27e80a90fea200440f80fd002206d24fdc3e7201220140758e4501ca3b140788fd700be0f8c80283dd200e0e041f5901107ae34e469d84230882111c25b83cf0bd617d42fd86731f9227eca71819703323eec7f3c5df038127ee11b823b1f76177c0cf81be900b024478a83e3200a0f74803838100760f9c80483eb2022014c02a83d725420804103820d04163f247dd8fe71fae066417589fb08461124722823b29be3b1424083cd079e13d42f581d11056201407f54df809e015413a806929c207324fdc2011f923c541068fe705d6082c7eb84bd08fa120423f8ec503160a944fd412f87d640441f1900507ba401c1c083d70762177c7dd85cb07ce402402a83cf097a17ac2fd80eb01e23f247228fd7033209d4a7240918122) (ReplayFast.packedGroup 6 0x10d4a6851d1a7be18d2043c20b23a1021604380850ce517d607784c288ff17d423f83ceade300840df56ef890a5bb607284baadd756fc17056e98d0a101c2b88438a5d30b5417992e906315b9e1f0842d2dcb21dc1ca56e38d6e0d6c3d956e186064d4c9e193beadbf049c92656ddac2a5b6e0718644adb30ae49fd96d7a4821b12b6ac2b10d855b4e2e385c50dea1bb429296d187de0f3ab46d4a301ea5a32b67d3030ffa02a4b66c00b01f50a960308546853b0a94334829cad971a8414056c9946a16b461152058d164812b63c6610f255b16497879ca84b24a48d7942489ab15a42b584d50b715b0e926870f07024acc37d55238cee548ab60c0e127495afe37f9420ad7b19643dc56bb8ad605842b256b9836240dab5bc5a70f69597e1f0837d08c6597ab5ac52102095ace97b9678ad63017c0ca5641879a59041e856af88625aae03496aaad5b18d48dac68d23695aae065808e849b0934339567388c659cab54c54d0b2d5a9e01483e125315a961be83d907295a8e066966ead431fa4047569f87e20192b1cc0712c715a7601280db020e00bcb47569b88625342ae0d5c118f956b60be95acad331cec29f569787de5a5624083ccad27221402b5691a1560ba484b568fa53253e640b819084d710bca7c968084c30984330826aad1b470407d568b89fe14e243bc8770a715a261de887f07315a1e2fd81dead0b06f4ac681c0ad0705ac0ca54e7889212ea2ccc0d108d2153405494e70b315a0606b842f011d59fe0b38104acfb056c080567b886259e6035808eacef10b4b1256758e6a16a4b10567387b60ee2b38c54d147959be08392ff01f959b61068064acd715fcb34c4d10ad5599e0ff830aaccb01a406580a8acc70fc41e65661885a0e52b2fc5030771597610391deacaf4bdc4399656acb713442b356598d6a1edab2bc435072a003c0474fc980663f22b2ac1a105b1594e1ed8463096159460b9960eac9f004c005843529f2023ab26c435011d54ae030952aac97017c185564987f603bc25d438387060ec2b23c03306fa4f42b22c20d0c75590e6048c5d0ae231e2b20c6b10c0501f603d807d0ce558fe2ef83b0ac7b11a4054563b84fa029aabfc1fb2afd58e623280a8ac6f09d4053563586fa17b41dd563382ea4f12b18c255058958be389878eac5b133c297562b88f6121c339562987f6130ab13d4d50236012c40787ed011d58961ec837d0772588e1ca887f90e621fab10c6b50f71587e1a188feac3b0d6c0ed561b8dfe1deab0cc345042e1e629c4c5a92711585e392834905ee465491b448b891612443395615850e0a44339561382e60412122c4ff01f908f611e8649048958461f985fb26e54c060c893010a71583e28b8104ac1b00c41ef85ed0fba20ac0e8560b804e042c01783eb28f1582608380f525fe03ea9b7c48d26dd581e1e983d500c2007c0625605891e0f32a0dd41b0a8d580e0f38199036d580624793a4800b220494c8005077157fe0408287018957f61f6848f27cd474607891d0abf70a2c0ee801d018957e601483e3253157de03880a6abeb1c440e055f389fe344aaf8cd7f06de3662af7c07f249952d606694b4abbf19b4aef55ed97820d045fb55eb868a0d245c755e9806e49340908100abcf033467755df84d24bbc13351a78d7e350260fc6930dca469a5b9c60d183d2dbe2e185c516de2dcc3088b70abb7576c6f783e11c054cc6aef93311abd579606f80770181578e069806b01194bbe2e185c92975315e2e185c518ae4bbc62755e182d60a9a5c0cb8116f5577e0f981ed1a9d577601480271ab1576e1f483e51bd14bb60cc92ecabb311748fe55d781a6036c66555d5851a0b2aae9c07701895746ae88d8d03d235daae8c1f703da358aad5c3f12b55573e472885b063d573602f831298a7018c1894c518b8617146268c530c323142a8ec6772a394c5e07e93170a712e063068b80ab97032c94c55c981a601ac04687e98fd20642ae3c2ff164557162e185c91bed570eae08c730c3231f2ae0c60f0c2231d2adfd1c9108556f62e78d3cab77041c07e55b9806600bc68455b78dda1bd42e285c70a5614a423e83ceab6b3854706873b1b5956ce2e285c903bd56c62e185c9040e0702ad7c20704c956b624294c8ab5717142e3851307a14cf63948347124a072c99e55a9888a0fd41d855a785d633e2ad2c5ad2b470fec2a355a180ae21ec1ce559f893216c2acec3f501d61124261559b8b86171402e805b0c7156666d4836f1b19565e6a985cf1b39362e6a28da506de362aa79c0eb29e5564603282092b215656900829eab23081413251fd81d612ea704c595146937de10281c08d031e5498791fc880b37dc70484ff1a1d0e463408391080a10faac5c20d0615562603c924cab0f0ff4ac2c0f10981541e19d92058e221e4a782c12900453b4e34e8719246d275e2c88bde807f00bc01f8eb69307481429c49778cb219841514955910222a201fc03300623bfc76b89830bf617fcac5803f1d8a1d6a01fc0331dfe56244aa85cb00623b5ca838ef300663bfc4c185fb1e1617ac020803f0e76188c46288a92b0e040a4aac0311dae541c7798cf519ee00cc77f89830bfe562c2fd8f0b24023b4cac88f052b0a1cec4bb89d703623be44aa84e1066e1becac9c1a505b156460198ec51dfd562e0198eff0062)))) (q (q (ReplayFast.packedGroup 6 0x1b12c0ac359259d571e18195c6b0271adcc08c35b0f71512638f9448a8ab16f4a2a484b9096248aa0cc3472831603e0918364a39b03640fb968e8c871d9c1a082d50e56190c8e6877ab01b4724c02580b8cd61beaa37c3eb28dd602608795c8b00f0434b5058058ca61b6c18c5803883215a2c00d4b706e206ac1548264aa6b0764a9a57ff87d25a3abfed2f9011d5fee3869758aff30fa43ef57f78c160e2c2f057f5845a5fce1aa8330afe30bdca9c57ef8e5e1802bf6c10d2d1d5fae37486f10ec15fa63469700a5874b0c9fd57e78d5a2392bead4a3021a5f52bf2c2f705c15f8e01c803b0c115f863388264905307344148802aebb1a6cbae4a0980c607724fac9f505562822befcacb055629d2beecaa505562c0297cd2f909615f6e34d86110e3617c2a9cd3fb24ee54e2becd3c31c895a8603580d32d415f5e308871b0e7d5f561f4942aafa71a7c36157b78b7a5eda99fc021267d0c761a1821b06395f461c5808b08a55f3e05980f2af9b1a0c2e857cba676502cae757c98d4a239a1d2c021074a5d622acc5590caa0c72bdfc69f2f7d5f1e1b79000af8b1ae424a57c381b65822be0ce79085a39d2a97c67d03621864a9785d30dae2332bdfc4a50d8154eea9d9536a447488c22b57bd84224b02bddc34321555ec6350920b11c623b4bd89250af731a6c308954caf6f1c9c48157b590b65ece90588e304fe1b0cbd8c1c7285d5ebe10d82b12a760c62bd6c6af0e66180abd5d53b25815ea632f867104d15e9e15c953caf4b53f431a57a3893610044724425884a1b12bd0c67b0cee306abcfc40f08ad5e7607480a2af371a244725799838e4cda945c69f25154f1e17f81cb278d5d7630886c2970b5d745c282f717995d7617f975caf2f3e44852854d214532a61ab8ca1845a0cc264bcca9192e183c6504ca38c32328abcac3350cd219c43dc97938dde15b2a38c35728e154be33b952eaf2319643338450af1f0e2c22856c7ad8e0ccabc6c6a10d855e2e31397898e5e180abc3c057113a12c2bb6c60b0356178a58ccb192eda2afabc2c03b0792008abc1c2b92d715e060ff81dcaeff199c2b6577da3ee0a7c15382032eb55dee3068ca6aef319dc30695552a62516a468c8d111e55dde771846d21a55dd610582cc96330ae41558b18aee7184464a577180c24af2bb7c0f10599246e48d86710ad15db61588a6caed70a7c95a82a6aed318f42f15767aaea18f42f05765aeb2018c1fc81bd0bc55d8e0918330aec3048c19753c78e361a6c30885f1278e1cfabafc67d04815536928954d2b9d5d761818b2aaeb7038c16657598bd255d40de52858d724a12babc3492ad55d56116835506695d4e928975191ce23caba7c2ef04fe482c42855358d660a7ca9a8602816b02d424b574d8e4a464c8e492370c9e4b02ba5c6192b9d5b5635096d4ae73104c05097278d2a1162ae7c71f2e4d48b60e5922d2e7156fe3b695ceaa9306c4a9b95bf2a915d2633b97410fb254daba3c69d0572585aba2c2ab04264daaba1c21b26a64b0c96057418362085caa5573f8ef624648e483450e4a4b0432793eeae3b2464327971caae70fcc1e652a785624a9aa5dc6952ae652ec1334557880e15c42ab554faa9e1b0ab9ec83712454fbe9f79236ae7734ec96188feae731834492553785a654dab9bc2f90e3e1cfa309c6150c255496386952489cf1714273537f8eea4dfa956c6f925595ca633c9728adcb0f8cb725735821e4c02b23c3d92c8d58360f6960c800b00cc002573387de12f29c0c03b270123a633d88e890af1aac42b521b8e4a486a9efc0cb27bd5b6633c96d8adab19e4b6a56a381ea5a8ab37c0f52cdd16660388598ad7f1c64b5f569b81a25a6ab2bc0d32cad58de0389636ae63041c0c8553f93ae2f9aa82c1ed2a09530e354953e8c97192ca6153b38e2a4ecaab5c69d2ad55c1e1ee9706ad330facb4c52f3806e4bcab1cc0d12c7158f6068963cac6b0f94b1a424582160912b97c1072b9157ee07195faa9a3032ca6854ff841a53faa88c1ed2a214efe38d93be86ff16fc1bf57258d1a5c92b89c0e92e254e36242938c9fcf081c7f3550187fa540223fc3f308fd177610385dcae5b0834402563f87f258fab43c2012d0d522e0f3948aaa5319dca9455078d16541aaefc65b2bbd58060bb96008ac31a942b040ab819602aaa44c2032911529606894a4a9430374a5052918e1a4a4247dc1fd11f523863b688e0aa6707eca9955ff81c657fa01fc02d007d574e06f95d2a9fb1ccca7e45858d2216129f3c3ed27cd4dd61f79374a40f0674903520387da480aaacc6b9017e0a9a90dc34f2ab2486ab95c2b12e454d1615893451c895ca69f7956aae4f0bfc39f55498e065522b92c58b2a0d5c8e1a1953b2c3d5c8619d8790ae3f064c032571da3920c62b8dc4130b0215a2b8cc6410c925302b8bc20900c95c563598604ae27080c12882ccae23080c0de570f841618fab86c51d020514ee480884d05dd14de29b80530a755c2e38a85e6ae130fbc23e83d289c3138427886fa92ab255429c570789f6118c1dc538d82fa4e32b82c02f02161f7ab81c1ed0b9e06640da57018e1a178ab7fc0e3018a57fc9c156fd845e0a649c156fb81ca1214b7cc17727495bde35c8498ad330444b4c4009805221b43ef800907295bd607193c4ade719a4338849ea7bf) (ReplayFast.packedGroup 6 0x7f415344d99212160c26c57f3845a048cbf9580f8d2a089c19b88eb01420ebc0dc841108b1518ea31980f27795036116940cb1fb131c2c792bab07360e448c58fb91c6216ac7cd3170006260a961d2c3267563b620388e4b16b131c3215809a46655fc3014a938b1248123dfc3150e722a4c3bb87bf061a0bfc87a833d0e721ddc3df830d05fe622411b90f50292054409f8ff31cfe60247cf58898dfe5124486939da35e1f4496086490ef52a4ec2e8a930e0654d45c387010e0661749ce8b76b07b170cc4458398ed660f21d2c68d074958de0679636a4e319ac93858258e4662d22f9c7210be55e8639a9838ad8719e4bd0545b8d06516aa7fc03529fd37de0d08df69213160c19c812b06661ba4c768908aa5300ecb614ab580be130a549ca93156a61746474ab5b0ba1ce4a9a858924f663dc9e682ff061a6094a948c992f4e2ad2c12d119086a054473f552db1ee2acaa94c2ff0e3e609430c952d2a516096c2e8b83304a2afa610c05f0c7d2336341945b03622332549d53530ba63e4610858931ee4f3454958f9b0ba4d5464758f78b120ceca93c693231d4efe341860f28b6549c9df4845921a211417055358e721f1260ec2d52a6a4d3a41fc21b107e4d3a549d85d168a3074c128a92ae431a4cb9058218e666082a11c5bb284563d62508456b1e7068c0f158f18fb20c62c77c0bf239563b632f8792b1d71a6c36058e98e6a557ac73c38b0c164ea2a11c1b12845639610d8318a51719ec9455841824a6102c5cc7373171062e389818ab1c7160cc3b58e1838e6302c6fc84f0ca562f60ec9266b0bb62f4c2e98df0f2a1ce40c5c5890315637e38998bcb1bb08940ed58db87020ec2a2cd1af115e5162c6cc7152b19635e18690f4abc305b4af058d58d3a1b02548c67b15214d0e9a1927cb1a715fcb2d531782164c5a179c031005e0bcabfbc6c12fee10eaa2cd4590ab563460ce8fe6b19f199c22c58a58e020b5417c81b12a6e629442c57378e065cdac5bc76d042e19f44725853b16e164cc2958cd87365e7420d849ab1831ae4c6058c38afe61dac2ed85d317b62f4c618b6ab1970fac3ef42f185fe0bc242ed23724c61aa461b47d590be24bc42e87d5098e16443cf98c98c9a156ac63c7372405631633882a0b1871c7c37f973eb17b1c0cc5e58bb89ea5352c2ed85d042e486c34e98bb0e062d9ac60c0bf054162fe2be965ab0bb62ec381985cb1770d3c16a871f0ca6211cc5d871f069e0b5436f86531196213c4b8896f05fe5d34a2495cf05e20bbc43183eb03da13e4085837106e603644c158bd8e3e0d3c16a8653108e62ee17c82e0b127624c42d58b9879614bac5bc6a90b261e7ac5ac6a90b2a1e7ab9fc2d5069e5cfac59c223054162c639b86b30c0562be04d841508ad62b6b8c93eeaa8f1accaa3583b8c22291abc9c5a308325e4cc1d58ab8cce0a82c54d73b16d95ca634e9728b14f08947f358a5908e0b7ac51ca8123662ccac20c5813081628619886693069627632c989cb13f19e43c0589da9be11641fa84c0a80b1a44a0243c5878a0e22c4dc69d0d5230b2c4cc037006a060aa3ed47d123d54d60e58859109e0bba9fac4030d824fd4237544380be02cc45852fd923e246448188ad288508ae115953491c3184447092fd1249625e1fe84baaf6f5edc48f589586725d8ac49c76d042e6246201979aaac31cdcab0588f84020782925c1310b42494c925588d8c2217ba25fc4bf268d622e34e9346b113171431a8e14906720cc9b554c186a21aac10d94c0b10f02fc35c92850ce20a8ac42c0a5054d620e8e488c6afcf1034bf358818f661ed435a85b2af9319a41335551a3264724aa846a38b7a5f222f9c6a30be561fe2c88a38aed3186463957398b025ce2a16c2d3285a34eabb2c1bd2eca5da2afdc1fd2bf561f66088c31094a321ac38d871167d61ee09593bcb0f3068437d5877824a61aac3ac345235961ce8a091490e7643d2c38cb67094a2d22c37c7350df520beb0c882eb0db10642d28568b0d7168408f586986061c6448e58638d12618ac33c7c70f6961968c9882eb0c71aa420194c4b0c30d045e05277a4ee5062c2fd1c92a6d49662de86a7039649620c5c7c50f1d04ee09d818ab0bb0cec539585b817e0a72c2cd72b15d9615ec188aad05562c22c2ac6852e751b7e3b486deae7f5c64b9f52358cfa48d2480c76d235e2402a49d49319055c6e095971a9c13382451c5853897e4aea329c8590ca51b7e32586df1206217c329c92b2aa1192e329864ab087610c5fb985186962b82c27c0b9011161365278a3d0b2628d2c25c59317b11b9e373852eb09340b488c836f21c5611e0a88456b08b574c0c25843868a0d0c587584181420562c1fc1fd058560f62de840d2f914a263b886b7251104ce099924c9e2b018478a583b8b464872c1cc5ad0f6960de09185b289b304ac26c57958b4e0d6409897949203601448058358e6a16b49365833824a5c6ab64d6c9146a16a451c56c98b5e5b22c18c2b90562298ac17c1830f520612c16c35b305716bcb105829af0a55dac13c2ab2e4560961a095489217242ca245823860654ba485d54312154ede1ab93b6aa871c7caa158218d5e1802c0fc2b12f19604639a86b73021607634585e8b03716b43dc58198b5e53f2c0bc2b1302d5cae181972ab02316b4c0858178d42)) (q (ReplayFast.packedGroup 6 0x1a6c34f8c3899ab35846c8823b19a966660b28194b32f170c2e294e580c2539264ec5c519395dce78292b0ab3356646a44ca5827e05449be4c9d993a18643068ca4993b170c2e29773193963c635f8d90abe357c469b536b8b86172412781bf840606fa8d3cd49234e34c255fc1b1157d212610b82d306de0dacc78936a85bf0b4c384821703624dac42482dea7931d7c1ff92dc8be31c6c380860f279217c2ccac6ed0b86171437286350402664e3af999187fe18e269ccd9b1b020dbc69c598f87f6130296fc3fb25bd663633c91beb3171a1cb0d5989a1c6455c1b6902caab7150c3ad53958d0a1bfc308955b27296606781846d22e165e68bf917908ca3c22cb9d4b7125565c635a840f093d65ae20194c28f2f1aa43cb59538d5e1cccbf1594d87e20fec24a4ed38cf21bfc769961ab10b1a1cca95867988a164463052c584264b12c06c72506924cdabcac037007614baaafc6f12abd4ec69d880a8aeff0d645f8413182625e5437886f92efd602eb0a86449efb13ec27f8f7caea7145c081569f82165352a2cc36d22514e2e17581d0a44b00ecb4f4c8d8396292c46991af269d0f1620783a30789322e349879298ff05c4080456d883213442b64c63838e6212623c929235e30be1a295368a770bdc29d4c1d8d4e65c25f9c6ab10a92ef620698fd271611d23eac4d10afe64da190c591098e1f54a2c83211252193c3cf4b0b87de0f42525c72724491f0664287c70b051b663b9980b0ad9160e5258b690db2318c3e08bf30b0632342d3996b29c24ffc5de8b0b18fe0bdc557c7291839160e36c8c63024a1f045f98795068a6604645858331c65c84c368c47155e30bca9b91b1304952ae2e2873707961ac437d95930c1146462b797208db31b646458c858f822fcc64298f7155e2da415c997932e654ea3ecc2170cfa5d4a18fc7d9063d1b66c3386d898ef026c22c46d98db22ef2607c76d0ef6248448c980d329922d62dd867f116a4d4a36cca4b330252ac60787710f822fcc9618aaf316a311cc088735099e2c2cba18c770b861c548da86fb03720b62369c6d90d9a1b4c36d9190a957292ca5598678e0e2da2a55c5710d0a1f045f987770f0224648e494ab0dba131c62385ad0e6a6044c338b0b067e6392a55c6850f822fcc2b8878112324724a558c4730222c2c9a78bbca9571f045f9997929562ef22ebc5d7330f22ec48f9352b30b587cc7d981eb30717142e1863ab3031f045f999810c921904646921b1779660664687c117e60d14cc08919191a1f045f9974d1779660669d8b68a97f085c1a2885590aa660436894beb30348dc3658854aad70d3cab5597f8cf21deacbec6090c060e14ab9597b8d161f1acbcc7c117e60d045de5971869a4d3c0e5933504fd62b610381be84630b5c11883348f8365c452587c1045a0d5419898ad06721f1ac56c7c1177a292c5b482f7061a0d54c5690fe8f832c2c3e0997917791f065b4830d177a292c1ac87c1155e2c2c15598ad05ee0b1484c59798f822abc1558c8d0d56585c5b4597782024deacbac66125b165ce17b8bbcb2e3048c525596f84260aac92c58c9a32622b4263859131924d1ac56d96f315a2c2c116833f177a0d246468a4b0672048c19a86f10f8e497a912c6a5244965bec568b0b2fe6292ac56c34717791f0619b98ad16d22ef418682f731ee1f0487a596db1ee1f1ac56d81514954d161a393448be717cc46a8474ae3b0d14b8c98ad2e3a1deacb5c33f272e2c2c1a68bbcb2d30ae44f059678f8e4ffa976c03125d95dfebbf87b8aaa71c741db86a52aa5655e2dd9956b2cb067c11a42818d4250ac0168280b2c719c42285961a19e173c81d595f81c60a2cc1f56c182ba5b0290bd217250965765f5985d1769554e30795529da71a7438c8921123e246447188cb23261b0c39f83691da5656e2b79406b2b32f74c2e8ba0b2af1a0c8f548df8692237acaac34529512106420879cb2a7084c8cd54a98f3a1e6c32794a8b2a30aa4151594f8b4e604aca6c21b2fcd4d269a49048b297164c93c594990be24bc93c578f8ade5e3a52bc60d14ad651e34e879c85930ab4b65428184360ac49a982c9050163ae07884bcaaef1834c75542b85621a843b386770b760d0c10d935312422464491920b11c623948e4886b2452523cc0b981f063a0dc41ba81ed01a2118430d94a3021a50aa1e3c3c72aed5cfe392973ea4ef49dc9fd59458cf25f6caae8780b2870fecac24af78d3e1a8457b594192425b5647196d4993718443068c9ab27f1c3c3af593d8d6a1252c9dc3f107a164e6158928ab26f10642d18564b26b1cc43b046378afe596c31b813f0cbe4b62c99c3a32e71120e2418672b263052c279592f810a04d2c96c0ed059964ae03f8134b25311947bc592787fa59b2c92c3030e061cfac91c72d0f7648722d2c4190b4a18dac90c5af244d647e15c928aa97b1344a5e591d824a4a7aa5ec1252979646e2c793908f2f1c643cb59198e2a178ac8bc1a705b164561fa951aa36f04948db55578e4a555ac89d4df286f138ca1b5911899e150c294590f892a126405f85b4b21b10bc11e590b8e5a1ee2976c1e725d9004640088270021642603480a6b20f038c16559058e161e2abb6c3372fe552de3818847119652dcbb69736b2070db487f590181d20b32c27c22d309d63fe09197549213) (q (ReplayFast.packedGroup 6 0x331a2b2c5c30b8a570a058c66b1af637b46f58d811a46153437a85650b86172405881c31ab231745ac81b1154102c66bd86e50dea13cc6f58d811a4636b4663866b0cb611646f6854d0aca19b411b95df029234f406995c9299e26ec51e8c07021a2d8492699b91b3a02c41fd95909b5b05446dc4d81827e36e26bdc1551b7135d601a95ee961717142e38b0a9ad707f4145925a9a731d8439d87c09a3701ac06a808c9a0b0a34b194cfd8b86172411b823b29723562674c7a91be1339e1a48ada99c3058c0ca4cad81b6064264ec03103da1f6a64cc1092d19320e1eb99bd2bb531ae12982c497f705a49654bf9b3962e0c6ce836f1b052d8669180f51a0e28a601b937c839b07ac17581cc943304849264a0b8b8a1724136827d03c635b24c3c0cd01b233824abc6ed0dca66543ae48fb8c1e1f0213bcbc104ee0cfc64185c50b922d8447d8a0b130e2fe40ef8b8300be0654af88a29143266bc4ab4bf984ee0cfc331866d16c223ec50582a715d22f0437b8a292bde0cd2574c6630cda27e601a8039054d261e331866d0b8a4754977829e91f709dc5e08bf916c20cfc5748c830cc619b42e2834116760bdc6cc89f9130e23ec14f4bf984ee0cfc33686f724212d865e0834704ed261e2e18bf9130e2ffc382867f0b8a2fbc1548bfb0c1a1a6c542c6c3248265fa514c341145129561768d0093f32a142e18bf9190617240e18b611675261e60f8c9d195a2f0413b85c30b92070c4c389f90672339a4fcc347159d261e64e89f91676261c50c49f98b92307c2e181c3193a339c4abc66d0dee09dc19f83351782320c52a8c6b12ae32644fc4a558b86261c52a4ce79782320c2e18bf918d62a12656cbc104ee0cfc641866d0dee170c2e4832d17f22a140e18c6b16753276c30827784ee2f0264ac6ed0b86171437293c90eb92e0e2e285c903fa077a4c3c98700722e0a4b3c9671a652e0e331866d06aa4b844c34abf8e0a4b0a2e6c5cd1ac5261e37b898684ef2db464182f71b5a09dc3e148fba3aa66ba2e6c2eb19fd09de13b8c1f156509de2e18c1f190617240e1827716da31ac2e18c1f190617240e18d53157e0ae46bd85531906366c2e285c9057235ec47d85c3192a1bb42e386e51b5266a464e876107e2669a2a9d9972ee909de13b85c50aa6307c2e182f706722e0a13dc5c50b9208040ef427784ee09ec6da85cd195a33a460f85c317072cec53c8b772676216c5c188e32aa917362e68cad9906366465699a08b9b33a42e68d051906170c2e285c906c205c40b2817b1a4257c469b8ce700e223ec0668d69014e1fd440f8b77170e2cec97787051aae4b0ca4545cd99d2320c6cc866d0b86196c2e285c905d635a40ef91d5040247c46ab8dd114f22ddc5c38b3b0b9a4b0a674cc8305ee3662656c037007252c255dccfd1a2617b46844967ab4e34ba13dc5c51906154c6cc42778b8a172413681e304ee0d7c6b581cb1906154c6cd42778cda1bdc13b827b06664dac4b381cb0b8a170c64a86f719064ef45bf8abb18d70bdc5b0c1b11aa5259e37b866d04f60ccc13b82a90b8a172413681e31906170c6b282f706724ef453c8b7f16ee2e1c10986a704fe66dc41d427b8b8a172413681e304f635ac1928d6884f709b42e289672dbd09de1368c830b8a09ec4b3827719320d9469c8d812ade09d467442778b8a072c1368c830cda1bdc19a836504ee35ec2a9c2f716fd09de37b866d066a17142e181cb192a320c37686f50dca09dc13a826f05562aec60f8ca716fe1d9c17b8d1d19c606046d386d90aa631aa13dc5c50b9209b40f18d6b1ac60d946b483250b8a172413681e31a3632b46418d650dda1bd437b85c30dca0bdc1b78d2f02d205b466f8d750db209c413d8b19183e2ddc5c38b610aa7154c45a54b19a0a0bac6b44c83990649c6031830a9907320c60f99c50b86171c1d885850616016c02f8209067205446529271249a130405e94b12bda2c646c04df3b3a637caa49d9d11a7d320ece299d707ee672cac586ed0dee1bcc2e286e50f863854a4985432702320acebd58b0f8638549b89492a93b52741f583e91bf95276a4e8e0ab3ab0f7c1ee8e0aab53170c2e395a8b3a7380c2f68d70b3a334bc2f68d489bf705e41534c839c2a35e46fd85ed1905673e3ab8310b39717142e4958093bb379c2e78d5a930f3264baa4967930e27740e58966b38b5714ce599c4b39b0824bb759cb8f86162437a86e509e667263ab830cb38f38546f885cf1ac16716ac585c31c2a37c46b085cf18f53266096924c957f326455f8b82b34319b437b99a0b38705a40ca4ae98cda1bdc2e485c715ba259c1a08ae9248a0cd2ce0c8370485620ea2d98832a6d66fe1ff99bd8416660aa49c5c30b8a524a0dfc5c30b9206facddcd5d197210bc6ac59b9998e10c46f459b78fa24d4a31dc5c30b8a083431d59b5998636e42178dc08c770fe431d5315a62a323acd9ccd31a265cbc69559b1996e34c411d8d2cadc31c6cb7059af8cda196c0a88264b35b07f492d59ab9af6354c11d8cbeb35335942f68d9eb34f150c1e859a588920ec2cd1c5c50b8e146c1e84d4f9a9e173c6b659a1adbe0ccaaded5bd1a595dee0a3813726f9327ebbd8c9eb33f357c11d8cd2a62b4c546334c778cd6196c63b599d840e5974ccdc3ff08b55dce2e485c72ee536460be960e9873) (ReplayFast.packedGroup 6 0x1a0601a863b8b86196c2e383ed015f0ec4c57924c812702c404980af0c7600d4bb980350292051c6ba80e10dda198c33685c90b8e0654ce1816302d6008c3dc935f0d02373247dcd271a561cec68e48959c1634ac6d68d128c77052c04945cd8b8a2dbc5c088fb0c322de2057c5cd012602bc09b81472ef635ec69e45cd81261734acd977a8b9b02c404988950126038467a80b107f236042e185c7076218ec30586ed0dea19b432d85c519fa379c26086390c6a121410082070ea614941328d9d080a2a8c54d99ab19b631645d682b90b99336e2e18c410e0a661cbe64aa382921612049ccf5015e02c40498cda8c771d5431d40938b86171c04983f9076200d4335865b0b9213b4551943b08ad2a8e2e385c3012613a46a183f90762108c2e28cfd1bce47646c08cb70c7234fc6998d311bd6079401983dd0222352a049c0351a720fd40728aa32e2e13a46a185c51bce2a8c6b594931bda34b46a486ed0b861b9469987610e76024c64881b116f52a8e67e8cb71a620354336865b1bda0994cd88d490b8a379c69f83df0066170c2e383f50762108cad48d4501ca34b40f9866b0dea13a46ba8d430126345c2b58d3300d6468c04791e702161fac697949319f2209c0cc81cf154609b42a6938d1a8d34e66f680350cda196c2e285c909d2350c6f791a71a72493403b99b104ca2adcac085c30cb6171ca4983ed09da62bc1d84def806a171c2e48d411bde035c6f84def9bda35ac07180350b92171c6f78df1a87632da6f7cd2f006213a46a18d491a820fa469681f3004e37bc94c88a925c65a646994def89d2350c0888d33041201941f69493075217142768d450862302a69ccd331a921bb437285311a7137b6ae28d331a921bb437284e91a72350a6a5c0d52345024e2e185c707ea0ec42118cfd196e350c6ba8d1700d6024c3f588a72d3133d60578cf51a9537ae2e185c9046e62b4cd84de9a6be493267ac0b109d233d26f3c481240533d60588de71bd253fc67a4de98b861b9437685c50ebe18d244ac3f911292e062e28b8116dd225633585c30cb6171c44a83b09bcf4dc42b28e14912b161c44a4d9d82c6041269ec5c5006a00e46768cf319be17b44e04895828e115a057c0b1015e225405880a51b3a34f26dcce0308ca37e26d6c0f5262d3676058845d07ea35b607784c0912b171422e92031a7e11946a085c30b8e0fd41d8842319fa32dcb5587eb114e33f465b80cb004a0fd42e185c909d2350c1ee889519f213fcb82810b03ca14f40e087391a5a660c0f98d48912b029401b95e926f902be05280af112a34fc01d8ca51a6d225605885c30b8e22541fa8cfd0762108c6b694d1199135b667e80ef014a35b46bdc03b26f935b601d8a199432065244ac0b1014a34f2057c0a5016222546bd80af1a7928a60b28100815f02bc2e185c707ea35b41d840af99fa02bc65e81371451056e0ad92d09453033c67e8cb5145232cca5187f510023672514c0a514511fe641587f8815f33f40528db9196a01c4057804b1b5a02a2057ccfd2b52333c07780af04da66b465d827d198a666465a80711966376c668816d2595376e2a6850329a936e667e95a907661bb4331866b0dea4b44b5d815b02c2057c24f8cd10f721a02057ccfd014a32d403880af1b5b1fd44008d9d145232ca6cec0f5048a13a46664d818b86171496e4d7b8b86171c6a083f519fa0ec465b8d6d8846534244ac0b1112a35b42768d449adb02c405284a11a7b051c0a58d3c9a47077c9984895814a12841ed80b10ade225469181471a7b19ac2e1865b0b8e115c1d8805d2ef5348e68b813d01a232dc03484312ff934263d485b6912b029444a85c70b86108c1d8805d194a5dec69b489587b6034425888952606528a683ce1531e2381a67ec5c30b8e0fd4cd24ceb86a209da340c2770dda1bd42e292030a5e1a02202c405198f331c27d84fd1a11331e6fa85031a192fe6a6b808c95d305f408040b1816233f2505c6ed0dea00dc01d852a81632ba401c8d6d00b6017450580b12b56379c2e289c10a8617b4cc18dee95d32ba45fc8d3c95d3282c05885171a0e13d46c08d2315d2331c674c0d32cdd2ba650580b10a2e341c08384f51af649346c08d2301ea03f440187f718ee1504ad58de700ee33acb1c94b52bb237a22b2c5650f81282e67e8d7b141636049584a0b816256ac6f38ae91ada171450589c10bda566c6f74a0b8162282c2da95ab1bce2ba46b681051a0e1714674972d1bde17b45dc8df105da1ea46ed4d5998be302c2b88c8099d3282c05885b51b3a33a450581051a0e2ba46b682eb0212493405885b30b6a56ac6f386ed0cc619ac2e185c90f6636b40e08d592bba06646dc95a30a8e37a424c83ff00ee37bc66380d72c1936e62a2875300ca37bc064960c9b5b1bb433187b3016256ac6f38ae91ada171403185470ea637bc6c1c5ed17712ba650580b10dda198c33685c50b921b9401c8ae90b6a16cc67e81df339609ec0f18b8300c6151c3ae924d0f5202f41514cfd9af62d8637a86e509e52ba66bd9772941702c4335866d141600dcb09817d249a36b40444a0b9a0e282c5b08d22941702c46ba812102f249346758ddb00722ba46b68a0b05da25625b0cb6117f305246dc4b619b5a34f466380d316c2582467e8d9d05d62fe46b64cfd99fa4b8c6c14b61ae5e))))) (q (q (q (ReplayFast.packedGroup 6 0x3446588d75196a03d44c38cd108c62ba24c3c0d1196223760268cb701925a0a1b3c04d196e024c1be8cb30096013c1b38cb1019e32f46288cd3026e32d407a80fd100622041de85ed16f50d9e0268cb701260df46598d75196a03d4574845d0296024c1c5866b0dea196c37284592c9213ca13dc0350dda1bd40b5814b09825dcc1fd852b0b65013602780c90126034c0668987009a575c6588c511ad6334c65d8c5919920df42f6827b196635d465a80f506ce0ef424e95ba86cf3164664850309fe33446668485331d09ee069804d019a32c401a95ef009a034c661827b009a034c4c380cd196235ac65d95d718a2334c62c8cc90bda024c2e185c526d632e42e7836702f629421b3c6ed0cc619b437b85c30b8a331419a8bef14a205f405c87b919d62c42026c04d17020d9a026c987170603345c089d1144233b4049898718a233cc2e485c3291233742e7804f009a337c2f68c85197e188c46e881d339a08dcb814cbf8e720c32642ccf119e61bb42e185c50dca1d846718c578e7632424e8c0cd170228846768093130e314467985c90b86522466e85cf019217141fd8c5719b22e0c66f85ed13a25c5c67182eb1785315e1fd8093019a2e045108ced06fa261c6288cf30b92170ca448cdd0b9e013c06480372e2e019467181fd19be17b40e88879073107460cc804f009a20ac41088bd03a2580c17c862295d3012c0278ae89443024c4c38c51019a2e0467985c90b86522466e85cf01920fbc62b847d29e600ec049838b0dea1b9451099a309e528860c785c319b25c5c6718b8319be0bac5109589030931662408c5693bb024c1c589dd0bda353a62bc5c50b8e5b42628c3fd1b012ba657480fc974f0df41dc4829905203ea574c80311020ee24c3c98715d22e0601a8077249902c62e28634812702c4274809296f72e0c65d4b6f87b64a62551c3df2531260e2e185c92ba2522499848fb81c6341244ad6b30fb51a0607196f88c7712642d94093816213b40494365841a4a8213dc037249902be1f384b125ca14e2049c0b10b86171405783f9012633f447d8638812702bc2e380b10b8656c41fc83b1012619ac32d8457112a3604574863b1b123544087827b06ca079c6b1436587f236046c485c504f6260c6b195b719fe00c48e783651b0918ee05780b107f2196c2e185c7076219ac22b8983016202bc1fc85c30b8e0ec4ad8865b0cd6115c5b7863b01263604574889508461714adb8681239e2a8c5bd836f1b452dee2e291d91c192dbe2e185c503ca18e2551d5b90fd208ec67d83651ab51fa63f480949417204c0c8463b812602bc05883f90cb6170c2e383b10cd6115c6c08ae92b6222542e28ccd197a32e408781ef0c7656dc65991cf005e33241b2c3dd06c918ee01b863b194a330a31dc09301620fe46c08cbd01ca4a84106836f197d02be05880af19fa18ec4c1c5c70b9200dc01195e90202040c9be80bb02fa5b4a31dc0b1015e0fd42e185c7076233f433685c90c7602944c181c326b23294a5d4983812603342e280b107ea56dc8e78a0b0d0256e467e88951546334c6668cb3199232e427f81f313052a8e0588cfd112a024c06685c30b8e0fd41d884230b8a1724b5587eb0fbe0794691463b8b8a02c405783f52b6e473c67e80930b8617245518d75027e18ecaef81c29547024c0588cfd07ea1714adb91cf14162dbc2e18aa30c764d649be4aa38126034c01285c501620fd4adb91cf2b7200d4072806503ca2a8a5b7ccb1199a32cc6648d7509fe36b465a4ae981b2034c65e4aa38d025a3a505d9d51bea0fac6fc4681821e041c686463b912a56e46798cf119ba32c466c8ced07d6043c0f980d306cb13fc4c140af816219ac2e1865b0b8e0d94057805d308e0ec21b2c0af0b8a00dc01c803b1382282ca4d8abb136213fc6de40af86ca02bc0584583806600c46b740afa4e202ba1b2c0b111f61a0437686e50ec218ec1b295b50b0523ee031805b015d1a062e185c9038118ee049836711f65274058868119e6338c66e81f9004e5a3c019802b0c7633b2340c09306ce23eca4e802d0d022a8c5748d271a5634640fc8027253222a4b4c4ae9a93a024c47d83670d022a8c016813f027a374444a81f9253222a4b4c8dc4954700b46d08da51b5234746a981f3027a009c3ed8cbf25ee5aba47dc10f021a368a44ac027004a32e2340c02d012602c42e285cd032209b440888172606528c22e92030d024a640138d5d2c72356a340c1e524b64cc22e6c7f12bed0d9e06d95e686cb35d40588035015e018c3409773012617142e485c70752008c55181df00ee172403185c303820d9c1b299b3333e36321b2c6ed0dea14ac37287610b860d9447d8c5718a2183c5d343658dda1b943b086f50a5617342028ae903021ea468480bd06c90d9e37b8063112a101459488fb15d2521c14681810f524ef41b34b299c1657cc6fc4ae98dda1b943b08a5505fe2ba252acd6514aa366a574c5c515d20bdc5bd4ae9a9362aec27f82e91bb923ee66386ed0dca1d842e185c511f62e645e48b29178e2ecccd48709272232145c248fb91f62ba439d8d9f09fe3402574cdfd2f86343244ac6ed0dea14ac3728761293a2ba444a45cd8b9a315c62882f933512ba62e185c50f8231043078c42954702c43408ae90dda1bd42928102815f170c32d85c7015d) (ReplayFast.packedGroup 6 0x19643d949dfa2b209f484a49d98e0e627a4e9c34d2e75270ea9b81b1239246aa4d9c7130f1926b6181911c9343086c60e498f8d425ed24c3c709289d25fe0e58a4a919f19dc1a586ab254e48fc93148c78862431a32bc2d3298110a61a8897e884f1a142dd81b1118e46942139441124220d421488e4884f109c21a99c10cad231e34288c7119e22ec4738837123e090c2159440885310a4121497f84362fca4b1c1cb3019254616886d8929b0d2415c91952ead25068ca879c92771284c6a48dd8d3a1b0a419d19310851e7e34e92508e871a74928923f2ead17662ec84588db316ec98346458cf21dfa2abc6850aad17fe21796aa8be73f0481385cf202d176e34a82648bb3103c260452f817e5bccaac449180d2032c5fc990887874f0c3a14283879e14ba12fc83328b502de11182cc810300e401a86710cce0a9a020c031005a3dbc7988eb5010202dc0208e2f07860a0c34691f704be3c9c7bd85d91e7a08ec4a8894d0922173c7ba84471ed11766071983e850700b475a8f6f05063dd4202c0e50db10a0e1418f7b0922270a141c2830786010471780b7010200b475a80311e6208042ec85db1ed23c9c21789410476521479e42838786010471780311e623dbc8fb825f1e4e3dec24889d31342173c14198db1ed10f0e0208e2f010200c47988f6f0d2a1a3c12f8f7b07860fbc1418f75092226821e1c0810d1e1a540168eb51ede636c7b483c31eea039420243c39ede00c479880810d1e097c7bd8695008238bc248842f1341097e10083f329a501067ad8f6f005a3ad405b95d309023dd422e8081007a010412f839b029a108c40c8f1e85070fbc1f68f75085e3da205bc02d1d6a00c479882971ec60a2c79e83692cce3d2a059c3ed31b502060168eb500623cc47b78d111a1e02040728f7505060a4c14c80b3016e19ccb088f7b092224ea141c02d1d6a02040728f7501be38bc0718f3d00be00c47988f6f03b60784a9981a30bf63c9c1328f7b047612444a84081805a3ad40188f311ede344468783c30102122c0d1828303b5124646e86bf1e790a0e7b780311e6217cc2fd8f7b1a2200b475a83c301020f2c2ff8d0f09160844248864509023dd40fe8f3d0d7e258c4d9897f0e560a0c4ef926d2c42263c19f92e8850700b401883530d560a0c904879e8be73dbc0188f31078634440168eb50102343cc79848a8103031400f801d0102020c2fe8a09079d0f0e0168eb500623cc47b78d111a1e0a4c14582992dfa122c79e8673018658447bd89871ede0e14200802b135a28641e1918b03b2008a1e1c02d006200cc1e1981113b2277c35285f2943300ac9b981d700c9261e0168eb51ede1afc7ba83ef090213024b3c28b059523760188f31005a3ad43d8c28b03fa641a36cc3ef080b120425e4367804a00b4ae5427b81a25a9a13bc4dd09d61bea0dfc04d037e051c0a88d36837f0134049838b0dea1b941b380d50db206fcc988d30837f09dc36c88dd1616013406480930716170c2e28c51037e2e0c13d8cf91a863524a498d3f09fe3134ae295bc84f7314413d9371254909ee0ca82090dda198c33699cd0596307caf098130f8506fe13b8c510db2237458583670196013406486ed0b8a1b943b08b830f6210140df8d0d1a26340455d827a880b1bb43728761080a34ca0dfcb830dda3144372876111ba2c2c32d81bf12ce56d43e3814902961e4a4b3c5c30b8a2f1c5e48bab13ba2ca2202c5c51a863524a49827b8e762f220dfc1bf183e2e0c3768c510dca1d8446e8b0b0b8a1f1cada8bc91756526c27f840519da121413d47b197061bb462886e50ec22374585896714321ec40df8c1f0f8e34541758d788f631bb437287610b8617143d88d0d1a262aec5888c568f631bb43728761130e1ec250ccb8319c62fec52a498781260e2c2e182eb1ade35dc6a784ff0e76313a46ec6ed0dea237429547b19b460bac6b942778db20d9c06a80cb01ae01340648d4119de361c6b58d711bfa342c37686630dea19b437b99c3032a37840b5815d05da380429487b9066a13f45c5834504ed1b661b380d50196035c064898719de361c01a87b107e25c5c37686f70dca1ec437985c507e24e0427a836701ae261c36c80d51b0e032c6778d6b1ae2342c6d082eb01ae01346a080cb19de012c06486ed032a05a40ae80ff1bc260ac69287ff04ee03d4035880b068a04623d8c6d906ce032c06b898719de01346a080d51b0e198c335849502d64b2a36cc98706ce035c06a8d87019633bc6b58d71006a01346a08d0b01921bb433186f50dee17143728b6100c60ffc1f88e031be62decce18195143237840b586d905da673c700852f0f624c3c5d84b7b86ce035c06a8d87019633bc6b58d711a16024c1c5866b0cb611542e185c51b420bac5e18b970b9e4bbccdd4b619ad635c401a8d0b0126170c2e285c7079e5c5c0328da10406082c1758d5d1c0637cc2e78bc2930f03244c34b1181260e2c2e78d4f2b2e0bac67d498781260e2c335865b130d2886049838b16c1274627e8dac91bb0fbcadb436786ce332401d8cb3009a32dc025809307161bd42e285c70dca052c09b8ccf196a13ccad583f1249a33441e880670a9a62ea1b3ccb30192024c1c5866b0cb60d9c28184ff19a2333446e8cb101a2332c4c3c3fb09ca1164261436781260df465983671996)) (q (ReplayFast.packedGroup 6 0xb43ef87f52945521601a839b00ee1044a3cc3890045141e263850731f94eb69d680fa887319ec47188890872639c360547381de649aa2dc2230b861a3c33952df806a4b7aa2ac19f0379513e1f38daca8871ba437c84f2a88319ac33184988bbf177cb78963ea87700bcb6780a900021f3aa16c0eb07ea539aa12c3fd09814f5e2ef8df727ad50360728035324d221644287eea81703c4c4b53f585165bfa9e4c767285933ee169870719f537f61a18dfca787530c35f8dcca5b71accbc54509a5b60dcc083810f0a114ef635c990ea723348c42d538d803a0b620efc1a503bd4e0650a8a2713e2620c5225373a70248f41e853718cb61e2a983c8b12886018c2615215a60e2a822bec57d242a197cb344fb38e4a1c843918ba89f033ecc75d8f0f1f020bacb4652fba5f6293a9afc5df2a894d063068c0aa65700e41008064a64f1b1491f9238a62706840e1530f85a6270a579c6a10d3e1a6c57953078b222a6a97ecb590b222d4297dd87f14794bb658484a515e14ba62528a94a5cb1cc4c8852e197e22f1e5e38bd2a5933e647d686bf1f614a9e825823b1d05496e05f897693f3198432c89f89cb300a401380251cb10bbe39282eea49f1834c415011a61e4bea802d0110b9e401291ec02105b148b62e783e529294846383973ea413182cbf551f799fe24a28f8c1a70ce547662d394eaa3830b4c18c51b18eee1f1a8d5c6fb09e60e2c04951a7a84a55aa8ccc72d329d1cf68cc940b28e5097e169825e89ef1c7491588cb28aa17bc27b873ca31b43bc89182e720f1462e17c871f0e81239e35088e6884b1a7410b82b9068a586441794c511e610928aec72d259a664c3ae50af87c60e627bdc72317493dd61a29237236251ca7b7c5430f813da60bf81009ec7088cc6e4f5b841208141304f4b82160f74b454f3d821e5b92798c67b11c6109447248e98b7a0edc4744f2781ea046a414c5c30e1a1bea008c68f2e0100360f480110fea029c005800d10513c7e28b967e9d6b03d427e80fc9d4311a40564e6f81961fc469e4b2987f62ca236ec72f0c5a4d5a18dc6dd063520be10b869d057220bcbaf4c0f8686303a717c21b0d420ac433c97b310b62484c7286d132fd385607f91c12cc9383603e80a29c1743843c490b89c0f08a404c812126bd37f61ba932b11fd21261fe84c28bf317e48ea46d38e1206c442482df26820db4c2f8842863b1b4c10d87670cf21a84158877f12422464491920b11c623948e4886b2d9609fcc0b981f063a0dd41b880d108c207b4bea4df5855a5e326f9c76b31d937c605097a927f937be01a80df2cd937b60128027057208f26f5c3f50979379e102830a8efb0d1491b8929235e1f443be86d1231937861a197ae9bbb1cb4b714dcd8ac2493c9244dbdb18a5bda6c3c3531b0d090e10b82d3004a009c617834510b6216441a884704860b8c36597189b47483cc7e4da181aa07a49898d1a9b3f07840f1806300420f3a447c727076e1a942c7840d098e223c23748c79b3e231c86b842f2191231e21a88c69b3f39bc736842d1cd1361e0e58d869b3b42c485784651db5366e745823b20a136363b8986e9b13048c1ac98a09b0f292c92798249b0b0a94b144d81908265fa6bdc6b70d5e07723c6d5f50f1935e61fd92c89ae7042407d428186860a025b7c03316dd109e3b384269ae3034cb984bbd8b1e2ef26b7c767310922d63b388b486431c8c1904d638df2557a6aec02725d9354e380955285e31c7c1784d518d065d02658c5ab196131362528c4c9a9f1dd4a06427b805a09ea6a5c7072681350e333997c9a8304b4c274d3f8dfe6512557c34d155d32e60728cb8974f0f645d34bc988362f2226bc0cd2bed04c61ac8130878b135c1e24af78d3a2bda69ec0cb32110106017804092171c0c4854d398cce6272695c76b25f9349e381952e9a4b1a6c9164d238ed65f9a68ec7033045346633e954a9a2f1c0caa14d158e025d2a688c3492e99343e014964690af1c9442b4d0d87fe082c97a4d0b8fe258f255dc42f00121fac0478007001e2aea5b7c0db16dd34162178c5899ff1f448d782d31a76192418c4cfda36a06ac1714cfb8e465c72099c133256133d609f918e99e31c2c91e4cef8e161e4a675c6590cbe1262671c10f021a1d0266fce2908623d9266ec0590329336e087819099b303942604ccd8a0659ba061c0e3278a030c2079614912b009444a45cd819a1732664ce7f1d4e1cec75048818fee2204054800f0771331e1be83d90731331601280d70fb932fe1f0802901b604343ed4cbd86fa598265dc02501961f3a65cc481018532de2678731264d32ce030805f0c79235638e869f076e18442f788d508dd32c635c873707961824c5e98ee990b0feca7a4c5981a659e262bc3e107d2457214bd90b052e472a627c69f11c6224425293f4989b100c34f846e919b1cc4387955a84bf1c2410b825f119a0da4c41498785a20be44c34c1d983a404c1b48ff2983b0dbcc81439381ca0e4a5fdca4f143e0d3c5134bf9804e51e25f9c10b01f92f2611780bd01112f1e2528bd8972f1c2c305860d0eb61cbc5f74b8b84c2099c0cf81c096f704f40a38f8296c30194b8b820b0eb92ca607880872e2e1d72588c149027e060a585c03700c92aee014842f07c24f4252ac6590cd209a250cd9411c89277e4ef8f0a9413) (q (ReplayFast.packedGroup 6 0xf8406d8bf9885a0024a864b7b821a4c6c0f280e316f509ee18487711f965c2c250827b08a638b4028861d035e2fe47a2461da08607cc88b41af885a2cfc604861d035e4112028c05500a2036c0f881f920c2415c72e9657141538b625084532e1638b47188f4d1c4e3d14726cf231c9a3d22718ce5901b61284017810717f20f8455d80571cae39ec73e887b0b9e5f041ce4bf9820e00bc06d9107207e0fa45fc94f89c5b3964250845301b65c2c0868eb91f0e388e1f08abb1c62388c71685cf1f4310b46044f879d6238a47b58f67005a3e8275cc10d01b600bc75e802f01b63ae409f97ed07d244b275cd82f1d263ae417b8a149d27459c7c38e929d7300bc08680db2c123ea475c8e371f43550c3f596ae9cc339848438f8787d25a7213dc3090ee23f2c09e80e92e9660bc7df827b03ca260c91080650df632a4768c01905b109eeba5970b04f63e847688f23207e00b40838f869f433e847a68f450b9e29127d0c02f020e43b47c3c0db1d5f5a9ca7c427b821a5d2c07480db1f0e3abc7a9827b29f13e1e0868b7b9f7e036c0178b7b1d7b5a9c40b8e3d821a32b25bdc0db20ee3e84175960886131dc47e5970b09420c240718fc51f7e2dec2298e3d1fda39047f88fb71fd239362188ebc9c7b5c2c71e830182120c04b894e3d9cb2128422991ed2e16393480c8e3d1c422aec78b4e4d9c763ef406b8aba9c7b00bc250845323da406472687dd00ae1f7c415887b0fd638f47fb813f1f0d38f655d842d1c7a0e74728860d29b13e1e723967b1f0d406606b84af1ca2391c75ec5cf18112dee0a88fe51e2604247898fb9094247b45bd90011f8e3ffc7fb80f505d6173c216950310e20e72184c7711f963af47c08309200b07c40fc8fc29f974bbc10198792d090c267dd970b1f02214c18083089f7700bcb8e4f81894247b47f68e411fe25d447db8fe908621fac2e793d290a739642508e1d23da015c3ef887b0fd65d3472688531f022aec71d4e4d9c9a2aec80c4f81aeea214e72396af1d8d0c2672c84a11c3a47b43b897131f0200bc0848fcb0fba1f7c0fe8853117a1facad983092e9a1bec17481df034a17ac8ff8623200a3eea7c0c4a108a63fb47208ff11f6e3e047f44fcb82121f7442997692d7a2aec7e557138942114c78e8e211e423c3c78b8f818862173c5a04ebd827a03a4b89974b1f8a3efcbd68f131fca3af425091ed02123b0c0688f81004e015c8008fff1fee21ecbbac5cf085a0e727dfc03903fa01927c0cf811d76117423283d31f7d5da67108e412d7a38f2ba8cfed1c825abc760574da0563b34b578e509f8b07948eb8fc4ae97094c1629901067a1adc0fe822d06ae0a9aba0d3d30fd538d6b3294a31c6905ce0b9852a99ef58f48a44cd799ae124467b572f885e5a0455d87eb0c3a4f4ab8ec02d1d51332666487c0ae0344541b59154adff0f9c4e856fd80fe05d409a563dad061f027e8c0692c7909ae1f0826a9f8b3f147e856f182122aea648c6210c3a1854648531b806a4c6ab72c0c91c3a00d40324d059f3239cc68290cea1b7436c1f290c6997f07e465f41cd8332073255fc9f1149a289c5228abf143d5b7e97d90e6ada75784c0956d18f861f1c396982aad7b0bac18456b39dca53447395699895e12ac600568dad1a034c06d8e6cad1b38fc06b8fdaad17499c8e546c98d923afc0658e3e9c3b3874b4580d701a2385ab45ce4b01963b2270ec0d301b6033470e50bda13e0dac85e45738a9a15ca860d0a706d64302737c1071cdd52be2819624a94b00d4a5754a1a94a528476f56838c225da2364c0d3019a3862363c34530c1190636486410d8d2a1633c86ff150959868548fe306d6430a530c2b9056229822ecc5d90985592632e866f08ad4c7e9a98705263d297e15c82b114bd591e9748a8aac670aa49bc561386be3072b08d11506de40a2b01c2b912954e0e117938305414bb69768aecabeb033c76455f38c7a654c03255ef889258faaf6c7530f8d57a634b8e0cabcf00ec1f68064abbb05dcc9555db81b2037481355d984760252759c02d1d65575e06780d51c2d574613c8490ab97604c06255c385722aa2aded90b0f8d24fe15c82b1127d56de2e7823b15512a8e0198aa2ab6b26fc30689c0a9130394a4454efa5ee53baad8c2b9234556a61fd95a781d6130aacbc7610a86040aac8c7c70f8a5af496c54b381ea52caac4c5890f8d33860708ce0ab031a3cab7c70d0bc155ae97e8b6caabf0fc428d8546aab700a49e851699d4645a47d7806b06fa09aaaacc65b0cd61152aaac4f5020541ce23296390ff62e9a834c2512f393af6018802d1d79418e834906303ee07a48395063a0d2418c0f690a6a0d307ac0fc81f520d13f160f681f91f893f467e881eb1fe1554e4fd80a2aa9719cc2b1992eaa8707e4bfc4eaf82a23aba0b9c1730a4954be0b09431a862008aa7fca1b06a627f2a75c3a700450f0e37f83030786586a006c27500192abe5cf8aaf05ee2d22557cc2b17b22bc45578b9ea90305a4a405163a2c653ac751842d1d2d53ae217843122d1458e8b18e9f086a45f2a73cee508ca4352a69d97908d2118c77f4e999c3e119474c54c18f761c2ca5cc58902921e3aa58c3e11575366e6cd90baa93b1db410d86a12ea2605a473c21b11cd526e2c996bea9170e9c2f3548987ea130aa43c3d90052) (ReplayFast.packedGroup 6 0x389479d8f3727be3aaa65dc02f197600a43e787db260638d477096571c3132ee0178e691f2a3b74a51930319753abe71f8fd91e223f847ee8fbb1d7e009408483e51d71360e4638e8d021a360c74e8e3d027e42b4014800927a21fac007808f1ccd3a766c1802f000e389479c8f3f2e5e3cda6c1cd8321b538f608688c71d2600a400493d1102a1fac0078e3d011e39b2749ce69112a3e52746ce3f1fb23c448f696f11fb5398e0f98e629cf71faca844e639c7240d272dce5b219a0f648694e5b87ca0f7c8624e2b8192130cb4648219c7238aa13dc1cd0e8a1d5c2a287530e1e1dc426e84e902a209ec84b882121de569c95780a121da2f0eaf882b90df62aa487993130b9e40f213dc70f0ea615143ab8745039a1374274815104f60dbc5e14e4da626070c5fcc5c90df52f0e38787530a8a1d5c3a281cd02a61374274815104f62f0c71c8bf90ee21c3c6bf90b10df6569c95780a126252fe66c18bf89c730794ac790629b070f841f490cc97f3043485680db17f242d25e1ce2b1b060b7481b8e2b021a1dc48568e391786108cad390b09c7303240df80cd0df642c476d84c309824b7c24080a1041e0694a424e2b83e207e481c4d8385ba036c08690ad206e2f0c21690b4978739740178f3484f747e47f287711faa09ec7fd80eb0986108c95780a101362f0c9ac9313249a1bea5e1d0011fee0af47dc83e50052173c789839d005e04249e748218d7e43ca309cfd30d7e3fc21c2c36f21610b76be390b884f71afcbe341cd8f761d143ab85450ea61c3c3b8827b039a184c1c28bc309ba13a427282dd02b243bc64280f1098217647df86b50faa196c33086950df60b14c16882085bb04fc60d80f11f7e0b7260dcf472226440c8208e79221e3e74017810707ca07cc069843511292f0e38785450e8a1d5c26e81511c9a43ba309c77109d213747e5438589ca073413d87bb0e8a15142a187530e1e1dc426e84e9070a184c64280f1098217647df86b50faa196c33086950df60b14c1682dd02b2208640d83571042513240dd38d02690b7607882dc8c273964b85810d0c263c9482d8e5b20aa417401780d307ca07e4b2b87da8c27114c3b8861303fa56cc98d86fb1036069401c813f305e2f0c19b82d897870b1419e8697250e4a248cb92670b65184e309881ba27607c40868f55005e44dc741912b01a62f0a309c1f108a6043409f8d83046e0cdc3098f731eca3ddc7158f2f07ca10d406980312345184e11b97ad021a184c7d58e9d211e03d4af182eb25e203ea309c02f046e07c4086881b01a6184c0498dff178710d472e46138ee21bec069802f021a1dc41b58c1b0f520b640cb861317de39ec01782eb29f62f0ca158bca903704347488e391cc65c0c07a82eb2a06206a60dd373183539ee7c7908b296642326c1c10d058a0cf434b928728e20d5c37b928923de360c7bb8e2b1e5e3d847b680d303320b9cb064d8386d6454c60dc10d21023a348a682eb0332034cb0643858ea613a4b8584dd039a09ec3dd87450a8a150c387813d02a2393482580e91f7e306c7aa80e91f7e5eb489d8dc104ae09240748fbf0ee21bec73d922100b6028404c82370ee23abc3398e932a26008c1c28d829d5f1ad41e98d829d271dc42008eaf1d265b0cc17810d1b7e41e4513949d29f53abe3b880cd1dea3a4eae9848b1b0741e489882eb1b0539ee07482bf19523b440324c1baf5a03a43b882c50d6e32a47aa8dc122761becaf48423005e07c40868c1b2256397601385cf07ca568260dc04f019a3bd4146937305b2065c60d85cf073a21e44159079226254148914c1b86d6452a0e6c4e504f61eec3a287570a8a1d4c38787711cba13742748fcb183640140e64c1b9fd603c47df8fe505bb04fc60d41cd84f639742a281cd1e3603c47df8e931e25073627487710e1e1d4c3a284dd1f963964b8587bb0a8a00bc0848ebd2f5a3a4c0ac81cd1f8238ec7e18fbd190a03c426085d907ca117435a8695058a09b40558e7b1d7502ae65d93030155073616e8c8501e217642118695058a09b47fb90010b9e0f941ce8879105607347e34e938ee21c3c3a9874509ba13a47e5970b0f76151409f8eaf1d263f0275ec03903fa4c6c6bc96e51d92409480b91ed1c963ae63ef80690fd65932757d7ad05ba3a4e0788c1a85bb0b748134c1b990a13042ec86b50cc21a54162833d250e0d5c410c485054d0b76812901723da392c2298fcd0b9e10d41ce8b41182a306c43c82dd0d362084b6c97029cf723ecb7d990a9cc302cc1c0947e9cbb1d142a2870f09ba05447fd8e4d81d2321426080a10886026c22686b5058a640402d8cdfa49a2dee3b886fb2512645c339427b89ca09ea184c03300623cb213dc4a10f761d143ab85450a861d4c38787390ee213742748fcb2e160c2413d80e326363efc0f297ad16f6114c66f8e291c6e3d347268e269c6f036c01781071d5d38c640b8cac9c53128422991071cea44142188e23a682302266fc4a108a6036cb85810d1c62388c08680db09423d9c7958e291ed6337c7a9803107d2225409f8f0c9c63043406d970b005e3af425084531d2638c409f88fb06d6447a718c02f021a036c73082eb2c123ea47c68e3707d210c48d18c0903622cfa5bdd31b03ca04f40a88b7b1e86041c8768e3121e12dee98d81e5021a2dec7a98f591c63)))) (q (q (ReplayFast.packedGroup 6 0x391a03cc007061a01e273ac5850f8d39ae91e91da9cb71f0451e8a1504f6396a03cc079000e1f1c719c71302a2501270bc0630a8d01e6003807932da0e6a51bc0df00ee572ca6443859c2e426a03cc4e9000e38cc030806307fe0fec1f884970f8e63dc9d49901014601e4c178a3702a239041c24a378f8e4ea4c7b8e4102a23fea519d57f31b248021c2c38521dd283e4f58a33146e283c15c8e5b86065e5a724c2b132d127a64f48a2f1462283433e83c29c6704f400387c70b1263dc38995a71c6613a4c178e491cc6151c72d84f5099e62e40a892051c820e147758f9d2d463d1a731c63d0c6a081cc0e4e5b9c9260bc00387c70b1263dcad384dd02a2151c90286353172391a724c0071c9205442a38e578e6a5642724ce49000e1f1c27493a9305e63dc38995a71c661dc43d387a309ba054496c865f0936393e7208bc3870a440c5e1909e9c93001c3e384e9305e392432c815125b13926ad387c7275263dc0a892d90cbe126c723cffb1c832914c3887c11a3a27c2719c0071c6665b403d4e3f8d6a126c24b841707a101eec8082c52f3a07f435b807b054d38ce003996d1c652dbe06d8191102a205c3ef8b6f18ad0c2601783089c7711b48844e338f461e9c074962932025e74c66820b03fa007cbd683cf2c5a151a713c0d929413886a7e88b18d6e22c21ced6150589024604894a0852f1f04b1e8a1506063fc213dc2b913e1073690295ec815748143e34095acaa1bea048c0dd2be9001e38787530a8615143ab87450f76073413d84e9000e0a5c70c80ab0846161c048836f1c420e741f28e7d1e9a0ae404a92f7102635c21cec453255e108c3b88e271c663d3468082dd1e4613741ce86fa9c6700bc08395b09c4f00a47138e7d005e041c72e93d11a1e395c1bd8e3f1ced388695785870846441c73a8f451c420f7c30d8e3322013886083802f112a3e6c09f90ec8123114c9578423052e1dc40488fe91a6639047f884dd0df60b747db839da6260e3c34a805f0bb10b761f285cf2e825762048d2af08460a5c3b882dd073a40841f291f51e42394481584590d2a0ae41b497c701220cf4817832529663e2a1cece3b19f2388426e86fb073a21b43f580952bb208dc9898f0e873b3c841ce83950b9e0dec1be8f0f1e3238fe90096408013002473d8d309c7700a401781091a1e4f4400487db06f6003c3f58873011e0e747288e490b9e59049008e3a85bb108c78b901b05ba408430d8e33a3ea116434a95c285bb042401795b11c8d02ae38787530eae073427480071c32151413d829701560b7270cc1f703de07d471c904481571d5c3a980ab1c320f841f28e332c5203941b78e7d1c363bc2719c36f22253896b428021033a590270cce192c5203941b78e751dce386e15c82b1092132ee74a86bf1d2102ae65d80ab1c3658a425c80e508ba38941b78ead09ca4f7c7a44e2586de389a70dc36f1e9a1afc7a340ab805200bc0838e252c5212e4072845d1c3634c4055836f09ca3bb270dc107005e1f7c3fa836f056202b470d4e25820e00bc7128d3115760dbc272910e9c4b0dbc73c86bf1cf932ee65d8e251e8a3dac08686bf1eca58a425c80e508ba3ac401680aa9c4b00bc0838e192c5212e4072845d01560dbc7734e1986de440c70bc6bf220d32ee1b78e7485bb151413d84e9000e0a5c3a982dd197647b481083e5097210147288ecd08ba4f7c272902a99771d4c3ab827b09d2001c2a28297039a47e416e87450e1e1dc465d861319f23c8435f8f1b2c52017c0728ea900d2137427286fb1e3a10d4b2687eb10da0e742e585cf071e3c3a309d1f91c2e04243098feb09ca58a425c8fed01ca11749ef8ec09c2f00bc55d8d311c2e58a425c80e508ba02ac2728eca9c2f13948124d3180521f7c3f584352c9a003c9e84cbb85ba00a47208e511c421afc01781091c961f7cb1484b90fea039422e8e17294638cc09f8e4285bb391c80d86bf202e58a425c80e508ba3b1c03480a929de1fca055c069004a1f7c05587eb055a023214bc0c901b2037406780d51c2e391c7108e4b2c521304211845d090a120472794af1c91001e274827b039a1d143ab85450a861d4c38784dd09ca386495782971cc6114c95784230f761c3c3b888211a62001c72d91f508b21a5471283e51e7e32ec09f82dc997739c40ac8f9719760cf2712ce691e6e42b409f833d1f2a32ee18a806b01ea3164a658118800f1dc4698810d1c5600a40048d0f0fd6001c9e8800f1976023c09f8e66800f00bc003808f1c4932ee1bd800f011e39ac01d969519760f32715cf37005e3a4c09f90ac9a6338fc7ec8f111fc234c4017810907ca397437d91a31f6a08dc989429788a61dc406481bf0d9213042ec86fb25be11ec243848509021a54c109313041e069414b81e29c331394274827b039a1d5c2a287530e1e38ac70c8e639cca3f4c84d8f33214e428c012802f020e0f94b2b8e630fb538662a281cd04f638ac27284dd09d21d143ab87530e1e20846c184b92c52117402c80e51d5e043465d813f1c323af48564e19821a38647128f3b1e6e3aac0129657005a1f6a70cc10d005e42b401487cf0fb64c0c73396572cca3b8265dc6b508ba1eec3b8815926fa1bec70c8cbb1cb611f4c858323067a08dc75c8ebd87ca39c48708ebba7be3b8a75cce6921923e54a5990ca9c33) (q (ReplayFast.packedGroup 6 0x167e2cf8015000e1f54756813f0f8e5644c7b87351c2e07125c1c24f05891f562748015000e167ca7e85f327521f1a2f9c3ff252d17c69d483ff1cc5167e00a84eb09ba001c274832c87930cacb2a432d8f461dc4180996d1c990c063d187710b861bec0d087c731ee1a2cbac41afad0a0e3c5fc40ab83fe077a00ac007061a005203cc5f1079100561968007002a01e473a85f280f3005419687a50f421ea403c80070ee213ac26e84e909ca0564712830101560e140d787c725b2196c32f86610df60e243ea803502ee01fc01182d7034a167c14f82a527891f56c108c9104c21e843b88e2d178506be3ea81ae94f745bc1ec91608fab1ea43ea8853a1de0dac89147d588a610820d7c2a50a8e018c3ea40518c3a01440d78e288fab1f1cc7b82cc860301e419687a109d6137427484e5002a056453d80071c4a114c3d4901510a602ac1c2982118a638ac3ea85a90a8e0174180807f2bba1234abc94788157005427280070155214e80b90251c963fac78d88531fd607c47e04a7b8ee2032470e8a7b326e5be253dc0c9037e387437d803502ee01fcb0095dd05ae4dbca3c461380663aca2f9cd850b5212e2210c5ad09ea28b425296c8852f4ba453d41ad8b664dbcb344015865a1ea400387c70e261e1c27485e9002a0e140d695a30b5a144cc108a51052e0f46860836d06de43f21c2c3ff1c4a47420d6c079002a0cb400387c70f0e13a42c484530c2617c438985e9027e3894c108c91035a306c1b78d82835b1f1c389982119222aec2f8858918ae0f441b78384802b0cb400387c70f0e1c4c03c87a10f4a0ce427485e90b1263dc26e813f0e7a15042d484212e1e06b400a4421a00e5dba0d6c4531c4a17a4210863b183606b404981bf19062e0c6ff95b919964cc469841ad9c4a608416287a50f421ea40d6995f305e29441b591528843608416285e90f4a1e843d4963d0842657c0d68de306d636a2210d82f1c8106b63b886fb16f601ec9c686710842169cbb5401589d2162422998f71c4a608416287130bd2314c8f684dd027e00541808e2b006a12345e48cde802b114c72c90251c963f0478d90170be63e2480f8435005e2aa403580f506fa331c5a081ad002938aeb4c963d2036394479096f11fe132ee03d83b08b3f16b42cf813485bb10d416e432d800e0c341964c918c6a32421e8cabb0be232ec72b43838716024c1c193ea818f041c0868f428107038c98d82bf0182031c00f808307a264f2648ce19192220848534abb9c7a18ea1c2c38507c22aec73e86bf118e3a747158e5d1576395272bd09b15763992410ce19104138f6083810d1e661afc7a64cbb8be23a7471e4a69997639a2532c77106ae0b1419b81592bbe393a429c109001310d400443019f763e0418088528be30364b4643c9ad1a037406a8e4a865b001cac483c91d5a001c196813f1cae568a196ca6507923ab400394fd0c6a01e42988a6931ee3aa427484530c2604fc96c95910cb21984378832d1d5e0a7c0e3963d0f823a3434d85f115522edcbd38bec9d1b2aac15c90c08c2747b474a8e8d0d7e405c7258f1b01aa184a758c01f02693ab600395892cb6061c0038a6931ee396c754c2c50d6e1ee439a873d854a4af42a343c994ca01e400387710f4629a438998f70b123aa439e83ff0c7e18d48e8805f041608042e293e5099e62e41e491db09823ab427486371036604c7574ead8ee201e43d18ea90b121e9c0ac98bf09d21e1c2298ead1d6260bc9c680c49d634ebc0ac4ead8ee24e0c16c842123e13aa62c4871306724b640ac865b09ba393e19586fa8e7b29a42c498f70e261e8c19f8a6500f2001c3b8853109ba13a431b8eab1c9e044c09f858525b2196c37d8ea9190a58a425c80e508ba206cc09873d2c7a4384738d0cd1d7639c2754c7a309ba29a43898e4f02263aac03c84e90b1263dc19f80070a623aa4c0982c50e7a3ab2754c7710f46137453487131c9e04fc96c865b0df618dc40d4e4f89d229a42c498f70f46299403c800702b21e1c7278ea9305e604c75780e51d253abec188ead88a6231c59f8bd330b21f02746d1f92d1a3a347e94eabaf5a564c8ed4ea994d216240038a6531ee393c31b8e5a9d2b47b47f0901b1ca23c84aed86129c9f0cfc16291c51c9d3a4e1fd85d89d23125c1f88e3e94d3001c3e343c38cf20f0a532c715000e13a452bd97b0bd1294eae387c08e7b0ae41588a5914ca29a452e871b0e79294652b8a530c222942712c3f12709315e1ed8c568c3b18740f881f920c117862f085e71c4a33aa73dce7b21f23d8417590809cf739ec7a382e71e5d39ee17482ed20dd39de5168e77147939e6af285af2ba5295e30c8a569cef15c45264e4f8f8228545138a1f13e262945224e4780f60f3a719c66132c5314e31a900519223fc231dc107021a3d1a03dc5c7267d01e609e800700f21f1cc7b84e900f6314c95294990626151c9d485ad0b52401c0a885851c8209ec858407b800e1f1cc7b8e330c76001c03c87c709d260bc0a885852b521f1c2c492d90cbe13742b587a931ee161403d92050e261e843b88e470a8216a428991d11c9d391e2a385b307e233aa31dc0070f8e63dc31d8e339c660e6a31dc00700f21f1cc1781510b0a56a43e3858925b2197c26e856b0f4a391c2a083f10c75391e3e398f70b1248142c285470b52) (ReplayFast.packedGroup 6 0x97417386bf20f5109e21386bf1eba3bdc7d28c9921e5109e7338edb2d3642d2182c19501de039c070805900be4b2c3b8879509ba04dcbbd86fb27da077c1828ca9253a16cc16e845325da0ac42cc4305832a017c9f680ef01ce038496582d9034e0e1c18282dc870f1adc1504305832a03bc965835d09b5078e00380112835075600382711c1600443b884eb09ba13a40a398d92bbe65b43a2819525961bec02f838f04c1005615c82b114b10046003877103260c140b087a90f421e942d785ad04e200442e293e132a65eb4c10854709825c7c7df81fb23de4f9c1e6870f2982075cb85838700f660540a483310422198460d95e9002a052c16e4015b0e24bb4350824d056223f2008c007060a16b413885af0f421ea40c98011002a15142608149084e07543b881e28b3f13a464141e382c2078c1978231066219842cf93ed2626016cbfd83a72a5d167e0a584e91bc5078e387814b09ba13a40a382dd1c9a595441441d5800e0c140b0816b0f521e842d785ad04e2004400a870f0292109c0c7877103aa55fc14e81e3065e08c419893ed26261984119805b29d64eaa0f1c1e309ba39320f1d2af194507560038c9b060a05840b587a90f421e942d682710022005438785450292109c0c987710b3e00e48eb81e319520a8c0ea822f24de01ec01141e383c617240d284dd0df51ee685593492b8517c6b488f348b3f0a74107971f127e4dec4bd44db829613a40a3845318ad109e00383050f521e9400880150a8a064c38787a102d63efc16282cd054e016c0ea86610cda19c4117926f16f509767a190eb05da41b2126c297176e2efc2138b94802b004400383050b5a09c43d4816b0f8e151c39e871307ee17c40a492d912ee360a008c007060a16b413885af0f4a1e843d481931936063cc7b98150f8e15141e980150292051c008409584ba093200ac16b28a6088c7df95e08023577c2a2870f0ee2004404a84c131ee0aa47df82cb040637c426d8e59002a167a008c70f2b1a00440dc82d9025d167e73d8b2315aa37f45c74305800e064c182870f0ea6150c2a287450b3e5884ab281690f7238ae26e8eaa9977197cbf047b98ee24dcc71f99712c51167e18287450a8a150c3a9870f0ee2167c357982124da0f341c3807a8b3f001c18285450b3e1d142a1870f1936382c65d81470f71166685a90b71f26166476d47b987a6064c2609813031e1ee40b4835909ca36362748453194660c464947b98f7219a4bb187b90cc6604c0c98771026e063406284dd271a1bea65dce0b060a001c2cf8745302a1c3c3b88147012b0984aef84dd012923f617b83472131167e18287453026001ca6085450a861d4c387819319361dc41548fbf058a0b2cbd6981504060044705859f2c4205a49b98e3f32e232122cfd8153026064c0c784c11b1a0cfc6f8859f15e65b0c36291bd11f9136e26d8cba9be3161c6f84d8d8f72295409c8a370319167ec38859f25c10c16003819319361f1cc7b8589060a150439a962d30220b146c6932b2cba382c90285851b12564431a962902be49840a38e2921620af49538e831f463d5489c94b3226d38a63e0987125c25cac9764d8d800e1f1cc7b830530220b1426787352f2a1504b8f85890e261dc4705920525b23624726865b041e564c6c64e0b8292001a182c0070f8e1624c7b8713193609c42a395a30e7a018c1eb83f727c217c40e2814925b2196432f994d060a378e0a382dc860b1f1c2c28713192216243e0963d2d3261c40a38f5d005e3a248a190f3225a0c1469842dd9d0644ec825912b226e42c406a82dc9b0758f4c1890b89937326cb078c9b1b06150c0824d83800e326c0ca955f054a54acc744c9b800e059c0b294fd19360ffc3a995ed0e2613a47314cdfa14a3e4476c85992145326e64d870f0e8a565a651d87125c24bb41588dfc9937001c0b2816702925c34ac84c93a18e435c8688edf21b239b423693de800f67240034c83804649bc1c44c57a5c24bb415897ba97f30f941ef915a84e31d4c9f24007800e5d4c1384bc38c1a32022cfcdfd25d90c06b428715038109c613880070ee2167c274830114665eb427584dd1786040a180c3ff0ea6081c31f87150206133c180459f84e2001c3b894fd09d61374274859f1787150c28e87c731ee17c47264a57a01242f41b7836d21f109c60038bf909d209c41ff84eb0206146c52b91d084e3315c00381030a82139426e84eb17f213a4b8587a30ee21f1cc7b8c83020231fc1ad82c504e216140ac95a717863fea138cbf9000e557cc1084e92e161f1cc7b8c5702020d6c162835902f60544b1e8c9308ba60c47388e0a847308e4138849099270b14c188aaf2eee4392641d8f709ca557cc1084a1020205ec1ad8359092e320c0a8858525b261c4976963d25c219d4cc24c83858a12847574c5789d22fe4003859f0a821474b3a87b90cb2199c60d87b90d6e12e427287c72b2263dc0a883391d523aba548c6790cfa2a42629cc9b1946324a00ad871178e4bb46fe8015068600cc018907e9837161c22c8451013e130200acbc725da5a64b61801533092fe62a1859f8206001a00acbc725da5c8c08695432a15001e00380150b3e0814189459f802a001c3b8859f0f421e9427484eb09ba38943e398f72afe393430485f097934bbc101824f27da1bea3eac01d0269))) (q (ReplayFast.packedGroup 6 0x8149f643d19cee45f4184d16922ed096e2d996690cbe32649d581ad94a2460203cc00700f2096c2a382a51e2a51dc1368151061205249f083d71c4a4f9408284e509d613a46c2873d046e5634c7b81ad2f2611e473b88fd14a245a48ba41ad8b6606b42a48e1d08b50c2603c825b1b0a16bc2a393e107ae4f9470b84eb09d2001c3b8873d060a0c4c12982552b1a5b8c35b86ed0206052447f93f52c7a42547bf8ea72302447481981eb2d390a06532916318b101e6003825b1b0a4f9496484e5050213ac3c586931c4a15f451185b319d60e6c5328105279a151c9f083d71c2e39b426e82a509d21dc40ca83131c7a01e455d963d067232441e887ad0df6564c184916311290f461e88e3c94470a0412d84e509d6001c3c586931b0a288c0b5839b27ca13949648e3d14ca13a40818e1706262aec534d1632d41288e12d84e5000e0a0408193cd1b0a4f942a393e107ae385c2748a2294cb39cc75386bf1d3d288e712861309d60c4c0a48151192238f403c8a6915765a3a140c281000e096c6c284e509d22c5a140c00704b636149f2854727c213ac7128e1709d20a046c8818102a229a40a48e3d06262aec532833d28ee07848318a2294cb38f4ac6963d07a1288e244830916dd0a0612d8d850b5e13a49f2815114d20524003854727c213ac70b831302062c441ad8359067a1224ac6828088f31ad470b82a50ee21cf4aea825531021bb423c48ff860a0d6c7254479891a602a22dcc991cf5096e003872d02aa096c3b8870f09ba116c2be9905279a196432d86930f661bec19f847906464b8c973860b2701116e26e85450e1e13a439681550ee22f2422d85a32cd24ac4483865f0cce17a43d9832325c6564c3ae8d4325b9116e0a881490a8a53d426e870f09d21cb40aa877111fe16ccc4086b514ca0cf412a845a91ff052426e870f0e5a11e447f8d911c9511e639696e332421dc423c92e3192a1bea47fc1490a8a1c3cc4c8e57162111e637b87710f5e58c41ac82c5271a01ec9a6425b91fe1cb400387711c8e0fecb7796290972017c38784dd0d6a11e423e825b320a4f3432d86fb0672592cac9999b25cd096e396800709725e4cc4084dd09d21ad4387962900b2017c3b88ca50df60c8cb25875d04b6564cccd9415067927f65188a0d14465cec4fe425b84b64fb273dc33d046e3eb47bc8e9f01ea533a723c4e911fe001c58bc15122c628b2543d17d21c61afc8c348ff800e648425c85a70e5a5b8c3b8870f09ca13740a88e7d0df62c5c8d493cd31ee0ce432c86750f660cfc16c807b034a598c3048e9325da61c42cc8bc71c8e16ec987821b11fe2a249c88a86962f1dc426e872d0e1e001cc9084b902a239f437d81491cf63a340c0835905b20cf40d2823721ba1224ac58f03162e09d42488e9e9d1b1dc43968007324212e473e86fb0f6619643348e8d0e5a001cc9084b92dc63a4ec1890dc9d1b6054744d65504c939ee3b884dd0e5a1c3c00399210972054473e8e7b0df539f63318d072b364df40c087b29cf713a4003870f09ca13743b8872d32420544b7192ed1cfa0d643d7807b05b2598c0d286091cf539f627484e502a2001cc9092cd065a1cb4b7192ed1cf712e415888c71802301460583b721a939d6cb090e89ce30dbc7cf4e6d8b8a170ccc88d069cd34bb45e398710b320ac416f96469cb3081c9f64e5781c62d8272ac3230679116e22d87a5192a00d407197168913584486e445b848e093c339941509120d7497182bf0512116c3ae4e518c5e0192725c1030305391e2528aae9c7b47747f141dfaa26077a716c07f0f4a0212715c40f250538a626899369873042461c4e19825660da705cd8302a655626f8c4150111378e08181849b07196c33584509af70da47ea4d538cb619ac22c4ca388224aa46414c9baaf250c25d4c71d0e3e1c6c5d44c99945a129451a4c3985d6003260dc2890595184e017861297f32dbc5fc968e94d300a40128a68982b06746bd4bc39d26114a4bbc255269520864108e19206a07cc85348fd9d3612447804281a5da5b0cc388599178e66141408bc290a71a3cbb347b984164c6a3d2d5ab28811d1620797268c7f214c7fd45e18cb619b413445999852129460444e78cb619b413344db948e291451c8a351aa61f0222bc65f284d109e32c97c8870b18643088c14865b0fc41e9425b8496096a182cf150a8d09c634a845683c7078c1b4836f201d078e85f836b1fbd073610b95be838b082cbad40118d3a30e2003d9c9038a150cac481c50e6a15042a184cf1c16004464d800709d613a40a38137039a1ea43d3832d2c5a065496587c700be03bc07092050b0a4b6431f865f0cc2126c04482712a2632a4c1481e305b909c60ca805f0c7e13ac3b88e2b1c8d078eb1e92ed056242e20e6c1c50a86382c13881cd03c509c600380111c1607142a1873509d604dcb3a84e9099e1dc40ca92cb0f8e4b4402f80e1240a161496c91c3035e25dc7148de283c70e14bd241d58e2a543a0e2c00704e20714bd6801103c6065402f85451c161dc426e813709ce06940ea81df9952076a0eac271038a5eb43b881e30a8a1374ac984e6838b1394003801103c6065407380e101de032402c805f25961d142a2870f03aa09c47058c9b0ee213a4182845d1c7e17843d484dd026e5dec37d81c505ba109c0ef87b932ee) (q (ReplayFast.packedGroup 6 0xcb430987ad0f5613ac27480851b0a058470b854707ae067c2f38e1d061e58f46928e9d230e4604753916d00a234c20cfd1d51c2e13a46c28301061e067c1538305151908d603c813f04690b1e3b887af1ca908d626e84eb09d2021403c80070ee20a9470b854727ca16cc9f081792dc61ecc32c8669275606bc13482c7306258f4874408580f204f43968079000e1dc427584dd010a35d437d82350d6a168c3d9832b2bb908d603c8085027e001cb6096f90d02017c099c30b26f1021626e84eb0ee2001c03c872d15220f2416e845b0c6605e43d78697010a168c72a99972c521e92042c3c90ee2001c03c872d152218cc34b845b0f5e05e426e84eb028216cc52085630b8a654c8ed80850ce604cc0d38b7b04692a460a0813f0af92906274807908b605e42d9856309ba0cb41c482dd0c66151431c805b0f5e0f24275872d02821dc434b97731e0a47c437d4957827e01e2099c1331c9d23f625c8c99143e20a67bc909105d64452319c2dd0ee21cb426e882900f2116c19580070b8604fc31387af02f2151431994f51482168c723463380f204dc16e8007027e3aa222dc2dd0792151426e84eb09d21cb403c80070ee24b343d986590cc61ad435b86fb027e116c96e84b91c3223f222dc63327da17a216ec0070e5a13ac3ae92e300f20f24003872d09d61d743b884e909ba116cab482dd0f5e05e40a0813f0afa1a5c4ab85a31522395637d832b325d255e03c87af02f2001c3968771097216cc70c8d07120e645caa542dd800e01e40a0872d09d61d7409f877109d2137422d82f507921ecc33186b50d6e1bec6fb8e19058a12e473482dc879301e40038e4b0eb239543d783c91d12196c3369997192a255ccce82649d13001c03c8e4b1caa0f240bc854509ba13ac39687710df60cac744813f04c24b74105995300ca0b041ae4e89840e0e3a1e4c07909ba13ac274872d0ee220a41e494149cab392c3ac854509ba13ac3968771259a1ecc32c86690cc61ad437d8e5522ba4b74ad74e5589d613a4a0a8e192ca9392e275872d0eba04fc7ad830a9c6751543394e2ba7562942692d0331a4a315a705d63d20653496729902d086240a2648c0cd01a6387a5fcd2f72c992dbe5868afd0ae22bb2579d0cf2d66438c55fc4351ce52a466bf99c72b852a365118a5693fb2a448b189fc94f719a432c8e88948316cc758992f327633aa51fc12d2565093657992ed178e1664c38821b05be09349748a8d069a3492512c0e901420b32509cb6f2d1e2fe453d49f787fe18f410396ac93cf27bc5098a25147e493c52049e58346076a35fc413283d0e1e20796f680f73a348744079870e568c003807926aa01ec2c386bf01424a7c2d98e2b157e01e403d86bf01420e1c39e800728ee05444f2438780f601e494f80070e1e1afc05085b3081e1ad41c3844d02a213744f3872d339a32545bd82c493cf09ec85d438780f601e435f8007253e02842c385b326aa38ac1c38e7926a22afa1c3c079253e01ec2d985870e5a1c3c35f809f000e1514050840f0d6a1dc43d2849900762d840a884e909ba38cc37d89e526a2564c1c349e59c9242ea35fc0790b0e1afc4f1d5a313c313a422946bf80f2161c94f807b0b66001c9aa87710e5a1c3cc4084e909ba114c3a28d530df612dc35f49d39b3627944f089f713ce274c4f146bf832a39540ac43ab81b2575a138c69504e2138c22a407b80f2001c211807b1c2e5694725816d02fe06041ad8313060a024427484eb0a8e4f9471293e107564b2471e8c910912382c35f8e949c9701e42c3807b2b4a385c2d7800708464b349f2832d255e13a427584530142040c189873d192258f4705d11d21d246048bd916d1efe042406e8d0e9a7350dc69c407b8b5e01e400387710e5a1c3c2a296e30b0e392c0c984c109d2137470584530df6051c0508e7917925e443d9810306b20b6403d80192cc601940f28e9b1d531d649bc4e9d820e04347a74e9b812238f496498311d2b3d0486e8ee521aa539c8678107290d3a4e7bf8f410d7e3de2746d06b0bda43520c9c09f03260562725c5870a8a16bc72584c11cfb13a473dc15108a5392e2c385450e1e1cb42d793550ee2016404f8e4b09d2137465284530df6561471387b306b20b64b2a833d0d2a08941324e278cb2633a048ce27012139b67b1953304c9392e02f872d25be060406f99130f65003686e9091222a3de478180cf0212003247fc1eb20f522c6c1d87c080f3139403c425b85ee5c8a03cc079116223fc2a393e127ca13a46c2800724f6096a67bcc9903592aee73b8a8684b7096cbc98e77228922c62d788ff00f222c42a393e127ca13a40ac8d85000e33dc1ad8f15157533de0038cf731b20e6c7254c578f82184460548b191fe151c1fb93e11c2e0a949f28d8500f2001c0ca85af02d605b4458873d31b233da458d475116223f247fc8ff18ae168c00380790972391e64c913c98af001c03c914500f223fc62b4d919336272c2b889ba98af001c93d8e76962f564c16c81a7054123fe2a2870f0e5a01e400399212dc623fc0b68159162e2f26074922100b62d8258bc4b9000e2aee89e8a23a5da0ac485d48ff8e5a001cc90807928ea5b8c47f81591cf2392a47fc5450e1e064c47f8b6100b60b2a47fc4b911fb315c89e457d8e161e3a23cc28d2431116e41495812e16) (ReplayFast.packedGroup 6 0xafc03242a18d725bccb4581a50541151e1af818889b71614645839a8933048c09585b4834f595416c81a704c50c1692a9668852f4b842cc98710da60a5cb0b8ab283c32f4c5458c1318122cfc1a29882833f2f9c2b88bf48107548436240518cee19f4554400d800e014400692272cb213947148305033e020c0a8813d061a45148a390f51f4e28742a682ff1485067e19f93ff2e424f34b17813f0672294431a819f230d020e006800700a2489c0f0808287573bf421a8e1e83c313944f1408380a2001c0069227061a07849ff8083027e0eac47d93788757001c028800d09ca38a418280830932487491384e90dda1bc435a965908ba4ffc1d58633058a636425eca51230e3a9c8b693df1e151266b2c93ff25265bf475881350faa64ec00b968a875707840288007001a489c18688fd01070144003800d243a489c186830503c2139427486e127fe14c40ac80830c160ffc31a88fb10a60cf494998491c920eac4f44083860a0144003800d244e020c2728051000e003491383051c52568c55d43ab957e433a182c00d00a2001c91394e1060a001c028800d244e568c1d54415a06643a48c48f7f1f6245ec06c8ccc87a3394c21a901c8757001c028800d2cb2489c18681e127fe3a440ba881b055b05449bc424d96e630620f0c00d00a2001cb2c922727fe0eaca0d419f94a2279c7d8854d23110036126800d03c2223c0f0800700a2040c00682ad033e13a49ff824d11f6184c24c419f827a067a156c14703c10a9610193591af1078627284e9000e01449ff824d001a0cb4ad181e10ac6114c8b187ab14550786a708304833f5384c22400d854a13ac00384e5001a05443c78051027a596c0cf824d27ca078455d42a5849a067c26d41e187f647f20cfc00d00a2001ca7095d3020624440a3800d89ca09344f1800d09ca09340038051033e18dcb90962f027e0c3472d419f800e01449ff824d09ca067c9f2800d09d20cb429881e109420fec16384bd2b9a23f49ff965b02b20a94c6c8a5108b50a969ff833d25260ab450794f721cd0786003805127fe0934272800d09d20cb4152854707ae07849d287ae83c3596c1e8419f801a0934a0d400d89ca13a4126800d2b46114a006c051000e105432c87b706b2139408194e109d613a4126800d29725c84b17813f030a0b1c757400d800e0934186800d11fa0034028824d061a040c40d82c7030900360038051049a0c3420a86590f6e0d6419f86750206538427284e927fe0cb4ad19481033e385c0f0800c882b1054274800700a24ffc12684eb12ae4eac27294e12b46114c511963d2301255e1ff97670c691056272800700a25384274824d029204fc6f18415061a206a20ac0e5058e031420a84589037001c08184e509d24f9435fce3d14ca4b2474e8a68858f0fecb76424d800e014412682c727fe0cb49d18f150ac656143d742c780a2001c163824d27fe0cb43968a370a8a53c43d742c789ca255c0038051049a4e8433486590ee2198c396813f04ce50f49d19905067e13a427584dd1c4e1bec19582c6855b206c15686be92af014400393a10cce15a432c9905049a13a471384b9105339dc64c917c849b0144003824d27461cb441493a31e2a0b1408193a10cce19a432c93ff065a255c4e9820b25ba1ee4165818500b204fc13484e90372048464149d3a7460b1472593a32742196433489571e2a040c3968185006a038c3878b6092af0b140a480ed1fad0936272805102061cb41268a37028e244609e818491fb04fc9bc424d800e01449d0824d09d2389a126c4b911fa014400393a10cb26414a1e83590cc64e8c39693ff065a1dc4a6f84e9049a1d3426e86fb1222109c0ac983102ea288c649491194f60cf2126d4df0cb26414ab7891102ea04fc21384eb0eba60c417a824d19252446331815909d6137419e8a7b0df523f647e80ef331d23f6028800727424e8ca1e94810292109c1ac93ff065a063c6c648fb87fe49d2041cd850105223e70b8a2490533c543878bc88d7f1afc4ff481b93da27cc4f5888f13dd136e003805127fe27dc29892af09b51ebe3d58a3481074ffc04196588f57534ccc099788e7b050c9bc400d90520032364c0d3011d1afe5018a07111e2802319c8fb051a525c1ae963128f5020e748828d058a3c54041461387f663aa24cc4990e79158e23c939724311266c6c8cf688b744749c390e88793035406b90dc861f0c3c3da43abab4605a4748430f8f6e1bc4a3043018cf25b5ccbf42dd87561b22163c4b913f908d618a8118833f458ca698c0315d62f44b9d8b3c810b4cd4a47407980be401c69c405180f204f402880790282278c3b8800700f21cb4028814109d213ac26e8d531c4e1bec3d9832b02f202142d1881a810b01e40a0805109d2114c2a295852df61cb40038e270f6605e435f84590cc21dc42758d5309ba1bec195959305421a5480393ed0cea04fc54889d280a301e409e80851b0a01e400384eb09ba01442d785a3054a389411a807f2bba067c06042358b4616bc35a87710f4a33ac24c8e2d0ce204d409f89110f5a0b1a028c08500f2014415296f8833f04fca0e4051810a01442d3854727c24f9427584e91b0a001c0cf85e719ed067e04280510a8e4f8403c8e170b4e594400391d5061e23f2028c08527ca08d44ab85b3000e01e40a096510e66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcdc1b142a598662e7c5a482a18d3a585a142c28f0512182213bd8432c7a45620c6c679248619120a1c7350f6904ee0f083fb2b0a53d4207813b0d22050cb3a871326b6150c3e241438ede0f44142828f0ce504ee09d81e107f656140a196750f861174a7a80f10942063415082770ade150c7df9261097909de1548a31149906360f083fb2b0a53d409d81432cea1f0c13b840f01e2063401a8481090e1b9c28886e311f64abc1e2962d1f7e0a9437586f12dba25dc33082c5035202f401146e38e622ca2288c73724c255f44b3418dacea1f0c207845d03c206342a18587097b23ec95784bc831b0f2c358849e827707841fd9585028609dca7a840f0b5604ec2408487017e1444162413b82760632300cf7f20662bcc7d84511ac5a1bac4bb41438286001c3e1414383c20fecac294f501e2290c930827708ba050c2a1858711f64abc25e828d2642121cb1896da897b054427484bc873b19e4b6b8644828705240f083fb2b0a16ac0788a4324c21174a7a84230a86161c47d92af02860a34b188c6b09d217620a1c185028658f4300427783c20feca7a9585081e145c28d82770ede1a4419d82c5073a472a1e8c33b058909de0f083fb2b0a146c28b851d0a2253d42078abb07a20b148e58277067a358c4e9890484ef1b8c374827687a32aec96881e107f653d4ac287a72cea1f0c01b8d790a3a146cabe80f11f7e021c11b82550142091c532962b07a2150c4584abb829207841fd94f52b0a103c28d851731de0b1412382550f4e59d43e1803701e22994b15813f03112996b8b8d4d1bca36c23d3c51b0a2e07841fd94f52b0a103c55d82c514ca1dc49c487a712ed299655d82c5066e29941b14abb851a472a534c33d0ac60d8a532d8ef14a349cc1af4a318cf21dfc49088e30d8a1a745274a2f8b5a4ffa506c0e52c51281e1be83d9077927b693397c493cf39cc6748f9883c313940f0481bacca3b92300c81b1d4d105640888130ffa4bdca6e80fc878703d4add4327a5ee5a020f0c1e113ce150c184c56530790b768be917707b60c22150c48513d907860f0810102920b741508543064e10540a8860b13ce07841e1445b860661c21e1c53109d2458c5178a310786283220ac15105420b7419389e71d26078427a8a65027e2aec2a48e3d020e4b2403594d4864f0b74150854313ce078419d93cd064e5cb456f8e4109110c9e4f38151027e38f4749810714ca4b242748a6885bb39f4150c54313ce07841fd92d105ba12e4ad396292372017c072831305420c9c57593cd1ced0c9e15091b928be116c73b93cd2c790b761fd854302a2133c27484eb141e0b74575868d236a2f0c22c976700b2104439b987885bb05442a184e9027e279c0f092af064e517c186845d05ba2944242848108290c9e2a183fb255e13ac27484cf027e054450389e70982401c4f680592b9a116cb1e8a0f1c4e1cdc30181af0df6180448881a5067a5e14208832701112b7ea2e8adf0c692bcea5a8f0a95d718d4a2e900715bf08049304abf819a0642548c0d729612a3606d8d0a950f1a746c04a7b8b0e603a26dc71309b5290e0fe8c1a948319fc98f4a3781a23a8251ac10f1d6928ae33e8df4884b19ec21241e783ce53624f5c16f32551e963d289ea944b1c54a454a23840a06f20fdc1fb182904c62d38130943b19ecbfb4957821663e244ac0d31129214e1a3996e8fab1a6c9ca46bf8eea54a2286cc33094a304a1e8cf0b1d4e277c24843ab99d6144c24d42dd85ba0a8457983ab07a107862a1830d03c10a8675190e31c363c1a0f0c15103c1083e28a851d030907860a484e9054204fc28689e70a860784275820f0d7e083c305986b22c60b6481691191d46601c7d746bf8b5a4ffc501865912ad0b667b793151da63042140c2b91515083e8b18a87259238f435f82810a2e1fbc3ea88610ae507860a4813f054214344f384eb279a13a42a18541099e0ce48b181e10e6e145428c851d1cc6093420a41e1a2c61e2c32c8a030d26214c9e6876f0df63934107860b03c1083e35f803705b2069410780652f9e3aba429c6e526e114364f082a1827e0fec28685f52c5212e402c80e50b5606240c2851d0a22146c9be854309d6151c37d89e306460a849c4835e8a8f1994337849e8a1b13a450385430f8e108c27a850d13da120422e80bf0e8a60c4867962521a914362a1813f140e13a471387c70292283c5018d530312143428e851704ee0c8c58b85468a1b04fc50384cf09d613a46a985431c4e1f1c0a4818907f64c440c285ab0a2a144c28690070646564c19e86091222214c31a81ae941f19743378458940f150c4f19354940716b49464a018b56125c28d818493ff1cd4c0d41898306145c0c446e78dc21b9a0bcc17913e527f68618f4105d242a24fbc17113e73074b3049ef8bf6367a4f6c0e5331d27ae33586630935208671c882093d316ac24b49e78a86278e00387c493a71dd4a2349118d2a32ec22c488f80e23c9a40dd4d11e150eae40d83ab1ce201c4a5187f305720dbc97b808d1cfd206eac1836f29a239fa1e8c3d11d9e534472947d5a2fe402c87347b78b6a16e420c96688f5f4854559478f86960d1456f41e383c6429487d836d1fdd0e1662094ad18f509361c2824c8c6f48e491f88dc8c6702cc31591ce8c272c3c6fe8bf6837706ec0ea45638582) (ReplayFast.packedGroup 6 0x1f0c0619315054a1a7422d92fb25fa048cbf98fa716de15341589617175d116e15293150d3a1f0c8a385b509325fcc0ac8b6f090e0ac41a5809d21762504a768a5281871f0c06184872fe64bec22d4487858a615c85d447985ee247222dc5b5228d030e2118775046e49fc050869502b21264091812725f6030c81891831d4a324408787e888430d245c643d18fe2528a143c28707571f0c8a242878f864504801810f07562f7c5fb8bf516662f9c0cf83cf0e0e451c2da85b1050e0d2c5438bf0850f376457080bf2a2e3be414385cd319224621d5d1412006043c1d58c4916d631946478a4d0e460b4c2c883450cae451c89483210302173477c43aba00645041e884212ad64044383845d075662d4b9f8c4a87a30f445ac4421a28e16d48a09003021e10846258c6716da131c3838643178110868a38345225246b40bf81811ebe3be406685cd10ae58221d5c3cf07a215341d58fa687a330fc67d8c6687570eac1e7d53f17ed0eae97d810f07563be44f596fd1ebe44a427e834518950eae0668abf10224c0cb6793231ebe05c48944363812639746878d5a86532fdc192c7bf17810c8e63d8bed30ba2eda182d84b17cd0b760498435085a332a152cc8718c215c460642979256211c0d882e2833f067c5e9429197e20d14644428981d6554a143d8a317e90a16637995d18e10a0e04983e507b237e213bccab17fe1efc5e7427190be5b12121c0350076125a107d1772a3e424a0f0c35505890756ca48c2e835b0d0cc7241898c4e560209dc683261d0046008865b03c204ec0c481ad13c646a20d6c7bb25c632520c4c0110276196c2a187c5235104ee00885c30b8a150c3e3963d307901e610193ec8023078403c833b058a004409d80bf0a86278c2a08589279a5c3ccaf98b1254a3dbcb1e8189223904ee03c81e106760b142a1854113c616249e6970f0022657cc589355254a04ec0f085430a825c3c2a18f6f2c7a460422d911c802301e42a189e30e2616243c5865f0cb204ec1d580790a86278c38985890f16197c19d81e1279a1504b879355058a0ce409d813f2cd207542899547002216dc21081ac8023150c2a081e12e1e0b14aa384e902a205244f182a9302200448b18e0b052e09348c041d5827e052403c854313c64d540f0833b058a04ec1549399054a0f420d4c9cd1312251c121896e817b5aaca6b8d3c80ff00d472b407983c2083c9658079050659d43e1807f0a2a144c2a08271006a038c249848d26363efc10181d5050e02f42b1833d0eea09dc19481a9025e320a13bc0350462167a138c54100f201fc2ce8513050659d43e181e1041e04ec09f82712dee02042b1833d0462499a138c2c504a609c473b815509d20b720eac0e3006a3c541628a6512ed01fe03c82832cea1f0c0f0820f259604ec2a08285006a038c98d8fbf0406075403f96f5050e158c19e83290352471c4f641d583c2150496596750f860a1498d82030f72517c01a854303aa02f42b1833d120a08c48e38d6283ab0b1419b81d504ed0a162a1845d03c213d424b851b079623ec458813f0c010a0e0f0820f259601e422e84f50506145c28a85130b521f0c1b1828d050a15042a188fb051224dc192428991621802141c1e1041e4b2c03c845d027613d42a085430f8e4e241b186b9051a0a2424b849b24c200ec28d85190cbe19bc47d8a69064a0c8c300812f1c5509c62078270841f01e40f0820f017e038c16581fd24c20b1419b820b050659d4b688543037609da141c1e100f2083c05f85430f8e4e24528420f827e01e409d8149140101e62a187c70276078403c8515041e0a0c01a8479256a4e9c14887b3003a16dc16cc57f06090a0e0f0813b00f2083c28b8543099e13d409f92cb254a1f1c1418c9920523c0c7d68f790c7601c4a6a854902aa20a2141d4090b0e16dcba589e0841f144c28a854303c21f1c2a098c30b5a083c07186810f723efc303828302aa054427482dd22c6315c16c42838b0e39f2107c13f0b5a145c0f082830292150c3e398c303c215040c1820f04a6093c0aa84eb09d25054b8784871edd0a0e0a485870306083c12989e080f3150c3e385410276078403c83cf05064e6494693ff2e962e0c162866711f609c40ea8cf6879f00d407192b5274e48643dc8fbf003e158cc5883cf067a358c482428383c201e42a192a50f8e04ec1418f6f1932062488a4325864a29a21e8c1e10a864a9409d81552cb63dbcc26917f08b6446a141c1e100f2150c95287c7099e4e7c7b7984d223606261818a1480f3150c0f087c7099e150409d80790e6a6044bd08a2f06b22abc141813f03110a0e07180c502f6007c14141898f8e1eac28d8149030901e609d8079027e05240c4420f87a20b120c4d8c30a861f1c2a081e103121ee498d8203041e3dbc243825300ee5e72243c4e922c65c2c6008c131822301cb61869f2935083e0f084870a824c6c10180e31f7e1ee42a192a509c65c2c10744878a3a121a107c1e1041e121e0c391c514a1083e28d817b0c0e382cb8098712c7a26b43e04189899e15040c4820f2f2a29442b183d186aa0cf203cc13f0b0e630c09d81e10292150c3e3854105523dbc15280e30f724c6c7df92af07a21cdcc5886032ba601e21e8c0112d06461c7d88a852312153463242a5830a146c3d582a485230a4490c4363858a)) (q (ReplayFast.packedGroup 6 0x2bbe5778d33021233e2577c107021a34023c7c78f15de0d0c5eb49f59c9227d2685c8fb0f8133de1f583e3220d339e50f83471409332e64c8a48997300440064cab84c2629c1334c9ba48a326a3a0c719291a1d02651c5cf18e92a8e0f68aa285d30f0c7d3425d85d209747a882eb20e92ffe2cd8bff1181325e86e90d51dca433c8398f98992b0f741f1915e91ff07e447f452b8a56324e05984f2992307e40f9903c85d3097417482e71e51320e26791ab09e6631c2934c7186fa0f64b1183bc947f10bc0574957947e4dfa28cc02f12ad143e28c850e98df09b41af4c6ba8a6481c14e4c5598aa5e22631cbb91776233c5db4c5786921c94985955698ab18b472846bf8f822db4591985d1665126672184991fa905ce1a29850825b150c267873102e604b435f4015802a5f7a5aacb1f05fe2d525c5c6951715314eaa282070d1a38ca627c5a729c246643e34c478b5e30eeb68965897ff1fdcb324bab85ee0c0c5d548298b6220a2353c7290d4e2ffa518c2d105ee28c261cc71906060b4c1a2955120191a8e10b876d0d45308638793f686a30d4413898e4977b0cb45de4b178c162c5a60ec703231518be3178760983718c41d69580897f131c25f4c1999be427a60ac34b19cd300e30882ff068e4f1c368943497ff072c1a382d105ee5d3a5e8c6ff0e0e2d525e4c6ff24ed2f0e3958950977b4b4c1ea4b17a55e2c5a5c1c58d265d292e34391ea91af1a941db889111ae11d46318a4a854f163c3b586a5054d2dee35997ee96e7085c10d8a6696c35504362808b080263d221cc4a508712cf6c7d98169653086c1a894c49487290c10597ac962f314c64b4af3a61a3154653496783ae18bcbc444f9868213e22f7c42915a514be34d86112fb617bc0e383b30a5d13e637f84f8854f0edc2de84c725762ef44f688b3014a084446b8967054d2baecac8c3a95bf216c0d64abb8e1a1d6a27cc2d509f26222480c62712024fca557c6b303b2182227cc643273a13e442682f0950b0ae41ce4a69868638ba532c7032f712946c49933a8ab325dc45944f785aa0bfc6f0431b86361562172d7d705ca13da4f5c68d13d528c639581cb068e4b1c5254a2f96b22ebc505c2f726890c761a1831c94031ac4bc4475f8de21d7a4f6c40d243e63f22abc7070aad27ae1d787152eb1278e3058636906720cc46f49cda2823d7c27e9146935b0d2445849778cf6313a37bc6ed0ded25be37f87c092cf071c525494185aa637c177491d8c222a12037c3a700dd241638393c892034f9cac048fbabd60ca2458c7072e51215e1d795249097163c6164829a022451a3f8cd1105ee40323f4c0cf18711efe378875c8f6f610c89447b58f8258f4ae0456b81260e2caac455d8aba15aa37bc6e50dee1bd48d547a7870258fa0ddc0b30376579a3c8d2712c96130a3a7cf5b06251d26a2d82232b291b9e37286ed0ec11b8e03580711c3d08be1178df08dbf544c198823319451b4e1fc932a803f32e400f96968d0300c40168ed4854b0a943e1466f8cf250fa31dc0f11091184e3a787490df518067fa8d7b1fc9175ea2c90ba8b73223cab394a28b3f0ba46b9459da4de4aaa2add3052945144654592e91559120e223848289a30b8c425877a879f19fc38285d680075b3ca1d87cf0fea000ca4f42298dde13ca112c69508ae49f422c8229044a4aa21c4c413083212e21c2c06118410cce3978d42863f18445f7406f8cc25d62036c06f00da2392079c3f507de0e2203ec67300fa659204ec09d01e5030e51080c309a20c7c1e795271566322415c920518f60ccc5b692fb0b6a0e121e7c0c309a20c7ca93833313e2292450a9747143d0e160d890b72632413a18fd205231e1614a9386590cc20c7c0ac808b070a2fdc6448c7b16da2acc15c97490da606c4309833f2efa3ee21c2c385079e2f9c5ef8bed17e22ccc34e82b903624d1cc32823c879f0d144178c4516ce619c3918c470f350e165408aa1153629cc5548345098e1c8c16987090dbd0c7e089838517ee322463d8b6d1566085c169831f1aa10e16288838517ce2f7c5e983cf17e2131c20384bf8d3a12fc2ad43858b3a0d141c298672e9255aa288c5111501134626880c28b3b0d1428888f110be24bc3cd99470e463112288caad153629cc34e87231ee913469028777231e58bc2c287130cbe13442b593f101661524092813d020a14442ce8fff1e263fe42ba8f4b114e22e22cec7c50e7202cc087859d0aea3a1c7ac913301a60f7427f93008b3b043c45c88b7114e204c29f8515809e0642288cffd227e3a147ab857501a6041c45b8a0a89b702ccc8a4333a31e198432f86590b0a4814091833302b2510c08184db01665674acf8184897b0b4c480449984763ee2152c79119de1f12061c0c32826030c15287c3024a61b40ac808b0932400cc8e9141021e12e489e83e701b64c0424984b9227a4b8467d9870893331245fa8c8f190e30c49b28345249224b44489141105e451c8948ab102fe61047af8c1109fe3132152c0c3054a293c5268a27149227c4246c6790d3a52fa152ca4d0f8628e48a082a5282204147af84fd09fe451c89a847d0b710a961528113091a16349da84b91c1244f4249c50d191112365139875149d121e181870305c1116eab3888e875707cc91642a589a21edc2b342878e1e505a061c3ab050e) (q (ReplayFast.packedGroup 6 0x184e00186128907000c241407d800601f2144c00305111b9e00189d28dcb000c730468380064f5a339c0031c1919b60018d4e8cd7000c8f4466380064a2232dc0032a2d138600184e08c3b000cb1545e180065852245c0030915147e001851e8bb3000ca3f45cf80065142097c003025d172600189fa8b8f000c48345c5800647ca2e1c0030ce5166600186fa8b07036cbc3456b8d3a06322b2c37d0779157669587808aa72314a364507aaf2326a178c2f11b5a5122273c7070e0a2d02172c6ff313e247c46587670d3618441728d3e89a71a744208644897f1c6c34d988c88ab0bdc62b43ab8dd21d7a1b1cfb3246d0d465d58b548613017c52142db8b2212fa143c6ab16510a0e3558350849b157448d41bf89a60a1a015c6a1005506be359896680f3093c03c40bb8ae248ec94786cb080e1b549c7855481631a0c4e140998e1e565a049c3d7072901362c7850680570d0c90940038056000c18482db01260e2c32d80ef07f6051c2ec402b8162000c2e185c90292051caef81c30499000e0d785c5009a00e401d8bd70006524c4e04003809a06bc2e185c5137e06bc0268bd700b2017416d8e0f06c6000c22e84c0800706bc5eb80371a2600d46798107007235dc16d8e0f00760a0c0df802b00b6024c9ef8cd31306000c17583111b51013616d809307160eac04c855308aa013416d97730c160c240498583086a02ecaef84e6817717242e382db00465dcc66a8ca5027e121405d8cb52ce233422a9c455009a245c04cc5c90b8e0b6c22a804d00465dcc30581510132139e2e485c303861b9416d865b0f26154cb21404d88aa024c2e485c701623524026802300ce139c6698435011e1fbc43081af0b8617143e08c0918162cfcb70857889cf05446e844558612115416d8e0f035e159222ac2db035e170c2e299bf07fe59146c54363806a00eca2082db01260e2c6c181af17ae380c679842d1b72264a184c6f30dee0b6e2c481af0f8e0b6a16ec06315690b6e0d78308854b03c41fd97168163170c0d780b0849b15ac0d780930716170c2e299b50aa637441268c16835f024c1c5866b0dea196c0d782a508aa0b6c67782dd08b23374b5d8d911b910b760a381ae854b0d8c0d782a501de0fec3368137028e13046f492d0854b06bc15292cb08aa024c1c58d8305b6668433185c90b8e3724bbd814702d605a401182dd321602e43c78db4854b115416d8363035e16642e78753054a170c2e481c3028e139a152c65b054a024c1c58d830b8637246e08553000e10b460b45cf81260e2c6c1865b035e19b43738263028e384416e8d9b151516661b187590eae06bcae281470bc111560a581ae86c71b940d7809307161bd4c9842db829206be30e86ed08aa0b6c3a981af0072288401d803715de4bbc1b18423190a16641418a2115de34cc3ee8d2c8b3300ec0498029005600dc0df838b1425154e0498d570b9e37420d7c9dd08aa1874049838b035e32141d5cc77249906be30e92ef035e115416d87530dda024c1d58d371b3237446e08c911986043454843ab835e187422a89dd01260e2c6c192ef05b61d4c37687390052170c2e285c70a8664ec5c085530f4a34dc6cc8d571ba23704026810d0b9e16641d54a21944207e40f68d64944336a40f58d7693bb139422a46ed88aa1d5c16d4363837e024c2e285c70a86343cc9d8df92b720d8a373c6ed0b8617143728d250eb9187622a82db035e1d5caf842db9baa06be049838b02aa28842e285c708aa150cc9d81af0aa64dac0aa80930cd6054462887570ea63214141861d0dce0b6c60f87bb058a4ef480885b11c0233446d38e131a8e595c65f42db88aa05540d78c5126d617142e385433276154c0a887570ea63214141861d05ba2cfc9b585c30b8a266c6048c0b180a30446038ca526a61c9c3b384c71ad6247c4ee86d91b520b6c6af461d827e024c6a28dff1b4a18746678d29021a10bc44a4c51835e1bb43728ced18a233e2676c1af0dda1b946768cf9a5c61d72676c45502aa06bc0a883ff0f72384416e899b194933561fd84c1058e016465241af88aa06bc0aa8093071628845068095194928860a88d528dcf04fc95841af8dce0554049838b1b0611540d787571b1656640a8891785ba160e2e185c51c4630320d7c6e702aa024c1c58d830dda170c372875d1a0e38440d7815105ba160c60b46e782aa024c1c58d830b8a11542e187533322081c708815105ba19b432d826519aa2a2a2f0c66d0cb60994049838b0b8633e22c1c0932666358222ac4551441154e6768d6b0b0511562f084550dce154c0aa81532bbd17860aa95f108ab1bcc37b81410de61bdc22a815502a657142f089170eaa348248bc45502a657140aa86ed0dca1d6c62899cb122d3486ce68d38922f024c0148dc51a4234bc6618d571afe35a41f1823b0062368222ac6f30dee055469b8d311a9a05543aa873901260e2c335865b08aa170c2e28dc5336a37046e88e23122d35360aa8dd4835f024c1c586ed0dea1bcc2e186e5040a06ba69ccd7f0126170c6618d572b6e3742698c153144134be69b810f1b8933b6019802d19d9349610399909a231ae46de409580ba0164261407d812a01f2680c3eb2e0926fe3e089bf0c1e270267cd9c719aa2aa25ebc05d00b6660a3eecd2f19f206fc04980292b721f74415949303cd) (ReplayFast.packedGroup 6 0x10ac1fa96ef1dca1734b3286ad0426466c446846f07ba3d2cb9a85271e8104ce09f87a71e820414290813321a9206e1f196568f4f043c73980d3032220544538f4b21aa204498183ed07021e9c27a93e72c0a117440d47a7821e39cc0698191102a229c7a590d510264bdc40887fd2e6a10545f983eb0846002c87487a71b3602324aec0db019a437496f8ee492b704fc85d45b7827a39ca099c03311e2063c09e813f1ce6009406985b703ca04ca478c10702023d02475cc7f0bad22fe10691de907f13a42db90de8cd7082c089820120d600c4211820b041a42a408680cd040e40ec01381e500be063c3358e73086a433c27490df19b616dc40890d5260638d422e97328cd7082c10682ac8b6f0f74b47452789ea0412278c4fd2e690a3e1478eef22221194885428f851e3ba42318eea851f11a471d42278b0e0a3c3358337107e544c0919579044e23ac93f82032ae213c40788d79026e01941f78f1506ae04042db8527018513c6050858708a622fc41f8227066e544c091828f0cd61dd4abc88eb034255c427885b70f5a1382278c0a10b0e114c27484f10202320c4e68a38917f161cc7b828f0cd60cdc41f927f0eea55e411388eb0342028445f94630f463e142708452917f0d5c3e1428f8cce0cdc41f9579051e161c9fe428fa4fe0a3c19b822711d6080c07882ca907f089c19b80a114f652ea416c1cb0556084cba747ed81b65ffa16cc12b05b11d7e2a199348dab1adc3d945a988625a822d0c8bf10de229c28ac8110a2a14e224fd2d70acd10fe07a82ed01f50e465dd834117e10c6e76b82eb1d6d0c1e1f79820843f338c183837283131d9c52541178d0e4fecb9e823e822b59d419f85a909ea1ad422e87950cf260d45708ad505aa1dfc490891f1232248c444884f115a4724435831b26760c6408b8115043e062499686d525ca2b2407c94648313298c203895d12b615442cd88bf11821f343f681891a36578c1ba41898ece10fc1c8838b160a06245649433160d0b9657d932f098e16345028ad505ca46c4396956515c2190c3838ac885cb2b54c9093ff0f820b945834495893e522424a435d8e5a171c195812506b902161a180850359155619f83430f661adc502443b884a23c2192d1c92326164ccaa42918436303c36686d11a462b7a11cd56506b21bc419c976083ab16ac41f83250b4216b42c682390522626c21d8c2d068a2d9c0ea8c8723ee1e7221dc345328e24a421d91af068a2d8c67f8c2f18f263dc554443bb1360d14ca38929235e22bc49687c10b7610ec385875f0d9e1b4438489bf316e15542b7940f14e51d7e3b785bb068a651c49491af1256211c496932531361f047b787f9059e26fcc5b876f0ff20b3c385867731ee162453993dd07160b842e882f5241110ee1a2994712521f443e1843b32fe10ec1a299471256211c9b18b6b05ea0b4c170443b8e0a1c245b542918b1a16b42d085ab064a20fc11c8c6118ba0d14ca389290fa20a4463284398e0a65fa148c5a1107e31841a2858d328e24a48d7875f16b108e6c4d87c10e1a08e46128c61068a651c4968929235e2d6467f8c2f2382319455086552e4a503c603856f087108e618a8239185a0a445b381d5190e47dc93c41d5b1ee07545564239847210ecc7b87c3068a1f043869947125a24a44718cff18622334509860b1059284e7b789dd875e161c9ee443b8f821c345a4843b31ee2dac05d91bf167e15bc7b783af27b910ee33c867b16d65c9459f4239b13608e45a48a73081a0d1410b867d298908e6c4d8345328e24b449488891122238c8d78cff185e27748e086550c922a543e0870d1ede16249ee838b075e2a2c288928b087608e4239483f8b5616842d68bc1186620fc6478c67081a0b545b682f731ee2acc99d8c8910b6216434f98b7108e1b34170483f85aa0d045b6870705ee20fc8e0864913a751f469d483f85ee1c1cb7546bf8eda20fa192c5ad064a16b42d085ab13a61c6435f8b4913f70d1448346bf89ea163435f475fb1ee30bc55046bfb0ba1ce418a86bf175e342c20687971256232c49688910d521c641818c3913261d7a4eecb6b185e2ac2416cc11190e1a8e33d97be839b1a942de840d0eda1a1c10b81cd0d4620b448c854f2871274e38187390b5a0c5435f49c3a40a322c55449bf8caa0c623afc7410ebe1cfa4c9c0cd01b611ca48ec69b1239246e68a8aa891d32e54c7b8c05181a246c4c188e9098e2cfcba3894309b22a224c1c339152523a66028723181a23a491c892b167e0b443b486d92e8e2aa24b3c6590cbe198467584950302625248dcbd3122f23a46028723122e2d0c91c892d11c6259c48b8c0511d22d0c3919239125e21ac49491af125a238c41a896b123623c634e867d042e20bc15c88f11a320dc4362837503e20fa4086889492cf1e7c48dd8f714dd245e47498f7181a30143919239125246bca9b8a8a920f0b4c3298487908e121a474c349068a0d2c5c4833914365fcc56848c586b22106c4a833932e91fe6398870f099e16623eec70728fa46ca3d2c70728fa39123c7c7f91a79111ec9992d48883111c22085c28f0303442328880809b0edc026475f87d65cd2210c34508411d6610886690ce249acb6546fbaeae2e3237bca612fb91bd62c788e88de7044ca3546ed96060ac463640038006314a287c0030a1d)))) (q (q (ReplayFast.packedGroup 6 0x5e4854810d157d05e603d830a82bb204455f4157820e529a09cc3fb07ee0fc464b407b82723e6409b807b05ea04e447e8f98827313ac09c842300f6063c08681572d4239ca0abc15d00f504e609c807b00be018c5218fe3021a055c739817921ce06ec20290dd2d4216a421790e309da433a0ddcfe300d63b9454690dd097611741e8417982ae39cc03d8a431fc6043409c805f00c605e487181bb097616a486e4179948605e403d415782ae01ec5218fe3021a04e417a81e500c606ec8fe90dd01b632b440b85e5007e5a9c86780b327ce480c9b185130c562af43e041bb9fc6117423e848f21ba3b94048855b1959055e03d8a431fc60434089813900c6439c0dd8f4102ae438c2a68295055a11741e88ee5073605ec05f92cf21865964c2142ad936e26e460381e500c647f461290dd094e128cb474295b0da127a0ddca431fc6044c09c81e500be03e40c284050736437406d966f1c6e13d40dd90ce827313ac03d8139031e05e617a815526f104e60bc8e7301a6009409c807b021a3e6414a90d503ca017c03190e3089e3b9415690dd09761174a6894a30fea3f2433590e8889f05e473981391f3201ac03d810d21aa113c7a08ddb06d6439c0c090c2889f01ec0c782f5089d0ab665693052c71055e0c782f502ae4de20bcc07b031e057617a82ac8273435403d82f50b3e3d04084813902ba1cf4739415d828201ec17a90d50b3e3d0408481391fc605e4871803303ca00940698435107e433a09ccf41027205740af81611ce63b944fe90e708da140c70a459f80f60bd452189f6852b435403d82f5052a290c2cf89f71f31167e5218fe300f6043421182f503ca167c5218fe32d4206447398811102e4c0c44d85b7219e567486e96392ca63b940be90e68b6f00cc01483d92d1d167e5218fe3019a3b94227c17b13e50a5622790e30846435403d8d951e8204242cf8fe302f23e6407a85b721ce140c6ed96a1199a003c73980db15d2437422e82948b6f01ec17a84231e8204247f181791f3216dc77285e5830227ca2dbcf41019a59bc7a081e509fe437c6878a6e82f33d0403d82f50b6e05e487345b79fc601ec08482f50a0616dc772817513e516de0668abf082a16da2cfc07b1e82042486a82f50bca3b942cf8f9902be05844fe90e70a0611b407f88030fee59944df459f8bca3b947a0844f21c6108c86a807b01ea1d240b690c30b3e1ffc97b96ab0c091d26772807100f63d040848a4a8bcb01ec7a08109089e438c86a82f502d605a40ae90e713fa3e6428180f501fe1ffc40585e50c0b051c73945e59f3201ac3a4444f889e13ae5218fe2889f113c739842321aa01ec0f2810d01a613ac86e84451a1e433a275c0d3004a435401983db112a3e64bc390d529ce118c55a444f8846435403d844b089e43748678a431fc6043406d81e51a1d01ee0f2805f00c642a48f38205041a41ac81d90e90332290c7f188851512179486e8b2921aa2d04211807b089e433c73a837d072e21e4438882b10fa5444b1a826d08ba574ca73407b80f6437406d903b004e41ac018968f021e437c27484eb1cea5e442f3860518e52d0686e80db041a2a24102903b004e017c03191e720d600c40f2815321c65a3c08790df09d213ac8678e750bce3e82594d0a914863f8c2f290dd01b608344428a89040a40ec013805f00c6479c835803103ca2ca494c8e309653041c0878f411d8a437a2f2c88500c653c48548205041a2214ace8e75219e2a24874805f00c6479c835845d0986108c2f290d506fa4f64b1a45e5a1520834442959d040a018c02f84c3089a1794a7990e31cea478c873983318ba1534548c13d1f312a2687483e907ca4374ace90ce910b42a45218fe31ce6034c102903b004e017c03191e720d600c410690e903ca2bbc86f888507ca29be27490ce910b0794854820d00be018c8f3906b0062081481d802714863f8c73980d314de5a3c7f18053020e043c7a090df02fe31fc0bd84e921ce3e640818ec51dca433c27a90d500f62a242368885077d29be5218fe31ce6034c102903b004e017c03191e720d60664018820d21d207948618a6f1dca2a447a0817d02de3e640358aef21be2ca427490cf15121fac3f3881f10125c0c6cd815521c6593c3a44b2987d20f941ef90dd219e435424083810a36598a577c10f07d65a3a548c1e500be018c8f3820d040a40ec8358199004e290c7f18e73218629bc77280d321d2041c1768a9121be582c40180ff087e2b7e27e8f99156b05dc8734a91820e430c73980d3041a43a402f806323ce41ac10281e52076009c01884e9219e0f9494c87db1006207421f97031f3204fc6cd4a899ce601ac06995e32c9a366c0aa90e294df034c835803121d201a413e963b0fea209ca8c81cf05da01ec7a08ec521be043cc654a61890a3362525cddb21cd1d267cc90e70a9a046a22bc261084e115c3a44a43829242ea1e8c0cd07a128861fe932a943705542eb49e78282054c4f34a13914e14e2319c06303ca0f341bd955a837718cc0dd49bf827239ca14dc1510bad0a560c381852ba60a5414d85c887930f24035888d88625334047481b8a9a01acb4f47a787ba13fcb9a452788fa4f9a215c4f52e6904ce8718e73021e034c0c888131036433c40a88a710224c0c2c68d931b1e04cc7cc85a92d42572486e8423086e) (q (ReplayFast.packedGroup 6 0x2924bd38a1e845f154448141b3942a287c5268127144e0b540d9822f05ee1c1c16a89d2845f1c1c0938a270c921a1433f8319145a291442c884719f906ce0938341144d026e04d822e824f24dc0d98113025628f450a812731ee0cdc1138a4d145a292450f8a0b1c8a155c50289190b1a4a048c99757149d049e50a81270f8227c45248d1d148a260c11a412793e2287c50a81b3025628f4089812714722924ba38a4f0e5a0a6452683390f7649ea14cca1f2e8e293c39584c705ee0b443b587072a723914673891f1232513448188ad0b1a1944ab641278e1e1ce40d981270eea24dc26787310ff23dbc373832b05ae0a4c50a89f1143e0bdc524827b2e8e293cb3a8ccb097243bc97190b08527161c2ce4235943e28543e082f905a21f745264229880e0b6a0d9ca150366293419c8a930b1263dca898a450386470c4f881b11492287c13d82f72e8e5de4b5c903d149e291c184830a83671ddc114919f03662922114ca1513e2287c17b82d10fb906ce52681b3142a0cfc1148a4f06ae287c5058a0484535ca450f41b38e0e28520bec6e1045105e6535801282a7054c779805b0615054e01c8037063625ea09cc16d19b904ce1658013802613aa03dd2cd0659004e009807b21be04e4739813321ba054c2b7843113c228b20a9c15321c504ce0998f99028204cc7cc807b21be0fec09c8e7301a6004c478819110264bdc0808f4102f25aac20a8ee509ea3364b7d95a3244e4ed4b6f4179a1c604e4739807b21be10d45374139952204ce09c80db019a43740998ee4827301ec86f801311e204e4772807102a6438c27490cf217606440a8881317f239ca0a9c07b09ca437a09cc07b21be139409990dd00f6437c00988f121c616a473984e92992433c22e83e1085a2062099c07b21be044c00983fb26ee298487384e521c615a4b38407ba17601ec009815102aa04ca07fd515294501ee009807b09ea439c27e81051e8101ee0098a3900f6279c7a080130201024e40387fd1156145203dd0e70026438c4ad811f2ce23e62009c17902723b940a990dd14863f8c07f8e7301264bdc03d90df00263d0462c8423080a435427f8ce882a703fc04992f700f6437c0098f4102723b945218fe302a63e64682944f2dfe13d427f90e72bfa43520a9c07b21be0f9c5218fe301fe39cc06980131e8204e4772817709e2439a07fc0ff02723b9403d90df00263d0427e90e70302290c14d8fe281ff03fc40388ab00f6437c5218fe300263d04083895b1f32513c86e959d219e0f8c29c40ff80263d0452181531fc5024e0098f4114863f8c3ff809301fe054e1e18a9081ff1ffc0a990c300263d0407f82ed20d6024c409807b21be290c7f1810702723b946ca84fd09fe439c86a848f2ba60a4c14c817d195a43720bec5c9080903fe03d90df14863f8c0098f41020e04e4772815715be03fa0a9c07b21be004c7a081391dca290c7f1817503023e6451a90e68127290c7f18e7301a6204c00997311e8101ee09c8ee500f6024c96f90dc8127290c7f180db00263d0408381391dca024c8738177030213a40c8881325ee0a6c682409382723b945218fe301263e640ba81b28127290c7f180131e82041c0498e732d4210bc537409380263d0409c8ee514863f8c03d80df294a48941fb90d5219e140cb2f849d0785004e09c8ee514863f8c03d817b02fa439c0a9895d25be437411a90e30026037ca52922507ae0fdc86a90cf08c60df421684b1113221b4049401382723b940be90e702de3e64521817b02a63f8c03d92df21ba08d4871854d12ba430c73985a908620f240298c5900261fac3f387ef09d221b4404889d10c2433c08e84b10aee0e5c18b846708be22d211aca1b1fc5054e86f823521ba0f9c0a98a431fc65554b9a423582a604e4772817d21ce290c7f1803500f6039403283d707de43540ddc4fb2e69054e09c8ee502fa439c5218fe3021e05bc7cc803500f6032406d80d300ca437473983ef07ea054c86a90cf21c613ec1be854d0b423cf42cb842308ba12e20d9c13f0bad04e609c817992b63e6209cc1bb03661ab45218fe3055a04e47a08113014a061419f826d00f636540bc83590f5a0c2c854837f101a20040ab829505ee0bfc835823503b62cdc0d2993f0e1e13742cc437f94863f8c15681391e8206ec0d980f5067e01c4066811900f60c2c85486ad14863f8c08392ff046b055c16a829524524cd4c7241b394863f8c09c8f41020e0f420bcca431fc60ab409c8f41022602940c2844f01ea06ec1368071019a05e42d8845d29461fcc1af880b046905e65218fe3055a04e47a08113014a06142c680f5020e0cfc0dd826d00e20334016807b0a924a7c44785b929aa203440786ad1002207c0ab81790e5642a414a82f705f641ac0ed9533032e40ec0d980270bee1f4c99487cd076a2d1441e840b09920e341bf444f822602945218139030a16b47a080f500e23f8c27a83c30ffe202c08c8315055a31bc0dd4139822602945218fe300f600dc227810f021a437c854810309ea04e403285432b99113e156817f21ce0cfc0dd811314863f8c066844f21c6596c55f854d1022204c40488b7023a15cc2ba985516b1113e5218fe309ca13b486f90cf020610ae1f1842a855b06ec52190c304fa41acb3389f2852b0bac0ab41bb94863f8c26b93031022) (ReplayFast.packedGroup 6 0x604416286b5306a46dcb3a99230ee2615c38984cf29561f0426787350f2a001c2c485290a4a0c34529817106560eccbcb818d18bd000e03e85890b5e000c004807d030e60641ad800d32461e54048815f061a0b14c2b8a53183102462d7807d32460c341ad82c50f2a0244c2b8a53214a427c8508fd306560f9c2788f328013000c03e818730320d6c16285af001a648c0bd817530ae0c3452990a5213e428479996ff1f21000e0c38003051203942d78003030e01f414480ef324600241c28103030a1a2c2c48cf4801316bc03e99230006061c9ff82892b9a03ac07780c900be60641ad82c50e66003435a87710c066084a9989e508ee17f491987850f0e1e0c26d81031042615c52990b51faa428484d8e65018e33dc004428989862124183418780061ad40c3835b017e09fc95f930684ff02fc1ad85af310e5dc471f41878d6a16bc001807d001a061c13f8239058a648c0d298570f82040c1868a53214a428484d8f3307c60d720c3c07d001a16bcc9186b508ba1dc43ca865f0ce2106c0c3828908ee11ec18682c530ae294c85290a11db2399484e84fb17fd061e0c385af00fa648c186800d04720bc416281a50f2a615c3e08a53214a427c85083e706563ccc1aec4fd13a2310c57d88e117bd0cae0bd817119bd061e03e85af05e2588437081870f250bc62c4807c84ff473c24a400380fa000c39a85af26aa16143d18187820605240c34003834a0bc435a807d0d221dc420785c3042216bc9369621305a0cfc001827f2f4e0bfc15c837110d2219c41a88cb1a3234540d591b515c5000e2d79621067e01f4c1686b524da0bc43b881a50d22103c2e1821104fe297452c91c110b2000c465891a84ff300c15886a105fe084427b837117de21a490588e30eb209fc25081c7285e1902178c5af00fa648c3e042e5868254ea0d2c1a5177601f42d7982d0e5a1ccc38b835b0d6a08e45c787c117721db4c7b83c90cfa29f20d2c5af00fa648c0d28adb0f822c9c18182391722609cc7b8a7e834b01f42d7992304722b545c787c12e562c8a0c6c611097e2344320407d8b5e0d7408a8c87078a04545f88115078a06348ec8bbb18c25d0c9a7885f124601f4477946718ea303418d8aac80fb5d0c2b78571181a1ad43b8840f00fa31d20c6c115161101f634683af236a01f422c41158b5e1ad43b883d108ce06340d2848305e202541728ad5160a2bf408a8705316a4b0c57d832b14c50bc617885af08150bc624186b50b5e0f4423381a505e1061e09f8186890716bc1aed4e106b65b420d2c2b1034906360c682a90b5e1c541ae835b017e496c710925d30b50d760c682b108ce120c2d786b50ee20b94001811485cb1ad4c85835d0ad904565768afd16de0454322920f05c9120e0c682b108ce0f44623833f05e32b543e082d50cf21bfc27c939d27c6213448695cf0c3e0bc20c6c5af031a102e19f8c3a831b0f44233818d0816248c43583710d6a16bc0d287c105fe0c0c56185af0f8e5382205c6792c361f020d2c6790eda1a8410d83430349063623383d10cf21db42d786b532160cfc0c686a1043606960d2877b0d9a1b4404281ad014a216c47188e5302e100492341a584361a843b689211232482c47191c92d96605cc0280a509425e8a0c6c3d108ce06942d786b532160cfc39698130e1a489c33c840b0906049c3b0860b031a15bc7148b6e831b19140c689190c9e1a6c8e492c115b1120e35a87710005102e17a875506e221948d787d1124e1dfc089856f30064abc5b741a58b5e1ad4c85833f0e5a604c386867914d25e2c313840b255e0bd40ff83712c3a21940d287d10b8e2dbc3bf4003881e0c6c00144678b5e119c241872d30262c32241c4670b5e1f1ca708b0c843f12f4432890d06e60dc410f8c1d05760af4299968e88cf09b423383d08883103c2c393fd088210ea233cbbf161a0ac412d8b6a889f1c0c3808b74887702843a24095806a00ec12199710129000e95780032369102e396945f001a1d821e8c3c517ea0f142d7840b07a2659c5f743d1878a2e3c20583d10f81102e2d7872d171e2cccc098a0b15c10f463088b332fb25cda1e4c52f245623dc05f83c92eba0844ca843c98b7a1a6c308852f11a648ac8cd88f70802485a1e2d5650de20d641e2812302920cba1e2c3590b5e1ad4c1a81230206061a1cbcb3d2c3d0e3634f8403094a11ca1bfc419276a1dccb9c9411088e120a195c695081e0f1496a85c2863702842c383af0e890c5e59c8acd16562d5c5a68c8d16f90c2642d892d29510be634e867d0572085cb0c882f11e62d8216dc1f503f21b0a14dc7130672500c2c296c70de20a6a156c303277d09ee080827a85373da413d429994121e2a13dc4cf0a5508d638c89fa83671c6448341278a860032058c6b725260d5cade408b949206cc11a870b024e289c0458a4f0e5a1eec2c498f705324f344f88a1502762912045c08b0366049c5138935068a1a7491b892d125224bc41a88e3235e21ac05898f713e102c634e834508764942045c0b1149e06cc524869d024e289c14d89f104f6085c212882f0cfa5864aa08a2d011623cc200858b0d22488a14dd8f7036502c638b82990dae06cc11a870b024e289c3dd858931ee4f344f88a150162291214cc2350366049c5138bfb0f76155211ac1b3024e289c3e098f713e2))) (q (ReplayFast.packedGroup 6 0x6044045431f8cf6238c4bb831f2f7d0d968ec808a86bb0ae416e433b8d620f1a195c8e918250c469688158860f164c60041758d3a05d217cc217022d0bc63dd857c85d71eec6ee42dd858a004a004c3cb00110b5616a831885b301742e742cd8562004a00bc01706fd089e00b82268527005c14942c3802e0b62156c017088d0a9600b92d4853b005c283428f802e0a92144c01728e509fe00b8c5484c7005c4ab4259802e215a126c0170dbd090e00b824c8187005c0614225802e089211cc0170ac5088600b8364841f005c6bc41d3802e32c20e5c0171a19066e00b9926831b005cb36415f802e5c7a0a9c017282504e600b84d88267005c53d40c7802e492a05ec0172e2d02ee00b9570810f005c04340b7802e5002051c01724a5025600b92a08107005c97a4081802e23e2039c0172559019600b926680bb005c2084023802e008a02dc01700c9016634e8082807719dcabb4037a3063df48bc4017802e00dcc7b897b12e6252cba389c480731a4417c40379396005c4b9897b0e0e0d24b9489c4806b4c244b14017939e016400b805d098202542d7808a803741f417590f480331cb49dc4017816e273c01d80350146005c1c389a9002e006c4e28037014200d421180c70032054a01bc05900b60b34b018012803302f411c40178146006c4e28017003201cc01c89a9006e268c34980ba807300ec01a8ceb048602042c6833f328e24b447180bb0cf600e48c889ca8177268c19d89b280730aa401d803911ba182cb8a89c10c1600ec01c820f0b12272a039c0a300e627143bb8d91017626a412180810b1a0cfc26940bb80e61ddc6c889c5331a00dc4ca40198146005c11180730036271401d8039006a0a7468891e131660cfc32c80191b2204cc33c80bb0e421de436789a930a626ea099c01b002e028c1118039006a62cc32c8019007634444d18037135d006600c805b06761e3413140a38036072c4e2407382be266c00d89c5018e00ec01a803713521064b7b895e806f108c00b82370036271433d80c7006a054c01d803900b61eac01b818d080612942c68e0522e201cc94597bf0146182c2f689610c0e256439782eb026501ce34e876911ea23cc8cd919300e6066cbab9947256e074c1a288270441028e00d803b006a1eac2c689c5094a063401b8423002e08dc33d80c702a600e415482bd053a0cfc09c994727b624b4248810711c608e489e97bf04b253ec82f401780362714063803502a6016401d8039002e016c16680a3002624fc15c8d11128a124411c40bb807600d44cf89bd0176495c2c68497135508e601d80351d323a7a040c03b006a0204b7b40b78512006c11c80b7007600d40a981a5007600d43d59953051e276c4c8893d0b5a0d6c13f89b4851f022c063835b12bd09fe4b28c8d130108e611c828f12be654c4e0823912f602dc01c942884730d6449e83570397031c4af40b7855a02dc1a38980816f0ab419f80b732a6016c02e81cb0c7a0d1cca98039006a261413f897c83970cfc39687b304721ad4ca98939126624c40e5818c84730a3c9678239127e004a156c33f016e257c147c08113f2198a05bc0b712be0d0c4c642899352022c2d7824284ff18444ef40b7867e1dc402c8039006a016c14e808113f21adc05b85c28473016402d92cf058500de01a8153007600dcc948f70834b45542329150831b00d40a9803b00724224232909082670c440994187a3662da2099d11508ca443200dc01b0eee04cc3e1415fb23a24da099c13302be06162d3808a82bf022c099801b0b5a25ecca989c1137626c42638767138a25cc722870705a25eda00dc18713961ce409980590072005c00d803500b601740c681852a6a654c3d4858931ee057c16680a307620a7449f88c7128625b468e899c830b1ce43e286910b1604cc0c6873900b200e401a805b00ba654c3d495f3030a0c4cc7b82cd053a24fcada897b05fe429a0c6d53532a6276c39c98f702be254c4ba82ad13a9061e4e589c50266061c3e0870b031a00ec01a8ceb25b200d401d8ceb139e1e2419c833b126e26344a589e9084a0be448b418d939e163449b89a9034a1e243c38339067626344a582f903190696a0298f7031b266c02c805b12960b3401d8035006e647c15c88f32326651c19f8b111b39061e3dd87c0830b006402d87112a0e5d920bad61911e61e7a0afc68b0e22006402d98f72ec904ce099897312f600ec01a805b05ee0c2c1474133806a00ec24b89a8818f016402d826d056204ca05ac1270e5a1eeca2b40918e5a1eeca344009a8be0ffc93082010e6e1ac4bf184cf00ca002405a95608013133ca2f85430e6e1ac4bf183ff24c2080403284b725be5174a8d85470e2a105c20d859900460b5ca554003878a002403e86910e2616bc00199230f8206945568bf107222d9c99d954910b252dc63a40098122031cc16873300124afc13f40918006057c048977f303102460af807d0122000c0d2823917de2b9454182130d4e2cd20afc1a5068216bc03e99230122000c3e08b7305fe5eaa063c5af00fa648c0488003034a59d4c08833f0f820bfc0638b732f55031e03e91b7000659d419f86b5306a604404881a50ee22b945f48a8317aa084c3b584070d121c4c267925929562fba048c2a930ae00262d7835b017e388416e9886800716bc03e80032712) (q (ReplayFast.packedGroup 6 0x847f343c78066036401e85bf0b7a1f3c43e83bd09f6372c0bf80a68763009c0128d552bde33020d1c38108fe54040d1400183d200021c2c0831afa033c69a80d9007a32bc02a83dd1b760e0423f95010346359c1c288232639068eb4385fb03464dd42e143858b8216f41c2420b810635f40678d350202082c6e7820d04110e160e7827304ea36cc0bd8ce4841707941f580011ace07fc104c36f1b2d000606c803d000233940bd80a786da36ca000c0310b8216f413a81cf1046209c3e787f50002029a067c3f525e603bc080967d1a3e07940418d7d0b8216f40b281631b66339406782792bee1fd44138875039e359c0ff86d31b2e0e146e740838106040a060c2090719020e04183f500a713d4078803d017a021c02d8fbf1b2e373c0f282031ace35540298dc30e760fac2a983848107020c060810309ea34d46df8dc302230f9c06d97348183020c69a92e31b2e36fc1fb80c11b9e082c3dc809519ca03a466081030b7e13d428b851b1b9636ec7e887fb2ce5030606d81f902223554101805b01d2330401280c0822307e401380c18222040a041d2e31b2e03046e183f70396020c1bb8dcf11fe080c6b38d550206014e01385bd0b76014c08881d11105030607692e31b2e36fc01e85c10b7a0f9c1d88fbf00b6359c0f2820b040600c46e78d55070a009c46d88c3117a015c4118cc501a2073c6608ce504da01dc0b180c087630f9c2df85bd07f20fb46e78dbb070a236c43e83bd2e0e13d4b3f8dca871b0fd40788b0a870f082c04a43858b7a16ec39d81f907d6188a1bfc5bf0b760e621bbc1fd0105044628d8dbb006600f402983df2d2503fe06d80d91b7e35f40fe820e80a716fc2de84f50a3636ec1ef83bc807b00f469a81071a06043c6e180530b7e16f42dd81031d8a13d42748dbb2d1236da01ec1370096014c2df8d1f007a365c08881091b86340c78f81010206372c0b184f50a3633946dd804588da03fa01ecd1f0096011401e85c10b7e052c0a38dc7198201ac1bf8d03021603d41bb8dc286ff051c66081011452058c6d98ce525c6379c6be8d55047657421bbc7c90fce593418fc4e91b6d0aae03582a7828e330214dc071052f04dc68f428daaba4fea137c69d0d3e30f2052c26f16ce09bc6068c2d014a19bcc7b87071a7624648c9828d1912626caab8bba851b60446278c4532363182137c2a9014a19bc1378c010d3e0a5c49088e3051a1b1214bce45167d0a36b4c8c0109521a7cbb68bd3132e26643378b9506820a9c4328cff167d09be154976d014a19bcc7b826f134a2f644d3828d1242246449188e3115a472443582972d3212b414d82a706822e7a153c37106ea043416d968e85371a7434d8493185660441ad8c4f29fa308c5c18c24852f1b1432792c1173d0a367228b4884df0aa494588f50fa265fc9a98e4512de2d8c60d8238814b5db4c7b84b9055230446438bf530fa30c4945876d11ee23cc44580a5190e30443e187c70e5a60446279813189231942c684c7189a0ecc1db8c8116d64fcc63c8bc3177d029615498f7190e4a2c479888b2eda2fd41368237227a094c13780a5051a0e348aa858d068a5384647426f9d3e1244781423f858a64b40fe95e0843b1a6caa741c981b6118c00241c380d6035c4464169868a085cc3140f386d208fa05bc34105ee6002044c051067221041ac818b06725fd4c7b884106b22c6438985892d8e1bc4a89898325b2198432f8659058a49ec05b85850112051c14d8b19058a030c3ab8bc116da0bdc84b408982b205b40b2816925ca022401181c301e617d20e1c49b0926404486c405186725fd4028837f1306544c14b85892a261614389918f2a4e5b1c33a82c503860b3c0e48b2714fe2f1415596b883931aac3b4872524d224b4495892f109e21ac17982a7154a29d44a78a8f15520bdc99b9465080e16ec4a881c911ca132c26384cd04de08741bb87cb0ffe56ea153d269125a1aac10982a716ba2dc45a185bb1be50a9e3928478852f1da45808acb15b630544c198f70b121c9416881c31626299c2dd870903620a5c48a904d0a961e6a028d7f52a260a9c4c198f703860b140288ac314b65e0c56b4051aeae24b447193250b0a02dcbfa898331ee1624389805125b21a743ca818b30620c7c36284a125da259c05984f30a8623a42168a63160a469456442a7854e0dfe19f8840854f5fd4c7b82c5054d0c7e2c497f531ee0b1485a42a78e261624b6386f131ee544c4c181c3016e16143ca818b30620a9c474829b8a860a6c6498524854f0a9c203831f16462edcb5c8a7c863f014434e872524d218dc496892b0c16238c42786c5063e29cc5b185bb23390c7e3929747266e258c97481c714022aaa153cbaf15425d1c5ac419f8e160ce4a02407d81160e14211807d17ea067c3d0858d0f761f045f886b7302216bc5ef8bd925c263dc38e8403063e2a0459988d51226649468e8bef0c1660245f6419f8f761f045f88b8f01160d6ca7e98f717de2a045328b3280fb0dfc3bb819f0f820d945f3808b2726163c03e8bd8833f022c5f8872d0d0a1ddc35b842306b6466403e981317ce067c5ec858d054e63f42ac8bee870b0e1439696e301150e161c28bf50f8263dc2c493cd15022fb45998d1d17e10e163bb836517ce1f041c28bf517b21bfcc8d837e870b01f4045437f97be) (ReplayFast.packedGroup 6 0x4514745843101ae4be4b3c410982964b440ad8fa701ba451c8a2854d0206047c0b28baf2252050c633834f06a62f9c6508afc814f338477c404582120fec97980ef2cfa3e9c081851d0a3603748a3810102ca052c8a2811f0a9a0114894913521ea029c0e58fbf2afa452483e82e70bda2ec2084d67d1f4e040c28d913509ea03748a3913d07b6118c08081631df241cc3c0912f11825aa4271914481ff03748a3846d01fd04160a38e8a81bb03740b3810081ff3b1489a40dd81ba040a072c23706b9012687a81f10092414206fc7eb10da5a9206ed00301ba13d428b91410a4244d41ee973481bb036c06980cd227a3a2cad68ef8819f03d401780db2759029e1b480128107042402d90f5008b08140224081828e019c00980df00ee02040628393226a12148a3900301b228348a083dd0375020625c80bf0115019e1cd823700ee037c6ec90690492095c828861d2ba6502c136828b229237ac202907d225e44d40cc970329b6544202bc0a52ba5013e0a29144809343d40f581f920fa63448a4404781ae032c89e8a611df1011682881ff20fa08348a480630102004c01381e5026e051c7d38e8b1b36035468d87eb103e5c0c89780451ebe13a46809140808b28a48948273020212440b18ef88087052c8a2403d87ba0f8c89a8381225d00b63468715075e55d4957840f0b0e116495180eb07fa016a000c02d1b6e13a46e18047008a00b46db80011a0600f465785bd009e33040218d3501a60124b9a81911b760fac4088815082a0e046e781a31046229c211963f1ace14dc6aa81e70e7252646cb4043809e330414b804700860004681802f0b8216fc07a806b0f961ffc5f9404f808e0004681813d1a3e013c0a38d34808f13d4023404facde013c6d6404987ba255402b4047808a00b46db800100ce340a021c045005a36dc0008d03008e012402184e91b86146427a806789fa13fc6e585271b7501160228dc3005a0c7a022c0451a6a0004681806701ea0a5a033c0451a6a020c6728067014e04dc1558d1e80cf000468184fd00ce372a053c0011a0600bc2e085bf17e61ffc05387ca810736fc0228d350536020c053c025054d020e068802d1b6e0004681802f007a17042df87cb01061ffc22e846501fa36ec27a93e6810717042df93b080cf00b46db80011a0613d427f95fd1b7501160228dbe80af16fc2de84ff0779011606d83e7008a022c0c78531005a36dc0008d0309da5cd427a84ff018636ec2d793e6808b036c1f380011a0613c46e5402d808a370c2dd85bf005a42ba029c245093a029a022c02d0b7e16ec0228dcf07ca0e62022c02d0b7e16ec1cc85c10b7601541f083d91b7e36ec0438d7d00a634d402280ef104a597440e8d55036a08ec1534053810e35f40298ce5281a0822029c0871afa0ffc0008d0300a606349958d970fd2359a029c5c10b7a03ac66080531ace09d43c781ce80a717ec65987531ba500b643c887110564c0c01683d700aa0f841f283d91b7e373c6dd80531afa015c07280eb19ca330469e966504da09d422e89ef1acd015e0008d030b8216f40c6932b1b2e4e2c6b34053805a0f946e783e1010e36fa016c02d1a6a21c43fe80011a06019c6e1805301b2036c07f80831afa36fc6b38d1f051e0a546cb4053805221ec0338dc30002340c017803d00ae07940298d7d03ea07dc6cb88051b9d014e0008d03005e00f443d802900ae07940338dc310e6083c6df805319ca4c6c1ff8dcf193a07cc6b38d55051654ca029c0671b8621b43f5887110fa00a40678dbb00a603a42ff8cc0819f16fc2de84650775029e27f8a068107034c09e8cc080cf00a4438887b005a34d40338d1f005a34d443988130002340c09e8d711981019e3fe80011a0600bc01e85c10b7e0f0c07a8a3509ea13fc3e48dcb1b76019c038806b19ca330424780df299203140c08db3087e359c14591e51afa373c06c81f700ad014e43d88790002340c017803d0b7a16ec1f8922503ca015c06880dd19ca35f43dc8fbf017a080c6e78d671b2e07446aa40458002340c2de83e107ca0f646df8dcf1b7603bc51082892cba359c6cb81e71aa900b643880290002340c01785c10b7e051c09b8cc11a3e01ac07a87c8800300f42df85bb000236dc08184f5005a36ec7628dc307c621dc1cc402d805a04040b18ce5020613d40298dcb2cfa347c0008db70b7e0f6402280cb054d014e01680011b6e16f40b396b5020a583c6dd84f51b860f742b2887f06fd00b60008db7005a370c1f185bf0b7a16ec08184f500a65a246dd4053820634d404180d901b635f46df83ef00a5020e08184f5000236dc0168dc307c65cd469a402d820600046db85bf0b7a16ec27a851b1b760f64b4440018202020c6be80012cfa05c40164001810635f40008dcb02ce05fc016c0a71a6900060008dbf09d2370c1f380831afa00f4016816502c636cc6728279019e28da016cd1f000236fc2748dc307ce020c6be80dd007a34d4016817b19ca11a403880a9019f040c3fa84f5142500b60538d7c800300042748dc280030fd4105802d00020402016c025198203ac02d40018002373c0418d7d03ee082c0678d3501b20fd402d80e519ca00b45774001819e34d40418d7d195e0e140008d67034636ec1d883c703ea07bc6cb8d55033a17742fc868302050ec601383b11aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x206c0214049a28213d400480051ebe022c0b085ab1f4e36b4a2783d71ada44f2022c137001100f609b8fa6801f051c004d003001201dc02484f5009e44f4007912f09d2029c8a0400f809e44f40249003001201dc01e80051ebe041c0178045228213942898541228a44d4216837d001d013e02484f52006002403b803d000a3d7c083802f01d601548978029008a013c8a0854100b607943e787fd027a0ba202ac049007a0024a1685ab0115013e1f183d92282144c89a404980924504272914509d244bc801800900ee00f40028f5f020e064409e8813102e3e9c439889b009e079402a8057226a32f489e80eb07f6016a02bc05503ca00147af810707e24894a5280e901d63be4009913d0b9a10b415784b4809f400c0028f5f020e002403b819110221ff401e813d1f4e055c024914109d244bc014802f0b6e5a3c005c00b22690126801800900ee00f42988045225e13b406180490116013c2d783e7285a44f2027c0051ebe022c28c85af09fe4f9c89a4049808a44bc01e804900ae452411080eb009d015e0fb81f303da019c85d404f808a44bc02481e509da00f41fc82211bde03a4009808b03de414409e8193013a177a022d003001201dc01e80051ebe041c1c583e3008a42ec074805700d243d404088bf033644d489e84ff06fa36b4b73804f1f4d02068a481f303da4144519907c80ef036c066913d1df212140844069807a07c40f58067a0a241f4128957e808b400c06c805703ea011487a4057800a3d7c8018107005e57e4a7c404583d2599c83e403d807a050401e84ed225e3a2c022842f227a13948a083e309de137c80180d3001200147af81071f4e03d46d6806b032213d427f857f102244d4404970908fa0fbc08c8829079a0c547354045807a3a2c0028f5f2006041c0a096a11f4d00f68018e8b01a600242c680051ebe041c8a28045228205640c8808b102605dc97b8ef92d5e00f2022ce8b228a13a489784352006034c00480051ebe041c0ac81910116204c0bb92f72d563be201ec0051ebe400c0838dd700023be4737806903222044409930325ee02a4b55808d08061ab421b82130fc6224c3d3846e801f0f841ca955b10e6079444b805b096a03a415d801280130024274912f09ca58bc26e9147200600147af800f09ea140c2828501226a011406d80cd007901168a280051ebe041c0c8881110261ff497b8045027a3a2cb2b964d00165b32022c813116e20444049145228e00047d385670a9a15cc5ac8c65023a10cc482400fa00600147af80452cde003c09e8fa6808b036c06980cd227a3a2c77c80810212108c22e84812c4a44d201ed13d1df21204084400fa28a00147af9003020e3a2c6b884350829002e0028f5f09d244bc1f2914923ca5cb400d4009800a27348a09003000a3d7c0838111012644f45f983c300163e9c0a0813d228a3a2c6b880d310261054b9a92f7084610d41f5803d011a44bc8a4963f0c76366a002c103001e44bc002913d008a400c004914101b610aa002c00922820114801810f09ea003c89783e30a72229c40a8005226a015c2028abf1df1015e02b80dd228e011480180092282043c27a800f225e0f8c29c88a5116e108c2259145027a15cc7d34057808a400c0049141021e13d4007912f07c614e44519303114a001489a80ff1d16034cb2b9145147e44f402b85870809015e07f96651df1003e00291350a4601148018009228213d407f800f0846015c89e8449088a056403380c111d5019ec9f87c130e6021c9bc4057821e036c057400f800a44d41c08045200600248a0810f09ea03fc6ec80b30e2a147c033913d01b60f9c05785391146003c05680770736008c152868f05ae122c0d38057299102b6745843109da4512033c005226a0e040598715008a400c0049141021e101477c815d001f03748a380452006022c77c80cd000a44d429184f501fe4c0c43794a3015a166c7d3826d0f2a05c413187b6800b011480180092282043c06e84f501fe0ecc1ee85391146229443e92f7174e0ee4897800f023e44f40338005196e1f02033d003084611243648e8a800b047c89e84f5001245041ee80ff008a400c0878539114621f41dc837b174e44bc1df88a90286001406c80d3019a42ec74580671df1050e0f28617071a4524009963f03de414208fc4f501fe00248a083dd008a400c08780dd228e14e4451887d077e17ac5d3912f1152226c1d991fb1bb2036c0e484b303ca18548a487f92341002627a80ff0a3644d4004913d09ca13a48a29677225d00262a18045200603740a1811f01b2034c066810921763a2c77c8009010e019c8a4802d0f69050e2a1804520060434c6b411f8a3644d427a808b01fe0114801811f0322451440884e310fa2e9c897411f81fe011480180dd228e06444088817260621bc2cb854d1f4e05c40b791291df2220405683df04f2452404390ba81ff117406e91470202047c27291450206146c07f91351df2118c0bd816f227a44a40a18fa72cb60b1c2a6824d028b2ebc5f3834f18cd047e02290032282043c22e810309ea044489e810903225cd440a83eb114e452429b80870e7252649bc41099bb2036406980cd21763a2c77c80812ba6110c22685e0814f0f9cb9a404581ba451c084913d008a11a40534045826e3e9c0229141021244f41f3814b028e) (ReplayFast.packedGroup 6 0x25245508aad2e56298cc088a9b01a229f203bd1b5074a01da056c70302821c6418180ad05a60d14aa8884305c102b6c7b80e1023602b40a040e18e724a6c0708141028e0c140a18713171e0c8c46f868b32e5051e0a0986915c20384045814b171e54fc168834903a62fbc0a39262829705045c782d111be051e243892a82870504c348ae1060603840458be7277e2fbc0a381d313ae050c5c74147828203845f38b8f3096050e419898682831ce494d832881c3022c39c929b31c6169409298bf0b1a050447d83030e724a6cc7b87030286262c5fb898915022f7c38c86a90f2e03843a0892f056e0ad429a853310d65a3c1b941438e724a6c0d98328828330cc11a8bd8824332e42c480072c5d047e38d80fa823b27d4009411b8e724a6a088c3452a75042662e87c131ee2a8468e8c60820b0a0400940ff858a1bdc00940fd858a0b3207dc611043903d615c869d125a24bc471886b246a1e7c1ba837107d2036c0fc97ec81df0d1434e94c70f3255041ba837111e6103416d810d0d861b1430d85828073109401c88e881d706c48d297d104790146091805081d306dc11e40e78242026e05c809a81c346543cd404d8e4e013206fc6b72896295206ec2d30e06240a068c7030e3e0bfc1a084c7043d01f603e8ae0819f19a40fd95fb04c90336350869f158d032e35b922e81871804875836d212d0306b3381e2815f1cbc30340618c5a01843598b7b04fe0f040ec8022815b29f4c2e8a8081534ff40508cba805302a40138025015e397c0148e97015a4d7c2748763199102a60568025015e009c72f80a9049e0012056c0ad015f054400240ad804e00946f38e5e8153009400980a91cfe02b41b78e52815b052400240a9802605440a39632814f1ea426a8d08813b088c133865d08ad0196032866c81271c3c2cc84dd0ec1020e2dd870905a214ea040c1a51df501ee95783af0d1a4a0c22c83fd29e101deabf805680e30abc159929880d3104c12c40678e5a2aea031c2c502f1017e19e800480af1824ab9860280ab32548b283d922e5014e37487be809f1db4473404b869e469a023c725008d010e0508042801f018c007404980420cea023c34f128101163b589ec8087161c112403d87da1b9200fc54500b5006e1d586e90de2072c3ae400f8e2a0eb4b42970a8017041c06740098e624d82002c009007a00147af80f50086003c005912e801f003c89e8049000a3d7c274914117e609144e685272269002e00481471d1601ac012814b228a010c0028f5f01ea003c89e80ef009200bc21a801b0fd61f9c404811b0a9a451c00f914107f6016c023808303ca343c07d800b0fbd007e007913d0012051c745814b228a10d40778049000a3d7c017810b048a0f8c89a83ef08fa016c0238632803710d4007913d009200240028f5f2c9a5aac02580d51df203ec07e90bb003645044e6824502d6007c89a401b801e44f400480051ebe0fec14783770035010e007913d00121ffc97b880b008645041fd84e909ca44bc8a281471d1601ac02a964c8087002402187ff101600147af810b008a3be4027912f07c6201c455887301ea003c89e805707fa0fbc8a4913509fe014c663860f0a79015e3ff880b000a3d7c08580451df2013c89783e30052200c004800f227a03bc017805b00ae079494c4057901600240828055800a3d7c07a806b008e046c2a69146809f00147af80f5001e44f400483f5028e3a2c035804f228a046c2a68a61228d013e007913d07ea002422285f4808b002402280cb0209011603880051ebe042c40187f70ffe03d4004800f227a03bc01795f704da011485d80872292582c828820300b60fd41f7912f226a00a41be805315461f2c2f5907d032e0772022c0051ebe042c3fb8009001e44f4077963720fa28848a483eb03ee0d9c082400f809201147d3800f01920024076801301c23be40738e8b004a013c8a083e700aa11740308465226a0f34010805f00ae57dcb1b826d03b641f202bc009001e039c7458049008a3e9c06480ed0026038477c8025009e45041f3805508ba119489a93e7225e1b8c19387f280ab00147af80f529461fd44009705048a07dc0f491352292479483e404f808a3e9c004800f01c2039c3718e8b1df2128402484e909ca44bc8b194d108ba1194135913506f6598a007c0090296015477c80d1008a3e9c0028f5f228a003c8a3854d08d216e2007d14500aa3be406880451f4e01c402780051ebe13a48978057001e3a2cb2694cb111d015e00480551df2152402b969b0209015e004804f00aa3be4024845d08ca16cc2d8913502da01ea02ac04f000a3d7c0228fa701ea1284004814b228a01540b5814709d23a2c897845300d65a043f3880902361524b178e7680ab45140028f5f008a3e9c07a8009228e15340a381c31d15013e004814b22820f9c0028f5f021601147d3802f228a003c74580250862035cb3c87eb0fde229c3ef889d03ca12d402d85390a7e13fc310913507e64522024c009026e00147af8fa701ea013c024912f09ea45041f18005262e3d7a027c049225e00242728541228a013c2899135026e051c7d38e8b00d610d402380df2c99013e004803d228e13948a28049225e13d400480051ebe051c745843500d603d42a69626809313a40048105000a01248a3914109ea00247af81371f4e)) (q (ReplayFast.packedGroup 6 0x48413d4039812204e401c812302d100e6056808902d100560018039002a05045a84015800600e404587c101a263dcc0880152a7a2c8a01cc5890f76641432c803900a3280c04540398e261cb43dd8299067e4f3401c82b9016a0bd45a882df188100e60a58b52806700cc0018795007202cc5f88c4500a2260c07040b3a536055a028c05117e100e61a2808b16ce034461787c110b2213c62281d525ca2eec07c872528c900ce00180d70e2603bc019803901a202cc3e040ef8f2a260c94d80e116a25d1c5d240398f2a00e206bc7950e26014401980d10f8200e4059c58901ad00ce3ca8033057219f40568b3316b225c410b84252a8210340778b3f169200b45b14051815a0142047d29b02c101662dd80b2807363dc08d8bf6806763dc0d440038b12056c38984f531ee02b402c8003007200cc5598a8115422ab43b48723067233c40cf84c73116270c330832b125608a437986d8806700e40ad800300b202b40478c6117e232243b584c70672260c391800118ea00cc5dd408f82b6016401c800309ea023c08987230d3a48e44969325106a238c6f692350276262c07a413b8572260c0cf8111065606c4c8691a4822702b46338bf70ed6131c19c8983000231ec5e080b38e5600ca047c00300b20cfc0478bf71082022a047c33f2e8e022c4208b8e8073056c00186c702b6000c02c98f7015a00e45568c61191254dc2c881428073056c2c48059000613d4047803902c9023e16984f531ee02b43d78ab3154225244a38a7d06121c8c34e86572aa2194c26383210fe2486cb0b82f7008e22445318863113e022c108865505520aec15e81c70a126304b4785cd152a0ed423a400380b2162438998f70e5a1eec8d493cd053219d419f80910116000c17580b3011e31d2059d8f7015a16ec09d8a9514c62a845568a7d081a1a7c35f40918b120bc419c87bb279a1c4c9ad98f717e2054c5f68121172d01665b38059011f04840484059815a2d64263858916ce63dc539867d057213d4ab58b6d0e46622c01c8059125a24a459984a111c622bc19c898319e2067c3cf8b63011e196432f8b3f30e2182c3068ac9265a08a49de8b652fe610b408980b32f1216d4a01951323fe432a0adc7c101a263dc0ad8a7303160ce40ab97a71645062e3e080d102b61c4ca028a9303162d8c0c788cb1a2a2c8a0c7c7c101a22cfcc7b8a7311ee647c5a48003011505e6859836d1ff900ce3848914805f00cc017850a82eb59542cc417184060e3a061c60101860dac1b790aa82d328ec0688a1082bb1ad4220414782222aa209ccb2f01a22f8a056c13902d21e543b4808b028e63dcc718125323a634cb35832b0b1a1004056989b02e20d14184864b02ba085cbcd415d955a29cc54d8a7d152a1444391996b02ba2aaa0b8d8f7027205a408dca8117e2046c59941698116476409c8bf731ee2acc0b3cb6d02cb322415c80fb1781058659d80d117f90576333872f066625dc0e38851266d00560a0801482b71f040688b6682af1f040688b32812302d4ac5809082a72ccc5e98bed15024ce403e414b8e5a1eec385813b18e9051e2d2808a82871c8c9fc414181a21f0208dd747171d02b63e080ad16922db45998b3f02d229ca074d3632b16233206dc33f205a66241b592a52231028e0a9987b0256157c05140698af601a2047c111011e233c06d879f0c1603a408d945f18c65d1c5b2411b973e5d1c5a440e981d20d2c0a0811b125d050634e95571ef648e208dc79f0c1609b407287950f8a023c1a588370fae5d1447681c714022d22074c8cf06961a741b1892d106a5d145b240db869623cc41c88ed038e464c91c87230d3a555c08888f510625d1404780e901b62e7a074c8f323261a74aab811111ea20c4ba288cf1649036e9308b1e811f084c1a585bb0cfa1a743b4808f302e23d4479919b232620e4ca3846b0591023e109834b0b7619f434e8769011e24b4ca3845f08d2466c41d92c4811f084c905995708c20b22036c67d05721c941a486370d3a5d5c49688e3246a0fa4497886b1256213c41a97472e5201b46f6894d06ea1b4410c821505fa0bec06d82f30fb64bdc40e808f01d104465db974716c5035e15c8175022200e430582f50ebd01b615c867d0d3a1da43a1894d2eae1c941a482fd125a24ac9f7883511c6213c36686d11bda5d7c91a82f301ae3cc4036954329d10426092966a81f70bdc17240e18e62067c38585890a8609ea068c0ad0116231418180d1015a022c3818bf131ee000c5408bd9057219f468e869f023e2fb45f786af0e666024305954d171d034618180ad0116034411b80e13022615cb91953d15a903860458739015a16248ec830301a208dc00182d30eda1c0c070858501f6050408487b50236097c15c867d023e31ca0a0d2af075e32cca128e7a81f703840458713015a034411b80030d5e1ccc03b80fa81c302b418180d1046e0b4c38180e10d5e1ccc07d98090c165f2c5d2871d108a649207dc08b0e7202b48ec830301a20b4c3b6810901f6046e3818c4518ea1c74263942281f7034468e97a7176d0386056808b01a208dc00187390b121c4c5de91d90606085c3b683150e06609c070835b061a2ea407d8c7d185a31141c883b721ed03ee15c867d2f4e03ec5dc40e195fa2bc45848afb15da1bd458340d1815a022cc7b91d9128e) (q (ReplayFast.packedGroup 6 0x1cb43d986b50b0e19bc026816302df30b40b78925173d05e650c8b4882df234c3e889d91691058e2b088d30fa21dfa026c5870cde010439687b30d6a50f42c6860b02020edc026800d0c1a019c3ad8c090dfa4ae4626404d8e5a1ecc35a80410202182ca1e93b90a6201340c28c608203182c616800d0c1a019c61440c180821cb43d986b50cb250f42c686d5259a03040068b0715e20edc080856111a6236445787d111263134576816329c605bcc7e91770af62bf20b7c0410182003439686d50f6619643338165259a2c1c35a8af10202158446988c90fa250f42c683b711b2224c6268aed0d3219e491588f70d8212840b78b050ade01ea0b7d4070e0a5e3ca91416382ca019c8bd8b0532b6243a080c60b0c1a019c58240c18e5a1b545844041a87a16b40454031820201040b1817b00621ec4060403180620104080817b2106058c7e7836b06da41c49719066820304040204075a02216c488d406b80d601d4120410f86aa0a12083c6790a8600243b186fd0c1665fc92088dc81b31c140d882f881ab31f461681c3155a31845b3871b0dfe0b4c0e6409d853629f2046c29701a100e60f58012804b023401280390186379c1308f13093229f417696671f8d023600281eb018600e40128fd5000a390c06a87390eaa1d5c800817907d6040404e8ec302de3e0c0358de71f7208ec04687eb103e0564b338fc709da5c0c7fb409d83ee574413c8d3d046e0ae411d87f51f7221d415a8624804b00e41b68e6701a6009400280c3013a599ca489065217200c40f6830d02061ce43ab84f502f2043ca37409d80720db400280c31e6a524485c810700720db473380d30322205c40a8025000a030cce481791a02582c0f281ed206e4194abf9201013a1a3c73640399fea030c85580d91d02001401282b300723d6cce791250e9e1d5489381f715dd00e600280c300726724892403981863fd485582b31d02009400280d9021e09fc39c8755224e07dc1f582af057200e4a4a82b58b9655a2157c02507d6043c15742b38062599c83a42af92924732155c67131550a9e03b917e852f0a5c545429b868e0d2453642998116476455042978ae22a8214acb3f0ae22d62147d2e326c50a2631883a12add03ce8d98921123e246441a8847239203cca9b4281869a263c16a427794622fba06fc0df084d0846399872d0f821bc404583c5302a04c41ac8123066a08441448281065e0524529830d04ee14d414787a11f3e27cc7f990ff2bfe0d1c2e68ef2851f1cb4045828b82460d640f5830e85031cb43e087330de2022c0988359078a60540919471066a294c108828905160a040dd8aa117922bf2145c19d160e2f24555428184ee131c3b587330e5a1f04378808b02620f14c0a835902460cd410882890b7a0a044858b4885031cd4396808b14a60c341e282770e661b841db804d0ade2ef4140910c8513068c5dc8baf173e29f4343983933150a162bf808e85031cb40f5427f861a030a13bc73504ee2a6c13dd815011509de13b87350e5a0d445d28afb031e2f4493b42778de24edc09f947081e7085c34380f31a9509d616897e484df2b441a58b9a84d70d5402f426783d200120a9cc611096311200ac153002a050a070c1ff05b902a634f932511c6174c36097d30356128415480a8816b29f40a080e1016a361c06b4003800609ba131c0031ab1097e001844e822b000c08a425980060c5a12bc00315e502c600180b084a3000c575424d80061bb2124c00310b909160018276847b000c14242358006313a114c003162d08960018c9e8443000c573421f800661f210ec00316dd08660018382842b000c73b420f80065b0a105c003170908260018b1a83ff000c53541f980064db20fac0030ec907c6001936883df000c9b241eb80061f1a0f4c0030f79079e0018c7883c7000c5e541dd80062e4a0edc003176907660018bac83a3000c58141cf80062b320e5c00317b907260018b4c8387000c64341bb800631920dbc003139106d600189c68367000c5f241a980062ce20d3c00317d506960018c688347000c5df419f80062daa0cec0031901066e0018c8e8333000c5d0419780062f3a0c9c00317e9063e0018c488317000c5e64169800630420b3c003186105960018b0c82c3000c61b415b80062bd20abc0031639054e0018c5a8297000c6534143800630f20a0c003158104ee0018c268273000c19e412d80062caa090c003170d046e0018b568227000c5af40f9800629da07ac00316f903be0018aa681c3000c54f40d780062a62068c003156102d60018ab88167000c34b40ad80062c52048c0031869023e1188243083a107c011408986ca01de00187c2808b131c356858f008a1b3436d855c80bf000c02f406382ee37ea028c71500ed00e682490ab04763a02019c0030f86018a00ac003163a2f3c4bf8ca68007005406887c10066000c3dd80390cb2014201cc0330f7646a200ad8f7002a29ca001c003002a63dc54d4033802a000cc7b8a9b002a63dc01987c101a229ca019c08b00660054c7b876f0ff200e453982cf15022ab40ea869d25ca03e422a8a7c806754b400ac003006600540b38c4b011e2fdc01cc7130b12150c9ee80ad130603840968088802b000c00a8039012202cc2c2833902ad02ce04887350b121c4c3e0815701a2260c19c8b671b12) (ReplayFast.packedGroup 6 0x2b7453680c5159d009601280c106ae010419b804d045a02c435b8025011608fcc0880370246040cc17403786ae01340f5808b016200940168041197205dc0e2947125c65faa011c2d7004500960458037008a0f14098981509720164976821d004a615c86b40258262011401b8059043a0f149768359004a60540a7985701aa00e202cc359006e0f1402680b100f607ac0b580c2806f00dc1ab808b024651c43748231005a010465c809b052500de02c8131082602ecb8d858102560cdc2d18037014e0b1408e405981160d6402e80cb008a0594022876715f62bf45318123098e2b54564823100b227ac58240c3818604c404540c3819601143ba80e30ade085410e86b7045a048c11880cf28e201ec05c80c281c70174022802d0116038c07e8645123222b45788c251802308c5c180b081fb022c0b380e380ba032c01680e301aa0ae4068802d1542191448c88ad31fa2a6a071c02d0a22129410f8c07180a368c47740d58972010409180cf02aa435a067c01900ba032c016804119720b14a3892e302065fac0e2982e80bb022cb3a805c81970cdc02040c58e0e5fc2061c0230dd200b40939443074e0a4c1cf8218808355e40168025019e0cc4197866904661ba404589ff001a0a4a012d579008a1dd402080cf1952520c19892e31446198433482332c961e443398025078a4bb406290b11d064a9c2488ef4804b06540124041aaf2011401680cb0972038c06180d5195251d4a4182c525da07ac858918d27aa010206ac4b9005a048cb3e8c990c7d030e071802d04ba03540fe82010be200140f5804102465ac406140419952520c020832f1c9216b400697ea81c70114045812319522b5206ac1df019f048c04540cb878a022a060c27b0589011601682b10196022c09883c5005a0304c0a81eb00ba033c5178045173e282c5a440cf94fa282c5394045881a19e43b386a1042622d40678b5116462d8c3958853008a2d9494880a2819f084c35087071432282cb6c81170c162edc25281ab2fd22e52065c08b042200b4c0a80d1033e068c10982f70d4e0d1ca0c819d10d21abcbd840c1805a001419b80ab84da03f2051c295033d027e37f825e81031dc40ae407f866e028a03dc357019500c6018868080e31ca4416406986921fc2016cb6703861c1c016891f108e09d45dd402d838600b43bd40678ece46cc3f2891880bb16b4c1a828b0d5e1c3c2a18cb724064f740aa8d8880ab0cdc028c077000900b60e1867f0cde00b463a40378256090a016c02d00b6015402e93b3236a4abc10383af0e2a108c1d2957302a6019c31e85eb00a216c40f4917922d631c408193e5006d014639986af00a1019e8da92af040e06f402a805d27661f041d783fd0c52161c229813d02a2544c06a8bf080bb017402dd1b50372016a02ecaad00ba46d49578e5900d24a4402a860b0386019c5a98b5d16f22d2c20685bd0ac21a9450b88d302465d546b78aca80cf46d40d581c30e0e46cc48f884705c60b445dd405da5220154957860b038601745f78b3517c22a0c5ed85610e0e0a3202ec06925220154957860b236a06ac0e1876700ba1a1c10b806716a62d745bc8b4b0b7a1a942b0840d2375019e34391b503561c1c16984d080bb070c53a8ab7152e2a7438382d305c64bac2b0405580aa1dd426792af236a1c544ee81330a8617cc72c944480ab133c02a405b80ba161c18d807a80ab1c548da92af075e161c4ee820707fe150c2f9805b0e6e027c5078174809b084492f404184224eea00cc01900821cb43d986b50daa4b3402a80131e2a0b147c283d300ce01340458c2315f66054040834317bd019e00c8041001a311202ac0190082311400c80410e5a1b541588afa809b038ca76402997862ee200cd2cd003231f4020800d0e5a30849668019033a31f4020800d0e5a1ecc35a80c10cce196404596b700525b5445940299856317cc7e856f04c61c3cc9f807b0eb64f041d483fd08a1006606080410e5a1ecc35a8699287a163436a92cd0032070c0b3800d076e00a48a8804d0c16158446c922b112623dc51580d100aa1b0c323847504fa040202ac6b50cb209cc13c90891dfe39e4067404da2f6019c017c60d03cd00a602081c3001a1cb43d986b50cb21b54966960707aa0f4ca71802105121d8cbc081e70c1a277a00cc0410e5a1ecc35a92cd0032538c0b140198032030439687b30d6a00a40bc8c2c80530104396804d0ade01fc966943d0b1a1ecc00c812f02de6204387875b0e4e030433386590ee21ce41db856122a245cc46c922b114223dc05584c50df2142c017810b22e615bc01484e100aa457c29f88a9114e20540bd83fd22e21144216866f181a01c4be9417b841a06340af80c90322408a055c20d0e1e184c27980ab07f24224139827d00264c6c77f416f830a50f2097c72d327d01fe00c80c100821cb43d986b50daa4b340068c2d076e45448bd874d07fe01fc080d88f2111006606080410e5a1ecc35a92cd0c1604041db816322a20064906800d0ee21cb435a860b02c619643a8935700fe422405581fb025e17a482c8ca322bd01fe139827d002601fc77f40198c1600620b1d35707a5013606080410e5a1ecc35a86d5259a01348ab81630c1604041db91772c0e0f541968f0700421d8c13e97812125058e8c394e322ee0edc0b7404d8182)))) (q (q (ReplayFast.packedGroup 6 0x2f4c3838041958a0a544b589690639007600e9811180a08d40128bd3180e62d45ca401d8e0e2cfa00bc02d0082005c045879500ee015a00bc08b00821e5403b8043009e005c00e40438f2a01dc021808b02d2018427386790d3a0104bb696bf28420174392872305524b8c5cc81071809010e020808b024601843ca804300ee018c19f919f046202cc032804f858a013a030c061011501ae1a5803880c305a4031833f00824b3c09182310f2a0184035807705860174154806f0c1615ac004808c80df048c11892cf2e225d541169919144a196432f80231a8202e4484990080d7018c2e581690f2a09bc036809c80c31c540918231259e0182031c01d0115018614e806f06610076020879500ee0074020879500ee015c031815500c1018e3ca805080c31e5403b804100ba07848ab8097011901763ca80770209015e091857f2cd6023c03f835503c2013e52f801280870c1c6034041972a2f4c0b49211167d00f625c821f22a900be0b5816d0545009e3b886b70b9d0086017819c803f1ccc02b401d866e001200bc33f259e53fa005c0a10b0e009c38780170016007400f838b0876114cac3807732861d6a00fc01d00160aa411380410cee007c3058a41035204841a288dd0c6e23dc36588bb0ba1007e013800b00420afc160801f007900860058017004e1c3c0108043000e33e2010c01d00160aa411380410b0e028434a860b010e4ff4200979f15ee0082021c027007b002c00b870f25c61d8200ec0430016091c1548017044e009c020870f0b0e02843b881270102007478a80cd007a0e2c7c293fd25c610043b0860b004100f6229944301e2021c05e8092804319dc2dd8a410d8606a40e7804f11e50076021800b048e02040138127002e1c3c05082bf058200741858760803b161ca12838708a5002e0058017008219dc013805b0b0e028434a803d044606bc359826503820e3c0d5920100420074557860300c2182c02e838b079e175445d88f700c61dc4b24893b0241018e3fc85d880bb161c050843b141e1fe402b403d8016005c021802700821c3c02d858701421a5402e9201049600f4713843b08b2283cabd86091a86068428793dc807b06ac387838b079e073c1588013000e018c035860b2f1202bc33287f9007901ae33b85d52a62607a031c38f1bee18ba02ec58701420172005c5870142002c02ec9110bb60e8c1524007800e01da005c0a10b0e016c0058017004e1c3c02e812700c5017601380170142161c02d805d0017081ca72800b012a0ff422940639bce1d8202ec70f00ee4d7200bc227004e028434a86ef0e5a1cbc02e82a900c66474a04939b08260ab4a088017025217141b096fb04ca31ac35d406380ba0aa4013872f0e5a016c2c380a10d2a01dc03181bf02fa0ea415282651bce002c3b14063804e1cc4396822700ee017415486eb00861d2c0a496132ad6196c2d8936680bb010c0a480270e5e1cb402182270082016c050823700ee004c127805d0a8a1d2c3a3823930860d7c8e990851d1e43fc809915920a60434069861b1ab90176397858702fa0ea497192dd0ec5010e01380510e1e016c050872d024e010c02e8261171608143b040438086161c09381bf0e5a028407680df0ee2016c2c38695026e0a941349201040605c416584e108a65b4c18840438b0e049c0df872d0ee2089c02d80a10d2a056402182a504d252ec040920102e200742e384e1026a389c2298f8500c6604a020c05b16c5009e02d8b630cee2da430c805b013e161c05080412796174c1c581ab08a6244425082a90c8223dc47a88cb0fa2009a020c6770c3222ec992891f1226009e3bd95cf0259006e00d82250296048499e819680370ac4007c69d1f664c9a005c2070c71002611b82b90026039404b833f001604fc971805f045a022c00483348017025c19f82370572004c971805f004a039418a8a531b5e36ac04581232eaa3e7c11882cf0de201e4823800b06921f0400781210586319c3818dab1b5e09d4421814902aa345c2a780da801f1c7c0138a53057219f4020896f123a248448f8923106a211c465890310d6345439f80f706f2182c0f9861f19c601ac08c880b04ea25e45bf8b77001e1f6c359860301923efa005c2370572004c9718a5300be039404b808b02465d5403c9047059e0094060808b14a60cfc005818b025a349c00d811080171a74013823700be03940919755059e294c15c801325c63e7c6d58daf0cfa01044b795632db2247c49183e903e621ac1bc800b1e9e040c06387dd16d22c8438c822f2d7d030659687dd032d025e11b80e50572004c04592e300be0d5487f812314a60024baa401b846e0014ba382b900264b8c02f80e50cfa1a7419f808b02465d5437486f100f20024529818b0e061c64aa7811f0c16078c9f485e30bce1acc32f83a707da180c0118fbf012e3502004c6e90012014c00d8103038a060a05dc07700bd02c68148f031ef23eb422d84d6814f1a74b8c837506e218dc362810d05b61fb203dc1ff02ca03440c981a30436268433e82810339017634a80a10b0e32ac9a14059866e099a026cb8d164233ec5d1404582260bdc0ed4041b316061a01cc037024600948cf802d00ee03945314037806e009419f8039066e00b403b803301ca29644588a7c807300940284037804a0cfc016805502ae) (q (ReplayFast.packedGroup 6 0x238c8d799392c3e005c0ee8227006500a6000812d0562009401e800d0d5e07742c397230052082c0e381bf003d00ae1a1821b125a24a447191af32724704033402984360d0c015883b235e47040cf4007868a0c24448872500d251944c9966e800300ec01b997f1242238c00080391232464c00397570052017433c804d3086652c2f786fa809b000401b997f124200ec48c9193000e5d5c4718039009a0c945c7404d800201ac00b8587006e65fc4908679007624648c980072eae016c5db80a90c16186402e802911c600e402a86fb009a2eccc58873703aa0184972406b80ba00ec01b800732fe24648c9975724ae2eba030d667013100e6113976d002e64e401c4055b2fe24648c9975700aa2fbc1928bb080ab65fc48c91930cf24adc93285930289001e0038029006e65fc48f884704ea2f02003c02916d9000601b997f1232464c01d802900ba0004633975714fa65fc48c91932eae24844718835264a1a7c15c96d92ac6647c250860b002e4abc2c3814701d62c82000c055024600dccbf8919232600ec000925732965d5c00b833f00ca08c4c7f97f3013629f43748293000e0022000c03b081a015401b997f124200a45598001001200a403b4001afe600040c4803880ab00a405d4037805200dc05d803b00aa00a4383806100cf002c00b4061a4ae2db201bc05500761a7c01b976d044e00e400b82b1094a15c41ce40378076015438387050052018400b8037028e2dda030c69f094a15c492b8a8514f100de0918029236a4abc4f58e59046263fc01b8077015501563838705007600a402e8c6700c22cc45909757125a238c02a8a71323e01b202ac02900a90186382870716b625bc36886cb0dfa1a7c33c8429091a0d1442a955114e248e432a888711e6002c347892d002e22442528a1d092211cc238858d0b2a0ecc65b8b4e807700a402e803b18ce1a7403b805100c21b2c383800914e20cdc0058b3101461df2030c06b0052014403b805d0076319c33c997f1242246490591932eae018403280ff24722a1c93283370e46019c0379261038e2b4c01586fa80df54fc2148af880c30174014803b18ce65fc48c91932eae01ac030802900a201dc02e803b18ce1084bb6800914f90186cbf891923265d5c91c872300c2074c5d1406b80ba00a401d8c6700d665fc48c91932eae2e72035c707168d019e57f842917dd01960358172808f0aa4c70804680c319e4b949265176100ee01d802900c2018c028807700120194bb68a73156626b453e4065805200ec5fb8b331c8a24648c99757171d018e01c8ae080c3014403b80ab066e2ccc5058b8e807700a402880770cf20c5401d800900be0184c218063085262a2031cac9161e484456a406184da02fc02780170ae2015e0a8805709220554751405782aa3c1a027c26d0142335c32d403b96920b4c3d282f7173d00a602e8025022a00a401d8b4917b21c1c72282d3123247240d68af13022308cc5a8b9e807704546124029804a0174014803b00ae247c48c8923009e211c8e4886b002e028434a8b5917ce1c1c16981ad15fa088c05b8bae80af39145ac404f804a248448f88e3109e4a2cc9c82a900fa2d6457e86b706b660441118baf053e30fc1a0804e80771a7c012876700be04e414c81eb00020ae45ac8be70e0e46cc07980d9042e558c49081ab18ba624430597e9002d00a634f80250ece10340148e450c8a10e4cbf85710d9a005c5998b6300b64abc539860b0fb100a6206869f004a19e43b38921005204e400088e50076015c148821714c5015e5708213150100ee33c840d0d3e1d9c4728025302200ec5408b3317be1c1c2638067171d00ee10b8a9b14e6131c383864314f900a6490803b002e0284014403b846e238c4488889081a1a7c33c84a532721a8c2b896e9087a182c1c5849108e611c42c683b3304200ec35b835b00c2538201dcb070faa00ec3e09581160900a60058695124621ac48c91c9123e211c01286790052604402b402980161c1c34a892310d6247c42380250cf200a45ef829115f6088c05b8ba48053002c34a892310d624648e4891f108e10340128679098e163c014805780ae2b541488b8e8053016c49088e3123e1a7c33c87670d6e0d6c11188d700c600a4639406386b61adc3b8873304560b62030d90b03d5017602e8061004a0152030d91d23b201842bf8017094a0494c369877178e1434c388cfb184501868ec805100ee0174c8e812500c2018c2bf966b071245f2031c2b1055201dc092856f30da596cb3584b90ce2199c031915506da610c017902880c704942a4818102fe05b40584061824a19e4009824704aa0184180839d0d8a1c1c2b788f511e6596c5998b6d235e464c2c6995480c364743b986990b8610640528af680bb0174044805e80bb049401280770156043c01c40578e0e282c57097bd016d013e39597988087066c01ec3650376068c00b804300fa00f40f5816506821adc3968017011604541ad9813043e12e40b38ddf0d3e29440688223014a0a7c017966714ad010e0d181930562096c0cf403d8346064c021808b022a05941ad83410079010e00b808b022a087c25c81930d42101c33d8e050d7d01062018407027500761869114802f05a400e801718250076016808b23b20074021997f123247240128bd30082587c5764043804a) (ReplayFast.packedGroup 5 0x161c2008647022a0004113831b001610ec9fe822100ee0ea425084b7003a003c1588164801f128400980871f7e2804466800f0036055a00ec64d0c8e195400e86c511ea46bc8e08192803b0ac410481572a3a02b200cc1eb0002007420081090082005c00f805f004e006200ec1eb0002000c105830d003a07ac000801f0452017c88e805b0c69007e073858700e663fa00cc245047a10341284007b02201dc0744003800600d4006800100ee001c00c801d843e12e4105801c803301dc0008423323a161c2d89011230a007c153801903ca385c0eb918300620f9c0b381b5031e15e43e084ab117214d43ef401980ee006200fc077200e00661898a5300e9001e00680030002001cc8e929103e2059c0cf818f033606ec0f39249098e24ac5e181a2800f003403b86dd006a06bc0af830b0002087c25c902909125c04052826a8007000400680350032630c27a8003033e066c0d181f52eae5d1c49580d1109e5db40c98007009500660e4819902865d5c16882f706925d1c49580d7108e213cbb682ef04a2071c13a92db0e12024200ac1a92eda5fcc00480f8801b0054000801f001a1cccb718164801b007c00a802b000205940068001004a00f42c3835b2dc60064370817d0452082c1868bbd07520ebc8e8911c803f0004012803d0b0e0054015800d03d606fc8ec81f9006a1adc1ad81930346067c0c781bb06820bdc39584c700424a4400f81e7038e020a010c18f02ce07ac3878587177a06741db912121ee04e43aa805b0042453a01ac01500020592015c0013022059200ac001056200540128037033d005600a802b04da000403b8033006a0ac41478012806b01640c9402b802a630c158826d000201dc019802b2e565c8c17a93630f8100ae1a181210392044c015994a80530d2c931892d11c609b400080390065005602680290562000402a803b002a00d409081c90236361c07a401584ae078c0cb81d9033216f46e6876906960924a618015125a1af48f58a7c806b0d1c02e80b5002a05840a1803524c5017617b82d1068e1a84ba380710295005613682b1044e00e400b88f70cf61294915800f002900ee1368259039600ec0ee405584ae09b418a825904b6195c0cb404d8052000401282b104da00dc12c403b84b609dc0d940378326096c0d14029805209b40008037004a00f439986af00f60ac4000800b04b6064a01bc029068e09b401b81eb14a60c3405590ff00b20d7a01bc029068e0ac413680010e5e01dc019801312024b8c7c2920d0c1600dc17b8075222a647410f40378242046c0058723041e18da014c26d000207640cc812d0052065c924892d1252))) (q (ReplayFast.packedGroup 4 0x19408a80770002038400b867b033e05941588013034600dc971872500b2518c4f18052800b045403b94bd00020024bb682230036010c34e8193000a044c02281db008e585a002c001022a01dc004801b2eda010ca5e80bf002e064c1a2867b0d3a088c35c81f108ba00142c685ab0f3a24b449588e3109e003c36282a93182071c0cf980d0345003e34e83450b1a1e74497886b1256227c49688e3002e00fc25684af033e0b4c0da818f0c961c8c26380a701ba142415482bb005e1f84b4787cf252a01a4b678ece800b000400d976d00860d1434e8237017e09b408a8077033e001402b80150f3a3c24007892b092212844278ea503464a14c068253038e0aaa00ac54d0096068a007c23704da01dc1538f0909223a943c8814d04a64d9a004c1150002017c18a97f32462005400482a902820a8453e400b822a52f4000864d0016003c03b805f062a5fcc918801500120aa40a0961714f9003e32686550036005c203800e803708dc05f811500ee013a007d76d022a000463381a72436076a005c64d0c8e195408a94bd0002002c00b8407081209340e8811318ce0d2c00780ef0036069c16997231bfa1e641418085021a2a34296401b9c0e0454a5e800103a20934a3181db0de2008c35380490349003e000974703b5002e08a80010066) (q (ReplayFast.packedGroup 3 0x674390800d05a60d14aa880510cae218c4798165014e001c0f7818f00164f0a006c00100060674004819b033e064c01481a300c65d1cbb680d0800f0014008800700310026002800123b2003c0064003800a000c20080010212010400b85870c8e004c0e48009028600940e5801501ae009c9fe815b09420e5a00ac001000a00940e581c9057203ec0cc4009800200140e484010212010400b81f50016072c113800880270004002800308020424007c40d0375002e326865505a60d141388318801307240cc974701ad001608a80010336045403b8001000a038400580090636089c0b281e7032619dc1434009800a) (ReplayFast.packedGroup 0 0x5a022c002800102ce000c0028001001206d40db819f0336)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36878 : (runProg 6 (evenMask 217) (s36878,get4 s36878 0) p36878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h48 h64 h74 h78 h91 h96 h106 h112 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s36878 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3425,(R Z7451 u30 30),(R u1 Z4 1)⟩,⟨(R u68 Z1006 68),(R Z4928 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,(R (R Z5656 u48 48) u112 112),Z1871,Z1871⟩,⟨Z2660,Z6662,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z213 65),Z3647,Z7599,(R u65 Z213 65)⟩,⟨Z1153,(R (R Z5108 u48 48) u112 112),Z1153,Z1153⟩,⟨Z2010,(R (R Z5845 u48 48) u112 112),Z2010,Z2010⟩,⟨(R u53 Z2759 53),(R Z6839 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u91 91),Z3835,Z7705,(R (R (R Z540 u73 73) u76 76) u91 91)⟩,⟨(R u32 Z1406 32),(R Z5288 u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2202,Z6190,Z2202,Z2202⟩,⟨(R u57 Z2948 57),Z7023,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z751,(R (R Z4356 u91 91) u120 120),(R Z7842 u64 64),Z751⟩,⟨(R u65 Z1689 65),(R (R Z5412 u90 90) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u78 Z2383 78),Z6458,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3183 u30 30),Z7293,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3495,Z7472,(R u65 Z33 65)⟩,⟨Z1044,(R (R Z4960 u15 15) u91 91),Z1044,Z1044⟩,⟨Z1919,Z5707,Z1919,Z1919⟩,⟨Z2684,Z6749,Z2684,Z2684⟩⟩,⟨⟨(R u78 Z274 78),Z3722,Z7638,(R u78 Z274 78)⟩,⟨Z1178,(R (R Z5165 u48 48) u112 112),Z1178,Z1178⟩,⟨Z2030,(R Z5864 u120 120),Z2030,Z2030⟩,⟨(R u53 Z2810 53),(R Z6877 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z627 78),Z3877,(R Z7734 u30 30),(R u78 Z627 78)⟩,⟨Z1473,(R (R Z5319 u90 90) u91 91),Z1473,Z1473⟩,⟨Z2233,(R Z6254 u30 30),Z2233,Z2233⟩,⟨(R u57 Z3010 57),Z7200,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4499 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1741,(R Z5462 u91 91),Z1741,Z1741⟩,⟨Z2440,Z6510,Z2440,Z2440⟩,⟨Z3243,(R Z7354 u30 30),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3543,Z7516,(R u4 Z147 4)⟩,⟨(R Z1100 u30 30),(R Z5031 u15 15),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1951,(R (R Z5796 u48 48) u112 112),Z1951,Z1951⟩,⟨(R u53 Z2721 53),Z6782,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z328,Z3754,Z7658,Z328⟩,⟨Z1211,Z5192,Z1211,Z1211⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5989 u30 30),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R Z2880 u64 64),Z6935,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 (R u74 Z685 74) 78),Z4143,(R (R Z7762 u30 30) u64 64),(R u78 (R u74 Z685 74) 78)⟩,⟨(R u32 Z1554 32),(R Z5357 u90 90),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u106 Z2270 106),Z6326,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3075 u64 64),(R Z7237 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R (R Z4656 u48 48) u112 112),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨Z1794,(R (R (R Z5493 u48 48) u91 91) u112 112),Z1794,Z1794⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6546 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R (R Z3313 u96 96) u112 112),Z7405,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3613,Z7562,(R u68 Z170 68)⟩,⟨Z1123,Z5065,Z1123,Z1123⟩,⟨Z1981,(R (R (R Z5819 u48 48) u112 112) u120 120),Z1981,Z1981⟩,⟨(R u117 Z2741 117),Z6810,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3797,Z7683,(R u68 Z365 68)⟩,⟨(R (R Z1311 u10 10) u30 30),(R (R Z5228 u48 48) u112 112),(R (R Z1311 u10 10) u30 30),(R (R Z1311 u10 10) u30 30)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6054,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u121 Z2930 121),Z6978,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z735,Z4236,Z7806,Z735⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5396 u90 90),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2334,(R Z6398 u64 64),Z2334,Z2334⟩,⟨Z3102,Z7259,Z3102,Z3102⟩⟩,⟨⟨(R Z968 u91 91),(R Z4904 u15 15),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1831 4),(R Z5555 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2607,Z6578,Z2607,Z2607⟩,⟨Z3355,Z7432,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3441,Z7455,(R u1 Z11 1)⟩,⟨(R u68 Z1013 68),(R (R Z4933 u15 15) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1881 53),(R (R Z5687 u48 48) u112 112),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2665,Z6678,Z2665,Z2665⟩⟩,⟨⟨Z225,Z3675,(R Z7617 u64 64),Z225⟩,⟨Z1160,Z5130,Z1160,Z1160⟩,⟨Z2014,(R (R (R Z5849 u48 48) u112 112) u120 120),Z2014,Z2014⟩,⟨(R u53 Z2763 53),(R Z6846 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3854,Z7712,(R u4 Z554 4)⟩,⟨Z1418,(R (R (R Z5294 u48 48) u112 112) u120 120),Z1418,Z1418⟩,⟨Z2212,Z6206,Z2212,Z2212⟩,⟨(R u57 Z2955 57),(R Z7035 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z755,(R (R Z4393 u48 48) u112 112),(R Z7852 u64 64),Z755⟩,⟨Z1706,(R Z5419 u91 91),Z1706,Z1706⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6474,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3200,Z7301,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3503,(R Z7478 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4978 u15 15),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1931,(R (R Z5732 u48 48) u112 112),Z1931,Z1931⟩,⟨Z2695,Z6756,Z2695,Z2695⟩⟩,⟨⟨(R Z303 u15 15),Z3729,(R Z7642 u64 64),(R Z303 u15 15)⟩,⟨Z1182,(R (R Z5172 u48 48) u112 112),Z1182,Z1182⟩,⟨Z2036,(R Z5869 u120 120),Z2036,Z2036⟩,⟨(R u53 Z2820 53),Z6902,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3882,(R (R Z7740 u30 30) u64 64),(R u78 Z634 78)⟩,⟨Z1479,(R (R Z5324 u90 90) u91 91),Z1479,Z1479⟩,⟨Z2238,Z6278,Z2238,Z2238⟩,⟨(R u57 Z3014 57),(R Z7217 u30 30),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z859,(R (R Z4528 u48 48) u112 112),Z859,Z859⟩,⟨(R u106 Z1749 106),(R Z5476 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2444,Z6526,Z2444,Z2444⟩,⟨Z3247,Z7375,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3568,(R Z7522 u30 30),(R u4 Z151 4)⟩,⟨Z1105,(R (R (R (R Z5038 u15 15) u48 48) u112 112) u120 120),Z1105,Z1105⟩,⟨Z1963,(R (R Z5800 u48 48) u112 112),Z1963,Z1963⟩,⟨(R u53 Z2725 53),Z6786,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z334,Z3776,Z7663,Z334⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5201 u48 48) u90 90) u112 112),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u57 Z2097 57),Z6002,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2885 u64 64),Z6940,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R (R Z4163 u48 48) u112 112),(R (R Z7768 u30 30) u64 64),(R u78 (R u74 Z690 74) 78)⟩,⟨(R u32 Z1560 32),(R (R (R Z5366 u48 48) u90 90) u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2295,Z6342,Z2295,Z2295⟩,⟨Z3087,Z7244,Z3087,Z3087⟩⟩,⟨⟨Z928,(R (R Z4667 u48 48) u112 112),Z928,Z928⟩,⟨Z1805,(R Z5500 u91 91),Z1805,Z1805⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6554 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3317,Z7414,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3617,Z7576,(R u1 Z176 1)⟩,⟨Z1127,Z5070,Z1127,Z1127⟩,⟨Z1986,Z5830,Z1986,Z1986⟩,⟨(R u117 Z2745 117),Z6821,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3803,(R Z7687 u64 64),(R u68 Z372 68)⟩,⟨Z1347,Z5234,Z1347,Z1347⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6066,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u121 Z2934 121),Z6985,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z739,(R Z4265 u90 90),(R Z7814 u64 64),Z739⟩,⟨(R u32 Z1611 32),(R (R (R Z5400 u48 48) u90 90) u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2345,(R Z6410 u30 30),Z2345,Z2345⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7269,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4909 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),(R Z5562 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2611,Z6606,Z2611,Z2611⟩,⟨Z3373,Z7436,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,Z7459,(R u1 Z15 1)⟩,⟨Z1023,(R (R Z4943 u15 15) u90 90),Z1023,Z1023⟩,⟨(R u117 Z1903 117),(R (R Z5691 u48 48) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2671,(R Z6698 u64 64),Z2671,Z2671⟩⟩,⟨⟨Z251,Z3684,(R Z7622 u64 64),Z251⟩,⟨Z1165,Z5136,Z1165,Z1165⟩,⟨Z2022,Z5854,Z2022,Z2022⟩,⟨(R u117 Z2787 117),Z6857,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3861,Z7720,(R u4 Z566 4)⟩,⟨(R (R (R Z1445 u76 76) u91 91) u96 96),Z5298,(R (R (R Z1445 u76 76) u91 91) u96 96),(R (R (R Z1445 u76 76) u91 91) u96 96)⟩,⟨Z2219,Z6224,Z2219,Z2219⟩,⟨(R u121 Z2977 121),Z7190,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4408 u120 120),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1718,(R (R Z5427 u91 91) u120 120),Z1718,Z1718⟩,⟨Z2413,(R Z6490 u64 64),Z2413,Z2413⟩,⟨Z3208,Z7332,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3528,(R Z7487 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5000 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1939,(R (R Z5736 u48 48) u112 112),Z1939,Z1939⟩,⟨Z2706,Z6762,Z2706,Z2706⟩⟩,⟨⟨Z309,Z3737,(R Z7646 u30 30),Z309⟩,⟨(R u32 Z1191 32),(R (R Z5176 u48 48) u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2052 u48 48),Z5954,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2844 117),Z6909,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z641,(R (R Z4064 u15 15) u91 91),(R Z7748 u30 30),Z641⟩,⟨Z1497,(R Z5332 u90 90),Z1497,Z1497⟩,⟨Z2242,Z6302,Z2242,Z2242⟩,⟨(R u121 Z3028 121),Z7224,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z882,(R (R Z4596 u48 48) u112 112),Z882,Z882⟩,⟨(R Z1761 u66 66),(R Z5483 u91 91),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R Z2448 u112 112),(R Z6532 u64 64),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3258,(R Z7397 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3577,(R (R Z7530 u30 30) u64 64),(R u4 Z155 4)⟩,⟨Z1114,(R Z5042 u15 15),Z1114,Z1114⟩,⟨Z1971,(R Z5807 u120 120),Z1971,Z1971⟩,⟨(R u53 Z2731 53),Z6791,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3784,Z7667,(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),(R Z5210 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6018,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2918 57),Z6948,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R Z4175 u120 120),(R Z7781 u64 64),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1568,(R (R (R Z5383 u48 48) u90 90) u112 112),Z1568,Z1568⟩,⟨Z2308,Z6354,Z2308,Z2308⟩,⟨Z3094,(R Z7248 u30 30),Z3094,Z3094⟩⟩,⟨⟨Z941,Z4676,Z941,Z941⟩,⟨Z1815,Z5521,Z1815,Z1815⟩,⟨Z2581,(R Z6562 u30 30),Z2581,Z2581⟩,⟨Z3331,Z7421,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3632,Z7585,(R u1 Z186 1)⟩,⟨Z1132,(R Z5080 u90 90),Z1132,Z1132⟩,⟨Z2000,Z5837,Z2000,Z2000⟩,⟨(R u117 Z2751 117),Z6827,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3823,(R Z7693 u30 30),(R u68 Z379 68)⟩,⟨Z1364,(R (R Z5261 u48 48) u112 112),Z1364,Z1364⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6082,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u121 Z2938 121),Z6990,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z743,(R (R (R Z4287 u48 48) u90 90) u112 112),(R Z7822 u64 64),Z743⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5404 u90 90) u120 120),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2356,Z6426,Z2356,Z2356⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7277 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4914 u15 15) u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),(R (R (R Z5568 u48 48) u112 112) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2635,(R Z6626 u64 64),Z2635,Z2635⟩,⟨Z3382,Z7442,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3475,Z7464,(R u65 Z26 65)⟩,⟨(R u53 Z1033 53),(R (R Z4951 u15 15) u90 90),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1911 117),Z5695,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2677,Z6719,Z2677,Z2677⟩⟩,⟨⟨(R u78 Z262 78),Z3691,Z7634,(R u78 Z262 78)⟩,⟨Z1174,Z5146,Z1174,Z1174⟩,⟨Z2026,(R Z5859 u120 120),Z2026,Z2026⟩,⟨Z2806,(R Z6868 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3873,(R Z7729 u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1469 u30 30),(R Z5309 u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2223,Z6238,Z2223,Z2223⟩,⟨(R u57 Z3000 57),Z7195,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4487 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1736 u42 42),(R Z5451 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z6494 u30 30),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨(R Z3233 u64 64),(R Z7342 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3536,Z7510,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1079,(R (R (R Z5022 u15 15) u48 48) u112 112),Z1079,Z1079⟩,⟨Z1945,Z5746,Z1945,Z1945⟩,⟨(R Z2715 u120 120),Z6773,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z321,Z3745,(R Z7650 u30 30),Z321⟩,⟨(R u32 Z1197 32),Z5185,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2077 u112 112) u120 120),Z5974,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u117 Z2848 117),Z6924,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4104 u15 15),(R Z7756 u30 30),(R u78 Z680 78)⟩,⟨(R u78 Z1536 78),(R Z5338 u90 90),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6314,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3052,Z7232,Z3052,Z3052⟩⟩,⟨⟨Z897,(R (R Z4623 u48 48) u112 112),Z897,Z897⟩,⟨Z1787,(R (R (R Z5489 u48 48) u91 91) u112 112),Z1787,Z1787⟩,⟨(R Z2452 u112 112),(R Z6538 u30 30),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3263,(R Z7401 u30 30),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3593,(R Z7551 u64 64),(R u68 Z160 68)⟩,⟨Z1119,(R Z5057 u90 90),Z1119,Z1119⟩,⟨Z1975,(R Z5812 u120 120),Z1975,Z1975⟩,⟨(R u117 Z2737 117),Z6798,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3791,Z7675,(R u4 Z351 4)⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),(R Z5217 u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨(R u121 Z2126 121),Z6034,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2926 57),Z6971,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4196 u91 91),(R Z7796 u64 64),(R u78 Z702 78)⟩,⟨Z1595,(R (R (R Z5390 u48 48) u90 90) u112 112),Z1595,Z1595⟩,⟨Z2320,Z6370,Z2320,Z2320⟩,⟨Z3098,(R Z7253 u30 30),Z3098,Z3098⟩⟩,⟨⟨Z956,(R Z4695 u120 120),Z956,Z956⟩,⟨(R u4 Z1822 4),(R (R Z5535 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2598,(R (R Z6568 u30 30) u64 64),Z2598,Z2598⟩,⟨Z3341,Z7426,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3639,(R Z7591 u30 30),(R u65 Z206 65)⟩,⟨Z1137,(R Z5087 u90 90),Z1137,Z1137⟩,⟨Z2005,(R (R Z5841 u48 48) u112 112),Z2005,Z2005⟩,⟨(R u53 Z2755 53),Z6833,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z493,Z3829,Z7699,Z493⟩,⟨Z1398,Z5277,Z1398,Z1398⟩,⟨Z2193,Z6174,Z2193,Z2193⟩,⟨(R u121 Z2944 121),(R (R Z7000 u30 30) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z747,(R Z4311 u90 90),(R Z7831 u64 64),Z747⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5408 u90 90) u120 120),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z6446 u64 64),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R Z3179 u64 64),(R Z7282 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z990 4),(R Z4920 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),Z5576,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2648,Z6646,Z2648,Z2648⟩,⟨Z3388,(R Z7446 u30 30),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,(R (R Z7452 u30 30) u64 64),(R u1 Z5 1)⟩,⟨(R u68 Z1008 68),(R Z4929 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),Z5661,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2661,Z6666,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z214 65),Z3649,Z7602,(R u65 Z214 65)⟩,⟨Z1155,(R Z5111 u120 120),Z1155,Z1155⟩,⟨Z2011,(R (R Z5846 u48 48) u112 112),Z2011,Z2011⟩,⟨(R u53 Z2760 53),(R Z6842 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R (R Z543 u73 73) u76 76) u91 91),Z3837,Z7706,(R (R (R Z543 u73 73) u76 76) u91 91)⟩,⟨(R u32 Z1407 32),Z5290,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2207,(R Z6193 u30 30),Z2207,Z2207⟩,⟨(R u57 Z2950 57),(R Z7026 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z752,(R Z4359 u91 91),(R Z7847 u64 64),Z752⟩,⟨(R u65 Z1692 65),(R (R Z5414 u90 90) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u78 Z2384 78),Z6462,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3195,(R Z7297 u30 30),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3498,(R Z7473 u64 64),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u117 Z1053 117),(R Z4967 u15 15),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,(R (R Z5718 u48 48) u112 112),Z1924,Z1924⟩,⟨Z2690,Z6750,Z2690,Z2690⟩⟩,⟨⟨(R Z277 u66 66),Z3725,Z7639,(R Z277 u66 66)⟩,⟨Z1179,Z5167,Z1179,Z1179⟩,⟨Z2031,Z5866,Z2031,Z2031⟩,⟨(R u53 Z2817 53),(R Z6880 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z628 78),Z3879,(R Z7735 u30 30),(R u78 Z628 78)⟩,⟨Z1474,(R (R (R (R Z5320 u48 48) u90 90) u91 91) u112 112),Z1474,Z1474⟩,⟨Z2235,Z6262,Z2235,Z2235⟩,⟨(R u57 Z3011 57),Z7204,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4508,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1743 106),(R Z5473 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2441,Z6514,Z2441,Z2441⟩,⟨Z3244,(R Z7356 u30 30),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3563,Z7518,(R u4 Z148 4)⟩,⟨(R Z1101 u30 30),(R Z5033 u15 15),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1954,(R (R Z5797 u48 48) u112 112),Z1954,Z1954⟩,⟨(R u53 Z2722 53),(R Z6783 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z329,Z3756,(R Z7659 u64 64),Z329⟩,⟨(R Z1229 u96 96),(R (R Z5193 u90 90) u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5990 u30 30),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R Z2881 u64 64),(R Z6936 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4144,(R Z7764 u30 30),(R u78 Z686 78)⟩,⟨(R u32 Z1555 32),(R (R Z5359 u90 90) u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u106 Z2271 106),Z6330,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3078 u64 64),(R Z7238 u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R (R (R Z4659 u48 48) u112 112) u120 120),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z1799,(R Z5494 u91 91),Z1799,Z1799⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6549 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7409,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3614,Z7567,(R u68 Z173 68)⟩,⟨Z1124,(R (R Z5066 u48 48) u112 112),Z1124,Z1124⟩,⟨Z1982,(R (R Z5820 u48 48) u112 112),Z1982,Z1982⟩,⟨(R u117 Z2742 117),Z6812,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3799,(R Z7684 u64 64),(R u68 Z366 68)⟩,⟨(R (R Z1313 u10 10) u30 30),Z5229,(R (R Z1313 u10 10) u30 30),(R (R Z1313 u10 10) u30 30)⟩,⟨(R u106 Z2173 106),Z6058,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2931 121),Z6980,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z736,(R Z4239 u120 120),(R Z7807 u64 64),Z736⟩,⟨(R Z1603 u96 96),(R (R (R Z5397 u48 48) u90 90) u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2336,Z6402,Z2336,Z2336⟩,⟨Z3103,Z7262,Z3103,Z3103⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4905 u15 15) u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1833 4),Z5556,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2608,Z6594,Z2608,Z2608⟩,⟨Z3357,(R Z7433 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3443,Z7456,(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),(R Z4936 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1883 53),(R (R Z5688 u48 48) u112 112),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2666,Z6682,Z2666,Z2666⟩⟩,⟨⟨Z228,Z3680,Z7619,Z228⟩,⟨Z1161,(R (R Z5131 u48 48) u112 112),Z1161,Z1161⟩,⟨Z2016,(R (R Z5850 u48 48) u112 112),Z2016,Z2016⟩,⟨(R u117 Z2784 117),(R (R Z6847 u30 30) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3858,Z7715,(R u4 Z555 4)⟩,⟨(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96),(R (R Z5295 u48 48) u112 112),(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96),(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96)⟩,⟨Z2215,Z6210,Z2215,Z2215⟩,⟨(R u121 Z2973 121),(R Z7036 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z756,(R (R Z4395 u48 48) u112 112),Z756,Z756⟩,⟨Z1712,(R Z5422 u91 91),Z1712,Z1712⟩,⟨(R u78 Z2394 78),Z6478,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3205,Z7305,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z88,Z3505,Z7484,Z88⟩,⟨(R u117 Z1062 117),(R Z4991 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1933,(R (R Z5733 u48 48) u112 112),Z1933,Z1933⟩,⟨Z2696,Z6758,Z2696,Z2696⟩⟩,⟨⟨Z304,Z3732,(R Z7643 u30 30),Z304⟩,⟨(R u32 Z1184 32),(R (R Z5173 u48 48) u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2040,Z5872,Z2040,Z2040⟩,⟨(R u53 Z2821 53),Z6905,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3883,(R Z7742 u30 30),(R u78 Z635 78)⟩,⟨Z1485,(R (R Z5325 u90 90) u91 91),Z1485,Z1485⟩,⟨Z2239,Z6286,Z2239,Z2239⟩,⟨(R u57 Z3015 57),Z7219,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z864,Z4536,Z864,Z864⟩,⟨Z1750,(R Z5478 u91 91),Z1750,Z1750⟩,⟨Z2445,(R Z6529 u64 64),Z2445,Z2445⟩,⟨Z3254,Z7386,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3570,(R Z7525 u30 30),(R u4 Z152 4)⟩,⟨Z1107,(R (R (R Z5039 u15 15) u48 48) u112 112),Z1107,Z1107⟩,⟨Z1965,(R (R Z5801 u48 48) u112 112),Z1965,Z1965⟩,⟨(R u53 Z2726 53),Z6787,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3778,Z7664,(R u4 Z335 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5204 u90 90) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u57 Z2100 57),Z6006,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2914 57),Z6942,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 (R u74 Z691 74) 78),(R (R Z4164 u48 48) u112 112),Z7770,(R u78 (R u74 Z691 74) 78)⟩,⟨(R u32 Z1562 32),(R (R Z5369 u90 90) u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2296,(R Z6346 u64 64),Z2296,Z2296⟩,⟨Z3088,Z7245,Z3088,Z3088⟩⟩,⟨⟨Z935,(R (R Z4668 u48 48) u112 112),Z935,Z935⟩,⟨Z1808,(R Z5501 u91 91),Z1808,Z1808⟩,⟨Z2560,(R Z6557 u30 30),Z2560,Z2560⟩,⟨Z3319,Z7415,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3619,(R Z7577 u64 64),(R u1 Z180 1)⟩,⟨Z1128,Z5071,Z1128,Z1128⟩,⟨Z1992,Z5831,Z1992,Z1992⟩,⟨(R u117 Z2747 117),Z6822,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3806,(R Z7688 u30 30),(R u68 Z373 68)⟩,⟨Z1349,Z5247,Z1349,Z1349⟩,⟨(R u106 (R u74 Z2178 74) 106),Z6070,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u121 Z2935 121),Z6986,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z740,(R Z4267 u90 90),(R Z7816 u64 64),Z740⟩,⟨(R u32 Z1612 32),(R (R (R Z5401 u48 48) u90 90) u112 112),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2346,Z6414,Z2346,Z2346⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7270,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4910 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),Z5564,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2613,Z6614,Z2613,Z2613⟩,⟨Z3375,Z7438,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3470,(R Z7460 u64 64),(R u1 Z16 1)⟩,⟨(R u53 Z1027 53),(R (R Z4944 u15 15) u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1905 117),(R (R Z5692 u48 48) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2672,Z6702,Z2672,Z2672⟩⟩,⟨⟨(R Z253 u14 14),Z3686,(R Z7629 u64 64),(R Z253 u14 14)⟩,⟨Z1167,Z5137,Z1167,Z1167⟩,⟨Z2023,Z5855,Z2023,Z2023⟩,⟨(R u117 Z2788 117),Z6859,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z599,Z3862,Z7721,Z599⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5299 u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2220,Z6226,Z2220,Z2220⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7192 u30 30),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z786 78),Z4472,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1724,(R Z5429 u91 91),Z1724,Z1724⟩,⟨Z2415,(R Z6491 u64 64),Z2415,Z2415⟩,⟨Z3209,(R Z7333 u30 30),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3530,(R Z7488 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5004 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1941,(R (R Z5737 u48 48) u112 112),Z1941,Z1941⟩,⟨Z2707,Z6764,Z2707,Z2707⟩⟩,⟨⟨Z315,Z3738,(R Z7647 u30 30),Z315⟩,⟨Z1192,(R (R Z5177 u48 48) u112 112),Z1192,Z1192⟩,⟨(R Z2055 u48 48),Z5962,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2845 117),Z6910,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z645,(R Z4080 u15 15),(R Z7750 u30 30),Z645⟩,⟨Z1498,(R (R (R Z5333 u48 48) u90 90) u112 112),Z1498,Z1498⟩,⟨Z2250,Z6306,Z2250,Z2250⟩,⟨(R u121 Z3036 121),Z7227,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z885,(R Z4607 u120 120),Z885,Z885⟩,⟨Z1765,(R Z5485 u91 91),Z1765,Z1765⟩,⟨(R Z2449 u112 112),(R Z6533 u30 30),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3259,Z7398,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3586,(R Z7538 u64 64),(R u4 Z156 4)⟩,⟨Z1116,(R Z5044 u15 15),Z1116,Z1116⟩,⟨Z1972,Z5808,Z1972,Z1972⟩,⟨(R u53 Z2732 53),(R Z6792 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3786,Z7671,(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),(R Z5214 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6022,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2920 57),(R Z6958 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 (R u74 Z696 74) 78),(R Z4176 u120 120),Z7785,(R u78 (R u74 Z696 74) 78)⟩,⟨Z1571,(R (R Z5386 u90 90) u120 120),Z1571,Z1571⟩,⟨Z2310,Z6358,Z2310,Z2310⟩,⟨Z3095,(R Z7249 u30 30),Z3095,Z3095⟩⟩,⟨⟨Z943,(R Z4679 u120 120),Z943,Z943⟩,⟨Z1816,(R (R Z5525 u48 48) u112 112),Z1816,Z1816⟩,⟨Z2582,(R (R Z6565 u30 30) u64 64),Z2582,Z2582⟩,⟨Z3335,Z7423,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z187 1),Z3633,Z7586,(R u1 Z187 1)⟩,⟨Z1134,(R (R (R Z5081 u48 48) u90 90) u112 112),Z1134,Z1134⟩,⟨Z2001,(R (R Z5838 u48 48) u112 112),Z2001,Z2001⟩,⟨(R u117 Z2752 117),(R Z6828 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z384,Z3826,(R Z7695 u30 30),Z384⟩,⟨Z1367,Z5263,Z1367,Z1367⟩,⟨(R u106 Z2183 106),Z6094,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2939 121),(R Z6991 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z744,(R (R (R Z4288 u48 48) u90 90) u112 112),(R Z7826 u64 64),Z744⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5405 u90 90),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6430,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7279,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z986 4),(R Z4916 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),(R (R Z5569 u48 48) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2639,Z6630,Z2639,Z2639⟩,⟨Z3384,(R Z7443 u64 64),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,Z7466,(R u65 Z27 65)⟩,⟨(R u53 Z1038 53),(R (R Z4954 u15 15) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1913 117),Z5696,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2678,Z6720,Z2678,Z2678⟩⟩,⟨⟨(R u78 Z263 78),Z3692,Z7635,(R u78 Z263 78)⟩,⟨Z1175,(R (R Z5158 u48 48) u112 112),Z1175,Z1175⟩,⟨Z2027,Z5860,Z2027,Z2027⟩,⟨(R u53 Z2807 53),Z6870,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3874,(R Z7731 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1470 u30 30),Z5310,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2224,Z6242,Z2224,Z2224⟩,⟨(R u57 Z3001 57),Z7196,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4488 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1737 u42 42),(R Z5453 u91 91),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2426 u15 15) u48 48),Z6498,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨(R Z3234 u64 64),Z7345,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3538,(R Z7511 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,(R Z5026 u15 15),Z1088,Z1088⟩,⟨Z1947,Z5750,Z1947,Z1947⟩,⟨Z2716,Z6779,Z2716,Z2716⟩⟩,⟨⟨Z322,Z3749,(R (R Z7651 u30 30) u64 64),Z322⟩,⟨(R u32 Z1200 32),Z5186,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2078 u112 112),Z5978,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R Z2857 u120 120),Z6932,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4107 u15 15) u120 120),(R Z7757 u30 30),(R u78 Z681 78)⟩,⟨(R u78 Z1546 78),(R Z5339 u90 90),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2265 u42 42) u48 48),Z6316,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨Z3072,Z7234,Z3072,Z3072⟩⟩,⟨⟨Z903,(R (R Z4624 u48 48) u112 112),Z903,Z903⟩,⟨Z1788,(R (R (R (R Z5490 u48 48) u91 91) u112 112) u120 120),Z1788,Z1788⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6541 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3291,Z7402,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3594,Z7553,(R u68 Z162 68)⟩,⟨Z1120,(R Z5058 u91 91),Z1120,Z1120⟩,⟨Z1976,Z5816,Z1976,Z1976⟩,⟨(R u117 Z2738 117),Z6800,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3793,Z7676,(R u4 Z352 4)⟩,⟨Z1290,(R (R Z5218 u91 91) u120 120),Z1290,Z1290⟩,⟨(R u106 Z2164 106),Z6042,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2927 57),(R Z6972 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z732,(R (R Z4225 u48 48) u112 112),Z7797,Z732⟩,⟨Z1599,(R Z5391 u90 90),Z1599,Z1599⟩,⟨Z2321,Z6374,Z2321,Z2321⟩,⟨Z3099,(R Z7254 u30 30),Z3099,Z3099⟩⟩,⟨⟨(R Z964 u91 91),(R Z4696 u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1825 4),(R Z5538 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2599,Z6570,Z2599,Z2599⟩,⟨Z3351,Z7428,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3641,(R Z7595 u30 30),(R u65 Z207 65)⟩,⟨Z1139,(R Z5090 u91 91),Z1139,Z1139⟩,⟨Z2007,(R (R Z5842 u48 48) u112 112),Z2007,Z2007⟩,⟨(R u53 Z2756 53),Z6835,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3830,Z7702,(R Z514 u15 15)⟩,⟨(R u32 Z1399 32),(R (R Z5278 u48 48) u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2194,Z6178,Z2194,Z2194⟩,⟨(R u121 Z2945 121),(R Z7008 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z748,(R (R (R Z4344 u48 48) u91 91) u112 112),(R Z7832 u64 64),Z748⟩,⟨Z1659,(R Z5409 u90 90),Z1659,Z1659⟩,⟨(R u106 Z2379 106),Z6450,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7290,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4922 u15 15) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),(R Z5583 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2649,(R Z6650 u64 64),Z2649,Z2649⟩,⟨Z3390,(R Z7447 u30 30),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3428,Z7453,(R u1 Z7 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z4930 u15 15) u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1877 53),(R (R Z5673 u48 48) u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2662,(R Z6669 u64 64),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z218 65),Z3651,(R Z7604 u64 64),(R u65 Z218 65)⟩,⟨Z1157,Z5114,Z1157,Z1157⟩,⟨Z2012,(R (R (R Z5847 u48 48) u112 112) u120 120),Z2012,Z2012⟩,⟨(R u53 Z2761 53),(R Z6843 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z3839,Z7708,(R (R Z544 u76 76) u91 91)⟩,⟨Z1410,(R (R Z5292 u48 48) u112 112),Z1410,Z1410⟩,⟨Z2208,(R Z6194 u30 30),Z2208,Z2208⟩,⟨(R u57 Z2951 57),(R Z7030 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z753,(R Z4360 u91 91),(R Z7850 u64 64),Z753⟩,⟨(R u65 Z1698 65),(R Z5415 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u106 Z2391 106),Z6466,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3198,Z7298,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3500,Z7475,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4971 u15 15),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1928,(R (R Z5725 u48 48) u112 112),Z1928,Z1928⟩,⟨Z2692,Z6752,Z2692,Z2692⟩⟩,⟨⟨Z281,Z3726,Z7640,Z281⟩,⟨Z1180,(R Z5168 u120 120),Z1180,Z1180⟩,⟨Z2033,Z5867,Z2033,Z2033⟩,⟨(R u53 Z2818 53),(R Z6882 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z629 78),Z3880,(R Z7736 u30 30),(R u78 Z629 78)⟩,⟨Z1476,(R (R Z5322 u90 90) u91 91),Z1476,Z1476⟩,⟨Z2236,Z6270,Z2236,Z2236⟩,⟨(R u57 Z3012 57),Z7209,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4525 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,(R (R (R Z5474 u48 48) u91 91) u112 112),Z1744,Z1744⟩,⟨Z2442,Z6518,Z2442,Z2442⟩,⟨Z3245,(R Z7360 u30 30),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3564,Z7520,(R u4 Z149 4)⟩,⟨(R Z1102 u30 30),(R (R (R Z5036 u15 15) u48 48) u112 112),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1961,(R (R (R Z5798 u48 48) u112 112) u120 120),Z1961,Z1961⟩,⟨(R u53 Z2723 53),Z6784,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z330,Z3763,Z7660,Z330⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5196 u90 90),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R Z2883 u64 64),Z6937,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4148,(R (R Z7765 u30 30) u64 64),(R u78 Z687 78)⟩,⟨(R u32 Z1557 32),(R Z5362 u90 90),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u106 Z2282 106),Z6334,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3084,Z7240,Z3084,Z3084⟩⟩,⟨⟨(R (R Z916 u66 66) u90 90),(R (R (R Z4660 u48 48) u112 112) u120 120),(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨Z1802,(R (R Z5495 u91 91) u120 120),Z1802,Z1802⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6550 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7412,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z3615,(R Z7568 u30 30),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1125,Z5068,Z1125,Z1125⟩,⟨Z1984,(R (R Z5821 u48 48) u112 112),Z1984,Z1984⟩,⟨(R u117 Z2743 117),Z6818,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3800,Z7685,(R u68 Z367 68)⟩,⟨Z1343,(R Z5231 u120 120),Z1343,Z1343⟩,⟨(R u106 (R u74 Z2175 74) 106),(R Z6061 u30 30),(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u121 Z2932 121),(R Z6981 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z737,(R Z4240 u120 120),(R Z7811 u64 64),Z737⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R (R Z5398 u48 48) u90 90) u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2342,Z6406,Z2342,Z2342⟩,⟨Z3104,Z7266,Z3104,Z3104⟩⟩,⟨⟨Z970,(R (R Z4906 u15 15) u91 91),Z970,Z970⟩,⟨(R u4 Z1834 4),Z5557,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2609,(R Z6600 u64 64),Z2609,Z2609⟩,⟨Z3359,(R Z7434 u30 30),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3445,Z7457,(R u1 Z13 1)⟩,⟨(R u68 Z1016 68),(R (R Z4940 u15 15) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1885 53),(R (R (R Z5689 u48 48) u112 112) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2667,(R Z6686 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R Z249 u14 14),Z3682,Z7620,(R Z249 u14 14)⟩,⟨Z1163,Z5133,Z1163,Z1163⟩,⟨Z2018,(R (R Z5851 u48 48) u112 112),Z2018,Z2018⟩,⟨(R u117 Z2785 117),Z6850,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3859,(R Z7717 u64 64),(R u4 Z563 4)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96),(R (R Z5296 u48 48) u112 112),(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96),(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96)⟩,⟨Z2216,Z6214,Z2216,Z2216⟩,⟨(R u121 Z2974 121),Z7180,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z757,(R (R Z4396 u48 48) u112 112),Z757,Z757⟩,⟨Z1713,(R Z5423 u91 91),Z1713,Z1713⟩,⟨Z2401,Z6486,Z2401,Z2401⟩,⟨Z3206,Z7312,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3521,(R Z7485 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z4995 u15 15) u48 48) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1935,(R (R (R Z5734 u48 48) u112 112) u120 120),Z1935,Z1935⟩,⟨Z2700,Z6760,Z2700,Z2700⟩⟩,⟨⟨(R Z306 u15 15),Z3733,(R Z7644 u30 30),(R Z306 u15 15)⟩,⟨Z1186,(R (R (R Z5174 u48 48) u112 112) u120 120),Z1186,Z1186⟩,⟨Z2042,Z5903,Z2042,Z2042⟩,⟨(R u53 Z2822 53),Z6906,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z639,Z3884,(R Z7746 u30 30),Z639⟩,⟨Z1495,(R (R Z5326 u90 90) u91 91),Z1495,Z1495⟩,⟨Z2240,Z6294,Z2240,Z2240⟩,⟨(R u121 Z3026 121),Z7220,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z869,(R Z4539 u120 120),Z869,Z869⟩,⟨(R u106 Z1752 106),(R Z5479 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2446,(R Z6530 u64 64),Z2446,Z2446⟩,⟨Z3256,(R Z7387 u64 64),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3574,(R Z7527 u30 30),(R u4 Z153 4)⟩,⟨Z1108,(R (R (R Z5040 u15 15) u48 48) u112 112),Z1108,Z1108⟩,⟨Z1966,Z5802,Z1966,Z1966⟩,⟨(R u53 Z2728 53),Z6789,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3780,Z7665,(R u4 Z339 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5206 u90 90),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u57 Z2102 57),Z6010,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2916 57),Z6944,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4167,Z7776,(R u78 Z692 78)⟩,⟨Z1564,(R Z5371 u90 90),Z1564,Z1564⟩,⟨Z2299,(R Z6348 u64 64),Z2299,Z2299⟩,⟨Z3092,Z7246,Z3092,Z3092⟩⟩,⟨⟨Z938,(R (R Z4669 u48 48) u112 112),Z938,Z938⟩,⟨Z1813,(R Z5506 u91 91),Z1813,Z1813⟩,⟨Z2575,(R Z6558 u30 30),Z2575,Z2575⟩,⟨Z3321,Z7417,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3620,(R Z7578 u30 30),(R u1 Z181 1)⟩,⟨Z1129,Z5072,Z1129,Z1129⟩,⟨Z1995,(R Z5833 u120 120),Z1995,Z1995⟩,⟨(R u117 Z2748 117),Z6823,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3808,(R Z7689 u30 30),(R u68 Z377 68)⟩,⟨Z1358,(R (R Z5251 u48 48) u112 112),Z1358,Z1358⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6074,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u121 Z2936 121),Z6988,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z741,(R Z4268 u90 90),(R Z7817 u64 64),Z741⟩,⟨(R u32 Z1614 32),(R (R (R Z5402 u48 48) u90 90) u112 112),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2347,Z6418,Z2347,Z2347⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7272,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4912 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),(R (R Z5566 u48 48) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2623,Z6618,Z2623,Z2623⟩,⟨Z3376,Z7440,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3471,Z7461,(R u1 Z18 1)⟩,⟨(R u53 Z1030 53),(R (R (R (R Z4945 u15 15) u48 48) u90 90) u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1907 117),Z5693,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2673,(R Z6710 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R Z254 u14 14),Z3689,(R Z7632 u64 64),(R Z254 u14 14)⟩,⟨Z1169,(R (R Z5141 u48 48) u112 112),Z1169,Z1169⟩,⟨Z2024,Z5856,Z2024,Z2024⟩,⟨(R u117 Z2789 117),Z6861,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z618,Z3866,(R Z7722 u64 64),Z618⟩,⟨Z1447,Z5301,Z1447,Z1447⟩,⟨Z2221,(R Z6230 u64 64),Z2221,Z2221⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7193,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z4484,(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R Z1734 u42 42),(R (R (R Z5447 u48 48) u91 91) u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2418,(R Z6492 u64 64),Z2418,Z2418⟩,⟨Z3211,Z7335,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3531,Z7501,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1070,(R (R (R Z5005 u15 15) u48 48) u112 112),Z1070,Z1070⟩,⟨Z1942,Z5741,Z1942,Z1942⟩,⟨(R Z2713 u120 120),Z6767,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z316,Z3739,(R Z7648 u30 30),Z316⟩,⟨(R u32 Z1193 32),Z5182,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2056 u48 48),Z5966,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2846 117),Z6914,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z651 u73 73),(R (R (R Z4095 u15 15) u48 48) u112 112),(R (R Z7753 u30 30) u64 64),(R Z651 u73 73)⟩,⟨Z1499,(R (R Z5336 u90 90) u120 120),Z1499,Z1499⟩,⟨Z2252,(R Z6309 u30 30),Z2252,Z2252⟩,⟨(R u121 Z3037 121),(R Z7228 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z887,(R Z4608 u120 120),Z887,Z887⟩,⟨Z1770,(R Z5486 u91 91),Z1770,Z1770⟩,⟨(R Z2450 u112 112),(R Z6534 u30 30),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3260,Z7399,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3589,Z7540,(R u4 Z157 4)⟩,⟨Z1117,(R Z5046 u15 15),Z1117,Z1117⟩,⟨Z1973,Z5809,Z1973,Z1973⟩,⟨(R u53 Z2735 53),Z6794,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3787,(R Z7672 u64 64),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),(R (R (R Z5215 u48 48) u91 91) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),(R Z6026 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),Z6968,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 (R u74 Z697 74) 78),Z4179,(R Z7786 u64 64),(R u78 (R u74 Z697 74) 78)⟩,⟨Z1593,(R Z5387 u90 90),Z1593,Z1593⟩,⟨Z2316,(R Z6361 u30 30),Z2316,Z2316⟩,⟨Z3096,(R Z7251 u30 30),Z3096,Z3096⟩⟩,⟨⟨Z944,(R Z4680 u120 120),Z944,Z944⟩,⟨Z1817,(R Z5528 u120 120),Z1817,Z1817⟩,⟨Z2583,(R (R Z6566 u30 30) u64 64),Z2583,Z2583⟩,⟨Z3337,(R Z7424 u30 30),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3635,(R Z7588 u30 30),(R u1 Z192 1)⟩,⟨Z1135,(R (R Z5084 u90 90) u120 120),Z1135,Z1135⟩,⟨Z2003,(R (R (R Z5839 u48 48) u112 112) u120 120),Z2003,Z2003⟩,⟨Z2753,Z6831,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z398 1),Z3827,(R (R Z7696 u30 30) u64 64),(R u1 Z398 1)⟩,⟨Z1394,Z5266,Z1394,Z1394⟩,⟨Z2189,(R Z6098 u64 64),Z2189,Z2189⟩,⟨(R u121 Z2942 121),(R Z6995 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z745,(R (R Z4300 u90 90) u120 120),Z7828,Z745⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5406 u90 90),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6438,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7280,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4917 u15 15) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),(R (R Z5570 u48 48) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2645,Z6634,Z2645,Z2645⟩,⟨Z3385,(R Z7444 u30 30),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3489,(R Z7467 u64 64),(R u65 Z29 65)⟩,⟨(R u53 Z1039 53),(R (R Z4958 u15 15) u91 91),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1914 117),Z5697,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2679,Z6725,Z2679,Z2679⟩⟩,⟨⟨(R u78 Z268 78),Z3696,Z7636,(R u78 Z268 78)⟩,⟨Z1176,(R Z5161 u120 120),Z1176,Z1176⟩,⟨Z2028,Z5861,Z2028,Z2028⟩,⟨(R u53 Z2808 53),Z6872,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3875,(R Z7732 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨(R Z1471 u30 30),Z5312,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2225,Z6250,Z2225,Z2225⟩,⟨(R u57 Z3002 57),Z7198,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4492,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1738 u42 42),(R Z5456 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2438,Z6502,Z2438,Z2438⟩,⟨(R Z3235 u64 64),Z7347,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3539,(R Z7512 u30 30),(R u4 Z145 4)⟩,⟨(R Z1097 u30 30),(R (R (R Z5029 u15 15) u48 48) u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1948,Z5752,Z1948,Z1948⟩,⟨(R Z2717 u120 120),Z6780,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z323,Z3750,Z7654,Z323⟩,⟨(R u32 Z1202 32),(R Z5188 u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2079 u120 120),Z5982,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z2871,Z6933,Z2871,Z2871⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R (R Z4108 u15 15) u120 120),(R (R Z7758 u30 30) u64 64),(R u78 (R u74 Z683 74) 78)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5352 u90 90),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R Z2266 u42 42),Z6318,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3073 u64 64),Z7235,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z911 u66 66) u90 90),Z4632,(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨Z1789,(R (R (R Z5491 u48 48) u91 91) u112 112),Z1789,Z1789⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6542 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R (R Z3311 u112 112) u120 120),Z7403,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3595,Z7555,(R u68 Z163 68)⟩,⟨Z1121,Z5059,Z1121,Z1121⟩,⟨Z1977,(R (R Z5817 u48 48) u112 112),Z1977,Z1977⟩,⟨(R u117 Z2739 117),Z6804,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3794,(R Z7677 u64 64),(R u4 Z353 4)⟩,⟨Z1303,(R Z5221 u91 91),Z1303,Z1303⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6046,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u57 Z2928 57),Z6974,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z733,(R (R Z4227 u48 48) u112 112),Z7801,Z733⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5393 u90 90) u120 120),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2322,Z6378,Z2322,Z2322⟩,⟨Z3100,(R Z7255 u30 30),Z3100,Z3100⟩⟩,⟨⟨Z966,Z4708,Z966,Z966⟩,⟨(R u4 Z1827 4),Z5540,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2601,Z6574,Z2601,Z2601⟩,⟨Z3352,Z7430,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3642,(R (R Z7596 u30 30) u64 64),(R u65 Z208 65)⟩,⟨Z1146,(R (R (R Z5095 u48 48) u91 91) u112 112),Z1146,Z1146⟩,⟨Z2008,(R (R (R Z5843 u48 48) u112 112) u120 120),Z2008,Z2008⟩,⟨(R u53 Z2757 53),Z6837,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3832,Z7703,(R Z515 u15 15)⟩,⟨(R u32 Z1400 32),(R (R Z5285 u48 48) u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2196,Z6182,Z2196,Z2196⟩,⟨Z2946,(R Z7015 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z749,(R Z4352 u91 91),(R Z7839 u64 64),Z749⟩,⟨(R u1 Z1663 1),(R Z5410 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u106 Z2380 106),(R Z6453 u30 30),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7291 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4925 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),Z5585,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2658,Z6654,Z2658,Z2658⟩,⟨Z3422,(R Z7448 u30 30),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3430,Z7454,(R u1 Z8 1)⟩,⟨(R u68 Z1012 68),(R Z4932 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),(R (R Z5680 u48 48) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2663,(R Z6670 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z219 65),Z3671,Z7610,(R u65 Z219 65)⟩,⟨Z1158,Z5127,Z1158,Z1158⟩,⟨Z2013,(R (R (R Z5848 u48 48) u112 112) u120 120),Z2013,Z2013⟩,⟨(R u53 Z2762 53),(R Z6844 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3841,Z7710,(R u4 Z551 4)⟩,⟨(R u32 Z1413 32),(R (R Z5293 u48 48) u112 112),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2210,Z6202,Z2210,Z2210⟩,⟨(R u57 Z2953 57),(R Z7033 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z754,(R Z4368 u91 91),(R Z7851 u64 64),Z754⟩,⟨(R u65 Z1700 65),(R Z5417 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6470,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3199,Z7299,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3501,Z7477,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z4972 u15 15) u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1929,Z5730,Z1929,Z1929⟩,⟨Z2694,Z6753,Z2694,Z2694⟩⟩,⟨⟨(R Z302 u15 15),Z3727,Z7641,(R Z302 u15 15)⟩,⟨Z1181,Z5170,Z1181,Z1181⟩,⟨Z2034,Z5868,Z2034,Z2034⟩,⟨(R u53 Z2819 53),(R Z6883 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3881,(R Z7739 u30 30),(R u78 Z633 78)⟩,⟨Z1478,(R (R (R Z5323 u90 90) u91 91) u120 120),Z1478,Z1478⟩,⟨Z2237,Z6274,Z2237,Z2237⟩,⟨(R u57 Z3013 57),Z7212,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4527 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1746 106),(R Z5475 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2443,Z6522,Z2443,Z2443⟩,⟨Z3246,(R (R Z7361 u30 30) u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3566,(R Z7521 u64 64),(R u4 Z150 4)⟩,⟨Z1104,(R (R (R Z5037 u15 15) u48 48) u112 112),Z1104,Z1104⟩,⟨Z1962,(R (R Z5799 u48 48) u112 112),Z1962,Z1962⟩,⟨(R u53 Z2724 53),Z6785,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z332,Z3775,Z7661,Z332⟩,⟨(R Z1231 u120 120),(R Z5197 u90 90),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u57 Z2095 57),Z5998,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2884 u64 64),Z6938,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R (R Z4161 u48 48) u112 112),(R (R Z7767 u30 30) u64 64),(R u78 (R u74 Z689 74) 78)⟩,⟨(R u32 Z1558 32),(R Z5365 u90 90),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6338,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3086,Z7242,Z3086,Z3086⟩⟩,⟨⟨Z917,(R (R Z4665 u48 48) u112 112),Z917,Z917⟩,⟨Z1803,(R Z5496 u91 91),Z1803,Z1803⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6553 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7413 u30 30),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨Z175,Z3616,Z7575,Z175⟩,⟨Z1126,(R Z5069 u120 120),Z1126,Z1126⟩,⟨Z1985,(R (R Z5822 u48 48) u112 112),Z1985,Z1985⟩,⟨(R u117 Z2744 117),(R Z6819 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3801,(R Z7686 u64 64),(R u68 Z371 68)⟩,⟨Z1346,Z5233,Z1346,Z1346⟩,⟨(R u106 Z2176 106),(R Z6062 u30 30),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2933 121),Z6984,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z738,Z4252,Z7813,Z738⟩,⟨(R Z1605 u91 91),(R (R (R (R Z5399 u48 48) u90 90) u112 112) u120 120),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2344,(R Z6409 u30 30),Z2344,Z2344⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7268,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4907 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),(R (R Z5559 u48 48) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2610,Z6602,Z2610,Z2610⟩,⟨Z3372,Z7435,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3446,Z7458,(R u1 Z14 1)⟩,⟨Z1018,(R (R Z4941 u15 15) u90 90),Z1018,Z1018⟩,⟨(R u117 Z1900 117),(R (R Z5690 u48 48) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2668,Z6694,Z2668,Z2668⟩⟩,⟨⟨(R Z250 u14 14),Z3683,Z7621,(R Z250 u14 14)⟩,⟨Z1164,(R Z5134 u120 120),Z1164,Z1164⟩,⟨Z2021,(R (R Z5852 u48 48) u112 112),Z2021,Z2021⟩,⟨(R u117 Z2786 117),(R Z6855 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3860,Z7719,(R u4 Z564 4)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u91 91),(R (R Z5297 u48 48) u112 112),(R (R (R Z1444 u76 76) u90 90) u91 91),(R (R (R Z1444 u76 76) u90 90) u91 91)⟩,⟨Z2217,Z6222,Z2217,Z2217⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7188,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z758,(R Z4407 u120 120),Z758,Z758⟩,⟨Z1715,(R (R (R Z5424 u48 48) u91 91) u112 112),Z1715,Z1715⟩,⟨Z2412,(R Z6489 u64 64),Z2412,Z2412⟩,⟨Z3207,Z7326,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3527,Z7486,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4999 u15 15),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1937,(R (R Z5735 u48 48) u112 112),Z1937,Z1937⟩,⟨Z2701,Z6761,Z2701,Z2701⟩⟩,⟨⟨(R Z307 u15 15),Z3735,(R Z7645 u30 30),(R Z307 u15 15)⟩,⟨Z1189,(R (R Z5175 u48 48) u112 112),Z1189,Z1189⟩,⟨Z2046,(R Z5914 u30 30),Z2046,Z2046⟩,⟨(R u117 Z2843 117),(R Z6907 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z640,Z3886,(R (R Z7747 u30 30) u64 64),Z640⟩,⟨Z1496,(R Z5331 u90 90),Z1496,Z1496⟩,⟨Z2241,Z6298,Z2241,Z2241⟩,⟨(R u121 Z3027 121),Z7221,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z879,Z4548,Z879,Z879⟩,⟨(R u106 Z1755 106),(R (R (R Z5481 u48 48) u91 91) u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2447,(R Z6531 u64 64),Z2447,Z2447⟩,⟨Z3257,(R Z7394 u64 64),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3575,(R Z7528 u30 30),(R u4 Z154 4)⟩,⟨Z1113,(R (R (R Z5041 u15 15) u48 48) u112 112),Z1113,Z1113⟩,⟨Z1968,Z5804,Z1968,Z1968⟩,⟨(R u53 Z2729 53),Z6790,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3783,(R Z7666 u64 64),(R u4 Z340 4)⟩,⟨Z1235,(R Z5207 u90 90),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6014,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2917 57),(R Z6945 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4173 u120 120),Z7780,(R u78 Z694 78)⟩,⟨Z1566,(R Z5382 u90 90),Z1566,Z1566⟩,⟨Z2302,Z6350,Z2302,Z2302⟩,⟨Z3093,(R Z7247 u64 64),Z3093,Z3093⟩⟩,⟨⟨Z940,(R (R Z4672 u48 48) u112 112),Z940,Z940⟩,⟨Z1814,(R Z5508 u91 91),Z1814,Z1814⟩,⟨Z2576,(R Z6561 u30 30),Z2576,Z2576⟩,⟨Z3327,Z7420,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3625,Z7582,(R u1 Z182 1)⟩,⟨Z1130,(R Z5076 u90 90),Z1130,Z1130⟩,⟨Z1998,Z5835,Z1998,Z1998⟩,⟨(R u117 Z2749 117),Z6825,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3809,(R Z7691 u30 30),(R u68 Z378 68)⟩,⟨Z1363,Z5257,Z1363,Z1363⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6078,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u121 Z2937 121),Z6989,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z742,(R (R (R Z4285 u48 48) u90 90) u112 112),Z7821,Z742⟩,⟨(R u32 Z1623 32),(R Z5403 u90 90),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2348,Z6422,Z2348,Z2348⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7275,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4913 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),(R (R Z5567 u48 48) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2634,Z6622,Z2634,Z2634⟩,⟨Z3380,Z7441,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3472,Z7462,(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4948 u15 15) u90 90) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),(R Z5694 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2675,Z6716,Z2675,Z2675⟩⟩,⟨⟨(R u78 Z256 78),Z3690,(R Z7633 u30 30),(R u78 Z256 78)⟩,⟨Z1172,(R Z5144 u120 120),Z1172,Z1172⟩,⟨Z2025,(R Z5858 u120 120),Z2025,Z2025⟩,⟨(R Z2805 u120 120),(R Z6862 u64 64),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z619,Z3868,Z7728,Z619⟩,⟨Z1461,(R Z5308 u120 120),Z1461,Z1461⟩,⟨Z2222,Z6234,Z2222,Z2222⟩,⟨Z2999,Z7194,Z2999,Z2999⟩⟩,⟨⟨Z811,(R (R Z4485 u48 48) u112 112),Z811,Z811⟩,⟨Z1735,(R Z5449 u91 91),Z1735,Z1735⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z6493 u30 30),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨(R Z3232 u64 64),Z7341,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3534,(R Z7502 u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1076,(R Z5009 u15 15),Z1076,Z1076⟩,⟨Z1944,Z5745,Z1944,Z1944⟩,⟨(R Z2714 u120 120),Z6771,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨Z317,Z3743,(R Z7649 u30 30),Z317⟩,⟨(R u32 Z1196 32),(R Z5183 u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2060,Z5970,Z2060,Z2060⟩,⟨(R u117 Z2847 117),(R Z6916 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R (R (R Z4096 u15 15) u48 48) u112 112),(R Z7755 u30 30),(R u78 (R u74 Z679 74) 78)⟩,⟨(R u78 Z1534 78),(R Z5337 u90 90),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6310 u30 30),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u121 Z3039 121),Z7230,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z888,(R (R Z4621 u48 48) u112 112),Z888,Z888⟩,⟨Z1782,(R (R (R Z5488 u48 48) u91 91) u112 112),Z1782,Z1782⟩,⟨(R Z2451 u112 112),(R Z6537 u30 30),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3261,Z7400,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3591,Z7544,(R u4 Z158 4)⟩,⟨Z1118,(R Z5048 u15 15),Z1118,Z1118⟩,⟨Z1974,(R Z5811 u120 120),Z1974,Z1974⟩,⟨(R u53 Z2736 53),Z6795,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3789,Z7674,(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),(R Z5216 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),(R Z6028 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),(R Z6970 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z698 78),Z4188,(R Z7793 u64 64),(R u78 Z698 78)⟩,⟨Z1594,(R Z5388 u90 90),Z1594,Z1594⟩,⟨Z2319,(R Z6362 u30 30),Z2319,Z2319⟩,⟨Z3097,(R Z7252 u30 30),Z3097,Z3097⟩⟩,⟨⟨Z950,Z4683,Z950,Z950⟩,⟨Z1818,Z5531,Z1818,Z1818⟩,⟨Z2585,(R (R Z6567 u30 30) u64 64),Z2585,Z2585⟩,⟨Z3339,Z7425,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3637,(R Z7589 u30 30),(R u65 Z202 65)⟩,⟨Z1136,(R Z5086 u90 90),Z1136,Z1136⟩,⟨Z2004,(R (R Z5840 u48 48) u112 112),Z2004,Z2004⟩,⟨(R u53 Z2754 53),Z6832,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3828,Z7698,(R u1 Z405 1)⟩,⟨(R u32 Z1395 32),Z5267,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2191,(R Z6100 u64 64),Z2191,Z2191⟩,⟨(R u121 Z2943 121),(R Z6999 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z746,(R Z4303 u90 90),(R Z7829 u64 64),Z746⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5407 u90 90),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R (R Z2372 u14 14) u48 48),Z6442,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3158,Z7281,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z989 4),(R Z4919 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),(R (R Z5571 u48 48) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2647,Z6642,Z2647,Z2647⟩,⟨Z3386,(R Z7445 u30 30),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3491,Z7468,(R u65 Z30 65)⟩,⟨(R u53 Z1041 53),(R (R (R (R Z4959 u15 15) u48 48) u91 91) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1917 117),Z5699,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2683,(R Z6730 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R u78 Z269 78),Z3719,Z7637,(R u78 Z269 78)⟩,⟨Z1177,Z5163,Z1177,Z1177⟩,⟨Z2029,Z5862,Z2029,Z2029⟩,⟨(R u53 Z2809 53),(R Z6873 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3876,(R Z7733 u30 30),(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1472 u30 30),(R (R Z5318 u90 90) u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2230,(R Z6253 u30 30),Z2230,Z2230⟩,⟨(R u57 Z3003 57),Z7199,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4496,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1740 106),(R (R (R Z5457 u48 48) u91 91) u112 112),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2439,Z6506,Z2439,Z2439⟩,⟨Z3237,(R Z7352 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3540,Z7514,(R u4 Z146 4)⟩,⟨(R Z1098 u30 30),(R Z5030 u15 15),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1949,(R (R Z5789 u48 48) u112 112),Z1949,Z1949⟩,⟨(R Z2718 u120 120),Z6781,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z327,Z3753,Z7657,Z327⟩,⟨Z1209,(R Z5189 u120 120),Z1209,Z1209⟩,⟨(R (R Z2080 u112 112) u120 120),Z5986,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z2878,Z6934,Z2878,Z2878⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),Z4124,(R Z7759 u30 30),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1553,(R (R (R Z5356 u48 48) u90 90) u112 112),Z1553,Z1553⟩,⟨(R (R Z2268 u42 42) u48 48),Z6322,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R Z3074 u64 64),Z7236,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z913 u66 66),(R (R Z4652 u48 48) u112 112),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1790,(R (R (R Z5492 u48 48) u91 91) u112 112),Z1790,Z1790⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6545 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7404,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3596,(R Z7556 u64 64),(R u68 Z169 68)⟩,⟨Z1122,Z5061,Z1122,Z1122⟩,⟨Z1979,(R (R Z5818 u48 48) u112 112),Z1979,Z1979⟩,⟨(R u117 Z2740 117),(R Z6805 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3795,(R Z7681 u64 64),(R u68 Z361 68)⟩,⟨(R Z1310 u30 30),Z5223,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6050,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u57 Z2929 57),Z6976,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z734,(R (R Z4228 u48 48) u112 112),(R Z7802 u64 64),Z734⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5395 u90 90),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2323,Z6394,Z2323,Z2323⟩,⟨Z3101,(R (R Z7256 u30 30) u64 64),Z3101,Z3101⟩⟩,⟨⟨(R Z967 u91 91),(R Z4719 u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1828 4),(R (R Z5552 u48 48) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2602,Z6577,Z2602,Z2602⟩,⟨Z3353,Z7431,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3644,Z7598,(R u65 Z212 65)⟩,⟨Z1151,(R (R Z5098 u91 91) u120 120),Z1151,Z1151⟩,⟨Z2009,(R (R Z5844 u48 48) u112 112),Z2009,Z2009⟩,⟨(R u53 Z2758 53),(R Z6838 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3833,(R Z7704 u64 64),(R Z518 u15 15)⟩,⟨(R u32 Z1401 32),Z5287,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2198,Z6186,Z2198,Z2198⟩,⟨(R u57 Z2947 57),(R Z7021 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z750,(R (R Z4355 u91 91) u120 120),(R Z7841 u64 64),Z750⟩,⟨Z1680,(R Z5411 u90 90),Z1680,Z1680⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6454 u30 30),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7292 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4926 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),Z5586,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2659,Z6658,Z2659,Z2659⟩,⟨Z3424,(R Z7449 u30 30),Z3424,Z3424⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36878 ok36878)
