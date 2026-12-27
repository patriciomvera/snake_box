import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s28008 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 112159112134684) (lf 548869) (lf 548869)) (node (lf 12416524453) (lf 837764095133827116) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323589) (lf 124806919127076) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177933) (lf 114361827197008) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403045515) (lf 1080966174076698682) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 981884780768084022) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564352149) (lf 124807724646468) (lf 14564352149) (lf 14564352149)) (lf 8523800631)) (node (node (lf 118208171548823) (lf 1135039056419192944) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622745) (lf 981902372954128470) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057741) (lf 1044931879969292300) (lf 68725987057741) (lf 68725987057741)) (lf 3326229)) (node (node (lf 104464276209814) (lf 1135024762163740700) (lf 104464276209814) (lf 104464276209814)) (node (lf 98531217785703672605851654) (lf 1022408384407977998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8707908163813707907236) (lf 990895282047385620) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3277145))) (node (node (node (lf 1335443) (lf 139647037456412) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 1144008871808598060) (lf 11745452171) (lf 11745452171)) (node (lf 44535523106831) (lf 124807321796646) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735087) (lf 12752191582) (lf 8523735087) (lf 8523735087))) (node (node (lf 1171471) (lf 1035941173053407310) (lf 1171471) (lf 1171471)) (node (lf 12550840499) (lf 8043744288718243676218) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 1022438074980466758) (lf 52232775720983) (lf 52232775720983)) (lf 2089211)) (node (node (lf 10268893333) (lf 1080958476085461020) (lf 10268893333) (lf 10268893333)) (node (lf 9224218816401005428890) (lf 1080983764853325914) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701911) (lf 990868890144440332) (lf 69825498701911) (lf 69825498701911)) (lf 3162407)) (node (node (lf 12013838499) (lf 1144040757645852700) (lf 12013838499) (lf 12013838499)) (node (lf 7047028807) (lf 124806382125076) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243881) (lf 747680007824130070) (lf 62129454243881) (lf 62129454243881)) (lf 3457381))) (node (node (node (lf 319495) (lf 1144008872278605868) (lf 319495) (lf 319495)) (node (lf 103915728511141) (lf 963865984212058158) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071970524325265550) (lf 124808529838160) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488510992464) (lf 891820484667686980) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957263) (lf 119855827910746) (lf 5435957263) (lf 5435957263)) (node (lf 103915996995733) (lf 8412643151291691417676) (lf 103915996995733) (lf 103915996995733)) (node (lf 12691792317210438467608) (lf 138003474006108) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 140204511707326)) (node (node (lf 120407194820747) (lf 1144013269854748700) (lf 120407194820747) (lf 120407194820747)) (node (lf 140200551866527) (lf 1144046255204073568) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690051153) (lf 693632414249074702) (lf 53332690051153) (lf 53332690051153)) (lf 3408183)) (node (node (lf 6641602578041397330052) (lf 918821191845249054) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638143177) (lf 1022408384944848918) (lf 15638143177) (lf 15638143177)) (node (lf 909387) (lf 101166882177050) (lf 909387) (lf 909387)) (lf 3359091))) (node (node (node (lf 1253509) (lf 1135006071070359604) (lf 1253509) (lf 1253509)) (node (lf 1360147563759878182) (lf 9298122882434240004148) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 114912791199944) (lf 124809335210076) (lf 114912791199944) (lf 114912791199944)) (lf 974899)) (node (node (lf 12013756563) (lf 139646903238752) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 8855401038958056620110) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584816600607743361050) (lf 792718206208000012) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260681)) (node (node (lf 6241361933) (lf 927853678659469340) (lf 6241361933) (lf 6241361933)) (node (lf 14161633475) (lf 96766419492876) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 7674521155976508391444) (lf 1859683) (lf 1859683)) (lf 3293511)) (node (node (lf 127005875364007) (lf 1080950779504492574) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921925) (lf 124806919045146) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859755) (lf 990888686051360804) (lf 1859755) (lf 1859755)) (lf 3441023)))) (node (node (node (node (lf 548883) (lf 8926265372) (lf 548883) (lf 548883)) (node (lf 15637881001) (lf 8486421102795223040044) (lf 15637881001) (lf 15637881001)) (node (lf 121509793800333) (lf 1022424878559035428) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676909) (lf 12752126046) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624369291) (lf 1144016568994218042) (lf 13624369291) (lf 13624369291)) (node (lf 132503030849705) (lf 1135007169977778230) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832836805) (lf 138003474792540) (lf 14832836805) (lf 14832836805)) (lf 15638143161)) (node (node (lf 6715326495144419672198) (lf 1144052852743716988) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1414197357163462682) (lf 9371927891819419615318) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 12839366271999406604316) (lf 990895281510514700) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3277079)) (node (node (lf 6509813789) (lf 1135026961187029020) (lf 6509813789) (lf 6509813789)) (node (lf 118211393151171) (lf 124807187382286) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798918) (lf 104463537520660) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391835))) (node (node (node (lf 1089541) (lf 86870344859678) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 9372026947921477763116) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 1022431475763118118) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194319) (lf 990900782289879110) (lf 16175194319) (lf 16175194319))) (node (node (lf 81605370723245044590043142) (lf 1135020364855738446) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12282388643) (lf 9371927876426256826426) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1022435876628267088) (lf 52232641372183) (lf 52232641372183)) (lf 139104127525053)) (node (node (lf 14563877013) (lf 927837185984806940) (lf 14563877013) (lf 14563877013)) (node (lf 139100906021037) (lf 8855464095949909688410) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701855) (lf 5682272792713718054926) (lf 69825498701855) (lf 69825498701855)) (lf 3375405)) (node (node (lf 1351717) (lf 774706003769131038) (lf 1351717) (lf 1351717)) (node (lf 5973352521) (lf 124807321649172) (lf 5973352521) (lf 5973352521)) (node (lf 16175145191) (lf 1044931880640380950) (lf 16175145191) (lf 16175145191)) (lf 3424615))) (node (node (node (lf 1368199) (lf 963865986829303854) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 1135002771931267118) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843434569) (lf 138003474677852) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057856721) (lf 972886377472131142) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1204243) (lf 125353251864672) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 9371927886321861476428) (lf 101716973625493) (lf 101716973625493)) (node (lf 1549291054346862616) (lf 7674485122781442850828) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 1040481)) (node (node (lf 837756402512576650) (lf 981884780365135900) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200551768223) (lf 9372081021903331885156) (lf 140200551768223) (lf 140200551768223)) (node (lf 6510338137) (lf 936845489046421518) (lf 6510338137) (lf 6510338137)) (lf 3391803)) (node (node (lf 8412526040113757855876) (lf 927828391100006430) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6107553867) (lf 1022424877619511318) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 96767358779418) (lf 614443) (lf 614443)) (lf 3252619))) (node (node (node (lf 1646745) (lf 927841587856785462) (lf 1646745) (lf 1646745)) (node (lf 97318524510351) (lf 9371972909123995729972) (lf 97318524510351) (lf 97318524510351)) (node (lf 131955422757064) (lf 124807724630084) (lf 131955422757064) (lf 131955422757064)) (lf 2056419)) (node (node (lf 83417800140907063963435012) (lf 1080989263820882020) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107859607) (lf 8855419053356566134862) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020867820241098) (lf 7674539165976971395084) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3195149)) (node (node (lf 2080595983) (lf 1035940071326973980) (lf 2080595983) (lf 2080595983)) (node (lf 97926681079912863791333380) (lf 1022424876948422668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 855768601528057876) (lf 1892579) (lf 1892579)) (lf 3490125)) (node (node (lf 8486322024707362447494) (lf 9371972897029367824414) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 51132727140421) (lf 138001461231642) (lf 51132727140421) (lf 51132727140421)) (node (lf 9224444023323630321834) (lf 936845490657034278) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 125353251864583)))) (node (node (node (node (lf 1335429) (lf 125353386082332) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 963864884700430380) (lf 3959808043) (lf 3959808043)) (node (lf 8117504253868195217548) (lf 1022438072698765348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211047) (lf 936857585956028486) (lf 7584211047) (lf 7584211047))) (node (node (lf 80999653353768227677749252) (lf 1080976069681348684) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131953275027628) (lf 9372026953419035902006) (lf 131953275027628) (lf 131953275027628)) (node (lf 120960776290500) (lf 1022425980218163268) (lf 120960776290500) (lf 120960776290500)) (lf 15571026104)) (node (node (lf 7896026205551422750854) (lf 963857187447488540) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105016045559979) (lf 1135024762163822678) (lf 105016045559979) (lf 105016045559979)) (node (lf 139103053766861) (lf 972881982512627724) (lf 139103053766861) (lf 139103053766861)) (lf 3522845)) (node (node (lf 237585) (lf 131948912312348) (lf 237585) (lf 237585)) (node (lf 8486430125394151096454) (lf 1022431474152505358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 990873288190951444) (lf 131407143297191) (lf 131407143297191)) (lf 3539291))) (node (node (node (lf 565253) (lf 1134993976442454046) (lf 565253) (lf 565253)) (node (lf 1351139264859291660) (lf 837765194645454894) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 131405666967695) (lf 1044959919260631078) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911023) (lf 120958896291932) (lf 16040911023) (lf 16040911023))) (node (node (lf 113811198828687) (lf 117656670437462) (lf 113811198828687) (lf 113811198828687)) (node (lf 6863008549520194945170) (lf 1144016568389992506) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441649815) (lf 138002668699728) (lf 119311441649815) (lf 119311441649815)) (lf 1139548160517701820)) (node (node (lf 32437673631771) (lf 1026916379263352860) (lf 32437673631771) (lf 32437673631771)) (node (lf 138551150198964) (lf 9372081016405773746266) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364451407) (lf 855766402102116366) (lf 69825364451407) (lf 69825364451407)) (lf 3506477)) (node (node (lf 88255274378863047984037892) (lf 819742000042917918) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399367) (lf 1130517865612050452) (lf 14027399367) (lf 14027399367)) (node (lf 16175145189) (lf 990895282181603350) (lf 16175145189) (lf 16175145189)) (lf 3359083))) (node (node (node (lf 335889) (lf 1080959577141149742) (lf 335889) (lf 335889)) (node (lf 6936768500368374268044) (lf 9372080992216517935150) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843418129) (lf 15235252408) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367919587536) (lf 990906273539784784) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1812127763) (lf 126452897726560) (lf 1812127763) (lf 1812127763)) (node (lf 828761849185206420) (lf 1135019264605683788) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564384921) (lf 846758103201513484) (lf 14564384921) (lf 14564384921)) (lf 3195139)) (node (node (lf 981886983751221386) (lf 1080963973643681820) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1144019321196232862) (lf 1022395190134030348) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 794719) (lf 104463134867470) (lf 794719) (lf 794719)) (lf 3522875)) (node (node (lf 56628540203047) (lf 963857188119035934) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980235) (lf 1022435872735952918) (lf 13758980235) (lf 13758980235)) (node (lf 2056429) (lf 990895282450038810) (lf 2056429) (lf 2056429)) (lf 3375485))) (node (node (node (lf 1006739467) (lf 1080963975053443126) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221903) (lf 9372080995515052818484) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794259) (lf 138002669469776) (lf 1794259) (lf 1794259)) (lf 1859763)) (node (node (lf 12147957909) (lf 1144039658604183652) (lf 12147957909) (lf 12147957909)) (node (lf 855785096552530070) (lf 1035941170838765646) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1126020317460381850) (lf 828752500785184780) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162383)) (node (node (lf 6375596047) (lf 981897974504865820) (lf 6375596047) (lf 6375596047)) (node (lf 15369543875) (lf 1022438071088152588) (lf 15369543875) (lf 15369543875)) (node (lf 59930430971941) (lf 855774099086278676) (lf 59930430971941) (lf 59930430971941)) (lf 3244369)) (node (node (lf 7046766631) (lf 9372080983420424912926) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939109294114947084) (lf 1022435873004388378) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501029) (lf 104464745480230) (lf 8389501029) (lf 8389501029)) (lf 95666437472284)))) (node (node (node (node (lf 1597575) (lf 131950455947292) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 9371927868729675431980) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898083468) (lf 124806919143462) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735143) (lf 118759067730008) (lf 8523735143) (lf 8523735143))) (node (node (lf 94567463469188) (lf 1144026464598868044) (lf 94567463469188) (lf 94567463469188)) (node (lf 3691421747) (lf 8855355991966666555450) (lf 3691421747) (lf 3691421747)) (node (lf 120960776175764) (lf 124807723860036) (lf 120960776175764) (lf 120960776175764)) (lf 1040507)) (node (node (lf 5972893719) (lf 1080950779503951900) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276699) (lf 9372026971011221946454) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034767) (lf 891789698342109196) (lf 53332690034767) (lf 53332690034767)) (lf 3277089)) (node (node (lf 10625756948515482959888) (lf 1080989262411497500) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 1646665) (lf 1044959917650018318) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 8117261029244364079126) (lf 1908841) (lf 1908841)) (lf 3318163))) (node (node (node (lf 1613957) (lf 94566926254124) (lf 1613957) (lf 1613957)) (node (lf 103915728511147) (lf 8043699246124900122670) (lf 103915728511147) (lf 103915728511147)) (node (lf 936862535504150670) (lf 15235268784) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1974385) (lf 114361960742992) (lf 1974385) (lf 1974385))) (node (node (lf 927837191354310790) (lf 1135024762902249558) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 103916265447603) (lf 9371981919621785370682) (lf 103916265447603) (lf 103916265447603)) (node (lf 118761685827734) (lf 124809066037336) (lf 118761685827734) (lf 118761685827734)) (lf 17114808558)) (node (node (lf 50031738707979) (lf 837768490630152220) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015911309471) (lf 1080990361923141728) (lf 105015911309471) (lf 105015911309471)) (node (lf 52232641437727) (lf 792718206342217742) (lf 52232641437727) (lf 52232641437727)) (lf 3457327)) (node (node (lf 125905692565667) (lf 9297996769550045495326) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270277) (lf 124804502634516) (lf 14564270277) (lf 14564270277)) (node (lf 8855486620552901755048) (lf 891795195900248086) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3539307))) (node (node (node (lf 79791760605869320014184452) (lf 1144009971924451374) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709974640019669132) (lf 9371783757939645825076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858317001) (lf 138001998348358) (lf 114912858317001) (lf 114912858317001)) (lf 1085498367650955440)) (node (node (lf 14161191059) (lf 131950455947360) (lf 14161191059) (lf 14161191059)) (node (lf 1396180759362289702) (lf 9372081008709192351820) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 52233044189211) (lf 666609716973174796) (lf 52233044189211) (lf 52233044189211)) (lf 3383707)) (node (node (lf 15944730714125) (lf 1026922976333217820) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570650179) (lf 1022407284762116108) (lf 5570650179) (lf 5570650179)) (node (lf 6510288977) (lf 891790797853736974) (lf 6510288977) (lf 6510288977)) (lf 3342661)) (node (node (lf 96218610196643) (lf 9298140884738121613342) (lf 96218610196643) (lf 96218610196643)) (node (lf 14698504387) (lf 1044959918186889238) (lf 14698504387) (lf 14698504387)) (node (lf 2056431) (lf 936833391197290522) (lf 2056431) (lf 2056431)) (lf 3506557))) (node (node (node (lf 9597722763) (lf 1144014369970962486) (lf 9597722763) (lf 9597722763)) (node (lf 131404458745999) (lf 918834385984782390) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569923) (lf 138003474776156) (lf 14698569923) (lf 14698569923)) (lf 8389566517)) (node (node (lf 47832447049751) (lf 1135033558861054054) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 8486529207877977800782) (lf 12416639157) (lf 12416639157)) (node (lf 53332555816989) (lf 104465416945676) (lf 53332555816989) (lf 53332555816989)) (lf 3326223)) (node (node (lf 105014032031895) (lf 1144027563506122780) (lf 105014032031895) (lf 105014032031895)) (node (lf 8412634141899923931268) (lf 1022398488803180558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280612) (lf 936845489449074708) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473751)) (node (node (lf 11879653543) (lf 819749696624312364) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 137999044821018) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389500973) (lf 114361558761552) (lf 8389500973) (lf 8389500973)) (lf 100064484048924))))) (node (node (node (node (node (lf 90119) (lf 112159246352412) (lf 90119) (lf 90119)) (node (lf 15637749925) (lf 7600977387255553949740) (lf 15637749925) (lf 15637749925)) (node (lf 114912724033677) (lf 124807187562532) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177901) (lf 120958896963676) (lf 16175177901) (lf 16175177901))) (node (node (lf 11476787339) (lf 1135009369605242938) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 1026920777310273590) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832787653) (lf 124807858864198) (lf 14832787653) (lf 14832787653)) (lf 7986798679)) (node (node (lf 100615985488019) (lf 1135039056553410672) (lf 100615985488019) (lf 100615985488019)) (node (lf 833265998702641304) (lf 8412697199984778100822) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332555702301) (lf 103366442188812) (lf 53332555702301) (lf 53332555702301)) (lf 3162391)) (node (node (lf 104464276209806) (lf 1144031961552699420) (lf 104464276209806) (lf 104464276209806)) (node (lf 98531217821732469624815622) (lf 124806382075918) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1062975421309026468) (lf 103364025892884) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3293529))) (node (node (node (lf 1597587) (lf 927828393717252126) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 9371972904725949218860) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784527) (lf 138001461329958) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449731119) (lf 118760008024152) (lf 7449731119) (lf 7449731119))) (node (node (lf 43433863667727) (lf 1080977169192976462) (lf 43433863667727) (lf 43433863667727)) (node (lf 12148170915) (lf 963872581281824826) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 124807858077766) (lf 48934106488855) (lf 48934106488855)) (lf 2056411)) (node (node (lf 12416393367) (lf 1144008871808172060) (lf 12416393367) (lf 12416393367)) (node (lf 9224227823600260169882) (lf 1135026961187078234) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690001951) (lf 855765302590472206) (lf 53332690001951) (lf 53332690001951)) (lf 3211559)) (node (node (lf 11476983971) (lf 1135039055815114780) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 124806918995988) (lf 5436416069) (lf 5436416069)) (node (lf 13282128667113555558440) (lf 936845489583292438) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539301))) (node (node (node (lf 581639) (lf 1144008872412823596) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 981880382721572910) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 124809066709080) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 936856480941473860) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 139277) (lf 1135026961925505114) (lf 139277) (lf 139277)) (node (lf 99517816152213) (lf 963882476886474828) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549291054346977304) (lf 1044959922884509788) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 8523849825)) (node (node (lf 120409073901723) (lf 837769590141796380) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642808479) (lf 1144052852273938528) (lf 105015642808479) (lf 105015642808479)) (node (lf 6510338141) (lf 792723703900438542) (lf 6510338141) (lf 6510338141)) (lf 3424567)) (node (node (lf 8412490009117514285188) (lf 9298077834343338311710) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 96767090384918) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 103365905432602) (lf 909355) (lf 909355)) (lf 3391859))) (node (node (node (lf 1384581) (lf 1135006071204577332) (lf 1384581) (lf 1384581)) (node (lf 1360147563759878158) (lf 1080962874132398132) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1080978823360118984) (lf 15235219550) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 811059)) (node (node (lf 14161240211) (lf 139646433230855) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 9298122896727891165262) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825607806998102042) (lf 828747003226963980) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3293449)) (node (node (lf 10478164980977407000588) (lf 981896874993221660) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8338874188302428700867) (lf 124806918930444) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 827491) (lf 675621314274443284) (lf 827491) (lf 827491)) (lf 3342663)) (node (node (lf 6715398561535624495238) (lf 1134993975838244894) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51132458688581) (lf 124807187480602) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056395) (lf 990895283121127460) (lf 2056395) (lf 2056395)) (lf 3473791)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6442680327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 927836087681400876) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1022425978070679588) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484301) (lf 936856486444400708) (lf 16980484301) (lf 16980484301))) (node (node (lf 7453250302387237781643) (lf 112159112298572) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030833321) (lf 1144014369366736950) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832836757) (lf 15235268702) (lf 14832836757) (lf 14832836757)) (lf 1900760)) (node (node (lf 7895918115861830975622) (lf 1144052852877934716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1414197357163397146) (lf 1026938369496318038) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 12839492374438441746460) (lf 103363489021964) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 3293463)) (node (node (lf 794655) (lf 1144034160575987740) (lf 794655) (lf 794655)) (node (lf 127007486173379) (lf 138001326915598) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798886) (lf 8117504222524730900500) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440987))) (node (node (node (lf 106501) (lf 86870479077406) (lf 106501) (lf 106501)) (node (lf 24741897609229) (lf 9372080991117006307372) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858300615) (lf 1022435873809694758) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194287) (lf 114361826525264) (lf 16175194287) (lf 16175194287))) (node (node (lf 96217938911371) (lf 1144027564110495822) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282388627) (lf 1035930175722487866) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 1130522267685158992) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 139105000063196)) (node (node (lf 14564139161) (lf 963865983540641820) (lf 14564139161) (lf 14564139161)) (node (lf 139100905971885) (lf 9371972930014716657754) (lf 139100905971885) (lf 139100905971885)) (node (lf 52232909938767) (lf 792716007318929422) (lf 52232909938767) (lf 52232909938767)) (lf 3391789)) (node (node (lf 29140078370853) (lf 9371720695450234617886) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047094345) (lf 1022424877485293588) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404873) (lf 990893083158347798) (lf 132506789404873) (lf 132506789404873)) (lf 3457383))) (node (node (node (lf 1630343) (lf 95666437881902) (lf 1630343) (lf 1630343)) (node (lf 103915460010125) (lf 1144009971320225838) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192783) (lf 15235154014) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856689) (lf 990900775981645894) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1543675923) (lf 125351037239303) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 1026932871938179148) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384969) (lf 639588119208902668) (lf 14564384969) (lf 14564384969)) (lf 1024113)) (node (node (lf 981871590588432522) (lf 100062001020956) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 860289795624386718) (lf 9298240003512342544486) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510338137) (lf 101164599984142) (lf 6510338137) (lf 6510338137)) (lf 3440955)) (node (node (lf 1368103) (lf 8855364983772758523934) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 1022425977131155478) (lf 13893214411) (lf 13893214411)) (node (lf 109412288176133264657432618) (lf 1044931880908816410) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3449251))) (node (node (node (lf 1646761) (lf 963870384875814966) (lf 1646761) (lf 1646761)) (node (lf 105015240155303) (lf 9298194940028278063156) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 124807858847814) (lf 1728595) (lf 1728595)) (lf 2056403)) (node (node (lf 10182728842672787832836) (lf 1080989262411497479) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015642841239) (lf 9298140911126400680014) (lf 105015642841239) (lf 105015642841239)) (node (lf 1126020867820241050) (lf 8117261023746805940236) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3244301)) (node (node (lf 6375596059) (lf 1080976068271767580) (lf 6375596059) (lf 6375596059)) (node (lf 11953940561512800755716) (lf 1022425976460066828) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1859779) (lf 7674539170375017906196) (lf 1859779) (lf 1859779)) (lf 3440975)) (node (node (lf 8486322024707295297670) (lf 9371981904228622581790) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 1022424877887946778) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389533805) (lf 990888686185578534) (lf 8389533805) (lf 8389533805)) (lf 86870344319004)))) (node (node (node (node (lf 1597573) (lf 126452763508764) (lf 1597573) (lf 1597573)) (node (lf 3959775243) (lf 9298122878036193493036) (lf 3959775243) (lf 3959775243)) (node (lf 8707800064226900869260) (lf 124805576376356) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523751535) (lf 990906279042711632) (lf 8523751535) (lf 8523751535))) (node (node (lf 81000833945388945089052676) (lf 1080976068271767559) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131953275027624) (lf 9372080996614564446262) (lf 131953275027624) (lf 131953275027624)) (node (lf 120960776290452) (lf 1022431477776384068) (lf 120960776290452) (lf 120960776290452)) (lf 15571026104)) (node (node (lf 1253401) (lf 981871586225405980) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 1144031961552781398) (lf 105016045559963) (lf 105016045559963)) (node (lf 16980353229) (lf 990896381022142476) (lf 16980353229) (lf 16980353229)) (lf 3178785)) (node (node (lf 794653) (lf 138546787385372) (lf 794653) (lf 794653)) (node (lf 8486466154191170060422) (lf 1022435872199081998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1071984270166999238) (lf 792718206879088662) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3195229))) (node (node (node (lf 1155205) (lf 1144001175697211422) (lf 1155205) (lf 1155205)) (node (lf 11068532857727317475340) (lf 8855274920576303972398) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 113813078204559) (lf 15235219632) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718415) (lf 107764890976324) (lf 17114718415) (lf 17114718415))) (node (node (lf 783713206178758790) (lf 117656804655190) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482805) (lf 8486529196882861523002) (lf 1482805) (lf 1482805)) (node (lf 118761685926086) (lf 1044959922079203408) (lf 118761685926086) (lf 118761685926086)) (lf 2089087)) (node (node (lf 50029859676187) (lf 1035923578652311580) (lf 50029859676187) (lf 50029859676187)) (node (lf 138551150198956) (lf 1080989262411497568) (lf 138551150198956) (lf 138551150198956)) (node (lf 52232909873183) (lf 7674521152677973508110) (lf 52232909873183) (lf 52232909873183)) (lf 3522861)) (node (node (lf 88255274414894044227608580) (lf 8855256897381701435422) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14564270279) (lf 1022435872601735188) (lf 14564270279) (lf 14564270279)) (node (lf 15638241481) (lf 103364160110614) (lf 15638241481) (lf 15638241481)) (lf 3391851))) (node (node (node (lf 598033) (lf 1135002772535476270) (lf 598033) (lf 598033)) (node (lf 8707709976289488486564) (lf 819754094670823476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553310987325458780586000) (lf 15235268792) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085498367919587504) (lf 990910671586295896) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10134659219) (lf 131948912312325) (lf 10134659219) (lf 10134659219)) (node (lf 846776247694688404) (lf 1144026463994642508) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777865) (lf 855765302456254476) (lf 1777865) (lf 1777865)) (lf 3416479)) (node (node (lf 1946378261) (lf 1135007169977434140) (lf 1946378261) (lf 1946378261)) (node (lf 1144019320927797406) (lf 1022398488668962828) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510321753) (lf 7305793436785970806798) (lf 6510321753) (lf 6510321753)) (lf 3350935)) (node (node (lf 88858040197222780681601030) (lf 8855401012569777553438) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198019) (lf 1022438071759241238) (lf 13893198019) (lf 13893198019)) (node (lf 1941707) (lf 103364428546074) (lf 1941707) (lf 1941707)) (lf 3416479))) (node (node (node (lf 1812045835) (lf 1080963975187660854) (lf 1812045835) (lf 1812045835)) (node (lf 105015105904783) (lf 837769592691966006) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728707) (lf 124809066807384) (lf 1728707) (lf 1728707)) (lf 1728691)) (node (node (lf 810731505810817156) (lf 1144039658738401380) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 828762948696850582) (lf 1080977167783559246) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1810525) (lf 846766899294666764) (lf 1810525) (lf 1810525)) (lf 3211535)) (node (node (lf 52228882915343) (lf 113256140750876) (lf 52228882915343) (lf 52228882915343)) (node (lf 13758963909) (lf 1130524462145044492) (lf 13758963909) (lf 13758963909)) (node (lf 57731139018789) (lf 8117315071340380995604) (lf 57731139018789) (lf 57731139018789)) (lf 3260753)) (node (node (lf 7046766629) (lf 783720899605282860) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939107644646129676) (lf 1022438072027676698) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 891803991993270310) (lf 7315693645) (lf 7315693645)) (lf 95666571690012)))) (node (node (node (node (lf 1204363) (lf 138547391594524) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 1035922479141093420) (lf 11611234443) (lf 11611234443)) (node (lf 1695823) (lf 138001058676774) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 1044956071641022556) (lf 7449927759) (lf 7449927759))) (node (node (lf 112159649513604) (lf 963883579015348302) (lf 112159649513604) (lf 112159649513604)) (node (lf 3959857203) (lf 927843784262795322) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 1044959921273897028) (lf 1761367) (lf 1761367)) (lf 1007707)) (node (node (lf 204821) (lf 1134993975837704220) (lf 204821) (lf 204821)) (node (lf 9224227824150620029098) (lf 9372081014206750490710) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701915) (lf 8117504218126684389388) (lf 69825498701915) (lf 69825498701915)) (lf 3326241)) (node (node (lf 2617548835) (lf 1144039658134208540) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 1022399588717477908) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 693636812295585814) (lf 62129454243941) (lf 62129454243941)) (lf 3514795))) (node (node (node (lf 1105927) (lf 1080958477495304236) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 918829987938271278) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781587041621250719886) (lf 16845881520) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129722695761) (lf 118760007254104) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7600842271574514024582) (lf 1144031962022789206) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 101716973740197) (lf 9298239979323086733370) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211594469526) (lf 138003205570648) (lf 118211594469526) (lf 118211594469526)) (lf 140204511707326)) (node (node (lf 102815008776339) (lf 98962489376796) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551866551) (lf 1135033558256894048) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364418591) (lf 855768601125404686) (lf 69825364418591) (lf 69825364418591)) (lf 3522863)) (node (node (lf 99517413531813) (lf 9371783745845017919518) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638012101) (lf 1044959918052671508) (lf 15638012101) (lf 15638012101)) (node (lf 893027) (lf 936831192174034966) (lf 893027) (lf 893027)) (lf 3285391))) (node (node (node (lf 1253511) (lf 98964972765236) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488437388) (lf 7600977391653600460852) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178595533) (lf 124808529903696) (lf 132505178595533) (lf 132505178595533)) (lf 1085497268139327664)) (node (node (lf 10403111059) (lf 138547391594592) (lf 10403111059) (lf 10403111059)) (node (lf 1396180759362289686) (lf 8043744299713359953998) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 104576584825608357357961290) (lf 855766401967898636) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3178761)) (node (node (lf 51129237069837) (lf 1035930175722176540) (lf 51129237069837) (lf 51129237069837)) (node (lf 13356277955) (lf 1022408384273760268) (lf 13356277955) (lf 13356277955)) (node (lf 6510288977) (lf 936826794127523854) (lf 6510288977) (lf 6510288977)) (lf 3162439)) (node (node (lf 100617059377319) (lf 9371927861033094037534) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698504331) (lf 1022407285701640218) (lf 14698504331) (lf 14698504331)) (node (lf 1958091) (lf 990876586725834778) (lf 1958091) (lf 1958091)) (lf 3359103))) (node (node (node (lf 10403029131) (lf 927843786880041018) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 927841585239539766) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569875) (lf 15235252318) (lf 14698569875) (lf 14698569875)) (lf 7852564533)) (node (node (lf 84022336846697872777953286) (lf 1135033558995271782) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416639145) (lf 9298239990318203011150) (lf 12416639145) (lf 12416639145)) (node (lf 68725718605901) (lf 882802293383659532) (lf 68725718605901) (lf 68725718605901)) (lf 3195157)) (node (node (lf 105014032031887) (lf 981902372551442460) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 1022399588314824718) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 990888684977618964) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178841)) (node (node (lf 12416524455) (lf 8855256905078282829868) (lf 12416524455) (lf 12416524455)) (node (lf 112713566560397) (lf 1044959918455324698) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 120958628528220) (lf 7315497005) (lf 7315497005)) (lf 100064618266652))))) (node (node (node (node (node (lf 155659) (lf 113258623778844) (lf 155659) (lf 155659)) (node (lf 12416589993) (lf 7896125292435443646508) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301325) (lf 138001327095844) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484325) (lf 12617908318) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624270987) (lf 1135009369739460666) (lf 13624270987) (lf 13624270987)) (node (lf 97318524526761) (lf 1035927976699232310) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832787605) (lf 124808529952848) (lf 14832787605) (lf 14832787605)) (lf 7986798647)) (node (node (lf 118208171532435) (lf 1144046255673950320) (lf 118208171532435) (lf 118208171532435)) (node (lf 1531963) (lf 8855419057754612645974) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 990893082487259148) (lf 68725987057693) (lf 68725987057693)) (lf 3211543)) (node (node (lf 104464276177038) (lf 119853210615836) (lf 104464276177038) (lf 104464276177038)) (node (lf 98531217821735768226848774) (lf 124806918946830) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65427989127207) (lf 936853186030469140) (lf 65427989127207) (lf 65427989127207)) (lf 3342681))) (node (node (node (lf 1597603) (lf 963857190736281630) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 9298194935630231552044) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 1022424878693253158) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175194343) (lf 120959031279708) (lf 16175194343) (lf 16175194343))) (node (node (lf 81604190059559036492267526) (lf 1080977169327194190) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 981886979791339578) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 138001997611078) (lf 65426915254295) (lf 65426915254295)) (lf 2056379)) (node (node (lf 14563877015) (lf 837765192095219740) (lf 14563877015) (lf 14563877015)) (node (lf 103916399665325) (lf 1144034160576036954) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701903) (lf 7674512145478718750734) (lf 69825498701903) (lf 69825498701903)) (lf 3309863)) (node (node (lf 12013854883) (lf 1144046255204073500) (lf 12013854883) (lf 12013854883)) (node (lf 5973286981) (lf 124807187431444) (lf 5973286981) (lf 5973286981)) (node (lf 13282160193960214593576) (lf 990888685111836694) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3359079))) (node (node (node (lf 1171591) (lf 810743599364210734) (lf 1171591) (lf 1171591)) (node (lf 103915728511117) (lf 1035923578652721198) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412365) (lf 120958091026524) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192074417) (lf 990899676470018116) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5435957261) (lf 1144034161046044762) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447589) (lf 981896875395989580) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549287205854838808) (lf 127558583386206) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 1040509)) (node (node (lf 120409073868947) (lf 927841584031383580) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551833775) (lf 9371981942711529554020) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510338141) (lf 7969741115451901263886) (lf 6510338141) (lf 6510338141)) (lf 3473719)) (node (node (lf 8412526037914533249156) (lf 7896134291938117009438) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302231115) (lf 124807187447830) (lf 5302231115) (lf 5302231115)) (node (lf 811083) (lf 936845489851727898) (lf 811083) (lf 811083)) (lf 3424627))) (node (node (node (lf 1646725) (lf 1144013270325116980) (lf 1646725) (lf 1646725)) (node (lf 11142328842320922066958) (lf 1135006070466150452) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 131955422773452) (lf 127558584041576) (lf 131955422773452) (lf 131955422773452)) (lf 679987)) (node (node (lf 7748434236364146507923) (lf 139647037456480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 9371909873022863589454) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510733439131) (lf 846761401736445964) (lf 121510733439131) (lf 121510733439131)) (lf 3326217)) (node (node (lf 1302559) (lf 112156629106716) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 124807187365900) (lf 1613893) (lf 1613893)) (node (lf 843875) (lf 792718206744870932) (lf 843875) (lf 843875)) (lf 3375437)) (node (node (lf 8486285992611741450374) (lf 1144001175227203614) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 42336231399437) (lf 138001327013914) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056363) (lf 104464611262500) (lf 2056363) (lf 2056363)) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 9060483100) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 9298086849239174463532) (lf 3154485291) (lf 3154485291)) (node (lf 130306960629901) (lf 1022431475628900388) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484269) (lf 990899681972944964) (lf 16980484269) (lf 16980484269))) (node (node (lf 1155085) (lf 112159246516300) (lf 1155085) (lf 1155085)) (node (lf 97318457409704) (lf 9298194941127789690934) (lf 97318457409704) (lf 97318457409704)) (node (lf 14564237461) (lf 16845881438) (lf 14564237461) (lf 14564237461)) (lf 1900728)) (node (node (lf 7896026202252887867526) (lf 918821190502694940) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11585104749883086422042) (lf 1035945568885276758) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832853197) (lf 891817189219811340) (lf 14832853197) (lf 14832853197)) (lf 3326231)) (node (node (lf 237593) (lf 125351037239324) (lf 237593) (lf 237593)) (node (lf 127008023044291) (lf 1022424877082640398) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563297027211302) (lf 936830092662407188) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473755))) (node (node (node (lf 172037) (lf 1080950780913909790) (lf 172037) (lf 172037)) (node (lf 1351104630041640972) (lf 9371756733043346669614) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912858300559) (lf 1022438072832983078) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718439) (lf 990910677894529112) (lf 17114718439) (lf 17114718439))) (node (node (lf 113810124955787) (lf 981902375437156438) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550824099) (lf 1080966172667281466) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038389123694614) (lf 1022438075651555408) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 139105000063164)) (node (node (lf 972878684850667668) (lf 981880382318559260) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 103916332548268) (lf 9298239996915272777818) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364451415) (lf 828744804337893390) (lf 69825364451415) (lf 69825364451415)) (lf 3440941)) (node (node (lf 55528894341157) (lf 783713203023888414) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047159881) (lf 1022425976996937748) (lf 7047159881) (lf 7047159881)) (node (lf 15638257865) (lf 101165136855062) (lf 15638257865) (lf 15638257865)) (lf 3539303))) (node (node (node (lf 139271) (lf 95666572099630) (lf 139271) (lf 139271)) (node (lf 130303739076749) (lf 9371972905825460846638) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434513) (lf 16845766750) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057660081) (lf 8117540284307098763344) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812111379) (lf 125353386082400) (lf 1812111379) (lf 1812111379)) (node (lf 846777897163571364) (lf 1035940071327137868) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1777879) (lf 5682263784414951669772) (lf 1777879) (lf 1777879)) (lf 1024097)) (node (node (lf 981886983952621714) (lf 1026920777309929500) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1144019321196298414) (lf 9372081023002843512934) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6510338129) (lf 990895281644732430) (lf 6510338129) (lf 6510338129)) (lf 3473723)) (node (node (lf 56628540153895) (lf 9371873817837565493278) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980291) (lf 1022431474689376278) (lf 13758980291) (lf 13758980291)) (node (lf 1958125) (lf 990893083426783258) (lf 1958125) (lf 1958125)) (lf 3187075))) (node (node (node (lf 900812294652477572) (lf 100064484393014) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 97318524477583) (lf 9371981916323250487348) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 138001998381126) (lf 6107619411) (lf 6107619411)) (lf 2056371)) (node (node (lf 10268876947) (lf 1135032459349426276) (lf 10268876947) (lf 10268876947)) (node (lf 105015642742935) (lf 9371927887421373104206) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126020867820175514) (lf 693631314737446924) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3260685)) (node (node (lf 2080563215) (lf 1135019264605519900) (lf 2080563215) (lf 2080563215)) (node (lf 13758931139) (lf 1022431474018287628) (lf 13758931139) (lf 13758931139)) (node (lf 1859747) (lf 8117261028144852451348) (lf 1859747) (lf 1859747)) (lf 3457359)) (node (node (lf 1384489) (lf 9298239963929923944478) (lf 1384489) (lf 1384489)) (node (lf 51132727140365) (lf 1022425977399590938) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194637) (lf 1044931881714122790) (lf 7584194637) (lf 7584194637)) (lf 86870478536732)))) (node (node (node (node (lf 1138823) (lf 126452897726492) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 9371909854331165917228) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132620) (lf 1044959919126413348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211023) (lf 114361021218896) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017446539126980612) (lf 1135019265209892940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131953275011240) (lf 7600977394952135344186) (lf 131953275011240) (lf 131953275011240)) (node (lf 118761350267028) (lf 1022435875822960708) (lf 118761350267028) (lf 118761350267028)) (lf 2056315)) (node (node (lf 1677910037) (lf 86867861291036) (lf 1677910037) (lf 1677910037)) (node (lf 103916399648923) (lf 9371972927815693402198) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553297944780) (lf 104463000649740) (lf 138553297944780) (lf 138553297944780)) (lf 3211553)) (node (node (lf 794649) (lf 139646433230876) (lf 794649) (lf 794649)) (node (lf 8486466157489772093574) (lf 1022438071222370318) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1071984270166999206) (lf 855768601662275606) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3342685))) (node (node (node (lf 1220741) (lf 1144001175831429150) (lf 1220741) (lf 1220741)) (node (lf 1351139264859242508) (lf 9371783754641110941742) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 131405532684431) (lf 12617908323) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718383) (lf 108864402604102) (lf 17114718383) (lf 17114718383))) (node (node (lf 927828394254614662) (lf 1035945571099918422) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1387172460461703204) (lf 8855464078357723643962) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 118761685926038) (lf 990910671921840216) (lf 118761685926038) (lf 118761685926038)) (lf 8523735135)) (node (node (lf 50031738724379) (lf 1080959575597105180) (lf 50031738724379) (lf 50031738724379)) (node (lf 138551150149804) (lf 1135032458745249888) (lf 138551150149804) (lf 138551150149804)) (node (lf 69825364451359) (lf 8117243010447808053262) (lf 69825364451359) (lf 69825364451359)) (lf 3408175)) (node (node (lf 99517145063587) (lf 837756398552432670) (lf 99517145063587) (lf 99517145063587)) (node (lf 15638012103) (lf 1022438071625023508) (lf 15638012103) (lf 15638012103)) (node (lf 16175145161) (lf 104463671738390) (lf 16175145161) (lf 16175145161)) (lf 3457387))) (node (node (node (lf 335897) (lf 1135002772669693998) (lf 335897) (lf 335897)) (node (lf 8707655931444491223180) (lf 9297978767246163886132) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553901350691461298454544) (lf 124807724597316) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8892402629997261095088) (lf 1044956066809102428) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403094675) (lf 131950321729632) (lf 10403094675) (lf 10403094675)) (node (lf 846777897163456660) (lf 8855464088253328293964) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1777817) (lf 7674512144379207122956) (lf 1777817) (lf 1777817)) (lf 3514795)) (node (node (lf 1946378253) (lf 1144014369366392860) (lf 1946378253) (lf 1946378253)) (node (lf 4765294659) (lf 1022399588180606988) (lf 4765294659) (lf 4765294659)) (node (lf 6510321745) (lf 7674728318260832927758) (lf 6510321745) (lf 6510321745)) (lf 3547567)) (node (node (lf 88859811084653856798556166) (lf 9371909846634584522782) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698537163) (lf 124804636852246) (lf 14698537163) (lf 14698537163)) (node (lf 1941675) (lf 990896381961666586) (lf 1941675) (lf 1941675)) (lf 3441021))) (node (node (node (lf 1812062219) (lf 1135007170581987382) (lf 1812062219) (lf 1812062219)) (node (lf 105015105872015) (lf 9371783759039157452854) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728659) (lf 138003206340696) (lf 1728659) (lf 1728659)) (lf 137454121795762)) (node (node (lf 1237015) (lf 1080990363332509798) (lf 1237015) (lf 1237015)) (node (lf 855784546461073558) (lf 1135020364117311566) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332555817037) (lf 855774098549407756) (lf 53332555817037) (lf 53332555817037)) (lf 3244303)) (node (node (lf 52228882882575) (lf 1080977167783411740) (lf 52228882882575) (lf 52228882882575)) (node (lf 15369576645) (lf 124803965763596) (lf 15369576645) (lf 15369576645)) (node (lf 64328208785445) (lf 103365905383444) (lf 64328208785445) (lf 64328208785445)) (lf 3342673)) (node (node (lf 1333122667058085924) (lf 9371729710346070769708) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 114912724082885) (lf 1130524463084568602) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693613) (lf 12617973936) (lf 7315693613) (lf 7315693613)) (lf 98964972404764)))) (node (node (node (node (lf 1335435) (lf 138547525812252) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 1080958476085887020) (lf 11745452195) (lf 11745452195)) (node (lf 44535523139599) (lf 124807187578918) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449927727) (lf 114361827262544) (lf 7449927727) (lf 7449927727))) (node (node (lf 918828891447050372) (lf 113258623926350) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959873587) (lf 8855364999165921312826) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587207) (lf 1022431477910601798) (lf 48934106587207) (lf 48934106587207)) (lf 1007675)) (node (node (lf 5972893717) (lf 1144001175226662940) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150620029082) (lf 1026940568519573594) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034719) (lf 936825694615896076) (lf 53332690034719) (lf 53332690034719)) (lf 3195173)) (node (node (lf 11208532131) (lf 1080990361923141660) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 1022401787740766228) (lf 5436416071) (lf 5436416071)) (node (lf 57731273498697) (lf 8559982887014198624278) (lf 57731273498697) (lf 57731273498697)) (lf 3375461))) (node (node (node (lf 122887) (lf 1080958476085460999) (lf 122887) (lf 122887)) (node (lf 95119232770189) (lf 927837187193028654) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074416656526) (lf 124807724531780) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584194641) (lf 127556100358238) (lf 7584194641) (lf 7584194641))) (node (node (lf 1140973581) (lf 1144031962157006934) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740181) (lf 9372026955618059157562) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 1044959922616074328) (lf 1777753) (lf 1777753)) (lf 17114808510)) (node (node (lf 120407194820755) (lf 1026919677798285340) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911243935) (lf 1144040757645852768) (lf 105015911243935) (lf 105015911243935)) (node (lf 69825364353055) (lf 7674539167076483022862) (lf 69825364353055) (lf 69825364353055)) (lf 3424565)) (node (node (lf 125906229469349) (lf 7600977379558972555294) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564335817) (lf 1022401787874983958) (lf 14564335817) (lf 14564335817)) (node (lf 893003) (lf 990874387702579222) (lf 893003) (lf 893003)) (lf 3375473))) (node (node (node (lf 1384583) (lf 1026919680013271092) (lf 1384583) (lf 1384583)) (node (lf 1433647) (lf 918833286473154612) (lf 1433647) (lf 1433647)) (node (lf 132505178595529) (lf 138002669437008) (lf 132505178595529) (lf 132505178595529)) (lf 958563)) (node (node (lf 12013723795) (lf 138547525812320) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 963883576398102606) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357961242) (lf 7674521151578461880332) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211529)) (node (node (lf 1946329101) (lf 1080966172666970140) (lf 1946329101) (lf 1946329101)) (node (lf 13624729795) (lf 96766419296268) (lf 13624729795) (lf 13624729795)) (node (lf 794713) (lf 972855591146553358) (lf 794713) (lf 794713)) (lf 3211591)) (node (node (lf 100617059360931) (lf 1026907583170740254) (lf 100617059360931) (lf 100617059360931)) (node (lf 8043708269824413548682) (lf 1022408385213284378) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958059) (lf 1044919782925385754) (lf 1958059) (lf 1958059)) (lf 3383707))) (node (node (node (lf 11476770955) (lf 102263507648570) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 9298086854736732602422) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832836819) (lf 127558584074344) (lf 14832836819) (lf 14832836819)) (lf 8523800679)) (node (node (lf 84023517438318590189256710) (lf 1144040758115811430) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416639129) (lf 9372026966613175435342) (lf 12416639129) (lf 12416639129)) (node (lf 51133398229021) (lf 936845488912203788) (lf 51133398229021) (lf 51133398229021)) (lf 3227925)) (node (node (lf 105014031999119) (lf 117654187327516) (lf 105014031999119) (lf 105014031999119)) (node (lf 56630687948871) (lf 1022401787338113038) (lf 56630687948871) (lf 56630687948871)) (node (lf 1062977070778040516) (lf 103366442254356) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3211609)) (node (node (lf 15637749927) (lf 9297978762848117375020) (lf 15637749927) (lf 15637749927)) (node (lf 121509793849485) (lf 1022408385884373028) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177957) (lf 12349472862) (lf 16175177957) (lf 16175177957)) (lf 102263507337244))))) (node (node (node (node (node (lf 548875) (lf 117656804573212) (lf 548875) (lf 548875)) (node (lf 15637815465) (lf 918828888426643500) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323533) (lf 124807321780260) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676941) (lf 114361961414736) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476885643) (lf 1144016568860000314) (lf 11476885643) (lf 11476885643)) (node (lf 132503030849709) (lf 1080963973644025910) (lf 132503030849709) (lf 132503030849709)) (node (lf 14161584277) (lf 124809066823768) (lf 14161584277) (lf 14161584277)) (lf 7986667575)) (node (node (lf 118209782210711) (lf 1144046255808168048) (lf 118209782210711) (lf 118209782210711)) (node (lf 1414197357163462698) (lf 9298140915524447191126) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 68725718491165) (lf 104466222252044) (lf 68725718491165) (lf 68725718491165)) (lf 3227927)) (node (node (lf 253981) (lf 1080983764853276700) (lf 253981) (lf 253981)) (node (lf 118211393167559) (lf 138001058480142) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273252903) (lf 990896381559013396) (lf 57731273252903) (lf 57731273252903)) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 86867861291013) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 9371981911925203976236) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100949364644900102929465414) (lf 1022425978204897318) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114734831) (lf 12752224350) (lf 17114734831) (lf 17114734831))) (node (node (lf 81605370651179753903570950) (lf 1135020364721520718) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12550856883) (lf 9298140900131284402234) (lf 12550856883) (lf 12550856883)) (node (lf 47834326425623) (lf 1044959921408114758) (lf 47834326425623) (lf 47834326425623)) (lf 14020088513050675347548)) (node (node (lf 12416393365) (lf 918829986595848220) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021045) (lf 8486529214475047567450) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332689936415) (lf 666610816484802574) (lf 53332689936415) (lf 53332689936415)) (lf 3506473)) (node (node (lf 8338730055520019054755) (lf 1144052852273938460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028805) (lf 138001326964756) (lf 7047028805) (lf 7047028805)) (node (lf 15638257893) (lf 96767090343958) (lf 15638257893) (lf 15638257893)) (lf 3408231))) (node (node (node (lf 1237127) (lf 927837189810274350) (lf 1237127) (lf 1237127)) (node (lf 130304812916909) (lf 1080959575597514798) (lf 130304812916909) (lf 130304812916909)) (node (lf 62127843434573) (lf 124809335144540) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507191877809) (lf 936857580453101638) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 663569) (lf 1144034161180262490) (lf 663569) (lf 663569)) (node (lf 103916265447573) (lf 9298140910026889052236) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691792317210438467608) (lf 855762003921321996) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1040497)) (node (node (lf 120409073868939) (lf 963870381587218460) (lf 120409073868939) (lf 120409073868939)) (node (lf 140200551833759) (lf 9372026978707803340900) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690018385) (lf 104465416962062) (lf 53332690018385) (lf 53332690018385)) (lf 3359035)) (node (node (lf 8412526040113556504708) (lf 8043708244528061857822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6107537483) (lf 138001326981142) (lf 6107537483) (lf 6107537483)) (node (lf 811051) (lf 990888685380272154) (lf 811051) (lf 811051)) (lf 3506547))) (node (node (node (lf 1384601) (lf 1144013270459334708) (lf 1384601) (lf 1384601)) (node (lf 97318524510375) (lf 1144013269855109172) (lf 97318524510375) (lf 97318524510375)) (node (lf 131955422773448) (lf 16845881532) (lf 131955422773448) (lf 131955422773448)) (lf 111830139851395718072385586)) (node (node (lf 1220629) (lf 1035953267681312868) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 981897974907617358) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510733373595) (lf 855768600991186956) (lf 121510733373595) (lf 121510733373595)) (lf 3178765)) (node (node (lf 2080595991) (lf 1026932871938015260) (lf 2080595991) (lf 2080595991)) (node (lf 11953832472922519257092) (lf 124807321583628) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876195) (lf 846761402273316884) (lf 1876195) (lf 1876195)) (lf 3457357)) (node (node (lf 8486322021408760414342) (lf 8486529181489698734110) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132458688525) (lf 124807321698330) (lf 51132458688525) (lf 51132458688525)) (node (lf 1663147) (lf 990882084283973668) (lf 1663147) (lf 1663147)) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 125353251864604) (lf 1204357) (lf 1204357)) (node (lf 3959791659) (lf 8043744281021662281772) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898132676) (lf 1022435873675477028) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906480301) (lf 1044942877501489220) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217805837) (lf 1026932871938015239) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080961229026328744) (lf 9298239977124063477814) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14832672917) (lf 127558584090728) (lf 14832672917) (lf 14832672917)) (lf 1769656)) (node (node (lf 7896026205551489900678) (lf 927828389891653660) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105016045559987) (lf 1080981565830070358) (lf 105016045559987) (lf 105016045559987)) (node (lf 16980353243) (lf 936853185493598220) (lf 16980353243) (lf 16980353243)) (lf 3490077)) (node (node (lf 6509797401) (lf 126450683084828) (lf 6509797401) (lf 6509797401)) (node (lf 7896134315035445444742) (lf 1022425976594284558) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608413863) (lf 972858889681436692) (lf 128108608413863) (lf 128108608413863)) (lf 3490139))) (node (node (node (lf 303109) (lf 1080950781048127518) (lf 303109) (lf 303109)) (node (lf 1351139264859291684) (lf 819750796135940142) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 114912858267791) (lf 124805710594086) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 118759873036376) (lf 16040911055) (lf 16040911055))) (node (node (lf 113811198697611) (lf 981902375571374166) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550824083) (lf 1135009369001033786) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 124808529166416) (lf 119311441748119) (lf 119311441748119)) (lf 139104999932092)) (node (node (lf 1269787) (lf 95663954444316) (lf 1269787) (lf 1269787)) (node (lf 1135011022429913260) (lf 9372026973210245202010) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 52232909938719) (lf 846759202847375374) (lf 52232909938719) (lf 52232909938719)) (lf 3457325)) (node (node (lf 88253503491431971867082756) (lf 810734800788160542) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512069) (lf 1022431474555158548) (lf 13490512069) (lf 13490512069)) (node (lf 15638257833) (lf 936852086653059094) (lf 15638257833) (lf 15638257833)) (lf 3309929))) (node (node (node (lf 204817) (lf 1080959577006932014) (lf 204817) (lf 204817)) (node (lf 130304812884109) (lf 9298239972726016966702) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192781) (lf 127558583976040) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789224625) (lf 972891875030270032) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5570207763) (lf 126452763508832) (lf 5570207763) (lf 5570207763)) (node (lf 846777897163571348) (lf 1080976068271931468) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14564384969) (lf 792714907673067532) (lf 14564384969) (lf 14564384969)) (lf 925793)) (node (node (lf 981886983952621706) (lf 1035927976698888220) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1144019321196298398) (lf 9372081028500401651824) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6510338129) (lf 103363623239694) (lf 6510338129) (lf 6510338129)) (lf 3506491)) (node (node (lf 56628003266595) (lf 8043744273325080887326) (lf 56628003266595) (lf 56628003266595)) (node (lf 14698520779) (lf 1130517865746268182) (lf 14698520779) (lf 14698520779)) (node (lf 1941731) (lf 104466222366746) (lf 1941731) (lf 1941731)) (lf 3219847))) (node (node (node (lf 1138699) (lf 100064618610742) (lf 1138699) (lf 1138699)) (node (lf 105015240155279) (lf 9372026952319524274228) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761491) (lf 124808529936464) (lf 1761491) (lf 1761491)) (lf 1859795)) (node (node (lf 12147925139) (lf 1135032459483644004) (lf 12147925139) (lf 12147925139)) (node (lf 855785096552530086) (lf 1026933971449806926) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9224362949183415074970) (lf 792723703766220812) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326221)) (node (node (lf 6375596055) (lf 1144026463994478620) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 1022435872064864268) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 693635712783958036) (lf 1876069) (lf 1876069)) (lf 3211601)) (node (node (lf 2751782949) (lf 9372026940224896368670) (lf 2751782949) (lf 2751782949)) (node (lf 51132458639373) (lf 1022431474957811738) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194605) (lf 990895283255345190) (lf 7584194605) (lf 7584194605)) (lf 94567060045852)))) (node (node (node (node (lf 1204359) (lf 131948911755271) (lf 1204359) (lf 1204359)) (node (lf 11611234467) (lf 981879283209945132) (lf 11611234467) (lf 11611234467)) (node (lf 8707854107422429315212) (lf 124806382272550) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210991) (lf 1044949474571255888) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017453136398098436) (lf 1144026464464650316) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1466419) (lf 918836585008037946) (lf 1466419) (lf 1466419)) (node (lf 120960373522580) (lf 1022438074846249028) (lf 120960373522580) (lf 120960373522580)) (lf 1024123)) (node (node (lf 204823) (lf 1035914782559158300) (lf 204823) (lf 204823)) (node (lf 103916399583387) (lf 9298239994716249522262) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690034775) (lf 882782499087351820) (lf 53332690034775) (lf 53332690034775)) (lf 3244321)) (node (node (lf 794641) (lf 1035953265466703900) (lf 794641) (lf 794641)) (node (lf 8486466157489704943750) (lf 124804099981326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071983720075411622) (lf 7674539171474529533974) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3277151))) (node (node (node (lf 1351813) (lf 783720902088310828) (lf 1351813) (lf 1351813)) (node (lf 97318390292645) (lf 7600977388355065577518) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071971074416656582) (lf 15235252400) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040714415) (lf 972891881472720976) (lf 16040714415) (lf 16040714415))) (node (node (lf 927837190347636870) (lf 1080981567373705302) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1387172460461703188) (lf 8855473085556978401338) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 972895731106496662) (lf 1022438076188426328) (lf 972895731106496662) (lf 972895731106496662)) (lf 14093884496544902529118)) (node (node (lf 50031738740763) (lf 1144009971319816220) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911309487) (lf 1144039658134208608) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364418639) (lf 675618015739559950) (lf 69825364418639) (lf 69825364418639)) (lf 3440943)) (node (node (lf 99517413499043) (lf 8855274911780210950174) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399365) (lf 1130524462681915412) (lf 14027399365) (lf 14027399365)) (node (lf 16175145129) (lf 882787996645490710) (lf 16175145129) (lf 16175145129)) (lf 3506539))) (node (node (node (lf 598041) (lf 1144009971790233646) (lf 598041) (lf 598041)) (node (lf 8707709976289488486540) (lf 9371765743541136310324) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553901350691461164236816) (lf 124807858815046) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1085498367919390896)) (node (node (lf 12013707411) (lf 131948912312327) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 9372026965513663807564) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 8117234002149041668108) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 6241361947) (lf 102261024309276) (lf 6241361947) (lf 6241361947)) (node (lf 5570617411) (lf 1022401787203895308) (lf 5570617411) (lf 5570617411)) (node (lf 794717) (lf 882783598598979598) (lf 794717) (lf 794717)) (lf 3293509)) (node (node (lf 88859811120682653817520134) (lf 981871586628550686) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893197963) (lf 137998776385558) (lf 13893197963) (lf 13893197963)) (node (lf 1958115) (lf 104463940173850) (lf 1958115) (lf 1958115)) (lf 3473789))) (node (node (node (lf 5033287691) (lf 1135007170716205110) (lf 5033287691) (lf 5033287691)) (node (lf 131404458746023) (lf 7600977392753112088630) (lf 131404458746023) (lf 131404458746023)) (node (lf 14698602707) (lf 124809335242844) (lf 14698602707) (lf 14698602707)) (lf 8389566565)) (node (node (lf 47832447000599) (lf 1080990363466727526) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107974313) (lf 1144027563506270286) (lf 101717107974313) (lf 101717107974313)) (node (lf 68725987057755) (lf 103365905317900) (lf 68725987057755) (lf 68725987057755)) (lf 3260687)) (node (node (lf 87421577519247) (lf 1135020364117164060) (lf 87421577519247) (lf 87421577519247)) (node (lf 15369609413) (lf 1044959917515800588) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076773038304280644) (lf 104465417011220) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424599)) (node (node (lf 11342766245) (lf 7527091331768779194412) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301387) (lf 124804905287706) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389501005) (lf 12752191664) (lf 8389501005) (lf 8389501005)) (lf 98965106622492)))) (node (node (node (node (lf 1597579) (lf 139646903238684) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 1135001672419639340) (lf 12550791339) (lf 12550791339)) (node (lf 52232238784583) (lf 138001327112230) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735119) (lf 120958897029212) (lf 8523735119) (lf 8523735119))) (node (node (lf 112161729912964) (lf 113258758144078) (lf 112161729912964) (lf 112161729912964)) (node (lf 12282405043) (lf 9298086856935755857978) (lf 12282405043) (lf 12282405043)) (node (lf 52232775721031) (lf 1022435875957178438) (lf 52232775721031) (lf 52232775721031)) (lf 2072827)) (node (node (lf 729113) (lf 94564442800156) (lf 729113) (lf 729113)) (node (lf 9224227824150619963546) (lf 1035947767908532314) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690001999) (lf 972854491634925580) (lf 53332690001999) (lf 53332690001999)) (lf 3309861)) (node (node (lf 11476967587) (lf 1135033558256893980) (lf 11476967587) (lf 11476967587)) (node (lf 5973286983) (lf 1022408384810631188) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498665) (lf 738672808569372694) (lf 57731273498665) (lf 57731273498665)) (lf 3424613))) (node (node (node (lf 188423) (lf 1135001673023848492) (lf 188423) (lf 188423)) (node (lf 103915460059277) (lf 8486430111093989425198) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071971074416623758) (lf 124807858749510) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7584161873) (lf 7674737355146901635140) (lf 7584161873) (lf 7584161873))) (node (node (lf 139279) (lf 119855693693018) (lf 139279) (lf 139279)) (node (lf 103915996995749) (lf 927853679867445324) (lf 103915996995749) (lf 103915996995749)) (node (lf 1549291054346977352) (lf 124809334472796) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 140204511707326)) (node (node (lf 102815008776331) (lf 1080962874132037660) (lf 102815008776331) (lf 102815008776331)) (node (lf 140200551866543) (lf 1135039055815114848) (lf 140200551866543) (lf 140200551866543)) (node (lf 105784551419033653416149022) (lf 8117261024846317568014) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473717)) (node (node (lf 125906229502117) (lf 8043699237328807100446) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638077641) (lf 1022407285433204758) (lf 15638077641) (lf 15638077641)) (node (lf 892971) (lf 1044917583902130198) (lf 892971) (lf 892971)) (lf 3482023))) (node (node (node (lf 1646727) (lf 1080962875541815348) (lf 1646727) (lf 1646727)) (node (lf 25841409253391) (lf 927840485727911988) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178579145) (lf 124809066774616) (lf 132505178579145) (lf 132505178579145)) (lf 958547)) (node (node (lf 14161207443) (lf 139646433230853) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091763) (lf 8412679181188222074958) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825608357357895706) (lf 675616916227932172) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227913)) (node (node (lf 6241361941) (lf 1144016568389681180) (lf 6241361941) (lf 6241361941)) (node (lf 14161600707) (lf 124806382059532) (lf 14161600707) (lf 14161600707)) (node (lf 794705) (lf 990869989656068110) (lf 794705) (lf 794705)) (lf 3260743)) (node (node (lf 127005338427555) (lf 1035914782559698974) (lf 127005338427555) (lf 127005338427555)) (node (lf 1679437) (lf 124806382174234) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 103365905514532) (lf 1859787) (lf 1859787)) (lf 3408255))) (node (node (node (lf 13624254603) (lf 102263641866298) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 963870382258569270) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564352197) (lf 138004280082536) (lf 14564352197) (lf 14564352197)) (lf 8523800663)) (node (node (lf 84023517546404981246148614) (lf 1144040758250029158) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622761) (lf 9372081009808703979598) (lf 12416622761) (lf 12416622761)) (node (lf 68725718605853) (lf 990888684440748044) (lf 68725718605853) (lf 68725718605853)) (lf 3277077)) (node (node (lf 87421510402190) (lf 1080981565829988380) (lf 87421510402190) (lf 87421510402190)) (node (lf 98530627489893313900199942) (lf 1022407284896333838) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1062977070778040484) (lf 104466222317588) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3227993)) (node (node (lf 11879653541) (lf 9371765739143089799212) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301381) (lf 124806382256164) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980517101) (lf 107764757430340) (lf 16980517101) (lf 16980517101)) (lf 102263641554972))))))
set_option maxRecDepth 524288 in
private def p28008 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x178c2ec88a91e9a01b4754826f008e23ec25b843b0c3219f47b98f49117122a62db85a90d1e29c445482f91d2e01b460fc6a10d4a0d3447d8855183e21da454c64f0b32158c34a866b0bc61764352806d1d52011c022888511f6215443184b70876186433e8211053622e445483071e3e3cbc3a64a718d42242c538806d0d4229445a686a505fa3d6c549834d183d29c6350890b0d4a15bc143806d14560c0419781c914e230160d68c049edf3d1c32785b70d423dc45a186a10d462cc42f185d91ede146428b8aff163610dc2688ea89e931adc7a488a89eeb1f3c3744f739ee614b445c806c9ee7230c0364f719e8e16dc7b386c909aa23740364f6f8abe32c27b6c10705e53d1e7b386a10bb2194c3468f63040a3d1c7b5806d12161b2446e4f6b8d42242446dc6c911b53d1e3508f471ed31b147afc6cd11c13d1e34682051ec601b47a0c6a118db1b14611c6cd11c9307e0e88c2291df3d9c33485d91e823d1c47785b10ca615f43468205007201b475a8c6d0bb219a42ca804b0d42307c63fc6c511fd31b62ec86690b2a012c47d8c1f98fe307c2c38c6c91df3d9c2ec8f5f11de08142db86529ecf17642da86511e9f0ef434548ef9e8e3d3c7a388ee9ebf3d1c34685b70b6a3d7a477c8ed11de01b27b2c81100d93d1e7b185b11e8d3d8e345812b0d193d863628f609607146c5814adf8a5a14c456f48cd919223340364f419e823d1e7a386c50d423d863668b369ebf3d1c7a7c6a11e9d1c7638e86dc9ebb39c43a04f5b80923a5c0f282fd00223ad27acc4c90dc3016437087809eaf0b1c1984f519ea21b7a7aac3a9023e156c26484571ea71dfc7a8c7c90ee13d3e36288f29e9b17942ec8eb500da3d2e022828291e723c4479806c9e8319a42ec86a50b623d04329857f04820cba7a4c7e31e5e3c7a3c7c4cd0969053e33f852d08da13743c7879b0e9e1f9418585c30d6d05360a7801b02993d1e3508b490d922cd27a2c53115c53d0e12283329e8319a42d8868d058a15fa79fc2871e7b18ac13f4f3b86161d442714f39855e0ab477447518ea21d543c846bb8d4218b435d4f218d0e3c8276cc6a31db11dde3e587769cb711c472d4f37877a3cd6095820500d93a5634e813509fa3a52799c7550ea13cc63a28f2f8f7e1eaa796ce870fa13b6e34e8eda9e5711b428b84da9e531a7409b851d09bd3c9e2348f2580d60a5276fc5651dbd3c8e2ef866f09dd3c8607c82dc9e3f0df42c44f1d8bfe1ab278dc15702be35a278cc45b08753c5e1dd806c9cc70f3c238850d09dd39863528e610642398c15682af1dd53c5637080589cc31a942f38223044a398236cc6d90e513c4e30086509e231ed42e54f0f8c4e1ae2786c60307aa3bda785c37d1ab13c2610f85e89e0f02c421e4f0586ee103a781c46f09693c06352833f0c6a1b023c3c7dd0f0d1afe31386be9dff03e46da4efd81b6044276ec6a5054e3b7218ec6a5054e0ce418e447588e611d40134efb8d4a0d043604ef98d4a0d0435e41d983b20a0a77bc6290bd13bd61eb83d3004d16362b2858c9de70f2c7714345868a1aea778c5690ada07923d8c6d90f62172a3d9c5cb04c21ecc3e987349ddf1a9c776c5cb0fa21f743d846d58daa1e3a3c4c7d30f113bae1ed83d9004d3ba61e883cd004d1b4e369878886c302241b080e3004d3b9e194860d04a51ea63d487e09dcb15ac2b680268ecf1efc3b34ee38c1e3ada770c5670c0a15fa39dc0b1043e0cf413f46d78dae1cea76ac6991da91cde39b87a98f961ea276fc37d0b193b5610686b71daa098276ec33906353a0e74186b69db70a741834e658422399276cc50f0d553b5e3c387dd0fa11ce63df87389dab1ce43df87e28dc31eec3704ed3855619d406f82f09da30d6c1c84ecf806e07dc0ce81c49d9b0b9c18140998066091404c4ecb8df603663e7871481af036406b86749d930a8418d4ec78c56027c04c860100fe08842f44ec5806a0a7c15580f29d8719cc2594ec1806a049c0364ebf8ad216442f44ebd833a070a1aec04b06ba0f2c1c74ebb8092085410b81e49d73159c2b583789d6f1a9410c85e89d6b01240fd806c9d6703540794eb1869618d41a74eaf81aa049c0794ead8d463a6c04d82150c1e3aae1e785e89d53012c1da806c9d4f091414a4ea58d4219d2751c24b1d353a8616983029d3f3a6c04d860f04a53a7618981489d3700cc04c471d8f9e1c7274cc1f7009206740f34e97809207e40f4475b8f9a1d6a32fc6970e8e1d3c36c86d50fa21e3c26e84df0cbe16f43534e818d3a0f1c09a8e810db21d1c3c38e95861a19942704e818eca3a02749c69f0c0a1ab2748c3bf00d916ee2dd86a70fa21b643a387c1060e171c33345bb8b7616fc33383071d1f1f143e5874a9d1b39bc2e483f29d1718dc2204e89827a05040134e878fba1d1a369c6d30fbd397e72f84f09d0b0e240134e6f8bf639ba741ce73061515ee2b1867b0bea15ea740c55f07e139fe15082d29cfb0604137817e9cf7159c2be4e7987721a2a735c6a31cd539de0df8e758ace0ddc2c14e738fbe39c63e987489cdf023c1194e6d85360c1a2bdc1ad0af539ae1ea8e6988ee13c2733c5cb0fbe1f4c3d94e65853a0c323edc7dd0fb5398e2778673064139862778e5f88f211ec0134e5d86ba0e5a72dc50f09d1396628f83c506fa109a72bc0670529) (q (ReplayFast.packedGroup 6 0x15b42f081c504a93e4626a868e9f030bf47c04ae39f2214942908ae29f232bd429b8b108afb39e42be4f8f899a1a3a43bc01f07ae21da7c6c4b9096a0d7c1c84f8b9a2605746c34ceb82a605746754f89824a048c3474f878d161a3409583028907120c33a4f858c520f2c21e4f8388e219d27c0c2fb00d93dfe7bf815f02c233627bfcd9102ba34827bec5b705f61a327bdcd511c72108471a4f79808e012417a4f77802a005c0a54f739ee6061c0c589929ee7278c0c9891a9ee318a422d86569edf134c3454f6b8c5216d422e86508e8f159430e868503a2162a36cc6d90e8d3d9e39b82609eb715a47a248b991721b1445c84c71e1e3d7a39fc73f0e5f1efc3974f518f6a222a7a6c37d19453d1e01a80371cfd3b6e1088eda9cdb08447364f458b52230a7a0c2390bd13a5e2d486250ca53a3e19d86be98eb00d4019803718e935c6236852d09b91db63df876c99eb054c0ae8ce499771a2424a47a1835a1e82633c1ad18cd32ae01a8033194b2ea40ae8b668f6b17cc33d85630d3a084414d83070e8e1d343ee87bf0f3a1ed42bb85cb07ca0f845b64c7f9e62317263acd7102ba33d23d0c5f50ac619ec14c8579056a1e843df873e98e300cc01b8287042a0952633c67b0ac617d41068579045e1e7c3e5872c98bb0a6416c4c598bba195a61dc673092930c639c874c983f3a3c3334bcf806a00dc5e3c29f05f20b425d8c1ef18612e2e134826f06452b9602c8ae5012d2a7e315821f066e0a0a477c0630519230e31285949173131c46d8f0f12111eae10682608d2b159c2d8857c898f131c7b584c70d8a1a847af45d9899a12ca2b7c7bf0f41131e4778f470ade2a7c34a8f671172131c7b38f470b6e176454f865711de15bc34a868f0d421a9431c86cd0f560974143806d02460c041978c7118ea2f1c63380c7075200fc461826f08aa05945c5877501521d4c37c46df8f921b7c02c47ab8d421a94036830105fa1eaa38dc77503321d4c38d4ba788aa3d4402c48b98b6e22e238ec0590e3a06ba52ac26b03c9230e442834e898f3d9c4778f470ade2a7c34a84c70b6e106c2d483950cd6307c3478b870969131e4778f470ade2a7c34a85b71ece230c52a84c68e071f3438144c78d1e2ec420f839d0abe1a3c03682fd179e32ec347806d02460c040898ec10d4a2e9c26384a306622f1a5d3c0430d4a1dec3e6870306622e9c5e384a314c12f3e35086a502ca30ea5d8c0430d421a94655839f023e15740368ec102460bf45d88bcf0946131c3bd87cd0e0629840b2816f18770d3c6464a558b5216dc3448a55183f13440364a5598ba106c350855f0d8a2952461cf4711861a2462c48c3953e23bc7a3856f0d2a16dc7b3866b0d1e230c25b8b87824601b2461c41b11851a562ec86770be216a42cc85630d421a5433585e3008e0114025843b170e1a2425b8c1f18fe186c61d86831e3e1e943ee879d0fa215dc3538365189b13cc24847c38fa61f0c3334c3b8d8a22f25c3c5e3008a1764025843b170e307e35086c511552e1e60f804518ba10845c34c1f8096316254fc8ef0ade3d1c2db85991ece2a7c7a0868f0cee17c42b186950cd63b0424a849306ca13cc2bb879f0f961f543534a6b833229ac3834c1b980a03ac3be86fb8f9e1bea461c8c3194930161d284c895cb3dd436e4a9f8d12193c2d485b70d4219b42f285d909aa01b40238045009209f41798a9f15ca31fc0e88c1a95cb21bc361887895b701140258440953f2164361884c94c3032c07e4a5595ee2c4c512c37d1679230e35088c3141b283428b85190a362b92506ca0d15ee14ac5894a0d8a5a14c456e48c38d461a844618b2511f72b9c29b8b0091871a8c350874910ab2c2428f8aec8e9314842928ada8adf3d1c2d485b70b3223bc7b386a30d421a5433685e50bb21d242b788550d1e22e626a806c9153049408446e996862c8c2968b1081b3036437448778726110242ac563008e011402488c3121623ec13e82f30c3219f442a887711ba074428d8a0d0b15221617e806c90c70a6c14e8a548e871f2c3a1456f9e8e1a242ec87490cae16a42db88ef1ece2214431805b0602049c09182fd115229840f38025117215bc335845b06f2125245cc8a914c21a941978c6704ea19ac2f285d9115209f40f38025072212cc51248859e8e1a243a485a90b6e23bc7b38a9f10c71a242b186a30d421a5433585e50bb21a940368ea91d6a011c02288c31216221447d84b704fa186433e88b9183e14b423682f90d6e218c3f0829b163719ec3e2c7cb0f8a199a54fc5e50d4a016c180812305fa22a453081e7033a0cc4129477f8f921dfa378c7cd0de129c60cc877f14d71f2438b4a618d4219ac2f285d90d4a09f413d834f016212d4512cc4d0d461a845128b3115fe14ac58d4a25944a3d145834a258a5a14dc57548a98d421a941a68c3a8e933d1c2d485b70b3223bc7b386a10d4a193c7b7868f14e222a4180812305fa1d2414387ab869a1a941988c668e9315bc14681c90f561a941978c6704de1d223d5c6a5065e28946028a6a8e93158c34a866b0bc6176435284b5087a1d243d54a0d8f521ada3d5c6a5065e29846028a128e9319f430c8e970d6e1f8c3ef87bf0fa61eac3a48f1f153e283453e8f49841e3b6a74bc5210a6e2bd2454c5b70b521a3c538864f0b32158c35186950cd6) (ReplayFast.packedGroup 6 0x40de36289a4a06b036c0855031a0622d3a80cc6c5203140ce14c82daa04f0be481350318d8a1b2459f4a99953a111454c502f8d9a2ab2816c60d0d5940ae1538674a05317241865027853e0b3a1a2c6350689409617c868ea0470a7c17c82cca043085412b501f842a09fa80ec2150bd1406e0d682b4a0331b345a050178792188c2145015862a19d2809cef50bd1197e09a865ea023171426d500f8cf217e4353500d8bee2b3a805c079004d053e09a814ea01319e4353422f8bf208ba76bc5f71dad401e0908108a00b06fc2bf500383a20982798cf3105b13a563118e948dcb1b943e85001853a0c2232fc65f061107a60fd81e89fff0db42484ffd85420b3a7fdc31302993fe60df8ff78c12160a7fac3270d613fce107830a8637086418d4ff1854219d205dc08301753fbe10c8ec89fdb088c11284749fd701f474d4fe98b4e3eca7f3ce5b0ba63b627f2c62d1f553f8e00e82b09fc311c42484fdf86b60e3a7eec46f09213f6e0fe81e29fb3035c15e80f286cf0d9c3ac80589faf181435545b387660ed4345457d8b6615f27eac21f0505199e36a86669fa702040594f118d1a0f043474eef878a3bba4d9ca871e2226ca7e8c2090b713f3e102830283a71b7439281d2850309fc140821d03cd3f3625587770f153f2e09380f29f93087c18d4fc7810202ea7e2c0d701e53b5e76b86a69e0b181c7824fc38c161aaa7e0c08101693efe06d81489f7b13d41e3879e9f7714347dcc47109d13ede31a86c09f6b18d47d54fb38c0e0ddc73d47c9888a1f227d8c2110d4e3cb41854faf8eda1e327d4c60b0d593e9e30585130d553e4e23684fb1f070f1c26d4f558bb63eaa777c69704223bba79dc68d1e57081c2dc4f1f8792136a788c18912a13b5606d81089d9b0f1c26f4ec788ee13a2756c5f10d4d3a7e108830c8ed71dac3bb84aa9d2b08343cc44398bb610e2747c35b07253a063198faa9cdb13f47404e5f80863ea2572c02b15c9396634e8f3a8b771a5c2dd4d71808a3e9a675c5671f2521de00a887697170f1c74a414f8d3a053a530c0331d8d29563518e5e8fbb00cc75647d380663a7a2bec5670af91f3e0638f548f9b1a0c78f47cb8c423b523e4c61b1cb11f1e3518f828f831a8474743458d420d123dfc15f19d51eee3528b8a8f731a7473647b7807e29823d7c04914a91e9634c8d708f3f1a6c795479b82463b3205cc0470171076610e81d886171a7418545778ac615da074c02d01d116262b28588836300bc0d841af805e06ba1b4c03106d10d9e0188366812b00ac04a409180560242049c02b0125025e015809681ff00fc07f40fd807e03f207dc03f01f5029601e80a4814f00f405340a9807a02a20eac04103a9075e02081d683a701040e9436b80620daa0d9c02f036503ae01680ea8703010c1c0438380860e0a1bfc04306fd0e1602183848b1715942c5472b8fa61caa372c7dd0dc91dce3ee87a48ddb1eec37646f78f761bda3afc7bb0ee51d563dd875e8e0f1f2438346fd8f921bf2399c7550e651c463aa87108ed31e6c3b4470f8f361c3a3ccc7bf1e211cf63e5873c8f2b1f2c3cf47538ea61e523acc7530eb11e163a987848eeb1d4c3ba47638ea61d8a3c9c7990f5d1c963cc87248e3f1e6438f400b8f9e002a393c7cf0f251c863e687208ccf1f1c33346e58f82199a2e5c7b90b951b8e3db85ca83eb1c9c0fa40598dca016236ec6e300b11b6e36e80588da31b6c02c400b8da2002a741c6210d3204d41088e82860f1a7418343098d3a0c22186c69d06191a9e34b86a68d6f1a6435b44df8d36137a271c69b09c5136e34d84da89bb1a6c26e44e18d3613822bcc5630af13e760228f9c9153011c45448c38ad2230a7c2c45b1f093dc63008f70898f1a7c2634f3f842a3cfa35fc6a10d7d3c7634f8f1c9e1f1a847874ed180963b42773c2191dcd1cee31b873a9dfb011c77e4e698d4639a2764c6a51d913af60fb8ebc9d5f00d47574eb3806a3aca751c07b1d45078e02481e283cb01240f241e78092079a0f5c04903d50e4e0258392872f012c1cb439180960e421c7c04b071d0e5602583949cbb012c72e46bd8d421af2360c6a10d8107a602481e8838700dc0e144ed8d4613b2275c6a309d50c8e352832289e31a8c27844e98d4613a2277c6a309dd396e3518e5a8d5f1a7c357409b8066026a0d3c56d034d0d8e2b5836281e700d407940b7808a02da05dc0450175165e2b485968217011c085410d808e0432088c0470221043e023810e9f5b011405c40b3808a02ca05ac04501690276019809c813f00cc04f4109808e04222bfc5670afd16562b485948b2715a42c941c1806e07020e4c0370391071601b81c4838f00dc0e3437980720de218dc6a506350c7e352831e86431a9419045818ace16022c1c5670b051ac634f86b08d5b1a7c35646ab8d3e1aaa7cfc0451f3d3e5634b8f949cc71a8c73146958bfa1a52638c60318e13c8e3518f229de301247784eb980723ae235cc5d10b9a1ae2785c5391e153eae35086b89f530e745d34fa78166020c7d2c0850bd10d7e1c9856b06be19d27d1c67501ca3e82642c55f19093e862f08fa0983704740188c1a9f43177c0458ee49f3f10b47cec08501693e6e022804904f93d162b481e11e893e662d8868a9f2f17d40d6822e9f2b1a6c34c8b309f1b3e3402584b89f27))) (q (q (ReplayFast.packedGroup 6 0x11020ebc66f099e12d204ac5670ada01ac0e2839900ca15a42b583970362304c5ea8c2f172e428c04a802f022e066c0f781d7017e1c8436841b19e6e177c33788fb09e206c436e89d11e9b14dc4e446dd828204f477241b18a7606be29e8adc812b18642b3856d00d607141cc82291826312c5ea8c2f172e328c851802f048a045c0cd81ef02da02fc2c38b750da21b7c36e8cc500e21bc4375871f077e029404a81af0f6a06c279bc5d70bbe19bc2b48047008a012c46884bb088222cc7a6889e86bf183435586b306520cac2eb85e10ace15a42b6835f06a20d3c887868d0d1e3cdc2dc81c5050e195c6388255080a118404d806d00f2134443b510f8ace15b417d81c5221e0a1c7c086c711a9443e2f0825500663e021afc32b0ace15b4887835f20e308040e2435f86be443c30686ab0d660ca419585e104aa41c42b485670c1a175c32b8fd10d161aac6208c4f17fe18fc5998573091230f2838c0330bae101423084691f02026c3299071221a01ec7c4817e913b0de424a435fa21e21fc306832906561a7c12282050f360d7c7c3834311393d4608d81f1215123ee3598a0d11f522762b48f81001a003c467885b109618643dc874d0e72418c050817f1db205421afc2050f361acc2eb85df0cde19c42b385690b321a247e8864f096a0a1c1af834d086e0bf47c0889d119a216c82e884b0c3e3d42887c87f0c1a1aac35983290656177c2f085670ad215b434685991e6e07142dc91170066233c464885b18e2095430c884b0c9e1ed482e888a9e6f1a341038c3290ff183435586b306520cac34f887d10fe443c4da91131e6e1a3478891170b6e445288bc68f0bae159c2b485b9222e33ac32b840508c201b404d84d1015a21da88bc5690ada1ebc143834d00da3e2483d4f3790fe21f42eb9115222e1a2c3288f370ca5445e43f866f0ce215a42da868904121e6c25a8aa306be445c88ccca31972128c5ea51179546175c2ef866f21e614dc5528a9b09e205ec22051158d8e2ab2889c32912ae0cac6298ba9987209145b3815502ba2f9c7578ba8a2230a1c329510f830e255a881c3290bae440c7d58ab0a207175c8818fab1329440e881812f026a177c33790ff09e22c92881c5d71f56440a886c2090605440e30691030d55442e5fd8cc302be05845dd8b7722130354883c07b1dc944162b3856900d2019c2dc51038656299c14d860d209213cc2b38b3714ce19ec3a5873d056e1d3c36a874d0ece159c59b866f01ce057476c8fa7164a2b4c2f983c707e613841b2846d092a133458951019db2053287fc5d71f5543f63c88f33061143ee1e484de9e9b14dc7a650f980f2026a87bc3bf0c9e119a87ac6330d8143ce296851b15452a865508521154943c637084c0a1df182473d50ed87aa10f2875c7150df603a2874c1fb03cd439e0ce81c09fb7165c7ed8592946f113c2258a36a1a704a475946478c9a191c2f4465ba1a624d432d8f0f126d43967ad8e9721c707e414650e18c4a16a432850df892a102424950dd8b321e8286dc5ff21b30c9c3564f9388de19d276bcf9309f63b5a32dc6c9125d196632d85cd0cb11f362b287cca1af18cc77d50d58246043a869c6cf125d434623b84b2a19f07fc14650cd8f621ca2865c3bb06f1126624c82c70d1d432635090c7853e19d2862c20f060d430e1bb8694a18306740f14e778c1e39da85fc1431cc542f61ea8fb8a00b182480250bb81be049408588a9095e42e61758674a16f042c1a3810ca16b16dc45c806ca167043406fc0df01ba19d284bc0791d36026c83e80b30ec70f2c31b9096801300240028421014e0dfc3b186f8a16308740ef863104f510662e685db0825104620c85d308210ff620683fd0bd11c6e063871b08a542be1568223064142b62c381d4a157031c38b87710332114c0b2841b20f942a6061802b007e032c36d86fb214d025e0ae80968c93192432185e8a14f057407550a5819a054c075443f8ec61c3221cc439087d428e021803f1b71428623e86749e9f0efc7a7509f880a11a284ec06705253eee1e78fbaa13718d41a486c0a13317342ed8414a12f183c80e509587421b7a849c06b0525424614f82ee880f183435843f987f2101c2f441db80920484069806d03b6042223fc47f0ce9423e070807b062a0542846c0e10ce9422e06580eaa11306840e242c38902035c33a82c301e5421e07480050121421616086748f2f1bdc3cb508380f6026a840c1271f2141fe03880a701263dd4379507d80f202d283dc67105e541e61ea84f0a0ef07fc0e250559dea415283ac299056941ce27d84ff12c91c1e0b6811720d2034437a870701f93c5e01c8f16a0e30d34058834ea0df11d424a506d8a4214b458e506b81a203ea834c075014d419e1d48cb28b4b1b743c985a4a0cb039401350638422098a747c3af1d1d41860cd81ae962b090c0e14b03962a2c0c585505f84de0a3282ec0390066104a82dc2e504d607a282cc6c9134940ae352902aa0af086418f5045854e411282ac62f0bd1414e03d814aa0a3188435b504f8e7a0ada826c32705421ab42ea8320965f1b24597504b8d922af2376c6ed0dfd412614d8308a08f25747f98920a08b0cdc10f8322a0870f1c1f944c59e2a1312820c9a50d92264281fc0f90d0e40ca262c781098940f6306903b86521ab281cc1e105e9) (ReplayFast.packedGroup 6 0x641bc4e91840e3a428cfc089010e17a28cec2a3004d3d7631483cb0c0217a252aca55028a009a16ec29d05ba3d741834ff18d4a3fc28cdc60107963e142df8d708dcb402414c86e4a33315ac2b4866f0966465e1d88390a32b159430887b0a327182c3585191854e3f228c7c07b1d35463630082070c9e3c5c2074e4995c62d0a6aecd5d1c9e10847244ddf835a377a845c1152115462e09182e70211462603891889ceb181c73a5189817a024a8c3c23d0bd146161fc809aa307005c007812923030ef403640d981b2024a8bfc0752291450e78a87190331423683e8f9f2285096e1d9806c84a309442ea825a81c7038c8464e0187d63802837c01b002e003c010906ea2fb10fc1c150eba1d60662877c3b5072507160e090ef038945ee204809aa2f303141f58092a2ef01cc0495175823605bc89e5173822e059c53580fca2e30824036516f817a029a8b6c5b10bfa194a8b5c0df021545a60958eb4a2cf0ecc1c7516588ae1b2c285513d819644f28b1c0d302fa042a8b0c2df0ce9457e83e833d1d71457623884ea906720d4419806ca2b7010c84a5159801e005c03641a183420ac28abc00d002a01b215dc2bb0ce9421e7ba9086a2ab0ef4230476f8ee21dbc37e8f7501d20014049436780860d541b340eb8122001407550a5823642928a9c0e308e205428a8c2c71d5d453e03e807f0bd14536211914b82e2029a873c1f721cd452621080a68dff00b437f5147805a04741d486fe87030d542c38380a28b05ec7e95035824a40d2216c42d228710c42f444358656101a219c433086a17a22dfc26904e217a211ac4a301f908b611685bf0469450623784cd092900063aa8f1500020dfa89fc08304d202da89ec15f1d97066476580eaa27709b40f2801d016d01de30680770d5944e604d8258a26f128c5ec40978186025a89ac0811dc921fe43f898c8e0f02fc3835107a0b2441a88fc5e1223d44ce17c8930a263011c024907aa25f322c2a58c86a25b02fc5c8511f84b241dc12b511ba236326c1d18cb29763447c5d88c14a257047c08d8bb28dff3c5437f80eaa25301e4059512797c605545b25125818601cc04850778ace15b483b51238a260de2890c4050135447e0f981f117f94476018802f1811446e1d583a719251c760cd871ca22f2e940a98be2a227030c0638b6ca10f1bec843507196ca05745d25059802a026a164c2c912613d96020803d17013ae603c80b6990b313c0f88c1698ff1c2407e4c0582a62faa4cbc64f1fa124f6061807312791b863708c0492b732fc0ab8bf692b3045c08d8bd112722eca4a6c4d917a5250e0aa89429273048449c4943818601cc0b3893d8122036606c81989273034c07949318ace15b48384925885e0e42400c11701f91fde021803f17951fd633784b48fe7062c0c989188fe31fc42ad8555196d1fc6656855319511ed62b3856d040607122b8c55f18b50ade101825483633e9c75c40fb8abe32ca04ac55f181901de306832b06520254884807701f5065e2b385691fa23cac61940fb832603ea0cac6cf20b103ee2eb86cf0d923eac4d24077832601dc2cc85b50b6e06540cb8245050e193c07d81b10bae32147d5834c836315b42b481e50f6a1fc42b88813102a06c415b47f18fea1fdc0d881ce8f6b1fc43f980cf03633e047c481b10d1d15c62cc861d0f6a15c483d859d8d1216162ae855f195115c62ef80471f123c5c0368413100103ee2b6856903ca1ffc492893912b61ff40368f8906b203ec4a143598d0a1d1c0e88c7e832f159c2b685b7038a16d42eb866f0bc215ac32b819704a906562db85b50b32175c33785670ad6203c4ac893d0536065432b8ceb032f101404d8379003630cc7e58cba832b159c4088569132e203c2b6828700da07944988f8904220c1c3a68f2f0e8e253407dc2fd20f501de2eb85e10ac2159c2b482290d1a1a2c3288653221604ac24583bd048a0a1c7c380cf039e0adc30e83590f721d3439c906301f601dc4078f6481f70b5c6478b7717760b9c0cb819503162f6406580fb00e21c147ba809086b31ffc3fe81d6856f204c40a806c839f1fd43fb806c819f1fc43f9806c80ef19ec14d859f0b3a1a74108861d0f721d343a587390e7a098483182b7056a01040e78585005a046c2b881970f8a1e6436d80cf06b201dc005510f87fe0edc1bc510b8516082432951098c1a1aaa3acc03522110dae02c875906d5440e1db840308d132ae2b3856900be01742dc4095812a440a61ccc3916e205745da4c3982be05845a94ba997522dc40ae8155176a434c5f94ba982c2055c0af8b5721a62d4a43fc98f0b3626421afccc302ae442a04ac09506be091461c435f812a183419585d706be3c447a786d110fd0d7e79b835e90ff2ea42d9c6c713210d7e2d9809506be0cac2f0860d10fe314c0ebc12b00da08140eb487f86be15a42b6868b0d1e08247c081e5175230844c7892f03a2252a390c1d1184116ce04a832b0ce2159c2b4860d0e420a141438f2b1f0e3de41af85b28e43175c2f0856704aa3b3c13d45b38ace15a41438f811e750d7e655880883af080412a41b18ce215a42b6806702560794179409590fe0cac2eb85df0c1a3cdc1af806500d201ac788879b06060b5c17281d7012a16cc7a784370362312c13782930da316d432840958bae177c04a843d0762)) (q (ReplayFast.packedGroup 6 0x173484c8417076e119a961c2051d81184e309861f15e5413e82787d4a21708048d2910aa3cf07443a5874305b1404601081488f8b1f543e887c50f0e4042789c45b1e251de68f38778a583048c08652bf877e1182903c69d041e0f1490352bd864e3b242ea90d8a577467c0a852b99d7a0bca95bc32d1d254ad623b902aa56717bc2f68a06a5631f3459d52af8c460f143d852438792490a956c5dd04ad4aae3018254a55319cc15483d909e1472623c91c909d144ee29689d094bf07e489d4a5d83f20a3a155ca5f14b90aa615482aaa54f183419586aca54b176c7344a5f94c6111c52f4eb18d7a3ac47d552a38bfe1aaa776c5650c363bb2950c2bf0ce94a7e10690028fb71f6c394529d88ee1a8c25a81791dd73bac734529b806e00d416951cd8242473294cc08f1a251ece2b2861d03a21eca94bc53b160147061a191c0a52b050c8f04f4d83a216320d7c1af0a763d320d7c1af13a14a2e310928aa5270a9c19b92871ef23b92948c6d31e3d4a2694492910a7a14d45735291964a14cc57b528f830a0604946c081016d4a2e30f8a3ca51327944eb853113914a1e3158f08a37f18ac8df52258aca0f24912519ba3363dc2942c6a10c6a3c22941c147028a3b92940c3470d7949fe19d86bca4fb182c86c527b8f72292293cc2070ca149de1a386be88170d040a1840aa4eb0c5c2f451df88b6477a908c60108b64842939c45b0796104a938c5f7159549be1a386c09fb7467c90e438d871a3f6a936c7330f2140763068077203949ae01c80370b0543ae0a990eaa4d3067412a5267879e1052932c5650c360f243cc52638c560d4a930c2a70672479409f8f7902763b9292fc20d241949768a7809c9dd73bac92dc5df0ce949661d690f09dd70a8c7755257a33a19d2331c5c70cc60c1a92ac1370262262a929c4ad0b1a03d40e582f4a4a30be4348524f86460c7c150833486d315cc1b4524d9356061c49140d982ce0362925c14323c9492610f833d063d491e15091e0a48b0b141984eef8bee188c77752438c461e62920c0490096165a91fc5e704a948f603581e481b301cc061815501b143ae066811b21d548ee3038580a42f159490b41dd8552077291cc3d509d941263a89048a46f0f547834c1f8d3a0a747a48687183d48d609a9232a0730d0c81c523384220c2a918cf2f0f9948be2fa8576a45b083c906522b811e3422914c5650c361e62913c4770ce9489630d87b085570aac01352238c6e0f542f4522180f6054290fc1e105e548760718150a437027c6845219826a276a90bc6830f891cde13087370b15471e15191c68b2b18b42ca51c7842e471a90ac03700660942909c01f00460522908c3cb08293aae3008eaaa41f1d0c62e520d811e17ec118520b80ce0a32904cd8102ba3422903c5fb0f314816102828c9a9f036c8c54d2f9a9636cc0b88d2e9a9705bc0b68d4e9a5b352c6d681711a59480e10c82a1064a0c827f7c3251fdd48061e484e288170c8c2ee86c087f70fec20585e8a3ff028c6a44d059b9a055468251fd9336061c4f451fb878e138289cd14f0135096689c807b04b147e62e685db081d47de8fb815f23f1464619b9190a39f0cf48e74f8b9f16057c0b08cd2a3f3055c6b251f79af6054c6e3438d80960e3401351f583f607928f9c5db09e147c6071814aa03f095c87c901ea3df011c0228184a3db3b0c45484baa37b0ab48de8322a3d717bc11851e98822105401c8ee8a3cf3cbc2c651e5854e0ce419151e3850e1cea783c6371e0d478610f833d0645477e1e586011f0a430420a51dd878e172c3cc8f330f1a2e2a8edc6d509bd47663a6872f0461475e03d809ca3ab180c32b51d385b209848e8c7390e89473e10f8ec8a39b034c08541dd843a07740d345798be219dc2bc51cb879e13b2775c673054a3bac27844eb89d613b423d91c987b6009a23cc47907b213a28e3c1b7034d4716314843ca37746f48574f6783a23d9c8dd51c3841a3e5a737c5f30ac606b410687b10e5239ba8e0c62b042a0a1c301827b1d9e094a8dfc2150c0617a28dec01d0042052a866c20d219a08c28ddc59b0e8d431614d90c4a16b16d485a51a78ad219d282ac56920a93b2e08d8ecaa27b045c89e436787360d9a000c043000145d605e91a6a2e703448b950f38a8a45d2550d0f3154124f60aa893c8013030400450a9822e42a20edc03503b5197e27f865e99d7173c6754019876e00628c9c511232545fe060917ea29303048a4514d818245321c0c3a7070108d608c823492b3047c4ac4943822e250a883c033220d442e301910aa14f046c853507f817a41fa856c1f1215941ce27b9072a0331b2c80c506f81de41ba8b1c12122c541860f79060a23f173c88f512582aa4492848c2f921211f3630d87cc962b07fc58a47b7822a1eda3d7c1f90f5d399634e8e649d4f081475350c180f23a6a0fbc1f7218146e61a390f49fbf0ebc7ef44c78ba2131a768c3af1da13af601b8ebc9a9705b40b78d4aa33b0a948ce4d7d82ba35f2810c287204146de2368e5889871b4c35b44bf897e015c2614487890e19d28dac1771f8146ce01f81190dbd46c673d81c2a35f01ac146862b052944fe31482929f4b02dc89f8fa4a35b174c21e51ab8c6e10ea8d4c4052105469e1f7907ea34b17342ee8252a347193c8d0c2070529006601c840300da) (ReplayFast.packedGroup 6 0xb8e0f7871c84d301c405240a98cea038c2728150805338247108e2704d20b8c0b29317005238e406380a91c760ea408f81990e2e09c63bf84c8815347bc10280a91b12134c76040a9825638e406391ef02ca4c5c102802d0236066438987170e321bc413880a9263a38cc1d1838f07820ecc71e8e3522b607cc0f88de51be20b1412090e6871f455c03680b7006e09b46f28df103de010478a40a9a3de05946a8818501523dec1d984b100da004c1c740a98152029c12e8071095e0a32138c7190ebe1c4c378812b1c720594102841b04e2354421c80a7076601c403680331a2909c620d8205263a02c47198293074618e422a4029a3de059498b8205191a322c0148ea705260a5468a82150452091c06182711c760ef47608d890236066438a8f750122025c03883df1aa210b423142718186059408f893d0332375c38a91511eea362404880711aa205dc98c8db4805347bc0b29317040a1934327876f1c7600a4093812304e23622014d1ef1ede38f41d6811f00da00e401b8029006638cc2c08de51a2a15cc3f481f301861b823b7c64f1c7a193410283bd1e6a3b0401c8037005200cc6c48e330b02379468a811b0ae60e9c3f481f30186450a171c26923de38247108e27262e0814364855d0abe38ec71c812b077a01b440f86bf21360a4a134ce091c42081413486c9031615742af93151c7638e41de88330d7e3ed414942699c12389c71082050ede4c5c6468c8b2636362408d82e300d2048c0958db51c7600fc0658c1b1c66246c72b920b1cbe422c765870102da059c3c28d511bae13247e08269085a0ea471c4e5f8c0217f4325864d06f238f471c8025228e070c0f98de4923738847048e27040a1dbc17181231b6a08a41228d151286375c1239317262a1b143638c8d1916397c7ce891b227e05b46a84e5f865244023b7c0c3211a12be1228d1485c71af472f8e091c4208143b783031c4e0b8c19a832d095e17fc14a44af9916081481586ab051a3234645904501c613940a58089250e0a52171ce211c1208143b783031c4e4c5c98d8d89023632346458229048a091c68a84af06521aac1718d51227e0a1c4c8513f9ae244fc7d642e3991a322c03880911eea1c540cc816d02d236d46eb82e3029a139433a44af9c12389c1228d15047208a471082050ede0c0c98b931b1b12046c6468c8b06623e7415383231fa6354403880910dd63dd43bf8715033205b46da80db0216126c25784bf1c751dbe3b792a70d7a389c7048e21262e40de4ca86c513253e767db8287206e268a3b7ce271c423824102876f0529397e7048e211c4e4c5c530c6c713291dbe31c82c51bca0ae41598205262e4c6c6c4811b005a3234645828d14c218ac68a8e5f1aa200f403893250ede38f40f98f9d0baa17f43268283264238e475a83ab0dbe2e9c3758f7b22f20ebc719476f8c72193c78b8e391c660fac1d1876f08ad3e766f285990ca215fc7ce5325808e1fb4991c16d1b693e76990806d131a0edc7ce53218072203c7cec5731c65397e31c8c8d191609b41348df1008207bc99085bf1f3e3e7471c841b0866397c71a53218c7217fc325864d066638f471c832307563f0420d8ba6a11b323464580c7018602fc14682951c7234546a882690c9a423298fc0df02114c761dc8039008a3cd2257c4af0ce94c6e6468c8b26354c5e6468c8b262e362498dc127058e3f1298bc15302ba375c68a8a6b848a463a138cdb502ca0614535827104d24c5c98d931902ba430468a531b991a322c06380c31c7234541fc809ea633032c76553178196091468a80c302ba3b2a535c18502ca36d40658113191a322c947909d051a180c12282390866345471a80c302ba29ac11a53159c4204ac71d855d024636d40938d891c1208147139315213a0a3435f8229048a34540ae89431bae3f4c6a8816d12394c56710812b1c7615747db9315030e265298ac12b1c7615744f253138652101a988c3c70bf6023c1f883a320854c3e1e5845b081d4c3619386aea61702748eb82250641199e34d8fbd08da199a984c60123c219c479c9286a60f11b42958f1ea1f704d427c851921f5410e27e9042a60b032c37f5303878e1e62885c28b2215489634d9224a50f1a9494353018d3e431a1b4c3a706d146f611191bca4471a8c9114eab8d463aaa004c39d00114b5e33f92d6a4e7180493952618bc24982372c6790dc94bfe3008652a3cf0a748f38edaa5fb1ae435552fba1823a3c93952f988b610da302c60524d53a2e0588e8a860f084418352f7850e0d3297ac5e725bd4bce1ad8378a05339c43c49028a223180c3159110a5e311c483c50138c52404a226c44d084d4bae248849306e64baa814d02909c54bbe1bc8496a5db176c20b4ac18896113c5604a5b889e296a80ec69f20394b661a68182a5234b642989290a5d703c403652df8c6e4b7a974c2150c560a1c13d52e79e661f9c3a786d508da14b435b85c109c54b96315827ca5c73b4424a52e1826a400296fc0b104f94b76287915ca5b704d48fdc4fd23f51f768a787dc9e2718a478952d98c3e14c435b52d78c3e14dc35b52d582f212ea969c21504f94b462e985db0ca54b3e090810ca54b4a947d551eb8422023c18386d923d54b361088f2ca03b18dc80e52cb826a275a964c62923354b1e30186529e5b0c1c79686a6a58b)))) (q (q (q (ReplayFast.packedGroup 6 0xbf485a49ab83b60be419a41db83b630ca387cbbd045705b45be41db98a24d9c998867103b609149aa82ef04560ce4265c4cb0af34ccc4ca44cb830e4ccc4f2422b8ce24cc40ed9367269e438c19841db86661ebc9b39131110a4cc433881db11de498419a82d104560c4c17781f91de108ae06988ef2416178433885670ad60c8c11584cb1f42417c7d6806b040e48445bb8cc306f20d7c64d83ef12dd132e2ef809f218246345fd8b9906be05a448e422ba39a034c2eb85cf091e08ac04f828d080a49e2115c8ef1f423eb473592730a29076e82287af01b604bc998934d153e0a249b39131110a19c419a90e305a2498477280e7239a076c0a384cb26724cdc115818713e108ae930866f0af208ac0c389aa8af313cc28384ff25d62b22115c56923fa17e433b86a70fae1f443ec856f0e1e15e40b18187045627ac4e6922513b53ec633b8fb0a6d3175c2e78656a6cf4d9c998868d006e44c42eb85cf0b6a16dc32b806d1f121eba9b3d3310d1a193c61948858b3222143465365967a064c4d0536397fe15cc61e536188060de29afcca10aaa3272258c5690ad612c41c94bfd97fa15cc612534fa26219c4143828b048a3bc49a782eea6bb0ef4328535b8bae173c329535980724d62626c66f18994d661db8f80a3fb159c478926123f9221644293310b9e31b445c93310b324d5e2eb85cf0ca23d3c7c048858b324cc42eb85cf121624243288f7d0d1a3d3c44247af8ce215a42b682f10f5e41ea9a7c5e10ce2173c12a9355050e0a2c1798351269e040c0be8fa0a6ab17842e78255050e0a2c778535393e2269c0c48b42a68f248c0d6899a815b02b421e5331a68a1b3c9a3856726a644cc17c8209268a2cdc53386cb265601dc9988295035a2ffa9a9d347268a159c2b49353166e2cf42cd86cb265601dc17c91332662299c60ac1ad18294d4e36793449f7f15a42b58fbea67f15a42b3933f0d192cae28b8b2aa6a30cb47599044a69f19c42b4856d03ca0bbc98d8350a69b19c4137826d05dd4d2e2b3856d04824d260ff81c2945306b451453478d1a1a3c1e08196a68b26940c98b40856b0a6c33d820f035a3e5c39f82b4a6870ee42495341800a429a99fc68f07823caa89ac0db22694cf61e085b8a67705c45c153398bae177c034845d02160e1c21d5337a3220c9c4d386cd13294cd61de8466a667062c0c9891ca6631b3c5104e4d8abe1574726532f8baa17743294735844a04fc8f2472b8e561cd2996cb470d9e2cda995cb430d9e2d3a8d6c5cd23594ad619c86bca54b1b2c48251ed866a31c448051c98d9220e283cc8650d92216a827c8f111931b24464504ba09e1a9a817c4cd0d153d5616383029e3316d42db806c9d1705340a48471003a4722725ce511abe10847254e8588ee3f02319c63307961102734c629009601141e58f1895fb18b49204a9d87660ef421b49ef9e0e4be474544eb88f23a2427545938b52164a4e5c9cb0a4214b459049cb961e146c58249b78d023172416c82d136e2a744e589ef1fce2c5c2908b3e93df272c5a78b191cb639a44f749cb93962d3c57e8e5b82864b7257ec905120e11dc57e82a71ea92bf64f78905120e11dc3518b410a4e2bf47358145028e3b947428674939711dc4e5814320f24b7459f852515f5272e4e583d51cb627b42948b3e939740bc4f08525139540be294853d15e53f06023804b09753d5695a928323cd3a161568e8523d939a62918b40953b20b480c49b7955a412c416c6bd105a0d044db8abb13a73d5472d49b78d7a20b41a0902e905b20b44db8aad0a4e3a0454e482d9d021af47e08e69105a4a944e989e0905b0c644178147105a05149944e698d7a3f0429c85271f56176c2eb932b1cd22c3a995c3190f8d3f067e08974a6533b943e34fc1830e272a4e9c5270a3e274a205c143081619cc7e053278136027c301914ea00f034c803425b8096096a3d3c1d11dbe1e9c7388edaa3a33c848e882648db31ee436c91c2a64b09c437a53218c3a098298dc2ef02f20bca98ccf2f1dbd4b9e1e493071f5e10a2683c15d1a0d40a60b48d50861b14b423692e720520c343ef93178b861ada98ac78723f548062369200a5f30ec41c9526f8bfe3b6292dc29b0cf23cb276fc6831dbd495e35185df07b6495a8f3c6a324b613c2775c6a308ee3baa862c67d0d6d400e34291e69ce7431473992d68fbb1a8c3ee4c318c2e400a130cedb03a230c413052538406070a913c2ad04460c8a1e6c3cd155547ce10687b29dbf186c76f465d8cba1a9a8bcc3d906c545c628385f72011451e1a086bea28701ec013513f8d46489a880c18121cf02040c250e3806e00d41684855941a2152846d26f0bae4322810c3cb25f10b8e02082e29f8347cc3604fbf876a0e427cec61d0b1138ce2b18e329ddf180c8104e9588c2194272fc5991e2538f613690e295db149c5764e338bea3a52710c61b06fa1a0c9294de58422490a646c603234a195a3bcc7790959306e2838eee957348c43c64ab78c563aaa555c601250d130e29684c30f4924f60408fbe923710dc3f4c3b307251e3e04081488afb17f42d8916d1f3215f43b7cf350d191c761df91708dc30f547454455955611543648ab888ab3c3c22a458189121062257c46f0f1d115655586cf156d008600e802102a1099e0fc81a304ce078a1c7c76d0851) (ReplayFast.packedGroup 6 0x7ac0d88c188f5b122c34745758ad215b400c825d03d606c460c825d036200642b486d703a223f42b0835318a50d6661981b18f5a15d40d8857506b239e2626c89d1939307e20d8ed0982b08143378ec10925300e60183ad075632a2601d06719792ffe1d0839f19792d1e2b3856b221d2276659858718511eb61ac88890f5a1a2a390c3a7075a32522bac721003215d444e8a29824e3d522bac57506b2175c2e78c1491e715a42b690e8913b1c8444e857506b200642eb85670b9e15a42b686510ca63d3c102934b03ce26ac09588f317fa4d942c3887904b6219e43388e0932f128c8784879992215cc605472190f215d41ac85d70b9e4d74095857506b2175c2e7856d0ad6194c356820522b2455c45c8721004d23fe2b091e0913b0d642ba80190bae19bc2e786510ca63d3c1028f87113a01dc35682c717761254102835902562a7c5bb815d1042207c79a489d8aea21e43d6c7210f5921e61ac868a8f5b0d642e785d70ca619447a788b91e691b5e43c88ff03a221622bac5670ada1b5c100857503851e8610282948daf4d1436b82050d964cac03b82948daf0d642b38c4f26c64cb22bac0771111158609d813f1dc90ffe5a38a2914dd0d662b480190ada08240f385990bae17842b385cf06b20ffc47088e5166e2a2c36b85611e320c043da8a670f42288403b828704a6095413e90f906623dc48af45618ace15a47e883bf07320ffc4708209220a3aa44728f17168200645458b37167a238c46f86890ada079c2b085cf06061eb49298a21052a30f461f8c1718822ffc6218575039a1b2c995811f018e43648788ab1093a307a3d6c3ff0f591b5e00c83ff06b215a42b6820903ce175c2f0827b0dae16d414a87ad80ee40645a146d786b215a400c856d0412079c1ff8a8b0ace2cdc47288e10b323f4403692e9060228843d08a668b3b159c2b4859c87ff0d643448569003215b410481e70bae17842b383ff04f616142cec3bf132d0ffe1ac86890ad200642b6820903ce175c33785e10ce20ffc2da859d0c9e09f436b92df02fa05ec7c687ac8daf0ffc2da86890b3a08242f085d700320d643278ac90fea0d3c7cd85cf113a0c4c35686d721692b260919159231522761ff85b5041217842eb83590b3a193c7cd8ec10d1219bc2b3856b1592116c44e4ac98cde19c43d6d1e710aa157465c472198da242a1ffc6890ad2159c7e88f4f0b090d661ac8569003215b410481e707fe1c823d5c55d18850ffe344912f06b315a400c856d0412079c2cc834d06a60d642f0820900321a2436b83030b9e436433786710ace15a42c283bf1fa222e41ff849520de3d54190813f13d63b921ffc5670d1216141df82090cde15ac1bc83ff0926064c60146d78cde159c2b58069024e1614249849507fe0de21acc0190ad22cf45258a8b06b218743a381d10f5a1b5c3d58c1d064a2882390cb3d14961c8454549eb8d9a242a444d01926550d665338b3d14960d6454548438e6608ca00cc56d0ace006403b93311efa070c4f5884322621ebc788868d0d1e04940d8864f1e32177c33885670b9e00cc87188f11082219482e81ad05f6225a421c9eb003201dc9988f7d0b9e175c2ef866905fa2b243288f4f22ae45641468c4d10864a4c433c193103d210e17e93310b9e175c3288f4f0ace3df4479884305f2219c9ab8887056a2192433c867056a2222626d33111c223949ab4ac993d60bf417c80190b9e1ab403b8ac926a24812564d331003216d40d88ac8953f455c74d4843a662006403b884110864d5c32786890b0a28824f5d3310b9e175c32985b51efa30cc17c82fd22b23f2c99880190b9e175c32985b5036219bc65d8c32917b05740aa8b9c910b159c2b6934885f730345ac83eb1811076e5b483ed1925006600c890b03b64cc42e789eb223d006645e81db110a4cc400c82f905f647f46269369153e31f2626c3b7077a3134661912100363f2a8fec03318da3e0217dc1db2662006417c82fb0b6a049c8ac8fca982b08143294c0390423b0200ccc03117a076c998866f0ace15ac17d82f905fa00649b48a9f182a0eec3449191a1be0de254fc24514d62a7c1974c039806447e60a88bd03b64cc49ad824514d648148228332982b221463e4c0383b62b2634489aa953f41149024a2d96ca31a41f58c6e935719bc24a48bd9356076c44293310ace173c89982fb05f20bf445e8229065e31f460185b513d623cc0d68866917b4cc40ed89ab226617842e78a2d04aa0a1c45e8ac912162a7a45ec1db05f2221499885d70bbe19bc2e785690d1227ac3278047008a012c43388ff10b2222421d84b70f7222ac45e92310e992b260ed933118da2a7e2e788b926ad28b60ed82f9110a4cc42e78843065e27ac63e49ab93562a7c0ed8229240a2214998856722660be417e8ac910ae21645268a2d1e323052564c1db05fa0bec44293310ace2b2462785b511e52b260ed82f9110a4cc42e78c6710ce27ac6274a9fa662173c45c9261249a076c17c81db153e0b9c9308885266217842e78931223e0954189820526662b242da82fd1e3220cc0c3882095932ddc5ec894317f52a7e0ed88852662178433885cf1ef23fbc498825526aa081417a812300da16d464749ab83b64cc42f085cf232226ac54f9261249a0a1c192893104a92a7e6388840935708a44d5919093d7)) (q (ReplayFast.packedGroup 6 0x27c07f8b68821f15a42b592f881ff28440478ac281d701d42458baa815b326403a8bab02b202b45f5816b01d62f2408b811d0e1a1e1407f810e81d732640568beb02d6056403a8bab006a011c0698ee501d601e45b48155021e324c063811f14e203fa075c0751756034c01a80471dca01bc0ac8c931932175c2ef8b8d087a108c8a689730dea122c0c6877f01fe3252056c1591926326403a8bab006a03542458c95023e02b407f877b0de21c0c0758047226a3b945c6806f229903ae64c80eb00ea2eac06a866f179212d440088b313a203a451183fe82b3324c64c80751756151c087411d81a2412c07e410f8916325207fcc93193201d45d583a90982412c05680d3179102b664c8075175600d42eb85df0ad215ac24d904b093e2f246488047239a0e5c0568ee481d701d45d5803502de05c45e48b8d008e44d2074c56d0ad600cc8a140c583f209b4778407580ea3152048c255065901d661e8091018a01d40ae815f16d246a464b4091818a02445b48a6b18d1024606180ff1eea04745c68071012208a403a8205110a3024146825d0b3a326c0f980eb021e1bec01685d70bc2046c07480cb1792306436f86f504d23e6c3798282823b030c07580750b3a326c06280ff0df601143828081181207cc08d908701d208a406480cb1dca2f2403088ef02ee30640848e3d04ba0b5c0e98c2481d7030c06280ff1eea03ac0488071171a3204089c26f228903ae1598931181201d42ce8c9b03e6043c0168229035a1e8431c80eb022604ac39085a481d70acc4988c0900ea0814114859d0f4218e40d68c9b03e6043c0168567023616944078f4a818b2fac0758b6902b2033403a80ff0df63dd408d912501d208a463482b3187a08142ce80c4821f01047a788f3184903ae03a8beb019a03fc37d8c05023603a41598c69187a08142ce8245018b0a347c39045065901d661e80eb171a01d45b4807101fe047461280c50082043c6498f75005a046c2ba815d181246240f786df0e2e1bd456486f319012b26053844503311bce0b28fa102d22f246a78bea80eb03ac5c68205023a30940628041021e00b42b3856d162a30240f78c69048a29ac1468beb04ba01d408d81690dbe1bd405240eb8de603fc062811b0df63dd45b4815d159208a40754ac9840a417c640470592620b1463440c5992603040628c3d171a2da4379ca6d18d103fe07f811d91e60b94640410fa0ce324a07fc0ff179204540658705021e05bc64c410fa0b603f207fc0ff0246320461e811d16d2043c5c6817d04de41ba08ec6f31902419461e8ac907320194102812301fe011c61280410e46039c01686710ace15b458a8c091d42066c0f78ea703aa3c6464d858719220ecc1d88c951926047406386da821f1bcc6409065187a2b241cc812301fe3094020802d017a09a40b2810f099e325408e905c959308140918047159201b40b2817d00662e345b48c6504d141968328c3ca0df042400d80b2a0cf0ea488d86891929419664080ff0de608143cd82b321fe097400c835302ca05f40bc8b8d19322fac63290690a4a43aa82ed05d0db503fe07f82e7190141760f78c090aea30f207fc2d70e0a2f2408a80cb01fe416e64c904b893615a42b584a1095232543f48c909f4305b45c6826f228a059c5f54f9b8ad2416c6404f55808207c436d4f4f808200fc61282e917913d2e39083a104b6324273cc6c90031074e0208c09223a066c0e94c65817e030c5c68b6902fa09bc8944c1987321c841d084b119213006338934b059e41da5a2c245052129be12590c094db01e404c4575a69631a21ffcc810aea05e45e480cb07fe2eaa534c0710ad215ac8a6916f1926106c212919719210ffe1ff8c548aeb03245f580cd01a22eac5e48035008e3e821ffd15118d10d6605f8b82838f059c0b48b7a836301140248282803300640d88a8b032625520d8c359168a071c534857514da06c42ba801907fd29b614383328aeb0d645a281c70aea29b452886cd149529b653485cf117223fc9a98c6d14d2173c14381b10d1a1a3c9a58671216a04a4168833494d306c499f4a4d8ad215b40fc81e691ff23fc02485d70bc20cf47a588ff8ce223fa513c5e10bae3e6c33786710ad215b42b58e99059609f413d834f015605f40bd9064944700d42b6856b0102035401349f586260cc24f4d255243224722b8c20f1e590ffe1a68c52838f071c0d8868d0b9e1aac03b81b10ce2159c2b692530f5a0b420e3c1b10ae230cc03b8567144615a451381b10ada071c60089e907fe166c8d08c6493d301dc52681b10c9e316c2af8a208ae3159c03b81b10ada071c60085750ae227d46298b451832159c03b81b10ada071c60089e9067a0cb24f4c0770ace27a40c39346949b06c434649f5949a06b44fa4571836201dc534868d14ce30cc327857094d3159c0d88a690ad229b4537859b18ca46846194cbb8ad215b40fe81e6968b06c462848fd83fa1a3236bcbc117b2161c5e54575803209742ba834d0362314a2bac1b10bc219c42b3856906b215d419088fd03a22d144d086d700ee09149018b4d14da19dc2f8829917c22d8c0ad815920951b5e2ba83590ce21784190934b11fa07442b48567168a09740d8920b0522289c60c8a6d064e15a400c825d0dae06c42e790b50d1930660d68c0091fb15a42b6801904ba) (ReplayFast.packedGroup 6 0x173c2ef841506f20eec1cc805f00720d7c6618a6922c901ae08f83ff00e2159c2b585cf01da177c20a8379075e0eec1cc806b00d2017c37987f1007215a424d82e906be330c653892514d247344b4816506fa1c6a174c4e903e61a442b4856d05922ec460581e709460ba45df498997d62d62274c49b17c613a4015898917d70b245b14be38fee24e40699251021913a608f80c70fe23d621ffc0710ace15ac2e780ed0bbe10541bc83af07760e6437987f119522db46598c9d023e00ac061804307fe0dcc87843ff83e6316c1648c0c86e7127c65740ed80e200e42ba83ff018e25b4620804500f23b94076804521f20dcc60a869081db13a410380ed1e2d258e0b4896297932f245f9815317692f260ab815f17390ffe1ff868a975715a45f88bdb177a00bc0f9803f21e2126c2518e8f17d92da65f1815718ed05ce023817287ff01c427490810ace15ac03883bb06f20f7c27485750fe215a45b4811f07fe012c7688e8f0eb2106c24d8e6b075232b45f78157130a12de26c8cae87530ea42298f5309810ffe5b485670ad601c41dd837907be15d41ff8c9d0992082462b43ff96d2159c2b5807107760de41ef84e90aea1fc433783ff175613245f780e90eb212dc5e684a311652eae02e82070f9f1d645ef43ff96d2159c2b5807107760de41ef85750fe20ffc0ab8cad0992082463044c98ace15a43e785b887ff04bc2b3856b00e20eec1bc83df0aea15a42648bab0b7218e41ff80471e2d2eae1048c5a8993159c2b5807107760de41ef84c90f9f18e43e744c9873e010c08f85670ad216e40f6820309921dec3c0877f0de23c548558b8d005e2dfa5b4c56700e20eec2b48b691e56310a5b4c0710aea1fc41dd85670ad60de45b485df231a310a5c6c16922fd2da66548045009632ac7348b93193e108444f43ff8f9e2fbc64e83ff17992c1e4c48b7716de2dc45ac811f0aa62da2563c0bf0ad201c43fa8e8f15922b1c3fb857513122c1c5bb8b6f16e22d545b58b590aa6128c5b4c1f321e12c1e0388575131202fc2b3856b076e0de41ef803923121bac36f81ed1762012403647198ad201c41db87f51d1e2b243fb85670ad60de41ef866f092615d401c856d059226244cb804503a6009c760806f03da081438c8aeb81862d7a38ccac70e321b6c7ba809316de154c5b84ac997fe327c1d68ca6958f047c08b8bd08e333c5436d87191eea06640498b5502ce2d5a4cbc9890fee2e645c98b9516fe2d445bd8b8f075a047c2a981f30186265a538c0430082309a534ccb307da2dda511c11f18bd2626017802b16b125b6063912c92c7108438d42f18ce215a42b681e503ce09d41784925997a44dc65348fb97b20e845e548af8c7e313a3cbc42f1da11d2620d852525111c8620d852511f510f62eb85df08791c3608a93048e0f3f4434747058ace15a43278f2a8e070ba447945478bae1b142a346f38cde159c2b5934306f1028605085d70bbe15a421e8ed08a0b141457384ff15e9141628284f915d515d62b3856b076e4d822a3cfab0031150e3a488fa897712ec65784211945150688c8541093e12845e54541993e12a45e8453f80f645ea074c04701b603a2274c66f0ace15ac1dd919089af2afc27e8ae68977108c2128c9c87ff128c8b943978cde011c02584b6870f0114805417381a63b920add07302e6056a0edc55502c225920b9c4f909fa2b420add073132613d44b6411d880a027a056c9890a02258a03ac5030a0a2b1a038c5df0cde32640568c9709d201c45f584d900ea2da40ad8543130901d664c80ad192e01c45f584d90bbe19bc2748075175600d42e785690ada15ac08e804500f2430487c802700ee103c0698bc9209605cc25d83b1124905ce580897b0a0a2c1a08ec07117d602b42eb85df171a047420d843d08820ec4087849b02e61c1c5e441738cde05662588490823b2e340568c990cde04742488159084610946498c91077a12c20accc99015a325c0388beb09b2177c33784e90a8a2b9a08ec07117d632645c68173015a325c26c85df0cde13a42b4856b1792412c08e89d7139e150425a84bb19260ef41c8411d82fe01c62ef866f015a13a464c80751756175c06a81d300e22da43ac807b008e012c7bb8fc102a22f242208efb20962834457407180ea2eac0e9808d00e2177c2e780ad082e2e3464b8c990bae324c21e81db0a82108c55f407180ea2eac08e83bd0bbe173c056808d082e074c5c680bd00e2325c64c85d708c2106c22084b1179205d405386f10e2615140b081170331047605680ff8cde1242075c405013e01dc28a40ad815a154464c40ad993202b40758c9502b201d45d5866f0ce203fc26b91e723522da40e9811d1719074e0228a2282b3126c24f810f1921047664c85690ad604748cc8add072e1094648411d9932106c0b88a690f2e14fa07fc0eb192a02b464c8075175600d433780ff093612d47e0919909660484069842f070e3b945c6811d0a26455c03b809f16d202f4015803d00ea2eac090803503da047c8788c19193608247488c32823b03ac3378c99015a03fc2599199085e2e347e08075175600d425a80d31dca01bc20d849b192a14542028b69017a047437a914a823b1dfc25f40ff992a13cc0878c91093e03fc5888567161617c433b86a70fae15bc2bb85990d1503fe4be80770a26))) (q (q (ReplayFast.packedGroup 6 0x32c76581c7045503b603880010912123437983df17962dec5de839d12c501662b68567162a01c42ba805500020ee401c805918a24c7479a896d008e03b45e280cb1d9605b45c441db92da01c40008489195a2e445e6816d227903b602580490076011c4b68071000212249af8c6f00e200042448555073a30445e98c2d03de1c32035c4890aae32b202cc071000212345d2405580e20004244848d187201545358ba500e20004244815f18ed01560388001091212345e4400180e2159c2b5806b168e00041dd8379091e0f7c2048059040e03b402a84c9176605745b740ed80e201ac5a380010776159c2c2856b22461664279898d132617c433b85770f2a1f54353405980e200041dd806b168e159c2b4868f26d23f4202acb6d02ba2eba000c6910002015465e805903e230ac89988f280ab00040f6869100e201ac2eb85e10ace173c2b4856d01da07cc02a840900e623cc17281e5180e24c40e18b15058a407a039c5670ada321458a8bb080ab000407681f100e61a44038806b168e076c614855b00a9076e00080ed03e61a4447982e52266301a02ac1db00aa01440f685670ada2e7c6428b5b17622f040ae893103860acc114908712861c545ee819902da2e040898c2083b71c0c642810b8e062ec49a58c1c81db000434880ed12620b1463e40ed976223cc1728c8e80e701c4247806a80b332f40f98c0e800301c4035848f00022ecc895869100b209a4038806b168e32a40638c0301da2fc4039853f16dd01ce000807100d62d1c601912b176632a4063869100b209a401686db0df632f464f915b0e2e01cc0ae90a9214e06645e880c902ca462c643405980e601c40358b47000232a40638c030ace15a42b58ed1075e106c1bc848f07be10248958bb308a62dbc138815d0ee2202c36f400180e201ac5a385850d2201c40358b471806016400083df03b6042c134811f04e23d62085c06b00e22d1c601869100b215ac2b3800107be123c0ed82e906f201a4134811f0a7e43e404d801b00de0d7c01680ed0dbe43c45f68b7d0dea126c2519149177a0594085435f823e2eb45ce8b79264a2e32174c269023e01c45a382e9175e00b487841db80e22d1c4b690f922250006038806b168e076c0358071168e300c02c800106be0dcc2478bac86e72d1c2478baf083e2ee21afc06b00e22d1c601869100b209a408f802d1eb10bce9a0809285df05548bb4271805a00bc015898916a509a653887030fed000608f8071168e000413482e908a609c43b842e980e22d1c1b98c9c81db054c076426980e22d1c0edc96d222601e48bd4001823e13043bd875b0002031c4b68c9d18820e14062889c800313043c083a90002327202cc07100d62d1c2b385690ad63b441d78e8f08360de424d848f07be10240399113023e13041d4878516da2ebc015815d10160162076c0cd0dfd01ce038806b168e1612035c06b0cde124c039816108ad01ce035866f092603b45b8815716ae2d948a88b6280d701ac076807303b601c41db870516bd076e076806b00e20edc039870515d609a417481db0ace15a401587070b32047c03883b70ace15ac1bc85cf0ad2116c3558ed114e215744a5898d12e6264c4c786850c3617c433b85770f3a1dcc2c587cd0b1207341cf90f080e70ba403988f30d2101ce17980ed16be32140768aeb05d2076c08f85670ad601c403583b706f20f7c3378493007215a401582ef0fea3a3c5648a710db62b947ba822901264624037807306be3b9406a8bde86bf159c2b6805d008a070c4cb42f385d2076c07685670ad229341af804700960e5c40a8811100e1b5c49284a30b3e0bcc5b5435f8cde01c403583b709264b0c34842f385d229340ed811f0ace15ac038806b076e0de41ef866f092603b42b4802b01860bbc3fa8e8f159229c436d8ae51eea08a40499189110a01cc4cb81d317e62fec2a98baa85df030c015811f00e200e4069812102e60424037816501263dd438a81990aa6330c61683ad1ea90ba6038806b076e00e417482ef05d219bc0358493008e005c02d91310e320b2456342ef9f021a42176c5670ad2116c43f42e983b601c403583b701da1c1457582e916be01c41db8705023e159c2b5837907be311c5c1855323123dd438a819902e2312a174c2690cde124c3388569008a1e5c9ac82f305de12cc8b14269809209a20edc1db00d601c41db8705188509a665d93590d1d076e337807100d60edc24985670ad60de41ef80ed16de030c1768f7503b600ac65e8269159230ac1748f5485db024c8c480731726074c5f842e992b2288c1638c7284d301ac0768b6f03b632f464f85670ad601c41db837907be09a45c980c5188509a6061802b0ad215b48c486eb0dce1bc417481e503ce0974134816d190e0bb45e842e983da07ec511915a83b7159c2b58071076e0de41ef85691da21e5c20d8b93197205c483f406b81da177c2e7841507fe01ac65b8b6f07da076a035c3ff018e01c42b3856b0b9e03b42ef841506f20ebc1dd839900d21bcc3f8811f00d613043be87810e4e1d7c174835f09d205840ab8b6b16ae2d940218eb305962c1a274cb7108af05545f98c7722a231821afc75f018e0d7c22b802b07da32840218f1503e631841648c1088af2dac0218beb160d0d7e2b3856912d2259c2cd845685d3031c03885670ad6) (ReplayFast.packedGroup 6 0xcc03c8ee50006031402a856d0ace2c540268671000a00b405b825d04de1eec02b807100160164603400b819200042ef866f0ad22ef45df8bc117961b5c890819b06aa42b422a84ef00161c8a038c5690ad6465a02cc05700f200b400180b5008a00cc7728105021e01e405a80b721360064338866f23ce00042b980c50ace15a45368c7b183a31ac56f8587164d015e0018079005a02dc1378055191d00b60028079000601540168bd900d6323a016c00300f200140168bbd00d62f9a016c56d0006159c58a805500f201140198ee50192001420d842f005a19c433791e7018a016402b806b82fa09bc05940598002159c2b48bbf0dae44842b9894d164d015e20d842f0ce219bc8f385e10646320c022803300f23b940648003018a15b42b38b15009a308400083550ad2161c1c084550eba301c005c0010062159c2b4819b0ae6002c09c8b26805b19c433791e7000603140268001006217842b38569185e304c5fb8bd5194633140cd802d06aa15cc2c3838113ce2c9c3ae817d00160c8c09c8ab280ab0efc382402d82ca02cc1378c8a800b00140b3816f17ed00160018079008a00cc7728099019203140278053000200b405b841b085e01546178c2706aa12a400280fc80ab19bc33880f501ca03240018055100215048c1820518c612a462b40558006014c384875518d603d4000835506fe0e042548541198a0ef4382404386aa0dfa016c00300f201140198ee50cde19c407a80e504de00b40648003008a200424d810f1906314c11a8205024e4604643402d800609bc12e8045018a1c2c3928c210ada159c58a803300a2301c629819b040a167409381d500da323c1d8858719050016384875506fd000e063835915d6310403c80032242311a001caeb06b2011400184f300020d942ef866f092e1d645ef84ef1896151426c89848007057c0ab87cf174100060018071000212246238557000a000c03880010912123437983df008615d45758c39005a015438a402d80e200042468489008615d461c800315d6001437983df005a015602b8b5e805b001408d80710002123424480430aea30e40018aeb03320ee401c805502563ad402c800300e2010c2ba8aeb000a046c0168569182e3d541d08c3f0f2e4cec6254059800630cc00080030d12313a02bcf750df60bca02ac0031865010e0018c410b9e175c00180430caa22bc4c88005000601c4000848902be311a021c07100020ee40cb800326d100160018071000212345d0400380e20004244848d0de60ee401c85df0b9e015c20a870500062eec00281f1174645a45cf4005800601c4000848d1746015c0388001091a000c5a980c300560ee42e784890de6177c20a8705177601541ef8039263a3cd45bc80470076012c8c48b9b175a1bac08b9094800701c400080570006030c05f8b51263a2d8a001c05500e20004001805900d6122424686f307be1bbc3a985470a15000e02c85cf00e20004244848d0de6177c02b841500aa15a4066804300062dac1768ed0800703340218097023601ac03880010772173c244848d0de6177c02b84150e0a01541ef803901424624049806f0006001437f80ed21e6042c02384b11dca036c5f6410b8ad223ec3cb8b7a81db01c45cb85690f2e328a066c06b00e200041dc85cf0912123437985df00ae1054382805507be00e45bb80a123122fec5cc8045226a33148798bd88087010c08d80710002122424686f300ae01541ef83b900720e8404b870d0dfe00140498b55008e3cd45b1409780e2000402b83b9007207cc0f8809716c645a45ad409780e200041dc85cf0912123437985df00ae1054382805507be462404b8229110a2ec40628b7e80d701c400083b90b9e122424686f30bbe015c20a870500aa0f7c5da8b71198603b408d80c31942010c1d0806b2312024c04b8b95000a08a406286ff110a2ec2035c071000212241dc85cf091a1bcc2ef8057082a1c1466180ed19420e845b880c3176a046c01680550dd63dd437e915b1eaa422c5e9810b18c1016602b80710002122424686f307be01642ab8b71018603b465080cd00d62fca076c0710002122402b8b710b9e123437985df082a01541ef83b90ad23b443cb84b108362e5465f8bd302ea41fa066c0710002122402b855716e2030c1dc85cf091a1bcc2ef84150e0a330c02c811b005a01541ef83a1019a2e548c486eb1eea1bf47aa908b185a2f4c3818c60819b01c400084890772173c24686f30bbe015c20a87050aae330c5b88059007201140629135185a3d445e940a1818601ae85286ed05dd01660388001091212342ab8bb480af015c0388001091201642aa854f197d0166038857500ae01ac000405780b229ac038857500aa0004244848d0de60f7c02b80c7195a2ebc5f790a50e021d4c25b850880af016453580710aea01540008489091a1bcc1ef80cd175e2e740768b7902d2076c37c86f10eea1c4c0cc805708a602842108bac83b705a40388001091a15a45c69069183e2eb2076c07100021234066931d1745033602c8a6b00e215d402a80010772123401c85d70bbe19bc33880cd008a01e477280c901ca3b2c2588165086e02d2066c05914d601c42ba805500020ee401c80ed1e6a2e140668071000200e41dc8f3500b229ac5f040cd819a05a476540ed8236011c02581db01da)) (q (ReplayFast.packedGroup 6 0x20a2048c6c1052617342ee809086d319ec80d435f80c60184181868f1f0e004400782b10c0a1a7c032835f0b7217fc355847d065a01dc33a435f9fca065a1acc19b0422083c41b419783aa23840cd8857006a00e40cb8fa72282231444b88bb1f7a1e34397835910ca4a9c420925f103d0d660ea8197118a3e9c44b88e1007200d48a088bb1f7a1e44799878d0e5e1814478819b10ae1ee48e18887207a210202bc0571aaa355c20f8d5286ab0ae47c342f38d36477211ac5ff0c4e194a115cfe511e907561ac822b046a181436486b30d32066c01a8039209e212c4048621032e450445f88b103aa0f1c33f8e831cde21f481e883881a317d4068422b8456472411a86b3254e41e2115c2350c0a1acc0cd8033045223bc1ac822b05e6203c1aa885c86b308d43648fa711150bce179819b045223bc3648033006e33bc047880885e70bcc115c6c704550bce0cd822911de08d435980610066018c03282f3019e21141aac08f21b62f3c1a68cf885e708d478e819b045217fc872806100c6019417981cf1026436c5e787fd20061fe2179c20d0c4208d42ff85f50ac6066c11488ef0d3e1a64019800d002200e492f808f0e5233ec67c8b5f0f620f842b983c319fa340432185e90622089a177cd7702ba33e2176c4e702a108e631285a91d2e3d6c2c990e104723afc21583f71d290ba601b8039247509c60cd8033006e018c307821904d30a4c12a42338bee158c0d682330af609c480787d70e5e09a43cc427187c60fbc42185ca846717dc3ce87a30f2a1ec439987d504660f9c807426987ca08ca12ec6250b2507be14c8198836723a40668890823717fc2d4811b0d19066e0cd86b3006a00e40d9914104ba18147d38197209e075436486c710da22c444588bf11aa11b41e38c712392202404784fd03de136c83c879121b63ccc7a4887c84bb066c11ac6c511b507be0308033006e018c15981ad060633c20d9c19b03de1b140d941ef83361b1c5e7819b0d6607bc83c822b18e217fc8e486ad065a06b419b86c918ea2022115c6c911a907be30288c9033506ce11581ef04562404638883f179e21840d689011172180444a8c71107e2f3c0198037036647b4679422b8d8e066a0f7c03911da1a5448041ed807e1c320edc5a90d1507560ea88b10a3622b20eac5210a5a22fa0d9c08f1035065e23880350072065a085c10b082d066e7da88668333158c58d41978a1e125a0acc18b030e202209cd0fd09b9046e15c86ac82170f2c2334105864e3d1a07fccd102aa359a07ac29f21c503b62fc857081a3158c3d887291f2d0336303926a812f1b2c4844093809201142f385db0505020e0208da10106033404b80930c0229746d340938106428c04985fd01a203d46dd80411b42025c04180930bfa3af46cf80ed19be0fac44785731b4e192c6df40f58106024c3268da6812703fc6df809301e903fe04b80cd008236840fe828f1b4d03d604b80ed19be20f4449808f102d025e0768cdf010601046d090a30c1e180c30481051b7e025c07a80931125025e04186090c06183c01e8d3721464bcc6db80ff012e36ea07fd0a30082368404186030c1204146df860f01da337c04983eb112503b604180411b42428c07f860f049a180c3048d9f020a36fc04980ed11d504160fe83b50b1e16e207fc03d218234da07ac3b1075e36ec1f58db681db15cc068cdb7010b0ebc9794083a14600f469b8bd700823684066808317aa10cc0d1808503c636d40208da105ca36b2049c0931b4d02160208da103f2369a041c0b7003e007404180851d7e48f41c840cd807a34dc0208da104da369a064c13b055e4782049c639007a34dc0208da121462f5c5ea81f904da0a3c06480931d7601046d0803d1a6e09b45ea8bd7214603242c88fa5085e18fc6dd40c98c7201046d0803d1a6e09b40fc828f2146183c31f8dbb0762025e2178462812709b42198a5f0b223e92035c4810ce9016611d8fea80af015c72184211c81015e21284231c7d014e000836501fd0136026800080a300048d4804d86ca0132027c0330ada15ac1c3400580020d944d5400380a6000406180bf000600148898b5100aa03145bb8b5b00ae2dac1aa8587009e2d540288b5701a2059c02c8383087e200202cc05716d612a45ba40518002015c5b5835503a62d4c5ba816f095245f43db404f8186001400180bf16a2013c0358b66809f001406180bf16a2006c5b3817d23162d8a002c003018e00144b68a6d18dd0016002800300aa1a2a002c0bf000a013c5c78001000601545cc856d0ace2c545bf8573006615a41de805101262e042c388e700b101461de8097000202fc002804f171e0d540018055173215b42b38b1516fe15cc01980530ad2011c092806d03f22e042c38af900a21d5c1b483df08c63c3c3b08b97003214dc1c1405180a601443c985a2812f001402785d70bbe1102049c049149a3cd43d7404f800602fc002804b021e0ec404980bf000600140008055173215b42b38b1516fe15cc08783b1012e10145cb849b009e014c02883650cde12c45c9854b092a130409080d301e61e0c04f82b30e3e08a40d94097809600041b2866f02b2024e019866f096a016679a8b8480af10bc0384005800a46a40008365008a1d64026c66f092d00b6000836510f2161c5fe400b8d020a741864005808a) (ReplayFast.packedGroup 6 0x1b6006806c883f1a94351814c881718841eb43e583a20f92204c62724c50ffe33b8eac87cf003433682af055a086480943e59dbe1ea496b43e3801a46021cbc617072d08d60b8823481fb03f40fb42338d2e08ca1acc29b06b10f8629592e6861b19fc18642e3805e0b8a1ebc67f09850f3e34d8de48123111c048407589f201d21e6c6b30e910ede27e931080870e6c021405787ae015a1d7c56b07990ea61a0840a810711bc7e0403f807e020a1d0c12702521a4a1cbc5ef21990e1e34b86e4870b176c96243838d361f121c0c6111ecd0de630a844c86cf1a6c921417580620d9a08ac243231d032e0ba8115019612a40038c7e86bf4094193902709161aba1aec1cb015d0ba600692831e4506ce022804b087206ca138c6c911b1099e762806a84c305a469a41d588de133424941b380ba06cc47288351156075444c844504c2242c95186ab0c1a0a5402480450b9a175413e91ff10b109860d98c2283ab06cc47281d5079e13b44f58017002a182c8c9826124cd06ce36481b284c329ac75181491dce3a6a0d9c1d5113e20ac29e81b30a7a011411a8d5b1f7622341f69059199509462518d5c846b012c023816d045736e42108dba83ab075436486c50d8e237495188d883ab239446388ab0a32155c0d9c04b008a392a0cdcfbd1f5e1f2208ccf131ee2116c1e586290ad615a400090ef06ca10ec9399129050e4302084c00d1e263dc4103845b0c520f2c21b919b1d5219bc2688f89096904167898f71040e116c30086290796103c1b280011de64a1c14640fd801a18ac74c85a9222215f475e40f5853e3e4a007c60104ba3d6c2b484c71d2e4384007826706ba191a067c41b0e924a2428c89da819b003438e40b582b613b44c240a79fa602d41e585be800f1bdc3aa80a7000e0dfa059c46f0bb102be0588637067a3f5204bc5370a7a273a048c3c50c2a109a045c08b1686140c4d3408b8a02141c4ca4065894e1632011c00d0cda3ce4784401f803e008c0a8406382f2353a030c11901f9015e11080af011500e62278447153500de006806d1e6a081c3464035801a3a443b740338bfa16c42bf4013a5c21d448fd4011801a011c5c3400f8c02189422f85ab0ca100360cd800d002200cc130400d801e004400986cb001a00cc5e78871200608aa019cf0f001d003600886cb001e00347878880801f0754433400d802207547af8013179e3be4740800d0026066c01a80371cfe0c944778033001e333c67c831306e5003e0ae81551aee0c4c6b2400d80c2003c0848013006a00dc73f800d033602cc19288ef00c6019406787eb100a028c6a38d2b0626059c69c4011802602440ea819b006a00cc01b890910a6025c44a8011007239fc192883f103617ec106808f24be2d745b08729255e229c86b80911036061c4184039812207544848883007221d40cd88532006041201ccbcf0025004600980cd012200e47fc80111202180c02b40cd833623ba04bc091019a0044480860100af024445c40118c72066c03182930122004c5e781d5121223b431c806300ca00442dc862d012207547d589088023024443a8063033600440f1885303aa24242ca88f90b3607446f640138122066c0068011006e018c07a8235012e02dc12880130526015c2cc81b310a62404453889505d209c4476883f0b3606b436c88f91a86220c2ca80a303c64ad441841b381ea004c0d986cb112106ce07a827103661b2c41d41b38d9609c402b859905d2066c03180f5052608d4048803711d20cd46ef405781ea004c11a805706be2244138883b18ce06ca1afc057002608d404886cb112a09c441f8c67019a23b2138c19b00c603d4149809104e20cc490a43598cf24b32134c52b0cbd004e04b80f50026228c04886cb114d0986365884e8027004c02bc19b01ea213c048819b0d96214a009c0f501220984009883b0d9620fa009c0f50336018c130828f00ca025c1ef846304a2003405b8013007208347f2839100ae09a46a48e15084a3842134c5fb078a08d407a8091088e0fa448088f50d2e19e477686a684c309447d585cd04d109460ea8091121203d4952409783aa03d474089050122025a11ac23501eb075407a8f0f10c9065e23684e0820b3f9447c40f5812207540cd80390d2a03d4484885311da1afc33d88b90c0620fc36c91c3035a220c396833b0e7a41d443a40f59e1e3da2048c0910336018c07a8f1d052503d60488033007201940cb80f50d5a182c234889119ee38046ff40f5806e024407a819b04a2377c367884b0d5a182c445885b2536041414b887d23d62022128c1970c0a01840318065119a1b3c474423590b61b3c42f419781223c7207ac091006600dc12880f51e3a20ea07ac091006600dc12886cf1071024607a8091064e21f40c987fc81eb065c7f280f5032e1814031806506bd03d6048819b065623bc0cb80f5046a2f3c1308871109e400c47a426183360184031806504c2212c0c980ce84c302440cb80f504c21b3c467426181220cac1ac8bcf0c2e0984367886c86e705740a98ce081eb066c00880630d7616540f182e501e909a60cd8033006e018c2ee862704d10566355860d065902460cb8fe50122065c302806300ca056419d8f8706bf3c3c2dc41598d7a065a048c197033600cc01b806306be05641a39277012105660ac87eb0326))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ae27a850113b10396072842a907301e43f8907c906320c40b3816b1b7520de0b88d28906b10e41e98392906337640b78d969053364c0b58da69037059c0b78dd686d70dac40d43ab8ada19d21b5c3a30756383a017c02f0ae60e9c1b5481f9b8a059c6d147158aa21c5240dce17074e382a40bc63f1b51204e0ff820505a9203e680863f19f9202e227844b1379202606180c7017e33220dac1b505a1201e36788058d96278a400c04500d91dd638287748b4f07fc10282d087771b3c36588dc86b70eec1ad80850b4e0e42085c10b08d11ff66b0816d1a491fe63808a070896280a3fbc6390d8e2222389c639146e1c4c51d410d803604323fac16d1b2d1fc684d80b68fd705c40b68d628f9f05b466f47c981b604323e2c1791df91f0e84f9103077a12523ddc601261d1ede290851713151e8e28e8aec8f3f157c2a88cb08f2b173c2ef84128f270b0403542e785ce4b023a3c82d139503fe67a80fe8e0b05a40b3816b1a6d1bf648a86cf123117065788a9b147a164e8018a7a8b1324bc3d3894a817b109405e42bb8f261e5438386fd088a0844990896882374a9c08d8991101a3c7415c868d1f2215c208dcfe703160aec3d1829f0e0a3c7415c868d0b32046c15d87a305460a9414f8f0f0f5e162436489548b13162436489a08b1300cc2c486c91245162634292a309e61a741078f490e9a1d3c79786d50e8e1b2449b899b104224742fa926512f210fc05885890b821e7c7c789828b133cbc2b285890b260dec4b7845b23551ebe364898a8e0b1a744a889211232261c7a4820f0e9a1b244d28e81213625d449a83c91c664c844cc85cb13390afe28d897a857719b4338867305760afc9538e930e091e8e15089570d9e25743648f0f12bd1e761b68026871f074429c837d071d1e5e21d84128f2b25144a58951128e25244a7844b0af51e4e496892f124e24a4495819b12651e160a89179004d1e0e15e8eae8b3b1674872478188da3f34983474588763b8a011c6710045098e39787390b2608c483f8262871f028c3118f2123a21d142e4838e819701141f140bd817a032a157d1cd055e401a136c26d1f491df6794813720911dd669c816d1b251dce6b4815d19cd1dc66c381531ba90ac600e82b083cf06940f3476f89aa134c75992ee8ed7059c0b68d3e8ec327a44dd475f82ae1d760a98d908e3b1acc399871c8eaf0a6c14e8a568eab135434947538a8638e238ec71d142d1d264be852d13091cf6520852d14851cce399851b0a42283a399ca190a2e2852380c44f0e011c8e07187228e5b44040a847278e2e245496589b48e2f1c5c4ab813315491c5e098813713091be637c871713ca2c4c2978b248563006c1584725809207f4036459f826a476c2cf47239fc6054230ac6170c2a184451f471d8a5a284238dc5d30b9a2b6a38cd141010a02ca38bc535252e275a29ac53522751c562af855d1c9d1c4e523844714791116227844512e91c3630c86ea8e0f26444b2844712e51c1615192530d191c062238a0a8dff342c0ae8d828dfb00e454c8aac807300e454b844b15291bee6e2863f1b951be637c85290a46147458446f98df2276c28b89d48df3148428d89ce836317542e681b08def157c2a88e2a85b3072c34082d8827311b409c46f3878e46da378ca0314121f3450241af835e14a429285211389150e5068542879b0f3428d8529138d1bbe8ab915902a11bb66cd816d1a81150e2a1885516491bae10785fb05e51b9e2fd85928b4b15cc1d385a48dcb29d414c8a58863f09cc7cf85e88233175418f41098212046496446dd8c5243b236dcd071afd1b668488ebd178d198615181c28cbf0be4346454b87b2152a248c67509220d94000464d85321a6c23680f90f861d04819464b8c3a3d32313c899120e113c472458d83c607ec47e44a985ba12a42c6460984060824168410383c2040a2cbc2c712710b3611082cd0546078a1c5d14f23090abe07a8938816b13cc0ad8ac507be02d4283857685530c848578671055e142a110c29f0599040e3178597071602c41a18283044208741548027020640e2303c3c709fa136a302c1ff059910be1d8842f08c1167e09a859e8bb316a474b90e124821a3434583bd025600d22e5c5a71dc1167e3f2874f061219942cf45bf84ba16a41bd868b097a12aa2cec5a91d2e3d142ce8f868b571a0454645a38c3243122cfc1390616198498b42398d3e17fc3558f1d047243922cec20703f2230a2cdc3bf08d106fe19281be8b2b17ec3978767011e3a322c9c69b2605164621983628b1f16c432841bf837e39dc10c860904b2480a2c5c5b12009161e03d81488aff1cbc116457d824e3f122bdc68306fa186c29583c908da1dac213457782b601d4591400d801a289a0b9c00d02e515d600688fe8ac300342b04571801a3c622adc00d1dd5154e00693288a97003492b425b801a096a2a3c00d1d1513ae00684ea8a8b00342be453f801a4c22285c00d20250e36006838c855300341544509801a3a22277c00d255113a6006929c89c3003493044d9801a4672264c00d14a9130e0068e90896f003436e41d7801a075a258c00d1fd9129e006905488eb00346754457801a3e8a1b0c00d06c1114e0068f80889b0034730443f801a3bd221dc00d1dd110ce0068474885700347724423801a3ad2013c00d004d) (ReplayFast.packedGroup 6 0x47e41dc8385017a3eec466847e817b18e40b480bd0d1210721c2c2df070910767828f3a84c33eac2e686ab0bb63a0401c883906960b7c1c2908304c205a4276855509aa134c27d8036870b3eac2e686ab100d0d2e350803905be1af47d585d7069618e4740841d070a11f4071886d0ce910762028464870b3a0401c88390eea0b7c31c86fd100e3e9c3fc88a686b31a246fa434b86963eac2e686ab0bae3a0401c883905be1a84462807b1f7647c21a5cfab0b9a1aac2eb85db1d0200e441c82df0d423ee43b5807b23e10c26199833104960b4216fd09b00723a0475c817f1f56175c35e834105be1a8403d8fbb24390b7e01c8e811072420c0bf42bb9f720542158c81f1f6e3eb20d0c31f1ae105660ac8330817b18fc41e403980723eac2ed85cd1d0218e41c28489266a104a01ccfab0bae1af47da82b1017a00e40d0847d21923fc41a542ab8ffa05744634039817a3eac2eb86a10562038c74085db0b9a3f941d986bd068200e435682ab08e205043e38fb9054612241dd87848557145444640398d7a0d0494080bd1f56175c35082b101c6134c2ed8fe50c7200e42388fe70f8e3ee44418701057212247fc8f3a80730ac435e8341250202f47d585d70d4204bc74085cd1f6a3f94155847d0912145433a92a10b064a9c14b82b90d1a166445786bd06823a047f28fb50c2a00e44228713119218f445888570d3a0c242b1874d0f323cbc20e86f123d61b3c55f42ab8c72119435585770fea3dfc44e80390e2623242a6830b0e9a1b2c39c844f18622cea05ec6bd0562224c05e8fb51d023f1c7d585d70d421af40d084f308fa19d418c814d1fce27d431c8465100e20ec01c82ab0e2618f41ac8f7283433eac2ed85cd0d7a3ee4355814d0626223205ec2b10d7a05ec1a092811f56175c35080e311263a0431c84650bba17347f283b31f6a235423e84890cea068439185831fce27d412c82911bea1a2428080bc85633a047d585d70bb617347f286a111b611f42788675056243247f885150d5a4a9c75882b905750ac615886a11f56175c46d847d0cea176c278848909a6173435e8fe50c721454356830f065a3ac416f868d097a09042c18f2a897b3eac2eb88db08fa176c27888531d0218e42328fe5097a202c44588310af5202e414880a85631af41a086a11f56175c46d847d0cea4a0415884d521661fc674087f091b73eac2e6915d0d56223c3fa48d58d7a3eac2e688d4856f0adc03648d586821aac198888c919f3fc40a648cd86320532464c03904221c4a463ccdd02da3322436c3190b0d1c062ee85cd04aa21b40d0438180ee038a119c6150e2600e442b82ab04220ad4119870107022822446c84b0fe921d63658a488e1f183c11f85e888af19c43378456838f071c38747bf8f7e21d40ab81611999217e2e692ec8feb1b3c42f4169911a05a43fa488d9a7a059c69946fb89ee1bec21544fb911a237427d88c0912300dc02e8292903f09bc7d648178c72119444846fb8df6059c40b881e918b1dd4403457780ea15da447c07510e915ee487888f122624442bd89169187045c5e948bf858e1a3227bc4f71c2522f609486a11f56175c3c948bb848a027a45cc3bd08d10d5633a83550d191fe63ba880a8a0300e41558857056a1fe227bc63f1c3510ae280842b138613dc4df476ba3ee1daa458c6150e2600e4183874d0e72418a378c7010de121fe36789148ed7201c2bb826190fe1dac13045af8b5e01b215dd09b115e18e414884bd06e60aea457c63921360a442328df8915b22bc62048aba49e0cca453cdc502a635e20adcddb02ce36f205ac15f02ae359a056c15b015a02d2451c0f31f8a006c74d8884913b362c0ae8d1a9133343c0ae8d84912f380c0b08cf6912b35d40ae8cf6912705e481a47f18fe205fa448c8451c392226150930a90cb219468481551ba1079e74c81e705a121c6444816102be333a1b9c87106e60554667488f921e111c486410d824a0432445c88b19aa05546b5488b82a60574674488999fe05746bd48878b9e177c20748858b9e177c20b46618cc20b3a3cec43b0f3a0eaa330c66105a9220e18983328aef056c0568984817b18e414880bc80eb01d42bb850709fe2b12420c21709d50396338866f01c9034e06992ce849b0b3c16a86710499202e4058841088e2722440c26b052521fe3b58d9890fb07442544879824a1f22414c82902de059c6e44247848e3d0243ac7bf1ada055466b4853824a214a438c3731ac921b62e685dd0bae4a8412a4867917a2d4c0a98b5690cb05840ab8ce490c301ac160883e90bf1b2c4c941ff83fe20021b5c2cb04a902f61b58e151af2352467e8e11017a368a42ec187032620aa42dc47108f23eec97747938f263f1242cc23b049217a242bcac115de2b042238aca858704a41614855802a0522429c6a122d5213e2e692ac909748240af816119a1211631c8707088a112c4b043b387660e5241fc1291f89113e544844b14f908ce41f82330896113c53b423395062a241198a78849b09348c348438ba648fa2c8ce0b1c2638446a48e1519fa10948ba43ab8b22009a0f5c1a503d507160e29089075509fe17086750bc209fa420c80b138120fe38089f6855718e4155844b14b520f641e816702d636fa41ecd9d02de377241dcd4b1b5d09fe13f8ef08a0327044eb84fb13c5)) (q (ReplayFast.packedGroup 6 0x3eec5694217817e14142758217044a09ac5888b4315ea2b8c4c98e2725ae1f7c0ab8e71246640045248343151114167b984cb8d8a132a135c55704d50fbe180870485530c0417f82a886ef15c434542a988be01b2135c55107dd09660f985a4844b1a8c78640bf861a089405f837704d638b412c8e3109e238c42a3809f24560afa12cce310c06086435286f90a86478c76e83e705520c6c3e282591b6207dc2508def1eb629fc58681d1148109ae112826a87df15747294377844a02fc08283678a8638c2186c7f70dc908962ab822520320c32112c557017e22042bb8b1116462d0c33f852d0a0a082c10c821f044a0fbc50f8a4906ee414459a87e30ac617d41b38e9b24222bd2282cb4316462c44296846d132615dc3528f5d0a0a0f240ab84e30b7f1b543f292d6894b19fc3c586d50eee1f942df85a316750c363fb8b3e817f02fc186826a87331b24598430d8aae02fa135c55d1c5907362d49250817f129418680bf16222c8c5a1852d1c6102fe252830d1c5a047c3629019204a389447188df1c06387c545834d040a0a1c82f826b060235347ad8def00da02fc59e81cd07323d62186c88116222abc5918b43204a2a2414e830c894b22343fe8e2d1c06387c71282050f3636c42528b1116462d0c0a78992894b1b144318b1314ce11b4252829b0cf216ea446c88d0ffb1ff4558488d91022c445328b2316860a6c186c30d026a264a440c6c510db218c27f899490c71b14592485f95422ac242bc6031ded00be000802f02ea302a42ac515109e43047c243f787ee106655580b687470e8c20c8fda90a705545b941b5854606d2427c515091249ca41ec3f90cad1116222896a9077285c27e8a0690732b4c27e8b24906f2b4c0478a20906720cc6b7815519b120ce0ae815319d90fbe30085e7044a3a6c20b43e980020fbc1f48b6c84c70d9c13143aba4f6299210dc84304aa086c1d54615842a44443158614874f18a4220439b80020e9c1cd8ca6814300045ba8bb917ee32bc1f580a09063175c2e7865310531a24619481f8466032c32b48178abe32b2407c33310171f4c3ba47fd8d8a2aba3fcc045009610e23e9c8dd0d8a23923dbc77506691e8e36488328d871b0c40e4799851201b23c9c3330eeb0a2c036476b878a39ba3afc5d30bb6195a3aec6c513c51d5e34092908e930614189817e8e470fdc32b470585fe01b2376c04702fd1b9680c90308d871b0c40645ab90c60c1c79987e70b4616ac82845e3803a40422e8c6311fb516062ed85cd0b021052299c7231b7a05b46af44478d8e1b3c22343a38ba2178c20942e387460b8a293c6cf14c113be1ed84ee8a3b1c14376816f106d0f361e689730a6626121e6c51d0a4e25c2067c0cf25120f344e643e78ce20f9a0fcc1f91101176634d92648a6b1d5c372451b8a3614d2176c08905d914c62ff85d881fb012407e40978a62025a399c6292041156e742855a806b0ef401a444795ee111c569415f82be2eda391c16f02e234d2389c6cf0d8e2792387d289079a1e8a37ed02b263d15568a785548df706148f780db004d1bc618989f505f20d3231fcfa721f118f6860823f0859031e0638e128a07140c51d84fd1485140e28184f914711856392827a87031a7c194838102a1164635290148b071a9418a85610ce915ee2bd858312f2146c4b845838a3214944c5457b932a25cc29889848aab1c3c74d443f8bce069c21f45478e3a1ccc51044ed89da394469083eb1c891406581906d16562cda27dd07d225243e486083cb20390fee1b2800104f209cc1fd44f78ad615a42ef85d7123513c65698ac50a5a2b0a276c4ed1a2e0fa468e44ed87da0fbc721415f82be054c5fa43b98772055c0b08cec850b0a1403644bd8d8e2c9215fc2bf132a1edc4c142bf8e921edc15f447f9ba6055c71840b588fe02d46c0447f816a054c6e8444f822e36aa20ec41d0ebe057c6b7441d8eba376a206ccc102ae2fe21dccd2102aa376a1c2cc7902ae2f921a5c66103910cbe00e81a30fa5056e0ad816b02de3662098c13102662a9a16fc0d502a100e674080388583035482942bb90aa151a056c4170bce069c21d4039807218e47da82bb0072122c01c82c1015a47347d585cd0d42175c43086ad1072176c7dc80d7100e414c3ba42c18072122c01c80ad05be3eac2eb85db02520b0216fcfab0bb613b42e686ab007202b48e685d70d4218e4246885f08ca1bec05e86891f56175c01c81290d421e4c40b42c19d6612047dc88ce815b00e431c80ad1f6a0aee8498129112108ce0228036815b00e424580392502034c35e83411f56176c056883902fe01ec06a82ba815b00e47d580ad091a217a056c63908ca3eac2e686ab0d7a0d0494085d71f6a3f941d980390d42426424680ad0d12035c24086750466225c40b423385821c0419740bd82521e4c43240ada132173435581650bae39ec056817b10c2213c40784f702c212043468675057a08cc2c840ad901e13dc0b090990bb613b405640398072049435086bd1f5642dc2eb80de807302f431c803906963ed416f91290526081469640bd807202f41c2840d0c720d2c7da8b450d5a0b7c40343859f56176c2e68039017a0d2c84188bb0d5a098628a816988e213c205ec639017a0ef47408466817b3eac2eb85db1d0200e441c86bd06960b7c7f286a104c2) (ReplayFast.packedGroup 6 0xf6c2ef92f108e21a8c27781d704de02da173c4711f76134c43182e7217a11e47dc85d30bb63a542d8876f0fa6152a173c14300f601fc7dd84d309aa218c245835905ce203c37f435989aa134c7dd812f028613cc244869506b21ff41c088dd006d0e062a986c51ec23ec452543598f32012c37042e789aa134c24486951c9214dc3628c6d1ec22b4c57b87990ac619dc60d8a4a84ef19bc44040bd9a3a05746c6407b89aa01ec05e869f25ba09dc95185ff1f4e11f41738dfd10621a240eb86590ca610c48aa42e78a8620c431486530ae201140eb4277842e02f434f807b04ee096c05e8fa700f61a7c26a847d091620cc87c818302fe37f417381d7003601dc04e4277817a3e9c03d92dd0d3e134c2a1815f04ee122c43086ae84ef01ec05e92dd1f4e1a7c13b91f709a6135423e854302be075a13bc63f06e5096e23f83810839057e23484f6817b40dc18684c700f6096c05e815f1ee2180413b86590ca6175c1ac841d10c211fa1acc48b080a20ca13bc68904ed057e28a835908fd02f618684c700f6096c2a188310c523dc40af8515264e02f21c0c95b10c10d6628a8577083a32fc206886082bf15dc28a8629111e027c301815f2271096e97881691f7645543af41d7830605fc85c90b280f701ec0eb82171fce3e9c15f8dfd0d12096a0ebd03700f7134c26a81d700f63c747f38fa704b616dc2b882b78dde0c4c8f742778a8637f212dc5ff0cb2194c314915484af0d340c2424ba056032e43c874880f7075c03d80cb0496096c2c18f7104ad096e42a82578a863812125c0cb00f6075c2698fbb23ae092c85e8fb908c21d7a125c35909163eec0a184d309aa19646fa9155265e18a432984230e364b7c229813d869a1b6a065c07b03ae13544418333066a47bc0a1813f062a158409e821b0cb24b4432f88790e92032c17f83b31ee2106210dc689096d04f626390a080f7075c301813d043637d4344932f04ae01ec3018e97098e134c26a865925a24cbc88892c72106100c22d80b704a6175c125849721a606ec863825a8497444426984d522a61a3476e910b04b5086e30183590cb24cbc8d48256827b075c3018e97027a092c24690d301aa0b2c1928021003e05443f4801500f6086a125c1d704ee04f430184c709a6135402683811ee2150c7bf823f0496423c41e862b056e3dc475c807b0cb2100c24b868d08e61bc421181a70df50e06263857707021a246fd43b38aee37ea1c0d2d1265e420c42b838084ef04f423e85151ee2150c13b82b70c06134c26a932f258e09542eb83b3064a06ec37743b38b220cc213bc4c72352423c8ea85d70ce904f6263814308e20ecc198908508e2131c0a18331218e21e42c5813d09a6216c13b84e7237e0d340c28471098e431c30184d309aa1f1c1aa87010b6e207a2c1c57723ae38c44378d08896f134c26a888306660cd48f786a5027e15842c18861086606d403643818a863dfa0ebc30d1f4e075c357902d0916475c44a41d7861a3e9c0eb91d707020c9c86984b708fa21c225bc31323de160a1c0cfa71fce0cb409784d309aa0e046fe82ff0ddd0e06372854709e2217c959808f041e47647f941d7861a3f9c25b8381002a021c0eb42b78d1237f20ebc60d09a6135415b81d70d1912de7f3807b07010d5632f868d05fe0d521d9c0191e6e12da13bc33109a601ec11f824b049e2f1c13b908f02a20c2400b83ee84ef21e403d848908fa1a8c09e850d09ce416488390f90bd206141a6922304ee18c48e383b30f0904368608e9b021a05fa2c6c4c71eb6469c0d2c1a50b19096e036825b074e2102448c5eb1f6122362a183b88a6f2a8c29b8ab089df47bc23888810d4613bc0c0407f9f76420c04d807f02d112c633984b0910319c425b91e689df42cc0b484ef0f8d21be278808f0a8d21b62eb810f0881218e7f3830c90b34b74186484d8ba6176c32845378a6e2a6a422cb25026a2ac227ecb2109fa2b3a420c8d1116621bc472889f07ca213241dd02b054e12c23cac00106ca1e52258c4b106451246338866f0921070610081c08697080c1a5419f833e4d2240dd0291bad059e0b387eb903636522f5c5eb2019166e327859a82cf059c6da47cf8fd6349a3e2c7cf19951cf69918d508e0b2bd45448a4907ca2cea372c9cb16811a0639e8a4a85bf01ec16f46639c62058468542bb81aa0aea30fc1af1626279429c8af68b6711b430345538be249c2005cb2316222abc5448135001514ee4368b428117022c56944cb8996027a282c8592181132e7f583f8892711747604445908a1112226c471092502fe02980be87ab19fc3408a7e855b280450b8a111076053a10bc5b3132902fe35780bf061905162ab8e4c817f02fc10b844d028a051c23c8027055a154a10bc26b0ffa085c13583d5099602fc2828b130a76265491c91df0b4b463c41b8d088a0b1b147128e2d1622141491c8e3102f212846d845059622169457a43d5817e132c1ea821704d614143628b130a772bdc29d8fdf1fc114ee714825d144906e60dc80328a0b2d0c5718e3087ab1a8c1ea884110ad132e10b826b09962c445a189e30a7638c210bc26b0ffa085c13580bf0a0a187a10ec21d156d187e5888b430b4a42f457a45a5943e187c96b87e30fbe39c43318ff3240e04bc7318ad0842f09ac3fe80bf04d6085c282c6c50116))) (q (q (ReplayFast.packedGroup 6 0x12dc3a68f331e5e1f9c16e8a7f20062c3216ec6210d6e08440a782dd10fa2a0211cc02b0016076c95184f31e3a4094347868b1f320cb417e85b50472092c3108211060e053c5868ac3161615942f982f2860f230422942b58c5644441438215237e16d432b8461264e4b7c07e884284730d0c143861481db002c0768fa704722c4c5458ad31fce211423c8b248473002c7d38fe70471094e0ac86ae81db002c0158fa7204a1a3c0768239108a2c945898ad314ce11b482492da81db4b742878eaf0899002e00587fc80cb18047c292fb0e65002e186802b03b6019459d8b4311ba03b41299025001611c434585990b6a16dc15a86e11d1e1254078806c856b2d0c5888e4915ea168c3d487cc84a72d0c588802b061a076c532830700160cc41298a1f056a39cc59a8af50d2a3a3c370430794ca3e641988b3523820ad450f40ed83b62cec52480ed204a400c54440ed9686076c59d867d0c32237458883ab0d161a3c2da845280cb0c340158065204a127436288e516260dd4545829d03b62cf43418677060e19dc2f88a8b053a0064472862b08e212a404580ed1e5a28841058603050e44448ea92230b6a11821bacf610b621a54349837507dd12760ed86c5167a292c8018a8a85bb291458f852d20a10196015830d03b6131c19880650d8a2c4c5338b3d053619e434182dd060f2c9429d846d0b750b76533867905360064472847104a612a4510808b01d9094e3158603050e08548888eef04a61ed43ee40658d3a1b14589801914ce2cf4525829b0cf21a0c18380650e9a1d2c79792170d161a3c235859922c23e7424e8e2280cb2a2c34385350d3a292c10884b70c3a07443a6874b05ba3cbc0329216896f3b6c3dc8a5289531434731821d1ffe142224bd0c3166d0eae59d8a8914920eac10881d10b561d3479784a888ff0d0435d447988da004a227cb230a562bd2223caa50a562a6a17ac29f05e910765448b3b2006292220cca1f15a22bd45328a490ed62cd2206c5430dfd101e1088e58880748cc8008a2e87672a045218b1f0f4e2b9a14bc297060d0d563658b4086571f641ff8b3684b31b14195421b8c52180c10d8259216a4b1a195c70516210c2e315828723a90ade33f867d16190a2e561925f14810436580867f02190a16194905684731b1c11c426395462a5c2d98aa4849728c45218503029e290211ccb0f16422ab427e814e83af022c2d2415f8cfe04343d286d50fca41442d18a44821b2b1450b8a43018741443ed925e816f14ac579402b805600e4787807b961e3c3c84d8a471d021af47f2928115e60d0459c8a870f4e2ab201bcf0f025e426c52388d9075209dc0a08fbb155a1f1c56785eb04220c2c283925b11221d345318b330e5e136492f83711ff22872015c07b016e00ac4be82bf130a00dc4ca867f101a13542699037042e04343cc891f125e08e47d39051041a18844c789650fc615943734037825e00ac4be80b7130a11b44ca867f057e203403d816509aa134c01b87750f32247c4979051041a18843f187df0f12138c2de85c504c500de10b802b805601ec26a84d3006e3c749518fa7117611f424580c310ce1a7c11981d6821b0a2c3ba88010dd9030e01580372546122c23e8fa71e3a134c26a80b700f60adc08680c300323cdc01a84f681873c7415b80c2821b3c7445d85430186040e5dc815d16e9032e189834c818717fc78e869f0b220cb47ed864506a900de015807b021a030c01b8fa709a613540af91090522027c06584810f7d032e34f80b103ad030e08684d3005602dc03d80c3019600dc7bf90d301aa10d414880b10c6e3e9c34f846902be46b47fa92ba806f00ac08684d30a2611a43fc84d309aa00dc03d40cb80563e9c125810d09a600ac03d84690196101c14286b081970434269807b08d21fe40af824b016e00ac34f832b05223c1c05886370ba620d408180cb1fb50cae989832b02b1092e08684d3005601ec2898469049640b435682858522174c783424b821a134c03d802b0a2611a43fc80b709e2057c244847d0dca135434f86a9050a0a44058863704963f6a142c5ed06520a14120885f0d023fdc10886170a02158c17984bc821b134c26a802b016e01ec2a1810d007e0ecc23f8fa711750ece34f851308fa027c87c807703ad04362a18467018604347bf848d082213b456986c7159d0436097854309e6144c24580bd088e2c3c5a08b210c260f5a061ca6b1f52420a015c02b061a02dc7ca807b09aa134c061810d04b248441dc888f09e21ba424088650bee1b14636879300322c943cc877520560f1c3408547151616348f98b3c84b3086c2b887751e26027a10dce6920b1043628a840d10a9030e26984d500560c3405b807b0a86202c01f8a9f1efa043201fc3b9091620ca015c30d098e18e405b807b09aa134c2018419109e48442bb841d1efe32fc690848d21a6120401580c31c8a431c1d98879056e4544165803f089e086c6f382591ca910762bb86e909e210742c18c6d0ee9107615b854711064a6215bc28b056e1dd220cd18f2106103673487748807134c26a830d016e01ec2a1880b231e0ecc10d83351106197c8f788790f324a3a1d9c66309161bfa1c0c77302aa054c669435983061e6c0bf42e7869a4a3a0dbc33106660a8c0db82d0816f01ec7f380b705ce40da05bc4d502d2) (ReplayFast.packedGroup 6 0x1e1c0cb930707862bdc771862906a902be045800b0432010c5a1801916261a9433c90bf164a14ec23680af23ca2a2c3438299061a3d742a1838307fe430c7b040af96262c942368b430432006447286a5025e04ec09f830d1eba150c26e86d50fb20ffc0dc8f608117002c086808b21b6010c56980e7164a0f1c34d802b00162c4c086808b02be288441b8a67015e17ec2ff801911ca1a940ed8b3d055a2a2c8f98a4b043e032419e9287244e027c285854315ee39741be8d1881cf00ac005804316260434045815f144220dc53392dd015f2b4c2fd85ff0c72006447188df025e04fc0a18b25107211b41e391fb0f1a1e4436a87670e5e1c441db83f107e6497c0b1844306ca292c0c8818d01ce18ac943849508e60f7420d80af0ca22e9c0e58599035607d20afc00b01160734086408b80862b4c005802b1686022c2fb815f144220dc1168b250a2a077415081d723c2292c92f921b0e621da482183650931075e41b808b23ae075c1898d1283bb08b428a8ad3066a075c0ee422d9686288456985f70d2e022c0a192f115ee0f140ee82a1252a292c106925f0c461ca439787b10fae19720eeca211686299c19a917124921f5c525872f24bd057e086804315a62c4c472800b0056057c28a81dd064a02fa0eec0431626002c569810d0056057c592846d0a2a2d0c10c85f70116299c33c91711dae1f543e887430f0e47ec09791e515161a1c14c838705b6128465a415f968608640a1824b2496480c5258a8b14ce1a1c8b887d50e8631740e581d11eb62cf2086c04315a62c4c00586a50056057c592869b08da0f1c186903d106e0434533822d03ba08e406490450d1e1a2c7e5910d1cae027c1b942399682288441b8ad3164a0f1c589846d0d3620e42f6801914960a4492f820d072e1ca48ca8c4516ba1e1c59e86a924ba136c3178542845b2d04510883715a6057c59283c7107217b447188df025e475c8fd878d0ece1cbc1db83f124be08b42288a4b0356063419e8f591a2104361508327239e4c2c08641dd968228849248a4b052230d41cb415f82862162086c29119ed04162ba833d1556024c29f4043820a3e9c0af804304720b74005810521b617fc015859d055a043412c81dd0192027c3478fcb1065077615b828b05b2030c52081dd14890b6651d835d15990a2e34c8a79145e2a142fd83c70c42083482885651ccd09665088a071436077623686070da6168a086c259001608e40af8ac5142e0434047833d013e34520afc04304720b7408285ff04b21a6400586a50a861ad4278871d0c5217ec29882ad03ba14b41e388b3161a29fc8f9815f1481077635288c1163e2a040768a4302bf15d410f80c9067a489c285404384720b74005810504b200ac8eb8043025e436c2ff92a30b3a13cc15b81dd05b2057c2ba92870786137c3c686d50e5e1f9435b85a30b864834566415f82be0a2c93682f285b34a8c279812f1422286c30c83d683bb3c741898ac5142e023c68a41c98bfe4a1c86d902b1efa0d847cc81c903b9010e8eb812f0bfe1a942a1872109e21c7431485fb011e3c747b5853106260c5c5b38d110bd20f4c1c98d0d093e0e7c58084bf0ef61d6c021837f20860d5c98a876484730b740058105039b17fc81d410584b20b74005802b05b208e408283070542073481281db23c20dba183c33524920c741ea8307001e0dbe3628a1f16762a24524835d83a21f2a082c25905b20b74005802b025e076c1ae86c516222c8c59d846d0c320f5c25284f3020a0bf21aec12f0aee1b145888b2308da12943d2423984b20b6416e800b043208e490191e507aa0c1c00786c511ba29945448b3b0a7e29242d181d1241e1f82183c6c516222c8c568846d094a181a11cc2d9025e086435282390d8a2c4446e85611eba2bd42df82fc837306e434a836f004d08e62bb86c516222c8c2058a490c560a1c8f1823885b31b1437442598016050c96e800b0286398c005814305ba00ac97882d905424a5481281db04b10b66005814325e20c1c16e869900560b6419a9249215e4a2c1ae86c508310b6610c824b24960f543628b1114ca2bd45248a8920a20a641f287e116761d0c16c8f5a86bb16c401981c10d250c1e3628e4885fb2c44591920115e90bce5808ecd158507361ea81cd056d092e0a186a50aea032419e91bf244e092a16ec00b060a0c3416e8327239e1b1c3a392a70522381216ec30d00160c143638b0f0e8e396c590846d1642298c7d3903d09fa2b3c50e86070f1a1e2c397874324be291c16e8a870eae26dc1ae8af285bb15d481e8a1d1f4e2b3c0478b2111b21cd4156902b025e11ac21991fb03ba1e340d4857e855b0ce415384e11ef220ea125c3db07b2024c01341998f1a1e2c7978199166a3ecc7f48599256103b692f872b253d002e0058fa7049603b401582ad10be098c36a87e51562168c0ed8454849703b412542b5835239d2156c0ed001649bc125d115156108e68ea92bf2221053e09a920081db002c01580ed0bfe3b647d3814f11ca2c4c5698845164a11b48fd878d0f221cbc79992e1245a48cc5458a21149618ac88882870d1e195c17e80cc829f002c95184f30056076c11c824b254e0ab40a78b0d16022b0c2b2870c829f083c0a78a81158a3d243a6872f2419092e00592a309e63c742ff869f065a01dc15a82b70496)) (q (ReplayFast.packedGroup 6 0x1a3c338866f23ce014c075832f00360014164866f0ad215b42c281f304b200ac811849b096a43a40b9807300de01e417e803c83e7178433883210cde479c00080310ace1c9c5fb8bf117b62fec00182fd03e615cc4ee88cb163a14bc92c432f8036014c00281270ce219bc8f38209065e16141a2828b00550d1600282c9068a24e481190068037014c338866f23ce001400083650b2e0b1c00d82312242161434583458cde12d42eb85df0ad215ac8778fab086e150400c907d012e2b72183c0010062047c26242938d16082451482c71f96005c09385cf060e3d5c82290b505250cbe202905901990cae03b821282ab2fdc0aa8b74828f177c2b6856b028e1322183c475066905b60b68bd4812f12ec04b8b9685fb047c639403d80020d9488d8f65000200c4001803d21e21bd465c8ca9229a2e4a179c05f08d10b7622c86ee85b7036c2c342d98486433a140c62b05010186384806082eb180439185e881c319b407092ba805f05d40178ca6856f101423042b581aa161a153c4cd0071006e00d8fcb09290a2e257902f01660ed40084231833208c4257902f04d308240804263a2820d6c059425f82ba362212cc19904c6097c12c908284c7066412f826304b243e2131c19904620d64104902e84bf066449c8f0282330464356425988de437a127c0850965092e189832c84730cf410f8f3c84633e3c0cc422f88de4b8c761422d82ba347a111c5d518b1084e7d3809e841706ac89c41a3834649a20fac939095d07c63529274820f08fc12785e88203041c08083028083183430591d6807b1dfc36f84c1008200f46a241e189a2133c03641dd8ad217420edcdcf02a635fa0ebc5ad0b5d073675c92d8839306741974071803e0e441d88ed1074601c43ca41bf88de4b8c25941b9a2823b4405941ab80b20ff201fc03f0a9a222a0ccc1930015065e106810d8d0a18740864191806609048b6418da07a4a8c822902b08fa07220c1c50f04a505a6312853082c7083c04785fb1cd905862fe858e82af34140b0815719c5057e6be8d02829f1efc1898f8a821b074414c91d281ef187494f40e7841e483439487871d0e2e2a009c135002502be84e84c2814b491412a4091830a1f240c1408b9d324b4a03dc1232165010e1f7868e806f0df430d86830aca11b429583c9006e1e343c5876d1e5e1ddc214842706f21f3425584ad0c7611242d091b3079e176437a8213014900de295814e8017002c740800b1df200ac4ab897312fa002c048898f0d7a0d1c1a485888057002c77c800b1d0202440058163005629fc84d808a8057058c0488037001600ac05780e700f6115454d810d008501ee00580370122058c05780e708da426c03d852b0b81039e552909b076502be7f3803680870f24236868b0086166455c40919fca002a021c2630086136a03dc13500f61d3c36a84e309ba0f242798fc309ad022e5518b0d2006290203dc18d026a100a01bc0371e1e002a01bc0370016435c1d4834100f6235c4698b0f167e2c84579846d09fe14ac1e493070f1a1e2c3b68f2f0eee022c54386870d762ce430d837d1dbe1f343c083e1084e12b40f883ad018203dc7ac408b87522c8486b8af30a5611b41a082a70d76388459c407b806e002c86b83a9068201ec3658b2315122bd434d83c901162cec0488a651fde287c2f791f31e022922048c00b21ae2bd4588837d0d0e0ea4591869b08da057c46e83410532039c52486350aea087c06480af0f1a06643b6809115a1039e34381d11e623b7a057c1911e3e04bc2bb92270e8a493a045c47f001501ee01b800b21ae0ea41a082ad025e0d1435d80af0d962cec5888b231492057c57a819106fa1a6c1e4878d0eda3cbc80b84270f9a3b7c12f863b245100de045803700f62abc59181350016039c54492e10e9e1b540cb40e7955e2c8c09a8b11068e46e48488af50322039c0e581e10f1a4c6459d407b80161b2c03d40378116002c238908d006e2abc84d8fe5083900de0058fab0bb605a43658036832f3a040c8c15f05f906365218edb1501022e045800b1d02058c0c68b0f155a2cfc5438af316420a74134418d8016426c74086cb01cf057c0734163a502002a0afc44f162104362238aa281cf2c445578b2314922bd409a846d0792101a045c00b0056022a057c6170c222912045cfbb21360cc434792811f561a2c88685db024e42740b49083112900de01b8b3e8017022c05785ff001626544be867f00563b647d386ab057e26144b284f308da0f1c26d81db0daa263c3f286190d6d02be00582168117002c81b404389e63f0a005c08b1f4e022c0218b13001602bc51080e7054242fc08691e114960834186853b1686057c1ff849682bf14ec5928b430bf21f5c3e8856f0e5e1e1c118822f260e02340d48af724e600cc1b28b370cee397c917410d80862c4c005808b015e42fc592846d0a762d0c00c88e5025e04ec09f830d021a1a942a18f5d1f0a088c860802706da49ca086c4dd0daa430c19540e780862d0c0578a210bf2022c589800b14ce42fc592853b08da0434073820b0b8e47945458687070d043629d8b25168628842fc90090fa21e1c09781970b92039e5a18a210bf214ec80487d70e5e3e5c11782b5166d02be0218b4301160064589800b015e299c90181bf025e050c59b8b250a7617c433b86a70fa2) (ReplayFast.packedGroup 6 0x1932001c6830ef10006001800118a1000e0018001000a00342e7812b0d5a006400d8034805b240c36688d880372034366881c8033001434485d70b9e194400086ad001a3eac00d4003986e0006002800106ca19a40018019005a04a40178887110a015412288bf114500be00c802d1176001409480030ad215ac26687e900020d942ef85cf005e0ef4085846104660e9a017c0030b9e1aac00c802d1176001409480310d1a22fc10291511e46134c1198939038e00bc1ac842a805f205c01740318ad2001400185cf0d56006401688bb025200342b3868907823cac63083e90aee200c1748792805f230c028402d8006013200cc02d000a175c2e780190ca6155c037402d8006311a00cc8290009000e002848b00060064029802c8033000c34685d71f56001400183c10ce200ec1688031005a133499f800d003200bc03b824b0a1e0afc645402f805e001201dc5d70ace173c2b48c010406195c99e40318bae3eac00284cd005a081c001867105a200342f08019006201dc196832320be10f401d92dd0af6028201dc077040e1784338832320be10f400c85690ad61fa41e088bb153e0a3428881250aea071c04b890e80634cfc1e0802f801a135436187b6805b30cc001c005001a159c2b4856b02561a2401e802d005e0ef421184cd17621fa41cd8003077a46a4344803d0bae17842e7865304aa00c47d384688063175c18688830d8100be0028689007a00342eb85670b9e1944037802f009e2662017c001012a15cc07d402d800a1a242b4856b005e13343f4839b077a00f40958423176200342b38031000700d402388151022000c36b802d03da2eea018c0050d1200bc018803d0bae17842e782550ca601bc01d8fa7117100ee006803b0fea0c3419983410fe501be006806e8063175c33787c3080a047445d92c6805f15a42b58005099a1fa434485d70b9e194400680311d4e00bc03780e90d9e2672037c991009f0a9c2934031800a1a242eb85cf0ca2003433786690ad215b44568991133a206407488f30e0607ec8fa80310fe602ac07240058d1e0014027868b00aa30dc09382c701e6005c066868a809f00140279151001a01cc2c2800106ca177c2e78413001a01ba039c7590b0a2032028c001195a2fcc5b88bd307d60362027c00d009e1614028800106ca177c2e7841300df28b44b240518b0a00041b285df0b9e013c2098005059200342b382c7127625944c682fb035a247c03b8292809f00142c28127001a0cac4068377132200343fa403d80020d9433786690ace080416281c48077178433885cf06460294455403185ca09fa017c6690092031438184568037006436386c5134500362b4856b0036003401e802f224e13343f4800106ca177c2e7848b082e074c01883bd0bae013c02a846908823a52017c03d001a006c2458b690eb2020c00d800d006215a42b587e9007a122c5b4908307be000c3ac804900760004027811500aa01cc42e802b031e00ba027cc37007b003400d804f007a0b1c0288030809f006c00684cd009e434c8c7832503320ad2027c00d0036133424585690ad61fa42eb86691e46096c7d585d70bbe150c37c8441046203bc0274051917e0154619400d806200348388051222d014e02a868c801b013400d84cd0bae014c081800d1f56006403786c9005501be2e78ed90df10036029810310ce15a42b5801b099a1fa401885d70bbe3eac00685430df211040bd8ca4801b175c7d58019003613342ef800d005609dc2908525008a21b444d400d8bae3eac00c85690ad6006c26687e9077a177c3389035035e11040228fd3028e0cc41f7868d05a20154304800d05e241ea029c01b00620ef408e909f056e01dc26a821a8063006c2668053003600041b285df0b9e01bc209803109163ee4358857718ed00c600d805300de00f401888be80df006c029806f0ce219bc8f3801b09ee014c2eb8fab0916150c4ad406f80020d9406a848b00dd014e00d84cd00a600ac2eb8fab1cf103a62af8c4c80df221c8834031803600041b285d70bbe173c3448fab003200c47c7848b1f721aac037802b110e15dc40b406f8916177c7dc84f700020d942e7806f035e104c03a8cbe80df177c33484f7035e122c7dc82c104b500c600d86890bae19c42b385cf0ad200c4029c01b0bae3eac00c80530206133427b81ae80a7006c2eb8fab003213342b4856b0fd213dc83e81af172e2ee465784bb02a6157c5fb89c901d205b201ec48b175100c6118860905a24cf4600865680371a3c002803d03a619bc2b4856d024e0b24757915105f20bfc63990e91eca006c0188bb100a6011c80380d304ee158425991990762124c16e846880a700041d2866f096a000c183810f0a8100c600d8569000a00f475782f905fe159c1df80550b7200c4029804701a6124c8cc40538cde12d43d5802a8063175c2b4856d000a00f475782f921d2074c2f0801b00aa09f47d591510bbe19bc8038353096a21b489780528037001401e81d30ad215b475782f921d23d94000801b22a231cc1d282c900621614404843d00a62ec408f8f5880a7175c3378fbf1f5612cc00c802b035e31ea01ec01b0cde19c48f38155224e00142eb8fab0d1e0b1c11881f50df1006e00285d70bbe19bc334801b03a61d64074805f00963f042a08441092222cc15b85848037)))) (q (q (q (ReplayFast.packedGroup 6 0x17478e8313061e07bc18192a30d3e1a3c23e80ae83df1f0402280470357147402d805d00be06aa0e7c6c9005d06c60248047068e0bd2049c33f012500b61dd802c833f1b3c36388e48147028c02580451e15024e04981b1033d06fe435884903a222d20d5c7a3005d06a62cc81aa831b31b4364890a83030df447b415984a2391a0a3c159028e207478e88190d9e20320acc181031a05641a381a882b306340ac87ff0ff606a40c08afd06922054801865a83532084364880c82b306040a3881d00b6012c02e805f06820cf419c8329064e208432d87fb0fde073c10686c7021a056440c418d8302005c00a8e9d0fda0114023851c830306048f787ec8303062c4064147828e082a0acc25d1029051e3658f0f103104e628c8f1e826b1a1432541018d9a002a076c72d030103764ce865b12420afc8f940d189b202ba061c04500961fe431982f2816707cc10084b4810b0cac367811a80af051c02b404f8166013c4ab80c312760a6c0428357001625f47f38159130a1c9c279852f027102ce81680b281874a9c059c04f12ae247c107808506ae002c4be8fe71f4e261439389650a5e1bca027cfe70166265493f894b010a25f41ab80f91f4e2594005903d123e17ec4c283c701662654236852f0d361a7c7808237009e08348f9898f02d2264414880390c2e2f0c34586e30f62166436a87bd072e19041f68f82816702cc7d38964816702144be8357130a14bc014867f08da1a6c1e3903d123e02cc1af8337127624bc310820d20a203443ef898d0f120c1c7eb40b3810a002c4be83570a5e252c07c80b312760c9c06e8db2816702144be846d06ae14bc81f86c70e8226443c483072545021604282171f1e1a7c2378053228213347d38f99049d02ae2668134810b274c7408fa7010a00bc1e68e8112e600bc7878fb50e0e119432d8e1501460ac46ad408588de1a7c7c7805322823e3c81782090d3e043c2668fa708de12d40598101056a021204bc69f0bfe071201bcfe51d0206fa017c0c3135200bc81e80aa805f00bc389802f1d62025c01c89d1100a26d40178915104e3a0407689c91fca275c01b89de812f1a8407a84cd021e12bc0fa82eb012d03b628782bb25b902ae05589e2818700bc06180ed0d8e3ac44f240ed81da1c4c01740ed818600bc114880705ba3eac19685cd0d59030e017871301863c044d640c38156278c35e833b1362030c7f289de818700bc30b820d122a03b408689c124fa26ba055c6cb005f27840178f0f13c900be4f080ab0eba40f44da92a309e62454289850f1382275c1e3859f005e146a055c9e106ba26d44d486b30d322454415875d1e3a4a8c0b4832709e6277c4d7867d0a26143c05589c113ae0d644e883c708da136c061878d0f1626b40d4818d13ba07bc4d841a9922a1a5401990c306ca06a42ca89c086bb1d744d48915254605a44ef85650c32144c28789c10dd6275a1acc0ab0df10d5e00589148367017c23481b286ab045c835427981c64882139c18102fe3ae4139827901f508ae1158d36819f1c3c06743458d0a06aa198c953134e26044bb83e5133d0cbe4198ffb0dfd082e3628820835718740e8873681bf037c4544031841606ac01842379f1208da195c46f03a50c7e8e1873f06d10b7617c90251f1e00e20dec1bd006504461968f1c81bb044406e82dc860f13cc7c142bb8576113217ec2bd015d0bee118800b053e3db2060c40107ea0312003c0c10842001a02ac9e912be015455442f18782213454e42e98b4e0a3216ed00721aa0b3a066c603019900162b1867b00090b26180868e85870c2c160c16d1f3e3cfa15fc5ed0bf6248215bc7911e6648d215ac2b91d2501ce198807306650abe7d6827903f904d634782b9038d00be8178f8f041200ba099c133026a26e2000c0010c910a4e000857c851700041c540e1800203820bac00102e90636000818c83e300040f841ab800206aa105c0010415041e000810680f7000403d42678002099a10ec001043909fe0008ab684fb000498042778002132a112c001044909b6000885684bf0004863425b8002141212cc00107ed0956000883c8497000431e424980021552123c0010b2108de000916a834300040d042338002091a10dc0011fb5081e00082c2840700044304201800220fa0fec001063d07ee000826c83e7000415740a78002029a07ac00101e907b60008aaa83a70004752406b800201aa0e3c001227d02a600080a8838b000428541af80024a1a0d6c001233d067e0009284831f00043b1417380023aaa0b6c001237d05ae000848682cf00047ae415580023fc20a3c001229d049e000842c81c7000407141238002458208fc0010c8d043e0008f928217000484b40df8002037a081c001217503ee00083f881d700046b840e980021f1a072c0010905035e00080d681b3000476940cd80023ada062c0010bd102be00086748157000423786a51f1e12bc09186fc814b000481540a18baa177432840978d7643d40df409586e2070a001c665000501de2fe865480e7180c10a828706d63bba037c0f102590156099876080a700040938fd90ce9014600086a51fe23f12027cf010cb501360b3816b0fd500f60fe81e68077206c0b581711a7500d612f8d148063092404f402f85163e3a00dc64f015d006630183e6801b08dc0cf40058d0e) (ReplayFast.packedGroup 6 0x3224085405d9c4a011e0ab8047024608c487c8079218210d40be87f12406031c1a6829f1d720f2c098860f02a60174124824b23f2035c0b5830905ca35ca06bc157018e3ae486090f90c1e04c402e824b079609248fc8245008e01e4091823102fa1fc4901834d039647dc11882c705f612340a2405d808e055c03c8123218208c40be87f12406031c1a682d702620acc0b28229016a36c41aa870b0e3e01746f790611bc6090c701405da18207bc75c90f90c1e0b940ad81c9059a079406b823d00b9031e1378e0302ae011c09190f902fa04c4058827307f609bc13a90c1045229bc6f58da504620acc06381171bc2384c1718e0c8263055c8608385048a3122091c10b09f61a9435086a300aa1b140988132808f055c03c8bf5021605f43f8804702ae2fd4085817d218208c4901834d1cfa371a023c15717ea042c11890c100f2373409182e5238e011a0add0f902160d0c75c83cb04b618a40fc41578f7e055c0ad823110ca0b1c6e6415b8f7e055c5fa81f31bb6056c2a8802e82af1efc432885302ae0b1c1494127886207f40e78126826704cc4ec4007873a001a00dc01b2346166c0c790f6808b13540d581b50089094626a8044849f0efc02240958aba3862012c0250129082e2d38294838307040b7817119b6042c69841c18e7a042c68a403b805e013c01d820b070100ee01781c1021600ea0e0c6a50d460702105d0070099070638b8be88353020c07ac02f030e013a041c04f0462426c0d48f0f148e020c116820a8107013c118909b10ea03d484d8a2f254e3a0435e8fe513e628f4522820f0bde3d243a682a70bb2020c52141a99e1e06a412781c1009e08c407a8a871fca400c59c41c19e1e2ab207ac6a101e906a60278231038206a2127c04f046b08c4116c46f02a906a63658fe51df24a04557845514e64a9c3428a01054e08340d4868a8383013c7f292811d0208d411681c0846b164c578422d8e9a1b2c35e9281042208c4116900315124a9c4fc82a70bde020c2ec8a80845b3eac2e68fe504621a8459d86ad04573e3c15c810e83831a8414b810e809f07044c8804f0fe907067878118837f3e3c7cc80530e3104664ca86c50231051e017819301a103e60dd804480070e3c07c853906fa000a095c6cb0d9e0466027899281bb25f436780dd13063c3c4bf410588f6009a06ec6c912f9029614382152555025e06e8119064e08c4115832704620ca4052865b043e18ac19e80c9208a041491380970d7e248c4a08955028e04ac86e899a814b0c9c1188329014a0d0419c892312822554106810d032f05a44d040a5837e0c9c118832902d2029435f89a112aa248c0cb894082333c7406ec22d01ba413411840dd81ba0c749248fa902320d044d2898b12de1a6c2f683c7205a196c4aa90af0522248c8f989a1209a248c4aa894105320c7c6fa899b0382172a08cc11901bb0ca41938231046a261c4d2869b06823a040df8975014a0f244a88f011f4e1aec06e896a846b0c9c11886cf009d08b6826823104571b2402742218d72436203bc5b100ed085e0218069036104ae346868b02563f3c8aa86588417082c51a86c91461082e5188f0f0d9e28ca104cf1b0ee107be17b81bb0441073e2ee85d501d5034606881cf123907862378f8f00a60752068c87f1e1e246200ac01501a1025e00a80968087005402141d7802a075a0e2c01503c1006e00a801a837f005425841b3802a0aa20d8c01506ed06ae00a83ee817f005405f419f802a1e620c0c0150ee9056600a91e88297005421f40ad802a02b20a4c0150f39051e00a85448033005400c4023802a008a079c01507c503be00a8570818700542a540a3802a13aa04dc0150389024e00a850881070054274406d802a136202fc0150985017600a84a680b700541b0404b802a114a024c0150875011e00a8432804f00540134045802a01b2016c015091e03bc3cb401781d2145200ac09315fa0114025805f087200540a380171046228411881b121363be44348847200621ea00bc083002a051c0798093010600b428f80170072011a016c09315fa00b4041805f002a016c0a3804900ba209445b82310362426c22592a7051e06fc6f4404780be012c0228047089605641154017808a012c02f843900b622940a38015105e08c4041804915fa06c400b88f710e637cc0e88f7b06922142016c05b0059017e02d805f08ce030c049c19f00b609c4483401780b622dc0c088a4802b00543fc816500b6011402382f30a3a3eec7bb40158096011c00a84b900b6017c233801701261c5445940938a72148c44f401780be016c23381470096011c00a84b9031222cc44f8015009601140238d5d0456128c11a8d58802b024c7dd8165002e0054022804702961472049c05b01260bcc3fc409382ca011c022851d1eee3a1400b80150292016c04d8afd054e024c47b88b710a2028c452409b80be016c2318047008a00540a3809b02ca06cc24582ab035607bc313420180d60b3a0f7c5290a7a227a0d5c147008a011c3e2815d0f9d06361168d8e80b73c3c636805a81e700ac017405b80b62374787818c80b7005c079801500b6052402280471e1e06aa02dd26f00b60174079805f0dde011437640f3828e03cc86d823081e7436c079926f1eed03ce0f7805b002e051c0798015050a3a6c1c041ef80b6)) (q (ReplayFast.packedGroup 6 0x6447f380bf143a2ab459080e70a262b3a05fc193000902ce0c88212812f007404280050332069a042c4cd042d00de34f822a803b07bc002c005010a007406e84cd03ea00da00ec08501ea00144c1801d12be02cc08180971f5102ce07a80051306070c0e5401d810a0644182832d1e3a0072042c08501ea1a7c00289830166046c08740b38a4e021600280dd010a013a04bc46f1fce07541238097016502760c88fa91e4d00a60c88f24800b013c7f380290f5e001435e4029809e145c002802880ab049c157400581ea013c7f3800513163c3c0b0400581ee001402a812f0322248c32d820d039605a44d080bf209a027408689550672069a05fc1cb25463c740c8869f069a0cb4055d02508fa097a02ac19101ee0014491804f1fce02ac4af8055068625547a4874f0daa3ef40c140ab867a069a002c005009e3c3c0558347017d02ae002846d009e054c27980d11d020d2432d86cf12a225744ba80ab1db5034602780bf81a204dc367895c81571d4409c4005825e0d0419d80d1209a02ac787804f03221b3c4908951000a02fa07bc0f70336065c2798152833703dc02784f5030503de236804f0a2e064426e87911e6603dc0cd89231fe6257a0cdc46d009e145c26e87911e66013c0c886cf1e1e411a07bc0f7032f0d040d340f7809e145c23684dd0336196c095878d0e72064449190410af20ce44aa80f7032d066e19e818b01a106460fb804f03ca06c40e48fe7207a40b406e85270d92257c4c589a5053605a44d081830d061594333819b0cf625e44cd8629032107960f281f7a54e07ba0d8d2a7036207be11881a683d31a347b7804a83633c3c7d392a7013a072481e80dd009e094c2798fe70256261c4b5895d078e3ef43be879101a23ccc84d81b083cb4a9c04e41c9834e4a9c0e484ae81671a7c05941cf8d3e043a0e5c5271349060e7d3896e82c70ae43474111869a044204ac551012904462a8855d1c7502fe11482b302c602fc08886cf256e2ad2088c229022102fe7878f011f4e08a40d38291056608c47408341017e1194703416384520acc1828163065a3ea20b1c30504520acc08886cf060a08a4159818303960cb40b18e931331072e182822905664adc56a4183860a08a4159832d1d26060c59441c9899a3e3c134868a838711bc34f84cd037d06c63dc865a834f01ac0a3818b009d0586367898682b743441c484771cd6050400a41538026094a0a7c2c503d2069a08cc51d02fe034208ac1030a2901060bc8231095e00ac2a890d900821abc37f805181e2121402840bf888a013a02bc63700ad01ae0c38146801b06c400682a10cb21a94035822d0362003408a82a121b6195c3008f0f002e02fa08ac1b1001a19642d485b50542088c1908ec90c520454812840902f23e340ca411583620a8432c86a500d71a24100400d822a1a2c035800c822b003407880ee801b3c3c0064063841a0d12006c2a105a606c4031800d0641018e15082d30362018c764800d8bba05840064063822a0a841678063095d04560e582a1059e018c08982d30362056c0a18119039204540a7815301a1056e0e5815b0385072615082cf21b606c4813868906a621340f6801683870a8416782d3039206c48dd90270d1210244268161019a070a0adc1cb02260a8416982cf21b606c48e7833902b60b640058f5b029e1a2432d884d238a1b3419841cb85420b3c0d8871500161c5403181131a5e00ba08cc6dd0286187c08c81150dfd06d63528f9f035e03aa012c027004a46c20d8c1b1060203c47fe41b1836a06c2035c6a5054201aa0dac2a1077a06d4352806a8393081430241b583560b3a0cac7150015063e09480be82fb03bc32c416b890a014a0add1cf067207da0abc6010825054e2ab8532829f154437f413382662ba428b8ae08267147c28c8b048207144c04f80f5134e3c3c3fa89a2813b013c055809c81eb1b2402740ab9e1e04ac49f409f8d9a013a04ec6c91281004e35585cd0bfe004c7d5801d832a013a009c0130d5617fc35783271fae1a7c00e92fd013a0784005409d8d3e0d3c1a8829f05f2197c81281071e22040c304921f0b71007600986ab0bfe1abc1938fc3086a3f5c34f801d25fa0d3c055829f05f240940838bc7046e4ae200ec6ab0b9a3eac35585ff0ba61abc1938fc3086a3f5c34f80ab013e0a7c17c865f04be40942408bc70c12070c75e801d263602743df409f8d9e3ee4597809f0d9211b458c40ab899a3e3c0559025057202bc23586cf013f2cbc364814e802710d47eb869f02661aac2e686c10d5617fc00984cd013e065400984cd0326027e08c802b01e9004e13580f504d6046435585ff0ba61abc1938fc3086a1a7c0058ec71f1e0ae417f80af08d6027c5438acf1642004c556409f852a1abc29381530d9e027c1638f8f005600ea0a9c6cf0d5618347e191d70a4e33e43638836813f149c355860d1f86027c3df414f95ae2af44d280131521051634f86a1061904ce81281070db103ae7d6862901d504c60988e390a9238da098c5590a9a38ea02ec3a100b9048e0a7884a822f116c12c4057835a015a083c12904cd020e041800a81e705dc49e40d7820e0932053c081014d031e33085b10d1901e6269825080bf3e3c069405d80be03cc349404782ae011c03c8157218201741188047048a08241638dfa80f3) (ReplayFast.packedGroup 6 0x16c01780a90352000a02dc6cb0025015e351815a807729ac01d40538c020952009c1a70026014a026cfbb04c61a2a009c04d013e004a029c10100990146118804e809b004c026806b015608d402b404d815602b4026805100a60274740909b00c2016c15b90fa80af02b40c4807a809b02b4026818b00f5013605580ad0462025c351806b08ee097c02b83a92136156c0e9805301be038c02d812f02820a8c74f874d1e5e0134316838c809b016c031806b009a07ac0e881351be20dec96a4057815620b403580572136016c1088e8100c2188c23b86a30462156c12f812f00c639943a687391e5e3f9402681d1026a1094132405780d61a8c02b80ad0a4a01840558231099a056a04bc6c900ad01ae0358063012e015c35e8347013b01ec0c380aa812f1acc009406b80d6025c03d809d1df2015a035c013012e01ec740806100a601ac84d805b0f4e3f94026409785ae059404e809700ad027636480ac812f3a047d58fe50c6a02ea046c2e10349000e04b808d0006027203ec1050d9e01f207dc55101f50436314845d05e21c52082c05b0d9a291a081c2170d1a0ef40d540fb8aae157c72840f78d9a01a603486c51441027e36681a880d301a40d340998a463bfa034c6cd0105010e03484d10085013e027812b0d9a02ac04f804f0d923c3c04c40f583ae1a3205dc0bb00d503c6189800d1d6502ee4d9807b00b60184001804c816f02ec7e38322812b18ac301821506160a2c052400383a2187400140398a8600e478780b680b3016456986c50129016636686c900b102de0998b21016e2c3a074d1a5191a442c12792c68177087c05d40e782ca00d40f9873c81bf014c14e806281bb0d3c0f68352802f11740d540158d46041400a4005800a005a06dc00504c101ce002807281a300147a140cf800a06da064c005109d02fe0028308817b00142bb4075800a01d205cc0050fed02ce0028332815b001459f40ab800a268a054c005151102760028b3a813300144d34097800a2c4204ac00515a102360028af480fb0014524407b800a27b2035c005162d018e0028a8e80c3001457d405b800a293a02cc00515b1015e0028b4e80a7001455d4051800a2cb2026c0051695012e0028334808b00145094041800a287a01fc181033e089a003c4a3000d00f600285148077001404c824500fa22aa01bd025006e06ec03c4037a04a0be414f82d1098e041a013c0b91f8e0132004c0590445001e003800900c1008e002802313fe1b144fe4023800a27f43658f0f13f5006e192800c802300dc30081af07a218ac10f8173075e008c352803b0f7603ec008833d067e0684067833f067a087c352803d23760c8401380db1a5e006a01ecffb0772046402780df04d500460028601035e00ec315821f02e6117c35280fb00460c8c7e4803f01920124008865304f642c439281a3066a06ac078803c802300143dd862b0c02008c10f83230076117c7e48173035e1a9407d803f0192012400891b5050e067c0fd8335015a0b2c162804502590046002821f0c563cfc0c282390506076419a8011033e077c09081e6807f06bc35282c1000a46f419a805b02a900ee01b845f00963e4407781e8806f1804207841106160f4474d402980520a840744029800a1a94150810f24061454014924700160ab401b8005061a003c00286cd0d9229445158a93169a2bfc72f8062806f00147ca801321861b34364801d001e29445158b4915260f245a6820d0bea1eca014c00500d6045200ec0050d9a0e6200dc005005e1b3436489f080270c34002c01d0026413400e8013261a004c00e8327000a00a40c8804100363e9c4448fe7006e1be4028832e806f004c00e82a1039d00a600e92bd0025006e00e82210027004c0a98e81011a00a40028fe70d3e004c04b814d04f23a0404181530e2a122c2668039026601ea009c01d0026006c24584850d3e014c347401b8052064400d851323ad006e01b801b007600147f3840c807700a434f8fe70036053401f803b01c60bb4783403b812e001404e889480373f9c014801d0d3e1aa400d847d04fa015c01d808d0c6e086a046c0970a26119201dc03700361aa400e847d04fa015c0148fe70d3e038c01d815080af025c0028191052202aa01dc03b1fce001434f80570a8601ee2af80bc803700dc7f38029029a065400e90250d5200dc01d8fe70052007c010814d012e064403d80cb012a006c34990e90f42023497a89ee811b00147f38543011902560148fe70d3e077200dc69f0036025401d407b806e01ea046c55d031901ee00e8163204a3f9c014814d0d3e1a3c054807b21cd00de00e8037011902ae1a682ee811b3ea47498718807f00740029027027900ee0028fe700520534015801f003a1a7c00984cd0d161a3c7d3810f02d6058c61d8e93219500a604680290076007434f8153090a122c17e868e8077007404b819110260a52014c01d00260234014809703220a447da801d0d3e00fc266800b015600ea01fc01d000a409401d8037005500ee1a7803a805302fc04b808d0052001405980d11f4e11a401f40d1803a025c0c88163041502fe046801d058e1a7c05f848b0d26006c38a40bf80260072046c0bf0d9e1b1c00e800503223f9c0358083108a28845588dc31fe637042f7820f058e47640468372817f00740098097000a))) (q (q (ReplayFast.packedGroup 6 0x19cc152809b018604841a68eb9030900760028023099a00ac0048015004a033c0598003003a007c351809309ce1394090834d09121434048803506c610bc2a78898803f001401184cd003a002400a80250f9202cc001801f0192459c269812f026a009c065817b013a022c0524027802a0144880806d01f20b4200ec0050046133400180b300fa033c02880091efe028c01c8097024e038403a801d1bf5008e011884b00a20b3c15182a50012028c910402380a20b3c152866d002a0024001802505da13343e4802302be475c87c812104ad008e266866d0012000c286827902121bfa00ac0510006019c1808015016642040634015804a000c03e8037002a056c028830100123d8c0548101004604a400e821b0ce6030c06b82330db5008e1648050803b0b4412082ce802b000c01b8051060200540568754802b1354002800300ce00240128015005600740bb817902e6044200ec051060201ba00cc0050006009404e809705cd0056021805080271e7c0048003028203ec01e848908fa055c84780ae800b0094002834f000a002400980d50f1e009480380b7028d004e0028025069e004c00280510012484c2f1814d028e02dc040801480270024002841f028e03cc16d801302ba039a009c025069e0016004801306260094002831900a9001600480130632107c08580190006044c075802501ba001200cc00300120c4c006812301e23abc7c7818e802700240a38003004a008c00990071d5e3e3c05b81890039004e0a380230012000c0128013009601dc01480b68027051c004841f000600940138013063600647e380b700120094014cf891da9009e004918f0db5008e7f782a10012107c087801d828e002420f8003004a3bf405b81c1003a01ec05380eb004d007600480251dfa051c02c808f004600bc04c80f7008900260198031003a0dcc0148047000601f4004803b018a00c40c1403b806e00a40d382312406000c2ed809d01b600ea023c0370052069c11892030012000c012811f008e02740e6805e808f00c40018009003a011c02987be808f000c00481610063000c01481a70462480c0348115006100ee00e8025069a0822018c029003a000c012815b00be00ec0ed4029803a000c0188047034e08c4059818100521efa023c1a7008e08c4018801d01a20a848f082e8808f011c00e91f6808f00c40018231016606040144031803a03fc05a811d03de000c02382ff060204040be8031235e2a7a023c01d03de000c16a868d01760d2a004c01d000617942ee804700d6002407f406b808e17742f280030012007402380b306220e02023c5e70bba179400180cd0242011c11f811500bf0074012834d0701011e00185e70bba01442f2801d01fe08ec11e80d7060203a2004c277001100760d38231008e0af400e8485006602ba023c7ad003900ce0018100803b009402f80d3003a05fc0d3401d834e00cc87c8047006e017c731800b09f2007202fc0030202078201bc003022900ce0d3823110ca0b1c01b81a70462219416380030066049c7c791cb111900ce01981a6806f22f43474033806608c443282c7004a017c0bf4033808e457405e40038172009400180831d6100960d380fd006e0ce439a8231020e0c94352812b00d60be4848816b006602ec06c819d004904ae1188107006e0ce419286a50db2080c8124037820e08c401b80b2821303242a141078462409c1188109204a05140834109820208c48118207204903f694080b8812b1c5424580fa804f051c05b80b90266042401340838d9e020a02ac1470d4a34bc0878efc802701f410a809500d2058c0b4805501fa004a05bc0b70e7903ae7cf8140816f05bc0b88d3080ef0c4c18a832500fa1a940ba810b016e176c0758069014a04ac03b8ece816f08643528137024202da0c4c07d0d4a03ac0ba8162830f00f427286a3015d05760b88d2302ba331a0c1c28b0281014602881a680274b9400940038c72000a086c10d002506068a380128207040c0094017802e004a01bc037002503a60748012812b025400940dd81ba004a078c0f10025006e00d8012807f00fc00940118022004a004c00900250216042801282af055c009400d801a004a0bec17d002505d60da801282e70a0400940eb81d6004a0a2c639028905b60df80128143028400940c7818e004a0b5c1bd002502960528012819b0334009406580ca004a039c073002505a6161801282cf471400941638616004a000c001002505860ba801280ef01dc009415ba5ee004a0aac21d0025054e13f801282831d7c009413d8366004a064c0c9002504e61128012826f09b40094117822e004a09ac1810025014e029801281fb03f4009400f801e004a00cc019002500ce0198012826707b400940ef81de004a097c25d002504b697f80128137026c009412ba5d2004a084c1090025049e9088012824305b4009411f82ce004a08dc11f002504663688012822b3c3c00941059eb6004a080c4c70025037e35f8012817716c400940ad8b52004a055c64f002502a63228012813f190c009409d8c56004a04bc629002501f6301801280f71804009406b8bfa004a034c2870025018e22e801280c30a24009405b8cae004a020c6590025000e35e833f000500be03480408007000c00986cb00f9000e7f28e810d7a0cec1a080130d9e) (ReplayFast.packedGroup 5 0x4a3c71e810d05d207fc04a814b0235001e00280010006002c004800d06260c5c0a180250026463c008800f000e0f7c01e826b10f21d2494680171bed003e0008003001a009400780ad007a22fc4384011800200240a1873b002200f48aa826a8023000c04e80010d4a05840608010800f00140008003001a002c009800906260c5c0a1813f05421a940128015007a001c0b0814f022e027c3aa80908027000400481430026065200ac00100063be40058009004a09ac43c8749251a019402c4007800200240a180031df21a9418b811f0a8601ec09d813f009205240f88395235e3822002c00500020024001800d0626037a000c0070012000403f82de80030054000800708e200dc00286a300a2122c05182a3015d00560008fbb08e21a8c01b8005000600540b6800a802b001c04a8003002a014407781028003002400380d5002a014400181510112021c040801d006600048178019012e018c00b80f510ed006600c8075003a002400380d502a2022400180870066000400f8015004a40bc3e48037000a03b41a6807306cd00660048015004a001c06a81510112007400180870066000481787c9023600dc00c812c803f001c0288003091600f409e8692803b002400380d502a20204044800302ce00840018009000e03540a88089003a007c011866b004e13347ee869106b612ca013c037000a1e7c01540238006002400380d502a202240108f8f003a007c03a80370d1e080c1b340218006002400380d502a2022400e801f00ea020401b91510f06059c63c810f06cd007e03d8414803b0024010800700a2000c01e807b0059001e00181010012001c013801f2106007200fc003013a0054004807b003e06b40a9815500b6046401f401d804e001c01b8005003a008c01e9237099a0132011c1d5003b00dc002802b000e00dc00e80230dee009e0038037003a00140288009000604f48418023109606640048003007a1394266816c8047014400180b3058a0292003c037003a01440048003004a0d34003813d21063e2c36d82b9030d001e01b801d000a014400180070046071c0468105004e015c1174027806e014400e82ff0389008e01b801d004a0d3402882ff000a005400480030f9200ac0988689008202841468139251d001e004800304f2008c03d8006804700dc012834d007a3e2a003c037003a007c004805101c6054404080030112059c13c82ff004a00840f18105069a00140b2801502b2055c038858101ca06e415c87c90a861d4c6da8d511c6a001c717401f8436002200ec68f000a008c2668009002a00943e48003016601f40678051003a02fc847823f0cda)) (q (ReplayFast.packedGroup 2 0xc04280090002000c0068313000a3be40128007231e002c03080110156003c048818506020494348400f8006018400880010012050c09f80b10a86003a008c0790329003e0008009000602ac0078f7f022e00f2007d15100b9002e00280010006002c004800d06260c5c09d82a10d4a009490587c90122) (ReplayFast.packedGroup 0 0x9e07bc00080030036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28008 : (runProg 6 (evenMask 217) (s28008,get4 s28008 0) p28008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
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
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h16 h32 h64 h72 h78 h96 h106 h111 h112 h123 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u31 := (R u64 (R u32 (R u16 Z1616 16) 32) 64)
  have u30 := (R u64 (R u32 (R u16 Z1622 16) 32) 64)
  have u28 := (R u64 (R u32 (R u16 Z1625 16) 32) 64)
  have u24 := (R u64 (R u32 (R u16 Z1626 16) 32) 64)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28008 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4002 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1010 68),(R Z5108 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1962,(R Z6358 u28 28),Z1962,Z1962⟩,⟨(R u117 Z2782 117),(R (R Z7646 u24 24) u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4406,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1180,(R Z5481 u112 112),Z1180,Z1180⟩,⟨(R u106 Z2166 106),(R Z6570 u31 31),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u57 Z3012 57)⟩,⟨⟨Z526,Z4714,Z526,Z526⟩,⟨(R u124 Z1436 124),(R Z5789 u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2362,(R Z6827 u24 24),Z2362,Z2362⟩,Z3420⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z4874 u78 78),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1788,Z6050,Z1788,Z1788⟩,⟨Z2609,(R Z7133 u30 30),Z2609,Z2609⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4048 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),(R Z5177 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1984,(R Z6414 u31 31),Z1984,Z1984⟩,⟨(R u53 Z2821 53),(R (R (R Z7702 u28 28) u31 31) u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z281,Z4536,Z281,Z281⟩,⟨(R u121 Z1268 121),Z5551,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,Z6638,Z2196,Z2196⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z574 68),(R Z4764 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1498,(R Z5819 u112 112),Z1498,Z1498⟩,⟨Z2407,(R Z6878 u111 111),Z2407,Z2407⟩,Z3498⟩,⟨⟨(R u65 Z845 65),(R Z4897 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1828 4),(R Z6122 u24 24),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2673,(R Z7224 u111 111),Z2673,Z2673⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4186,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1113,(R Z5278 u112 112),Z1113,Z1113⟩,⟨(R Z2029 u111 111),(R Z6470 u24 24),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2882 u24 24),(R Z7800 u111 111),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4624 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1320,Z5657,Z1320,Z1320⟩,⟨(R Z2264 u42 42),(R Z6692 u111 111),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨Z640,(R Z4798 u78 78),Z640,Z640⟩,⟨Z1595,(R Z5849 u112 112),Z1595,Z1595⟩,⟨Z2456,(R Z6929 u111 111),Z2456,Z2456⟩,Z3574⟩,⟨⟨Z911,(R Z4995 u112 112),Z911,Z911⟩,⟨(R u68 Z1864 68),Z6182,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2728 53),(R (R Z7332 u24 24) u28 28),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4306,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1151 u24 24) u31 31),Z5388,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R (R Z2078 u72 72) u112 112),(R Z6518 u28 28),(R (R Z2078 u72 72) u112 112),(R (R Z2078 u72 72) u112 112)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z430 65),(R Z4670 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,Z5721,Z1369,Z1369⟩,⟨Z2320,(R Z6767 u24 24),Z2320,Z2320⟩,Z3355⟩,⟨⟨(R u16 Z667 16),(R Z4838 u78 78),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨(R u65 Z1703 65),(R Z5983 u24 24),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z7047,Z2507,Z2507⟩,Z3649⟩,⟨⟨Z961,(R Z5038 u112 112),Z961,Z961⟩,⟨Z1925,(R Z6250 u28 28),Z1925,Z1925⟩,⟨(R u117 Z2748 117),(R Z7508 u24 24),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4022 u78 78) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1016 68),Z5133,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1968,Z6370,Z1968,Z1968⟩,⟨(R u117 Z2786 117),(R (R (R Z7657 u24 24) u31 31) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4420,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1215,(R Z5492 u112 112),Z1215,Z1215⟩,⟨(R u106 Z2173 106),(R Z6588 u31 31),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u124 Z3098 124)⟩,⟨⟨Z540,Z4730,Z540,Z540⟩,⟨(R (R Z1470 u30 30) u31 31),Z5795,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R Z2370 u42 42),(R Z6844 u30 30),(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3427⟩,⟨⟨(R u16 Z762 16),(R Z4881 u78 78),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1802,(R Z6062 u30 30),Z1802,Z1802⟩,⟨Z2634,(R (R Z7142 u31 31) u111 111),Z2634,Z2634⟩,Z3735⟩⟩,⟨⟨⟨Z35,(R Z4094 u112 112),Z35,Z35⟩,⟨Z1076,Z5189,Z1076,Z1076⟩,⟨Z2003,Z6426,Z2003,Z2003⟩,⟨(R u117 Z2835 117),(R Z7750 u30 30),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z306,Z4548,Z306,Z306⟩,⟨(R u121 Z1276 121),Z5565,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6654,Z2207,Z2207⟩,Z3204⟩,⟨⟨(R u68 Z587 68),(R Z4773 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1535,Z5824,Z1535,Z1535⟩,⟨Z2411,Z6901,Z2411,Z2411⟩,Z3527⟩,⟨⟨Z864,(R Z4914 u112 112),Z864,Z864⟩,⟨(R u4 Z1836 4),(R Z6134 u31 31),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2697 124),(R Z7236 u24 24),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4220,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1118,(R Z5296 u112 112),Z1118,Z1118⟩,⟨Z2036,(R Z6480 u24 24),Z2036,Z2036⟩,⟨Z2897,(R Z7824 u111 111),Z2897,Z2897⟩⟩,⟨⟨Z387,(R Z4650 u112 112),Z387,Z387⟩,⟨Z1328,Z5686,Z1328,Z1328⟩,⟨(R (R Z2268 u42 42) u60 60),Z6725,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨(R Z646 u78 78),(R Z4805 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1599,Z5862,Z1599,Z1599⟩,⟨(R u64 Z2460 64),(R Z6976 u24 24),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3591⟩,⟨⟨Z916,(R Z5005 u112 112),Z916,Z916⟩,⟨(R u53 Z1885 53),Z6202,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),(R (R Z7340 u24 24) u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4328,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1158,Z5407,Z1158,Z1158⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z6538 u30 30),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,(R u121 Z2939 121)⟩,⟨⟨Z461,Z4678,Z461,Z461⟩,⟨Z1375,Z5728,Z1375,Z1375⟩,⟨(R Z2342 u111 111),Z6773,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3373⟩,⟨⟨(R u16 Z707 16),(R Z4844 u78 78),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1735,Z5998,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7059 u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3677⟩,⟨⟨Z968,Z5046,Z968,Z968⟩,⟨Z1935,(R Z6260 u31 31),Z1935,Z1935⟩,⟨(R u117 Z2752 117),(R Z7572 u24 24),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4028 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R Z5158 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1972,Z6386,Z1972,Z1972⟩,⟨(R u53 Z2807 53),(R Z7667 u24 24),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z249,Z4498,Z249,Z249⟩,⟨(R (R Z1232 u72 72) u96 96),Z5505,(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6602,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z545,(R Z4742 u78 78),Z545,Z545⟩,⟨Z1475,(R Z5800 u112 112),Z1475,Z1475⟩,⟨Z2382,(R Z6851 u31 31),Z2382,Z2382⟩,Z3458⟩,⟨⟨(R u32 (R u16 Z772 16) 32),(R (R Z4885 u78 78) u112 112),(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨Z1814,Z6078,Z1814,Z1814⟩,⟨Z2658,(R Z7167 u111 111),Z2658,Z2658⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4114,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5228 u112 112),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2013,Z6442,Z2013,Z2013⟩,⟨(R u117 Z2845 117),(R (R Z7763 u30 30) u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z327,(R Z4594 u112 112),Z327,Z327⟩,⟨Z1282,(R Z5571 u112 112),Z1282,Z1282⟩,⟨Z2224,(R Z6664 u111 111),Z2224,Z2224⟩,(R Z3208 u128 128)⟩,⟨⟨Z602,(R Z4778 u78 78),Z602,Z602⟩,⟨(R (R Z1549 u78 78) u96 96),Z5837,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2415,(R Z6908 u31 31),Z2415,Z2415⟩,Z3533⟩,⟨⟨Z887,(R Z4959 u112 112),Z887,Z887⟩,⟨(R u68 Z1851 68),Z6148,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2703 124),(R Z7253 u30 30),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4240,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1123,Z5312,Z1123,Z1123⟩,⟨Z2046,(R (R Z6494 u28 28) u30 30),Z2046,Z2046⟩,⟨(R Z2906 u128 128),(R Z7837 u111 111),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4656 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1338 u122 122),(R Z5691 u112 112),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u124 Z2278 124),(R Z6738 u30 30),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3319⟩,⟨⟨(R Z650 u78 78),(R Z4809 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1603 u96 96),Z5954,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u64 (R u16 Z2464 16) 64),(R (R Z7006 u31 31) u111 111),(R u64 (R u16 Z2464 16) 64),(R u64 (R u16 Z2464 16) 64)⟩,Z3596⟩,⟨⟨Z935,(R Z5022 u112 112),Z935,Z935⟩,⟨(R u117 Z1907 117),Z6214,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2739 117),(R Z7358 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4354,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1165,Z5417,Z1165,Z1165⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6548 u30 30),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u106 Z482 106),Z4690,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1390 u123 123),(R Z5733 u112 112),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2347 u111 111),(R Z6795 u28 28),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3382⟩,⟨⟨(R u16 Z714 16),(R Z4851 u78 78),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R u106 Z1746 106),Z6014,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2573,(R Z7086 u31 31),Z2573,Z2573⟩,Z3691⟩,⟨⟨(R u4 Z980 4),Z5056,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1948,Z6274,Z1948,Z1948⟩,⟨(R u53 Z2758 53),(R (R Z7602 u31 31) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4036 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),Z5171,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1976,(R Z6406 u28 28),Z1976,Z1976⟩,⟨(R u53 Z2817 53),(R (R Z7679 u24 24) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z275 u72 72) u78 78),Z4512,(R (R Z275 u72 72) u78 78),(R (R Z275 u72 72) u78 78)⟩,⟨(R u57 Z1239 57),Z5528,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6618 u111 111),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z555 4),(R Z4747 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1485,Z5813,Z1485,Z1485⟩,⟨Z2403,(R Z6866 u111 111),Z2403,Z2403⟩,Z3472⟩,⟨⟨(R u16 Z780 16),(R Z4890 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1818,Z6094,Z1818,Z1818⟩,⟨Z2666,Z7184,Z2666,Z2666⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4162 u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1104,Z5250,Z1104,Z1104⟩,⟨(R Z2025 u111 111),(R (R Z6458 u24 24) u31 31),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2859,(R (R Z7784 u31 31) u111 111),Z2859,Z2859⟩⟩,⟨⟨(R Z332 u72 72),Z4616,(R Z332 u72 72),(R Z332 u72 72)⟩,⟨Z1315,Z5580,Z1315,Z1315⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z6678 u111 111),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨Z619,(R Z4785 u78 78),Z619,Z619⟩,⟨Z1591,(R Z5843 u112 112),Z1591,Z1591⟩,⟨Z2419,(R Z6920 u24 24),Z2419,Z2419⟩,Z3540⟩,⟨⟨Z897,Z4977,Z897,Z897⟩,⟨(R u68 Z1859 68),(R Z6158 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2715,(R Z7275 u111 111),Z2715,Z2715⟩,Z3809⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4252,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1127,Z5339,Z1127,Z1127⟩,⟨Z2057,(R Z6508 u28 28),Z2057,Z2057⟩,(R Z2910 u128 128)⟩,⟨⟨(R u65 Z422 65),(R Z4660 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5707,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2299,(R Z6745 u111 111),Z2299,Z2299⟩,Z3341⟩,⟨⟨Z657,(R Z4820 u78 78),Z657,Z657⟩,⟨(R u1 Z1677 1),Z5974,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u64 Z2471 64),(R Z7019 u111 111),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3641⟩,⟨⟨Z944,Z5034,Z944,Z944⟩,⟨(R u117 Z1914 117),Z6226,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2743 117),(R Z7385 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4368,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1175,(R Z5447 u112 112),Z1175,Z1175⟩,⟨(R u121 Z2126 121),(R Z6556 u30 30),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2953 57)⟩,⟨⟨Z512,Z4702,Z512,Z512⟩,⟨(R u124 Z1424 124),Z5738,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2352,(R (R Z6820 u24 24) u31 31),Z2352,Z2352⟩,Z3390⟩,⟨⟨Z743,(R Z4858 u78 78),Z743,Z743⟩,⟨Z1761,Z6030,Z1761,Z1761⟩,⟨Z2582,(R Z7112 u24 24),Z2582,Z2582⟩,Z3721⟩,⟨⟨(R u68 Z1002 68),(R Z5095 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1954,(R Z6284 u111 111),Z1954,Z1954⟩,⟨(R u53 Z2762 53),(R (R Z7637 u24 24) u28 28),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z3990 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4004 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1012 68),Z5127,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1963,(R Z6362 u30 30),Z1963,Z1963⟩,⟨(R u117 Z2783 117),(R (R Z7648 u24 24) u30 30),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4414,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1181,(R Z5488 u112 112),Z1181,Z1181⟩,⟨(R u106 Z2167 106),(R Z6574 u31 31),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u57 Z3013 57)⟩,⟨⟨Z531,Z4716,Z531,Z531⟩,⟨(R Z1441 u96 96),Z5790,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2363,(R (R Z6829 u28 28) u30 30),Z2363,Z2363⟩,Z3422⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R Z4875 u78 78),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨Z1789,(R Z6054 u24 24),Z1789,Z1789⟩,⟨(R Z2611 u122 122),(R (R Z7134 u30 30) u111 111),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4080,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),Z5182,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1986,(R Z6416 u31 31),Z1986,Z1986⟩,⟨(R u53 Z2822 53),(R (R Z7736 u30 30) u31 31),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z301,Z4538,Z301,Z301⟩,⟨(R u121 Z1270 121),(R Z5552 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,(R Z6642 u111 111),Z2198,Z2198⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z580 68),(R Z4767 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1499,(R Z5821 u112 112),Z1499,Z1499⟩,⟨Z2408,(R Z6892 u31 31),Z2408,Z2408⟩,Z3500⟩,⟨⟨(R u65 Z849 65),(R Z4899 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1831 4),(R Z6126 u28 28),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2690 u60 60),(R Z7232 u24 24),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3783⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4188,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1114,(R Z5285 u112 112),Z1114,Z1114⟩,⟨Z2030,(R Z6474 u24 24),Z2030,Z2030⟩,⟨Z2891,(R Z7805 u111 111),Z2891,Z2891⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z4644,(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1322,(R Z5673 u112 112),Z1322,Z1322⟩,⟨(R (R Z2265 u42 42) u60 60),Z6694,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,(R u64 Z3267 64)⟩,⟨⟨Z641,(R Z4799 u78 78),Z641,Z641⟩,⟨Z1596,(R Z5852 u112 112),Z1596,Z1596⟩,⟨(R u64 Z2457 64),(R Z6947 u24 24),(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3575⟩,⟨⟨Z913,Z5000,Z913,Z913⟩,⟨Z1871,(R Z6185 u24 24),Z1871,Z1871⟩,⟨(R u53 Z2729 53),(R (R Z7333 u24 24) u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4308,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5399 u112 112),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R Z2079 u72 72),(R (R Z6522 u28 28) u111 111),(R Z2079 u72 72),(R Z2079 u72 72)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z431 65),(R Z4671 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1370,Z5723,Z1370,Z1370⟩,⟨Z2321,(R Z6768 u28 28),Z2321,Z2321⟩,Z3357⟩,⟨⟨(R Z677 u30 30),(R Z4841 u78 78),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1706,(R Z5986 u28 28),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7050 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3651⟩,⟨⟨Z964,(R Z5040 u112 112),Z964,Z964⟩,⟨Z1929,(R Z6254 u30 30),Z1929,Z1929⟩,⟨(R u117 Z2749 117),(R Z7527 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4023 u78 78) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z5141 u112 112),Z1023,Z1023⟩,⟨Z1969,Z6374,Z1969,Z1969⟩,⟨(R u117 Z2787 117),(R Z7661 u24 24),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z225,(R Z4486 u112 112),Z225,Z225⟩,⟨Z1221,(R Z5493 u112 112),Z1221,Z1221⟩,⟨(R u106 Z2175 106),(R (R Z6590 u31 31) u111 111),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z541,Z4732,Z541,Z541⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z5796 u112 112),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R Z2374 u42 42),(R (R Z6845 u30 30) u111 111),(R Z2374 u42 42),(R Z2374 u42 42)⟩,Z3428⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R Z4882 u78 78),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1803,(R Z6064 u30 30),Z1803,Z1803⟩,⟨Z2635,Z7159,Z2635,Z2635⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4096 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1082,Z5192,Z1082,Z1082⟩,⟨Z2004,Z6430,Z2004,Z2004⟩,⟨(R u117 Z2836 117),(R (R Z7756 u30 30) u111 111),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z321,Z4552,Z321,Z321⟩,⟨(R u121 Z1277 121),(R Z5567 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,Z6656,Z2210,Z2210⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u68 Z592 68),(R Z4775 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1544,Z5827,Z1544,Z1544⟩,⟨Z2412,(R Z6905 u24 24),Z2412,Z2412⟩,Z3528⟩,⟨⟨Z875,Z4920,Z875,Z875⟩,⟨(R u4 Z1837 4),Z6138,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2698,(R Z7244 u28 28),Z2698,Z2698⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4226 u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1119,(R Z5297 u112 112),Z1119,Z1119⟩,⟨Z2038,(R (R Z6482 u24 24) u111 111),Z2038,Z2038⟩,⟨Z2898,(R Z7827 u111 111),Z2898,Z2898⟩⟩,⟨⟨(R u1 Z389 1),(R Z4651 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1331,(R Z5687 u112 112),Z1331,Z1331⟩,⟨(R u106 Z2270 106),(R Z6728 u111 111),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u64 (R u32 Z3279 32) 64)⟩,⟨⟨(R Z647 u78 78),(R (R Z4806 u78 78) u112 112),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1600 u96 96),Z5864,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u16 Z2461 16),(R (R Z6989 u28 28) u111 111),(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3593⟩,⟨⟨Z917,Z5008,Z917,Z917⟩,⟨(R u117 Z1900 117),Z6206,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2736 53),(R Z7341 u24 24),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4336,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1160,Z5410,Z1160,Z1160⟩,⟨Z2083,(R Z6542 u30 30),Z2083,Z2083⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z462 u42 42),Z4679,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1379,Z5730,Z1379,Z1379⟩,⟨(R Z2344 u111 111),Z6775,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3375⟩,⟨⟨(R u16 Z709 16),(R Z4845 u78 78),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R Z1738 u42 42),Z6002,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7062,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3683⟩,⟨⟨Z969,Z5050,Z969,Z969⟩,⟨Z1937,Z6262,Z1937,Z1937⟩,⟨(R u53 Z2755 53),(R Z7574 u24 24),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4030 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1043 53),Z5163,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1973,(R Z6390 u111 111),Z1973,Z1973⟩,⟨(R u53 Z2808 53),(R Z7674 u24 24),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z250,Z4499,Z250,Z250⟩,⟨(R (R Z1233 u72 72) u96 96),Z5508,(R (R Z1233 u72 72) u96 96),(R (R Z1233 u72 72) u96 96)⟩,⟨(R (R u106 Z2185 106) u122 122),Z6606,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨Z546,(R Z4743 u78 78),Z546,Z546⟩,⟨Z1476,(R Z5801 u112 112),Z1476,Z1476⟩,⟨(R u106 Z2391 106),(R Z6852 u31 31),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3469⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R (R Z4887 u78 78) u112 112),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨Z1815,Z6082,Z1815,Z1815⟩,⟨(R Z2660 u123 123),(R Z7176 u24 24),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3743⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4118,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1101 u30 30),Z5231,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2016,(R (R Z6450 u24 24) u28 28),Z2016,Z2016⟩,⟨(R u117 Z2846 117),(R (R Z7773 u31 31) u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z328 u72 72),(R Z4596 u112 112),(R Z328 u72 72),(R Z328 u72 72)⟩,⟨Z1288,Z5572,Z1288,Z1288⟩,⟨(R (R Z2236 u111 111) u123 123),Z6666,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,Z3211⟩,⟨⟨Z603,(R Z4779 u78 78),Z603,Z603⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5839 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2416,Z6911,Z2416,Z2416⟩,Z3534⟩,⟨⟨Z890,Z4962,Z890,Z890⟩,⟨(R u68 Z1853 68),Z6150,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2706 124),(R (R Z7254 u30 30) u111 111),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4246,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1124,(R Z5320 u112 112),Z1124,Z1124⟩,⟨Z2052,(R (R Z6498 u28 28) u31 31),Z2052,Z2052⟩,⟨(R Z2907 u128 128),(R Z7843 u111 111),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4657 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1339 u122 122),(R Z5692 u112 112),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z6739 u31 31),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,Z3331⟩,⟨⟨(R u16 Z653 16),(R Z4811 u78 78),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R Z1604 u96 96),Z5958,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u16 Z2467 16),Z7009,(R u16 Z2467 16),(R u16 Z2467 16)⟩,Z3613⟩,⟨⟨Z938,Z5025,Z938,Z938⟩,⟨(R u117 Z1909 117),Z6218,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2740 117),(R (R Z7359 u30 30) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4356,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1169,(R Z5424 u112 112),Z1169,Z1169⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6550 u30 30),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z487 u78 78),Z4692,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1391 u123 123),(R Z5734 u112 112),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2348,(R Z6796 u30 30),Z2348,Z2348⟩,Z3384⟩,⟨⟨Z720,(R (R Z4852 u78 78) u112 112),Z720,Z720⟩,⟨(R u106 Z1749 106),Z6016,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2576,Z7103,Z2576,Z2576⟩,Z3692⟩,⟨⟨(R u4 Z986 4),(R Z5066 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1949,Z6278,Z1949,Z1949⟩,⟨(R u53 Z2759 53),(R Z7615 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4042 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1059 117),(R Z5173 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1977,(R Z6408 u28 28),Z1977,Z1977⟩,⟨(R u53 Z2818 53),(R Z7683 u24 24),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z276 u72 72) u78 78),Z4520,(R (R Z276 u72 72) u78 78),(R (R Z276 u72 72) u78 78)⟩,⟨(R u57 Z1242 57),(R Z5535 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z6622,Z2189,Z2189⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4749 u78 78),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1495,Z5816,Z1495,Z1495⟩,⟨Z2404,Z6870,Z2404,Z2404⟩,Z3475⟩,⟨⟨(R u1 Z814 1),(R Z4893 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1822 4),Z6102,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2667,(R Z7185 u111 111),Z2667,Z2667⟩,Z3763⟩⟩,⟨⟨⟨Z88,Z4174,Z88,Z88⟩,⟨Z1105,(R Z5251 u112 112),Z1105,Z1105⟩,⟨Z2026,(R (R Z6460 u24 24) u31 31),Z2026,Z2026⟩,⟨Z2871,(R (R Z7788 u31 31) u111 111),Z2871,Z2871⟩⟩,⟨⟨Z333,Z4618,Z333,Z333⟩,⟨Z1316,Z5582,Z1316,Z1316⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z6680 u111 111),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z637,(R (R Z4792 u78 78) u112 112),Z637,Z637⟩,⟨Z1592,(R Z5845 u112 112),Z1592,Z1592⟩,⟨Z2420,(R Z6923 u31 31),Z2420,Z2420⟩,Z3543⟩,⟨⟨Z901,Z4978,Z901,Z901⟩,⟨(R u68 Z1860 68),Z6162,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2722 53),(R Z7280 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4286 u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1128,Z5352,Z1128,Z1128⟩,⟨Z2059,(R Z6510 u28 28),Z2059,Z2059⟩,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z424 65),(R Z4666 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5717,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2316,(R Z6755 u31 31),Z2316,Z2316⟩,Z3351⟩,⟨⟨Z661,(R Z4821 u78 78),Z661,Z661⟩,⟨(R u65 Z1689 65),Z5978,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u16 Z2472 16),(R Z7024 u111 111),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3642⟩,⟨⟨Z948,Z5035,Z948,Z948⟩,⟨(R u117 Z1917 117),Z6238,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2744 117),(R Z7392 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4380,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1177,(R Z5457 u112 112),Z1177,Z1177⟩,⟨(R u121 Z2128 121),(R (R Z6558 u30 30) u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2955 57)⟩,⟨⟨Z514,Z4704,Z514,Z514⟩,⟨(R u124 Z1429 124),Z5748,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2356,(R Z6821 u24 24),Z2356,Z2356⟩,Z3413⟩,⟨⟨Z745,(R Z4868 u78 78),Z745,Z745⟩,⟨Z1765,Z6034,Z1765,Z1765⟩,⟨Z2585,(R Z7114 u24 24),Z2585,Z2585⟩,Z3725⟩,⟨⟨(R u68 Z1004 68),Z5098,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1957,Z6286,Z1957,Z1957⟩,⟨(R u53 Z2763 53),(R (R Z7639 u24 24) u28 28),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z3992 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4006 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),Z5129,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1965,(R Z6364 u30 30),Z1965,Z1965⟩,⟨(R u117 Z2784 117),(R (R (R Z7649 u24 24) u30 30) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4416,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1209,(R Z5489 u112 112),Z1209,Z1209⟩,⟨(R u106 Z2169 106),(R Z6578 u31 31),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u57 Z3014 57)⟩,⟨⟨Z532,Z4718,Z532,Z532⟩,⟨Z1447,Z5792,Z1447,Z1447⟩,⟨Z2364,(R Z6835 u28 28),Z2364,Z2364⟩,Z3424⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R Z4876 u78 78) u112 112),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨Z1790,(R Z6058 u28 28),Z1790,Z1790⟩,⟨Z2622,(R Z7139 u31 31),Z2622,Z2622⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4088,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),Z5185,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,Z6418,Z1995,Z1995⟩,⟨(R u117 Z2833 117),(R (R Z7737 u30 30) u31 31),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z302,Z4540,Z302,Z302⟩,⟨(R u121 Z1271 121),(R Z5559 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2199,(R Z6644 u111 111),Z2199,Z2199⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z581 68),(R Z4770 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1531,(R Z5822 u112 112),Z1531,Z1531⟩,⟨Z2409,Z6895,Z2409,Z2409⟩,Z3505⟩,⟨⟨(R u65 Z851 65),(R Z4900 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1833 4),(R Z6130 u30 30),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2692 u60 60),(R Z7234 u24 24),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4190,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1116,(R Z5293 u112 112),Z1116,Z1116⟩,⟨Z2032,(R Z6477 u24 24),Z2032,Z2032⟩,⟨Z2892,(R Z7812 u111 111),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z347 4),Z4646,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1325,(R Z5680 u112 112),Z1325,Z1325⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6702 u111 111),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨Z644,(R Z4802 u78 78),Z644,Z644⟩,⟨Z1597,Z5856,Z1597,Z1597⟩,⟨(R u16 Z2458 16),Z6966,(R u16 Z2458 16),(R u16 Z2458 16)⟩,Z3577⟩,⟨⟨Z914,Z5003,Z914,Z914⟩,⟨(R u53 Z1874 53),(R Z6194 u30 30),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2731 53),(R Z7337 u24 24),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4310,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1155 u31 31),(R Z5401 u112 112),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R (R Z2080 u72 72) u112 112),(R Z6526 u28 28),(R (R Z2080 u72 72) u112 112),(R (R Z2080 u72 72) u112 112)⟩,(R u57 Z2928 57)⟩,⟨⟨Z436,(R Z4672 u112 112),Z436,Z436⟩,⟨Z1372,Z5724,Z1372,Z1372⟩,⟨Z2328,(R Z6769 u30 30),Z2328,Z2328⟩,Z3359⟩,⟨⟨Z705,(R (R Z4842 u78 78) u112 112),Z705,Z705⟩,⟨Z1712,(R Z5990 u30 30),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7056 u24 24),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3671⟩,⟨⟨Z966,(R Z5041 u112 112),Z966,Z966⟩,⟨Z1931,(R Z6256 u30 30),Z1931,Z1931⟩,⟨(R u117 Z2750 117),(R (R Z7536 u31 31) u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4024 u78 78) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),Z5146,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1970,Z6378,Z1970,Z1970⟩,⟨(R u117 Z2788 117),(R Z7663 u24 24),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z228,(R Z4488 u112 112),Z228,Z228⟩,⟨(R (R Z1229 u72 72) u96 96),Z5501,(R (R Z1229 u72 72) u96 96),(R (R Z1229 u72 72) u96 96)⟩,⟨(R u106 Z2177 106),(R (R Z6592 u31 31) u111 111),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z543,(R Z4739 u78 78),Z543,Z543⟩,⟨(R Z1472 u30 30),(R Z5797 u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u106 Z2379 106),(R Z6849 u31 31),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3430⟩,⟨⟨(R u32 (R u16 Z770 16) 32),(R (R Z4883 u78 78) u112 112),(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨Z1805,Z6070,Z1805,Z1805⟩,⟨Z2639,(R Z7160 u111 111),Z2639,Z2639⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4106,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1097 u24 24) u30 30),Z5207,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2007,Z6434,Z2007,Z2007⟩,⟨(R u117 Z2843 117),(R Z7759 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z322,Z4590,Z322,Z322⟩,⟨(R u121 Z1279 121),(R Z5568 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2215,Z6658,Z2215,Z2215⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z595 u80 80),(R Z4776 u78 78),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5833,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2413,(R Z6906 u28 28),Z2413,Z2413⟩,Z3530⟩,⟨⟨Z882,(R Z4930 u112 112),Z882,Z882⟩,⟨(R u4 Z1838 4),Z6142,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2700 124),(R (R Z7245 u28 28) u111 111),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4228 u112 112),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1121,Z5302,Z1121,Z1121⟩,⟨Z2040,(R (R Z6484 u24 24) u111 111),Z2040,Z2040⟩,⟨Z2901,Z7833,Z2901,Z2901⟩⟩,⟨⟨(R u1 Z392 1),(R Z4652 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1336 u122 122),(R Z5688 u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6732,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨(R Z648 u78 78),(R Z4807 u78 78),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R Z1601 u96 96),Z5868,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u64 Z2462 64),(R Z6997 u30 30),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3594⟩,⟨⟨Z926,Z5011,Z926,Z926⟩,⟨(R u117 Z1903 117),Z6210,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2737 117),(R Z7349 u28 28),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3866⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u72 72),(R Z4342 u112 112),(R (R u68 Z174 68) u72 72),(R (R u68 Z174 68) u72 72)⟩,⟨Z1161,Z5411,Z1161,Z1161⟩,⟨(R u57 Z2095 57),(R Z6544 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u106 Z470 106),Z4686,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1384,Z5731,Z1384,Z1384⟩,⟨(R Z2345 u111 111),(R Z6776 u111 111),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3376⟩,⟨⟨(R u16 Z710 16),(R Z4847 u78 78),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u106 Z1743 106),Z6006,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7064,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3684⟩,⟨⟨Z970,Z5052,Z970,Z970⟩,⟨Z1939,Z6266,Z1939,Z1939⟩,⟨(R u53 Z2756 53),(R Z7576 u24 24),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4032 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1053 117),Z5164,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1974,Z6394,Z1974,Z1974⟩,⟨(R u53 Z2809 53),(R (R Z7675 u24 24) u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z251,Z4506,Z251,Z251⟩,⟨(R (R Z1234 u72 72) u96 96),Z5521,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6610,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3105⟩,⟨⟨(R u4 Z548 4),(R (R Z4744 u78 78) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1479,Z5806,Z1479,Z1479⟩,⟨(R (R Z2398 u78 78) u112 112),(R (R Z6853 u31 31) u111 111),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3470⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R (R Z4888 u78 78) u112 112),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z1816,Z6086,Z1816,Z1816⟩,⟨(R Z2661 u123 123),(R Z7179 u31 31),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3749⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4120,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1102 u24 24) u30 30),Z5234,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2022,(R (R Z6453 u24 24) u30 30),Z2022,Z2022⟩,⟨(R u117 Z2847 117),(R (R Z7779 u31 31) u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z329 u72 72),Z4604,(R Z329 u72 72),(R Z329 u72 72)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5573,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2238 u111 111) u123 123),Z6673,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,(R u64 Z3219 64)⟩,⟨⟨Z609,(R Z4780 u78 78),Z609,Z609⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5841 u112 112),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2417,Z6913,Z2417,Z2417⟩,Z3538⟩,⟨⟨Z892,(R Z4972 u112 112),Z892,Z892⟩,⟨(R u68 Z1854 68),Z6154,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2709 124),(R (R Z7262 u31 31) u111 111),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4248,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1125,Z5325,Z1125,Z1125⟩,⟨Z2055,(R Z6502 u28 28),Z2055,Z2055⟩,⟨Z2908,(R Z7849 u111 111),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z418 65),(R Z4658 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1340 u122 122),Z5694,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6742,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,Z3337⟩,⟨⟨(R u16 Z654 16),(R Z4812 u78 78),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u1 Z1663 1),Z5962,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u16 Z2469 16),Z7010,(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3620⟩,⟨⟨Z940,Z5028,Z940,Z940⟩,⟨(R u117 Z1911 117),(R Z6222 u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2741 117),(R Z7366 u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4362,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1172,Z5430,Z1172,Z1172⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6552 u30 30),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z493,Z4694,Z493,Z493⟩,⟨(R Z1393 u123 123),(R Z5736 u112 112),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2350,(R Z6797 u31 31),Z2350,Z2350⟩,Z3385⟩,⟨⟨Z723,(R Z4855 u78 78),Z723,Z723⟩,⟨(R u106 Z1752 106),(R Z6018 u111 111),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2580,(R (R Z7108 u24 24) u30 30),Z2580,Z2580⟩,Z3696⟩,⟨⟨(R (R Z992 u24 24) u28 28),Z5072,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z1951,Z6280,Z1951,Z1951⟩,⟨(R u53 Z2760 53),(R (R (R Z7633 u24 24) u28 28) u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4044 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),(R Z5174 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1981,(R Z6410 u30 30),Z1981,Z1981⟩,⟨(R u53 Z2819 53),(R (R Z7691 u28 28) u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z277 u72 72),(R Z4526 u112 112),(R Z277 u72 72),(R Z277 u72 72)⟩,⟨(R u57 Z1248 57),Z5538,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2191,Z6630,Z2191,Z2191⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z561 4),(R Z4750 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1496,(R Z5817 u112 112),Z1496,Z1496⟩,⟨Z2405,(R Z6871 u111 111),Z2405,Z2405⟩,Z3489⟩,⟨⟨(R u65 Z840 65),(R Z4894 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1825 4),Z6106,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2669,Z7186,Z2669,Z2669⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4175,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1108,(R Z5261 u112 112),Z1108,Z1108⟩,⟨(R Z2027 u111 111),(R Z6462 u24 24),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u64 Z2873 64),(R (R Z7794 u31 31) u111 111),(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4620,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1317,Z5583,Z1317,Z1317⟩,⟨Z2242,Z6682,Z2242,Z2242⟩,(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨Z638,(R Z4793 u78 78),Z638,Z638⟩,⟨Z1593,(R Z5846 u112 112),Z1593,Z1593⟩,⟨Z2421,Z6926,Z2421,Z2421⟩,Z3566⟩,⟨⟨Z905,Z4991,Z905,Z905⟩,⟨(R u68 Z1862 68),Z6170,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2724 53),(R Z7287 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4290,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1129,(R Z5356 u112 112),Z1129,Z1129⟩,⟨Z2062,(R Z6512 u28 28),Z2062,Z2062⟩,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z427 65),(R Z4668 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1367 u31 31),(R Z5718 u112 112),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2318,Z6758,Z2318,Z2318⟩,Z3352⟩,⟨⟨(R u16 Z663 16),(R Z4822 u78 78),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u65 Z1698 65),(R Z5981 u24 24),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 (R u16 Z2473 16) 64),(R Z7028 u111 111),(R u64 (R u16 Z2473 16) 64),(R u64 (R u16 Z2473 16) 64)⟩,Z3644⟩,⟨⟨Z954,(R Z5036 u112 112),Z954,Z954⟩,⟨Z1919,Z6242,Z1919,Z1919⟩,⟨(R u117 Z2745 117),(R Z7395 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4394 u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1178,Z5462,Z1178,Z1178⟩,⟨(R u106 Z2163 106),(R Z6562 u30 30),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u57 Z3010 57)⟩,⟨⟨Z515,Z4706,Z515,Z515⟩,⟨(R u124 Z1430 124),Z5749,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2357,(R Z6823 u24 24),Z2357,Z2357⟩,Z3415⟩,⟨⟨Z748,(R (R Z4869 u78 78) u112 112),Z748,Z748⟩,⟨Z1782,Z6038,Z1782,Z1782⟩,⟨(R Z2607 u122 122),(R (R Z7118 u28 28) u30 30),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3726⟩,⟨⟨(R u68 Z1006 68),Z5100,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1959,Z6350,Z1959,Z1959⟩,⟨(R u117 Z2780 117),(R (R (R Z7640 u24 24) u28 28) u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R Z3994 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4016 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),(R Z5131 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1966,(R Z6366 u31 31),Z1966,Z1966⟩,⟨(R u117 Z2785 117),(R (R Z7654 u24 24) u31 31),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4418,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1212,(R Z5490 u112 112),Z1212,Z1212⟩,⟨(R u106 Z2171 106),(R Z6582 u31 31),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u57 Z3015 57)⟩,⟨⟨Z538,Z4720,Z538,Z538⟩,⟨(R (R Z1469 u30 30) u31 31),Z5794,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2368,(R (R Z6839 u30 30) u31 31),Z2368,Z2368⟩,Z3425⟩,⟨⟨(R u32 (R u16 Z761 16) 32),(R Z4879 u78 78),(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨Z1796,(R Z6060 u28 28),Z1796,Z1796⟩,⟨Z2623,(R Z7141 u31 31),Z2623,Z2623⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4093 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,Z5186,Z1070,Z1070⟩,⟨Z1998,Z6422,Z1998,Z1998⟩,⟨(R u117 Z2834 117),(R (R (R Z7738 u30 30) u31 31) u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z303,Z4546,Z303,Z303⟩,⟨(R u121 Z1274 121),Z5564,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2204,Z6646,Z2204,Z2204⟩,(R Z3183 u30 30)⟩,⟨⟨(R u68 Z586 68),(R Z4772 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1533,Z5823,Z1533,Z1533⟩,⟨Z2410,(R Z6898 u111 111),Z2410,Z2410⟩,Z3514⟩,⟨⟨Z859,(R Z4903 u78 78),Z859,Z859⟩,⟨(R u4 Z1834 4),(R Z6132 u30 30),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2694 124),(R (R Z7235 u24 24) u111 111),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4212,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1117,(R Z5294 u112 112),Z1117,Z1117⟩,⟨Z2033,(R Z6478 u24 24),Z2033,Z2033⟩,⟨Z2895,(R Z7820 u111 111),Z2895,Z2895⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z4648,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1326,Z5685,Z1326,Z1326⟩,⟨(R Z2267 u60 60),(R Z6722 u31 31),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u64 (R u32 Z3273 32) 64)⟩,⟨⟨Z645,(R Z4804 u78 78),Z645,Z645⟩,⟨Z1598,Z5859,Z1598,Z1598⟩,⟨Z2459,(R (R Z6973 u24 24) u31 31),Z2459,Z2459⟩,Z3589⟩,⟨⟨Z915,Z5004,Z915,Z915⟩,⟨(R u53 Z1879 53),(R Z6196 u30 30),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2732 53),(R Z7339 u24 24),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4312,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1156,(R Z5402 u112 112),Z1156,Z1156⟩,⟨(R (R Z2081 u72 72) u112 112),(R (R Z6536 u30 30) u31 31),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,(R u57 Z2929 57)⟩,⟨⟨Z440,Z4676,Z440,Z440⟩,⟨Z1373,(R Z5725 u112 112),Z1373,Z1373⟩,⟨Z2330,(R Z6770 u31 31),Z2330,Z2330⟩,Z3372⟩,⟨⟨(R u16 Z706 16),(R Z4843 u78 78),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R Z1734 u42 42),(R Z5994 u31 31),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7058 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3675⟩,⟨⟨Z967,Z5042,Z967,Z967⟩,⟨Z1933,(R Z6258 u31 31),Z1933,Z1933⟩,⟨(R u117 Z2751 117),(R Z7561 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4026 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),Z5157,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1971,Z6382,Z1971,Z1971⟩,⟨(R u117 Z2789 117),(R Z7665 u24 24),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z248,Z4491,Z248,Z248⟩,⟨(R Z1231 u72 72),Z5504,(R Z1231 u72 72),(R Z1231 u72 72)⟩,⟨(R u106 Z2180 106),(R Z6594 u31 31),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z544,(R Z4740 u78 78),Z544,Z544⟩,⟨Z1474,(R Z5798 u112 112),Z1474,Z1474⟩,⟨(R u106 Z2380 106),(R Z6850 u31 31),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3456⟩,⟨⟨(R u16 Z771 16),(R (R Z4884 u78 78) u112 112),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1813,Z6074,Z1813,Z1813⟩,⟨Z2649,(R Z7164 u111 111),Z2649,Z2649⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4108,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5215 u112 112),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2010,(R Z6438 u111 111),Z2010,Z2010⟩,⟨(R u117 Z2844 117),(R (R Z7760 u30 30) u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z323,Z4592,Z323,Z323⟩,⟨(R u121 Z1280 121),(R Z5570 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,(R Z6662 u111 111),Z2219,Z2219⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z599,(R (R Z4777 u78 78) u112 112),Z599,Z599⟩,⟨(R Z1548 u96 96),Z5834,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2414,(R Z6907 u30 30),Z2414,Z2414⟩,Z3531⟩,⟨⟨Z885,(R Z4945 u112 112),Z885,Z885⟩,⟨(R u68 Z1848 68),Z6146,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2701 124),(R Z7251 u30 30),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4238,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1122,Z5308,Z1122,Z1122⟩,⟨Z2044,(R Z6486 u24 24),Z2044,Z2044⟩,⟨Z2904,(R Z7834 u111 111),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z396 1),(R Z4654 u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1337 u122 122),(R Z5689 u112 112),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u124 Z2276 124),(R Z6736 u24 24),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u64 (R u32 Z3284 32) 64)⟩,⟨⟨(R Z649 u78 78),(R Z4808 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1602 u96 96),Z5871,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u16 Z2463 16),(R (R Z6998 u30 30) u111 111),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3595⟩,⟨⟨Z930,Z5021,Z930,Z930⟩,⟨(R u117 Z1905 117),Z6212,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2738 117),(R (R Z7353 u30 30) u31 31),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3868⟩⟩,⟨⟨⟨Z175,(R Z4344 u112 112),Z175,Z175⟩,⟨Z1163,Z5414,Z1163,Z1163⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6546 u30 30),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u106 Z476 106),Z4688,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1389 u123 123),(R Z5732 u112 112),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2346,(R Z6794 u24 24),Z2346,Z2346⟩,Z3380⟩,⟨⟨(R u16 Z712 16),(R Z4848 u78 78),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1744,Z6010,Z1744,Z1744⟩,⟨Z2560,(R Z7065 u111 111),Z2560,Z2560⟩,Z3690⟩,⟨⟨(R u4 Z973 4),Z5053,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1942,Z6270,Z1942,Z1942⟩,⟨(R u53 Z2757 53),(R Z7593 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4035 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1056 117),(R Z5165 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1975,(R Z6402 u24 24),Z1975,Z1975⟩,⟨(R u53 Z2810 53),(R Z7676 u24 24),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z254,Z4510,Z254,Z254⟩,⟨Z1235,(R Z5525 u112 112),Z1235,Z1235⟩,⟨(R (R u106 Z2187 106) u122 122),Z6614,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4746 u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1481,Z5812,Z1481,Z1481⟩,⟨Z2402,(R Z6860 u111 111),Z2402,Z2402⟩,Z3471⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R Z4889 u78 78),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨Z1817,(R Z6090 u111 111),Z1817,Z1817⟩,⟨(R Z2665 u123 123),Z7182,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4122,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1103,Z5247,Z1103,Z1103⟩,⟨(R Z2024 u111 111),(R (R Z6454 u24 24) u30 30),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2848 117),(R Z7782 u31 31),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z330 u72 72),Z4608,(R Z330 u72 72),(R Z330 u72 72)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5577,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2239 u123 123),Z6674,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R Z3237 u31 31)⟩,⟨⟨Z615,(R Z4783 u78 78),Z615,Z615⟩,⟨Z1590,(R Z5842 u112 112),Z1590,Z1590⟩,⟨Z2418,(R Z6914 u111 111),Z2418,Z2418⟩,Z3539⟩,⟨⟨Z895,Z4975,Z895,Z895⟩,⟨(R u68 Z1857 68),Z6156,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2710 124),(R Z7269 u111 111),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4250,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1126,Z5326,Z1126,Z1126⟩,⟨Z2056,(R Z6506 u28 28),Z2056,Z2056⟩,(R Z2909 u128 128)⟩,⟨⟨(R u65 Z421 65),(R Z4659 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5704,Z1341,Z1341⟩,⟨Z2295,Z6744,Z2295,Z2295⟩,Z3339⟩,⟨⟨(R u16 Z656 16),(R (R Z4819 u78 78) u112 112),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨(R u1 Z1674 1),Z5966,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u64 (R u16 Z2470 16) 64),(R Z7013 u111 111),(R u64 (R u16 Z2470 16) 64),(R u64 (R u16 Z2470 16) 64)⟩,Z3639⟩,⟨⟨Z941,(R Z5029 u112 112),Z941,Z941⟩,⟨(R u117 Z1913 117),(R Z6224 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2742 117),(R (R Z7367 u31 31) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z188 1),Z4364,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1173,Z5443,Z1173,Z1173⟩,⟨(R u121 Z2121 121),(R Z6554 u30 30),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2951 57)⟩,⟨⟨Z503,Z4696,Z503,Z503⟩,⟨Z1422,(R Z5737 u112 112),Z1422,Z1422⟩,⟨Z2351,(R (R Z6819 u24 24) u30 30),Z2351,Z2351⟩,Z3386⟩,⟨⟨Z742,(R Z4857 u78 78),Z742,Z742⟩,⟨(R u106 Z1755 106),Z6022,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2581,(R (R Z7109 u24 24) u31 31),Z2581,Z2581⟩,Z3719⟩,⟨⟨(R u68 Z999 68),Z5090,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1952,(R Z6282 u111 111),Z1952,Z1952⟩,⟨(R u53 Z2761 53),(R (R (R Z7634 u24 24) u28 28) u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4046 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),(R Z5176 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1982,(R Z6412 u30 30),Z1982,Z1982⟩,⟨(R u53 Z2820 53),(R (R Z7693 u28 28) u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z280 u72 72) u78 78),(R Z4528 u112 112),(R (R Z280 u72 72) u78 78),(R (R Z280 u72 72) u78 78)⟩,⟨(R u121 Z1265 121),Z5540,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2194,Z6634,Z2194,Z2194⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z4761 u78 78) u112 112),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1497,(R Z5818 u112 112),Z1497,Z1497⟩,⟨Z2406,(R Z6875 u111 111),Z2406,Z2406⟩,Z3495⟩,⟨⟨(R u65 Z843 65),(R Z4896 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1827 4),Z6118,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2670,(R Z7212 u111 111),Z2670,Z2670⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4182,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1110,Z5263,Z1110,Z1110⟩,⟨(R Z2028 u111 111),(R Z6466 u24 24),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u64 Z2876 64),Z7797,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4622 u112 112),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1319,(R Z5656 u112 112),Z1319,Z1319⟩,⟨(R (R Z2263 u42 42) u60 60),(R Z6690 u111 111),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z639,(R Z4795 u78 78),Z639,Z639⟩,⟨Z1594,(R Z5848 u112 112),Z1594,Z1594⟩,⟨Z2423,Z6928,Z2423,Z2423⟩,Z3568⟩,⟨⟨Z908,Z4994,Z908,Z908⟩,⟨(R u68 Z1863 68),Z6178,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2725 53),(R Z7290 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4298,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1141,(R Z5366 u112 112),Z1141,Z1141⟩,⟨Z2068,(R Z6514 u28 28),Z2068,Z2068⟩,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z428 65),(R Z4669 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1368,Z5719,Z1368,Z1368⟩,⟨Z2319,(R Z6761 u111 111),Z2319,Z2319⟩,Z3353⟩,⟨⟨(R u16 Z665 16),(R Z4825 u78 78),(R u16 Z665 16),(R u16 Z665 16)⟩,⟨(R u65 Z1700 65),(R Z5982 u24 24),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 (R u16 Z2474 16) 64),(R Z7031 u111 111),(R u64 (R u16 Z2474 16) 64),(R u64 (R u16 Z2474 16) 64)⟩,Z3647⟩,⟨⟨Z956,(R Z5037 u112 112),Z956,Z956⟩,⟨Z1924,(R Z6246 u24 24),Z1924,Z1924⟩,⟨(R u117 Z2747 117),(R (R Z7502 u24 24) u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4396 u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1179,(R Z5474 u112 112),Z1179,Z1179⟩,⟨(R u106 Z2164 106),(R Z6564 u30 30),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 Z3011 57)⟩,⟨⟨Z517,Z4708,Z517,Z517⟩,⟨(R u124 Z1435 124),Z5752,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2358,(R Z6825 u24 24),Z2358,Z2358⟩,Z3417⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R Z4872 u78 78),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨Z1787,Z6046,Z1787,Z1787⟩,⟨(R Z2608 u122 122),(R (R Z7128 u30 30) u31 31),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3727⟩,⟨⟨(R u68 Z1008 68),Z5101,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1961,(R Z6354 u24 24),Z1961,Z1961⟩,⟨(R u117 Z2781 117),(R (R Z7644 u24 24) u30 30),(R u117 Z2781 117),(R u117 Z2781 117)⟩,(R Z3996 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28008 ok28008)
