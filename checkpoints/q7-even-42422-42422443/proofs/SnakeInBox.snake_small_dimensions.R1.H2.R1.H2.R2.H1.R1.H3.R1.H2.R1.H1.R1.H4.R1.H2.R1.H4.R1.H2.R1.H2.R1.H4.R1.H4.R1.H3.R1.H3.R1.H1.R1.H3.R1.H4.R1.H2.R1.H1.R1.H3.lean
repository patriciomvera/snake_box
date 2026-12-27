import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s18128 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13825343566) (lf 90117) (lf 90117)) (lf 59926672416781) (lf 1777813) (lf 3260743)) (node (node (lf 2885787659) (lf 8322416740) (lf 2885787659) (lf 2885787659)) (lf 12819161239) (lf 6510321753) (lf 3441023)) (node (node (lf 10256777031044749778950) (lf 114359276273686) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 35738222010417) (lf 8523735119) (lf 8926003252)) (node (node (lf 6510092305) (lf 122060286967896) (lf 6510092305) (lf 6510092305)) (lf 121509793849485) (lf 3326221) (lf 10603986974))) (node (node (node (lf 1335435) (lf 15435874404) (lf 1335435) (lf 1335435)) (lf 8707709974640019669132) (lf 1777753) (lf 3227993)) (node (node (lf 774698310208405636) (lf 972891875365814352) (lf 774698310208405636) (lf 774698310208405636)) (lf 94905178124558541550665754) (lf 127558852591782) (lf 1089632)) (node (node (lf 10268893333) (lf 114360215797796) (lf 10268893333) (lf 10268893333)) (lf 98531217785703672605851654) (lf 811091) (lf 8926396480)) (node (lf 774711505958748292) (lf 52232238784583) (lf 3293463) (lf 11677466670))) (node (node (node (lf 319495) (lf 918821191845249054) (lf 319495) (lf 319495)) (lf 131403519221903) (lf 14765605018) (lf 3359083)) (node (node (lf 1187857) (lf 81373390077966) (lf 1187857) (lf 1187857)) (lf 35738221977645) (lf 893003) (lf 86870344597534)) (node (node (lf 2080595991) (lf 114361021104176) (lf 2080595991) (lf 2080595991)) (lf 7047028805) (lf 1711436586065690716) (lf 113258624057422)) (node (lf 3288670247) (lf 122609573945487) (lf 3227943) (lf 819252))) (node (node (node (lf 1384583) (lf 102262903668794) (lf 1384583) (lf 1384583)) (lf 91880723694654925561987088) (lf 69825364353055) (lf 3424633)) (node (node (lf 1543675923) (lf 120955809267726) (lf 1543675923) (lf 1543675923)) (lf 69823216705583) (lf 8389533805) (lf 927836090164428844)) (node (node (lf 105014032031895) (lf 122058407919676) (lf 105014032031895) (lf 105014032031895)) (lf 13893198019) (lf 140203706269886) (lf 8926462052)) (node (lf 15637815465) (lf 62128917192781) (lf 3391803) (lf 14362001472)))) (node (node (node (node (lf 548871) (lf 14362083414) (lf 548871) (lf 548871)) (lf 103915728511147) (lf 120960776175764) (lf 3490125)) (node (node (lf 10403029131) (lf 8322482288) (lf 10403029131) (lf 10403029131)) (lf 104465954029718) (lf 827491) (lf 11543830572)) (node (node (lf 14429708439) (lf 101165404979226) (lf 14429708439) (lf 14429708439)) (lf 11806208975238779568176) (lf 16040911055) (lf 8926396468)) (node (lf 1297089473536049168) (lf 121510062301325) (lf 3260687) (lf 10604183582))) (node (node (node (lf 1597603) (lf 15436021862) (lf 1597603) (lf 1597603)) (lf 34637904994347) (lf 66526963769417) (lf 3318163)) (node (node (lf 918828891648401540) (lf 7674584201973245181964) (lf 918828891648401540) (lf 918828891648401540)) (lf 105015911211163) (lf 66527500755045) (lf 15436144742)) (node (node (lf 14563877013) (lf 8560118003799113007142) (lf 14563877013) (lf 14563877013)) (lf 127008023109831) (lf 8121147495) (lf 927853682350473292)) (node (lf 10846892702916925472774) (lf 43435743043599) (lf 3244315) (lf 11677728814))) (node (node (node (lf 1368199) (lf 1035914783767707678) (lf 1368199) (lf 1368199)) (lf 131404458745999) (lf 1567320846489067596) (lf 3285391)) (node (node (lf 139277) (lf 90169483231246) (lf 139277) (lf 139277)) (lf 12685099180) (lf 811051) (lf 963857190602063902)) (node (node (lf 2080563215) (lf 127555160834096) (lf 2080563215) (lf 2080563215)) (lf 13490512069) (lf 14020088513050138345532) (lf 117656670437462)) (node (lf 7046766629) (lf 131405532684431) (lf 3522861) (lf 1015860))) (node (node (node (lf 1384581) (lf 8322285632) (lf 1384581) (lf 1384581)) (lf 97318457409704) (lf 17114587343) (lf 3187075)) (node (node (lf 10403094675) (lf 96766955749396) (lf 10403094675) (lf 10403094675)) (lf 12819325087) (lf 7315693645) (lf 94566926483500)) (node (node (lf 122608365592731) (lf 122058542137406) (lf 122608365592731) (lf 122608365592731)) (lf 1663115) (lf 3547567) (lf 8926494832)) (node (lf 3959808043) (lf 101553901350691461164236816) (lf 3473729) (lf 917568)))) (node (node (node (node (lf 548899) (lf 14362312790) (lf 548899) (lf 548899)) (lf 103915728511117) (lf 52232641372183) (lf 3457359)) (node (node (lf 11476787339) (lf 936838890701586468) (lf 11476787339) (lf 11476787339)) (lf 66524816023605) (lf 1892455) (lf 1089600)) (node (node (lf 3825410071) (lf 122056126218266) (lf 3825410071) (lf 3825410071)) (lf 11953832472922519257092) (lf 16040714415) (lf 918836587491065914)) (node (lf 2617548835) (lf 8117504253868195217548) (lf 3227925) (lf 102266124582956))) (node (node (node (lf 303109) (lf 1015920) (lf 303109) (lf 303109)) (lf 34637770743823) (lf 14564384969) (lf 3490145)) (node (node (lf 81605370651179753903570950) (lf 101164465455116) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 104466155389082) (lf 15638249672) (lf 983047)) (node (node (lf 1270031589404983306) (lf 122056931524646) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 8486466157489772093574) (lf 7986798679) (lf 1035940073407561804)) (node (lf 11745435815) (lf 100949364644900102929465414) (lf 3244321) (lf 11677958190))) (node (node (node (lf 335889) (lf 9371873826633658515502) (lf 335889) (lf 335889)) (lf 8781505959783715651726) (lf 69825498701911) (lf 3457393)) (node (node (lf 663569) (lf 96766553096206) (lf 663569) (lf 663569)) (lf 1564735) (lf 1941707) (lf 1035914784640122910)) (node (node (lf 6375596047) (lf 122058139484216) (lf 6375596047) (lf 6375596047)) (lf 14027399365) (lf 14093884496544902529086) (lf 8926298208)) (node (lf 11342766245) (lf 8781650092566125265038) (lf 3211569) (lf 117660227125306))) (node (node (node (lf 1646737) (lf 8053882944) (lf 1646737) (lf 1646737)) (lf 3959857203) (lf 122609976598687) (lf 3416479)) (node (node (lf 10182836929063844724740) (lf 114359142055956) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 140200551866527) (lf 7315497005) (lf 927837189676056622)) (node (node (lf 122608365592719) (lf 114362497499206) (lf 122608365592719) (lf 122608365592719)) (lf 44535388872717) (lf 3227913) (lf 94568603549726)) (node (lf 12550791339) (lf 114912791199888) (lf 3195205) (lf 113263388508236)))) (node (node (node (node (lf 1597573) (lf 917600) (lf 1597573) (lf 1597573)) (lf 6936768500368374268044) (lf 122609976533143) (lf 3260753)) (node (node (lf 9887652990688889487364) (lf 936849884207251512) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 11511308769138242289688) (lf 108203214782563297027211302) (lf 13825064967)) (node (node (lf 5972893717) (lf 96768029491236) (lf 5972893717) (lf 5972893717)) (lf 1630279) (lf 13577312605488510992432) (lf 113258623778880)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 3162391) (lf 11543642156))) (node (node (node (lf 1351813) (lf 17046683772) (lf 1351813) (lf 1351813)) (lf 91277957943849737030778894) (lf 14966939803) (lf 3359079)) (node (node (lf 7600770206283894702214) (lf 118756651761676) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 68723839311931) (lf 128108541313192) (lf 17046741118)) (node (node (lf 12550627475) (lf 103365904662576) (lf 12550627475) (lf 12550627475)) (lf 5973286983) (lf 1693419988264353848) (lf 963883578881130574)) (node (lf 15503581351) (lf 114912858300559) (lf 3227941) (lf 13690830900))) (node (node (node (lf 598057) (lf 126450683117620) (lf 598057) (lf 598057)) (lf 35737416622125) (lf 69825498701855) (lf 3424627)) (node (node (lf 11879456909) (lf 107761669537806) (lf 11879456909) (lf 11879456909)) (lf 35738356146207) (lf 1663147) (lf 1144001175697211422)) (node (node (lf 34636696870927) (lf 108864268189756) (lf 34636696870927) (lf 34636696870927)) (lf 15638143177) (lf 140203773386943) (lf 8926494816)) (node (lf 11879653541) (lf 62127843434573) (lf 3227961) (lf 12483264570))) (node (node (node (lf 7379454317793767374980) (lf 927853681478058060) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 33538661720085) (lf 6510338141) (lf 3539325)) (node (node (lf 1237015) (lf 96767089967126) (lf 1237015) (lf 1237015)) (lf 140200551768223) (lf 7584211023) (lf 95666438012974)) (node (node (lf 999903581552427150) (lf 120960238452816) (lf 999903581552427150) (lf 999903581552427150)) (lf 100344827939109294114947084) (lf 3178765) (lf 10603724830)) (node (lf 33538124898317) (lf 1810649) (lf 3342661) (lf 117661569302606))))) (node (node (node (node (node (lf 155653) (lf 13825409102) (lf 155653) (lf 155653)) (lf 33538124849165) (lf 14832672917) (lf 3342663)) (node (node (lf 5033271307) (lf 8322482276) (lf 5033271307) (lf 5033271307)) (lf 12752191654) (lf 6510321745) (lf 3473791)) (node (node (lf 118208171548823) (lf 122055857782806) (lf 118208171548823) (lf 118208171548823)) (lf 4362575929) (lf 8523735087) (lf 113258623778868)) (node (node (lf 1297071879068254224) (lf 122060555403356) (lf 1297071879068254224) (lf 1297071879068254224)) (lf 121510062301381) (lf 3162383) (lf 10604019742))) (node (node (node (lf 1597579) (lf 983140) (lf 1597579) (lf 1597579)) (lf 8707709976289488437388) (lf 53332287348809) (lf 3277145)) (node (node (lf 918813498284261508) (lf 13959454800) (lf 918813498284261508) (lf 918813498284261508)) (lf 94905178124558541550600218) (lf 130857387475110) (lf 786439)) (node (node (lf 12416393367) (lf 6789194543922755797030) (lf 12416393367) (lf 12416393367)) (lf 98531217821732469624815622) (lf 811059) (lf 8053587973)) (node (lf 92370051022980) (lf 44535523106831) (lf 3326231) (lf 112161863598126))) (node (node (node (lf 581639) (lf 927828391100006430) (lf 581639) (lf 581639)) (lf 105015105904783) (lf 14899822746) (lf 3391851)) (node (node (lf 1140973581) (lf 82472901722126) (lf 1140973581) (lf 1140973581)) (lf 68723839311925) (lf 892971) (lf 918821194328277022)) (node (node (lf 2080595983) (lf 118759067680816) (lf 2080595983) (lf 2080595983)) (lf 5973352521) (lf 1711436586065690684) (lf 113258624155726)) (node (lf 3825541159) (lf 131405666967695) (lf 3309863) (lf 15435874356))) (node (node (node (lf 1646727) (lf 1144016568389992506) (lf 1646727) (lf 1646727)) (lf 91882494649641645491159056) (lf 14967038159) (lf 3449251)) (node (node (lf 1812111379) (lf 122055320911886) (lf 1812111379) (lf 1812111379)) (lf 69823216705567) (lf 7584194637) (lf 94566926254124)) (node (node (lf 122606218076311) (lf 127555966140476) (lf 122606218076311) (lf 122606218076311)) (lf 1695947) (lf 140203706269886) (lf 8053882887)) (node (lf 15637881001) (lf 62127843418129) (lf 3440955) (lf 786496)))) (node (node (node (node (lf 155659) (lf 126458199326806) (lf 155659) (lf 155659)) (lf 97318390292621) (lf 1761367) (lf 3359055)) (node (node (lf 11476770955) (lf 936826794463068174) (lf 11476770955) (lf 11476770955)) (lf 12752044182) (lf 843875) (lf 11678048302)) (node (node (lf 7895918115861830975622) (lf 103364428267546) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1597507) (lf 16040911023) (lf 8053489671)) (node (lf 10625756967207314849808) (lf 130306155323533) (lf 3293455) (lf 10604216350))) (node (node (node (lf 7158066364012550996100) (lf 15436054630) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 26941189349391) (lf 12691792317210438467608) (lf 3375457)) (node (node (lf 1171471) (lf 90169349013516) (lf 1171471) (lf 1171471)) (lf 104466222637226) (lf 66528037642343) (lf 1089648)) (node (node (lf 14564139161) (lf 101166210285606) (lf 14564139161) (lf 14564139161)) (lf 7896134315035445444742) (lf 8121147479) (lf 963882479369502796)) (node (lf 88859811084653856798556166) (lf 52232104534031) (lf 3277083) (lf 126455514972206))) (node (node (node (lf 1630343) (lf 837765194645454894) (lf 1630343) (lf 1630343)) (lf 7010555477762724118670) (lf 1810637) (lf 3375473)) (node (node (lf 3288473613) (lf 7674593210272011567118) (lf 3288473613) (lf 3288473613)) (lf 1548474) (lf 614443) (lf 963857190736281630)) (node (node (lf 4228112407) (lf 103366441533496) (lf 4228112407) (lf 4228112407)) (lf 14027399367) (lf 2089087) (lf 117656670568534)) (node (lf 3825606697) (lf 8781650092566125297862) (lf 3359023) (lf 17046683700))) (node (node (node (lf 1646725) (lf 139646433230912) (lf 1646725) (lf 1646725)) (lf 97318457409680) (lf 14966972575) (lf 3219847)) (node (node (lf 10403111059) (lf 103364025614356) (lf 10403111059) (lf 10403111059)) (lf 17114325179) (lf 7315693613) (lf 95666437521454)) (node (node (lf 105014031999119) (lf 114362363281476) (lf 105014031999119) (lf 105014031999119)) (lf 1679437) (lf 3383707) (lf 139646903238768)) (node (lf 11745468587) (lf 114912791199944) (lf 3522881) (lf 983104)))) (node (node (node (node (lf 1138821) (lf 139652339056726) (lf 1138821) (lf 1138821)) (lf 130304812916909) (lf 122610110881991) (lf 3490127)) (node (node (lf 13624270987) (lf 936839988602601510) (lf 13624270987) (lf 13624270987)) (lf 66524279119913) (lf 57731273252903) (lf 524295)) (node (node (lf 5972893719) (lf 127553684439066) (lf 5972893719) (lf 5972893719)) (lf 97926681079912863791333380) (lf 1144045712428351662) (lf 102263507779642)) (node (lf 11208532131) (lf 8707800064226900869260) (lf 3277077) (lf 11543248940))) (node (node (node (lf 565253) (lf 17046683760) (lf 565253) (lf 565253)) (lf 34637770711055) (lf 14564384921) (lf 3514795)) (node (node (lf 81605370723237347941498886) (lf 103363488743436) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1548349) (lf 15638249640) (lf 1106040)) (node (node (lf 1270046982769172498) (lf 7674674293757002055728) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 1646665) (lf 66527500640313) (lf 112159112429644)) (node (lf 11745419427) (lf 100949364581849158054887438) (lf 3277089) (lf 139649654702126))) (node (node (node (lf 598033) (lf 1144009971320225838) (lf 598033) (lf 598033)) (lf 8781505959783715618958) (lf 53332690001951) (lf 3482023)) (node (node (lf 9731956877) (lf 101164599672846) (lf 9731956877) (lf 9731956877)) (lf 35738356244527) (lf 1941675) (lf 86870344990750)) (node (node (lf 6375858207) (lf 127555697705016) (lf 6375858207) (lf 6375858207)) (lf 14564270277) (lf 14093884496544902398014) (lf 9060515936)) (node (lf 11879653543) (lf 8781650092016033906830) (lf 3260721) (lf 12483035194))) (node (node (node (lf 1384601) (lf 126451354222656) (lf 1384601) (lf 1384601)) (lf 33538930286629) (lf 140202699579551) (lf 3441021)) (node (node (lf 1243022085866012676) (lf 122055723565076) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 12819226783) (lf 15906480301) (lf 95666437881902)) (node (node (lf 855771350710796430) (lf 127556637229126) (lf 855771350710796430) (lf 855771350710796430)) (lf 51132727140365) (lf 3260681) (lf 95668115193886)) (node (lf 11745452171) (lf 114912791167120) (lf 3227973) (lf 13690994764)))) (node (node (node (node (lf 1138823) (lf 983136) (lf 1138823) (lf 1138823)) (lf 8707709976289488486564) (lf 122060287959238) (lf 3342673)) (node (node (lf 9887797105876965343236) (lf 12617277500) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 12416516248) (lf 128108608413863) (lf 14362001413)) (node (node (lf 466969) (lf 103365099356196) (lf 466969) (lf 466969)) (lf 47834058006599) (lf 13577312605488510795824) (lf 6442975239)) (node (lf 88253503491431971867082756) (lf 1695823) (lf 3211543) (lf 11543740460))) (node (node (node (lf 1613957) (lf 7600842271570151194654) (lf 1613957) (lf 1613957)) (lf 97318524510351) (lf 14899970250) (lf 3408231)) (node (node (lf 7600842263877932630150) (lf 120955675049996) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 33539064504365) (lf 15638003880) (lf 17046757502)) (node (node (lf 12550627467) (lf 104465416306736) (lf 12550627467) (lf 12550627467)) (lf 7047028807) (lf 1024123) (lf 963883579015348302)) (node (lf 8486285992611741450374) (lf 122609573945543) (lf 3260709) (lf 13825065012))) (node (node (node (lf 79791760605869320014184452) (lf 7517012020) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 62125695688749) (lf 69825364418639) (lf 3252619)) (node (node (lf 14026940557) (lf 108861181181966) (lf 14026940557) (lf 14026940557)) (lf 69823350956079) (lf 130857723052202) (lf 1144001175831429150)) (node (node (lf 52231030431771) (lf 114361826410556) (lf 52231030431771) (lf 52231030431771)) (lf 5302231115) (lf 17114710238) (lf 139646903238752)) (node (lf 12416524453) (lf 53331750412361) (lf 3277113) (lf 139650460008506))) (node (node (node (lf 1138699) (lf 1035945570093285462) (lf 1138699) (lf 1138699)) (lf 12819308711) (lf 53332690018385) (lf 3359103)) (node (node (lf 10256524826167014998022) (lf 101165136543766) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 4362592317) (lf 7584210991) (lf 95666438078510)) (node (node (lf 6509813777) (lf 122059750096976) (lf 6509813777) (lf 6509813777)) (lf 121510062301387) (lf 3195149) (lf 112160789856286)) (node (lf 33538393350181) (lf 14832836757) (lf 3162439) (lf 13825212494))))) (node (node (node (node (node (lf 90119) (lf 13825441870) (lf 90119) (lf 90119)) (lf 90673421238059478307651620) (lf 1810581) (lf 3391821)) (node (node (lf 1812062219) (lf 126452159610982) (lf 1812062219) (lf 1812062219)) (lf 12752191638) (lf 6510288977) (lf 10603446279)) (node (node (lf 10671546515) (lf 127553416003606) (lf 10671546515) (lf 10671546515)) (lf 4362575921) (lf 7449731119) (lf 8926265396)) (node (node (lf 1297089471254298640) (lf 127558113624156) (lf 1297089471254298640) (lf 1297089471254298640)) (lf 114912724033677) (lf 3211535) (lf 126454441230366))) (node (node (node (lf 1335443) (lf 17046683748) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 66526963769431) (lf 3342681)) (node (node (lf 7527046280383705464964) (lf 78074720927756) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 105016045559963) (lf 1908841) (lf 1106016)) (node (node (lf 14563877015) (lf 8560081975002093977638) (lf 14563877015) (lf 14563877015)) (lf 127007486173379) (lf 13651140118577370775602) (lf 8926494784)) (node (lf 94569275629700) (lf 61029271347279) (lf 3162395) (lf 113261375242286))) (node (node (node (lf 1171591) (lf 1035914782559731742) (lf 1171591) (lf 1171591)) (lf 105015105872015) (lf 1810525) (lf 3457387)) (node (node (lf 139279) (lf 84671925010446) (lf 139279) (lf 139279)) (lf 68723839311917) (lf 909387) (lf 927828393583034398)) (node (node (lf 4228112411) (lf 120958090969136) (lf 4228112411) (lf 4228112411)) (lf 7047094345) (lf 1711436586065559612) (lf 1144027563976278094)) (node (lf 7046766631) (lf 122609439694991) (lf 3391789) (lf 917556))) (node (node (node (lf 1187973) (lf 113256140750912) (lf 1187973) (lf 1187973)) (lf 97318524526761) (lf 17114587351) (lf 3473785)) (node (node (lf 1812127763) (lf 127552879132686) (lf 1812127763) (lf 1812127763)) (lf 69823216607263) (lf 7584194605) (lf 94566926286892)) (node (node (lf 105014032031887) (lf 114361960628286) (lf 105014032031887) (lf 105014032031887)) (lf 13893197963) (lf 3416479) (lf 8926494820)) (node (lf 3154485291) (lf 62128917192777) (lf 3350935) (lf 819264)))) (node (node (node (node (lf 548875) (lf 14362214486) (lf 548875) (lf 548875)) (lf 103915460059277) (lf 52232775720983) (lf 3408207)) (node (node (lf 13624254603) (lf 936830092997951508) (lf 13624254603) (lf 13624254603)) (lf 1515577) (lf 57731139018789) (lf 1105972)) (node (node (lf 1677910037) (lf 104463939911706) (lf 1677910037) (lf 1677910037)) (lf 4765294659) (lf 17114718415) (lf 139646903238708)) (node (lf 1297089473536000016) (lf 121509793800333) (lf 3178773) (lf 139648580960286))) (node (node (node (lf 106501) (lf 139653412798566) (lf 106501) (lf 106501)) (lf 26941189316623) (lf 12691900403601495359512) (lf 3408225)) (node (node (lf 43433863667727) (lf 7674638245168773726220) (lf 43433863667727) (lf 43433863667727)) (lf 104466222637210) (lf 66528037642341) (lf 1106032)) (node (node (lf 1269787) (lf 103365233573926) (lf 1269787) (lf 1269787)) (lf 8486430125394151096454) (lf 8523800679) (lf 112159112298572)) (node (lf 10847144904496058220550) (lf 52232104501263) (lf 3178785) (lf 11677859886))) (node (node (node (lf 335879) (lf 95663954591790) (lf 335879) (lf 335879)) (lf 8781505959783715651750) (lf 1826911) (lf 3408241)) (node (node (lf 5435957261) (lf 91268994875406) (lf 5435957261) (lf 5435957261)) (lf 12685099180) (lf 109412288176133264657432618) (lf 86870344859678)) (node (node (lf 6375596055) (lf 104465953177656) (lf 6375596055) (lf 6375596055)) (lf 14564270279) (lf 69826975096895) (lf 1144031962022789206)) (node (lf 7046832169) (lf 8191291231262545068174) (lf 3408175) (lf 12482773050))) (node (node (node (lf 1253521) (lf 126450683117632) (lf 1253521) (lf 1253521)) (lf 97318457376912) (lf 17114587295) (lf 3375485)) (node (node (lf 1220629) (lf 7674728321559367811092) (lf 1220629) (lf 1220629)) (lf 105015911243935) (lf 8389501005) (lf 95666437619758)) (node (node (lf 122606218043535) (lf 120959433146436) (lf 122606218043535) (lf 122606218043535)) (lf 42336231399437) (lf 3178761) (lf 8926494840)) (node (lf 12550774955) (lf 941365585509941392) (lf 3547567) (lf 1015872)))) (node (node (node (node (lf 1204357) (lf 819296) (lf 1204357) (lf 1204357)) (lf 130304007577741) (lf 122610110881943) (lf 3211601)) (node (node (lf 13624369291) (lf 11811971120) (lf 13624369291) (lf 13624369291)) (lf 66524816023593) (lf 108203214782563847118798918) (lf 1105984)) (node (node (lf 204821) (lf 7674593222366639472676) (lf 204821) (lf 204821)) (lf 11953940559313576148996) (lf 62129454063665) (lf 102263507845178)) (node (lf 93469629776035) (lf 8707854109071898132620) (lf 3293461) (lf 113261241024556))) (node (node (node (lf 1155205) (lf 1015928) (lf 1155205) (lf 1155205)) (lf 91277957943850287122169894) (lf 119311374549144) (lf 3424613)) (node (node (lf 113811198828687) (lf 107761535320076) (lf 113811198828687) (lf 113811198828687)) (lf 35738222026805) (lf 128108541313192) (lf 1089660)) (node (node (lf 1270046982769172490) (lf 8560118009296671146032) (lf 1270046982769172490) (lf 1270046982769172490)) (lf 4899528773) (lf 1693419988264484952) (lf 112159112495180)) (node (lf 127005338427555) (lf 100949364644900102929465358) (lf 3326241) (lf 12482723892))) (node (node (node (lf 335897) (lf 6442975284) (lf 335897) (lf 335897)) (lf 8781505959233624260750) (lf 69825498701903) (lf 3506545)) (node (node (lf 11879456911) (lf 103363622961166) (lf 11879456911) (lf 11879456911)) (lf 35738356244511) (lf 1958091) (lf 86870345056286)) (node (node (lf 17044242358287) (lf 104466221613116) (lf 17044242358287) (lf 17044242358287)) (lf 14564335817) (lf 14093884496544365527102) (lf 126452763508832)) (node (lf 12416524455) (lf 1712209) (lf 3309873) (lf 126456320278586))) (node (node (node (lf 1646745) (lf 126451891093568) (lf 1646745) (lf 1646745)) (lf 33538930286613) (lf 140202699514015) (lf 3473789)) (node (node (lf 1243022086067363844) (lf 127553281785876) (lf 1243022086067363844) (lf 1243022086067363844)) (lf 17114325167) (lf 7584211047) (lf 95666437914670)) (node (node (lf 999886538786652302) (lf 8191327260602071187536) (lf 999886538786652302) (lf 999886538786652302)) (lf 51132458639373) (lf 3293449) (lf 10603626526)) (node (lf 1417261) (lf 114912656949392) (lf 3260741) (lf 13691191372)))) (node (node (node (node (lf 1204359) (lf 1015904) (lf 1204359) (lf 1204359)) (lf 8707655931444491223180) (lf 122060287959190) (lf 3178841)) (node (node (lf 81000834017446539126980612) (lf 12617474108) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 34638576050203) (lf 130857454854342) (lf 14362001415)) (node (node (lf 729113) (lf 7674701308757696561188) (lf 729113) (lf 729113)) (lf 56630687948871) (lf 974947) (lf 8926298176)) (node (lf 88255274378863047984037892) (lf 52232238784587) (lf 3227927) (lf 11677368366))) (node (node (node (lf 122887) (lf 7895990176750040891422) (lf 122887) (lf 122887)) (lf 105015240155303) (lf 14899970202) (lf 3424615)) (node (node (lf 7600842271574581174406) (lf 122055186694156) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 68723570860085) (lf 909421) (lf 783713205506916382)) (node (node (lf 837756402512576650) (lf 107763951239216) (lf 837756402512576650) (lf 837756402512576650)) (lf 5436416069) (lf 1040507) (lf 113258623926350)) (node (lf 1384489) (lf 114912858267791) (lf 3309861) (lf 14362001460))) (node (node (node (lf 1187975) (lf 126451354222644) (lf 1187975) (lf 1187975)) (lf 62126769446959) (lf 52232641437727) (lf 3375481)) (node (node (lf 14027202705) (lf 114358739402766) (lf 14027202705) (lf 14027202705)) (lf 69823350956063) (lf 1941613) (lf 783720902088310828)) (node (node (lf 52228882882575) (lf 118759872987196) (lf 52228882882575) (lf 52228882882575)) (lf 13893214411) (lf 17114710206) (lf 139647037456480)) (node (lf 15637749925) (lf 62128917192783) (lf 3309881) (lf 13690830912))) (node (node (node (lf 1006739467) (lf 126450683117664) (lf 1006739467) (lf 1006739467)) (lf 12819308695) (lf 6510338137) (lf 3383707)) (node (node (lf 84023517438318590189256710) (lf 103364159832086) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4362592313) (lf 8523735143) (lf 95666438111278)) (node (node (lf 6510092319) (lf 127557308317776) (lf 6510092319) (lf 6510092319)) (lf 114912724082829) (lf 3244301) (lf 113260301500446)) (node (lf 26941055082509) (lf 1777861) (lf 3211591) (lf 13825245262))))) (node (node (node (node (node (lf 155655) (lf 139651802185806) (lf 155655) (lf 155655)) (lf 90673421238059478307651596) (lf 1613973) (lf 3457357)) (node (node (lf 9597722763) (lf 126452159676518) (lf 9597722763) (lf 9597722763)) (lf 12349390998) (lf 12986944728738600517712) (lf 10604306462)) (node (node (lf 14429642899) (lf 96767358402586) (lf 14429642899) (lf 14429642899)) (lf 4362543153) (lf 17114718439) (lf 6711312391)) (node (node (lf 1297089473536049176) (lf 127558247841886) (lf 1297089473536049176) (lf 1297089473536049176)) (lf 130306960662733) (lf 3244303) (lf 10604118046))) (node (node (node (lf 1597587) (lf 15435956326) (lf 1597587) (lf 1597587)) (lf 26941189349415) (lf 53332287348761) (lf 3342685)) (node (node (lf 918828891447050372) (lf 7674512144379207122956) (lf 918828891447050372) (lf 918828891447050372)) (lf 103916399583387) (lf 62129454243941) (lf 1089636)) (node (node (lf 12416393365) (lf 96768163708966) (lf 12416393365) (lf 12416393365)) (lf 127008023044291) (lf 8523817079) (lf 139646903238720)) (node (lf 1368103) (lf 52232238784527) (lf 3195163) (lf 117659421818926))) (node (node (node (lf 1237127) (lf 86869472477214) (lf 1237127) (lf 1237127)) (lf 131403384938639) (lf 68725987057741) (lf 3506539)) (node (node (lf 5435957263) (lf 7674584203072756809742) (lf 5435957263) (lf 5435957263)) (lf 68723570810925) (lf 909355) (lf 927828393717252126)) (node (node (lf 6375596059) (lf 122057602613296) (lf 6375596059) (lf 6375596059)) (lf 7047159881) (lf 14020088513050138345532) (lf 1144027564110495822)) (node (lf 3825541157) (lf 122609439662223) (lf 3440941) (lf 983092))) (node (node (node (lf 1253509) (lf 117654187327552) (lf 1253509) (lf 1253509)) (lf 97318524526737) (lf 14967038111) (lf 3506553)) (node (node (lf 10134659219) (lf 7674638249566820237332) (lf 10134659219) (lf 10134659219)) (lf 12819325103) (lf 8389501029) (lf 94566926385196)) (node (node (lf 122606218076303) (lf 118760007204926) (lf 122606218076303) (lf 122606218076303)) (lf 1663171) (lf 3514795) (lf 139646903238756)) (node (lf 3959791659) (lf 101553310987325458780586000) (lf 3375425) (lf 15435874368)))) (node (node (node (node (lf 548883) (lf 14362280022) (lf 548883) (lf 548883)) (lf 97318390243469) (lf 48934106488855) (lf 3440975)) (node (node (lf 10403045515) (lf 936838889090973732) (lf 10403045515) (lf 10403045515)) (lf 35737953542185) (lf 13134568226422340206628) (lf 12483354682)) (node (node (lf 204823) (lf 114359544709146) (lf 204823) (lf 204823)) (lf 13356277955) (lf 17114718383) (lf 102263507386426)) (node (lf 1335331) (lf 8707854109071898132676) (lf 3195157) (lf 11543150636))) (node (node (node (lf 172037) (lf 983152) (lf 172037) (lf 172037)) (lf 34637904994319) (lf 12691900407449987383320) (lf 3473761)) (node (node (lf 81604190059559036492267526) (lf 96766418878476) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 103366643761306) (lf 66527500738601) (lf 983045)) (node (node (lf 10404224882845061103626) (lf 114360350015526) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 8486466154191170060422) (lf 8523800663) (lf 112159112331340)) (node (lf 10847144907794660253702) (lf 61028197523471) (lf 3211553) (lf 11677925422))) (node (node (node (lf 204817) (lf 7896134300734210031662) (lf 204817) (lf 204817)) (lf 8781442908838841073806) (lf 53332690001999) (lf 3441009)) (node (node (lf 401425) (lf 7674638246268285353998) (lf 401425) (lf 401425)) (lf 1548460) (lf 1958125) (lf 86870344892446)) (node (node (lf 4228112399) (lf 114361557975096) (lf 4228112399) (lf 4228112399)) (lf 15638012103) (lf 14093884496544902529118) (lf 1144031962157006934)) (node (lf 7046897705) (lf 8781650092566125297806) (lf 3457327) (lf 113262180548666))) (node (node (node (lf 1384593) (lf 7517012032) (lf 1384593) (lf 1384593)) (lf 97318323159184) (lf 140202699579599) (lf 3391869)) (node (node (lf 1243006692703223812) (lf 107762072190996) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 140200551866543) (lf 8389500973) (lf 918829990421299246)) (node (node (lf 122608365592727) (lf 127556503011396) (lf 122608365592727) (lf 122608365592727)) (lf 51132727140421) (lf 3211529) (lf 139646903238780)) (node (lf 11745452195) (lf 941365585509941392) (lf 3178821) (lf 17046683712)))) (node (node (node (node (lf 1335429) (lf 15435874400) (lf 1335429) (lf 1335429)) (lf 103915460010125) (lf 119311441649815) (lf 3244369)) (node (node (lf 1155085) (lf 11812167728) (lf 1155085) (lf 1155085)) (lf 11511056563710483300376) (lf 108203214782563847118798886) (lf 13825064965)) (node (node (lf 3825410069) (lf 6936768495413189017636) (lf 3825410069) (lf 3825410069)) (lf 918844288368394372) (lf 13577312605488510992464) (lf 112159112134720)) (node (lf 1351717) (lf 8707854107422429315212) (lf 3326229) (lf 11543511084))) (node (node (node (lf 1220741) (lf 17046683768) (lf 1220741) (lf 1220741)) (lf 91277957943850287122169870) (lf 14967087259) (lf 3457381)) (node (node (lf 6420178585566483398790) (lf 114358605185036) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 35738222026797) (lf 128108541313192) (lf 1106044)) (node (node (lf 12550660251) (lf 101166881374256) (lf 12550660251) (lf 12550660251)) (lf 5436416071) (lf 1693419988264484920) (lf 112159112527948)) (node (lf 15503515811) (lf 100949364644900102929432590) (lf 3195173) (lf 524340))) (node (node (node (lf 598041) (lf 8322285620) (lf 598041) (lf 598041)) (lf 1450033) (lf 53332689936415) (lf 3359091)) (node (node (lf 14026940559) (lf 104463134605326) (lf 14026940559) (lf 14026940559)) (lf 69823350956091) (lf 1958059) (lf 86870345089054)) (node (node (lf 52228882915351) (lf 107764756545596) (lf 52228882915351) (lf 52228882915351)) (lf 15638077641) (lf 115457101795695841518534718) (lf 8926396512)) (node (lf 15637749927) (lf 53331750412365) (lf 3211577) (lf 12483231802))) (node (node (node (lf 1646761) (lf 927853680135880780) (lf 1646761) (lf 1646761)) (lf 31339638464533) (lf 1144036915261587614) (lf 3506557)) (node (node (lf 83572884127876) (lf 84672461881366) (lf 83572884127876) (lf 83572884127876)) (lf 17114325151) (lf 8523751535) (lf 1035923580733145134)) (node (node (lf 999903581552459926) (lf 118761215164496) (lf 999903581552459926) (lf 999903581552459926)) (lf 100344827939109294114947140) (lf 3326217) (lf 102265185058846)) (node (lf 26941055131661) (lf 14832836805) (lf 3293509) (lf 13691224140)))) (node (node (node (node (lf 1204363) (lf 17046683744) (lf 1204363) (lf 1204363)) (lf 8707709976289488486540) (lf 122060220711062) (lf 3211609)) (node (node (lf 9887797121270329483268) (lf 936853182742134846) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 94905178124558541550665770) (lf 130857454854310) (lf 786437)) (node (node (lf 5973155865) (lf 7674728330355460833316) (lf 5973155865) (lf 5973155865)) (lf 98530627489893313900199942) (lf 974899) (lf 126452763508800)) (node (lf 88255274414891845003001860) (lf 44535523139599) (lf 3277079) (lf 102266258800686))) (node (node (node (lf 188423) (lf 7600977379558972555294) (lf 188423) (lf 188423)) (lf 105015240155279) (lf 122060556288154) (lf 3457383)) (node (node (lf 7600842271574514024582) (lf 127552744914956) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 68723570860077) (lf 893027) (lf 86870344499230)) (node (node (lf 1302559) (lf 108863462883376) (lf 1302559) (lf 1302559)) (lf 5973286981) (lf 1007675) (lf 113258623959118)) (node (lf 2751782949) (lf 131406606508239) (lf 3162407) (lf 786484))) (node (node (node (lf 1253511) (lf 102261024358458) (lf 1253511) (lf 1253511)) (lf 62126769446957) (lf 69825364418591) (lf 3408249)) (node (node (lf 1204243) (lf 118756785979406) (lf 1204243) (lf 1204243)) (lf 34638576082975) (lf 7584194661) (lf 94566925991980)) (node (node (lf 87421577519247) (lf 120958896275516) (lf 87421577519247) (lf 87421577519247)) (lf 1679563) (lf 17114579134) (lf 8926396516)) (node (lf 12416589993) (lf 62127843418185) (lf 3359035) (lf 13825065024))) (node (node (node (lf 1812045835) (lf 126452159529060) (lf 1812045835) (lf 1812045835)) (lf 12416508055) (lf 6510338129) (lf 3408255)) (node (node (lf 10256777027746147745798) (lf 104463671476246) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 4362592305) (lf 7449927759) (lf 1144009971790233646)) (node (node (lf 6510092313) (lf 120960775323736) (lf 6510092313) (lf 6510092313)) (lf 112713566560397) (lf 3260685) (lf 117658348077086)) (node (lf 33538393350157) (lf 14564237461) (lf 3227975) (lf 126457662455886))))))
set_option maxRecDepth 524288 in
private def p18128 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcba330c02d144d13361ad84cc897f14ec25f465b94462842329c25b138119462988a028c9314fc4cc457b807e15ea310c48b0c41191602389b28c7302242db42a38a7e0a8a24ac48b09290676018819c833f00c40cf419b8062066a189c03306250c460198310862b00cc18a409d805a027204cc02d0131026e016809a813f00b404f40ff807e03fa07ec03f01f9040601f810081f700fc07d40f1805e03c2057c03d015d02ce01e80b2816300f405841ab808206aa0d6c041035906a602081a881eb00bc07a41af808206ba079c02f01e503be01780ee8643010c190432380860c8a18fc043063d154e29e8552892f122c24b45c58ce21712302c6710c09186633e86388beb19242fa45bb8c9216ea2bfc6490afd174e32485d28b1319242c446018c9218622ffc6490c0117ce32d85f28b83196c2e0459d8cb616722c8c65b0b2117b632d85fe8b9317b42e446298ca61912313c6530ca1189633186608bcb179431345f98bca17e230dc5e50c49180e2f2861a8be3179430145d58c5217522e1c6290b8516f631485bc8b7f19ac2f845a78cd6169a2bbc6690b7d016e2bb805a8aeb15d402d456f8ade016a2b6c56d00b5274e27a848b13a518c629e8630853f14fc14f42a18a7e0a822a0c53b0a81151e29d8546932314ec4c845578a7a155a247c489091d28f60228a3c940b011450249cf8a02273a32cc0370cb1178e01b85e28bf702242fd41bb809206ea197c04b065d0cb6025832c8657012c195433180960cc2053c035014d028e01a80a281ef00dc07b40bb808a02ea05fc045017d042e023810a817b011405e40b7808a02da05cc0450171029601a80a4815300d405441a1807206820d2c0390349068e01c81a2862f00ec18b49958a762652455c045147d07ee0ff81fb1155291604984da9487256c242895c9483252c1838938947f035c1dc8a3d812602e2275c4eb0332081251dc35b07ae0ed2337c7ed0f1605f440e462d8c5a19ba2efc53b0bbd28e627385438a76150a51bc91b11d609dc4a546bd8d7a05f437949b582fa1c122a2c53b0a8926660f489988bbf150c4da85de8c23194c3084a3582fa1a8231ac6790ad20c222e3c199091213ac12c81e50582123c10286350cc6171a519c6d702fa1d622e5c67d0b95289e02d8a27013d179e1f885e68c7b18f4331860e8c6f194c31b462189fa12522b8c65b0ae2016a2dac61b030a17942da442f8cb618842174a31824601e2517c61d0b3319a42cc4a2d830a286e50d859c9457187c2c7c66b0b1d28a650e818c944f28642b74a258b6206322bdc0e101f904d609a857a9447011c024828a9443196c3104a1f8b5a160e3348582943b188450dc65b0b612866335857a8ea71d443a98078942f10bc2b9c05b0ae6188a2dcc65b0b71285606b8078931b26341844a13825601e2508c28b050603ac091810a8c83143c32046438a0e1572319c96b091a2482266c4f907b2133432183b08c2718cc309467b81ba01e231fc6530c7d177e33d85df0aa314f42a8851f053d283e1f8866c941b146412b824c94170bdc2b1462d8ce218b2504c66d0c1719f430549bf891626fa503c52d09fa153a502c0d50171280e18e8494936f0bb40f889b69403077c14d49ff86be112c22045a58cd216924fec5b313f715cc02d49f98b62176632d85d88c87190c338860c8bbb18a42ee49f789ee153a322c645099927d626c844293e70d7c21d45658aca19ba4f8c3d90a3527be05a83ce937707b44dd45558a7a15524f6c329131118c628085548acf159c31849e393c627ae17489e989b226da4f3c2e905610ab617482ac84d70bc42b1426984d601bc13449e585d6158a4f1c1370885278609b89d093bf0424145436586ca0d8401549dd8a7a15044e289db8a7a14b427e85508933122c24c49d98a120ca425149d786ba26aa320c2ef0ab90bd617a855c8ad715ac32084cc82731334336867d0c81025604a813906ce00aa4eac23d04d9274e253849693a3119c22149cf8a5e116c2a746078ca6181a4e6c66f0ce219324e5c98b0c95270627289c10a32172c33e864a935713cc4d549c989ee271e29e8550938b26d433d49c38cc618f24e0c1e504b608d24dfc31d093126f61ea851a93770ba415549b98212107a2a7c53d0a9d26de09b82b0936b19f433645cf8ca6173a4d9c0bf017a007c036810a8bb70a6402d85db0ae719242b949b1807207440c981a2935f163c09ac66b0b5d04ce09a800b026526b60648182935707b426d49a98a120d7426d41d58092075403c465981d2049c07b465783d613cc1af84da8c8f0d2c1dd83f28bf7085c05045e381d203da2dbc2a50279028601a80a08a9319ac2db45258cd217ea264c35700f112fe25f85490cda15ac2ef8657053e132429244bf897e130c292829f0cb2198c2f146098c1213342b38646934f14441e943f18cfa177a1f5c3eb00e20fc24d2c3d706b60de24d1c109083917ae1af84408ad315a42f549a188c60d8c21d499b88c6264a4cac4ef058e150a2f0c53d133615ac33689950bc2159433f8555097a150a4cfc67f133b19c42f0499b8a7a177c33d82a10a3e154a4ccc271053d265e0f882aa932b0a8c261854293270d8c221499189da150a4c7c4250a5614e61488538931b179c4c5c67d0cf5262628581b9094512ce036807304dd12c625880770965) (ReplayFast.packedGroup 6 0x15c451249e993d2278256dc4ad0a6909ce139848e9303260429387ae930313dc56d854f0cfe15944c087b0813b1194175809c95b7115422c87a50ee62ab609b8aac8ba3032c13080991432174232ec5350cba125256cc6250c9d2b56272825f0a312b3e0ee81a48bcf179c1844acd83ce0a7a565c4a504ae1462548c4f70a4e12b44a789c694532aa4340498193021e724c3c2bd0a85260656387a0929f272c28b492f846606a2470c0c50606050c0c1419b84ee066a45ec08701a602840518aaf016e0d742888a7c9163142c126483d824a105c0854399899e13541c94391873213441c845b581a216d41f3459581e20a5c2ee8594848f091c53e41ab892606aa41dc02d019a15b22fcc56f0b1e03ba2f8c35707e9015602c805500a228a421543d18be2168a1e6c3cd07a10276283856280f701ec0be809d0bf2251a2b0c4851301027604e807700e208f617a826c813b01ec04e8a6d107625ec242898106f610d44c38ad500e601b4095894704da09bc4a8850f039e158411e88bc907701ec567894701ba19c41f945f984ba0bfc4b482f5159916e618885f90b010dee25c818180e610d203dc09d00f6097417a86710abe0bdc41d84571076113c41e417f85ee157a03dc17f07ba01ec17a88e080f705fc1cd809d14da0cc403d83f301ba035c49f83ad11a101ee0bf83dd073602744a08971030211f423c83ad11ba03544a780bb04da09a41bd807b037a07840ec81d303ea22dc04c897d124224bc2dc857c82ff02740bf836b07c20bd447088b1128211f44bb8209086922c645c88b091c301c403b826d128211f41aa8942917303741fa48b1928211f41fa8943109f01b421a417f813a05fc23f847d08f20bd41bdc37b109e01c403b835504da2502427c43500e601b41368945128219861c483f486f7250c1bd89768967036c1f9437b81b209a41368ac9041601dc286838b07e905fe0c0817f109d08260398a9082ff05fc04e817d08fe11f423c820906060dec3308ab7116e12cc45c466191ba237c259c355025610d21bdc8d3156e22c2104c37b156e237446f88e1041223521bdc8b7117222ec459820981ba0d541fa83f306f60e1c28684db086a0824259417f81aa253c134826d03be05fc458830308fe22cc45b821304122b241dc850d09b516e62dc85c103222b2a0bfc0d5129e09b403b809d14da05fc23f847d0ce219824a7c50f047e1582330c67d07e60cc44bb897d12e210d4021833b025612cc4a781f5039e1982427c09d115e05f40bf847f08fa11e44a08943128a0d5455b88d101ae0fcc1fa83bd070610d449f893d07f60494186833511d223e418880e10b2e03ba41dc84f08a620ea56bc4cf09aa0e5253ec4f314f9165e2fc859695ab25ec569c515130d2b4603b806f07e5027604e8acf82fa09742af8a27159b0bdc3b9409d944e19c4205809d07d62b241b5894708fa250c1aa83f30182035c06d88d1115e05f40bf807d013615f42bc859d0b0602c41d6893f082e040447c409d944e19c4536809c9597067425381ac813b02744a3847f128102760c0817f02fa09a40fa809d04da01dc0de81df03c207640e988bd08fe253c4be8921125e0c0c018804112b6084456588b70176008c03d832d013225c42be8931867615c245ec1f5030205fc4bd895112620f841f28303008219844b082111179027606c80d5159625ec45e88e307ba0f8403e809d01612b2e205847f08f211f445b88dd12f225dc03e80990afa15e42ce858301620eb44b88417120215ec1fd88f0959303741f9807704d92b1e27082c30a852b1628581b9093d0e2e1be838b09b52b0e0e38031007e04444fd4ac181c203ba55fc0f10016026255ec0e301dd027655a809c95770eec20c832a957302240514ab780fa02c404d8ab594321612559c0f1153203f2059c07d016516a6072813101fa16742d44ab1826216942bc4aaf810e034c05c455193160fc42a8499f938e267c14f4aad86c611ac2214aab8292043c55180e50b0e167407e4aa98c4a14da553c51f053d2a9607280fa824f049c14d4aa3810a02c2550c1e9046d198e1a48662953f0b143db4a9d85861e4a54dc509036e128a54cc58f0b352a5e06980a8952b07244fd4a8785d62a1c2ae4a938afe164a150c271056a0a82548c06d04d92a3e17381f105612a364fd862308590a2e0dc828a951703ac0854a898a1a1576175855c950f135c1584a858a120ca424e4a8385ca29fa540c2bd0c9129fe281855485eb143c17a425183d6094253ec1eb09b529ee0be87e894df142453746698a0a19a24fec9fd030529e62b8858694ef02b42828a3a94eb01b41fa4a7388b21404318814f147529c6273854094df0ca41e54a6d8a0e156a535c4ef058a150a534c4a506321272533c9c50a852996187832a9367111c50883d7136619da531c54314c3283c1504a5f8a0e2976251849d14b7075c25d4a59828223fa52bc5fd0b7e0c4a52ac3110bf2016a529c6510a6a197630c865c94a3023c05b465f8aca197a2eac5d50ae9293e0e28570949b023c05f4a4b8aea17541314a49811e2812523c08f017128fe1af844b0875289e287855a9447143c2b04a11888e280e2768540817b035c05e49c1882610d24d9c567090d26660a588c28cfb078425c46718a1a156a335c0d5017919a60f28628879b13541e64663861e)) (q (ReplayFast.packedGroup 6 0xd7c4d54a0d8a162b140dc84a51419267e33684c7133d2b360f682aa8b930b1c0f2825b132a13ae27585c90cf1299e53389c6930f261c5078a80857709c415d8acc964f04545934b0d823a2c32216c10f1671046608c842c965b0cd45964b01822a2c022cac1170b29133627184cc8533047c14c4b81868e2e025b4c4e116d1213e270884e8aa30adc2a84b4581ca2d125cdc5270cc9088e0728222969f043c5a748e1823623821bdc35906f5194e27d865296eb045c5ba4b0f822e2c3a591c0c716452c960638b2486430d041904b1182262c425ccc11501dd2ade0618ab6835707140d5419b838e066a54ec2c7153929de22b8a76972f07740d1424186c60902328c4ff0ca12aee1a58aba8167030c059457b821a15ea310c52d0c411e7e04e879e8787021c1e1409181aa024225bc03d096d2b860698ae0972b0bdc3834a65869229925c9c511016a09525c7c2b504ba2e3a31ac2c304ba18d45634b9185d60aaa5c7c2d30bce19224cfc3f1053d12f625e84c3133d284e0ef8a1283b307640d04b8d81b602a25c5c15f171214445284b8982be291a14cc53305312e1e03b807104d92e160e2848d033b06440ce4a4581aa02ec0488a449707035c1e08167148d2e060e78b7f823e15c25bec0330be615c4004831096f7036448b4b7981aa29425bbc4d709b20f4a000c001000604c25bac27701e92dce06d838915712dc652f84b096df050c57d4acf96de07d45674b6f943207740298333013e0dac0d18029062d13260f084c896a7036c5a94b6d8b5e06125b5c3c101ae0fb21bbc35b06ed2da612f8a6b16cf273428d484f84ba1462129c071109d092e12984d704952d9627d823696c72c4c2204b6188ca10ea48bc089014106660cc891696bf04c42d2858c95e7038457946db867a0c341d086da958304345604b5d8832042a5adc07d0186026a5acc033067a27ea5abc30d066a0c4209ac13501352d561a68078964702145914223805a03440878141007e088a46cc16d11b128ae1a583bd065510b60778a2b08592d4e1c280a296a327ec2d9818495d7036c5754b4f82820612111c9fb0b3e03ea10cc21909a6088a5a6c3bd07e52d2e0958b3296930e141f64b4780fe026a5a2c10f028228b407e4b4383c601e25a0c111039e03ec14c8b038bba1682579c10d16062bca59fc07d018602c259ec39b07cd2cee1a6832a967303845804b37810e034c0514b3582be2c6236dc411063d1b6636d86d900f12cce0f1829a9263010c498401d802a007403c4b318026006c03c4b2f866e0e841f34b2982c62ca255fca19157d16e6007800b06ea16e404d459186ea026a078c6170c2a164450c80f10016026a596c043061a2952595c14d14a5023608a8abc8117022c04684da9653105458c4b27805e06342d785b10b1e15c400380ee964b0e9c0a880b083a308cc057419383a2064a591c3a301612c860aa8aa28bf300bc2fc4b1f805e04641a185f886430c342498320963b05945284b1b842609a258cc12515150f0e06980a087730ee41e184da962f0d541fa45fd8b7e17f258ac50d0ac5192615a82d30c91154616b81e70aa10906235843a847708ec12084da9627058c5454b11881e03f2587c0e304ee03c2586c481143b061450e842a9617049420a810a961300c4089803f068e2a52583c11901de28ac21543c5878a28f2582c3c70655067e0df8191033d2c0e54c80ee8123024411d80ba960306144d780ee95ff0d241e38a64899303742644afd80660cfc4fd4afb810a02ba10dc21b044203640514af98192027a555c0c515552bde13a811701e12bd60868af381c203ea436c4ab10d929ee53d818295e300e401a822095df0324576c07f01312bae1c480a2957f163c55f4ae98b1e03d2573c0d5047e09b2570c08701752b7e2cf80fc95bb01bc036829a9523137c5484a2f81fa28bc2154875894e21d242ec85b0952217207bc12101ed04d609a818494f716b42cc80fa94a7043c07e49f5895612b441048db94f61e1a46cc3c1155d208e411882f094e20a2466c47508e60d5442783f291930d4406d838507e9198640b84a71031175606d866084c3175413048c181b60fb225ac07500e612d23b1c3570e1703741f947078a1a11d42b1466389ee149c4e344b7807e12dc46145738ae610aa25bc04311b6010446684b70936239413f89b111a6232438588df07fa100446c89f5118112de02088cd0086236c13f88d30cc6105c46f89b1096e232438588e48cc7234c02088cd0086236c33188d91362232425b88e50e16123446f87070802294a25bc1d7069e12da385c7630a662364385840714a709dc46040f781ce03da3b1c533091a1d8a4fac277091a1c1a0c9c1930341260609b89f50561199e2c485aa8ccb299c2a7409d813a1eb2328c48b0ca1197e53589cd15a909ae2a0865f0a6902764c087b304d61ebc294852b0f5602743d3426b93021ecc135845388da0f2e3b98add0f5109ae3d787a915c21e9c4c087b3084a09ac3d2850d06c610ec2218445026e1dcc2298a6d0f5613d425585350cca199c31f8567092a121c18c83d5079509ae3d48ae10f4e10944c087b314a61eac283826b15bd294e27c848b0956294a572c6190cd92b864c087b308ca2b8422184d50ab52b8e33a86270a2d2b863d4813715bf1dcc56ec17d0f4126064c087a8944b) (ReplayFast.packedGroup 6 0x31ca63bc16b047e02da639cc7301f931d6186831e98e7167c2ff831e801728642c7800a98e3268421a442d829210b2637c33713f52c7606a8b1c98db15bc50c8b468017002c04d4c6b81c617e2634c1431645319e1838a2498cb103c2b94c6386e62d6a630c143177a2dba43bc0e510ed2ace0868ab2982f043460b458b8b86162a62fc4110b512dfe19c8b7e857f0afc2a34ab5956a0262621c0e718852e361c48b8c98bb16c42ec8c5b822e071c13b829698b30e6c18f4c5780fa026258ec23f163931562c7808c98a70dcc04f40f381c603ca008c1ab092600441914c5181a20612627c21104d1313610b83c2989714644e68a0e989316b40c14c4783ae06ea61ec7ef187a207a2cac2770b29311601881c71449310e0b68b0a93f3033c4fc4c4189ea197a005c00b173130fe1aa83f2987b05f43c64833905a20dc255883298670324610c115030528561aa8a1495532aa4339498392f211fc4c1497f92fe12144bc4c0f890612044bb4c0184b2097c37c4ae389da12ac5718a0286d304f4010836897fb0eb44b84bf78a0230824f5c507178127864f589e091b7236c40c4bef860a0bfc4aa4b5580962d525d0c507141528e60918b128bbf142c0dc828b02be09522abc5030bbd14c61388bfc8a4714bc22f855689ff14c427f446f88de289a290c2d3127512262728ba0827312242738139147112fe290851d0a4612fa5e3c2d70bbd126660784991725283e2708542898f0b5c26349bf91fa052446a44ff89fe26fa4cfc1ed178d12f616b84bd1802267c2a1449f894630cc24f429f941e0a7a439c4ad095221ca32ec52b063a13fc32e45e789f2179a29fc53f17ed2a9e49e848d12311976254865c9537140c5f745e7895a179a4fcc11b031a27e414b4a7f85b629fa537c52f101d154e1948c0314de2a6c0838364898f15542a984c7154d30ee2368bc89873129c4244c3789ee155261ac0dd07dd2f165e28516975b0f745e54ba3941611b45d145378ce6189433a863f0a52125c5d6853698670d3c0ee84ba84d714a427084ab04d52efe2708bbf15ca150224cc319034e1262514c52714522fc2428c4f909f62142618c6750c4e213a441c4ab094e220a0d9c1b303de0932617c25d11112a4e5498ac0985b0b74230863096870d5c5a14c2b91c605244814c29852214da613c363181d3096228852f13ed308e2368a3e8c5b0f7427084870c5a1502610c5270a9d0e661fb8398983f02d40848471183b0bcc0bc47db85ba1f6a60dc07d015d2dee1088b7a929b0bfc4a64c198c5e121a60bc0e10bf12fd61788bf486bb0ae41ae4299839e0a6224cc52d093127be23589ee982b04542fc4bdb97b603540bc4c1389aa10ea262c0cf0989216e25584a910b530462568c0a981f02d44d3460986b61822606c45713652b6e26f8ad9895a2b6c56c8c0b89f20f7428b4ab381c22aca14fc1e9053d22262718888975f13e41ee8bae94c30ae4530854498130ad43e44c07861e0c5a517c4f70a2d195e285865690ef044c517451187ba0f8443b42518a220942602c425090d1946255865098070ca420f424f83d6093a600c4bd14cd2ffe234899297fb0a7c5078546864f0c9c2514ad7899e2b5a5fdc4e10a812b5e56b839706a20fca534c047008a05ca0c4c35b0a2e29a41d84187830e013c0c441b583de06d25fcc35707d92fde0f4856a97eb11b44c04bf3895612525f8c52713ed2fbe17289c68ad714141ad856a89af286c080421f89ae087a1b4c36706d210ea24cc4fd093121f6256887c97db0b7c4c3441d8212119c20e4b6188ca289a2f0c2d70bc1156e5b084d50ab52fae4ae89630a66252a5f3c13717cd2fa61b1846b087d2f9e233843c962b11a458a4b3982422ce25f2c2db17c7140c4e34be189ee13845334bdf979e1f4a425c2db10952f7627b8b9a97b705e40bb808f01752f660a888d497af0b5c169885297ab11942af4bd38a1e195a5e8c4730abd18d61488634979f0ad43df455b88ca156a505c46d14151c1e16a829e85f30be4383499785de265a24ec50709392f3612e8ba68c1318241bb45638a1e158a5e5c25d17952e3e1488b8e8ac711cc2b14bcb89f6146a5e4c50f0ac70be42b14095940a06cc04a4acb93ce0ab40f682ce836b06d45654bc7826e279a5e2c3a1092929e6551811b14f12f0e2528ac49783012402584a29543097427d82a302862a82442c4f511092eae09b8baa977f13d42558529092d13161f180c90a3613141bc4bbd943e061209ac07f019204d25ddc4ab0a5214da5c8c1ed172129e61a28a78977313e428c49ef86c627ba5dbc2f305150a8e16981e905452ed60848174976713e42f34bb18a220d8c26d4baf89be12b428b45e787b2145a15dc2b70bce0aea5d6c1a7051a0a0a110c4d109b208824f8c039006a08621aec2b70f3503661ae8394814b0364052488989f227c2442c4ab0a312206444888109522212443c4ad110d2eae17582b109ae27925d4c08b0145086e10d808904412e9e27d8518974b0b9c4cb405b80b6180c1f3432780960c9c0154199858206625d1c4d50885186630c864a916306e44584a05849a281412a49ef8a2227ba053c089014d2e8656a8b9f8ad6192a5cec12302152b2e285824d1596127a59cc0e70215123e273848e909f13ec427436986d200aa0cac1b703290d9e1b3843a9357))) (q (q (ReplayFast.packedGroup 6 0x2472033c4e3045e08c4444856b0c9500de03382f900ca00dc034826d0e4a097447340678a060be4032806904ee019c136872504ba24ca033c06700d20a6a115c3d909c60194035801506d60fbc2818037007200ec29d822b0a86150401a8375123e09e44764035806e00d401c88a704f222a2115c3d909c614141ad806500d600541b583ef0452004c17c80bb0a06005c03486750cda1844313851b0a2e129411583b311160c642b5849d044e06ec465422b87b2138c01b8039045e08ac116856b1126227c446888f04f609dc44c4015802a08a611487270ed61dbc17c86ff0a062b1c33a8627109e08a43b5872705f21bfc12e806500d209b401c803b154e1d9a00acb950aba155c286806700d201ac14d83970e3e005452e455d8aae157428182f9172a1c94376870f0d8213845f645578aba155c12e8b9505f21af22aec55d0e41155e2ab87210d222c54281855705f21bb427082d1130e0bac38746918e4a155e5ca8557146515763ab8b9502fa1b4a2abc50305f20194034826d00ce0a6c2ab855d105d155e03480670536140c17c806504da155c37d855d852224da2abc503158e19b41f8806900ce0a6c17c806504da192449b850d0a060a442ae87148a0708a43868503172a1c2417c86eb0e020974032806904da01ac381870507e60f744a045038a061afa248c2cb13e1005603380150921140e4da870089230bac4f28b5d05090e5e17c801700d212440dd82eb0505080e49c88af04062462114c2290d69088627984e1006a00e401d82190442095c1cb8393088a0f545b38bfa89cf0be40328035007201a427981ed04da0872237c2e10aad08a627382f90452140c336898b08de1bbc3968c250e561cd4293866315360b8436189e10e2111be225846e8a0711bc2228bfb09cd08a635082290cea2842114c06500d6139c1b583f5006a1a841f088b7007625ac1b680391242228c27b850309c214f417c86270c52145c28d848d0ec21bd411486628a0719fc2b28a1088df139c033806500d201ac237836b07ea12ec36484eb0a06206a275c44707c225e2237c4eb0e5a00dc01d84090842139c39a85270e5e2b6c23787288a0712b43a944eb80ca01ac01d803507221a441f944e78e120be437c850309ce1d5c508866d13160fc4366871309d61d2c29786ce89d70be437c89e1105e1b4c2938a9a89cf13ac39987090dce13cc3af84e70daa1b44293882e8dab0be437c82db0e411b4617c86f90a06261c5338713056607b4578455783d2155a275c2f90df21c2439081e50586265412c84eb0ebd1b3e228854e8d9b0b8454046cb93ee27145fd46c58d06189c51746a7931a155228cc4f70a3118ce0f882e7116114e627b8ad489d300fc60b44a98eca12b43b442f980d201ac25d853909d21a9c31982f90a4e019c032806900d6007456287310952281c362873689d313a43538633095a12a42528ac5104d1b2601a803b117e25bc1b8897c89d31b2417c86330d4e019c032806900d60074274806900ce0194035801d05f218cc29386a709762b1441387690d8a281a364c6a70c660be4293806700ca01a403587590d9211bc2228a030cda262c00e89f70ead1b2639e86cb0eaa2f0c17c87590a4e019c032806900d61b22365c2f90eb2149c033806500d201ac25486c98d8a00745fb46c5806e00ec340867f0c4a159429a8a7108421114204465b83e22a3c4f681b91726196a274c4e909ee12b41f0894f17e118ce29c86a710361cd40328039007601a4035882f09760fd41f0863312f91ae622a8bf68d23112c237453980d6019c0328037006a00ec2258409072210d44d083f288df019c01b803b00d631c420442f98d721a4436282f90daa00dc01d86d10812111434886c505f21b3435f86cf0dae139c2a086730c4a11bc36484250a5614e436046c58d961a4401b803b0da2102461d844508961b5436286cd0d86280c36784ed0cea189c60886d28da3019c0358b6108691b2e3488c3b0dad1a4651a86908d8f0ae46044537816a2ddc5c9441f89ce13bc372404b80fa030c55a8c1a803b012c03c801d083e1b1c05a82f300321134613832f037214dc5c946c7803a107c05a82f3089a04240bc441f889a012c03c8019003a0bcc20f86c7009601e4365873908a21cf2365c45508b61d22363c04b00f2113451387450d8e1d34227875a8d8f012c03c844d003a0bcc00c841f82121b1c20f832d16662b12363c28903720cb420f4537849607ac137401d809601e42268a271662007436386d90d960d8c2268a3f0d861b3422186d708a21b2409e89ed05ce1b4436a86cf09fa284425485368d971b1422a86cc8d8f012c03c844d144e1ae42268a27009601e4363845f08b21d244f689a1147e1d54222872d0eb213b40a989dc8d8f1b1c23084590e791b1e3a284570eb5012e2268a27008a012c36386cb134e1d1a365c04b089a289c3638b4d0db226e43a7844f0eb91366024804509b2135412a46c7808a011c2268c0718e6307439d86cb08b61b1a39dc45f08c21cea639c04b008e113420f4c078096011422689a786c6269a5a6c04b008e113422e841f0e9d29ee06b8a7a86930d246034afb86962d3253dc34b077a0fba0acc15915f527e60a0810f14f5175e0e589f884e712b427b84e70a4e27dc3418b9b145218dc13940538bae0a5a027c04f00a6) (ReplayFast.packedGroup 6 0xd8628683cf079a0d8419746f9819e1be226bc10f09ae060a382c0e3160102ce115858301651c0e02481d300f11b4e468814911f119e60a088f88b93172446b814911fd158633c85608a231444369881a8d4f011435342f7920e22bc17b893c8e031c044be833b12e11c061a2833712e5055e0ab8c5e8dff032406888ac8dfb0f841ee883e80230cec008448d891a237237dc04501a601e237cc0c501a2233a369c4ab10f9144636984ad0a21006608a801901e91bde24189408deb1384625430584ae0c1452046f38a162f020d4c90f028224020c7c18f03511bc60a18b3e81ff038407f4113807e044a377c90502922392376c0b10b063122375c8f5086a2412374c0db07e9002608a808d18d6164c00485f506211b9e0a08af2886b10d420586e58af61b8e54c8ac08dc30d3420b86df824a10d236ec59915e90f5e066856d0ae2160c2be8b3f07ae026a052c20f01491b6636c86dd039a070449446dd8db2248c0e289348db3070c0e781cb12491b5e49581c1126d02be0c18a1f015d165e2cb82b68dab046c6224297821a2bd458182968da720bc1f083dd10f11b463c0878700f61de2367c7b70eea05f43df46c9952602620aac15515e5030e1d680c28d871b0c36488bb06de22d2364c37106e625b2361c96b116e0dd44bc420391a20e8c49f41fd838e072c48c4005867a00120fdc20303f607f20aec35107e9004e02280128187030c0ae46c1868621da008c5770a4a004235fc0db06a22d2235ec11d14391ad60758b9c8d570384595413b84e20ad409d46a781aa01e22b0c56112f51a861f083d710011a4640c87f307b21fea33dc907121e1454489467988fe11f44bb45c788b230da2cac2eb0abd15a60e58c668aa7095c353446b88d62602295c50b03e20b9c0dc8a8f0a56281404782548a130b140f38bc689b301d453a410583720412266c0c90b1112fe0718594891700b406589fa87a70bf40c58a1b0b8d0e7e245831d09990d9623181b6864b03940aa8130812b07c454782e709b20252151c5270a5e14b415141ef81862ef425e41058a12128c19280b505e609540f981ef005604145db42df9052200c40789ed0f5d0a8e42489e110f506de54289d903ae06dc19485091782154c20d8c03020e04941b2801307a5031e25f81e90a76138427d825d0a8e19d433686790b9e189c31483f10ad22d9411a8bcb179a0a8c16f8309018e0e7c0e28a788cbf096c5d3465b85720b5c4e3867f0aca151232aca11141229da074c0e902ce04f2009c013142918f60098b5486d3004c1b445538026154a193c013064d18e60098a128993004c264436580260d920eac01303a900ae009802a80f3004c03c4113822631920fec8b303fa246a309c2a5059517fe1298b168bcf004c1aa867a8b93053c4cc45c7822203ea262c4e309891276021849c80170324005458981ca27e22aec04316fd14c615e8530827314ec09c44df89be179a15fc4ef057d088606b82208aaf0cd463a454181aa31da295c2e70cb5140e0628b6e89cf13dc42844bd8186306a16fc2df154112e626a8ad6895300cc5964015964a11fc50f8278800b0dc45be857d013600140068014893b034463742f786e206220aec15d021a038420882f715bd125624a8969029e238a24ac15302a2235a248c2fd129504ee29784bc812b004c09d84d506c60252246c1491201107e0b7810a881302140a38b5e8767184c32a439780262d0a196c4111689061e17d8186863f00b463640fd828203f218ac0c518c10be654e8a9f0f1d0bde2c485ff0162003418f42b7861a0cd418a427982a20612115c02d018615b2114cb5315d61022110c3bd0171081614880f4837703ac0b0863880e301c403784b8833314ac27c831d0956125431e83b0831303245a3406b89be14ac2128ad880d313e4313861107b20622033c839088e207a032c4e503ca096c102403b83ce0adc3834039860e253201bc33f062100d60188a94803326bc0c640178026011c518401580660dc419e8a548027005c00984a90ed9004e0098019002a1ca4399871705f21bbc2708503158e19d43138bcb07ba1cb200cc2f9002a140c01a841f00321b9c36e86df0dc22b1c33a8627175a1b8a00cc2f9002a006437c86f10dda13e45b483dd0de500662818019006e172438e40378a06006427d801516d2172439f83dd0ea1006601a82f900ca01a4136850300721c843af8c01059e066200bc0130a06005c00c87330e4200d437385c70ebd006600b80130a0613ec00c87250e2e138401a86df058e096c6254019802e004c28180190e6e00d437485c70ec900d617c806500d209b42738490803330c4563401785f2004c00a86fd0df21bc437786ed09f2197c36e84e705960882009c01500261c6400a82f900261bc43a084fb0e8613b42818ac704ba19d4313851b07c21cf2009c2f9006e1be41ec84f90dfa13b41ad806500d600541b583ef0452140c00b803900d2004c226803b006a19d430886270762145c18c84a5003212740dd86f70926245201dc03b12d500d627685430a820dd401a401985f2123437a401385f200dc37c83d900ca01ac00a836b07de08a400c8a6d065a004c5fe897a80270be40098065002a02ec46e40378d560194035801506d60fbc114801305f202ec01c83d9045600dc4478891118e02b436b806705ee)) (q (ReplayFast.packedGroup 6 0x36604886131335024e048809308d60b2a050c99b0121024e00d809108e204fc12980a10126035405a816b15ce133c1048b87163607844ec839107f60ffc06c82670d861fca049c09104a6184c1bd4091803610c421982130122084c04984150036094c0a485c905060a9c21b84ea854f2dec38c4283889a108414141498c26084c0498415089a10840a4828393fe1c92109c467012502861088c4f05da0b32049c4330862006c04980a101230114182809114920a0a050c09304a6084c3098a3f0141084e1fc843c8127006c2198431054e011406a8093163a2e245ed8079026e0b32049c01b086610c4153804501aa1c0c353809101262f440bb872f082e084c03c84a10a262912049c0d5047e02ec0498442854f2ed414bc13705950a0e33580790e5d02862af849509d6108422280a084cf260c241847912f5094e00d83550e1622e42318a3e835309dc48c4195926e23e414b88e881fb035c58b401b87f2006a053c0e501f902263be880708b21fea038c2531855006e1b481a9082a0e3c1418267008e10f4075801b014e02241b38ab9054e085c015819500e1099e1ac8739035210541338369050611e41c78b3706c206ec24a86a085070c5c0d4841508620da41c980eb00360a945a58a5b05050e4e0d4841508790c5e1c781a906b210541338739086211e43f98367062e1b0a1c7c1a9082a27ca1b0c5110f010d660d48415072506a6200835906c20e3c1b484eb035226843488901091a052c0a68a4d148e25944bd824500e2092425141a983522684348438f88161c9c39f80ff958216342cc80fe86c30d641af838f059d0d661b482b30a2a175c5ea89a113e60d8422685c906b1175e30985ea8a2b26841f545118cf61cf40a3841504cd09e60628278802b034400a44d3860e175a066c0cd18a5133e0e989d4897703245a2447589ca197a074c08f01d103f608780fc88831384605422b807a08aa0c3c145030d0ff60b2874281ff043407f419d837e067218fc0c9063d0fbe27a8ae281431e343be878108aa02820adc93b120e056c4a340a18efa1e2c31687808117022c05043c585aa1f6a1c9c9a113e60faa1c8c71f0dd50dee23883cd082e05d21b4cbe7059500e601c83c512750d8606b8c3e8007000c529435d8fde1f7c22a87e2864b0214192420d89063142050c20d0141099e4bd8ad3128d0016064800484cb27244e58518849b133c269824c80f3099c132807886b31e2c3c6878909c22f72137c0d714a106061c88141028e240a00dc01b06d1030e20083f90302030c2af872d087908f61ac867c81870604338839303020d74061823d14da0d841bd826e84a705440a688c281870d7406183fd04a60fbc0c0844084a7060433882530302030c1fe835d088329b41bd88bd0a290fbe1c485fe84a70d540c080c304a60fbc1be843a87fb0d740c086d08727060451f40c3830228fc061436186aa30d211ec305144619aa061c23d0186060433840c387d60d740c080c306c20bd4338864486c30d74061818114da094c1bd83610e4e1bfc39e867b072601ec389436185ea2942061c3f9030229b41b0871d06ba0dec0618b190879030e28a844101850e6606580cd12810e56274870f11f50e4e37f87270e0a19ea061c701120222dc478897112f6030c46e439191ee0534488435d82fe06061ca843703020d741aa874086bb0d741af825303020e5448b838f89e60ff41c7426f84de1c1c288848c84df1bbc220897c83030e540c0816704a611a45234181897611a41ae839906be094c1ca8b29187e10dc1c9839106a61cac1298c3f0302108413785150cb90e661ae88cd08ea094c1cc8a0a86bb094c1ca85ff16521d140b4843708d2291c1ae474791f2052c49d474588da0e541298469148e2ca422684210b921c9228ac6ef0da614542464743848a29323a0c4690965136e47c84b995e623a21aec4eb0d221232162c35d0f220b143ec420d89e6083426d4493892625221e2c2fd126d0e564ff83c4872713cc1ca83f707250e661cc84b88e7f241447c85151201124e4938493127d15662ac84da860b08fc3354303860a2904181893689d71e2c3bd84eb0f011cf633d8141035219e428a89048e671ccc486814b11ed1cce0a28a58847b0604129823c8d431e0c3508789095a25f2393c72711d10f161fc83c48e4f23d428a88f0878b10841298b1708da11a41e286910e4e1ccc487473b839627f239cc979128a14544c24733828623720a4c733118a052447b4737954e252239ac25d16c91cce0a18141118519e633c89068e631c24474472f85620b3238cc3f90e311cb60b08b188e57299452f472980162db2393c7250f021dfc227877c8e4b1e2c3c0877d13661dea390c2f90f360b043e446fd84ba096c3c944418dfa11041ec8842830301dc0c046a783c21a9a350c77b07c21e0200dc01b027919763c287830efe1df432e8788843f133c10f46918d221a841ee87f08e3f27d4411471d869a0cc238cc3fd07210e5627983948e2f0bac142471590b612b442c471398421c464d7808c8e1f045c2fc470d9106221c43f4709822a31aa220c6fd10810f161e2844089770d6425d8b7100e61c221e7c3cf10da21c237fc0cf0dfd0d861e6834d06c11c1e383884709562112384c34d1381128e20984a28e0f12b461c450d810a1bb21e7c4ad10e9) (ReplayFast.packedGroup 6 0xa041c980e703760c0c512402b92860d0c24280d1024624dc59c88e9005e01b41ba80b701720f1c49f804300560a0401c818f033726c40fe418f81a223a40178a24805724fc0218989044a250c1a18927072615d42e181af096a124a010c13f017e042c0368047004224ec0a2814f120e23440478b8b14a206cc01540218b6e250c1a180d1027e02fc0858123126e2ce4474802f00da01cc02383750502249c1c980410aea15c44fd85c30b6215f42c9802111a2050c48380e703760c0c0cd40e781a223a401785710afa22bc63180df886e2512010c8e901be0084043808f115e241c5768b0f03ea068448c40df816e00ac112818e817f16dc4a1813f06ea007c075890702860514468893b018202fc1e083c7128224fc1a1804304fa24dc07388e901be00942fc81bd034607f205fc0eb120e050c46880e711d2037c00f85b7128604fc05c80bf01ae2504242834308ee102c58345b7827e16ec2de85b7127624dc5948b0b082a241c00f80df01ce0a040a188e9124e0e4c4688041018217c405f847785ea11da2f8c3c1078e250449f83370e1d030606080d101720f044a045b78b7624ec2de813f128e05440a388d1120e03ac41e8281080222f445780c911d20e4c4a3815111a2051c483808f126e04fc45785f10b6e0c0a2f8c02f127e010c1ba85f1031a28942d78c5d06760cd448c8949159e24f22f8c47907f225122dec5bb04fa24ea2ddc14502a6241c594894686eb047408a8943080223a20cdc13f0336078645e88d083af04fc45e419b8156050c0a8814f0da6241c4a3893b04fa2ca421b89371286046c4a284810319044e1b581e1022624f41ba81d6822707841b5819b07fe044c4a141d7966e22ba089c48103c2078c49b811b03ba246401881d7124e01040de8b37115e03240898349127d066e1b581e103c624dc08d81dd123200c40eb8927032201040de88e90b762dd40cd858f03ea2a5c45780c90cce15ba2ddc1e103c624dc0ee89190b7616f42c985f107fe2dd447445f183c2078c49b811b03ba246401881d7124e01040de806f128617c44a0834301a215d2333c1e100de0d2449f83370be2250232fc36b00de17c2089c33902262d442b988f9027e102c59c42f984260b0417c87c884a7094c36387ec8cbb0ae434a42538572094a1ebc373026900f603e803d019200b41eb8b5085ff053c17f822f015d196e239813a8ca3149c5f046458aca283a229c7a10f3e1ec415c84530cda283c3d644538f3e1ec415c83cb0f660b5c3d4898b07e2276c26387ab08a211543d383650f490f2e3cf87b10f420ae42298a3f0f461e742768271079604b453182d10abd0f2e2298a3f0f460f2c3d887a91746264c3b98c0d0f490f2e3d4842107961e9c21287ae879710741e546418c8605bc53646398c720602237c2b908dd18e6528807089a31554331878908c2200a137c26f00e10fbe4f087ce813b14ac04e4323861a0c8a1f1c54f140e14bc405426b97f619cc31286750c4e13841358bbf07de22145dd804103820f8c08f84d081ab190404e407981aa01e2316c4f517e509860e682608c531c8410945ff8eea1e2c16187788bc3149c53743c58bae0f1417187cc8baf1de416b877687a7043c1e944bf857217821ebc03d07ad02be06280ae87a7052c1e940c78572031a102c1150409044e19c811286230ccc18841c7838e12fa2e8c0dd06aa18e22c4c78b0eee0ae43bc4559842e2e32172c2db05ca1de229bc16f167114ce4b2848512cd14561e083ea87270e4c36b42a98552156205ec3c101790b2615282c88a2300bc01988ee835303445ac4195832a06a4474450d8936311a284c53316810d7e1af89d0800700fc2d685b10b32000c2b844eb81ae2bea26ac4850d8113461a1857287e70d2c1f944cf90ba20ba220c4ab17f6273422044a3889a2602246c5270d950cbe1678938835306a449b402980520cba12dc4f909562f12103c4e504b6079410344718e1a22020f4c1e905a61cd2219c1a7063214da082c6f3020909062938be2827704ec5ca813b17ea206440e84e10482205c3e987fb10121f8c5e7881b0ca22b942a14241974204ea063c2d3018d04ee1208acb103a1efc40f88090fa604ec3f1443192ba23f4206896080d3138c034436189561bd2170c43105c22f5c42542418fc6207c40c84f7103a207c404852f025a04dc3e98bdf0bc2196c1b08445048102ce01e80b285c3217c43582e1109910c6429886b05a6218a1afc4d109aa0d7c5d442fd85fa16221bdc07d045a0dea1e7c143156d0e4e0e181cb124d0e461e7886f10e620ba1c7c07500da0fca1bdc1cb0ba10da603f80851149088611080231455076606e85f0814b0294107802103b10bee5f7893905f624ea0d8c14303610d9e192866716410b1e163881c86c3207c404845b0ff50d6650f8aa2858f1efc1638796862f1b1461b42ed81b62ae2166c083010218a215ac0c50dd90a9e36e85ac8513138427b850885071f34129c2bd0f6d08f6607897e84270be43f641b1818a14320a4c14917be217c15e88548293218442b82b510d1036608480a185e60a22049c0d707e502460d8828880f328f411d401b803610cc2188091008a024c0508b7900f20b3a048c09108c6036404884330862006c0498253092a0f3420b8329047a052420086ea82930f3419484950e0d)))) (q (q (q (ReplayFast.packedGroup 6 0x16cc2a4819f033a2ae448381d708061cc20ebc949123224f45c281f50151067609f893702b625040d181db123200c40de81e301e603e4037807700e60754493804101a227ec2d9819f129206741c68aa6833f08344a2419d926e078c07980f903b62464018806f00ee01cc0ea89270082056c4a080d1037a068c2b78549027e067c4fe819d058207d419741a3821e047447c86e11285056e0798077096624dc0ed81e301e6232439b893d01f22524037807700e60754493839b07ea0dac0ad893f061a295c190415b926e078c07988c903b601dc03785d5128a1cdc323894708f2205207cc949068a0d044a088c9127903ce49b81db123200c4037807700e60754493804103c6252445780f902b603cc4a3816f02d205c447c890711a2068c1a2834706820cec4a08943127a24fc20980cc834703240de806f00ee15b4111831f0b0625041b586f107360fb2079c937115e03240ed8919006201bc03b807303aa249c02081e3129206f409f81bb128603cc1a0893d07fe23a40d1890701c60fdc4a284791601068e1fb808081e704fc0de893703c62524037807700e60754493804103b6246401888af019206ec4a180f902b60b444fd856f16a227f42c985ab143211e44a280f3120e05841fd81a191f213a447440f3915e01fc57783fb11d2038c07982bb025d056e087827d11f103e645780c903b62464018806f00ee01cc0ea8927032201040f18949037a04fc49d81a111a203e447c816d02be251c483807f0376250c0fc81d7022a23a41ff893d034615e42d283fb128a16e40ad41f9868a0d0419d8941127a24fc1de830f082e2cea0ebc1a111a2032449380410ada0c7c5a8857706d611fc0d6894114f6124a0ddc11d068e11f45a840f9827e06f4037807700e607540f181db1232249c0c888af1276068446880c91292043c07c89431612167c0d9c101154a103448381af82ce251a07cc10f01f222bc06481e3129201bc03b807303aa249c0ed81bd09b62464018804107fe24f41a089fb0b3e2a9432c8906834722bc03f80c90b220fec4a241a18192249c03e81d10b0e1704497419b87f623a20adc90702b604c20c7c0c506b209e20bdc5b1052610ba0bbc00b030904f609e858682eb100c49e413d944210aa089c1131291042e1ff8ac111d103c60bb817515c2090c124838a81d32cdc46840e7873201fc1b98ab10135037e0408906819b0eec532408f811e16ba060c93d07fe23a205cc2fb0ef102de06880c51282004c468408384fa09fc59a80c112750206010800b010624ec04088f9016e02e413f8b350183249c468824b0466114a05ccb4b082e09fc24984a113be1e1205bc021010223e44a2800b1286120405b827f13be1e0205bc13b0d69020601086590101020e010865911d209f447c86e30105023e2c78ac08107002c010827d11f21964041408191d2002c579402180420204309830281072bd4474408180422514005877902d2251c23c87e2804300e43db8039004224e410987ed159a0af43e64021801600e414b8778801704fc01086790da6039c47c814d128e2e0c4a0806d011e030401f874706ea225c44a80b70016037c4a286f7144a02e40c680cd115e16bc2d983731432180457c809b07ce0fa4272808301022ee427c8b9e81bf008447c8679029a027e21b89468017008447c814d128e19e421b80b7027e008433c86d311f205344a38b83128201b404780c1007e196447480e1182a008447c813f0cf21b4c0a68947011e030405b817d0172251432c88e901c222bc1468b83128201b40a58897112a027c1598309001617a204fc0210e8e1b4c05b80cd11f204fc33c814d128e023c060817d0172196447480e1115e2e0c4a0837300da225c44a8939013e164c5cc409f8afe180404f83e707d2026c0fc84f901061222066c1c504f6249a005c37300162e6430a859307ce0fa42bf84f9019a026c27282cc817300840eb86d2816f04fc01086d30172008447c814d128e1b4c09f867901ce037c05b83030e8e0a9407488e901c210dc4a2893717062504036808f018200fc1ba8373182a0e4c14783fd01e22cf206fc0210cf21b4c47c814d128e2e0c37b80de81cf00b405cc8bd115d02de09f802111f205344a386d30cf2023c0608375126e2e0c4a0806d007e1b5448c8a2513620e4a036c343066e0cf44a1893f127a0f1c2098a64804304fc010894702a2051c0a988d1120e24ec07b80eb04fa023c4748937027a0a9449c830304ea1eda010c5b7128601b448380b90b6e250c010840b083224fc07b88e9005e02fc19c804306ea02dc2b940bf81a203240628941115e236446840b7816e24dc0cd8392816f048c13f8927038a2ccc4a4406d8b6e250c0108419127e0ce4021840b027e0dd40a1814511a224ec13e806d016e23a42028407128a24f424080330ae603240608087115d02de4a18339008602dc0bd8708816f250c19c807581c62c1a036c2810725008605f813f021601d4010894100da024e1e0809280db16dc4a18021128202dc09f8b39017e042c09188e9096e23440628143029e241c49d8281072601b405cc48101bd02de19f8339127a24fc1878aba80db24dc0178375005727ec5128593040a285a010c13f167223a401780bf0216048c2db894306ea034424283430042008c01584b711a2050c0a789071276) (ReplayFast.packedGroup 6 0x92a014c10f154900861a7850d093600a200ac30b006d000e206847b0d810006010801511d200044a18003120e00c414681bd027e00e401e894702c623e40ca80e103ba14244a4403d8006241c0008081004200c41468039002a23a40178943023e06f4037813f08fa1c6c01e815f11a203140c585b10b6615c457e8343127a25041c1815c807b00044a1847d089a0084018828d007223e420689a310cd008600a88e9006200044a1811f0006241c09f816102d2059447c894711a2103423e80c5145a1aaa00ac003120e01cc2f140018006241c00088f900620a34010800d87f623a4004c13f15e50006370800080070034001800100de00241c48945002a11e43238946802b00340018009070a24f4019803d11a2031425b8031023600040de813f02762d44205833f168a250c20b88f8801300f446880c50062046c00680030002250400a894106d606f437b8485128a250c1c6893d067a0fec00488e8802b04ec20580c5010a00545a28947083223e201ec031023600340018001051a06f4037813f078613cc2758941009e00f457083c70792251c045847f06061f8a027c0d107020dfc4a2893d090600cc19e86a316a100f605a800100620a3403b8a7d048e142c06c833080470e241c68941035224f2006c00306d600c4146813f115e01fc006811b031215e450c85a50b5e26b401c816b11f20394098400d91a212dc457800306d6000401881bd00de04fc08d83cf026a0c7c1cd83db07e62502001c001006201bc03b813f001a12dc468811b00060fb4374839b077622bc59f8947031e161423c847d128a250c1fd804e8007031408d81bd00de01dc4a0805b0046000c1cd8aa30b0e160c2b885ad005e00cc0cf817511d1008e01e88ae8007250408d80850152028c011832b0816000c47c8419082e251c4a18561027a2c92001c0c50236039452980030b3e23845618939042e246202dc33d069224f2006c00114f6250459b88af006206f409f805b08fe251c0b6800c80b72cdc08d8a7b115e0e640168941026a1a8c5a883df1031013e62a88e8801b23e403682228003013c483800d127e010c018828d037a01bc03b813f02360004457802d0192016c05d88d10182250419b822313fa23e40b58038818304fc03b806f037a00c449f800d009e241c00088af00b602ec46880c9005a010c5b5894701d225240ee891901820324016811b16a227ec23e859312862c3c0cd40e98062046c021828d037a04fc19d81bb13fa250c01c83fb02d6068205dc0c9005a046c07480bb128103a619b803c8177010c1f6839b1546161c2b8855d0175016e00088af019200b402780310236241c006893f037a01bc03b813f128a016c46880e912820fb41cd83cf1546161c498865f1291016e00088af0192013c483807f0062046c49f805b11f2055c17e894702e224ea02dc001115e0324016804f0062046c483893f00860a340de813f02da05ac4a3803908f227f409a833b0225000602d800081d3067c50f8b2280b700c408d804f120e003449f8043037a01bc03b813f0baa2cdc1af894111a21be409d8337164612142c389430ae20fec1fb851080032514018811b009e241c006893f008606f403b813f17d223044a086f7066e03440cf8b510b5a1694000404f8102013c006893f00de2ae402d40c1867202ee19a894301230fdc49e405b915e23e409f80c90122251c0b4805b081e250c1fd84b88123032401688f9006206f409f841100b6059446883ad167e161c2ce855d0d56068a02dc03111f20a3409f803909ad013e006893f00620a34037813f02be05840b188d10072251c08d83ad157222bc03e82b4801b24fc018828d037a04fc1b5805b128a003408d804f120e057c0b0816311a200e44a380c5075a11e455b8865012222bc1e683851279013e018811b128a0dac14681bd027e013c05d84790902251c4a1816f007212a438980c0817704fc09a8185115e16b42d985830c02024449e88c912822c8c59788d102da251a048c04300660cd45a8404f825a034406480bf128222bc1be843e801b016c4a2836b127e00c409f88f90222020448380e50122251c23c841102ae04d4196800d115e03440278941073603c2048c13f00620a341b5894511f20444040890701d223440378171127600e417e84cd01a222bc4a080870782024405d40e991f206f406280e9014e2aac5a2859b07361bdc50c84a9031224f435f88ae81d323e40728043037a103c4a184a9127a042c1ff858d11d2160c1ca831b1545016e07488af06d624fc01881bd0236032402d8941070612a449e405b819200b449f8043027e0cdc18f883b120e160c079805b167e11fc0d788d081e724fc10183a1035d03a61b5893f00620e241c68941127a046c06881bd095100c60de807300de01dc09f893703aa076c0f18927123225240c880f301f2056c4a0819d127e03a41b58031071a24f439b830d062617dc2f785c30a4a06ac190822507362b8410140319282034448c8031124e01040eb40e9928203440f180f903b62464018806f00ee01cc0ea8927008206f407481d7928a1bdc1ba8b5081d306f40378ab9120e03a408e81150347066c4a140e981a200c4020856d0b0631a4074419d926e056c4a080d103c603cc07c81db123200c4037807700e607544938041037a04fc0d189fb0ade)) (q (ReplayFast.packedGroup 6 0x37a014c00d120e02040068907001600045b989410f02008e23f809e801b000400680c9018a008a006c00100161e0400189430062251437b83550006250c006812d00620ffc49e89450052234404280010dee00d459c88f906ce0c941cd85ab0afe17ac2c888c1115d00d6018894508f2251c00189430052234404283750016102c20a85a911f100c6001894307f60032014c00d0006250c1fd80291282000c4a1800106ea002c4a286f707ae22bc1ff8aaf127a0e6c19e836f0b6900a60018943025a00041aa88ab01260fec21f400d91d2038c046858d0b4a0004006807f010a008e0f088ae801b002c098400380060004005878880070034001800b00021e0405c8481084a251401188e90dca23e405f80290e2609f418140238002002c3c08481080a2512006c00106ea002c00688af005a032401187810d0a03dc3c48425085223e408083750016167c2cc89fb0b5a06f40c18295024e24da011c8e90006002c00087810d0a1e2424084250852251437288f900460234014c437120d008e00688af019200b41ba800b0b26163c4fd85af037a060c14a893702460a6a006c00b00021e0424284811282251446485590baa0d5c39b87828007251c23e800b0f02000600688d1000625042758001128600a447c800d11a200c44838167128e103423e8023115e032409f893f06721af2018c00d11a2000c4a080d7004622bc064802d009e28640008943005223e4087803f027e03940c4836b14f624fc19c840f162212ec2cf859908fa27ec2d68947030605c41e082fb17f2252401a81c5123200f449340038046013c50c8001128600a447c800d11a204fc018890705ee1354001840b081e251c57f893e806300044a18343090a008c45780c9005223e400688d1027e059c4a3840d0d79008e0008943004625042428030804700344688023081600044a1802911f210344a3840f127e2bfc49e804f0b7e29ec515801586d60052018c031004700344688b37006e168c30d8001128600a447c810f027e008c48384d5128223241c4893d128a0cfc240842a804700dc2d1861b0b3e00044a1802911f2043c01f800d11a2059c0408947004611f402c842a809f166c01bc001128600a447c810f001a234409f81b2800300a447c810f001a234409f80510002250423f894702ce241c07280370b3603ea01bc05100021bdc4a283fb0b1e003446880510002250423f894702ce01b4483400180a200a447c800d11a2000409f8013025204ac474893701c200dc01c8af50b42166c2cc85dd0b1e16b462d8af71866246449c8c4d115d00de474802911f20034468816502e2241c4a38479128a00dc53d836b071222bc0c4804f0af900de01488f9000204fc49f84110af62acc2cd827504ee286449c8919006e0692028c02911f200344688001027e015c4a08013025204ac4748af5005223e447480e1126e003446880d70b3616642c785ad15ee24e402d8051019222bc037808d120d01be014800d11a204fc0b285fb0072065202dc02911f2038400688d107a62d3c49d8165120d015e01488f900ae23a4068810f011e05da02bc0d1005223e400688d100ae251c0b3890700622d1202bc057120e0fec0404057825200a447c810f027e015c457813506e20ffc49e4057805223e400688d10002034c37d863d06a624fc49e84110db60f440534029801a2344000816d128e00a4474812100b602dc009894108fe0fec4a2805701a61bec31e833306a624fc49e83a1061a0dbc1f386170be60c4202bc00d11a205b44a3815f120e05ac01488e900b604840008013128211fc1fd8945016e24ec09f88af07ae0dcc07380570312003c2be85790b0228641ff85f30b4a180c2f285af127a04cc1f38449030e0c4c14e83a5073a04e202dc943001a23440b6894708fa042409d4029801a2344076802901a203244a088af010e08a40008125016d00a6014800d11a204540b6894702d6000409f8c21030a00e423e847f0246250c009894080530034468815f0e22241a006c13f018a00a4483805b01020fec474806f00ee251c00688f902c20bec61087e30b5a11fc2c1894116e622bc59f839b0abe0d7203bc06f0052241c02d808107f623a4062813f165205a447c82fb054e3082037c029120e016c04083fb11d204fc037840b00ee2ca437288f880ef01bc2058029120e016c04083fb11d2045406280ab027e251c03b88f902f215ec2cd8599143216b40c2847f059225040fa8b7318ae22ba03bc10900df016c01489070276003447c816102c6020c4a3803902fe1f8422887ee801b00a44838081001a016e01489070102027c4a1811d08fa09e42d88a2100de0d0c02d406f9286047423e82790b6228842d78a190b5a160c014890701021114062813f112e22544a08b73115e01f404d809903de2cfc27881e50a0a182419f805b885600c6205813a805300c447c813f0052166c2d383248063016c0b78031025a101421e405b806204b405580f702e500c60188085018a04fc47480e300b623e4036858d0b1e10242d285af128e04bc610816f0a4101b604688e880b723a402d8c550b35016e09f8028809f04fc2ce8028806304fc28185870b3a00c401488f8807b064c01bc1f5042e2bbc457403180620a0401885030b0616b4062813f04fe24dc01c811b030500c6055845305e6) (ReplayFast.packedGroup 6 0xb5c3e783dd0fa5028661b8a07011501be0378bf1186e0b5c3eb406f803a01bc1ee83d9074e1f4c3f9879703d2195c229406f88fe1fea032c4f700ca00a416e8c2d0b8e148c04f87fb09ee00a416e8555089a276c2e381b7102d019603282e9027e27a4037802280cb102c612813a806b27bc3e7401d814200742528ac50e3d0076272825f0a32192c4c58065185a00a4054801d006a27843eb40a9939e027a032c06509ca097c28c864b1316193c4e1801d01620b7401480a9016e26dc3e740b785ba00a416884f7020a0f8c226854d08d61f543108433092d02c603284e504be1464325898b0c9a159400e8265186e14bc535881d08b201bc01480a9983e0fba032c4e504be1464325898b0b9619342e284f70a7a114c16d8be503ca29fc329823713b6147424483ab015201941038151032206fc59f858b035902a6272825f0a3202a4325898b08a60b6c5f28653034e172c27b81e5046e29fc29e851d09120eac16080b113b21eea058c9db0f8502a6325898b08a6029e5f2852f00de2022051c0870bc227644014035806a00740514035814e07d401a84ab094a0b14054865101572b1441540a9958a022a053c1f501520be405340a983ea0b9c01a40a783ea00d425584a509ca13dc562882b0ca22e6c16e844d130200a2051c4e504be1464293864f0c4a30a43da84e504be149c13282d105ba00a428c864b1316128c5f84091901a028c40780910fc1028e04f880c813b02744094091902602443e880a305ea204a048c811012219cc31282eb0f7a0a445dd86431015028e2298b8f0f7902860fa8034813f202404ec06f0cfe159440887e101232b1c3de406f9022024404e8c37089a278c3e8809f08a61a6c34e806f0fc1027e04f809d813a17844fb409d813a024204fc091186e276c22a880b020a1fe204ec44d13c61f4416b87e08137111c24683e109c613dc315864b090e146c28b8347023a033c0e68a8c8127203403d87e0812300a40be87e0811b1094046408f87d625ea046c44f136500d612f803481171f5416b87e6810f198c4ed882881071c543e3408183921c2200ec4f7003901de0848bb680df1384063806d0c9a120c5e5406d85721912035cc1f08a501862528ac508a500a63c580610f1a1e1c035866d13161e245f8806f00c21e343c3878b00d619b44c587890cc60b445f880770f0a13dc036877109de19d431380810052114a040c0770f0a1e2c030878d0f0e01b43b8806b0cea189c23a84a5150a020203bc0610f1a1e2c035866d1316276c03682e50bae114c1678ba480df1dfc228878080db1e1c03784530f1601ac336898b0cea189c030878d09c213dc03689db138e1e142978989158a1dfc19484a50efa145c1ec86570ef501b6030878d00da175a037c06d0eee1e2c035866d07e201843c686cd0ee901b63c380770f1601ac336898b00c21e34036863300de114a036c07700da1de40f6878b00d619b44c586750c7e18dc030878d0f0a0a8c4ed8be505a2114c3c184a713a6123c0d38197049a087203bc78b00c21e3412b80770f0a13f42ff878706c21e2203bc09d0f1601ac336898b00c21e34037c2e504821e22036c77903da01b43c5806b0cda262c030878d00de114c5f282a300ee0854108820f055e086c4d480818efa11543c0407780de114c3bc878704ba0002037c8bd00da1e2c03586750c4e18fc030878d0a560b9c5d28785054608443c3825109c21df412d878880db1e2c035866d07e2262c030878d00da1ddc3bc8589098d01b63c580610f1a01ac336898b00da114c53f877880db1e2c030878d00d619b44c58a070a561e12035c7870ef22b1c3ba40618da211a40304063860e1cea030c6d100c211943bf40618f121e0c3be878100d61e1a005c00b0ba1017e00585e680bb002c1cb404980161322023c4ab145101161d48b9e803b1544325853880171adc00586bb0d5a007434380450d2a0b7461b867f0aca2b1c3464045803a1a1c00586bb08b21a9200ec045025a007409b868e803b1a5435684e100161aec02f805d00c2018c23784bf003a1a2a022c00b0d761ab427b84e100be01740248045008e0184031869500da1a3c32e82d708de1a2c17980a1003a092c146855280db0ba4534400b8d5a1a54036800b08a501b635989eb0d5212ac34a8c410d1213d402480450a1e07ac127825504ae0bbc1b0865d0d1d002e02e8061044a0974005405b97b22582027c0ad009d016612c879880af1bf4229405185060b0c15c87b4809f30bc1d9804b89f20d6c1ec83b4808313b4280853b088e115450886750cda181c308898b134a28ec3188a730a9e012c118851d0ad500f608d80cf0ad100de484814712a100d6134800080630a7c2a14029941a06e428581b503e60c9c083828a804704ec3c0400d8b2e03ba005c26d0001000e0208a4e800300344838001088a0202000c9450006250c006890707f623a40008941005222bc064837500160fdc49e837100461ca2000c0350062002c000844b0ef500d6001894306d600d407e88d0806b00c401488af001a241c00189430002002c01a88f916522c64075883d128e102c49f83ad167e161c2f68557012100d601488af00fa000c4a1803107f623a422283d50192002c44b889507ee10b456086e50d9224f42c684f106da160c05884bd089e19a460c4031801a))) (q (q (ReplayFast.packedGroup 6 0x10c08e840b027e05bc35e806312aa290c49c8491009227f40e78962805b0d0c0278abb12b5004646a84b712960c0c000889d1136025c035813f028626fc02d890b01d62c2c4ae806d125a0dec0fa81fb002225645ae8073034900461bd820103ee08b401681cb0236033c19c804b0456292c05985db084a004460583af008901b6000811b00fa0bfc140895480d701f404b80010236033c0c180af0b5e08b450c892d013207d40c981fa80d30cfc19c847d12ae25644b0838307760faa033c0d1019e03144ad893900cb235459b83c309e60df410583b904762b8202fc27f1259013e19c833f12b20c3c4ab404b80860ce401e401783be005a003c02f08562c1c30f86231442001c2c785b113f603d4147818c802f0d4406e80168083074c02f403b8a2a02f41e0838700f100c60138b04804701043e9802308a61efc138881d02922064270803105a61f8a011c03b0f2e01040a487bf0fa6206440e804b0046283c33683f10fc60b54150812d17a61fcc5ff801a809720743df881900ce207a011c7810ac6008a01dc0410fa61efc138881d009600a44ca866d07e200ec3f1404b809e207c0258445103204ec5ca8473003627cc3f9404f80821f4c40e804f1031012e02087d303ce1efc40e881909c214c415f866d07e2012c40f804f85121f8a025c0410f7e1f4c3f182d50c921e0403680228083010440f80d5103a1f8c40c8041103e1efc56386750c4e213c17586430cc22052020c8190fc6207401a87be803b015c3f4401b809601ac27c806509c6006c41c88350fda007434186270a2e30bc22984a5095602aa00dc04f00361f1c01a87ea8037013c035804100d20b1c00d406988aa111c246404180d6013c0fa80410f7e01ac02781f50082019e01a87e28037013c03584f900ca138c1b58b9b08c2116c0148091083a0fac00d895a809f012c41b806b00ce2fec33a862709be2092025c04b0d621abc41a806f089a01ac1ad84f900ca138c02783cb08ca203c034860d0c22182c30285650c5e192c28b851b08da206c014844702fa121c2a38379098a109c21181ff04c101a6226835b09f20ec418c831d131220a2027c04f08ca203a027c53b089a0d6c27c84e3009e20a41cf831d0762183c30589c30c9613fc113851a809f113428380690cea284440d404b86d60fac037806500960f2c027881d08ca030c408842512ed013e226806b06b613e403284e3009e02342238a111366110433a84290c0e1844313837707622ebc19185fd056d013e032806b0a1e11341ad84651012066440b80690cea264415989970291012e037806b009e01dc226806b0cb600a4056804b0c16192c26f881480ef195403b404f80de013c03bc46d0051013e037844d00d6013c3f6406f94da01dc1b583eb00d60194037881b00f61faa037c40b00de207434f881704d611142ad406f89c601bc2108087095614a45d9864f0c4a14d2043c82b142219d431384df104101be1ad84f909c6106c18c806f1056284433a8611076220ac508866d08ae00a45e4845317ea11f43ea88a10a7d01be294806e80ef0dac1f5806b06b60194061807714da021c0498808810f021c227845d0045021e0cc8975084a205a03bc36b00d60194407881b089e023a037c4e3095618b430c8bb280db158c1e5406b900a1f7c035806d100e01bc27d8a27079501be401806f095a1ff2037c7df00ca2da43ca84e300da201c28b864d0aca264415982b917221f3a036c0350f7501ae226880300ca1fec50884470cee159c602844d0d321a5c3fc846508ce1fec40380290136262c61b8a0715060b8c3ff84530a561f3a032c36b0d2101863ef8035958e271400ec01d09ee0184229803500d60b4416e82d7005201b405a80650f2201bc0f582511386095c3278bb113de13744de406d806a01ac16e802901520b5c16887cf094602ea035c4f7138e14bc04f403580c2114c01a856500d62b1c50782b305722e943da406b80c2114c03582dd05ae00a44f08c1f011501ae030845300d60e6c616802900ee0282035c9db00c2114c40289ed1055018601a899d014e018403586490f7600d4035806d017229fa035c06b014e018416d80b10f9d01ae053806105b613dc4f084d080c30b6c1b28086806b01ac05d844d13c601841cd806b017600d432685cd09ee00a416e866313b6271c05b845304ba2f2c2618235034e028a05bc02908be0e6c11282de80c301ac05d80350c9a13dc05b8bcb00c2114c17384a300520b7461689db0ffd02ee27b8a7f186e153c22982d105ba0a8c0f8852b0bbe2a3a05bc4e3089a02dc61689e3005101ae27b863b00de01ac04582d70aaa113401a864d0142018427184e1016e02e622a881c816f28fc3f840618a2e2f2c03040a193b613dc2aa87ff08aa205a045c7cf185a00a405882db08a601dc04580a0816313dc2aa808b88aa1f4a035c63b00de13dc0358555089a276c04584f7138e147c4ed83650161022e0db87d480df007427b854b012214bc4e789c70a9e2f9416882d7078a113422987910f9e04140f583630932022a01ac5cd09ee152c1ea806500de024429789cf138e2f9416b83c5006a114a037c4f700de01ac2aa80b7089a06da035c54b05b601ac1e240b780de13dc4ed89c70faa147c058c9a1133611140968a61105501be03780b113b61ffc1ee88168163) (ReplayFast.packedGroup 6 0x344b0800512b6000c47e814d08fe1e02006c019001a00144ad800311fa003c47580e1021a00bc009813f137e052c5bc8a4d12aa00041e380ef12b2164c24e81c1039624b413d894a8033000c47e800f003223aa006c00d000a256c00188fd001e23ac070810d01a200844df801e8043000c47e800f11d6034411280e1021a00fc077801f0b26163c0a585d30b5e25540c6823f048a000449681c1182a0f94131401f81de26bc61040198dce242a006c00f11d6000c47e8af302fa008a002c00d12160d5400c85d5116601fc00188fd001e23ac070810d0282001200cc00d1216257c007802308f2258400188fd028200a4005801912960bf44aa817111aa0554475401986aa0034007890b000623f40a088eb025610d2006c00d1706005e00189bf0027003c475800315e623f2006c00d00462dcc4598961000623f400788eb01c204340098017029a256422780ef0b1a160c59f88d5089629ea00bc00311fa053400786e511d5004e00188fd029a003c47584110dc900360068960800f0c1412280070001003e202895f0802003a008c0cd12ad003e4ae84810045000e011800f0006258423f847d12b625741aa86de801f000c4b0800f12ba11f4011400f80062584007895b08fe008a007c00f019e0324062893900ca22ca007c00312c2003c23c83f912bd003e0078109024a000c4b0878117b2054c0a3801312aa242c0de840104fa2c744758303164d003e20b89590006258419a895707ee00364af84790045002e06480671165001e0e0892c800b2d7c07740038096001c002800b12ba290c240895f00d2004451c827d12162554007800d0246047446a808505fe24e400b804912ae258c019802702b2161c001805e8023002c4ae811d000a290c025894b00220064485801f02de05b44aa84b711aa12440428183056a0bfc2d8839b12721d8c4b18beb0e462e0200fc01100510066002800b12ba120421b895e80230014005895d0902257c21b8007027e2ce4002817d0016290c4ae848112be01a4485814311aa236401d88b30d260042005c005000e012c594890b0016310c0b6803d11d62c2c4ac8025003e010c00c894b005205f40a281c712aa246c1408541172e0e4c4b1833b0e110066005816d1652013a005cb291216012c46a8143010a1b844ac840111d600bc08a801904fa255417f89390016256c19b8b230b0e2d2c13f8963000624b200cc6e112b22ca448588d502860494015895502de00a2002c007003225640028a3904fa242c4aa8021007a23540168115080223aa016c315004f08cc02f4021800e001451c890b001e09f44aa804b12ba04740c285ad0b06003446a808503a2017a006c16d0051001600c8959000e012c4a5811b004e25740168021078e05b457f8221155e2ce44ab895b116600340268004804300644ac802712ba00b44a5811b000e012c25b88d5001a048459c8537162604fc4aa890b030a124418a85b1044a08cc2ec892d053200844b140279296046c00c8959000e012c0928b29121600c40c285ad0b0600f446a8315154608941cd871d1676009c41e841f055a19041708954807b0d340b68b05004e2c2a018cb2912160d34003813f02862c2c01888d48033010c00c8b2912161004475802f0082252c022813f0286051458588d512aa009400f8541000200f4269833b146e2e5c4b1404580322ca4485840111d6038c0258b0080830064594890b080223ac071804b001e2c02015c0851296124408d81b1015e0bfc1d182331272256c020892c8033001c025895d023a00640908b390a6e2c4c09f816d12aa242c0c288d50b5a16c418a85830bb208bc1198c69127224b44ad827f0092252c248829912c500664ae83390086001c02588eb001a28e44858705001f0514035400d91d62574017894b023a00ac4a5811d038624b41408955092206340bd8018800f012c2058415083225744ac811d00860ce407b88eb005e00344a5800f000e22cc02285730856015430f828f15d101164ae833900860474521848112be004401d804511aa0dac1c18b5b12ae15f42f98b5680232574521894b11d6047400080110396122c5c18593157a242a022c94b11d600bc4ae81d912c62fac0e78a8c800f00344a580f711d600bc20a895d0832256419c8043023a102c02580071486120446c895f11aa0e245b9890b01c6050c031893903b22fac08c4007929623ac4ae8339023a102c003400f801a03dc475802f0096040c022400d81ee23ac20a895d0832256419c811d0816012c006810900b60174485827d12aa10dc4af8b0d0856053c583861d11aa003c2928c59155d017602d80f711d610544ae841912b20ce4205807480b7003407b841512ba10644ac8339008604740258a43090223644af88d507122dcc485808500b6000417f806a80b7048c06d805d12c623ac05280811235003609180f711d610544ae841912b20ce4021811d0816012c02d813f02c605bc0b6890b12aa23541b486bd01c60bfc5218939002e01244ab8963001a1c24257811880b722cc20a80231486016c027c04f00d709f44aa405b824603dc475802f082a257420c895906720474025827d1706255413f88d5125a053c03e81d105fe161c49c80030092258a027c90b028a00a2025c0d1019203144ad88b311b22352022c94b082a257420c89590672)) (q (ReplayFast.packedGroup 5 0x267c00a802903da005c038802301ee000c006801b0ac1000e00a8005133e00a400b807104fa0a94001800b003e00dc004802304ea11644794017854a22f4018401583da0aac15982b1000a267c0148009002e0054229852b012a00bc226843b088a00e441b87ef107220b441982910066151201cc45900450056112801514a22de401d8add00721fbc3f686510fd5005e00281ed05560acc4cf8029002e11340178453187a2a0c33f85650076283c337402f801214ac01d802f106e1fbc41c882d10660a4450780338a522aa2017c02f0fda20d44158291008d00be27b84e1005d005e24a8028802b089400b8014801b00345b98c12800b001406a402d970e09a456489d71171004e1ee84570769001600281ed0026279c00982f1007a00ec1128a891756008c0618163006600fc0168533045e00041048a010e2d00fe1c78ad105360a12009c0231512001401d803d018608940148595150e10e421b823d07d60e3c2798b630552004a002c225000900f61758bd48077236c00e8137159500de4a8803702a22c74469403382ce2932018cb1d001500be5cd86650a5a14ac414402d91be121446e402b88b2123200ec0090596007400140278fd60974229402584de0602010c2cf0c52000a00fc8390fde0b0c00440198032008a00ec2530fb20b0c3e64019827e006200dc3cd082e01c200cc4570111005e01482d908a5005617287ee8027172452687328023006c3ee400f80361fd2006c38b05d9002e0078219001626c407b82868017003c10f821903ea26c424f84b10db2002c238800d00260e42005c0010006254c45f88f5001600440658117157e014a009c2c300050046001827511e9003e0f682ab04fa26ec5d2802915ba18e2006c083099d002e000830112a500260118009001600a2004c7c900122ab400640098f8a1eec00487cb00461f043e386b913962eba006c2cb00a2000a004c0090f89002e0be87b680131b3c5ca801b18461ee2003c7f7003620c2002c2690002114c02b80590039000e0058017000a2574003800308fa2582001c007000a00244ac8a43000a257400188fd081e2e0c485800f11d6000c00688fc8013001c002800f11d6000c47e800914862e0c485800d82821b92004c3c7000a257400188fd001e23ac070810d08162bfc4ab80ef0b2617d452180d7069628ac00a83ec800f001c00188fd001e03fc4754007800a257400188fd001e23ac070810d007e102c218840f12b203bc2c98007163e2bf4008895a800f000c47e800f11d60384580800512ba000c47e840f12b210c409f89bf0282052c1e3890b12aa001c5264005801e23ac00188fd0012) (q (ReplayFast.packedGroup 3 0x5417384e705a2267c014800908a6008c00c8003001a26ac2e385130d06173c3088007015a004c1ee84cb09820edc11c83170632069c25284a0800f018440240038012114c003800f0c6a0042000c001000a267c00a82e705a200a401d80030012114c011800d04ce05f422287ed00561faa001c03b0006001400a82e705a2267c014844d0012114c011809d0016003641b87ef0c6a20e2005c5c70d0218940058035131e20d2005c7ed0fd609cc3f24001800a005417382d107aa00ec00583bf08a600b4000825d004e1fbc54887e480170d8c21d899f00520054173802500060d8c225844309b22a2a001c4631336) (ReplayFast.packedGroup 0 0x3a008401d80050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18128 : (runProg 6 (evenMask 217) (s18128,get4 s18128 0) p18128).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h64 h78 h91 h96 h106 h109 h112 h120 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u128 := (R (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) u126 126)
  have good : Claims4 f s18128 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4855 u14 14) u78 78) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1092,(R u122 (R u106 Z2178 106) 122),Z3647⟩,⟨⟨(R u1 Z181 1),(R (R (R Z5858 u114 114) u120 120) u126 126),(R u1 Z181 1),(R u1 Z181 1)⟩,(R u91 Z1384 91),(R u16 Z2467 16),Z3883⟩,⟨⟨(R Z518 u27 27),(R (R Z7282 u64 64) u128 128),(R Z518 u27 27),(R Z518 u27 27)⟩,Z1617,(R u53 Z2820 53),(R (R Z4262 u90 90) u96 96)⟩,⟨⟨(R u16 Z778 16),(R (R Z7847 u64 64) u128 128),(R u16 Z778 16),(R u16 Z778 16)⟩,Z1959,Z3380,(R (R (R Z4744 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4889 u14 14) u78 78) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1127,Z2242,Z3727⟩,⟨⟨(R Z275 u78 78),Z6653,(R Z275 u78 78),(R Z275 u78 78)⟩,Z1470,(R (R Z2663 u113 113) u123 123),(R (R (R Z4022 u14 14) u78 78) u112 112)⟩,⟨⟨(R u68 Z574 68),(R (R Z7556 u64 64) u128 128),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1788,(R u57 Z2926 57),(R (R Z4454 u96 96) u120 120)⟩,⟨(R Z911 u90 90),Z1982,Z3428,(R (R (R Z4771 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4995 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1165,(R (R u109 (R Z2346 u105 105) 109) u125 125),Z3801⟩,⟨⟨Z334,(R (R Z6900 u64 64) u128 128),Z334,Z334⟩,Z1511,(R u53 Z2724 53),(R Z4070 u96 96)⟩,⟨⟨(R u16 Z706 16),(R (R Z7677 u64 64) u128 128),(R u16 Z706 16),(R u16 Z706 16)⟩,(R u4 Z1834 4),(R (R Z3179 u58 58) u64 64),(R Z4538 u120 120)⟩,⟨(R u4 Z976 4),Z2012,Z3501,(R (R (R (R Z4793 u14 14) u78 78) u90 90) u114 114)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5570 u112 112) u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,Z1203,Z2421,Z3860⟩,⟨⟨(R u1 Z389 1),(R (R Z7033 u64 64) u128 128),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1568,(R u53 Z2755 53),Z4146⟩,⟨⟨Z743,(R (R Z7767 u64 64) u128 128),Z743,Z743⟩,(R u117 Z1909 117),(R (R Z3261 u125 125) u128 128),(R (R Z4682 u114 114) u124 124)⟩,⟨(R u68 Z1015 68),Z2044,Z3591,(R (R (R Z4829 u14 14) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4869 u14 14) u78 78) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1104,(R u106 (R Z2184 u105 105) 106),Z3677⟩,⟨⟨(R u65 Z206 65),(R (R (R Z5869 u120 120) u124 124) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,(R (R u91 Z1392 91) u123 123),(R u57 (R u53 Z2512 53) 57),(R (R Z3980 u14 14) u78 78)⟩,⟨⟨(R u91 Z538 91),(R (R Z7352 u64 64) u128 128),(R u91 Z538 91),(R u91 Z538 91)⟩,(R Z1628 u64 64),(R u117 Z2844 117),(R (R Z4298 u90 90) u120 120)⟩,⟨(R u16 (R Z782 u14 14) 16),Z1965,Z3386,(R (R (R Z4748 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4895 u14 14) u78 78) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1131,Z2259,Z3756⟩,⟨⟨(R Z280 u78 78),Z6800,(R Z280 u78 78),(R Z280 u78 78)⟩,Z1487,Z2668,(R (R Z4032 u14 14) u78 78)⟩,⟨⟨(R u68 Z587 68),Z7586,(R u68 Z587 68),(R u68 Z587 68)⟩,Z1808,(R u57 Z3001 57),Z4470⟩,⟨(R Z938 u27 27),Z1990,Z3445,(R (R (R Z4777 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5048 u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1175,(R (R Z2372 u14 14) u45 45),Z3823⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z6958 u64 64) u128 128),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,(R (R (R Z1547 u78 78) u90 90) u96 96),(R u53 Z2732 53),Z4086⟩,⟨⟨(R u16 Z710 16),(R (R Z7687 u64 64) u128 128),(R u16 Z710 16),(R u16 Z710 16)⟩,(R u68 Z1848 68),(R Z3183 u58 58),(R Z4594 u112 112)⟩,⟨(R u4 Z986 4),Z2022,Z3534,(R (R (R (R Z4797 u14 14) u78 78) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5636 u96 96) u112 112) u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,(R (R Z1230 u96 96) u120 120),(R u109 Z2441 109),Z3866⟩,⟨⟨(R u65 Z418 65),(R (R Z7117 u64 64) u128 128),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u91 Z1591 91),(R u53 Z2759 53),(R Z4182 u126 126)⟩,⟨⟨Z747,(R (R Z7795 u64 64) u128 128),Z747,Z747⟩,(R u117 (R u109 Z1917 109) 117),Z3339,(R (R Z4714 u120 120) u126 126)⟩,⟨(R u53 Z1038 53),Z2056,Z3617,(R (R (R (R Z4834 u14 14) u78 78) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4874 u14 14) u78 78) u126 126),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1116,Z2207,Z3684⟩,⟨⟨(R u65 Z213 65),Z6379,(R u65 Z213 65),(R u65 Z213 65)⟩,Z1407,Z2613,(R (R (R Z3998 u14 14) u78 78) u96 96)⟩,⟨⟨(R u4 Z554 4),(R (R Z7396 u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,(R Z1734 u42 42),(R u117 Z2848 117),Z4374⟩,⟨(R u1 Z814 1),Z1972,Z3415,(R (R Z4754 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R (R Z4899 u14 14) u78 78) u120 120) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1143,(R u106 Z2270 106),Z3762⟩,⟨⟨Z303,(R (R Z6838 u64 64) u128 128),Z303,Z303⟩,(R (R Z1499 u89 89) u125 125),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z4039 u14 14) u78 78) u124 124)⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z7631 u64 64) u128 128),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,Z1816,(R u57 Z3013 57),Z4494⟩,⟨(R u91 Z948 91),Z1998,Z3471,(R (R (R Z4782 u14 14) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5267,(R u4 Z153 4),(R u4 Z153 4)⟩,Z1179,Z2407,Z3829⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R Z6981 u64 64) u128 128),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,Z1553,(R u117 Z2740 117),Z4102⟩,⟨⟨(R u16 Z714 16),(R (R Z7731 u64 64) u128 128),(R u16 Z714 16),(R u16 Z714 16)⟩,(R u68 Z1857 68),(R Z3233 u64 64),(R (R Z4650 u112 112) u114 114)⟩,⟨(R u68 Z999 68),Z2028,Z3546,(R (R Z4817 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5640 u96 96) u114 114) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u57 Z1242 57),Z2445,Z3875⟩,⟨⟨(R Z464 u42 42),(R (R Z7162 u64 64) u128 128),(R Z464 u42 42),(R Z464 u42 42)⟩,Z1595,(R u53 Z2763 53),Z4210⟩,⟨⟨Z751,(R (R Z7822 u64 64) u128 128),Z751,Z751⟩,Z1937,Z3353,(R (R Z4733 u14 14) u78 78)⟩,⟨(R u117 Z1064 117),(R (R Z2080 u112 112) u120 120),Z3633,(R (R Z4838 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z4885 u14 14) u78 78) u112 112) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1123,Z2233,Z3692⟩,⟨⟨(R Z249 u14 14),Z6509,(R Z249 u14 14),(R Z249 u14 14)⟩,(R Z1419 u27 27),Z2639,(R (R Z4007 u14 14) u78 78)⟩,⟨⟨(R u4 Z561 4),(R (R Z7511 u64 64) u128 128),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1765,(R Z2881 u64 64),(R Z4426 u96 96)⟩,⟨Z882,Z1976,Z3422,(R (R (R Z4764 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4903 u14 14) u78 78) u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1155,(R u109 Z2336 109),Z3784⟩,⟨⟨Z329,(R (R Z6877 u64 64) u128 128),Z329,Z329⟩,Z1504,(R (R Z2717 u120 120) u124 124),(R (R Z4046 u14 14) u78 78)⟩,⟨⟨(R u109 Z644 109),(R (R Z7651 u64 64) u128 128),(R u109 Z644 109),(R u109 Z644 109)⟩,(R u4 Z1827 4),(R (R Z3075 u58 58) u64 64),Z4518⟩,⟨(R u91 Z961 91),Z2007,Z3491,(R (R (R Z4787 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5403 u90 90) u114 114),(R u4 Z157 4),(R u4 Z157 4)⟩,Z1184,Z2411,Z3837⟩,⟨⟨(R u68 Z372 68),(R (R Z7015 u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1561,(R u117 Z2751 117),Z4118⟩,⟨⟨Z719,(R (R Z7753 u64 64) u128 128),Z719,Z719⟩,(R u68 Z1864 68),Z3257,(R (R Z4666 u112 112) u126 126)⟩,⟨(R u68 Z1008 68),Z2033,Z3583,(R (R (R Z4824 u14 14) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5660 u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1305,(R u16 Z2458 16),Z3879⟩,⟨⟨Z493,(R (R Z7237 u64 64) u128 128),Z493,Z493⟩,Z1599,(R u53 Z2809 53),(R Z4238 u120 120)⟩,⟨⟨(R Z756 u80 80),(R (R Z7839 u64 64) u128 128),(R Z756 u80 80),(R Z756 u80 80)⟩,Z1948,Z3372,(R (R (R Z4738 u14 14) u78 78) u96 96)⟩,⟨Z1084,(R u122 (R u106 Z2174 106) 122),Z3641,(R (R Z4850 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4856 u14 14) u78 78) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1093,(R u106 Z2180 106),Z3651⟩,⟨⟨(R u1 Z182 1),(R (R (R Z5860 u114 114) u124 124) u126 126),(R u1 Z182 1),(R u1 Z182 1)⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R u16 Z2469 16),Z3884⟩,⟨⟨Z526,(R (R Z7291 u64 64) u128 128),Z526,Z526⟩,(R u16 Z1618 16),(R u53 Z2821 53),(R Z4270 u90 90)⟩,⟨⟨(R u16 (R Z779 u14 14) 16),(R (R Z7850 u64 64) u128 128),(R u16 (R Z779 u14 14) 16),(R u16 (R Z779 u14 14) 16)⟩,Z1961,Z3382,(R (R (R Z4745 u14 14) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z4891 u14 14) u78 78) u114 114) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1128,Z2247,Z3729⟩,⟨⟨(R Z276 u78 78),(R (R Z6669 u64 64) u128 128),(R Z276 u78 78),(R Z276 u78 78)⟩,Z1471,(R (R Z2665 u113 113) u123 123),(R (R (R Z4023 u14 14) u78 78) u112 112)⟩,⟨⟨(R u68 Z580 68),Z7567,(R u68 Z580 68),(R u68 Z580 68)⟩,Z1789,(R u57 Z2927 57),(R (R Z4457 u96 96) u124 124)⟩,⟨(R (R Z914 u90 90) u114 114),Z1984,Z3430,(R (R Z4772 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5005 u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1169,(R (R u109 (R Z2347 u105 105) 109) u125 125),Z3803⟩,⟨⟨(R u4 Z335 4),(R (R Z6916 u64 64) u128 128),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1513,(R u53 Z2725 53),Z4074⟩,⟨⟨(R u16 Z707 16),(R (R Z7681 u64 64) u128 128),(R u16 Z707 16),(R u16 Z707 16)⟩,(R u4 Z1836 4),(R (R Z3180 u58 58) u64 64),(R Z4546 u126 126)⟩,⟨(R u4 Z978 4),Z2013,Z3505,(R (R (R Z4794 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5571 u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1207,(R u109 Z2438 109),Z3861⟩,⟨⟨(R u1 Z392 1),(R (R Z7035 u64 64) u128 128),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1569,(R u53 Z2756 53),(R Z4162 u112 112)⟩,⟨⟨Z744,(R (R Z7768 u64 64) u128 128),Z744,Z744⟩,(R u117 (R u109 Z1911 109) 117),(R (R Z3263 u123 123) u125 125),(R (R Z4683 u114 114) u124 124)⟩,⟨(R u68 Z1016 68),Z2046,Z3593,(R (R (R (R Z4831 u14 14) u78 78) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4871 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1105,Z2189,Z3680⟩,⟨⟨(R u65 Z207 65),Z6077,(R u65 Z207 65),(R u65 Z207 65)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u57 (R u53 Z2518 53) 57),(R (R Z3984 u14 14) u78 78)⟩,⟨⟨Z541,(R (R Z7361 u64 64) u128 128),Z541,Z541⟩,Z1659,(R u117 Z2845 117),(R (R Z4303 u90 90) u124 124)⟩,⟨(R u16 Z783 16),Z1966,Z3388,(R (R (R Z4749 u14 14) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4896 u14 14) u78 78) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1132,(R Z2264 u42 42),Z3758⟩,⟨⟨Z281,(R (R Z6805 u64 64) u128 128),Z281,Z281⟩,(R (R Z1495 u89 89) u125 125),Z2671,(R (R (R Z4034 u14 14) u78 78) u120 120)⟩,⟨⟨(R u68 Z592 68),(R (R Z7587 u64 64) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1813,(R u57 Z3002 57),Z4478⟩,⟨Z940,Z1992,Z3446,(R (R Z4779 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5228 u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1176,(R u109 (R u106 Z2379 106) 109),Z3826⟩,⟨⟨(R u4 Z346 4),Z6965,(R u4 Z346 4),(R u4 Z346 4)⟩,(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R u53 Z2735 53),Z4088⟩,⟨⟨(R u16 Z711 16),(R (R Z7696 u64 64) u128 128),(R u16 Z711 16),(R u16 Z711 16)⟩,(R u68 Z1851 68),Z3211,(R Z4606 u120 120)⟩,⟨(R u4 Z987 4),Z2024,Z3536,(R (R (R Z4798 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5637 u96 96) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,(R (R Z1232 u96 96) u120 120),(R u109 Z2442 109),Z3868⟩,⟨⟨(R u65 Z424 65),(R (R Z7136 u64 64) u128 128),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u91 Z1592 91),(R u53 Z2760 53),(R Z4190 u90 90)⟩,⟨⟨Z748,(R (R Z7807 u64 64) u128 128),Z748,Z748⟩,Z1924,Z3341,(R Z4718 u120 120)⟩,⟨(R u117 Z1053 117),(R (R Z2077 u112 112) u120 120),Z3619,(R (R (R (R Z4835 u14 14) u78 78) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4875 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1117,Z2220,Z3686⟩,⟨⟨(R u65 Z214 65),Z6425,(R u65 Z214 65),(R u65 Z214 65)⟩,Z1409,Z2623,(R (R (R Z3999 u14 14) u78 78) u96 96)⟩,⟨⟨(R u4 Z555 4),(R (R Z7397 u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1735,(R Z2857 u120 120),(R Z4406 u120 120)⟩,⟨(R u65 Z840 65),Z1973,Z3417,(R (R (R Z4755 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4900 u14 14) u78 78) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1146,(R u106 Z2272 106),Z3763⟩,⟨⟨Z304,(R (R Z6847 u64 64) u128 128),Z304,Z304⟩,Z1500,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z4040 u14 14) u78 78) u124 124)⟩,⟨⟨(R (R Z622 u14 14) u45 45),Z7637,(R (R Z622 u14 14) u45 45),(R (R Z622 u14 14) u45 45)⟩,Z1818,Z3072,(R Z4498 u120 120)⟩,⟨(R u91 Z954 91),Z2000,Z3472,(R (R Z4783 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5297 u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,Z1180,Z2408,Z3830⟩,⟨⟨(R u68 Z361 68),(R (R Z6991 u64 64) u128 128),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1555,(R u117 Z2741 117),(R Z4106 u120 120)⟩,⟨⟨(R u16 Z715 16),(R (R Z7732 u64 64) u128 128),(R u16 Z715 16),(R u16 Z715 16)⟩,(R u68 Z1859 68),(R Z3234 u64 64),(R (R Z4652 u112 112) u114 114)⟩,⟨(R u68 Z1002 68),Z2029,Z3548,(R (R (R Z4819 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5643 u96 96) u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1299,Z2446,Z3876⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z7171 u64 64) u128 128),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,(R u91 Z1596 91),(R u117 Z2789 117),(R Z4226 u112 112)⟩,⟨⟨(R Z752 u80 80),(R (R Z7832 u64 64) u128 128),(R Z752 u80 80),(R Z752 u80 80)⟩,Z1939,Z3355,(R (R Z4734 u14 14) u78 78)⟩,⟨(R u117 Z1065 117),(R (R Z2081 u112 112) u120 120),Z3635,(R (R (R Z4842 u14 14) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4886 u14 14) u78 78) u112 112) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1124,(R (R Z2236 u105 105) u123 123),Z3696⟩,⟨⟨(R Z250 u14 14),(R (R Z6565 u64 64) u128 128),(R Z250 u14 14),(R Z250 u14 14)⟩,(R (R (R Z1446 u90 90) u96 96) u124 124),Z2649,(R (R Z4013 u14 14) u78 78)⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z7530 u64 64) u128 128),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,Z1770,(R Z2883 u64 64),(R (R Z4443 u96 96) u112 112)⟩,⟨Z885,Z1977,Z3424,(R (R (R Z4766 u14 14) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4926,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1158,(R (R u109 (R Z2342 u105 105) 109) u125 125),Z3786⟩,⟨⟨Z330,(R (R Z6880 u64 64) u128 128),Z330,Z330⟩,Z1505,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R Z4048 u14 14) u78 78)⟩,⟨⟨(R u109 Z645 109),(R (R Z7659 u64 64) u128 128),(R u109 Z645 109),(R u109 Z645 109)⟩,(R u4 Z1828 4),(R u57 (R u53 Z3110 53) 57),Z4520⟩,⟨Z966,Z2008,Z3493,(R (R (R Z4788 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5404 u90 90) u114 114) u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1186,Z2418,Z3854⟩,⟨⟨(R u68 Z373 68),(R (R Z7021 u64 64) u128 128),(R u68 Z373 68),(R u68 Z373 68)⟩,Z1562,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z4120⟩,⟨⟨Z721,(R (R Z7758 u64 64) u128 128),Z721,Z721⟩,(R u53 Z1874 53),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4670 u112 112)⟩,⟨(R u68 Z1010 68),Z2035,Z3585,(R (R Z4825 u14 14) u78 78)⟩⟩,⟨⟨⟨Z175,(R Z5808 u124 124),Z175,Z175⟩,(R u91 Z1372 91),Z2459,Z3880⟩,⟨⟨(R Z514 u27 27),(R (R Z7247 u64 64) u128 128),(R Z514 u27 27),(R Z514 u27 27)⟩,(R u16 Z1609 16),(R u53 Z2810 53),(R Z4242 u124 124)⟩,⟨⟨(R u16 Z767 16),(R (R Z7841 u64 64) u128 128),(R u16 Z767 16),(R u16 Z767 16)⟩,Z1952,Z3373,(R (R Z4739 u14 14) u78 78)⟩,⟨Z1087,(R u106 Z2175 106),Z3642,(R (R (R Z4852 u14 14) u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4857 u14 14) u78 78) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1098,(R u122 (R u106 Z2181 106) 122),Z3672⟩,⟨⟨(R u1 Z186 1),(R (R Z5864 u120 120) u126 126),(R u1 Z186 1),(R u1 Z186 1)⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),(R u16 Z2472 16),(R (R Z3975 u14 14) u78 78)⟩,⟨⟨(R u91 Z531 91),(R (R Z7292 u64 64) u128 128),(R u91 Z531 91),(R u91 Z531 91)⟩,(R u16 Z1620 16),(R u53 Z2822 53),(R (R Z4286 u90 90) u112 112)⟩,⟨⟨(R u16 (R Z780 u14 14) 16),(R (R Z7851 u64 64) u128 128),(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,Z1963,Z3384,(R (R Z4746 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4893 u14 14) u78 78) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,Z2248,Z3732⟩,⟨⟨Z277,(R (R Z6730 u64 64) u128 128),Z277,Z277⟩,Z1476,Z2666,(R (R (R Z4024 u14 14) u78 78) u112 112)⟩,⟨⟨(R u68 Z581 68),Z7576,(R u68 Z581 68),(R u68 Z581 68)⟩,Z1803,(R (R u57 Z2929 57) u58 58),(R (R Z4462 u96 96) u126 126)⟩,⟨(R (R Z916 u90 90) u114 114),Z1985,Z3441,(R (R Z4773 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5042 u114 114),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1172,Z2348,Z3806⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z6931 u64 64) u128 128),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,Z1515,(R u53 Z2728 53),Z4078⟩,⟨⟨(R u16 Z708 16),(R (R Z7684 u64 64) u128 128),(R u16 Z708 16),(R u16 Z708 16)⟩,(R u4 Z1837 4),(R (R Z3181 u58 58) u64 64),Z4550⟩,⟨(R u4 Z980 4),Z2018,Z3528,(R (R (R (R Z4795 u14 14) u78 78) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5601 u96 96) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,Z1209,(R u109 Z2439 109),Z3862⟩,⟨⟨(R u1 Z398 1),(R (R Z7036 u64 64) u128 128),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1573,(R u53 Z2757 53),(R Z4166 u114 114)⟩,⟨⟨Z745,(R (R Z7786 u64 64) u128 128),Z745,Z745⟩,(R u117 Z1913 117),Z3331,(R (R Z4686 u114 114) u126 126)⟩,⟨(R u53 Z1027 53),Z2047,Z3613,(R (R (R (R Z4832 u14 14) u78 78) u96 96) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4872 u14 14) u78 78) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1110,Z2196,Z3682⟩,⟨⟨(R u65 Z208 65),Z6145,(R u65 Z208 65),(R u65 Z208 65)⟩,Z1394,Z2576,(R (R (R Z3988 u14 14) u78 78) u90 90)⟩,⟨⟨(R u4 Z548 4),(R (R Z7369 u64 64) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u1 Z1663 1),(R u117 Z2846 117),(R Z4310 u90 90)⟩,⟨(R u16 (R Z784 u14 14) 16),Z1968,Z3412,(R (R Z4750 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4897 u14 14) u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1135,(R Z2266 u42 42),Z3759⟩,⟨⟨Z301,Z6823,Z301,Z301⟩,(R (R Z1496 u89 89) u125 125),Z2677,(R (R (R Z4036 u14 14) u78 78) u120 120)⟩,⟨⟨Z599,(R (R Z7596 u64 64) u128 128),Z599,Z599⟩,Z1814,(R u57 Z3010 57),(R Z4486 u112 112)⟩,⟨(R Z941 u27 27),Z1995,Z3469,(R (R (R Z4780 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z5240 u96 96) u112 112),(R u4 Z146 4),(R u4 Z146 4)⟩,Z1177,Z2401,Z3827⟩,⟨⟨(R u4 Z347 4),(R (R Z6970 u64 64) u128 128),(R u4 Z347 4),(R u4 Z347 4)⟩,(R (R (R Z1550 u78 78) u96 96) u126 126),(R u53 Z2736 53),(R Z4094 u112 112)⟩,⟨⟨(R u16 Z712 16),(R (R Z7704 u64 64) u128 128),(R u16 Z712 16),(R u16 Z712 16)⟩,(R u68 Z1853 68),Z3230,Z4618⟩,⟨(R u4 Z989 4),Z2025,Z3538,(R (R (R Z4813 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5638 u96 96) u114 114),(R u68 Z168 68),(R u68 Z168 68)⟩,(R (R Z1233 u96 96) u120 120),(R u109 Z2443 109),Z3873⟩,⟨⟨Z440,Z7146,Z440,Z440⟩,Z1593,(R u53 Z2761 53),(R Z4202 u96 96)⟩,⟨⟨Z749,(R (R Z7814 u64 64) u128 128),Z749,Z749⟩,Z1931,Z3351,(R (R Z4722 u124 124) u126 126)⟩,⟨(R u117 Z1058 117),(R Z2078 u112 112),Z3620,(R (R (R (R Z4836 u14 14) u78 78) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4883 u14 14) u78 78) u112 112) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1118,Z2222,Z3690⟩,⟨⟨(R u65 Z219 65),(R (R Z6489 u64 64) u128 128),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1412,Z2634,(R (R (R Z4000 u14 14) u78 78) u96 96)⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z7495,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,(R Z1736 u42 42),Z2878,(R Z4410 u124 124)⟩,⟨(R (R Z859 u89 89) u113 113),Z1974,Z3418,(R (R Z4757 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R (R Z4901 u14 14) u78 78) u124 124) u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1151,(R (R Z2293 u112 112) u124 124),Z3778⟩,⟨⟨Z327,(R (R Z6862 u64 64) u128 128),Z327,Z327⟩,Z1501,(R (R Z2715 u114 114) u120 120),(R (R (R Z4042 u14 14) u78 78) u126 126)⟩,⟨⟨(R (R Z623 u14 14) u45 45),Z7641,(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,(R u4 Z1822 4),(R (R Z3073 u58 58) u64 64),(R Z4502 u124 124)⟩,⟨Z956,Z2001,Z3475,(R (R (R Z4785 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z5345 u90 90) u96 96) u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,Z1181,Z2409,Z3831⟩,⟨⟨(R u68 Z366 68),(R (R Z7000 u64 64) u128 128),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1556,(R u117 Z2744 117),(R Z4110 u124 124)⟩,⟨⟨Z716,(R (R Z7740 u64 64) u128 128),Z716,Z716⟩,(R u68 Z1862 68),(R Z3235 u64 64),(R Z4654 u112 112)⟩,⟨(R u68 Z1004 68),Z2030,Z3550,(R (R Z4821 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5644 u96 96) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1300,Z2447,Z3877⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z7172 u64 64) u128 128),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,(R u91 Z1597 91),(R u53 Z2807 53),(R Z4230 u114 114)⟩,⟨⟨(R Z753 u80 80),Z7834,(R Z753 u80 80),(R Z753 u80 80)⟩,Z1942,Z3357,(R (R (R Z4735 u14 14) u78 78) u90 90)⟩,⟨Z1076,(R (R Z2082 u112 112) u120 120),Z3637,(R (R (R Z4846 u14 14) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z4887 u14 14) u78 78) u112 112) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1125,(R (R Z2238 u105 105) u123 123),Z3725⟩,⟨⟨Z251,(R (R Z6567 u64 64) u128 128),Z251,Z251⟩,Z1461,(R (R Z2660 u113 113) u123 123),(R (R Z4015 u14 14) u78 78)⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z7533,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,Z1782,(R u57 Z2920 57),(R (R Z4446 u96 96) u114 114)⟩,⟨Z887,Z1979,Z3425,(R (R (R Z4768 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4928,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1160,(R (R u109 (R Z2344 u105 105) 109) u125 125),Z3787⟩,⟨⟨Z332,(R (R Z6882 u64 64) u128 128),Z332,Z332⟩,Z1507,(R u53 Z2721 53),Z4054⟩,⟨⟨(R Z646 u78 78),(R (R Z7666 u64 64) u128 128),(R Z646 u78 78),(R Z646 u78 78)⟩,(R u4 Z1831 4),(R u57 (R u53 Z3116 53) 57),(R Z4526 u112 112)⟩,⟨Z970,Z2010,Z3495,(R (R (R Z4790 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5408 u90 90) u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1191,Z2419,Z3858⟩,⟨⟨(R u68 Z379 68),(R (R Z7026 u64 64) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1563,Z2753,Z4122⟩,⟨⟨Z723,(R (R Z7762 u64 64) u128 128),Z723,Z723⟩,(R u117 Z1900 117),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4672 u112 112)⟩,⟨(R u68 Z1012 68),Z2038,Z3586,(R (R (R Z4826 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5838 u112 112) u114 114),(R u1 Z176 1),(R u1 Z176 1)⟩,(R u91 Z1373 91),(R u16 Z2461 16),Z3881⟩,⟨⟨Z515,(R (R Z7256 u64 64) u128 128),Z515,Z515⟩,(R u16 Z1612 16),(R u53 Z2817 53),(R Z4246 u126 126)⟩,⟨⟨(R u16 Z768 16),(R (R Z7842 u64 64) u128 128),(R u16 Z768 16),(R u16 Z768 16)⟩,Z1954,Z3375,(R (R Z4740 u14 14) u78 78)⟩,⟨Z1088,(R u122 (R u106 Z2176 106) 122),Z3644,(R (R (R Z4853 u14 14) u78 78) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4858 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1100,(R u122 (R u106 Z2182 106) 122),Z3675⟩,⟨⟨(R u65 Z202 65),(R (R Z5866 u124 124) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),(R Z2475 u64 64),(R (R Z3976 u14 14) u78 78)⟩,⟨⟨(R u91 Z535 91),(R (R Z7342 u64 64) u128 128),(R u91 Z535 91),(R u91 Z535 91)⟩,(R u16 Z1623 16),(R u117 Z2843 117),(R (R Z4291 u90 90) u114 114)⟩,⟨⟨(R u16 (R Z781 u14 14) 16),(R (R Z7852 u64 64) u128 128),(R u16 (R Z781 u14 14) 16),(R u16 (R Z781 u14 14) 16)⟩,Z1964,Z3385,(R (R (R Z4747 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1130,Z2249,Z3749⟩,⟨⟨(R Z279 u78 78),Z6742,(R Z279 u78 78),(R Z279 u78 78)⟩,Z1481,Z2667,(R (R (R Z4026 u14 14) u78 78) u114 114)⟩,⟨⟨(R u68 Z586 68),(R (R Z7577 u64 64) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,Z1805,(R u57 Z3000 57),(R Z4466 u96 96)⟩,⟨Z917,Z1986,Z3443,(R (R Z4775 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5044 u114 114) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1174,Z2362,Z3808⟩,⟨⟨(R u4 Z341 4),Z6953,(R u4 Z341 4),(R u4 Z341 4)⟩,Z1518,(R u53 Z2729 53),Z4080⟩,⟨⟨(R u16 Z709 16),(R (R Z7686 u64 64) u128 128),(R u16 Z709 16),(R u16 Z709 16)⟩,(R u4 Z1838 4),(R Z3182 u64 64),Z4552⟩,⟨(R u4 Z984 4),Z2021,Z3530,(R (R (R (R Z4796 u14 14) u78 78) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5618 u96 96) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,Z1211,(R u109 Z2440 109),Z3863⟩,⟨⟨(R u65 Z415 65),Z7112,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u91 Z1590 91),(R u53 Z2758 53),(R Z4174 u120 120)⟩,⟨⟨Z746,(R (R Z7790 u64 64) u128 128),Z746,Z746⟩,(R u117 (R u109 Z1914 109) 117),Z3337,(R Z4690 u114 114)⟩,⟨(R u53 Z1032 53),Z2052,Z3614,(R (R (R Z4833 u14 14) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4873 u14 14) u78 78) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1114,Z2198,Z3683⟩,⟨⟨(R u65 Z212 65),Z6377,(R u65 Z212 65),(R u65 Z212 65)⟩,Z1405,(R Z2582 u58 58),(R (R Z3996 u14 14) u78 78)⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z7387 u64 64) u128 128),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,(R u65 Z1689 65),(R u117 Z2847 117),(R Z4370 u96 96)⟩,⟨Z811,Z1971,Z3413,(R (R (R Z4752 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1137,(R Z2268 u42 42),Z3761⟩,⟨⟨Z302,(R (R Z6828 u64 64) u128 128),Z302,Z302⟩,(R (R Z1498 u89 89) u125 125),Z2681,(R (R (R Z4037 u14 14) u78 78) u124 124)⟩,⟨⟨(R Z620 u14 14),(R (R Z7622 u64 64) u128 128),(R Z620 u14 14),(R Z620 u14 14)⟩,Z1815,(R u57 Z3011 57),(R Z4490 u114 114)⟩,⟨(R Z942 u27 27),Z1996,Z3470,(R (R (R Z4781 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5259,(R u4 Z152 4),(R u4 Z152 4)⟩,Z1178,Z2406,Z3828⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z6976,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R u117 Z2737 117),(R Z4098 u114 114)⟩,⟨⟨(R u16 Z713 16),(R (R Z7722 u64 64) u128 128),(R u16 Z713 16),(R u16 Z713 16)⟩,(R u68 Z1854 68),(R Z3232 u64 64),Z4620⟩,⟨(R u4 Z990 4),Z2027,Z3540,(R (R Z4815 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5639 u96 96) u114 114) u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,(R (R Z1234 u96 96) u120 120),Z2444,Z3874⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z7151 u64 64) u128 128),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,Z1594,(R u53 Z2762 53),Z4206⟩,⟨⟨Z750,(R (R Z7817 u64 64) u128 128),Z750,Z750⟩,Z1935,Z3352,(R Z4730 u126 126)⟩,⟨(R u117 Z1062 117),(R Z2079 u120 120),Z3632,(R (R (R Z4837 u14 14) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4884 u14 14) u78 78) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1119,Z2224,Z3691⟩,⟨⟨Z228,(R (R Z6491 u64 64) u128 128),Z228,Z228⟩,(R Z1415 u27 27),Z2635,(R (R Z4005 u14 14) u78 78)⟩,⟨⟨(R u4 Z560 4),Z7502,(R u4 Z560 4),(R u4 Z560 4)⟩,(R Z1761 u114 114),(R Z2880 u64 64),(R Z4422 u96 96)⟩,⟨Z864,Z1975,Z3420,(R (R (R Z4761 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4902 u14 14) u78 78) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1153,(R u109 Z2325 109),Z3780⟩,⟨⟨Z328,(R (R Z6873 u64 64) u128 128),Z328,Z328⟩,Z1502,(R (R Z2716 u114 114) u124 124),(R (R (R Z4044 u14 14) u78 78) u126 126)⟩,⟨⟨(R u109 Z641 109),(R (R Z7642 u64 64) u128 128),(R u109 Z641 109),(R u109 Z641 109)⟩,(R u4 Z1825 4),(R (R Z3074 u58 58) u64 64),(R Z4506 u126 126)⟩,⟨(R u91 Z958 91),Z2002,Z3489,(R (R (R (R Z4786 u14 14) u78 78) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z5401 u90 90) u112 112) u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,Z1182,Z2410,Z3833⟩,⟨⟨(R u68 Z367 68),(R (R Z7008 u64 64) u128 128),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1557,(R u117 Z2745 117),(R Z4114 u126 126)⟩,⟨⟨Z718,(R (R Z7747 u64 64) u128 128),Z718,Z718⟩,(R u68 Z1863 68),Z3237,(R (R Z4658 u112 112) u120 120)⟩,⟨(R u68 Z1006 68),Z2032,Z3582,(R (R (R Z4823 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5657 u114 114),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1302,(R Z2452 u112 112),Z3878⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z7187 u64 64) u128 128),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,(R u91 Z1598 91),(R u53 Z2808 53),Z4234⟩,⟨⟨(R Z754 u80 80),(R (R Z7836 u64 64) u128 128),(R Z754 u80 80),(R Z754 u80 80)⟩,Z1945,Z3359,(R (R Z4737 u14 14) u78 78)⟩,⟨Z1079,(R u106 Z2173 106),Z3639,(R (R (R Z4847 u14 14) u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4888 u14 14) u78 78) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1126,(R (R Z2241 u105 105) u123 123),Z3726⟩,⟨⟨(R Z254 u14 14),Z6577,(R Z254 u14 14),(R Z254 u14 14)⟩,Z1469,(R (R Z2661 u113 113) u123 123),(R (R (R Z4021 u14 14) u78 78) u112 112)⟩,⟨⟨(R u4 Z566 4),Z7540,(R u4 Z566 4),(R u4 Z566 4)⟩,Z1787,(R u57 Z2922 57),(R Z4450 u96 96)⟩,⟨Z888,Z1981,Z3427,(R (R Z4770 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4991,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1163,(R (R u109 Z2345 109) u125 125),Z3789⟩,⟨⟨Z333,(R (R Z6883 u64 64) u128 128),Z333,Z333⟩,Z1509,(R u53 Z2722 53),(R Z4058 u90 90)⟩,⟨⟨Z705,(R (R Z7672 u64 64) u128 128),Z705,Z705⟩,(R u4 Z1833 4),(R u57 (R u53 Z3123 53) 57),(R Z4530 u114 114)⟩,⟨(R u4 Z973 4),Z2011,Z3498,(R (R (R (R Z4792 u14 14) u78 78) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5514 u96 96) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,Z1197,Z2420,Z3859⟩,⟨⟨Z387,(R (R Z7030 u64 64) u128 128),Z387,Z387⟩,Z1567,(R u53 Z2754 53),(R Z4138 u96 96)⟩,⟨⟨Z742,(R (R Z7765 u64 64) u128 128),Z742,Z742⟩,(R u117 (R u109 Z1905 109) 117),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z4678 u114 114) u120 120)⟩,⟨(R u68 Z1013 68),Z2042,Z3589,(R (R (R Z4827 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5855 u114 114) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,(R u91 Z1375 91),(R u16 Z2463 16),Z3882⟩,⟨⟨(R Z517 u27 27),(R (R Z7264 u64 64) u128 128),(R Z517 u27 27),(R Z517 u27 27)⟩,(R u16 Z1614 16),(R u53 Z2818 53),Z4250⟩,⟨⟨(R u16 Z777 16),(R (R Z7845 u64 64) u128 128),(R u16 Z777 16),(R u16 Z777 16)⟩,Z1957,Z3376,(R (R Z4742 u14 14) u78 78)⟩,⟨Z1090,(R u106 Z2177 106),Z3645,(R (R Z4854 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18128 ok18128)
