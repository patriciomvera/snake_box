import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s29633 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539287) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 9298167918430513791028) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026932878649892996) (lf 7231799294908138962958) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9150634525732254580904) (lf 7010510435711887654948) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1384601) (lf 11678031918) (lf 1384601) (lf 1384601)) (node (lf 130304007577741) (lf 138552290541646) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301381) (lf 1044956069359321102) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584161841) (lf 990906279982137406) (lf 7584161841) (lf 7584161841))) (node (node (lf 14027202705) (lf 1116991671687872540) (lf 14027202705) (lf 14027202705)) (node (lf 31339638464533) (lf 1135024762163740756) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704933395) (lf 6125012669280108625942) (lf 5704933395) (lf 5704933395)) (lf 8523849825)) (node (node (lf 18143888236557) (lf 9298167914032467279916) (lf 18143888236557) (lf 18143888236557)) (node (lf 103366643761306) (lf 990874390789013516) (lf 103366643761306) (lf 103366643761306)) (node (lf 2089167) (lf 7010510430214329516058) (lf 2089167) (lf 2089167)) (lf 3457327))) (node (node (node (lf 1138823) (lf 3424615) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 9150512902146787754038) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489704943750) (lf 990876589946519566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958059) (lf 8560081975002093977638) (lf 1958059) (lf 1958059))) (node (node (lf 13624369291) (lf 13690830853) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 125359358771296) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1695823) (lf 990876590349172756) (lf 1695823) (lf 1695823)) (lf 974931)) (node (node (lf 83418980840614172431630340) (lf 16107044892) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930791) (lf 9372026978707803340900) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419007622332438) (lf 7231844335302459260950) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3383707)) (node (node (lf 4228128791) (lf 123156980039726) (lf 4228128791) (lf 4228128791)) (node (lf 139100906021037) (lf 7010483400919983849484) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890896033) (lf 7231979445490303877146) (lf 123709890896033) (lf 123709890896033)) (lf 3227961))) (node (node (node (lf 1220741) (lf 3473785) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 131953878499386) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 7305649321597894688782) (lf 14027399365) (lf 14027399365)) (node (lf 16175177901) (lf 8560136023695180660784) (lf 16175177901) (lf 16175177901))) (node (node (lf 918828891648401540) (lf 15436144742) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7010555477762724118670) (lf 138554572243056) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040714383) (lf 8560027921910960783380) (lf 16040714383) (lf 16040714383)) (lf 8523800663)) (node (node (lf 963853893275631750) (lf 1080987063388209180) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 104465886920854) (lf 972878681226281016) (lf 104465886920854) (lf 104465886920854)) (node (lf 103972048106303450790821912) (lf 6936804516513626652694) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3227925)) (node (node (lf 10625756950164750401552) (lf 8855401021365870575662) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 69823216672815) (lf 7010591487311040937996) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731273252903) (lf 7010510433512864399392) (lf 57731273252903) (lf 57731273252903)) (lf 3162439))) (node (node (node (lf 335897) (lf 3539327) (lf 335897) (lf 335897)) (node (lf 33538393350181) (lf 9372080998813587701818) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695947) (lf 7674674275065304383502) (lf 1695947) (lf 1695947)) (node (lf 8523735119) (lf 990910677626060856) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957263) (lf 1117004866700378188) (lf 5435957263) (lf 5435957263)) (node (lf 797232803100295312) (lf 9371909871923351961676) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178595473) (lf 7969840197942238478356) (lf 132505178595473) (lf 132505178595473)) (lf 136904768684216)) (node (node (lf 10805780631) (lf 11543412780) (lf 10805780631) (lf 10805780631)) (node (lf 9150418326558640242840) (lf 5903624713299868942348) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1810587) (lf 990910675344359446) (lf 1810587) (lf 1810587)) (lf 3211553)) (node (node (lf 55528894341157) (lf 125356405981236) (lf 55528894341157) (lf 55528894341157)) (node (lf 111063963566275) (lf 5534689832924518449166) (lf 111063963566275) (lf 111063963566275)) (node (lf 66528037642341) (lf 8560136014899087638560) (lf 66528037642341) (lf 66528037642341)) (lf 3539279)))) (node (node (node (node (lf 548871) (lf 3277145) (lf 548871) (lf 548871)) (node (lf 100617059360931) (lf 102266795671606) (lf 100617059360931) (lf 100617059360931)) (node (lf 98530627489893313900199942) (lf 990874390923231246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893027) (lf 6936804524210208047140) (lf 893027) (lf 893027))) (node (node (lf 1138699) (lf 12080685108) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 15301640276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301325) (lf 7305586274501646270484) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192074417) (lf 990906280384790596) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3422724115) (lf 1144014369366392860) (lf 3422724115) (lf 3422724115)) (node (lf 11363446580124630417428) (lf 1144037459110920276) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1531272257522516036) (lf 7010456384819777716246) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 8389599345)) (node (node (lf 33537051025421) (lf 9372080991117006307372) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504349) (lf 6789095450437302304780) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510288977) (lf 7674638252865355120666) (lf 6510288977) (lf 6510288977)) (lf 3244337))) (node (node (node (lf 1335435) (lf 3391851) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 9371909859828724056118) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 6493974567954688507918) (lf 5973286983) (lf 5973286983)) (node (lf 7584194661) (lf 8560118003799113007142) (lf 7584194661) (lf 7584194661))) (node (node (lf 42333143965709) (lf 13825515598) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524510351) (lf 138553498501216) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920480632667160590) (lf 6493974571253223391252) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 13651140118577370775602)) (node (node (lf 98966046916740) (lf 927853678659469340) (lf 98966046916740) (lf 98966046916740)) (node (lf 34638307581975) (lf 9372063008604333998182) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430036119) (lf 990879889018322966) (lf 14430036119) (lf 14430036119)) (lf 3260681)) (node (node (lf 4228079631) (lf 138550143057966) (lf 4228079631) (lf 4228079631)) (node (lf 138551150198964) (lf 8560009903114404757516) (lf 138551150198964) (lf 138551150198964)) (node (lf 843875) (lf 990899680496353306) (lf 843875) (lf 843875)) (lf 3391803))) (node (node (node (lf 188423) (lf 3391869) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 9371864826031473524794) (lf 11745468587) (lf 11745468587)) (node (lf 15638077641) (lf 6789149494732342476814) (lf 15638077641) (lf 15638077641)) (node (lf 16980484301) (lf 990899681972748336) (lf 16980484301) (lf 16980484301))) (node (node (lf 5301985295) (lf 16643981317) (lf 5301985295) (lf 5301985295)) (node (lf 8781505959783715618958) (lf 139654889193596) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434573) (lf 6936768486617095995412) (lf 62127843434573) (lf 62127843434573)) (lf 7986667575)) (node (node (lf 1253401) (lf 1144052852273938460) (lf 1253401) (lf 1253401)) (node (lf 94300641405253634983526424) (lf 120959433400388) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123709622509721) (lf 7010609507207108591638) (lf 123709622509721) (lf 123709622509721)) (lf 3162391)) (node (node (lf 15033704592) (lf 9372062977818008420398) (lf 15033704592) (lf 15033704592)) (node (lf 140200551866551) (lf 990895281510252556) (lf 140200551866551) (lf 140200551866551)) (node (lf 131407277777095) (lf 7674638256163890004000) (lf 131407277777095) (lf 131407277777095)) (lf 3293511))) (node (node (node (lf 1106053) (lf 98964972404764) (lf 1106053) (lf 1106053)) (node (lf 90671650296583557193433100) (lf 123158993305676) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 7674692289463813898254) (lf 1679437) (lf 1679437)) (node (lf 17114734831) (lf 8560145037491505184828) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288604689) (lf 136348368306260) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026295952) (lf 9298194953222417596492) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085556881) (lf 7305766418486741418004) (lf 123709085556881) (lf 123709085556881)) (lf 2072701)) (node (node (lf 12416393365) (lf 136350985551916) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665770) (lf 6936642381429482881036) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980386013) (lf 6789122479731647971354) (lf 16980386013) (lf 16980386013)) (lf 3227941)) (node (node (lf 88255274414894044227608580) (lf 138550545711156) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 46734412161093) (lf 6789068429939049660430) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789404901) (lf 7969849211738563002400) (lf 132506789404901) (lf 132506789404901)) (lf 3342673)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 113261912113206) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 6493947546356924235790) (lf 127008023060679) (lf 127008023060679)) (node (lf 909355) (lf 7010609514903689986084) (lf 909355) (lf 909355))) (node (node (lf 9597722763) (lf 1116991672560844852) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 17046683732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 6125012668180596998164) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057660081) (lf 1044956072983199812) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403111059) (lf 1144016568389681180) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 1135043453861691476) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 7969687076654419230742) (lf 1761367) (lf 1761367)) (lf 1729451534196801632)) (node (node (lf 33537050976269) (lf 9297978763947629002798) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 7969687071156861091852) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101305049) (lf 6936804518712649908250) (lf 15101305049) (lf 15101305049)) (lf 3473717))) (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 9372080996614564446262) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 7231844330904412749838) (lf 7047028805) (lf 7047028805)) (node (lf 7315693645) (lf 6936804530807277813808) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017446539126980612) (lf 14362001413) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458762415) (lf 136354743648356) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912858267791) (lf 7231844334202947633172) (lf 114912858267791) (lf 114912858267791)) (lf 2072805)) (node (node (lf 5838659603) (lf 1080977167783411740) (lf 5838659603) (lf 5838659603)) (node (lf 105015777091751) (lf 792716004433461270) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882133) (lf 7305658333195195957270) (lf 66526426882133) (lf 66526426882133)) (lf 3195149)) (node (node (lf 1288063580436086798) (lf 9371864819434403758126) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 1564735) (lf 990882087370522636) (lf 1564735) (lf 1564735)) (node (lf 13134568226422340206628) (lf 8560226083593100328986) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3309885))) (node (node (node (lf 1237127) (lf 3506557) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 9298122885732774887482) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 6936768483318561112078) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 7010609525898806263864) (lf 1957999) (lf 1957999))) (node (node (lf 927820697673220230) (lf 16912449541) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 62125695688721) (lf 9371873843126332932172) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553310987325458780586000) (lf 8560081965106489327636) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8121032761)) (node (node (lf 5972893719) (lf 8264952087519248678956) (lf 5972893719) (lf 5972893719)) (node (lf 136901614297269) (lf 5903597691702104670220) (lf 136901614297269) (lf 136901614297269)) (node (lf 136904298930329) (lf 7969849206241004863510) (lf 136904298930329) (lf 136904298930329)) (lf 3490077)) (node (node (lf 3422855203) (lf 102266661453876) (lf 3422855203) (lf 3422855203)) (node (lf 139650796044470) (lf 8560145011103226118156) (lf 139650796044470) (lf 139650796044470)) (node (lf 130857454854310) (lf 7010591498306157215776) (lf 130857454854310) (lf 130857454854310)) (lf 3440973))) (node (node (node (lf 1646727) (lf 1105948) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307602444) (lf 136353133035596) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124497688531386380) (lf 8560145012202737745934) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911055) (lf 990900782289698876) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715087) (lf 1144037459715145824) (lf 10805715087) (lf 10805715087)) (node (lf 3959873587) (lf 9372062994310682837068) (lf 3959873587) (lf 3959873587)) (node (lf 8855446076609906966728) (lf 990899680093700116) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 139104060407996)) (node (node (lf 14564139161) (lf 8855355984270085161004) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124557991190806554) (lf 7969660049559096819724) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843415) (lf 7305631313796454940698) (lf 1843415) (lf 1843415)) (lf 3260711)) (node (node (lf 6641602578041397330052) (lf 9150503893848021368884) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926090784102505085681668) (lf 990873291411587086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132506789404841) (lf 7969885240535582031904) (lf 132506789404841) (lf 132506789404841)) (lf 3473749)))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 131953610063926) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 7231817309306648477710) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 990896382632509476) (lf 1958125) (lf 1958125))) (node (node (lf 10403045515) (lf 100064618512438) (lf 10403045515) (lf 10403045515)) (node (lf 26941189316623) (lf 131955757547606) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707800064226900869260) (lf 7010456383720266088468) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8892402629997261095088) (lf 990910679236673616) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 46731190542357) (lf 14362001436) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148056213) (lf 9298276023513268551766) (lf 12148056213) (lf 12148056213)) (node (lf 65426780905495) (lf 6493974572352735019030) (lf 65426780905495) (lf 65426780905495)) (lf 3416479)) (node (node (lf 2214813719) (lf 9297996778346138517550) (lf 2214813719) (lf 2214813719)) (node (lf 68723570745373) (lf 6125039685380314759180) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101272225) (lf 7674692296060883664922) (lf 15101272225) (lf 15101272225)) (lf 3424567))) (node (node (node (lf 172037) (lf 3506547) (lf 172037) (lf 172037)) (node (lf 15637749925) (lf 117660227125306) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 990879888481452046) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 7305757426680649449520) (lf 7315497005) (lf 7315497005))) (node (node (lf 774698310208405636) (lf 15033171975) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015105904783) (lf 136354877866086) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893198023) (lf 8560009907512451268628) (lf 13893198023) (lf 13893198023)) (lf 8121147495)) (node (node (lf 118207768879251) (lf 139646433132572) (lf 118207768879251) (lf 118207768879251)) (node (lf 104465954168998) (lf 972862188551864346) (lf 104465954168998) (lf 104465954168998)) (node (lf 66526426865737) (lf 7674638250666331865110) (lf 66526426865737) (lf 66526426865737)) (lf 3326221)) (node (node (lf 2214830097) (lf 8855364992568851546158) (lf 2214830097) (lf 2214830097)) (node (lf 4228341807) (lf 7674638245168773726220) (lf 4228341807) (lf 4228341807)) (node (lf 15638241445) (lf 7010501426313609642016) (lf 15638241445) (lf 15638241445)) (lf 3195205))) (node (node (node (lf 598021) (lf 3408255) (lf 598021) (lf 598021)) (node (lf 12550758539) (lf 9150611983537613340730) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 990888684574605326) (lf 13893214411) (lf 13893214411)) (node (lf 7584210991) (lf 8560136028093227171896) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 17046741118) (lf 1187857) (lf 1187857)) (node (lf 97318524526737) (lf 1135019264605585484) (lf 97318524526737) (lf 97318524526737)) (node (lf 123709085573325) (lf 990893083023835156) (lf 123709085573325) (lf 123709085573325)) (lf 16712016089)) (node (node (lf 3825475609) (lf 102266124582956) (lf 3825475609) (lf 3825475609)) (node (lf 136901614280857) (lf 6936615359831718608908) (lf 136901614280857) (lf 136901614280857)) (node (lf 1117012018962432152) (lf 990900779739562006) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3440927)) (node (node (lf 93469629776035) (lf 113261777895476) (lf 93469629776035) (lf 93469629776035)) (node (lf 4765294659) (lf 990906276626694156) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 7231970441589584003104) (lf 1908841) (lf 1908841)) (lf 3408207))) (node (node (node (lf 1646725) (lf 810742499852582956) (lf 1646725) (lf 1646725)) (node (lf 103915460059277) (lf 123159127523406) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082829) (lf 990900779202691086) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040714415) (lf 990910677894496316) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879456909) (lf 11677319196) (lf 11879456909) (lf 11879456909)) (node (lf 31339638579221) (lf 9371909873022863589454) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855446076609906933904) (lf 8560226080294565445652) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 17114718399)) (node (node (lf 12550627475) (lf 963864884029325356) (lf 12550627475) (lf 12550627475)) (node (lf 105015911211163) (lf 5903633720499123699724) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114603735) (lf 8560009910810986151962) (lf 17114603735) (lf 17114603735)) (lf 3440941)) (node (node (lf 8412526040113757855876) (lf 963869282075836468) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 918844288368394372) (lf 6493929531958414721038) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136905372803241) (lf 990910676015448096) (lf 136905372803241) (lf 136905372803241)) (lf 3408215))))) (node (node (node (node (node (lf 286725) (lf 3178841) (lf 286725) (lf 286725)) (node (lf 88859811120682653817520134) (lf 9298239976024551850036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 7305586271203111387150) (lf 1630279) (lf 1630279)) (node (lf 9150666052579047833768) (lf 6936768495413189017636) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1646745) (lf 11678048302) (lf 1646745) (lf 1646745)) (node (lf 103915460010125) (lf 139651802185806) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 5682272796012252938260) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454063665) (lf 990910678028714046) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 12214255644) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 1144031961552699476) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972369429) (lf 6493947550754970746902) (lf 48933972369429) (lf 48933972369429)) (lf 8523817073)) (node (node (lf 33537319477275) (lf 9298194935630231552044) (lf 33537319477275) (lf 33537319477275)) (node (lf 104466155389082) (lf 5903651734897633214476) (lf 104466155389082) (lf 104466155389082)) (node (lf 17114521807) (lf 990883187821690906) (lf 17114521807) (lf 17114521807)) (lf 3506479))) (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 8486466144289054965814) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 8559982882616152113166) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 7010591501604692099110) (lf 1663147) (lf 1663147))) (node (node (lf 1155085) (lf 13691297868) (lf 1155085) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 126458870415456) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523106831) (lf 8559982885914686996500) (lf 44535523106831) (lf 44535523106831)) (lf 974899)) (node (node (lf 810731505810817156) (lf 16643981340) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930775) (lf 9298276031209849946212) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384967) (lf 7305631311597431685142) (lf 14564384967) (lf 14564384967)) (lf 3178761)) (node (node (lf 4228128783) (lf 125356003328046) (lf 4228128783) (lf 4228128783)) (node (lf 139100905971885) (lf 7674566187574735667212) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709622460577) (lf 7674701303260138422298) (lf 123709622460577) (lf 123709622460577)) (lf 3277113))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 3154485291) (lf 136351925076026) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 7674584203072756809742) (lf 14564270277) (lf 14564270277)) (node (lf 16980484325) (lf 7969849220534656024624) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 16107217008) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651750) (lf 139654083887216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781587041621250719886) (lf 6789149498030877360148) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8523800631)) (node (node (lf 7896026202252887867526) (lf 1135030259721961500) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 972878682836893752) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297584074776) (lf 7010591492808599076886) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3277077)) (node (node (lf 10805772432) (lf 9150548926545760272430) (lf 10805772432) (lf 10805772432)) (node (lf 8523341879) (lf 990893082486964236) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563847118798918) (lf 990883188224344096) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211591))) (node (node (node (lf 598041) (lf 3277185) (lf 598041) (lf 598041)) (node (lf 26941055082509) (lf 113263388508236) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 7969822180245194080270) (lf 13893197963) (lf 13893197963)) (node (lf 8523735087) (lf 7231979464182001549372) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731789) (lf 1117005966212005966) (lf 2214731789) (lf 2214731789)) (node (lf 1080961229026328744) (lf 8412724216084984234060) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709085556937) (lf 990895282047123476) (lf 123709085556937) (lf 123709085556937)) (lf 1024123)) (node (node (lf 12416393367) (lf 123156845821996) (lf 12416393367) (lf 12416393367)) (node (lf 1116994424628641944) (lf 6124985642184786214924) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1663131) (lf 1044956069896192022) (lf 1663131) (lf 1663131)) (lf 3244321)) (node (node (lf 88253503491431971867082756) (lf 126455917625396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 5682263785514463297550) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 7231979448788838760480) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178833)))) (node (node (node (node (lf 155659) (lf 3293529) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 8264979114614571089974) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217785703672605851654) (lf 8559964868217642598414) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893003) (lf 7231952429390097743908) (lf 893003) (lf 893003))) (node (node (lf 1006739467) (lf 12080701492) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 16107044948) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 7969669061156398088212) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507191877809) (lf 8560226106682844512324) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812127763) (lf 12482723868) (lf 1812127763) (lf 1812127763)) (node (lf 11363464594523139899412) (lf 1135033558256894036) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1531272257522515988) (lf 7231817313704694988822) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 8389599329)) (node (node (lf 18143888187405) (lf 98967723868206) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860085) (lf 6936669403027247153164) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332287299617) (lf 7969786158045244817434) (lf 53332287299617) (lf 53332287299617)) (lf 3309873))) (node (node (node (lf 1597579) (lf 3457387) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 8486529194683838267446) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 6789122473134578204686) (lf 7047028807) (lf 7047028807)) (node (lf 8389533805) (lf 990895283255083046) (lf 8389533805) (lf 8389533805))) (node (node (lf 42334217805837) (lf 688133) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155303) (lf 139653010145376) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027448523) (lf 6789122476433113088020) (lf 14027448523) (lf 14027448523)) (lf 2072825)) (node (node (lf 98966248267908) (lf 1008918473160097820) (lf 98966248267908) (lf 98966248267908)) (node (lf 93696104730989123407855654) (lf 9372081032898448162936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118761685827734) (lf 8560009908611962896406) (lf 118761685827734) (lf 118761685827734)) (lf 3293449)) (node (node (lf 4228046863) (lf 139649654702126) (lf 4228046863) (lf 4228046863)) (node (lf 138551150198956) (lf 6789140486433576091660) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876069) (lf 990900780007997466) (lf 1876069) (lf 1876069)) (lf 3440955))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 1008908577555513402) (lf 11611234467) (lf 11611234467)) (node (lf 15638143177) (lf 7305658328797149446158) (lf 15638143177) (lf 15638143177)) (node (lf 16980484269) (lf 990906279042613296) (lf 16980484269) (lf 16980484269))) (node (node (lf 81605370723237347941498886) (lf 16644087928) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959233624260750) (lf 8855365009061525962828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192783) (lf 7674638249566820237332) (lf 62128917192783) (lf 62128917192783)) (lf 2039929)) (node (node (lf 1677910037) (lf 8855220876281263800364) (lf 1677910037) (lf 1677910037)) (node (lf 11511308765289750265880) (lf 120960775381080) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136903762043081) (lf 7674692293861860409366) (lf 136903762043081) (lf 136903762043081)) (lf 3211543)) (node (node (lf 123156108083344) (lf 9372080992216517935150) (lf 123156108083344) (lf 123156108083344)) (node (lf 140200551866543) (lf 8560136003903971360780) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407277777063) (lf 990888685782564896) (lf 131407277777063) (lf 131407277777063)) (lf 3342663))) (node (node (node (lf 1187975) (lf 98965106622492) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 125358016593996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 990895281644470286) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194319) (lf 7674728343549600366652) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436088337) (lf 139647037456468) (lf 5436088337) (lf 5436088337)) (node (lf 1080961228892078224) (lf 9371981929517390020684) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178579089) (lf 7674701299961603538964) (lf 132505178579089) (lf 132505178579089)) (lf 1711436586065690684)) (node (node (lf 14563877013) (lf 138550008840236) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665754) (lf 7010429357724455305228) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353229) (lf 6936696432321592819738) (lf 16980353229) (lf 16980353229)) (lf 3260709)) (node (node (lf 99517413499043) (lf 139650057355316) (lf 99517413499043) (lf 99517413499043)) (node (lf 55530505183301) (lf 6936642382528994508814) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835916005) (lf 990896382364074016) (lf 136904835916005) (lf 136904835916005)) (lf 3375445)))) (node (node (node (node (lf 548883) (lf 3375461) (lf 548883) (lf 548883)) (node (lf 8486322021408760414342) (lf 12214501430) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118211393151171) (lf 6789095451536813932558) (lf 118211393151171) (lf 118211393151171)) (node (lf 811051) (lf 7231970443788607258660) (lf 811051) (lf 811051))) (node (node (lf 10403029131) (lf 1144013270459334708) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 123159664394326) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629901) (lf 6493947549655459119124) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789224625) (lf 990906280519008326) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 84672462880915) (lf 13690830876) (lf 84672462880915) (lf 84672462880915)) (node (lf 12416622757) (lf 1144052852273938516) (lf 12416622757) (lf 12416622757)) (node (lf 48934106587207) (lf 990876590483390486) (lf 48934106587207) (lf 48934106587207)) (lf 3162371)) (node (node (lf 10478020867438799962132) (lf 102266258800686) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 33538661785629) (lf 990876589812301836) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101305041) (lf 7010591495007622332442) (lf 15101305041) (lf 15101305041)) (lf 3506485))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 112162668904506) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 7305631307199385174030) (lf 5973352521) (lf 5973352521)) (node (lf 7315693613) (lf 990893084902883376) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017453136398098436) (lf 14362386518) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403519221903) (lf 138553766936676) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730831) (lf 7674566191972782178324) (lf 16040730831) (lf 16040730831)) (lf 2072757)) (node (node (lf 5838921751) (lf 1135020364117164060) (lf 5838921751) (lf 5838921751)) (node (lf 105015777091735) (lf 792716006044074006) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769431) (lf 990883187553255446) (lf 66526963769431) (lf 66526963769431)) (lf 3244301)) (node (node (lf 1288063580033433614) (lf 927837186387722286) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 34638576148527) (lf 7010510422517748121612) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134568224772871192612) (lf 990910675612794906) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3350935))) (node (node (node (lf 1368199) (lf 3539325) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 9371909862027747311674) (lf 12550791339) (lf 12550791339)) (node (lf 5167996995) (lf 7010555459613533536270) (lf 5167996995) (lf 5167996995)) (node (lf 7584211047) (lf 7231970454783723536440) (lf 7584211047) (lf 7584211047))) (node (node (lf 7600842263877932630150) (lf 16912523388) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11215841098488869093392) (lf 963882476215369804) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553901283135817486237712) (lf 6936804515414115024916) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8120901689)) (node (node (lf 2214797333) (lf 8855247897879028072492) (lf 2214797333) (lf 2214797333)) (node (lf 136901614297257) (lf 6051171644292049518604) (lf 136901614297257) (lf 136901614297257)) (node (lf 1117015867454570696) (lf 990896381692985366) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3522845)) (node (node (lf 11208532131) (lf 8264979113515059462196) (lf 11208532131) (lf 11208532131)) (node (lf 139650796044462) (lf 990899679556829196) (lf 139650796044462) (lf 139650796044462)) (node (lf 1071984270166769830) (lf 7969822190140798730272) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3457357))) (node (node (node (lf 1187973) (lf 8926167068) (lf 1187973) (lf 1187973)) (node (lf 103915728511147) (lf 138552156323916) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124496039062568972) (lf 7674728318260832927758) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040911023) (lf 7969930291925018607676) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456911) (lf 1117018060839911524) (lf 11879456911) (lf 11879456911)) (node (lf 3959840803) (lf 9372081008709192351820) (lf 3959840803) (lf 3959840803)) (node (lf 8265082710607389065360) (lf 990900779605344276) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2089087)) (node (node (lf 7969822190145161576596) (lf 9371864818334892130348) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105016045559979) (lf 990873291277369356) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843407) (lf 7674566195271317061658) (lf 1843407) (lf 1843407)) (lf 3309863)) (node (node (lf 8412490009117514285188) (lf 9371864822732938641460) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 5682272792713718054926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915945) (lf 990900780410650656) (lf 136904835915945) (lf 136904835915945)) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 136351656640566) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 7305604285601620901902) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941707) (lf 990899681167441956) (lf 1941707) (lf 1941707))) (node (node (lf 11476787339) (lf 12483338298) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994319) (lf 136353804124246) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898132620) (lf 7231817312605183361044) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1085498367919390896) (lf 8560262142076933308496) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 46732801187861) (lf 15033171996) (lf 46732801187861) (lf 46732801187861)) (node (lf 846777897163456660) (lf 9372062999808240975958) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12618104419557713788998) (lf 6789122477532624715798) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3449251)) (node (node (lf 2214813711) (lf 112161863598126) (lf 2214813711) (lf 2214813711)) (node (lf 11658617006051033448476) (lf 6493974566855176880140) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 15101206689) (lf 7969840201240773361690) (lf 15101206689) (lf 15101206689)) (lf 3473719))) (node (node (node (lf 303109) (lf 3539315) (lf 303109) (lf 303109)) (node (lf 12416589993) (lf 123157785346106) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 8560009904213916385294) (lf 14027399367) (lf 14027399367)) (node (lf 16175177957) (lf 7674692308155511570480) (lf 16175177957) (lf 16175177957))) (node (node (lf 918813498284261508) (lf 15033491552) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015105872015) (lf 138553901154406) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893197967) (lf 6936714443421567451156) (lf 13893197967) (lf 13893197967)) (lf 8121147479)) (node (node (lf 118209782161559) (lf 1080981565829988380) (lf 118209782161559) (lf 118209782161559)) (node (lf 104465954168982) (lf 972865487086747680) (lf 104465954168982) (lf 104465954168982)) (node (lf 66526426865689) (lf 7969786155846221561878) (lf 66526426865689) (lf 66526426865689)) (lf 3244303)) (node (node (lf 6509830173) (lf 9298086850338686091310) (lf 6509830173) (lf 6509830173)) (node (lf 69823216705583) (lf 990888684440387596) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108474179749) (lf 990882088712699936) (lf 128108474179749) (lf 128108474179749)) (lf 3227973))) (node (node (node (lf 204817) (lf 3441023) (lf 204817) (lf 204817)) (node (lf 6862972516324592599178) (lf 9372026955618059157562) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980291) (lf 8560081961807954444302) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 990896383974686776) (lf 8523735143) (lf 8523735143))) (node (node (lf 1140973581) (lf 17046757502) (lf 1140973581) (lf 1140973581)) (node (lf 132503030849709) (lf 1144026463994544204) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595533) (lf 8560117993903508357140) (lf 132505178595533) (lf 132505178595533)) (lf 16712016057)) (node (node (lf 5972959257) (lf 8264979109117012951084) (lf 5972959257) (lf 5972959257)) (node (lf 833265998702641304) (lf 7674485122781442850828) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9150593986187843141784) (lf 7969930271034297679894) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3473695)) (node (node (lf 1351717) (lf 12080283700) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 8560226075896518934540) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 7674692299359418548256) (lf 62129454243941) (lf 62129454243941)) (lf 3440975))) (node (node (node (lf 1253521) (lf 11543814188) (lf 1253521) (lf 1253521)) (node (lf 103915728511141) (lf 125358150811726) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793849541) (lf 7969930266636251168782) (lf 121509793849541) (lf 121509793849541)) (node (lf 9372026984762097385646) (lf 1044956072446328892) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14026940557) (lf 1080959575597105180) (lf 14026940557) (lf 14026940557)) (node (lf 33538661834789) (lf 9371972923417646891086) (lf 33538661834789) (lf 33538661834789)) (node (lf 8855446076609772716176) (lf 990910675210141716) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 17114710206)) (node (node (lf 12550627467) (lf 1008900880974118956) (lf 12550627467) (lf 12550627467)) (node (lf 104466222637226) (lf 6124994649384040972300) (lf 104466222637226) (lf 104466222637226)) (node (lf 17114603727) (lf 7010501423015074758682) (lf 17114603727) (lf 17114603727)) (lf 3457325)) (node (node (lf 1368103) (lf 1008905279020630068) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 6789077437138304417806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150666052579048063176) (lf 1044956070567280672) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424599))))) (node (node (node (node (node (lf 548869) (lf 3211609) (lf 548869) (lf 548869)) (node (lf 88859811120685952419553286) (lf 9372026952319524274228) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 47834057990211) (lf 7674521152677973508110) (lf 47834057990211) (lf 47834057990211)) (node (lf 9150666052578913616040) (lf 990888686051000356) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1646761) (lf 1116988374025961518) (lf 1646761) (lf 1646761)) (node (lf 130303739076749) (lf 14362001492) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 5903633724897170210836) (lf 114912724033677) (lf 114912724033677)) (node (lf 7583965233) (lf 990900782826569796) (lf 7583965233) (lf 7583965233))) (node (node (lf 1543675923) (lf 1116992771199516700) (lf 1543675923) (lf 1543675923)) (node (lf 11363464596172608782372) (lf 1026943867054456916) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 46734814781461) (lf 6789095455934860443670) (lf 46734814781461) (lf 46734814781461)) (lf 8523817057)) (node (node (lf 15944730714125) (lf 9372026947921477763116) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 6125012663782550487052) (lf 1548349) (lf 1548349)) (node (lf 139653010866382) (lf 6936768489915630878746) (lf 139653010866382) (lf 139653010866382)) (lf 3522863))) (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 3825541157) (lf 9150548930943806783542) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 6051252710184853962766) (lf 4899528773) (lf 4899528773)) (node (lf 130857723052202) (lf 7231952430489609371686) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 42333143932939) (lf 13691314252) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318524510375) (lf 131956428636256) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322920481182758551566) (lf 6051252713483388846100) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 811059)) (node (node (lf 83572884127876) (lf 16912449564) (lf 83572884127876) (lf 83572884127876)) (node (lf 31339772698647) (lf 9372081021903331885156) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384919) (lf 7674566193072293806102) (lf 14564384919) (lf 14564384919)) (lf 3211529)) (node (node (lf 1812127759) (lf 131953073193006) (lf 1812127759) (lf 1812127759)) (node (lf 103916332548268) (lf 7969714092754625363980) (lf 103916332548268) (lf 103916332548268)) (node (lf 1013430876934635680) (lf 7969849208440028119066) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3309881))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 3959791659) (lf 138550948364346) (lf 3959791659) (lf 3959791659)) (node (lf 15638012101) (lf 990882087504740366) (lf 15638012101) (lf 15638012101)) (node (lf 15906676941) (lf 990896383437815856) (lf 15906676941) (lf 15906676941))) (node (node (lf 3154255887) (lf 16107044871) (lf 3154255887) (lf 3154255887)) (node (lf 8781442908838841073806) (lf 138555109113976) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 7010510426915794632724) (lf 1712209) (lf 1712209)) (lf 7986798679)) (node (node (lf 963870386017198214) (lf 1135043453861691420) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 66524279136309) (lf 972881979761164350) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048137830297449857048) (lf 7969822184643240591382) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3293461)) (node (node (lf 123156108083344) (lf 9372026949020989390894) (lf 123156108083344) (lf 123156108083344)) (node (lf 8523341871) (lf 7010609501709550452748) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563847118798886) (lf 6936768493214165762080) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227975))) (node (node (node (lf 598057) (lf 1089543) (lf 598057) (lf 598057)) (node (lf 33538393350157) (lf 13690896460) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663171) (lf 990893082621181966) (lf 1663171) (lf 1663171)) (node (lf 7449731119) (lf 7969849227131725791292) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473613) (lf 117656804573268) (lf 3288473613) (lf 3288473613)) (node (lf 8855234388183685070992) (lf 8855464088253328293964) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132505178579145) (lf 8560136008302017871892) (lf 132505178579145) (lf 132505178579145)) (lf 1040507)) (node (node (lf 14563877015) (lf 125355869110316) (lf 14563877015) (lf 14563877015)) (node (lf 1116994424494424216) (lf 6493920523659648335884) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14765605018) (lf 6125039693076896153626) (lf 14765605018) (lf 14765605018)) (lf 3178789)) (node (node (lf 88255274378863047984037892) (lf 131953475846196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 42336097181763) (lf 5903624714399380570126) (lf 42336097181763) (lf 42336097181763)) (node (lf 108807751488355205487591464) (lf 7305766425083811184672) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3211601)))) (node (node (node (node (lf 286731) (lf 3342681) (lf 286731) (lf 286731)) (node (lf 127005875364007) (lf 9150422830154240180278) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 5903651735997144842254) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 892971) (lf 7969822192339821985828) (lf 892971) (lf 892971))) (node (node (lf 1812045835) (lf 1026919680013271092) (lf 1812045835) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 16643981396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629957) (lf 990874391325884436) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057856721) (lf 990910678431367236) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10134659219) (lf 1116994970222805020) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 1144040757645852756) (lf 103916265447573) (lf 103916265447573)) (node (lf 1531270608053633044) (lf 7305604289999667413014) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 8389533793)) (node (node (lf 33537319477269) (lf 8855247898978539700270) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064438813) (lf 7010456379322219577356) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510288929) (lf 990888685379911706) (lf 6510288929) (lf 6510288929)) (lf 3375413))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 9298194941127789690934) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 6936696425724523053070) (lf 5436416069) (lf 5436416069)) (node (lf 7584194637) (lf 7969849215037097885734) (lf 7584194637) (lf 7584194637))) (node (node (lf 80999653353768227677749252) (lf 1089620) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524477583) (lf 126459138850916) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300559) (lf 6936696429023057936404) (lf 114912858300559) (lf 114912858300559)) (lf 2040037)) (node (node (lf 1237015) (lf 113255335444508) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 972855591482097678) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 6936714444521079078934) (lf 1777753) (lf 1777753)) (lf 3326217)) (node (node (lf 1288063580436119574) (lf 7600977388355065577518) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 1135011022429913260) (lf 6936714439023520940044) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 57731139018789) (lf 7969930273233320935450) (lf 57731139018789) (lf 57731139018789)) (lf 3473723))) (node (node (node (lf 581639) (lf 3441021) (lf 581639) (lf 581639)) (node (lf 12550774955) (lf 8855401027962940342330) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443769540) (lf 990883187016384526) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906480301) (lf 990910677089189936) (lf 15906480301) (lf 15906480301))) (node (node (lf 96216999387275) (lf 16643981319) (lf 96216999387275) (lf 96216999387275)) (node (lf 1450033) (lf 9150512914241415659596) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 7969786154746709934100) (lf 62128917192781) (lf 62128917192781)) (lf 8121147481)) (node (node (lf 2214797335) (lf 6862999537914772619308) (lf 2214797335) (lf 2214797335)) (node (lf 11511308765289616048152) (lf 5460875833932270125068) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043033) (lf 990895282181341206) (lf 136903762043033) (lf 136903762043033)) (lf 3277079)) (node (node (lf 123156108083344) (lf 100067638165556) (lf 123156108083344) (lf 123156108083344)) (node (lf 140200551833775) (lf 7231979437793722482700) (lf 140200551833775) (lf 140200551833775)) (node (lf 128108608413863) (lf 8560081971703559094304) (lf 128108608413863) (lf 128108608413863)) (lf 3375437))) (node (node (node (lf 1253511) (lf 229381) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 126457528238156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 7969849201842958352398) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194287) (lf 990899682778054716) (lf 16175194287) (lf 16175194287))) (node (node (lf 5436219409) (lf 1117010364258517078) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 9372026965513663807564) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353737) (lf 990896381558767636) (lf 132506252353737) (lf 132506252353737)) (lf 16980353213)) (node (node (lf 12416458905) (lf 139649520484396) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550600218) (lf 7231790286609372577804) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218701) (lf 7010483408616565243930) (lf 139103322218701) (lf 139103322218701)) (lf 3309861)) (node (node (lf 99517413531813) (lf 8265060178308352278580) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042054213) (lf 7010429358823966933006) (lf 55531042054213) (lf 55531042054213)) (node (lf 136905372803303) (lf 8560145022098342395936) (lf 136905372803303) (lf 136905372803303)) (lf 3391829)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 8486322024707362447494) (lf 117659958689846) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 127007486173379) (lf 6936669404126758780942) (lf 127007486173379) (lf 127007486173379)) (node (lf 614443) (lf 7674692301558441803812) (lf 614443) (lf 614443))) (node (node (lf 11476770955) (lf 12214902838) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 125358687682646) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 6789095454835348815892) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1085498367919587536) (lf 990910678565584966) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1220629) (lf 13825064988) (lf 1220629) (lf 1220629)) (node (lf 12416622741) (lf 9371972927815693402198) (lf 12416622741) (lf 12416622741)) (node (lf 48934106488855) (lf 8559982887014198624278) (lf 48934106488855) (lf 48934106488855)) (lf 3195139)) (node (node (lf 10478020865789331144716) (lf 7600896323561772761134) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 68723570810925) (lf 8559982881516640485388) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101304993) (lf 990893083426488346) (lf 15101304993) (lf 15101304993)) (lf 3522869))) (node (node (node (lf 1089541) (lf 3424627) (lf 1089541) (lf 1089541)) (node (lf 15637749927) (lf 113262180548666) (lf 15637749927) (lf 15637749927)) (node (lf 7047094345) (lf 7674566188674247294990) (lf 7047094345) (lf 7047094345)) (node (lf 8389501005) (lf 7010609521500759752752) (lf 8389501005) (lf 8389501005))) (node (node (lf 112711552835723) (lf 14362402902) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015105904807) (lf 139653278580836) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027448463) (lf 7969714097152671875092) (lf 14027448463) (lf 14027448463)) (lf 1876149)) (node (node (lf 84023517546404981246148614) (lf 117653516222492) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 936831194120192022) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348761) (lf 6936768487716607623190) (lf 53332287348761) (lf 53332287348761)) (lf 3260685)) (node (node (lf 1318945) (lf 8265069182209072152622) (lf 1318945) (lf 1318945)) (node (lf 4228341815) (lf 990883186882166796) (lf 4228341815) (lf 4228341815)) (node (lf 130307766132933) (lf 1044956070164627482) (lf 130307766132933) (lf 130307766132933)) (lf 3547567))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (node (lf 11745452171) (lf 8855446063959214129210) (lf 11745452171) (lf 11745452171)) (node (lf 5167996939) (lf 7674638246268285353998) (lf 5167996939) (lf 5167996939)) (node (lf 8523751535) (lf 7674692312553558081592) (lf 8523751535) (lf 8523751535))) (node (node (lf 927837190414786694) (lf 16912449543) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11216124826914795094032) (lf 1080976068271833164) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553901350691461298454544) (lf 7010591491709087449108) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 66527500640313)) (node (node (lf 3825410069) (lf 9297969755648862617644) (lf 3825410069) (lf 3825410069)) (node (lf 136901614297241) (lf 6493893502061884063756) (lf 136901614297241) (lf 136901614297241)) (node (lf 1008925627905540248) (lf 8560145016600784257046) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3359007)) (node (node (lf 11476967587) (lf 9297996781644673400884) (lf 11476967587) (lf 11476967587)) (node (lf 139650796011694) (lf 990900779068473356) (lf 139650796011694) (lf 139650796011694)) (node (lf 127558852591782) (lf 990893083829141536) (lf 127558852591782) (lf 127558852591782)) (lf 3490125))) (node (node (node (lf 1253509) (lf 125353251864604) (lf 1253509) (lf 1253509)) (node (lf 97318390292621) (lf 139651667968076) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531337228) (lf 990899679691046926) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114718415) (lf 990906279847919676) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940559) (lf 11543085084) (lf 14026940559) (lf 14026940559)) (node (lf 3959840787) (lf 1144027563506171982) (lf 3959840787) (lf 3959840787)) (node (lf 8855378520966094717072) (lf 7969930269934786052116) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8523800687)) (node (node (lf 1269787) (lf 8855364991469339918380) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 8559955859918876213260) (lf 105016045559963) (lf 105016045559963)) (node (lf 2089185) (lf 7969714100451206758426) (lf 2089185) (lf 2089185)) (lf 3326247)) (node (node (lf 8412526037914533249156) (lf 8855364995867386429492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 5903633721598635327502) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803301) (lf 990906277968871456) (lf 136905372803301) (lf 136905372803301)) (lf 3539285)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (node (lf 3288670247) (lf 138550679928886) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 7674539167076483022862) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 6936768496512700645414) (lf 1941675) (lf 1941675))) (node (node (lf 13624270987) (lf 12483354682) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 138552827412566) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854107422429315212) (lf 7674539170375017906196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367650955440) (lf 1044956073788506192) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 83417800140907063963435012) (lf 15301640220) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 9298194966416557129828) (lf 1499191) (lf 1499191)) (node (lf 12618104419557713788950) (lf 6936696430122569564182) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3514795)) (node (node (lf 4228128795) (lf 11677630510) (lf 4228128795) (lf 4228128795)) (node (lf 103916399665325) (lf 6789122472035066576908) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709890961617) (lf 990895282449776666) (lf 123709890961617) (lf 123709890961617)) (lf 3178809))) (node (node (node (lf 565253) (lf 3252619) (lf 565253) (lf 565253)) (node (lf 15637815465) (lf 125356808634426) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 6125057700878335901710) (lf 14564270279) (lf 14564270279)) (node (lf 16980517101) (lf 7969840213335401267248) (lf 16980517101) (lf 16980517101))) (node (node (lf 7527046280383705464964) (lf 15301910628) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131404458746023) (lf 139653412798566) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040714439) (lf 7010501419716539875348) (lf 16040714439) (lf 16040714439)) (lf 8121147447)) (node (node (lf 118209782145171) (lf 1117010363385823260) (lf 118209782145171) (lf 118209782145171)) (node (lf 101167352037526) (lf 846773493613166640) (lf 101167352037526) (lf 101167352037526)) (node (lf 66526963769417) (lf 990888685111476246) (lf 66526963769417) (lf 66526963769417)) (lf 3178773)) (node (node (lf 6509830169) (lf 1008901980485746734) (lf 6509830169) (lf 6509830169)) (node (lf 8523341883) (lf 8560081960708442816524) (lf 8523341883) (lf 8523341883)) (node (lf 1062977070777794724) (lf 6494001599448057430048) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3260741))) (node (node (node (lf 335889) (lf 3473791) (lf 335889) (lf 335889)) (node (lf 1417261) (lf 9298276008120105762874) (lf 1417261) (lf 1417261)) (node (lf 1679563) (lf 6936804512115580141582) (lf 1679563) (lf 1679563)) (node (lf 7449927759) (lf 990899682509619256) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731791) (lf 1008918473160097799) (lf 2214731791) (lf 2214731791)) (node (lf 132503030833321) (lf 9150548943038434689100) (lf 132503030833321) (lf 132503030833321)) (node (lf 132506252353743) (lf 7010609506107596963860) (lf 132506252353743) (lf 132506252353743)) (lf 16711884985)) (node (node (lf 5973155865) (lf 9297996777246626889772) (lf 5973155865) (lf 5973155865)) (node (lf 1116994424628740264) (lf 990869992742436876) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1117015867454455960) (lf 990906277297782806) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3490079)) (node (node (lf 29140078338083) (lf 117659824472116) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624713411) (lf 990910674673270796) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 7969840204539308245024) (lf 66527500755045) (lf 66527500755045)) (lf 3457359))) (node (node (node (lf 1384593) (lf 1026915281966759980) (lf 1384593) (lf 1384593)) (node (lf 103915728511117) (lf 131955220676686) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 990906276760911886) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 990899682912272446) (lf 1974385) (lf 1974385))) (node (node (lf 11879587985) (lf 12080021532) (lf 11879587985) (lf 11879587985)) (node (lf 33538930286629) (lf 9298276019115222040654) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839167571) (lf 1044956069761974292) (lf 5839167571) (lf 5839167571)) (lf 8523849849)) (node (node (lf 102264984453258) (lf 1116987273641623596) (lf 102264984453258) (lf 102264984453258)) (node (lf 104466222637210) (lf 6936651388628737638412) (lf 104466222637210) (lf 104466222637210)) (node (lf 1761487) (lf 990882088310046746) (lf 1761487) (lf 1761487)) (lf 3359023)) (node (node (lf 56628540203047) (lf 8412679166894570913844) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026930679425286276) (lf 6936651389728249266190) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052579048063144) (lf 6789149506826970382372) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3473751))))) (node (node (node (node (node (lf 90119) (lf 3227993) (lf 90119) (lf 90119)) (node (lf 127005875314855) (lf 9372080995515052818484) (lf 127005875314855) (lf 127005875314855)) (node (lf 56630687948871) (lf 7969669057857863204878) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 8560081973902582349860) (lf 909421) (lf 909421))) (node (node (lf 7379454317793767374980) (lf 12080021509) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812884109) (lf 15033172052) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960662733) (lf 6789077440436839301140) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507192074449) (lf 7969930296323065118788) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1812111379) (lf 1135007169977434140) (lf 1812111379) (lf 1812111379)) (node (lf 11363464596172608782356) (lf 1080987063388209236) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 48933972254741) (lf 6936669408524805292054) (lf 48933972254741) (lf 48933972254741)) (lf 8523751521)) (node (node (lf 33537051025429) (lf 9298276000423524368428) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504365) (lf 6493947545257412608012) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 7010555466210603302938) (lf 1843297) (lf 1843297)) (lf 3211569))) (node (node (node (lf 1204363) (lf 3359083) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 9298122883533751631926) (lf 7046766629) (lf 7046766629)) (node (lf 5436416071) (lf 6125039686479826386958) (lf 5436416071) (lf 5436416071)) (node (lf 1941613) (lf 990893084231794726) (lf 1941613) (lf 1941613))) (node (node (lf 24740957921293) (lf 13825064965) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015240155307) (lf 136354475212896) (lf 105015240155307) (lf 105015240155307)) (node (lf 12322920481182758518798) (lf 6125039689778361270292) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 679987)) (node (node (lf 810731505810817156) (lf 17046683676) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424767508503) (lf 9298240003512342544486) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 7969714098252183502870) (lf 119311441649815) (lf 119311441649815)) (lf 3227913)) (node (node (lf 4228079639) (lf 136351119769646) (lf 4228079639) (lf 4228079639)) (node (lf 1135011022429913260) (lf 990879888347234316) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 827491) (lf 990896381961420826) (lf 827491) (lf 827491)) (lf 3359035))) (node (node (node (lf 122887) (lf 3375485) (lf 122887) (lf 122887)) (node (lf 3959808043) (lf 139650460008506) (lf 3959808043) (lf 3959808043)) (node (lf 14564335817) (lf 8560027918612425900046) (lf 14564335817) (lf 14564335817)) (node (lf 15906676909) (lf 8560145030894435418160) (lf 15906676909) (lf 15906676909))) (node (node (lf 5301739535) (lf 16107233392) (lf 5301739535) (lf 5301739535)) (node (lf 8781505959783715651726) (lf 139654620758136) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750412365) (lf 990883187419037716) (lf 53331750412365) (lf 53331750412365)) (lf 7986798647)) (node (node (lf 963870385950048390) (lf 1144050653250650140) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11511025036863824265240) (lf 120959030550590) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136904298930391) (lf 990893083158052886) (lf 136904298930391) (lf 136904298930391)) (lf 3326229)) (node (node (lf 15033704600) (lf 9298276001523035996206) (lf 15033704600) (lf 15033704600)) (node (lf 105015911309487) (lf 7969840193544191967244) (lf 105015911309487) (lf 105015911309487)) (node (lf 108203214782563297027211302) (lf 7010555469509138186272) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260743))) (node (node (node (lf 79791760605869320014184452) (lf 94566925828124) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 117661435084876) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663115) (lf 7010609502809062080526) (lf 1663115) (lf 1663115)) (node (lf 16175194343) (lf 990896384243122236) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957261) (lf 123154228576340) (lf 5435957261) (lf 5435957261)) (node (lf 1080961229026328720) (lf 9371972922318135263308) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132506252353741) (lf 7231979442191768993812) (lf 132506252353741) (lf 132506252353741)) (lf 1007675)) (node (node (lf 10805780629) (lf 131952938975276) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 6789068428839538032652) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 6493974574551758274586) (lf 15101305037) (lf 15101305037)) (lf 3195173)) (node (node (lf 88255274414891845003001860) (lf 136351522422836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55530236715075) (lf 6124985643284297842702) (lf 55530236715075) (lf 55530236715075)) (node (lf 108807751488355205353373736) (lf 7674701306558673305632) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3244369)))) (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 6715398561535624495238) (lf 9297996782744185028662) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217821735768226848774) (lf 6125012664882062114830) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909411) (lf 990893084097576996) (lf 909411) (lf 909411))) (node (node (lf 1812062219) (lf 1080962875541815348) (lf 1812062219) (lf 1812062219)) (node (lf 8707709976289488486540) (lf 16912449620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793800333) (lf 5903651739295679725588) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057856689) (lf 8560262135479863541828) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10403094675) (lf 1135009369000722460) (lf 10403094675) (lf 10403094675)) (node (lf 12685090997) (lf 1144046255204073556) (lf 12685090997) (lf 12685090997)) (node (lf 1531272257522401300) (lf 7674539171474529533974) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 8121098337)) (node (node (lf 33537319477261) (lf 100067235512366) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860077) (lf 7674539165976971395084) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510223393) (lf 8560081968405024210970) (lf 6510223393) (lf 6510223393)) (lf 3424565))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 9372062982216054931510) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 7010483402019495477262) (lf 5973286981) (lf 5973286981)) (node (lf 8389501029) (lf 990896382766727206) (lf 8389501029) (lf 8389501029))) (node (node (lf 81000833945388945089052676) (lf 1106004) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015240155279) (lf 131956697071716) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448519) (lf 7010483405318030360596) (lf 14027448519) (lf 14027448519)) (lf 2039989)) (node (node (lf 5838675991) (lf 1008919572671741980) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730988573316399126) (lf 855765299705135124) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348821) (lf 990882088041611286) (lf 53332287348821) (lf 53332287348821)) (lf 3178765)) (node (node (lf 1288063580436119566) (lf 8855355985369596788782) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 138551150149804) (lf 7010501415318493364236) (lf 138551150149804) (lf 138551150149804)) (node (lf 13134568226422340206660) (lf 990906277566218266) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3522875))) (node (node (node (lf 1171591) (lf 3473789) (lf 1171591) (lf 1171591)) (node (lf 11611234443) (lf 9150548933142830039098) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 6789194530728616263694) (lf 1663051) (lf 1663051)) (node (lf 9298240007367613317292) (lf 1044956071641022512) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 783705509597364358) (lf 16644104312) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695688749) (lf 9298086866831360507980) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192721) (lf 990888684977258516) (lf 62128917192721) (lf 62128917192721)) (lf 8121032793)) (node (node (lf 3825410071) (lf 98967589650476) (lf 3825410071) (lf 3825410071)) (node (lf 101717107974297) (lf 5682236762817187397644) (lf 101717107974297) (lf 101717107974297)) (node (lf 136904298930377) (lf 7674701301061115166742) (lf 136904298930377) (lf 136904298930377)) (lf 3326231)) (node (node (lf 2617548835) (lf 8486322028001467220020) (lf 2617548835) (lf 2617548835)) (node (lf 105015844192430) (lf 990896381021896716) (lf 105015844192430) (lf 105015844192430)) (node (lf 130857454854342) (lf 6936804522011184791584) (lf 130857454854342) (lf 130857454854342)) (lf 3391821))) (node (node (node (lf 1384583) (lf 1089564) (lf 1384583) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 131955086458956) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124497688531386436) (lf 990896381156114446) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718439) (lf 8560172059089269456956) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956877) (lf 1117015861816655968) (lf 9731956877) (lf 9731956877)) (node (lf 3959857203) (lf 9298276018015710412876) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353681) (lf 8560145015501272629268) (lf 132506252353681) (lf 132506252353681)) (lf 139104127525053)) (node (node (lf 14563942553) (lf 8265060173910305767468) (lf 14563942553) (lf 14563942553)) (node (lf 94905178115550791936065562) (lf 7674512144379207122956) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 138553499295948) (lf 7231844337501482516506) (lf 138553499295948) (lf 138553499295948)) (lf 3162407)) (node (node (lf 125906229502117) (lf 8855355988668131672116) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 7674512145478718750734) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789404873) (lf 990899680899006496) (lf 132506789404873) (lf 132506789404873)) (lf 3424597)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 123157516910646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023109831) (lf 7010456380421731205134) (lf 127008023109831) (lf 127008023109831)) (node (lf 109412288176133264657432618) (lf 990895283120865316) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624254603) (lf 12214919222) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994343) (lf 126458199326806) (lf 34637904994343) (lf 34637904994343)) (node (lf 8117504253868195217548) (lf 6936669407425293664276) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1085498367919587504) (lf 1044956073117417542) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 29139004465171) (lf 688156) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996881045) (lf 9298194958719975735382) (lf 103915996881045) (lf 103915996881045)) (node (lf 47834326425623) (lf 6125039690877872898070) (lf 47834326425623) (lf 47834326425623)) (lf 3293443)) (node (node (lf 10478020867438799912972) (lf 8855274920576303972398) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 68723570810909) (lf 6051252709085342334988) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101272273) (lf 7010609509406131847194) (lf 15101272273) (lf 15101272273)) (lf 3359031))) (node (node (node (lf 106501) (lf 3473779) (lf 106501) (lf 106501)) (node (lf 12416524453) (lf 12482936890) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 7969714093854136991758) (lf 7047159881) (lf 7047159881)) (node (lf 8389500973) (lf 7231970450385677025328) (lf 8389500973) (lf 8389500973))) (node (node (lf 112711552868493) (lf 15033475168) (lf 112711552868493) (lf 112711552868493)) (node (lf 96218744414351) (lf 131956831289446) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967695) (lf 990879888884105236) (lf 131405666967695) (lf 131405666967695)) (lf 8523817079)) (node (node (lf 100615582834835) (lf 126450682986524) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 972859989528608790) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769429) (lf 7010555464011580047382) (lf 66526963769429) (lf 66526963769429)) (lf 3293453)) (node (node (lf 2214830105) (lf 8412643134799017001006) (lf 2214830105) (lf 2214830105)) (node (lf 69823216705591) (lf 6936768482219049484300) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638241477) (lf 6936714450018637217824) (lf 15638241477) (lf 15638241477)) (lf 3178821))) (node (node (node (lf 598023) (lf 3383707) (lf 598023) (lf 598023)) (node (lf 12550758563) (lf 9298167921729048674362) (lf 12550758563) (lf 12550758563)) (node (lf 5302214667) (lf 7969786151448175050766) (lf 5302214667) (lf 5302214667)) (node (lf 7584211023) (lf 990895284463042616) (lf 7584211023) (lf 7584211023))) (node (node (lf 927837190347636870) (lf 16912539772) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11216124826914660876304) (lf 1117004865827668044) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553901350691461164236816) (lf 7969822183543728963604) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 13872496543862660726840)) (node (node (lf 5972893717) (lf 8264961094718503436332) (lf 5972893717) (lf 5972893717)) (node (lf 136901614280873) (lf 6789041407241773760524) (lf 136901614280873) (lf 136901614280873)) (node (lf 1117015867454570648) (lf 990899680227917846) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3408159)) (node (node (lf 11476983971) (lf 112162266251316) (lf 11476983971) (lf 11476983971)) (node (lf 1144019321196298414) (lf 7969930265536739541004) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 130857387475110) (lf 7010609512704666730528) (lf 130857387475110) (lf 130857387475110)) (lf 3359055))) (node (node (node (lf 1384581) (lf 136348368306204) (lf 1384581) (lf 1384581)) (node (lf 95119232770189) (lf 13825114190) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301387) (lf 7969885230639977381902) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114718383) (lf 8560226102284798001212) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805715085) (lf 1008900880973791260) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 8855401038958056620110) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906966672) (lf 990906277163565076) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 14093884496544902529086)) (node (node (lf 3959660571) (lf 9371873825534146887724) (lf 3959660571) (lf 3959660571)) (node (lf 103916399583387) (lf 5682272791614206427148) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101255887) (lf 990879889286758426) (lf 15101255887) (lf 15101255887)) (lf 3375405)) (node (node (lf 8412526040113556504708) (lf 9371873829932193398836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904068) (lf 6124994650483552600078) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 136905372803273) (lf 8560226086891635212320) (lf 136905372803273) (lf 136905372803273)) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (node (lf 3825541159) (lf 139650191573046) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489772093574) (lf 7969687072256372719630) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958091) (lf 990888686185218086) (lf 1958091) (lf 1958091))) (node (node (lf 11476885643) (lf 102263641767994) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 139652339056726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898083468) (lf 7969687075554907602964) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1085497268139327664) (lf 1044956074325377112) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 83418980732527781374738436) (lf 15435874332) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772796951) (lf 9371981942711529554020) (lf 31339772796951) (lf 31339772796951)) (node (lf 12618104419557713690646) (lf 7010483406417541988374) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3547567)) (node (node (lf 2214780943) (lf 117659421818926) (lf 2214780943) (lf 2214780943)) (node (lf 139100906021045) (lf 6936696424625011425292) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890961569) (lf 8560136011600552755226) (lf 123709890961569) (lf 123709890961569)) (lf 3211577))) (node (node (node (lf 1155205) (lf 3449251) (lf 1155205) (lf 1155205)) (node (lf 15637881001) (lf 126456320278586) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 6936714440123032567822) (lf 15638012103) (lf 15638012103)) (node (lf 16175177933) (lf 990895283926171696) (lf 16175177933) (lf 16175177933))) (node (node (lf 918828891447050372) (lf 15436128358) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131404458745999) (lf 136355548954736) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893165199) (lf 7969732111551181389844) (lf 13893165199) (lf 13893165199)) (lf 8523800679)) (node (node (lf 819738705199775878) (lf 1144031961552699420) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 855785096552431766) (lf 846773495223779376) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 103971162662587912732344344) (lf 8560081966206000955414) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3195157)) (node (node (lf 6509830161) (lf 1144009971320127534) (lf 6509830161) (lf 6509830161)) (node (lf 4228309039) (lf 6936804511016068513804) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 6789149504627947126816) (lf 1892455) (lf 1892455)) (lf 3342661))) (node (node (node (lf 598033) (lf 3506559) (lf 598033) (lf 598033)) (node (lf 24741897609229) (lf 9372062984415078187066) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198019) (lf 7010591488410552565774) (lf 13893198019) (lf 13893198019)) (node (lf 7449927727) (lf 990906279579484216) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473615) (lf 1080976069681348684) (lf 3288473615) (lf 3288473615)) (node (lf 132503030833297) (lf 9298122895628379537484) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085573265) (lf 7674692292762348781588) (lf 123709085573265) (lf 123709085573265)) (lf 136904835801273)) (node (node (lf 10268893333) (lf 112161729380396) (lf 10268893333) (lf 10268893333)) (node (lf 1116994424628740248) (lf 5682263784414951669772) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1810635) (lf 8560226081394077073430) (lf 1810635) (lf 1810635)) (lf 3522847)) (node (node (lf 55528894275619) (lf 123157382692916) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624729795) (lf 1044956069225103372) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642343) (lf 990895282852429856) (lf 66528037642343) (lf 66528037642343)) (lf 3490127))) (node (node (node (lf 1646737) (lf 1116987274514333740) (lf 1646737) (lf 1646737)) (node (lf 130304812916909) (lf 136353267253326) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793849485) (lf 990910674807488526) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584161873) (lf 990900782423916606) (lf 7584161873) (lf 7584161873))) (node (node (lf 14027071633) (lf 1008905279020367900) (lf 14027071633) (lf 14027071633)) (node (lf 33538930286613) (lf 9372062995410194464846) (lf 33538930286613) (lf 33538930286613)) (node (lf 5704933443) (lf 5903651740395191353366) (lf 5704933443) (lf 5704933443)) (lf 8523849841)) (node (node (lf 18143888236565) (lf 9150548925446248644652) (lf 18143888236565) (lf 18143888236565)) (node (lf 855787295844155546) (lf 7010438364923710062604) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 2089175) (lf 6789149501329412243482) (lf 2089175) (lf 2089175)) (lf 3440943)) (node (node (lf 88858040197222780681601030) (lf 9150548929844295155764) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026932878448541828) (lf 7010438366023221690382) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8855486620552901755048) (lf 6936723459416915230756) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p29633 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32c473447dd905e1f72658c5ad1cc52f46020803f179a16b46778bd1031637b25e6c041007e01146738de303162f3264dcc9b0bda22fc1d888d30c5e1b8c4408cb11102197c1d8862f0dc600fc021824d07920a4446c83850d7e3de27dfc85710aa1bda7d1cecb173e06146b54ecb82fe062c5c54cb19d96226a64dc3b111a618bc3718c9b19623ef27c5c5071f1532c601f8043049a0a441ba886f196201047d18cb90302328a64dc3b111a618bc3718c9b1f7b226c4408ecb8716091c17783691d961e9a64dc5ad007e010c126829106ea21bc64d8cb1823622b264dc041008a3e8c658818119353eee373824707660da265ec07500e6070a5d7ccbd1b72062c5d74fb9860a3ede40c882f0f213ed61e38fb3875e0dea7d8c03f00860b6c124828c9f5f205c41f87789f5b188434d4fab9f4a1a6a7d4c7810f593e261d482909d7f3afc354477d90ae1df2623cf8900cd310615482af070530f661e8c470b823102714c66b09ba1a52612c07300ee0b825a9ce29007e010c5a980e3184938a601f80431c513e9e33486fa9f4b18841464fa3808200fc0228b750b5a2db2714c0dd01b62e5a6fec043008a37f471485ad1c493e8633385d09f3f20bc40c4f9d878628227b9c65b0b851c9e41e872700cd135626a8f7300cd3e6e40b883f10993e6610f8f089f2f058c0434f95855608423a4c8430e913e4e2a880869067212c41986a89f233e444ac838b129d3e461c7839513a13e2e7c5811f1f1f201439fc8450e7d3e361f78a689f1710bc2a24f898e621c927c3c76303813e160b2813e9f070b541a587898f421e227c0c55109de021a3ccc83f0f3120d641f88350d513c86362851b1e42170a3f2c7e50e6321143984f7f82de03f40434f7d81fe021a7bdc7eb0a153de637587850ded3dde2a2872980ce1ca44044f739ee61c9a7bac4d7100f201c7b9c83d0fcd3dc639d8769907a1da27b7c245071e0db27b6c2db1ed719b41634f3386820ce4088816302811fee11181e28eb719dc799451f8eb6129c2c4858f0a3e06c43fd883f0eb11d6e3ed87dd107e20bc3fd875b0a3e16340d84f698cde1bea197c6c9065d3d9e41f87fa9ecb20443ef4f638202021a7b0c7b50f5d208e41788229e3f1b9c1db8f1e9ebf1b9c17883b506d13d7627b88469eb7021417547d790ae1f5a791c5a91e453d6610682c49eaf03cc068432f82660cba7aac4070b853ade31c80ab1d6d3d4e05583ef08e53d46676818d1bd53d3e22280869e9b3d241c04f4b8e52019a7a4c6230ac91e8641e87a0905320a442587d88f4b203c3d24f478b9a18027a2c63f0d2920ae41586169e8719047a0c4611e69212609980c903611c6638c88489e7f1904273849a9e7b094c312446388c61fea79dc25902f60e0220bc41703913ce63358ef28f47019c3d1834c8aaf04440a345538a5e1472173c5530106155a171c2e700fa0b8a79bc641075d3cd6335862488c720fc42d445f88c6117c01945c78b52171a799c3cb0df5209e1e686fa8e431c8441386169e6308c415582e09e5f02840bc846500653cb61d0864b05153cae42787d3905e1f4a794c56d1d653c4e3268ef28f0b3c4c42a471f8e3e1e12793c77f104320fc4104f25848e0a7a791c4070b8d3c86411882f0ff93c7e178836886e3091c17883709e3b13f428d4f1b90aa215c3e64f1982e20d9278bcdc71a6e06646c34f1582ba3c22789c857108d1e0641787809e231e04417885c9e1f035c06a802700f60502786c20f0ce6084a785c053041e19cc7684f098696019c3d1c7a30e5320b43944f07808608bc0e981f49e0b0ccc1ad40b9807e09f405c4f038cda030405c863f012e09543124f0180821abc0954eff8b361a6a772c5cd087e3b9277ec1d303e61ad40f84efb86361abc35a8ef98472180277bc05507be116420c424b80a6092412582109deb37942158dec897312e41ef841884b70ad41bc81d704b53a867508ef5083e107425783db09293bd621c843b09293a8625c8ea09de709343124ef18ce211643124ee580a63b92091c10f02453bbe0be8eed86f23bae2b186249dd309243268ee788ba1892772c21300621072771c16d03853b8621d84af09f13b7e02a843f010d37de34086851bed3b761418ed69db70d8c357835a8623043c18881229db33b5c05d864d05153b5e01f80b89dab1e1c3b3c8450ecd3b3e0298ece9da308bc7684ed382da072a768c05303a6084a766c2ab1d993b3e109801d010d3b36029823104291f0642187c08f53138c04347578f52212c3ab4ecb8e423b2642386ea9d8f0ee406481ae9d8b0934148828b0702024c07c80ba8e3707841c9871a9d871b9436183c30ded3b0622480868c13182437588470e421e9c41883690c261aa2304c6090c1a1aa41b48ebf906a20fc3d54ebd821a04a275dc6e5077a3ac475686f68e370fbc05585a70b66205c38d87790fa23aa430a84729d7301ec2aa44f790ae1e9a278c4f100fe13da75bc4c708a211c2754c6391d510d7e2d3863306bd3ad622e85649d6719243784eb18dca0ef40bb838d048a0db2757c13303593ab642c8eab90961ea2754c0ab04dd3a9e177836886bf07842d9435d86be02041ae4ea587b610e435683fc9d47215c42a471d8e3a217a0e4c673041a175a0e3c1c700f60722750c3df084117f603d808105d517ee2fd80850bf9) (ReplayFast.packedGroup 6 0x17123e7c84b0f9d1fb642587ec9023212c40a472b90ae1caa3fbc85710391f1e42b87f68f2f215c3cb475590ae1d523dec82d0f791dc641687708ed720b43b54735905a1cd23e2c82d0f8d1eee41e87ba8e8320f43a047b5907a1f123cac7b50f291d7e3da875e8ea71ed43a947ff90221ffa3f9c8110fe51f5640887d48ebb20443ae475190221d4240bc82f10551e3e41f878e8fdf20fc3f747bf907e205a3d9c7b30f7d20363d9880c8fd31ecc3f447cb8f661f2a407c80f10491ec640787b08f17203c3c54773901e1dca3b6c80f0ed91c5642287148f7321143dc471390861c4a3b7c8430edd1aa641d86a8906320e4354472d906e1aa2395c8310d51019e39680668e4b1cac03347238e4a019a38bc72300cd005e38b80168e2b1c5400b4fd587de18c423980a30522076c2d947af8f5e1ed443086f686d31b9c1b4436b8dce0daa1b7c6e706dd1bae37186ea8def1b9437b45b18b4e16c22d9c5a70b651c6e31c871a9f83013c7e04d318c8234c27c2c0511f093d5e0278f569aff18fc6bf4cef8c7e33ba7b6c2491ed93c2e1178f0a9e1b014c78640b981f202e2796c24d1e59155e02885568973015425c425b813e096a772c2351dc9048e02081229fa7024c76e420f80a6083a108c0530421084e0298212842f014c10b441d80aa1072210c0550841106e02a841a8833015420c441f80aa107a10ac053042907ce02181f29f8b15ac75a40bf807e02fa05dc03f017504a60208128824b010409240d3809e034a06bc04f01ad3af60208ebc828301440a0414380a2050a0a3c051028d0516028814481ab013c06a40cf809e033a068c04f01a102f601f80bc818300fc06041278082049a09fc051027d04ae020812a83e3010c0f841f9808607e20fac04303e907de02181f687f701141fd43f9808a0fe21ffc04507fd0ff602283fc880301142004fb1809e3f12752c6411f6120a60228ea48c2f20a430b47138e26005a7e8c0ed1f9f109c26a49c1826627027e6c0cf013602743124fcb80ce047439f87249f932b044d482cf12d52de65bc8c85030a33fa739ce731bb616246ee4e738b1e16347394f8b82ae00f47c54fc79c3a38c41928d34895712ac2c984f28fbf196c2e2471d8dca198425286f70e3a1f7a7e2c0f5095a3f027e1c24901ea03ec1628ed105193f0604e80d09f7f094c1e382c69f7b013c02982c49f6b08345e84f118cc603247618f1105453ece31981e104d539a622884c7094934c616f8d30962f1afc3608b1686ab0d547344f9386aa04ec19e4f79979e33b40c58dea9d9f05bc0e64ec98a9e3e4a753c17f03162e4a734c353010d33ae55d8407153933a65f68ceb094633a2731c05100a60d02690cc0d16a206145f24c31986234840d28d6e9c470fbc6ff4e019aee34a40d28c389bff33c46d4818517a536fe55481bb124935fe33584db0d3534c633584e10d3534b62d4865f0d8e07f42e247a782aa3c22034c62f0dc63b2201acc3d006a3ec433688d30dc61ab4020803f00860bdc45e887b0c5e0e540f08069074e226c65d8bad05de091469688570f4e0dbc0c2886e9a5b169c40987770b6209ac2ec82cd0d2d01a601a80690eb62362034c2f7006a3ec4469887b072a1ab445e81e11afe225403483af00860f0c7084069806a234c17b86ad117a3ec443d81e11afe006c03a8069027e01dc1ad8895072a01cc02180791a623b3c1d78e091a5a0c946ff4d7f84a63ec47da477b905e1dea698c66d0bda1744155886499df00fc02284e7093d00d601a8c3c99cf359c6548185173530f63578888806b01a400e8077006a083c5e88c3d00ea0bdc03b835b00d2007410780410086220444a88bf078207f465e8e23198a0c047004cbd8de60f5261ec07500e630f446c8575039530f601a8c3d11b2329e1e78fa69937091c7534c3d80d201dc00e8035041e2f4417b88d30d5a01d400d8043117a220446c8895117e19a47d381fd027e30f443d839503c20ebc6ff4c3d808200fc021824d1de60a441ba886f187a22dc0dd8b999aca2e640c28ca6987b01a403c85790af622cc25c88a90266101c6984bd18bda3e825a9cd7f198605fc6df4035997a00d23bcc2730c4900d635688bd11a60bdc0398077006a0b844328779074e010401f804310f60e540f08db7175a32ec0c5886e8ef301cc03b82e10c5e169c17b881911b221ec1ca81e1110222fc33182430d7e2d4c1d88fb30c421a5c2ec85b11026205c42b883f103a1de42e2829704d52d4e31786e316a52ebe33584dd0d352d4e45f86bf1102198c03b8069003a08442d380730032033c5a985d90b623efc4094b53917e01a400f804300f21a5c33588a90836032461e48658bda2156333869690330f247d3403591a62f4440c803510aa22041dd889a90ab18bc3718fbc806b2ebc4698bd1103218bc2d3831d0dc601cc01a801900d21b2c1d888651102226c1c5824705de033c1b48b530f4e215c409878d0b6616c4182830b086205541168f08903300fc021824d052220645d7888110de0f1442a4baf9f4e236242ac041007e010c5d74819870a18bc2d386e307620f2446c8701110222dc33186eb109e2134423882f107e215c40c878f10aa16c437b86a30d820c1445983430a8e17643704bd199363e9c46c8069003a01dc4378bd10bda084436d833897a322041e28bd09963)) (q (ReplayFast.packedGroup 6 0x1147a740139e96019c3a687cb026a004c2044b0f8b761002576c9e912d60e1c5224ad59d7e20ba565c0df01ba3722502c0eb01c230a24fac0f3055e3a824f7c76d0e492706199814493731c944d7c80f0bcd0a8612382a0931b10e47814985839e078a4bac38d11f925664ac8387071223d24acc9590726242a3e7c39711e91d5e1dc82471d8e1d5c1b646278e022b020cbc6270ad22a9431387cf0ac215ac359903f124225d41c283a114de2a6454589e512ce046c29784fd0156142c0cb87530fe925d635986b111f629bc4a5ca8b13ca259c38d8aae8f9f189c2b485610afa1f3c55248fb849a0e023e7c5690ad613c40e386ed0d6623ec81f892114de0e0479d824d017e1f3c4a58e7312e23e8c656497182d604aa4a5c39312cd1f3e4b889f512a61f643e78eb6927709341bf483d82de40742aa4759961e2bb45028b210e362612313c5610eb226342ca85670ae615c45618ac11242189c54c8a8b0d8213f449d8a1920e2252c0c7818307320e1441e493b8d8229f453784510c6a0f0c840813310ba216c42c885f0fa63d9c38c875d0a4224ec0c7818308e2128c0d946278c4e41c44ba838515321b044a5c9a51296421a4bac3811e76093406b892112ea30b453e80c9134925d61cc89668c4f286431383852102252e42c871912771bac31a8a6e8c4f189c47dc253070121261cb89e4907b0e0479d824d01ae02fc4ba894b01922d3a313ca191372217c3ae88590e320f0c4e0884911f6189c375860d0c6a26bc56a8acb13de046c41e46278c4e1baa47dc39903120e0479d824d01ae02fc4ba894b01922d42424c9311276212447d498d931a416682c8ac0931b1d64561483d81920f1481d82ed107a216c42f878f0eba0c1c19281b092e325c44c6508f8a5e046c27e850aa11b03dc060508b82c20512844c0f101a9421e1e290858cc61bda841c1a5185d41ee30e8380a0bf046c18347598aea2a9481f856120f21d642b0905f0df51d6650c857f0b020ec41e58a7d1532269409980c903621d647b3907aa1032b0c81d8a7ca0ff0e647e7507d89fa147283dcaa51516154c54c50798792417c830507787920df283ac63111bd41ce03d82e8a0e30f1c837c253070541b608d850ca0d7169c7825069841a0d023f2c7e50161419e0888140a0cb090c818506382660cb2830c3c90df5417e3108382a0bb0f3c37d505b877a290282cc7011549415e0f085b0a0ab169c41a50538d461bda828c38b105d413e49083890d662792413c677104d413630686eaa0970924147504984920b1a823c2490c492bde0f0830495cb032420384a892e327bc81589f491bf0fbc2d946278c4e18d4317863711be25c457281ef1d8927060d781ad026627040648af6a08b1c643755043819229f2820c70b157d40fe0dd892088bf117c312503d8fda2162819c637206526e6761903b0cc626e281dc6611d8540e631a86ea8a3b04cc298851ca06f14c4284503582be04fa819c3950dd53c163328f049ebf09141c78f5ea063032433282a09aa306640ce8d50a05f1cac423502d810a02042ae502b8192199473450298ffe14722a9c1330d9213f42a9502782ca05123cac7950d51409603e80810389408e37d862106f5408633b86faa03f0de4312501d80fe072a3c4c78905ad406e0bb836aa033058409f4ff189fa3fc280bc07b0ab94056122836ca0270e0412983d4a023026c06b500f849a0dea806c0951dad402e231851ca0131ed43f347f19f3e16ba28dc4030a351fae1f786310f8f13f428487f10fd63e7c3e385af0a361764803c4030b9d401608d83970a1a1bac801c7f310a140061ed84189fff18c429784fd07de14242378ffd8fa61fc27fdc1771f011ffe3ff88309ff319bc2eb85cf046a1812066c255019a0b1a7fbc235041d3fd61cb86ea9fe70fc43d980669fe314c428d4fef9d42130a7f6c6e5077a0bbc37b883310b13fae04c80ce9fd304447f3c163027d3f96017841a9fc705c42ae4fe184760d6a7efc2c705920944109478b8f161c927eec25306f53f6e177836a9fb335c428a8d749faf026406b42d58e4a1e2c16a4fd18bba3c863188f209f9f18dc3754fcd826a3f0e3a48716905b0264068452d8d8a217442d88231ece20b428d85d90a5a1b827cac5af0a121fcc40d4f81848e0e443758f5d06d93dce07a80d49edf044409f4f558e4a1e2c16b4f33847a1ab42ff4f2187de16ba788c62f0dd53c3e07980d49e0b090c40b4f0387b6107277ec7130e2d3b660268fd09d9701347e746098dc61822750c04f1f990b6616c8fc2993716a4790485789da3e02425ce631e65211601f8f029087010c77e483f807e3b6241ec3bf1e2120ee3628f549073015475044ab88ee12aa3efc5a90fbd20de0c68eca905f1b9c64d482d8b523dca415c0531f2920963738f6e8ff700ec3fd481d82c63c1240ac0511e1d0dc61d98370862305a4188436d8dce0db22d7c5a70b5d047601c811c8b8716a42e141e5807607920f3c03b03cd078e01d81e287e700f41f943f1807a0fc21fac03d07e902c601b80b0815b00dc05640af806e02ba059c037016504d60248134824300e409040cb808e032a100c04b0401080e025820283ff012c0ff43f7807a0fda0f4c03b03d108160258204823f00e408f440b809a102a206c04d081910260268408881f013420745c58b52) (ReplayFast.packedGroup 6 0x62c08f41e5888a18fc0f24bcd8c761802590c59d0d351d3e3e5874e961f141c1ec83f0934702140418eda931b040427d497f891213ea4bec08120e525e6174823b047a1b8242bc43f083d1e7e30c861f09351da63b485370a6625e23b4c97d0a5e25fa3b3c64d208d1cbe3d987468be7021403e84f889c310ac3934413820213e41f6c08505d10f9e339820d0ba10f9630d862305150b5e23c848b0c49045e112803b0092053c7a5405982ae041428a81348023108c0088dc700b204046f38427085a37946f183db07f2104c6f481170b22108c2098de90022371c02c81011bce10b46f184351bda109c6f283db05ae03e424d85231ded0b5e2da83fc822f00446e380590202379c2138de5082637a416b84230a46155202cc0111b8e01646f18431084a10b46f68de51bce1a4c77080592172378a02cc0111b8e0b5c02280591bce109c21a8de51bda08f476f40599bd6104c6f482d70846167424084010aaa157427d84f30bea4282008c4131bd20b5c21180111742045c02c8de5084e10946f38de301f612146f5859d0802429c2ae4059882637a429180588633208c396405980b2104c6f482d7084615544c690a31bc501660088ba1022e00fc2098de905ae108c02c8559214a17cc6f18edf085a03ec6f341e58b6a0fea08bc4231bda3bd421a84311bce378c242909a8023104c6f482d7084600446f68ef5086a10c46f38de307b60fe429180cb8aaa136420c4011802236e421180cb1bc62c3c85683db1bca109c84f40cb802236e411c8043059a0b5c212842d1bca379c76f80f5185e045c06585c90b9a37041648299133a0fb44d140cb822e104c6f480111b7208e416b8043084a379476f842d1bce032c02a84230bfe215c2709092822f00442dc8db8819710946f284131bd20b5c211855900b3104c2918de880af08e40168319002f16e40fa401185ae00446578017216235b200bc26300ca42d43b38011195e032c11a8dc1039e0f9c17b81e30eda07943cf8de3085a379c02f805900ae023405883e507d6005c081811687cf0b5c09541e58f3e378c85a82630ece004465780cb046a37040e780650e661cbc3b487fb03ca0bdc1f382d700b2015c093812302061c4c0468d6c8f3f42d41318767002232bc06582351b82073c16b805f00ca108c092812b005e043c17b83f91ada078c234808d0ed242ba065c04105ae108c04380230249004685a876704c60b5c21180111bd6425c6e081cf2166378c5e6879f185e022c14c80cb1dbe021c6f28025084e0fe42408de68197104c6f482d700be0194211823f217637446f383012122078c7b880ca8f3f104c6f482d70846013c59090bb1bce109c3cf8de4a1771674240855d0bf213ea857c7330161425e16b842300a608d404390971799004685a876704c6104c6f482d700c6017c21190af001a00440e780ad1b821ccc02982350e822c8408e8de3060242e46e886df0ab942be85a876704c6104c6f482d7084642dc1808dd1047e1b7c2ae90b91bc642bc59050b9882637a4851c42d2146379a85bc06300be01940f1876d0e8a1cdc005c11d001602b2857c05f00ca108c0278025185e0ff404585ab215d42d677a8ded0862378c1ed84131bd20b5c21183fd0d5a148c2ac4767882637a416b84230ece37b477a84350862379c6f183db07fa0fe427486ad0ab91d9e3b38de32167425c6f547a18a2215523b3c767011630bc07a8de7084e1e846f250b1821e04923d0c4230f3f0f6c80e47678b6e098c2098de905ae018c02f806508460ff4200802f07b611a46f280b1084e1ccc6f387a109d2157436586df1ba20d3417b8301024e32ba08bc263082637a416b806300be016402b8065084607943b287670ed21c4c3cf8733015a04946578deb022e16742ae86cb0dbe0d346e850af815a07943b68736a15b16ec1fe50ab895e42562948418882b024c05d42d785ae37a4209c42f1bc610a46f283db086e37b4211901c85af104c84a8de7085a378c2138de5131a10d46f682d70846105480e50958b2e0b5c84a841321531b6417350a78bea13ea852c3db131a17ac1fe5095895e3bd276ac6fd0e0a2aa216bc41308463b546f382d71bc610c42128ded1bca107c852807b212a165c27c509589ce4252852c07b09e6428e2ce8dea85af104c76a8de702d632bc0b88dd100f6108c8008ef5214613d433e8693161e371c6dc830105ad428e209909f1dab108c213842d1bca40046f1441382d632bc0b8807b0846152476a841309e6379c213842d1bca378c84dc3db07f13b5684d8de31daa427e84f8de69dab109c76a509f890237aa84ec70b1591104e21190a10826379c84f8db9161e4272209c423084e10b42098de4a143108c6f68ef50862104e20983f91bc5427e21184fb0cfa374418086931b8e0b5c84ecde32137109476ac5231bc90b5e211840107f216ac01582d704ba098c05e8ba085af017c03281e91daa0b5a84cc08b0195425e2168de7085e37a42ce84251bca108c29184af212e3ae427c5097884a3794211842d1bce12bc2178de90a46107c2ce84311bda42562f682e6a127108c218842f084a37b46f48de50a46107c2f6855aa123108c2508427086637946f483db2103148c20c501d8b6e0ff27a7c09101de0342781c09501f602ea763c0fd1da53afe0e781e7040616ac2df86009643))) (q (q (ReplayFast.packedGroup 6 0x12402b80270892111471d8e3720e618345db4057a2fe38c41168e41044a380c02b805ca1ff141c1ec805921fe0fd28d3c16f096d017602e81130ac238fa590c2e7164238fa8d2c27708fe02ea8d1c5cb042219b430145bb8b7618028d0c6df06c5467e0138ed6a33b084c78685cea33717341095199841e38728cbd13118a146560e091938316459c5db5191888a40728c7c48f176e46360c2916ea31711141fe518982e2112c8b1d1630ab5461e3678540a30712fc068517f9c7e01745af8561022543660c28bb701ee086624780ba80bb086402e90d91c620cd470e8221043639048bc8e02a1b301748bf821f044a08b470e8e03228e390202ec21900ba38c40b1918706b53df6011801b08823df2256c3f1176e0196234806181ee02ea02ec10d199204446c280610432040c016802f043e08941168e1d1c06390410985cd1c7242b471b8065010605940b08e3d1b8a141c0bf872f08d20172032c22d1c820864016821f1c3a084c2e68e39005e08947019147215a38dc1ec82f70b7e0434664806500c2040c2568e3d0a0e048439e87c1081a14440a244ad805e0894701822d1c820864016821f1c3a084c8a390ad1c6e1abc2dc810d108609742e68e39199204446c2844b0ab212b486c817f1b890d8636e8360a1b30864016851121b238c48c383610db61ab472081f5044e380a86cc10d199201940308219020600b410f8225045a38747018e41042617342df8e3907b2451c20682f721b21f0a8bfc219021a461c18d802d0d6a07cc12e802f230639048568e371c62087c70e86af05ee33240888d85026e0cdc71a917f033a37128bfc21f1c3a3d1c71c821922fe12b6011801b010e181425b80f101fe19f45db8c511c76128c2565187a306390410c9187066a38748bc821b1c05461e0b182191db545a68b48c50a30b03dc76b5183844e08b470183131c6146060688c50a2ff01940308103004e01fc21f84490896111471c8e3b1c7a38dc28381210e861ef4587917d88d211ac8bdc0bb176d45e60168313002d45de1098e1c80bb055c01791730206047c39f876100ba16340e05175833e066c69a81111b0945ce28383f91c6d0f6e1ed843907f145c6073846b015d45be04680aea2db109c204516b847e021a8b4c2bb1c69459e0cf9165a14e31428b1c5911c7d458604880ef0175457e24280baa2bb08fc1b244e1809a13828adc01b0046021a3d0c04902961c5c3a487a102694566419881f0b8d420622384af2101455e24783f89fe701341ec8ff2a2ab19c42e85153812a025c31251518a4a45228a7c5250aa942b622290aca1af08bc86b5121807244828a6c03902ae10cc890514b87b2170420540b1811611ac05850f98c8243e28a4c16520cd1f960778ed6896f00fc07b8086895b10b4070846b01161f9426942b3895a12dc31242a985520acc312460d884601fc3db8b0f08d202ea083c10706020472138c07b010613e431f84f284d309a43068270a28f16e4783514582ca14940a051438096450639287a5068d44fe03f807d07fa44f601881f4a27712ec7e04f8582223e1289cc22506460d1a89bc16b024944d625f84189d7301fc75c51338436073c0f35131897e20b2002c7c51e960014204512f8c7e1272896c439097e4002760c1011d8144ae01e842f1e9544a624083f896bf0c5487a4837906e2d7c0c18b68a24f1acc35881f4a24b0a2c14880f901752046408881e955b177c5565123866a084a890cf4b0e86047a88fc0ef0122033a88ec16b0ab9446e0af810d024907b604081ed0255446624480ba93df27bc0f4400b8e4e1c8c399873f0015445e1989048a22b0244069511382fe041c7c5511180fa01ec1b2510f810602141b2510d82c2070a885c167025544260878128a20f176c55c51058b261a6a881c4f70f19440601380baa1ff1ef43a650fd81d23d527cac63107de3e5287dc4b51e9d43e616f869a90d7203c392486990d221ac04350f788820fea87ac169025543ce42c8eab06d525fe07d897ea1e31e2c16950ef81f613ca876c23703e943ae16d86969db3128c76c50e9847e0d6a873c083010217fa872c4490d26438e08084f89e8f10fc7a347298e5214fa804d00909a1438630c861d058d437e0b28527087a15627a3c2351e8d43761ed83fca1b71ef440450d98e7e047286bc1d303e1435607c8ed6a1a7095c1bd50d18bae3fdc2e750cf82d6048a866c0f902021262865c63f09d603dc24d50c98d221a2c31250c781fa3b3a85fc3ef217d1a7e33385ed0d291a7634f86190d39431631f84e70d2920ee2d4883aa187058c0a24f878e4e3e1a323c647051d430610883388f0f039416980ad0e621e1a85ed0bd08e542fe2d7846f217b1f5440d50bb847207e285cc445080142d6176872aa16709141b450af83a6083a757c3c31d5d032e06583f8a14f02440778ed701763d3c067876788b219e43b347b581c202bc39987b509461022852c6730585428e28381050241428630c861f0931127e24f861b092d11fe249847f0c49427e12b8380a13704741a387a50e891cbe21283d9023e1cbc1f8509782ce0492849c5c1040142460b18233066a0d823bac5c10402103c3e58774a0e700dc07387168b6b11142568625090716d424183fa9dc3038c01b8049020a1c8c39f8ee09ee31874311849a9deb1a3434386249dc3) (ReplayFast.packedGroup 6 0x38dc29e8d35029616e4043916301b2448421285231c7116e60a5805702de45a46e28e39084a3b8229ec44b045a015c08180230036059404380d90a7a44842128e390b6b149c8b1453d82223614046801b0896008c0b2808700c6054c0aa8dc51c6203142dc80f1231238ec62885110a4e38e41ec87b4856f05840b682b722da38e215bcd3508921d1c406873d0e9200e4013802d005e145402c853d0a823f1c1ec86cb01a2033c8d182b70b6a38da8b6c027225312c406844df88d2108c2d583eb07f638da0f4ccc9005e07a471e8507232238da116c04909be34d20f4c05d0162380c6648e3f089607a469a8165045907a602b8103029607a436589ed8dbe38c4180811d0e8a1e941a641e98296112c01c810303d2371407189ed023a0bdc1808e3121ff05c48ae49ed8092112c02b802f0e863d2c4f691691c7210942138e37225238ea4f6c5910ab907a62cf816f0ab9017666481e913da43fc5db81851b0a38fc0888d3500ba45b471e859f02de1b642ae516d80ba00bc2839167a03a38da87fc027004603dc05d89f11c7a141c71b90ad891e38fa4f8c44b234d27b66e2817f031636145db811122ce34d23d9c0fb09123c0c41f45498a0e45cc2478e3683d333242a4860d1a6a07a48c98dc48e5f1b2c1ae429381b203ac20a84891c7507a666485490c1a34d40588e031c7e07a48ad82931c7a1b64397429381fe38ec06c814b009200e402b810308663d2c3a1880902420bdc1808e310b121514365911083d3332405885490c1a34d48568bb71c7e052c0248e030072015c081802d00f605bc0b68e3d1c620c6c18081210e861d143b587a50526078c0f48985002a16ac70e853d1c72466c7a3831d0d960d2229ec4290f650a4e02b802f014e02ac7a5912b086638dc71d84810b420fec4f684fb0a7a17d44f842898512187414950ad8296380c02b8103004e008c01684b701ee3b5c0b7816d107e097471e8e3104920c04090873d0e861d243b589851c3a083c125831d0b9a016471c460d804604446c2817f030a37145db8161096d152603f8423087e112422584451c7238ec71e8e3702ae017409b8d3480bb112c71e84451c6e10fc71c83d9089238ec211807f004e145402e87c122da07ce25084a3230104de01c8057004e04446c28185176e429c05d8c5108d243fa058ccc90072015c0138023016234d40888d8503e604dc6e281610a9242b43068185176e38fc25b80f7214e02ec24490d9087e31442348e3b1c6e38e487fc0e11fe542b60b0802f215a38dc2838e3d1c7e1b64225872f8b3e1572306ccc9016234d42a484df026e37140b081f300ae040c0138023003643fc8908e3701b2021c76f84491c7238ec39780e708d245ea2a4c15522f238c226fc02d005e0134025917f1c72387409e843f0b9a107209bc02f0c1a33240588d35022236140bf815303e6015c0818023003600b42a484df1c7611240438165026e38f4283917f2242460e07180dd22cb45945db517f809a012c71c919b1c39137e2a481f3016234d40888d8519923f3471e81650896137a7e6c0eb02fe054c02b8103004e141c890804d008e38e48c18c508a9333240588d35022236140bf815303e6015c081802f00fe01ec06c84df1c7a141c890804d008e38e462885292269137e0588d35045b1b64292855883e702c469a802f0846152471c90ff1c6e10bc2168e3d1c760594293915b0832137c2aa40b1805e08b471c90ff1c6e02c4217842d1c7a420471d40c582de03fc8ad40b1845a38e487f8e37087e33240a580490072015c011802d018a45fc03d80d90e4e1ccc7e68dc5096e03fc0788bb71c763144058825d03e21ad40f9517f80363b7c8b4c16f1b8a3f3621f8efb805e148c89a8b21a2ea3142062c0c51c7916e603d84b701fe2edc2358e3a818b16e41168e3921fe38dc21f8cc902960124096803900ae00b40fa82f721461cf43a1876f1e9603645908efb0b7e173470e8fc7022608140629196964300b43e2c31303e908b6664802f0a9208b471e80c70c191ede0738e3a818f14540a580490072015c013802d07b2141c3d990a305ee07d42d583f50f6e1ee43e080c70e451ece28a804900ae009c39e87430f823d2c063c40901b212840639180845b1524116831d1992052c024812d0072015c016844b21fe38dc1ec87c50e2e1ecc3e081f503e60c4c7e38efb1e1a16fc357840d0c0a14443208b208f8b0c740968023003600b406c808702e205bc7188fc71b8a0c8c10780dd22d11ece2d583d9063a052c024812d0072015c016871700ce1f043d983f308d21f147e6821323423f1a7e6c44b0b7e17ac20685110ab11f16225831d025a01ec0b88e311f8e0c8c109820f1c6a16fc2f482bb0816314425084a309ea38ea2a4c42521fe38da116ccc90296012401c8057045a38f422590ff1c6e3f3471885490f8a38fc2c882e70d963c223e2c0270046006c06c808702de371407580dd1c761d3e62884b501a115261ec844b0092015c08180230036144409a874f0e961d342df87b90f8a3d2c20480d90942021c0b785490a9a371430080e301d616ac5db8e3b07e611a48774fcd8896012402b810302e21b7c8ad918901b214447e6474f826a1d3c20650ff805e42b2116c02d005e08b4306d0ad1c6d08b602c874b0e7e052c87f90a30b560bdc0fa405d8296)) (q (ReplayFast.packedGroup 6 0xc7421e83fb176e134c628853d1c76128c070840f0f96019a29ec02722bd134e016805d1c820c7421e80c700ca38f421b805b1992040c2698fc70b720d6c17b8f4f023a128439e87c1081d134e18e805d08061236016919c87f700b402e8e41063a10f40638d3500ca38f402d8cc9091a083c1fd80e701b638ec6288f7d057605b471a83231c610fee0248361086e00e402b80270e2e1f042078e3f09420fec8c0448d863a031c69a804900ba39040328e3d086e016c664803900ae040c7e385b91efa0d6c71d82f701ce3f2a21ec5bf0b8245da1fdc1a50ac236121b0c4370072015c081802f00fe036407b80f109c244845db8c510e660a4e8b9808b040711a405740c79a6a012402e8e4100ca38f421b805b199200e402b8103005a0d8471c8515040637140638e370526036407b80f101fe138438b8bb718a238ec39d87c10e92128c84c840f026a0a542e0831d2331031e0328e3d0a2a0174720843700b6332428383d9018e380c2d683f50f7220148c3429380ba39040328e3d086e016c6648057005e0a4c71d8f7d088205b471886d51c7e1684240917309f60fec2a0867d0b5626bc405429380ba39040328e3d00b633240138293087a11ee5db844d843238fa21ec05d1c82019471e816d1c621b540418049086e016c664803900ae040c016802f01ce41cc7a58e3f0e92202409a8541063a16e419191731e1a083c71a847b091a0ad43124293809210dc01c8057004e38fc10c8bb701ce3d2c40481c50b0e1b3c2a142039c8238f421b80270316080c1498bb71c7e113403f821886c334d4013836100fe10ec21c8e3b1c6e45f41f980651c7a3324283804900ba390421b805b0072015c0168f4b0e461d0c3dc90a307ef0fdc17b85ab0b5a07d4701440b81d6102a1f9c0e701c245921b0cd350092017472080651c7a10dc02d8cc907e614441b082938072015c013802f02fe062c1018d85176e38fc71d82930a92102e2c5872887e700bc1f8d13518a245d41b0cdc51c7e0d362ca81c6856f106425791351c7603846284065816237140328e39087a3bea032c0b11b8a0194116c0c51c75080e0c58bb71c7e05c607d9118818b009c8ba8c51016712d407a80d080cb013402b805d1c8210ac02d8cc9007202c46e280eb1e961d0c2708733005e0314041807b02ca05c469a8e31040638dc1168065016508b60c5822c816702c46e280eb00b63324081802d005e047417b83011c0607c412e80b3045b2edc8ab8e3e8407332401c804d00ba3904215805700b603ac39187b9004e0f648be820307e503166648039009a0174720842b00ae016c0588dc501d61c8c3dc8f4b0e86040c013802d018a456c2218e3707b245f41f985ab0b5a080c7018d3503ea044417b8d8502fe0472101c04d00ae0174720842b00b6332401c80eb1e961d0c081802d0b5616b470181f505ee464c08e40c580ae0174720805b199200e40588dc501d613843b1807f018a161c10191951a69080e2c380b11b8a016c664860d03810316062914f1a69031602e8e41085633240588dc501d6031418e8cc90162371402e8e41085603ac062812d080600b476d919d1f8d031601c805702061e82058c599038d019623483f880c701340888d85086a00e402b8063176e061404680e7188e45c2031c16f01ee38fc2cf81c480b701747208cc9005a052403181530296055c0aa8dc51a6a38f471881111b0a016c5db8185011a02c471b82011c720f640328e3b088e0312100c43d0a4e07a636e9162816300bc22186dd07fa156435a813d06c1019623591710e661eec1f985ab0b5a1f14701405b9992052c69a81551c62055c71e81531b8a016c031814900ba39040138023005a03dc25b843d0886111c71c8e371c7607cc03280b10f821f8c33f84d281630f648a5840b1c3a16fc891405d9992008c0f4805d02a6055c6e289f11c7901760f4805d0162380c664802300360adc1008e3d089627c46e28203010e03bc5904203804627c46e2844b00ae040c016816502e234d47188301023a1cf43a187450ede1dac3d291391c6a080c116831d041e0aec590422d820638c402b909a840738747e38ebe84030adc0f4822d00ba332402b8103003600bc291811f0e7a1d0c3b787bd069a14f423490ad1c6e10bc8958b0f07ee0fc471c85ab002a10fc76f8f470c0238742df820104060a542dc8dc501ba03ac6288e3b096244522dcc16102da3f1a29eccc900ba08b40f4802f0a4644041a6c0570206036407d914d1c750ade0f4805d0162380c664802f056e0d3471e85238a0e38dc71f844522ad0d363658057020627b215bccc90162380c02e8103023e1d143d286cb00ae0d320f4c05d0162380c664805702062edc0f485231c7a055c08f87450f4a0adc365834d8db638c4180834c856f332402e822d176e07a42918e3d02ae1ed4081811f0e86015c017853d0b720adc890914d225610a471d8e371c7216dc20c860509b60fea15bd15b1c7a055c02f80e301ce036c6e28e3b056e31423dac0570206108c22487b7224116e62888bb703d201740818cc90a4638f40ab811f0e7a1d2429e915b027234d408981350a560c740169131233631447e3917502da371229ec10302ae047c3a1822d00ae00bc06c914d225638ec71b85b70c0a13ac1fd4523845a015c0818023003600bc22586d9203a) (ReplayFast.packedGroup 6 0x7a6003807d004e038406d81e8811f003c69a81111b0a023c0268069021a332401c800700fa015c08180270f861f0438a871707b2038406d8e3703d338ec8af8bb680d3003c69a810d1992001c040808502ae055471e8e310dba14948b1400f801e1444003808501020c9c71e91630db2001c0178085001e14440348361045e39040f483271c7a44d417c8c51034a3612034ce4103d2003c2888007064e38f4034822f06c60be67018e31000e02140409163005e043c664831b0d5a0c041fe8e370b5a2782034c00f1c72146428b8e4103d238c42888007010a02041938e3d22c604b459f8b3d1c3a3f1c2ea85c106c6043c19e8cc90d5e1ab435589cf145628b417c872b00d10d8e003812d001e14440428081064e38f48b186af0256044a0f4c00f0a22001c0428081064e07a471e43618832455420e4327801e14440038085005e14541f88e38801300246e2431f81b62eda15bc007010201f415b4293800e0214017850722e60c9c71b427784ee1892101d0a7176d0776003807d004e3b5c8d28e3e82730c044c2825d1dad003e0078dc5000e0316040807d0385003e024812d000e01f402b8103004e00bc0a681991b0a043c6648039018a38ec075805b1e961c5c3a687c1026a06848ba8e3518a23fac15d80d1226238747e384a11c7208fc007840e815f073c0ff408d85ae02ea007c5c11c81001e003810f021a361469a800f03323712032c4a10831016e2118064801f001c0b3800f00b6456a032c435085a01768b38e4080b7043c6c2810d1a6a03c40d28c50801f01fc0038167001307142ca8e3e800f015c08180270046006c664803900ba390402d80651c7a10dc00781111b0a0a4c09c8161000e38ec07f8f7d010e38dc21d85071c7201347f9912108d206148bd4007801e04e40b080651c7a332400385071c6e002402680471c72314421c80f122b500260138cc9001e04446c2813900ca38f400385071c6e38fc86c829300ba390421b805b0072015c01787230e62002403f80f722e62edc234916e801333240818027001e04446c2813900ca38f400385071c6e38fc86c805b00ba390421b8057052600e47a58743023a0bdc39187310e2e1dbc0b08023003600b40178087043210e45db8e39011a02bc056846904ba0ffc0f88e030602077471880090352314406782952126387435690908013207471a400782720a4c00781111b0a017472080651c7a10dc02d8cc90072015c0818027005a001c306818500fe2edc71f8061214e08642348c511c6e011c7a587230e861ee41fb8120800f003c09c81610526017472080651c7a10dc02d8cc900ae040c01380230036448408f804d008e001c00487431c72314439a87bd01e2021c21c8e3722e212b209cc293001e04446c2805d1c82019471e843700b6332402b81031b8a05fc09c8e3b0b16080c71b85071f9a3e2c890807b0d961b540258e311c3a0cd41b14203822236140bf843700ae040c1019121009a011c71c8c510a5244b2101c58b0072015c013820300fe10e471c81f30cfe3b2a101ce3f0b1604446c2817f086e00e402b802f22e615242348bb7011a02bc399873909c21fa471c84d10942425209cccc9001e04446c28dc502fe0a4c02e8e4100ca38f421b805b0072015c081802f063e2edc0468361088204e439191210e62080c8b941398046006c017804d008e38e462884b101ea106409c808686c30a4c007805d1c82019471e843700b6332402b8103005e38dc2839121009a38e421d90aa863f332400781111b0a37140bf829300ba39040328e3d086e016c02b8103004e03ec18f8e370a0e448402680471c7244a4628431f81f614f2149c0d9001e008c00d8293010e05848c18dc485270a4c1f98e3a8527020c0138293176e036487d8c5101ba371415bc59b03890a4e06c80db0e9d08b62838e371c7e10e41ed854909021edc5db40c7887612c420c40598a5208b2007c05d1c82019471e843700b6332402b8103005e34d402480c7001e38dc283912100b2144428a8e39045b0adc21d8e3b01ce03845db8c51097e3d3a02cc4370d9e019a007c0c71a6a012402e8e4100ca38f421b805b199200e402b829300b23714007840b0459003e21b836105260124007831e86c3012401c8057088238ec075858b1f0d003e71f84370072015c01791730a9211a42408bb71c76038c2c5907309c23d2c3e087330fce202405784d70a86003c2ef840c863f38fc21b8293009200e402b8103005e38e421c83db0a9212045db8e3b01c60c7c2c590731e9638c43a48743101204d408e8543063a0bdc3974293809200e402b8103005e144428a8e390872106415b84a1095e1c9c8908e3b0fce14bc8b9846909a101660138059176e03dc226405980b238e421c80c71a6a012402e8e4100ca38f421b805b199200e402b8103005e0c7c718816d22b603640788723224231443988292863f38e421c84370072015c081802f167e2cf436a80670a0645cc1fe85ab063e38ec193c4811c7d0c7e02480e720e61c943a4880f026a178c2f3831f064a0c9c329915880cf047c7c7854080b3031c69a804900ba39040328e3d086e016c66480570206009c017836100ce01643a587490e7e047c71f8219176e41cc71d8441090245ca033ccc900ba390402d80651c7a34d402480c706c210dc01c8057005a)))) (q (q (q (ReplayFast.packedGroup 6 0x120a00bc239002d125e32e883a89030e8447d447b81c22b2a237c0ed140911360b189c0887b1afc3ef4439846220aa1b8c6e706e10c460208310812302443f2441d845e42ba207c1672161103621c90dc81df03bc88a440b887240021fdc1d31e150fde1e4837a87eb0b6c82543f3889615721f8c4490d2608f4302436382a20f6428a83f521b615021b0c0fb01810c9e21d84af083d004e22285ba800b145408581348003013428a8013000a00043a681348637021403f82e10cda0baa17cc66b05d10b2607a84b510590b0607c805c856f05ac858429382020baa116c23d1d810286050809f0c49080e07d915e840319ac22c81f38c7e18920f4c1790065079e15481dd81e63a820e5c45108dd04fe7fa82ed205d04e621d841a826f059c0e1412185921884160411f878a03245f641079d5e1d7c4308ec280b7016c24a4103892e126c32290dc80cb01940d740cb81060ff205ec0f11059023e0b08069a0ce1592032c75d10bd018e015802f02fa159202fc0f700bb024c76b405b8c9a3b5c24f4057880e177464d40158a520502007c163066604fa004cf4b1012150a003c057001e002471e80150a22001c02cc0850102155202bc0091c7a00542888007010a02048b186d91c8210ac02d400f80ba38e40268587001238f4034800f1a6a0434664803900ae166402c8dc523063e1a02ec0091c7a003c69a80150a22001c042808122c61b64017841d06c2081c0a24009802a1444034800f1a6a0434664803902223614003808500ae00bc02e8009052645cc2978e3b08d238fc2a48bb701ce463439987390e4e1fa402684d100ca38e202ec42900b7016c71c400980d2003c69a810d1992001c040807d00ae040c0048e39009a016489091831b8a072c0078d3500d20434664810300b2047c3a3880d000e161c2a286cf0da6390411f8e3080b3003c69a810d199204446c2800702fe371471f859520490026034800f1a6a043466481111b0a001c040807d00ae040c02c805d18a2011c890817f001101760178007010a0054288913480b300bc00780591a690056034800f1a6a043466480070206005471c805b00be390411c823f00ba380c7188e3d0602018c0908747101a1b4c2a04063800e017c72082351c3a012c00a8e3900ba38f402d8069001e34d40868cc9007204446c2808500ae00bc116852322e61c8c5db84690e62463202fc0151c72016c034800f1a6a0434664803902223614003808500ae040c017805f1c7a018c71b808f017a08dc1178e311c3a1b540258067045a45cc39184691c7e1cc48c740bd80c638dc047805f1c7a005471c805b00d2003c69a810d199200e40888d85000e021402b802f1c0602f4116917308d238fc2478bb7231a1ccc3a08727020e012c71882331c3902f60318e37011e017c71e80151c72016c034800f1a6a04346648039000e015c081802f023e019c3a186d51c6208cc70e804b00b23d2a047c00f1a6a043466481111b0a001c03e8027030a11ea031c0151c72003c69a852900be38f40078d35021a332428385d9002a38e40038085005e018c1b0805f1c7a003c69a810d1992001c119822f1c62380c18d86d5060227fa031c02f000e021400a8e3908321074338805f1c7a176402d8069001e34d40868cc902061b2c03385d103ba1abc1198e0313f20c04718405f8bb2005471c800f1a6a043466480070102021401782010a4e38c48b18419083a19c42e888290d5a1abc1178e371c0616b418089fc80b7003c69a800701020214017805b1c76017c7208437086238f471b85270195017e017800f1a6a016c71d805f00d2043466481111b0a001c03e80570206009c11a8239047e38747018e310602017471e829302421d0c39a876b130a44cc12e84df231a10bc5db8e37090a02f202ec00f1a6a001c04080850db216d200ac007010a00bc00a84250856017200ac069001e34d40868cc902223614003807d004e023c70e822f046a390400a817f030a371471f8bb721b21ecc71b8e3b026e141c0318e3c802b003c69a810d199200e402b804d00d2001c0478e1d045e380c1198e310222361408387431e9601f401391831b8a00540f98138802b003c69a810d199200e402b804d00d21d0c7a591831b8a1d143d2876b0e7a1f04003808f1c3a08cc718822f1c060c0411a8e41010201f4013840f081200541ec81e71c6e17740f4834918a20c7406881450aee072a047c04d00d2003c69a810d199200e4003808100fa015c0818027011e314406880cf09420a5415b8e31096a38ec10182f91c0608e472085c1081e1f0c3e487c10e7e1dcc40788030e2e04741028345063a17940a284cf0a4a150c71e42f9811e31440268203000e01f401380d1096a38ec15b8e31094201a40078d35021a332402b8103060204743a183f30009080e0078d35021a33240888d85030a080a0eec00f1a6a043466481111b0a06140ee8bb6856f023c6288027000e01f4067829501a2128402b8237047e380c72081cf0ee9023e003807d004e023c0f98e3b056e45d46e2408f801e34d40268069021a332401c8057011e005420487c10e2e03740708dc502730adc71d408f809a01a40078d35021a332401c81111b0a001c03e8057004e023c20784090b820f647208e37047208fc7018e3103d23d2c39287430eda041c09c8185176d) (ReplayFast.packedGroup 6 0x448a7d7c11f0e0615fc5554f398c520b3c82b8faf1f6526d60bb8d9a80c3024c03047af81d23e1a17ac7031555047e87d90af0f5e1adc3728f81154a28ec31e811f0a320e8479c8a79134226d4843885d21e629a422882f4a1e73e041d0863d21e5047e7c0863d123616ac4b1910313be046c38d8a6908ba15ac879912b14f2159488483751e7a26847eb811ea25719ac26d8ee7081a1252881c6b31f0143ce2b586f0a12b19840bb83bd21e61bda812c2ef048a07841b7910306152cf605583ef0c6644aa3d7c6b71f022a9448d8b3d0d66277c08d83890f5e29a41f7909513420eec41787ad0f563e7c3f78f210d9e143a3d7c91b0d66277c1c483670ad641cc81289a1136a0eec3d7882ea2573e7c3e9877b1e4211d440285d9098a16e259ec963048a246c1c68f810d66277c08d82ef0e3607841858a690f1a3f1427b8b3ca15f43ec8578aa51556206451d50af8dce169c7c0891b1556209c857857f13420ec454984fd0d761acc4ef838915ab0bbc56a51238d763dea890c6b115414466050817ca1f743ec5504f7b89fa14c43958f7aa22b192c378430585de0e1c26f81e1060943ee3588f80a1bb18f437850db81860b2a86cc4f710253e067c08aa8a167131434e4f818dfa42cc7c08aaa8e43199422887209f030ec441390b5134215fc54984fd0d7643644ef891b02ee3e0431786b5154143661c582ef0c1142d61e48a3aa1671c2437e90af955642b67d38aa4a157188414750a5898a1292851c641051910f62ee843ca137190414750999e0e0b1284ac64b049219b416d8b0f0d2e1a6c22490ef09e60a3407a914705891c5616d87148b8309242e05093817e189c848c0970ac940061b087b50d353f567ae882493830bc426984fd20021fe22efc17f19c1057e0af85de8ecb371c69b819f18a50bd63e98f9f0b4e18c44e08fd483c70bd417987130eca078a46fc63107de18f433682db1f8e0f96124844f07ca0a3c0ed80a3217a237a83ed0b90802110434a4eb38ad63aca800c6e71d564002773c4db1dce20aa4dac663136941ce3368ee8936b19844da4f3d8cda3cf2291c66d0a45418e11882e087db01fc1f6504b8cee3ba2823c3b11f4d40de27283fca05f2d0c7e650259afe18fc378882b04fa0e9280fd10309c140760bb87568d4b1a941c1501386ee1892800c613106520ae31f84db10553fce6378d53033e37aa7f7c44108013fae0bb8d6a9fc706445c14fdd879227f61d0900e87ef09341fb43f387e6112c4fe4fcd8d7a42d27e5c66f0b9d3f1e32590469f1f110c2004f7da21e3f8a4e7c4fd139d37665cf8ddb08d637627a3c6d504123cba79cc2530cda0b6c7de8ea5078e41c416182091e5e148a793c4e70c7e159c785c45d0935362e0bf8d8a9df719b41ea4ee78122130a770d153017d3b7e03e86009087126c421849c9c7b0bc471e46a5849a0eba309c6130d4a0da271ec4fd1c793b6e09681fb06813b067608dea9d9706145d34ec186ea377a75fc3ef03953abe36490629cc3114440b4e3d8d921822285c17f0a1538e602980550bad38de311828c8ee307fc3a6c7710e9938c60e982109c3b19142de49f18b5227c264dc07b2201311e26481ca976f18cc7cf877b106209b41f180a3093d2cfe2838df8906318cc2d745098a121fcc4184b3d82ea0dba590c4fd206d2c3e33c84610c492b2e1fe849e945b083419c4a2b841a0cf211fc3e7047e0722502c46b19ed27fe2358e5c93fb020430249f982fe3652391d10919b11c5612487230e2a0fec14549f18d8a20d22e2c29f1e4e17124f6c66f0ba1273e298850a9383090440b49af8c36188c1484985808600fc1444975805600bc0be484389c60ff241dc4d91057116424d48299cbe11ac5e1480f8c7e3b9a406d1111dc5202e6e58c59033e34f2402c0ab0c7209b2401c08100f60b823f4c45108e51f966718bc90316377a3f1c639102d1f7e11d82e0801f044400747cf8322377a3e5c1871ad11f26126839d07011f161ce900e8f870f2c129837e8f83333c6c681851775124623e84910c491ef66ca8dd503022f0a3ddc97d0e651ee68a980ba8f6f449404982908f6b03e406047b38c321ea630f84948f4b110c1fe47a198d6377c0cf8d4c8eeb0f1c7ee47638ec637121eec3dd07f11db6809837c8ec72edc0c08d848e9f06646e5474b80fe1d2604181c28e8f372c667817f1b191d1666c8d95030a2f0a3a0c23304211cf607d805c8e7718843118fee8e7317f4399c0fd03851cc610690a48e5f398466c85071cb91c8e147916102411c56147916120911b561618f570595171e41185c68ca7393466785071c91189e04980be847f08fc21f86048c1b190434d432b83fa0cac14f85e78f021e6a2f1cfd701ae026c1c045df821a05022e0c66d05b6190434b828b0bb2076c2da45bb88ba18fc80f425184a208240ec45b9859a1a722dac62f0b61152622e8f128a8b13a43d445418c8214f6126828a8a4f1774696452384921904312451d887e106228cc64108c23ce2032c6630192019437b451781560e4c5d644e185de0e2480d44df85de0e1c85943058f5a1eac7cf878f0b621b44182400188520002033c15700cd135e364851c86c710a41b144d38d9241f2267c22f108500160a8800480c7119403144b18e0e189a257c38712e912b61ca87ce802708e400944838892)) (q (ReplayFast.packedGroup 6 0xb6c3e3828e969718fc89c47cf83161f3a59cc6c1167127063199056937700ec8a1480180fa18123ffc63320ae07847dc46bd8c7e1a5a284d121229a06b2183c709158506b63ff86bd0d960bc4373880113760c1c29b81ad0ade2494539857f05ce2a745a584fd1ef6142408d8ab30d6a27a20d6c3070afe06b44e08e3d203e1acc4ee4e3d938224620d6c1ad0c7a19a41b3831d070a3e9c37886b30abe0f3c71e8fc712b106b638789210afe40fc54c83b502ee06b24ddc57510031ffc1b8880122b20c1c29b8ac914ea1acc4f5811b13761e4c3f9850f07de1ac455a515986e21ffc1b3915f159215a4358806307fe1acc8ac83ef1569457e3ff837114e9456e2b88a9ea2b31b2c18e915506ba39728abc6b313d545561a289ea8d9f111c27945098b4e14241f786310d9d453e3878ac28fff44843ff914d8e16452e2ba811e8fff1ffc8a5901f1249452e3ff901f224215fc7598919070a27028a3c70f158144863ff8371124e407e1da901e9677139c24d849f0f3e116c8c590c490030dc449347ff8ffe200459d83071c7b23f42bf83b502ee06ec0d689dc967715d4400c7ff06e227aa3ffce3d060e200438585370d7a1b2c17886e7038e15fc17386b31b7e2a7459d84fd0ffe135a400ce3d060e1c2c89041ad89fa135c09988010ebe06b271ec5751c7944e6273869a9c7b44e41b88927072215c41da8e3d153d44e62ba9120a267110c2ac51318d662b22890c6b306e22b224e0c3b50d7a27027afc6371ebd42b604190ac9f971ad4559451b8a363f2a881c5e90b7943ae03d84f2a02f01fc80b50ad80f613d280fd01f1375185e2288616a0cb19bc2e88fcb03f6100c151904f894e3d943c1498b868a262a7ddc2f11f7540be55a85e115853ba6320866d21d51f8e33087e29cc319cc774445f8cd6117a728c18d19191c5631a8e608c1f169c31884d38dce198c123881686e31bf4269870515520edc3798367063a24941e8817706e2159c2b88a9d0266354c2ab8da686e3134c37e892502ee1c0c56087051552183c18e8e510c821c544d483711ec221842b9903b1501394626986fd124a1c1455486bd05e225ac1c68573212a2a023d4c63f09ce112c22187a92189134e3078e510e061c1482784d3215a246a269c63d205d118e26984632075394635986cb063a0d743078703076e1bcc1b3906513ca0d141e88e50a0cb1c148328307150d419631e860f205f15a437842c3849219b416d82c29e3f1c0c560472d8cda0b12307c7050c1e0e1435e82f1122e2a1c2b9909514ed183e30783850dfa3b54492872d0fe315cc540472d8d7a0bc484a46cf8e5a1b3c3f846138ae6047a307c6b3205e0e142b883b70d7a0bc4373860f1e3e184c30886f710b61e3c41a84fd20c9183e1db86bd05e21b9c3d58f610f1e21843079065923226ec4ee502f8e0a0c1a7e6c66b205d072e1f784c50395183e27e88350c1e1bda59cc6610ded26ee17891028f1b198c3c648df977e373c0c08d909023092416247ed8c36187c34b47c7a2c20b123cbc6730ba11e3633089ba8c8f139c34e43198b520c6469644118bde199c20885ce8a13169c1f785088c530b3c832450b819231f2196c24d0c8d047e08f8a17060f18a41d886bd1672142c3f687c7070a0e7c48d89df068a0bb408d83070f1a1e5c196813322651f1e28586b115422ce431487ed0796268435e88df152614c47598a69102218c41f78aa30cde1f1a46fc57f0fdb2aac372850b023e1b2c48d86b313be0d741a282ed02361fb41c283070f1a3a8c46f82e7152613f42988b411f99237e2be903b14f11fb62858aab0e06237c552450b9daa2aac59c8629079626841d885810afe29e454980c909fa14c409984d30ff220043f6875f036206cc285891a9f03093417048df9672246c314811f07aa19b47c08a690d66277c89088df0e36258a7c0c5bb1f892ce648d9139226228ec31483b10afe05dc59c87ab1f012ce617886e70d7a047c36582e7152613f42988133106a2cdc2ab8b38a27344c451d862907622aa448d83911c7a44ce2bf8a92a26318a408f83d0a25b3b54555512b88b244aa891c24721e519e633c8fc6a2070d1487dc11b07120c1a408c52710223f42879d0b506d13d7e1c78f5f216b3d743754c678192319a857c02d02f940be26d8f448b8f171c3fe4cd5872238f25a2cf4f0592126a390c2470e4118a608f8a1719aa18a41e18aaa8c531b2c3148b4512361acc4ef811b023e285c176834506ba408c7b4857f070a2a8c1738a93060e16a427e8531205e1e3266ac6cb0c522d1448d86b313be046c08f8a17068a0d748578cd50742442c8848129025637446c9802700f6060476b8bc0a15f1b2c3148b451236047c50b86b313be0d741a2811b19aa44241be4fdd8dce09143f1c4510fc53e062708fdc968b28ec373811f142e1b2c7c082e7168a2a4a7c0c11f142e1af451d8f8115560bc4314891b215e15f453c50afa12a42b61c48fdd8d66277a7c0cf8114753ebe11a82149f0315fc37386cb05ce3e045494629955218a437e8aaa9f03047c50b8b4585e214c427e86bd076a135c5a287fe8c532aa438490ac823f047c3818f81215e1acc7d7811f21f617843148aab1476277c54990b50b023f7453c896320ae204c3fb84971ed22a8a857d1030dce3ebc87d85a71236277c549811b05de) (ReplayFast.packedGroup 6 0x1adc42d86f70cc21fc21f2c4510c1d078e26986fd0d66078c4b5838d1249078e26986b30e263c7c359871311aa23441c284d30c861edc08f879305ee24945a28a7307ca26a40f18e2b8ae22a721f2c3ef0c62190429182db07c92d163208b3d077a0d9c37989a907a61ffc22e85670ae62d1463780c9150138a633390068f6f1acc54787138dfa134a321c70509a73dec26987010c863cfa22bc4570e251c561dc836c89a71abc3218ac70d5e1edc2698aa70e2a1abc2b98a7e8e2b1abc38a8fb70c7e1abc22e83bd078a290c79e89a6967b19b416d8b4a8b8338fc63582991c55134e3578aa70d5e2a343db84d3109e17023f1c5950ac917063578f7b0f2618bc37583850b8241fc49145c19ef61abc3c9862f1f6e25a432087e30cda0b6c2e0869b10361f547ff47e38ae61abc4d38a7f078a1c5659c85711535134e7328f9f0f263c842ec907503b60fbc3e98f7b0c5e1b8c7db85a70d5e3ffc34e87e314fe1984228825f0e2a11cc4b482410146190416d8291134e0e742698a428fc71abc7cf87931e42176483a83ef0fa63dec3178fb71c5219044b49029167a248a12fc7d308a2097c3f14fff898a13747ff50298c2a097a59ec399167939963578a708f6f217442c87b71cc93ffe5388ebf14fd3f561de836c8f6f1c643c98f7b0c5e1bac38c8f9f1ef63edc3c986af070a3f545468a71124641d483f839103b625a452186410f9209343db4fd59f6e18fc1c287191f3e3dec3c986af124641fc1c88969148617043e487c5049a269c1008a7f1e7616ec2b8856701ae199c41c8a9b01922ae42038c789ccb1abc55347f781562f4a22ac24d08a90f9e3c986af07ce17642d78a2d0fee0c3c18a8e650a0e337276dcedb0a41190e3578575154e3dec7ea86431ffe286c491839102ee06ec3ab8827134d3ffe3578575154e2a3432187930b4e3d742bf8a9a9fab1abc7ea46438d5e190c7eac58114fd190e2bf8fb70cd23f543578a8d0aea2a9c3c982e7153614bc7ff864314e13ffe2508aa70c7e11744078f3d1246071c80889a70376032461b4fd58d5e290a22ac6410f920e743db44538c021a720f1c6630dca169c36084fd210e3aec42e885b1f3e183c41a90751e421154229822703c532c66588e1086d31b943308451102e1eb442e905306d1171e2e385209f6f3dec7db86af1f971bfc55f4f5d89fa14bc7ae4fb78d5e2afc7bd8f3f0d5e1c342ba8aa69ef71abc3598ac49ebb1b9c17881330d9240a21f6c3ed020213d279fc6af158d3cbe7908f9b0dd53c963868aa69d6f3aac38c904d06d93ac683f81771fa92a2683f8f5d1d611e4e35786b515621e4c35a8a889d53196406486290996413a696c66d101d21ae1e38775061e28b23fbd06921be0722347c68f0c491e4e3c986b50fee1bf455a4831859a3c92402d18b0d391fde3fb914a8fff159c75a47f78e161e4a3e3c52505cd1e4e3598fca8f230f0c506477d810602042ff86e08eef3a8c59c47238bea1a7212fc25f08e5190e26384511ffd179643585e48c6f11248b545b985da20ca152c23103ae0a9410745278fba12a223ac27b21ad0be607981dd05f20352238c27d05810e7e0b38122861302fc06086270f6a4234013807b024e1d1a0f5ce3d148e07ac5648a91073e11c48aa89eb05da0c247598a748613249c23a811b08d21ac479d8ab50e3625b4126912503b60c247db907488eb18f43258643205e25b41348ab488e307ac898439f870a2a4471e8a4703d62b241cf89eb124e4554176905f0f261fcc3c887d302360e844b6847114ea273c54f857d15063adc2b88aaa88e307ac564856b1d6a07ac564856b152238f4523839f13d6249c8aa811b063a1b2c1ae8722860f02fc3138259070109b6013807b024d09a61c987fe83df02ac4b641eb924e0c1c71e8a471e7e09b453a863503de2af40f5896d07321bac4278f9f0fa61dec13486b5156a3c8454842698c6e176405582690b5a11cc23a8615098a16e44024269815609a475482cd0c2a42cc23841eb8cce236c46c839d0f9219041268ef30f6e07ac79741ef84da3cfc71e8a47063a16fc3bb896d073a1f24320824d0f6e076c0f78ed1156a1f1c2ee85b51356204c3fb85268eef3ee43bb857315051dde1368a75073202ac79f8a910c6a1bac42787d308a211cc1f7863684db3dec71e8a4704da3ee231bc6b5156909b64b683990c6e139c41886210ca219b433389ab157a07f482b826d0d3a1764696881f0e3241fa136c0a304860b34160826d07061ddc1d8877d053d415e2b3879e906318fc27390c50d3620c480fc45d1de318fc79e4831847a17644b683990c6e18fc37189ab05c21bac4278f9f10463bc46968623157a43342f483e310622ad2778c5d90c7e208c6968abd1de217a43128a83156a113c8354f7b8c7e3ee42738f3f1c7a291c18e87c51ef61a6c16d83d49ef70c7471e8a471df61f1279fcfb90dd2407c1d789eb072e0bb48aa831d0d960d7479f8f7b14e93cfe18e856708ba3cfc29190a707aa09f44d58c651cb60a6c719501f93d60e5c1769155063a1b2c1ae8fb91cae407c2b38a74a03f0e5c7bdc6351ef61baa7dcc70b15553dee426878f20be2a4271ec50906e22a425d7c6410cda092416d8baf0d362a0c26284e714ea18d422886eb109e3e7c3e9847101460a3435a81db0b6a2ad23e3c66d0492))) (q (q (ReplayFast.packedGroup 6 0x74638582a08263134c08486b3026207448a3811e826304c408484d303b60a860e8811e83b7022435981db103229120edc1db0112134c3c981090a6213f402b8fa707621aec359838f07ce199450e8abb019204cc26b851f0ffa100c3ee902b062504c626981090d6614240e88a1d03b6144425080890d66042426987930d7614c408f870f09fa015c1e08ac10cd20ec435782e70dce209c46b88d311aa23444d48abb0192199412381c1087a203c8088131059a0a843bf8f670a361a4c63d858f038e30da098c63f048e199406480890cd20ec426981db02121424373853109fa1aec3c985a705ee1a5c34d8c570be217bc26284eb010e05241a78c6304520d1c3ce857703f60cdc2e682a3180e31dc3bf87830262101441a8f6505e6115c25245778bae0cf4201812d0a3d0f067b48fa7164d015e32e80568627022433483130bae0f040eb880e8a8317842ee8ab688ab28642848a40862b0c5451343e78212022426986b313520e3e3ad8a450a12287218ac50914a1076e04484d30212452c269870b03b508f63348f4483b70224359857f153907462ba80888383169c31886171cd104263598a8f011215d4269870b150d02261f384d30f2608f41f781c103a23c8440d87f316421c2c08f81090112076c5418577153d08f626981c10e16047c38487930c5e07440ed8ac314ea08f41c28315148e0e3c4b68927061e15021c7c1db09a607043c981d10e16047c3848ac314ea08f418a86b304ba0eaa18ac62f073a249c4b6907f109e3e7c2d783e30a7508f635a81db09a607043848ac30e16047c53a81090c7e2cec3578455062a134c0e081db08aa25b435a870915861c2c08f8a75021218fc59d8a47071e184c11e83d313562a0c7a783b918cd184e12281c1071e134c385811f03b61c245618a7509ce04240e887930cda2d2c1668bb7109e3f3a22ac1db09a607043848ac30e16047c3c9862f03a2249c22a8a47061e0e442a0cbaf135511560e081db09a61ad43848ac30e16047c53a81090c7e2cec85384e703d6287c0e886af0eea08f44d58a83019232042a4861f0cce1a2424a80130a810c5618a82c121aa02541c0431589ce18fc5a5869d0c42187c3338381092a01742228ede82130c540ed8a75021207043c9862f03a2076c22a8f2e8213134c0e0870b023e0c5438487930c5e07440ed8ac3124e29d4797839912da14640848a82862b134c0e0870b0ace047a189c66721a108f626e866b0d6a11646bf8fcd0c7e08f417c857709861034189831487eb19041fa460f8dce1c82274c56708ba140c24e84e900b90dbe0bb836e8a7718fc273850388ba159c24a447384ea435222aca4704cf0e4449341d188aa1e4c26985dd03b62af413383e70cce0742187c3b91ff50746187843d0f26076c269857103a22a7a1f3c1db15210c3e13385d9061e0f9c22ac4d303b61ad481743158c4a12648a982751dad0c4e03f8ef721990c3e3c984d30bba076c55e42c58b3231fa133c1c103b63ee426941ad94c206b451841d18a621aec3f541c18d66076c564410989a611443c983ef0c62076c7908f2f10361f543f98473124e06444e781db22b502263c984d302120fbc3188f2110361f5475f845108e61fcc23486b5058a42e404481c10da60c5472e850d061e064473641c18f263c8440d87f307de18c40ed86b30a1e06447978ac882131a843668f9481131e4c1f786b508d218c4790881b0faa3afc16290b91692114423980e71f3e21043f988130942134c2d382f703823e54286853b0da6397418783131cda386c133872b021204743a187350ed6074405687fb0112022c7248f5718e907062c384d305ee140418a850f0dae3a340aa811d0e7e1d840e085991bdd0c5626986d30a06397418a8cf0858b1284748840d07fe100474b802b00fe128c0688c8084ab0954162443d83b629d41e0c4d30782452c53243c187821c2c26943c18d6629ca0e5c631039509be1dd83c1141109ae0fd883084bf09bc072826a83c714dc08f41db89a61acc389870315821c4c0f186b3148a076c26986430c261eda0edc4d30e261edc35b87930d662a0433081db10ba1bdc7619087076228744d487c510d6407c4b58925157629cc31980ab07de3f4422890bc83b71c4c3598a810f6e1b943c985a71f3e076c4d4901f14e618c41f78f2120ea1764774825f12d5076e38984d30d662a0433086430f6e047c35b86e5210e216c7b381db14e611544b58e2b0ae210f42a4445594e61adc843885b1ece0f143c0824320620b347158571169610f67f8866719d5076e7cf84d30f26169c35984690c623f4479090750bb2076c22a87dd08a2032478284a91c52260a1f3c667218908fe33086631329078e26986fd09a60dc43598a1d09a61adc3db86b30c86047c3078f670de60d9c0f183d3047e07242018ff11c5508fe379836703c60f4c35984d30c861edc08f860f0f7e1e4c3818ac1157619b47e88a7316960a9c40741e38d66134c32187b7023e183c41087bf03c6134c3c986b315763f4421e8a7303f615c442587fe83c7134c35b86b3077a1fc432187b7023e078c30787bf047e0ef437b88591d5626a4123836d02ee249211fc7930d6a1abc3598a2d07ce083411f8633058625aa3f8c6b309a6190c3db811f03c6183c3df83bd0c0e196c33186b315760f9c4d4460f877a) (ReplayFast.packedGroup 6 0x28142bf8a050d561ac400f80790b02070420c8ff8838328142bf863d00ea01cc4488a050cde09a43558143003e01e42ad84190e2a175c279869b20c609cc312855f11361b9c4378885048e0702437c07500e6010403b8079161d070644886b111e62a9c47188e10cca03240e0429f84d21aac50286b10286007403b8079041e0a7c4f68ca70c090a7e13480770d560e1450286b100f21804437863d0cd21a5c1668143110222fc44d8895048e0a7a437c14300e601dc17482690d560e1450286b1007e010c437864b051a188482e486f919622f42a08bd284d301dc03a86ab06ca28140a1801d04d241841e4866f218109a61d086ab0d62309446588bd117e21bc444889510f61774176834504d1309603b8143003a083c1d08c2500ea1aac50288910d6201cc020801f00f219bc7b490d10ba20dcc302863d0d36189484084ab11962c3e45b886f11122c3c3664bd38286220445e888910f620c44614b0f823614dc67d488d911a39641818cda85cb050c039804300ee097416781e105ca381a502c72b11b12246395857511b11cfe31e86690d2d1cae39f88d300ea01cc03b80790d66222439588a3112222dc366886f0d6222f41f78041008a046c2b48cf091231c14448472b940a230c58786ab0e552c3e2b68cee940b1cfc469870311231aac46541cd808600fc5d68041197601d4039886f039a062c6db488f823632da446c2fd1a8121fe02180451c3921f60a18073007e010c03b864d049a0ba414648778236273a27fc66709fd1cfe39f8ef68ec318ec43b473f8ec21cfc35788890d5a1ba401a88bd0c7e1904451886990d221ea43cc143110121de0218045220521d6176905490d30fbc43443a38c7e00d20a1c3a30d563bdc1d1814311a61d8475286ad006a21ec45e863f11460fbc61e8869a0663e6c1af46398c723d4a1d1c1430e7e0e8a2dec63b0b790e8e46983a311461c56324803f008a1c52433c08911111c5622e856b09390e8e4698ef70746050c2b4872a87471ac4020803f008a1c54479887707de33c45e98191023602ac7368891074621fa38ac0890d6211a40a1807300f21c541248ea50c962c3c27a8a05111e046c437471580ea01cc01f804500ee01e44338879111a1c5443448678082010c022887507de386c67881e10236219a43ac041007e21f443a8f2f8156046c5b9472b8e56232a791c2ab0679223e381888e940b010401f804516e628146784417a0e2105c106884a9e0b3c1424e451783c2145a765ccb5174a06146ba4b3f9ada420c68f414391b201e403a807700e6050c3664b37996e3b2c6bb48b39bde2cfc65b414380ea15d403c88270eb615fc2aa80750036050c44d889511662cdc45b4f1f8c9a0a32782c45909f1325e5b48cad0302325a77ec15919ad2cde099852f166e3d7277bc07500e601dc03c86cc9dbf35d42838c8e9dab010c02286450b7a1ab43014e9780a6013c311861f05950b4e14c82d29cd326ac732c3bd132538e604489709c570224095490786e2241a714c275201935061808ce4926f18c485f493593d21bf44f3440984fa0eba1ecc3d9081124b6079882c900f24d449b8407125914fe21984d1100e14fa63bc5150e5127ee08f89fa8da31a043688abe98cf16245534787843a099414c87868e6b1cd40564c578af20712286c4fd0a1917fe33e85fe978303dc09b4bb782c2419a5d7c4890add1e0e2588782969312241b04b4582ce03dc0e64b278a7e078c2a14b0981ee3b8a530c16d0e652946078813694630dd41d441ad835a2c4a516c083010a0d6a513c515001122b656188ad1555282618690f4821304245634267948e099c56449c1873225b21d9ca470766287a26fc9c121b2137a4cac07f09ca02ea4c1c62f1e5d239e11a821091ab06ec49348af807608947c348ad8e1a2b22435c07f00fa17fa321c70f0c85167e2cf81c69083405c41ac44709f11fc63f88aa6818719b4061483184863ce240dc81b0b1e163474c481b9bf216246fa4813823627aa3fec61d0c421a5a3fdcac915861c2456347f782963d523f9c6fd1f951fc608f8b088fd71c143e247d58faa44b455347d58faa2b143808ac68fab3b5484e47c5823e2a1a3dbc11f154d1e4e6768e830a0e39f23c1caa50dfe2aa2352c6a506f9082e018820b08351dfe317876b8d5a2ad23b0c6ff11851cfe37e88ca8e571c14390c11f11cd143e2fb85f9010d14063378e3889ff17b42e740c38c820b6c7b6869b018642920efc233041d029608d813110a21d440ca80a50152064c42687ef109e3e7c31a83ef1e5e41d4802850f044e10dc0ef84ff0a02056c77e471587de1fda389c11b17d91b5e1548ea080cb0f1403246cd915a22bc04346a1817603043209152821b043481a46438e0e2b1a30bce67179e064467645e7845243f2151c32f0bce0a8a309c2291f0517be1c690148aef07ec86d451b82c6419a26bce6d19c6141c73c44d388b21364261429f8cbe0a7a22bc11b19e110f63808aa6880b0bbc87943e78d821bda0f5c6c503d50f0635f86f6871f091c38a434f909e3e7c4e0429f87663eec0fe8fa9053d0d1e12b83828627454c05c42f3978206046e842a198ba067c6a041eb8cba3c8a0edc11b061507468848380826318d47fa410983d6287a044c1090262022435985811501042608481d109a504c626981090262)) (q (ReplayFast.packedGroup 6 0x36b42c78d74912306140c08cae8f2b1e545b780eb16c11e5607380e31965076e3ca81da8e3b032438e488d899a131c4984889928224ac264892e910f221c34286811b61221e6c4867f1b1d20762ec881c910b37446dc8301195d2206716858d1b8121fe15c8fb10c491b5606b80d5005201f4107436d848e0eec1b642cb80f60d6a10dd07b0de102663398253078e0834838821b0daa0264165408da2a6023243ec049000a10a47e1487b82a210a428a8b26876f0edc2ba870f13410ede38189aa84df09bc4c783b71325133e1299071078e3a5c267487987764212439c5b910b121b61e08ab890d31c0454743c18cb60f02117c22f1c611fd6333863d0c4917c610385f11f411fa622484fa8ea7024c0be419590d2065443683970112221a0cac869032a22843f48573114d0656455886d006e00f401c8571116214343fa8753032a21be0ba87fe8fd318d43f48f2b0dd516ce31785b31e2121a646886ab1191219e27782df0d392156099900b1d8520761a186e0902f0e44256462d82ee18b22d9cf9b0b651fa601b803d0fd116ce01d803d0b65143e749846b17a9005600a850e88bf005422f4545802a1512116c01504590d5600a83548f1700547644761802a3dfa39dc0151d8900ce00a8032810f0054043472b82a231da392cbbb1c9611ac72447218cd23bea38ac015088e3d8a29fc1510a2a128c29f43f187e21072202c38b08091b363188ebe8b9f19ac2e741e9813e07a235cc3c51cc918de382914e8c5b0e1c812411d8296047220bc0f522510f6621283d884370f1c20b40af843602ba00bc089002d180e0b4816b0dc104fe371813e8bbb088c4dd40a181423bba2edc63f1675173e22c8ee68b7b18fc89545b58c3a1cea2bcc2ef21f500060a880008ab718b46234475862e11d208ec1050239141619a8fe6853f0a7c1cc8397129d133e00a817b0c3e11847a344ad82ee0e3a236c19b1811113e46d88bb0e0a233c45d87010d56235a169c21d0f160b4a21ccba71bea11ac6f741e9802a095c0f442f985520be21f8ced10bda3ba426743a782d63c0488e43a3898212ec312435381120eba18cc525204d077678784c103b90c1606486590952129c30a868520610bf62f8885483e73ec406a80d109f213cc04d866d03e50b9600a8636853f12b447e41e3806e039c39241d586a60ce20e0c36101760a048a9414380fe01f430140d39cfe31bc2518e8080f30a6c14c8e2e80ef3164626829718dd01ce06f80e516b90116044881c8087192c144828f03aa07d2020c33b08720cf201fc01500a23e5a01ace81179e11ac73e40158112005200ecc29053a36f200ccb77033e2d3a00ac1c111a60104451803510f6050c4408889072a00d400c85d910fe050c0398077002a0ba450281c1003a010c0f182cf117a176c0f088bf1c0619bc4f686fb074e0f241074019802a230c43c80190082222400a81c100ee01e446988a3006a21ec1ca8bd31daa17ac38488ca806b050c0398077002a0ba40e0887d0752261200cc0190762005402088890382078c46988a30c5621fc45e82e510f621f444d82ef008900660a18881003a01dc0a18a051ed20844039801505d2010400c803501a600fc02181e305fa0b3c451829f10f50bf662d8e47053a388214fc6fb0c9a3e92022c38b2245010601a88a910f21994228807300f2005401a846909ea00640a180d311120704020803f0086011414f80c918e62d6c6218bef08da0c0c25287d90e321bac469429f8992078e00a88c280eb188c24c40358e56236400a88c3053e15ec38688b6803f1c34820401b834606ac68c401591121cac46c807700ea00d41b2814300e6006c00e8079053e1b8c44088cb002a176400f88bd0ec21b3410888bf03c6225419e81410af21c2c45b41e38d72010402282ed068a0c640fe8e250a0a330a00fc8cb002a01dc03c85ab0c02078c44d86690286007400f80790e16206445b857b089e43420f1c62f028622041c58247208e101200ac3a3117a18bc00a889b07e2411c320830510f500561d188bd0cd2050c03a801b003a01dc0f188bf1f42173c10783c9002a0cea0f1c1431102007403b85bf04220bf444a834503c50fc6334801f00f2411c1f8870b117e22dc2e7857b089f15e420c43f1828622048288247074622f4020865f0bba137c43d862f0b4e1b8c3d68f9f102e16d4227888d0c4a09cc3fe43a3808601142de42fd87920ce214fc1c111a500d60e088d30d5a22f414f81c1006a190403a807300ee01e443486cc853f07041d188a283c707f46fe41c190ce1aac0e041cd839a16242c68cb2839b33d42c78cb4838307340e0889100ea00fc021804500f2157414f81e3060638347058bab0a0e0644439429f85ee01d403b836483c7224403a80790aba0734039804100ee335c46581e30d9907360e08a05112201d40398041008601e417e82ff0d56157414f8cbf0da616344748ca50a5e315c47641c18d560fc40e088910ab60c040e6455b87e207044488075008201e42ae8ce10da6232a1f8c6ab05ee070444886b100ea010401f8043008a01dc45e88b706ca232c5df8e531c121c3c2d681e11186223443d863d130a26bc1f884991caa11ac451429f8e4223ba0e0c089038109a60c5817f170d07060e0829f0d56007403b81430422281403a8365003615fc0a0833c8383) (ReplayFast.packedGroup 6 0x20f267acd4b18d206946cc4ce598b234f40d28d8c99a30abc7874c318e8e1a142364c239a1633d46ef4bbd984a221c0cc8c230d0a2ef2611cc2517c21a0467c4bb9830605fc672498597721a044c24815902a15d417346d789761b5a4a0cc230d022502600c0bb050e454a4afc9d714d628cc26f895e970f37246af4815902a05ac78048158d56205259fcc31167e066c0cc8c00911322dc7048d191a7e2e1a40ac8890b2216642bd88151c2a3c3c1578cd09bfb09f43da4815911216442cb85990af638646fe9027104e20526fec74f0d0a37f46fa4e19911216442cc8e159c2a04b2444c581111137263428dc889f7111c27d4e15a04e41e469c4e0f8cee3f1a67cccf9110d22264448e0d8d5615ba444c8890d563ae402c867d05d60ba413e827b04fe09cc3ad80891f11382e70086fa91131aac41e88889c131a1445b48898cfa13c414e846d11910a7614e88889c03187c2b24dc98cfe393a6afce4b0d023a7269fc19b03321a146024d198d0a30d245bc8b71a32066c0cc8bf89a3330a40d28d188e9f34f43a78d8c986b349461a81a51ae533e60cc8d5e9997308c3418940966f238459b446d9b5e33dc0bf8df4825b34fc096846d1c010a76342874680f3221c6128ccb02fe1a0467c407780f201dc14e8e449b130e0c1d54ccb9b12332c0bf8dc89bef33dc5ec81851b5d30966fb8c249c0f0ebc1c04e039a5206ac61c4dfd9b5e06646ae4dcd9bce34940d38d729b6f38fc6db8dca939b27444ed89cd0a12279a03ac61d00e935663e788c8858f0b1c87080749a17342c5e481811b39342e0c18d0a9a6f33f40c58bde972b37346e54b75809235625b2cb75172a328a134cd3704d206045b24b9583162e525c7c17f03162e3a643cc8717e137365dd818b199d096612c80329b7b37d473a818f17b136de0c78bba853b0a7470f4db1830e35da59dc049167535060428d409b1f01340248d229aab01fc03d85589a8302042ac4d3f825a344a69cc0890751238e31584048ef309fc3bc48e19d4e32840c08b72906f20dc47088e31fc6323a69bc269192534565c4818b19292dd60bf818116e9344649188fd068a240a685c18f172533d65d381891aed24365c0818b191924064a2890d07162402677cd291bd6069c6bb407980f201da675c389072e291266fc18b17a933460448cd099b70c5c14647a382b21e8a66bc12319a31a941d44cc384ea0a043124cbf80b602ea109c337042532ee66f817f1b31329e6fd8e7b031a33f23f2c61921551f3e3f287cf196d1f963f2818f031a2dca3e7c7cf174d22366da817f19f9222633e8889111a132c4944ba999722ea40c28d78992f06145d14c8b8c9a126a643c18b16b9320e1de8f9c850b19dc7ef4277850a09da63bc61b1c6d31d670a8e770b5a39aa479c8f3154d316e6758a8098970134025804718952db601c803d006e2db25cdcb9b18b52cee0268b3a98af315c0ce81991a6d315e6c381a11a052ab662b8aad15610a4e2f98292973703a45cd4c5b973603b40728ba2899b132c2668a6291b330ec69581ab1bd90ca619183291c4d234e46c88d298af17848834c47834e35aa60cc049188d2cfe60c819f1a1511be074846e91a72cfc4698c0d035633fa62ac46f174b03b45d24c478096011c5fb4c2d809230b2621cc5f03422fea61ec04718112f866e48d89033234e21b1c5ad06c52efe5f08bbe985b011c5fa4c11917e3bf25f9cd11034236925f0cbf3033606645f04bf3990a06945f248d991a623640d181a117e52ef633f8d3e97732ef433f8bb897372e6c07180eb17712e6e5cd80e71b91036e6088c2901b62e6a23dc47b185a2d4607380e116a130b65d180db186911ee07180eb01ba2d6a237c47b08de3152612cdc90cfe3732611ccd10cfe332a608c0e301ba2d525e9c8d70dfe236a51aca3f146a125c51c470997a61c247924bef8cfa2fba5e7c67d179d2d865b088ba97ff3c1427d42cf92d20b3c4d34bef8ff61fcc3818ac497cf321c655819f17d12f8e33e8bdb8f0622b25e9caa90e1e2b125e7cfc90e1a27b2587c153161d2efe5f18c8f033e320a5d5c4c914f12e9606f8c34970f30745bbc19f1a1d2d8638688d6969f098c4b24b3b808e300a593c0df01ca2d42395c0490e552c3e0ab814b1a4d2b360a6815b1915288e0d08c0a940b067c0d18d5493db258c16789a093770a5c14d8be6935f14a40a349858d0a2f6a4a0c68519f124c613789aa925f2e940c48d74925724ac71982231c1d24ae11282291c0922be0ac88ae84630ab4118820e90ab1b0442a47b78f6e2c1a41bc8e1031e20da479cabf099a132c56648ef8d023452476c681184523a66168d6b034a3472471c18703122d82470cfa3192d23666848d6d033e305a469c8d3035206740d38bf491a72cfc0cd819917fd23464ef81bb11f9232e2358c748a1f13142878e84854707f420382a291932484461c91b0e1a24923cdc3a11e510b960b680ff05c918563568aae85470324332832f05461e6c30a8526917f055c0ad815d1955002e01c800a80cf14540828066917b05bc2aa48b79822359c0cf8d02916308d40ec48ab89c23ab41f348a99c32396c1808cec914f1b0475d4833880e20cc3fc8f1c914732646b6818b171922866f58ced02fe369a096c12d1c0206640cf8c2091371a1416a46bf8d861afc3608a22912b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6a40d58d12915b10ac2188e84911f3414609819f1ad120964128cee90d321a40d0819f18dd21a66a981a31811209641281a10332369a412cd13033a354a225c44b1b9603945d3444b81d2038c5dd44478896111c34e454d94220d144ec454b803e2b02258ca8b155e0fbc53741cb8d5612c40e5854d0a9620941a988bb05bd209641284b18d5612c40e5854d0a960224434857f089d21a616f83ae89631aac2bf84b085bf0b7416f8086896312c4456482587662a920e5c57f0d56072c54381cb10d22a420e5c6ab03951b3663b8dc683971b34498838515522094534857d0c6a29e4375884f0fa61ab436c8aa103961a72412c6cd15522aac498838508ba209451d80891de20ebc4d08549078a199c55183c110b21c6478886ad1541209631f83bd111e20947b0886110ca0f045514825904a0db44b190731341223e0bb891a8d9b1b3452d8701011227a42b781c71c7236fc447892494b71b344988d7f14b61c040448e39038e11744988ef11afe18fc54089e91b7e24944d4811b01922f947a780d71ee6126401588e294b71c041c28a45150236fc49283ab203a41cc4d446cd870a2b2452d8a750afa1b3252dcd39011227ac498845d0c7e35fc0e38e39075e249c7788a83049a06ec08d89ab01922f947a78f7301aa126414686ad227d1dae30d861f0d351b365418635098e1bac42787d30d9a1daa511c3bd148911de23b869a932f0d5c04349318d560ecc82c88ac90f341fc78889648e0f3ab443c458385de4252187c62f061d157601490ae88870f144cb43f394b60ee44e243b38766160c69f87f0876715fc4988a2307e60ecc71c90c70aba09f422187068abb288c1d9867d0d5615724c6c2b107a524c63768a228e0f1c1c2668cca91df1e943d945fd9f820aa222dc45b093515762fe90171eb6157222dc45b159519e615882ab0bad0fce33e83b3088e438c4c6845907e619e422384fa854f0a9c15886248cf317f433c897c89f71aac2ae43f38cfa0ecc2238d2b21c50ece27d83f30dda1c22137c26f076624c2476c8351866348c0d28d70906b20d460d819f1a1920d60cd8199180513ee36c84fa803305fc00c44fb838e14941f985610cfa23b461284fb0d02302a27dc83509f523b633e8bf9181623bc0cc819f106a23b2477c67d181623bc0cd868117fd302e41a88b697ff302c41ac4b510691f163e28aa68887110c24f484187fa2ffa1f9cd3f10821c2433e86b107e62e1a420cd3f0cfa21042c187f097f314945de4ba58d9634525a8c15318211b7e36f90fe959b03a45d245b382a62b32075c0eb16a102962d980a48ecb199483242d380960b4a00dc76500362fe40d08c289a7f1aac5114d379906287a511c57f17c51ae673486b90772291a46cc8d9140a288a175d15305d534ae2c18be296eb01345ba4cf399e636ac0c28bd48fe3190c3f5caa70fd61fc241ac0f5106931de5d082631b7112763268c770939346619183211a650bae1758ed688871ac422188c91f1d3456381810881bb03740748c5899bf337c6794d0b9e9e447c8b0809108b219e2341c6831b5d340e1c083d2972f2e5c6818cb703063282681cb97031a36c25cbcce31bbe05fc6ce481584c209945cb46839b1a1a0c6da44cd899a205267cc2c10f9d339e0a98cd89997332c6fa4707924e1c1c48d4ccb99ee062c5ec4c9785d61cf23d3c0390f4d2e2e5f88b5d030a308241fc02903ae20fa576cf9115d922364468dfa96fb2e2c0cc8b7c979721fc75048ef91de340a593ce6f08d62f2a00cc18b0031036e59380da971f132448a4b6f9a2a06040bf8b668aab155464e8b8f1ae515562aa8b8f03022dba2aacc9719650a762aa82b7053915562ba855498ab34dc6fd455585ce15d42aa4c1d8cfe1a1472048e38d5a1e922aac67d0aaa1b644714c058e1a285a151c3bf0545238e14e85611d720164471845d053a30743568c050df231540498cbf12ea1e9262ac54900b9301633e86fb0cee3012471c29d11c630760e3829d0cfa30742b086ab1ab1307660e829d0d5630ee0448a30983b0a7433e86fb0ac219dc02c8eb9180b0ba45c348e39d721052142cf69104e0a1214ec5750539234636c8ca69193127c32486b10936116c1fe48878d5a0ff214ec29d0cfa155675c858110690bae32682790c4909a61348ce6853b155441390271d723b3c02c829d0cfa0bac44390a71111221e17386ab110d0bae82582ea910f15543ad8eb91d9e0a7433e8e39209630722aac2e70dba0b9c355855505ce016433e8eb905d238e4767829d110e1be4464847f0482403412686af07621b6461280791b7e2344471890a91933ad414e48878aaa447c17380590cfa3ae41748ecf110e409c46948878df6188483c808906760ea48a2802d004e1ab40fa883e8aab0b9c355867d1d7238e4767829d0b0211742aa86f90112301446445559d72035433e805905d23b3c37d90a1088615540b2888880f33094443807902fe332a61ac089074930761d588c9906e2322593c0e9164d30161d48f13075d2eae67b8685199d0a3e326828e88df11bc62a4b77948a1c3451d483d986a20f40cd8b76907b30740cc8c04902b2eac53444fb987635e40d28d2a853b15d41738e0d053a0b9c35588c2853b38e42c0867d1d7213ec41e88150f9e11b405d80c1053a382c127809705021be4312483d8b32) (ReplayFast.packedGroup 6 0x2e260c1818f17111f2e64a818d0f9509de4ea8277183532960c48d688a7b08a416a427784ee14f25a9c15d02aa338255fc22916a516ce2d98abe993f32ac4ef4b99899232125b1cb631731324613c82870c492f265e48de11b39321674c8cf70a0e3a2263dccfd1d3e141c748498b931e262c4d343fb84920fec1464ba3884a10a47464b07823e2c1a5c2c64b0c92189a5b8ce511a992c3e01c803b19492afe5878abf02a23212487c90f19663a6c2188e868317062c5b88181193d062e0c5817f17212d8e5c28b63030232425c2c18b02fe2e125a9c21d16a52d465d18d6692bb31ec654490f886632ea1fdd04907f6048245fcb51117e32d22efc5df1bb90e361c6895d121d056e0ad8d22978f37745e38d9a99bb020c09342c7a1420b1a65acdd302aa056465a4cbb885a10d47474cb3885e10dc7454bfd8092011c5fe4cad9bae365c0bf8cdc99570e2451d415382a632b40ab8ddc82a7056c0a98ce0995332ec6ed45df8bbe366a5e3c181178d325664a818319552e8e0c38ca8907f06245d141d383a620fa64ec5c90cf531ee63d8183031a327263dcd73030e32ca5dcc345142d2dae5dc8b6a937b2a9c08f89bc93f727ec55344c7898e31ea2a6c54d14fd334e6c88cd302fe373a2a1c4330a850b4e06f82d29bd303e4714847e9bc306146714c9788f2325a165c07d059537360b38f008ed3061467d4413882602ac3b441db85de076a675ccfb1bf2062c5ee4959a2123ad2487c391121d12be4ac84af13a1275667589d1072227a21c6c95d071a27524aec39307120e5c4ae4ad182fe2fc22bbc577159125de57d89f715a225dc38d8af49b931c0c5384b01960229f24edc9db151a0d14509494f929e046c4b04db1817e09b40604931926231526d2cdcb1b1a06045dd49f99baa27e466c4da399b237540c58bc29b3f44243e74d99966e0dd47bc4a258dfe269243ac6c11449197636488748aef0e5c4f541db8726076a24dc4e70c7e126a254c65d080e1f7441184a90aee07aa66bc407109e335c4264a258d8628926bcc70315150ede4d283b7134d35c63818a4283b7169c0f081da96031c0c53f431596320c54580495592fa08b21c6c389071a2552512c6b714492b5627e89918dce2b521b8c99106e2271a3bbc777108d357e4c18ab487770fbc802436d87760db26acc6fd14fd14b6203852c9aa3260c53d4d4f8dfa269a6a5c6ff153135165f78ac099bf18bc8224cdb87121c1a4e7d003139d335e4118f671db607aa09fc6c9027d32c61c9883096df2dbc6584acb8d42190413e82eb15961daa04bc0c11dae320423f84910c7e025c24a4cb999be37ca1a0c2110681328e1298f80868f0d1c34d4bb99772060c0c38cb89773328c0c68d7885eb2a9c17a8aa496d7367c5dc8de093db19b416d860c8e0f0eec383882e914727b4552436d86da2ce2448c8a311222e840bf8b6a996332ac5ce81851ad10db6756836c991f117489741d984ae07625d6cbad08d6384a066cf0d019931ee2668aa49803186c30f8694964f2c9c73b4b4f969e38d25f2cadd0ac92f165e28c0101812f1624982ea96d3335c66d8d8895bb186c30f845d0f71152e384854a85270a4c2784ad38b1e31ea4fac9f50c7a192c171478781161e1a55fc5b3161e32d2263c4cd14fa131c5374aad978a32ba498caad155e150455f4533807200dc5b44237846e07c2209c53312610a4e149904b082513e6041807b09f128065008dcc92632b4c29b8adc834f069c6378d53034a369a0d3c9311842069c6044bc597ca06a4647495192a235d46f481a71a4d2b5e2c68ad6969f32c47088b4f178923de47b8de911ee35d40d48c369a7f3ec4348868b03cd3496791833a8c8717b447346378c8618da687c3bd146531b615383d2882f105c01580c691cb0a5c10e90f09133226409988e497e716246924ad78b1235ca299c5330a5e2b5a500ca01033a06646a74a019b4606846874981833606645fe49519aa22fca47bc8f71b4a066c63649438b1e36b247bc19d0346307a1ccc94311ee250c1cb839912a121a64348e031fe523fe37086ad217123de47f839511ed250e4c0894307262802695c40107fe021489e442b886e10ac74a4d0582023412691c1511a45320607d8c8106c1348e0ae8d1a9a2b05640a68d449a0b07046618c81a01a0b5a514c6491e15242647c83c5077e2422230c45d08c213c2400c0fb0829110e03f880087e7110c1f945099452142458d494d829e349a4a2cdfb1902067c6b141ad835a2caa487c3991299241e4878907128933be5508f8d150d33166948df30a2a37e2643cc87150a14dc54d44af92b212bc4a74c878a6614bc5464c779552246c614c39713bd265e35789de86b30d644cb4c1b853e24944b5839313d10d5e1ac83571835309673c8ddf0b1639d260dc4eb09ca021a576c08915d9304604190ea9057136c100882b0c4209d43064c0b8112277a601c6af13d12ffe73c858d1bbd2fe63208f3484b309644a34a5b94b62afa565c27921de11e431249bb957e28641a289e49293321c61c493985ae1a6a483c9071291110e1de84429223244414b829b181d244660b82991b01111e4dd8cc505322fb21a3c667088d096648889388227044c1a382590705111e223845292232444284890894b7115454546378c6e2afa0f9c0f503e52766334860c9263)) (q (ReplayFast.packedGroup 6 0x363a27cd071100604aa263c6ef1e6d12763ea81c703e21bb4091c123166d118644784611856069468d4461833606645fd443b896a3dca209c8a313761c3c167424f85c6228c00d41f18ac2071c6cf801d03e2093c1ba82f5038e1ac47b49109082317ec498424f8a9607c600e83751f4e00741ba811f13fa18f41bb81c70ac63cf480981f11006432418d84fb10361faa0f8c01d023e18f42b190130cd63cf40bd80d7038e44246cc8949172a0a6c0f8411f803a0ebc32087d50cd2158c809409f99ee06445ec401d8822047c00e83a5095e027c0e38fc5192a03041b0895d2222405c12744118a96007408f83a5013e071c64a8b970faa324c2b78669101e0be66f48cb4849f18dc63385de823f093c00e83a5038e027c41b8971095e3e8c358812b023e3f1417c411f954e27ec08f8a4b160a18b44bd42f9972220fc2c68c11173e15f4209419d9a9206746238d1c849f00741d281c7013e104441b41ed95ae2252087c0290042009c127845e803b00740948027025601ec4b8810f013e07b405d8fc5093907b600e812b010604a4017809f021e10ec7e283f90c9625c475e86b103da027c0e38c230abe020417c88d3167e31b42c08c11107e33ba21dc09f021e071c00e841192e22e443ea857f190e1f1200ec10f013e071c5cb855f088e10ec24e8fc5098e0bd43f584610a4615f41e9801d039b25747398cab039a1624691401d838e0bd48538b971a2a03ec78190c9010a1044108801c898f027c08781c7088e10ec24e8fc50b020a4c27884c712b912760e389d5175e39cc3e244618faa161417a864b1f8a19ac69887b88877043c0e3809f088e429c5cb855f05ce1f1c2bf82f50a460f4c46943418a960a4e32086690f7203ec87c410f87521bb4087401d838e1fac00e81f18fd6269c38289aa821f027c0e3810f02473af4091812a821f043c1d4809f038e2cdc13e81f105e909c6368888c83e32cdc35885650afe118456e82e708861eda087c09f038e043c59b8ebd025601ec0f8913b038e04b20f8c1c7013e2cdc0948027025601ec75e8523019e04b2091c07b0aca44ec096410f84fa2f942b2409f813e0a4c1d281c70a963acc8848627088d027e14983a50aba15840e390dd0682043c09190cf1a1a05f4040809f03e21f542c086692232203c31d82711036145a1a0d0dd0ac633e422386270e7a1f5431f8cb50cd21892149d1090ac20a4c1a091150a950d060e38293088e1d4c088856121ba1f544ea85811e9e071c3d042938752158c2b081c705261d4c6858c9102220d0437c886886830d0417a429386820ea42b182f51c1e15841d48341038e0bd42bf82e70b02158c4ba843b172a1de414986f9103626f47bc443b838e10ec6658c8b1036133458388f28877071c3f484f90be60d946d143418ac60ea4291864b0aba15844ba849d0ea6024c13e828304f232440888d190fea19a421d858507a614ac7be902d068209bc1e988a9139912762b083a90ac6148c2ae81c7093a09cc3bc82dd21921fd4334898d0fd63de440d826f22a20d0224ec5610d62158c291867d04ba15744ba849d140a15fc2c0873f13b2462c6478b6d038e2e5416480db182211248ae90670832368c45f8cb9167608a45d18f54940b071c4a6c3d312871ae47bc449d8d62192c173902d202e1e942be9127093a1b3c7d5483f972239cc4a18ad70b1220fa488c56b12b122066388a051bd9111e41b85610f9d0a5e488817f088d00764408297003a16344a642979222111c14b829b02fe309a440c881185e390c2c68dc6985f2444223829902fe30ba60acd07033e30526bcc1bb019230e20cec1a1033a341a6a4cdd71a9206646cb4d699d6a30424decaa7023e26f41dc8a4a84db035c13680d49acf36cc659ccb31bf1345624490ee979b1a745e6869a98cf1b4c6334ccd9ce239d42518c6a99931a6c34e88418cce18023f4c6b10da2315422484430fd219244204c8fa06e323a655ccab03992f963b580fb15b92ebe07d8baf17c9324e41b8baf172d2d466648b51030606346494cc99b8a33240bf8d84929b362c666415b82b634544a68dd29a8b06ec4744d0d821e1d4a5e3c6751a190ece1d9829c97232f1c497c92f031e060c5c847b7903601e43db4d23830e35d268ccd311afe02ea686c28101f21ee467ec45d1985074e0e9820e983b307473b86811c75339e38189e699a735e4548454388663dd42a14acb935226ac38089a08423074c108483b8ada192441d47cb973a042231bc7cb19a510fe1298f6a887710fc07d843b0c6e2b2a21fc69d0d3610fc31bc66708350bd631b82f483db1ac402181ed0511082e10585cc99c309348064bd7958a27a41a28a1c8ff7048413747098ff61fcc6a2454b8e12152c5524ba993aa24ec60d43fba1c20fea0c5c18b1d95250e2c7858d17ae06044a14b6596ca2ea265dc5550b12163c7654217842e083a65ac61d1f593226644817f1a190bf63178404842f0bf410b4cb383022f72655c58f0b1a05fc6d64ca99836135a473c0f911cd145e53489df12c6145c55048e79bd21ee22e6c5cd11cd32967a88e66992b04ac094807b233d0ca61948d191a8d272e66c8dd5031a395a4ccc99902b2339a4cccdd502aa32da1b8c9cb06e22662046c0fb01192ee65538bb913bd2d9e01c803716cd2e7635b86c314352e265c48ca51739) (ReplayFast.packedGroup 6 0x180c0954637933a0efc5094619951a046c4f340cd81821ed403e80cc84db03ac136456b87222902136c5750ae215cc1368546898f1134352426d811209b203cc0790ad62dac6fe8b6484db158413686190ad62b0c5608d4b13ca29f45208661098d18661368561032e15ae33f807912ba37f42aa426d8ac22dac5b283a91bfa01e40cb40eb828203ac2b985750ac209b4044856a82b32cec0ac456ba23604ac094807b004e03442b583d111a515ae88d90f502560cec35690e714560f4a136c5730aea0224136812b025201ec01380d10abe158488d876d0d4a0ebc1ea856b0b9b09fc153426d8ac2446c35790711e0209b44be856a8b8f1adc360893c819b458405f80c1024200a406640eb81d605062ba870881d70504075442d877a242a134c3c3120503ae2b085750ae603ac41b854681d7157c2b08b6d0db6151c45f86cb031615545b7808907520ebc21686a504d209fc3bc843319a20a9c0758c9d0cf60f542e5831d16c6312c7cc442d8d0a065a0a0c1410c3215d430e85610ae215cc21685c70b99186614087b48b9b151c4ae8b510d0a29bc5208a7d15822b0c1de866107220d022e3c561070110b630c861b19221ab4327415988de20f459f8889085a05621a0c6350dfe1bac4238ea309ee1bdc1f386a3203629320a0c55f028109de1e1898e828315d42b8857306821ab42b0916104ee171c36d85cd0be618dc33990e710d644040a046378cf60f4c2e583388be7051464d81468b9b234c1e883d3057a0cf22e3c621070109de2b088e71dc21894779824907a61ae404482770a8f104c493427784ee32b2210c42115210d062ba85710ae614fc2a386ad068115ae4448196868337f41c2856122c217641a086730ad62a446af8ac88ad710842b58ac1156626a454083ef09920324639456b93061bfc5574421951e1bfc5454341a2c211bc873886b0cf61b6c05d82950056009c2108141167622241a0454799223b8229fca7514e61bfc53741d7854a075a29bc69312a914a62b58a2881db03b444d415182a221f228bc6c50b8d0386070853e89f710a439544f999f22e5a033c42900cd131e1de88aa893b3c3c66882db1b1111f649284778dfa248a0e5c5470395114e2948144884b2274445838b11ad104e49086ff12490e8e0888752872719b42918ee086fb008c03681248683086c0acc8b708c22cfc1148159007a0b520f3c66903cd0c86359801c85f312ec33584b503cf079c34d42cf8d121a3a142c4b509e1079601581e4849f18fc23b862483cb18ec31f81e521ee1a7210bc1811769075e30e81d7042d086e59f842f084a20d46f8415982b217ca0a1cbdd0ed236ca08fc089003b050c14282cf003a047c10d8481192a071c5cb8b4912ba41dc1ae86370f86408c37c824f05c626ec3428b50849f18f4127421b859e0a1408f8143003a0c8410d8b4905ea0c1c1c0862105f10c8600e811f09020a12167c2850dda0a1400e83a1023e050c75a9092850b050c1908c9502860b3c1908b4918360a1408f801d0faa41dc1ae81c7214e18dc5dc8d45063239ca190c7d5050a0b3c08f8143003a24ec12686f908fe0d02167c2cf050a047c00e81430faa0df437c854b064203e46708380864318fc49c869b049a3202167c143023e0a143ea81c7172e0d046d842858726050c1d7828704fa007412687d50746152a08fc561023d093e473869a823f050c08f8b85003a0c8437881c7214e0dd423883a100ba1cf403f807d00f60bd4167828509f6206c1274321823e0c8486e43a38cd224e2190c143003a047c1d0805d00fa01fc1bb86270e7a11c431e832108fa1fd43588452823f15842a5811f038e050c00e84130faa19a440c83a306ba206c63b8bb91cad104e08f81c70286007485390cf0faa19a440c875b06ba0e8c20982c1178e272c5dc854d1af2262a209c69b0c1a18fc31343a38e7a200412682d6823f047c2a543938a96050c1d782930fa90c862b18494859f15fc83341f183e20c8c1908b7b1a02060468b41f18a2e0c945d98dc1030236020a1c1f1003a0b3c1be81f1093a3af40e382cf11a60e8c00e854b05ea12047b4875b20f20b8c209826d032e1bbc33a84b51d42050c5de42cf838e12741d181f1003a131c611854b12e2065c24082f5172241dc3e1835d05c618b4369896913ce0b3c1c98762898f0e8c0f8801d098e120427c83c907961bb4209c2e306ba071c3de84131b4913e61d182f4898f0e8c2a5449d83e20e8c0e38b37106e1bb42a543a3893a19a437d84c7003a12743ad84f90c7a0e8c27c81f1003a12042638ebd093a20641ae875b038e11845dc81bb0b9a427c3588d4503ee25c409589db125e200c29b88b7102a25a22e6c4c71d7a07c40e384f90dda04b227cc01d03e213e430e86411c0d13e6263801d093a1d6c27c83a384da077425a8cb5074513e62638ebd003a127440c835d038e19a40f88461177217346118d4509f2306a2e6c01d093a131c75e81f1038e19a41b986250abe04b2263c1c703e220dc59b86ed003a12740e381f1106e2cdc2638669075e13e62af8ef2893b07c400e849d0eda007424e81f107020934310861d20e2071c41b897117223af484f84f916be1fac34b833d190e1734295462d9712237a2f9c14f02ba349a2becf410b09145e68f8b7f03023422179c2f31b25013602680491912))) (q (q (ReplayFast.packedGroup 6 0xc3c491450d924e13de49087031245131e6698a8c88f715a423d44c38cd20a4c80044ad8f1e15e224ec6b3095d11f6355892288f7164c0264463826628721f2c3c50e390eee65190c8869708a43c4834a87270afc43f41ef83de29d21c6c0f510590db61df8a1e8187030c47a404d8ace01321a0c11b19d1095631f869e84330ed466a404d8aea0132075c4510ab613243e687d7094901362b8804d03b603ac0268219124e0f6c2a384ff1232247c48589170d8213f42d4865b1fda0db210cc21904aa013423e4255809a249a10cc04d0ae215cc2b08927124a244c48a89170d5a0f920f2c66b0c3a188c1a0404d8aea013208ad1610b8501e61ea8382809b01e4075804d0ac215c42b9855f022a07944f680890ec5079657683ab088e0e3405f87b503ca0e4a08ad11b022a086432089ed07a6234c8b0825520220354787807b16d108663578462809b01e407585710ac215cc2af804d043219044f683ba843302241d78115060e111a08ac129025600bc08a404d81d601e41ed84ff0d9606542b985610ae2161c04486ad11fe1a3c1ff90b91a56100487a84c70c8227b4126802b00621a74433873b084616cc0268741093a086423d8bbf03162d8c5b2801904422de46908009034a3f621a0c2f90985099e4f683d480f3099c075807907c615c42b98ac114e62b2454e8a810caa288c2ad8f1b07cd099e075807907c6065c2b88573151e29cc54e8a8109fa156c3e887ef164241b46018ac4822b020c1fc407980f215cc2b881150dfe29bc520856b14fa0ef43308340822b03ac03c857307c62a0c5618a7504ce156c795903880f303ac0cb80790dfe29d203cc1970ae615842b886ff032e045403c85b7217104561f1811515222a7c541850d1ffa156a151c65f080e0a8c09981fd0d4e145a23bc1a31a850bee4668f7681d715d42b880eb124e15842b989250dfa248c3568917122a244c1f2842d1232022417d43e58d5e1a941d8891905f71b9436084fd1672217442d88591f3e1c6448e88fd20ea40e417d905486db1abc47e430f921638f448141db924a11dc49341598c761a62075c57102b203ac2b085730abe076c231852307a60c3c1b6838501122ea21b6c6b90dde1ad41b686b70dfa1e3437b885d150226a45398a4507ca2aca1b6c4ad14ba271c58c8afd02ee0db2256ca7f0cc214b2187c2670dde1ad4564830f0c6a1bac42384f7135612b4523446387562bb423185f30dfa25ac5408a9d0c5a29122f9c5f314ba261c58c8afd0c5b198445345f392d22a245214463958e2a4454f8a470a6226d20edc1db0c82148c1ddc24d0f923bcc32886670776118c2f986fd0d6e26a454e8a8f0c7227a22f9cac50a5b269c54d8a71078a149e29683e687772b242bb83bb152229d454f85f313d50eee4e48aff16562bc458d8b292072032422884070a4e213a0edc1db1e7a094c838863b07060ec408483bb08c70e141c043bb87761bf45408a9d151e118c50e43bb8c5a261c5778b1915fa2c441dd8b228c5b29fc54d877710f1076e0ed862d158a1adc0448935151e26a454e8639a10e40f443b462d8dfa022449a8a7f134e2a6c53881310cc20f143c283e68bbf0f144d341db959227045638089075e076c2ef8a910a622a7a2f9c11b139e40e2296c7852071076e88d8db121ea2e44316867f0da62bc20acc57101d6076c29685610abe056429186af0ec5170e2f988d284ab45848088f0f213505662b985610d5a0eac57686390d5e170c377873f1f6a19b442b90bb04a2288c37686db02b2446c19b883722c202fc3da825482b30a5419e80410576056231cc7531591170e31c8af28a5b076c07587690ac21b2c320869f032a157c77986510a46093404485730b0e1a8c3528381076214b487a84c70db60cc42d9890f10ce1a7406a8dfd18322d945b1818b08f608843958f768a5b1ab42e18af315b22b7c5678ae9162e1bdc27e852c8b871b842ec8ac9162e1bdc42e8f9f10461edc62d85c28f6f2c2c7908b1c8ed303ac044868e8c732c944c48a070e362c4a1ddcb3908a218e442e41db81d615842af83bb0112076c291876393aa1bba187cae714920c3c4d846ef87520e361e986b90dd9076e1dd8089071a0eb42b0873f0bda176437186ad0dde076c687895e83b72b845758ae712e627cc5248adb09fa1b140ed46ef8ac21cfc2f685d90d5a15cc31a86eb109e211c4118ea309ee1bbc3b183bd14691d8e1e08a3f09c2278a3a9c3d119061bb239fc6e10d3a43d439f46ef92ee1bbc548473f8f6a20da376c19d223632b21ddc5610d5a02243478641049a1a7c352838107620e141dd8a750dda211c75183c114d91bb67888a6a87771584044868f049a157c3208ef30d3e0e041c286350dd6211c75186a5076219441dd83c107ce2a5a1ddc6ad0ac215cc044868f049a157c29186411de61a7c1c083850c6a1bac42788230fba19441dd84510dda1bbc2ec86e110ce1a7487a80d51bfa062c263872b977e141c59f46ef93062c5424b8b1e8ddb2c0c5868ae5137d0eee31a8af515f22bec4fb84fd07751a8e1ea86a48d1f15841d7909f0d1e0c1c1c084470c3a32d488d8b5f0d3e0102347c3af0ed919fe2f1830719ea2cfc6ec846b16f918e63e986388ce735bc6b9846b1705180e78785fd81e617f2075c0eb028109b641e8cd1140103ae075826d0112) (ReplayFast.packedGroup 6 0x38f454642df81ea2f2a00cccb500321ff2100c6690ab5079610084db03aa079403a401980320b92116c0190a6d07f600c835683d300641ac41138032044a0e2c01905bd038600c81e8810f006438a40718032469a00ac019002901b600c845e80d700642a24055803212da029c0190459014600c8354809f00643b04033803200ca012c019010d008e6708f70804300842c68bf28043109c6ad401990e2006408f801900aa1aac35a4019889e07140358021004a01c402980190ac615842b986b10046165c1be83fd197e1092011c6b100aa01ac01280710b4a0ff427a864906250066029844f06a214440e2887100da01ac0118021009e014434785910d6612040938ed70031014e22783510a2215d40e2887100da01ac02980230042013c028817d11a6164407085a503fa136405d8501024e0f4419e830d184503860e283510a22113c4388023004205f42c8806b004a013c02880710ada02ec1fc837d167e03840c58bbf0a0e227a2c8c06d00e21aac2ac450190e2008c0108b37084a05f2227c57500aa1c7200ccbbf0316006428a8b78884b21c4027805107572cdc3e7837510d10d462b888b486271e6c27441fd80aa01ac0388eb509e90716036806b03850156035805500da070a02ac05510e201b403580230042013c0288561038a05f40fe8065017621a41ba8f01088d07160e2844e80df158461c4055838a013c0288055062601bc1a888f080df01bc37486bf009e014402a8351825a0144027857110e201ac010802500e216442b3837d07f202ec5df8b3f03160064283889916f10c4e0e2869900dd015602a81fd838a1a8c03740559cc60ec4036802310e20d440938051009e01540e28bbf03fa224c08d88ea83fb230403786e910e20f0442c87190d7e019444581311149071603786e910e201b40358575038a047c18981fd0d4e0d44339889d075210947f5431390e215d4036806b038a3e9c33480230042158c0be855b06ea158476b837d0f9d07f62ba867300da01ac0e28501075607f4189467390e206ec45d43ab8aea01b4438806b038a01bc37480511f4e013c1e586dd15da0eac6a288ba83fb07f446045939a02067c607431380a6013c02886ee80df01bc46b40e18b0e21c402780510d1e2efc59f81770b26164400c85550ce635d476f8c0d01c233fa037c6b3062601bc036806b0386013c028856110d10c4e037806d00d6070c027805111a501be355806d00a601440378365067a21c400e87210c7a01ac0118021004a01c418980bb07f20284037806d06ca008c438812700d6070c027805116de2cdc4ed872b0b22062a38ecbd3118d1bbe68b86ed984e06946b246dd84920b6c3368fbc8d7f235c38088ba8d6b2d8446346a78792398a351c8db0dfa233a1a8c05300a20d4234cc70111b507f644b81fd110519163228f0a85b319b416c435186a20cf202ac05500a6199c2eb468f80aa013c02888ec8b87170c548434593ba28541a28a9a8957275425589248d1319a440746638cc60f9a255c9d509560e2c485467f8cae114426484a48cb71a2c3f244ab93aa23f216cc64113da3ba429182db10ca0b6422484aa83cb10340f246478b2a15e231cc74b07f1173e3338312897b12f449345ad9b8e314c0cd8d86897b1c14491449b855e27d214ec57f05391256088901888d712f42054441804e3372204c5c9097a215a18dc4b503e505c625a8593088207ca087c171169225fc68a8641021d0b7631e8f3c84ab04b41ba87a0847b2c9c63a85ad175904ee09d852a84231b1c23541d58c7e11643358d7f22a6330c86a40658ae2159c31f84e704aa20e4032882b0b9d019627382dd0b4a11743f184e705ba117411e85a503aa017c0328689198501965a586510422139c12a81d505ba169411e805f13da3ebc0ba8575214e06d41ea806500ee26ac083899e80cb287c508898f0d7e019216ec6d903a908f60ea85f50ace176a108c21103aa17d427386ab05ba08f402642dd8b2a08440ea85f70bea139c31f845a847b16442ed421183aa1aac27382110db2013602685a4842307542fb85f909ce095435580f706360b743b5823d010e0d540b0833b067a084461d87e2847b075436d823c863703dc59e884485bb075434480f70bf233f4170423d80a2014c19e41d589ce18fc6008567092a19fc2738c010ace126c35586470c720c6c044840901f218fc34a866d0c4208f416e82e100be418c68181d485bb191c2738c010ace126c07c863905ba1e2c32d45c58b8a249218dc6390c8e139c6008567093603e431f84950d2a1a3c356808906360b743c586e102da3f8218dc31b07fa00ac8c2468f89ce30042b3863f092a19fe0388025110d196e77186e08c73139c60085670c7e12542d28639004a238a31cc64709ce159c2d285510a9e0b7c600849b0c7e125435683fd005643522e2c38b11f90ed61e183b5148d11ae32f81fd0b89109e2c78d2687b3109c235900907b118b623d85a4888b15b42738b4b0d62176c3d9869d0cce462c222802b0c0201f476b426b8cce3e841358696862718f4794856d16961ac418985da867f0cfc3fd449d893a2bb205fc1f7005202fa2e3c5c7127e1aec4a345f3935228944e286ff1355170e37e8a8c8b6f1b7419d45798b2211ea2b5c2a70d35156e3208ef28a5b0ef43c8451793da148c7d88f6c861f)) (q (ReplayFast.packedGroup 6 0x774528800303ba446c6898b931aee308c00282f7062e0c346be8d95013a00040d08da705761b5418e8f731b5e0894071814d009200dc8a08433015d000600181dd184600141868d95062e35f4112911b005200040574029800612d404e81dd184600141868d95062e35f46bb911b1a260534024831d0646369c15d80c7005200b4067807b0249031e0018daf1aee2e4c01b82311fee36946da868304c610d42f3409d800607746118005061a365418b8d7d05ee446c04e80af9c7236ca04ecd131b060c941128b931aee038c0a68049006e00040658daf01ea3dcc14a80af0ede1e7438b8349084614e40688f730056027404d80c68197073c112843303c6177414a8f0f1b1900065c98d7701c6344c2508001019500160ee8005004e04a2063c04903e6161c27d8dab018e106c28887970b921ca4312842f090636a2002c1dd000a04a2065c4bf1b55001600181dd005e02cc14b80051b52169408f8f010d5a032a002c003016636bc6bb82971b66162c0ee8b9301c6446c689800501a201ec78085a5023d001625084bf1b5614541ec400383ba07c46118a090006047c0ee8f0100f60702001c1f10f7a07742b982ad03e2087c6688da50452112c0ee911b0466053c08580f51ee6034414a82bb0056085c19285971966000c0c08417027214442df81350e9a0812001c151000a000c3b841819be606045ea42ad9c721692154c39308750a5e71c81dc850b05ac899427b9c5e0ca46a983251cb5085e10b8dc2843f07c410f81dc84672e040c08d28843f446c41241f194a2077659b80f1038344ec2b241b9856603ba0cecdcd1019062664081c104ea0b5a0c1c68b0d4211e4682417f81120cd4119850508a643a42464045808a01f4771414b804e02ca090c66d05521a5a08bc59911790046008811581124422008c1c70021029e0a58039009210a4513401180221f14365891b1ada06e40db80a72236326444888a1030e00e48538cad182e011c0bf8319022a430c0a2814711ee1174247808100f600b40138da1178a02e4283842f1e1a361c55f8f76814f246c6b681b703721b2c4698d09214e2e344488037031e365c5af82f3022e029c211831b074e28042198950822f08a4112821f18ae35ec23a8d80814f012478487a302660bdc004897112a1004648d8121038e2244086818900222d7c6e84011838e246c0908891021a234c0c48ba11bd609ec00887c50d96060c0ce80371a3e01241758177029e029c6dc8225022e1c9c40487e703ba3c5c36681f1052a43c20f8cd1f11a6035406784bf004e379489b887b12a1077646981f114020a1478781dd094212fc2da827f09a20e0c055895a850b3104156829684f703940738dc71bce07c669f8285087612d424385fc814f347c0a78ba1006e234c48d8891062e25c44a884930a6e03940538dc708ea09ec0f889568a6f004402480090a22145409581291bca020c0179134892708a410f8dc708ea37020c4c19903022dfa08bcd1f022e36e20c1c18903062e82175c1c71236048444887c500f63c0214bc1f11415048648d8177038e429c29b891b11a622840c3817f218605140a38cad022a020403d802d004e02e476e845d09260bac2d680890c423c341c181211326274c14b88848a6f04345a288d282ff151448d81c7023e14dc469852511ee22840bf8aad0d562a1c2b78507091e378a0bfc91b0b2205fc0cd8bec8b23246c0e388a1023e14dc469852511ee32643558a870ade141c2478da0830f061c0c1818d193115162bf85008a6f246c0e3857f1122140655583c5077a0f0c4d08a3b20e2285a0d4c61717162f240d48b930322328223ecc2915510036006811d0cfa151a08ec00d0aea230a006c915171e11f4358891d08a2178449b89168017012411283010016047485b8743001a1cd227bc5a108f507fe16d8249214501364b8910b009902d61db8ac302122b1c05a85e1196225b20f1c1ff0ee6078a1a7c34f2065136e54184b78aea29e224dcdc914e91206401873288bf191c00e444f8522245a213c2b107a90d464b8910b08f505662fa815885eb2ddc52042df8c7a126c16f869a852302d408480b5052219f45d282f50d66279c7948b9d1436290c1c282ed212a15cc58042918cfa1e6c17a40b586a215c43558469052219f427b86ab08d20a4405a86b70d822a6a05ac6b108ba0d442b6864b016a210c3cd8062816b0d4423480b50ffe05e421386ab1ae20a420bec5030f4a0ff43a485a4816b02d43ff879b02f9109e1a886b30d5611a4148844f10de109a227c3670e060d5a213c6550dee21647558ce707130e247ed437d84f20b5a1abc3bd14850a46148835706fa1acc21386ab0ae2291c5418abd13d62a445638a9f0dce0bbc2988354884f1acc1ac8926884b446c71c812b025214ac0418fe486fb19f41d087750cf615221abc357124e1acc1ac879b148d0d66355801c86af455c49386ab1cc20bdc33e838905ea0d5c1b383d30ae215b44ac8a9102362cbc56389ab153e1aec56a435786ce1ae21aac4fd0b521b1441943518cfa0d42148c2910d560d520c3cd6d030e32ba1aac7f11e5220ec3258459016e0bac33880b5017213642b686ab0cfa1ac42fd8b8686a31aac17a431382da3b8c39980f1222e2042148ca750e061aac538404194560102125c24b045e0a42172ca13146e) (ReplayFast.packedGroup 6 0x248208cc70b124502fe356891c816b0b0422240a38e02246a03fc5d70a3a1742015c64900fe138c76b802b0146454a054c97508ba210a027c04f0ffd028e04486b111de04d2027c79b0112013c02e873d00fe01ec09a85710ab1013e04491090d62176c2ba80890d62013c5638ab513d6042481780b518aa02642fd404f8216013c1e183c514360edc04c8410809f042c3818aaf07860f1450c83b7013215042fd8c548083005c04486b114ca1aac00e85750082176c26340418112005c53286ab003a15d475a80410e7a139c2278a8a8083005c53286491d6a024c02080890d5600742b886f10d6204d42818d550f4a3b5c1d089748083022400b8a650d5600743248eb50de21ac40b7852901ee11c47e9805f1e5a018c0be401788d2005c02086ab0112007405f80890146192c3558135009e1bc400b827d01521ac46e58df50d0a15c46a08347151502fe051864b0de2005c13c846910023804046404f8146192c3788017050609f404490a7031202a4355825d08d21ac40278cb71872372c5878dbb0232046c02380df044602fc6f78fef1f1e04d62d2801c817f0fbc1f489ee809f005c234804180c203dc84880ba802f0624051864b0de20e84355846901121ac405f89750aba0ffc00e85750ae6005c0c380c50e96203489381350e66013c0b0872f03820b6c02090ad0a9a2e6452d41c187a60cec1378792826b15d432586f107421aac044828d0ae21884124859b0b322edc34d83d30e4a3214397833b0d0a04d422a8a1a830f0224051864b0d5602a437883a1017e11a4358897507fe007400b81891bde32dc1f7811b13c1005e04480a30c961bc41d080bf0aba062435586b10aea078c0e08b95129a092400b81870519070605484690146192c35886f1074202fc4ba83ff087209cc0e085632191078e051864b01121bc41d080bf0aea157435580c5101a449c2b18571176e07c463681e283e30a3412483d303c70cec17240bf8d62028c32586ab0de20e840c48089166e071c062874b101a1d140f881e3017e050a0f8c4690802388c6ff81e30286141c3698ca102ee29620f1c469080237fc59b85a3009e37dc3928347039f1a1425841898d56022475e910b221204a400e8027055a02cc09640bf8da62a32054c6ab011206d405f8ebd221204a400e8027055a02cc05440bf8146192c37883a10d56022405f88e10aba062400b81cf03bb15d400e41cf836a0f4c0e740179dd2005c0ff41cf8a2e250a0c4c0bf11c206d435581891996163c3e285a50ae645442b8890d1aaa20b40cf8948831302fc47081b501461aac0448189003a0706051864b0de211a42b990ad071a0fb42b885630b9a419c43441898112192c37883a111c215740da86ab0d622e540c3828d04920edc21d801d129215d414d83d31ef1061e00b90ed18aa1b446d140bf836a028c32586f107421aac234808904fa09e405f801d0b4a03ec0468187096613d4224910f100206d43a3827113f102fe3558089003a028c32586f104f209f404490a7036a0e8435584690d6202fc2618187068e1a744f6807d0102350411a915d07a61054292833f1141061e26181b51002023433681818d720f4c45040bf8b2e1ac423480a30c963e3c378827d0d5602fc20a85711aa902fe0da846901121ac43a3846d0d0a279454584b108ad028e23480a3036a02fc04481811b3e308a0c0c0890c4e32545cb40bf814606d423480890d6202fc3138361192a0c2423686851296052e35886ab0c7a060205fcc35014606ec0da8089017e238408581a1034624344a49151059216944b189df1e5e2a1a05fc0a3037606d404486b1017e0ab44b189df15421c6c54340bf811202fc05141239702067c0cc8b5d05922e4a05fcebd221204a40a580a9836a04b2051c46901121ac405f80a30156259409180a90e96442c2008e2312c105be2cd801c8153048c05f816f08d202241cf80ab0152028c35881c70e9610040c383750b36166401a81890e721c944b389610d0a32120c4c4690d6202243a58401018a07e41cf89650d5618f40c1880d221a25841f78c850e5e33c470d8d571d1a10cc191822500921b4c3d341878d621d2c06286ab21ba181439c81c70b362e1c4b3416f82461ac405f80ab12ca028c23480890d5625d42ae83ff03ee071c062874b074a12bc86e8e6d0b36181411e4123817e02ac09180892212253c65b4123811202fc0518122817f11a4044816f017e061c5d3836106121a146fa41878d62423439c80c50e962eec3408bdf0d5618120b7c6b108d21aac31e8181174e031435886ab0c7a060c044910b16e607e45d881c302da05bc5e18bdd0da60c044f3418380fe01f407f80fd199106061b087b50182400434e807f00fa210205fc46901121ac405f80890d6227944b381e1155d02fe05f908d018a07e45d840bf974e02fc6dd4151a1723fbc34e414f8db645720a6c0d50cd63a82072c0e501be0c7a072cc5101ca2d6209cc1990b1230da029c16d00a503ae32b80ea826b0c744dd4125830e32b2085cd990f9d0276260809c81e700045c540e381f20622068c1010305032e12e8c1a818f167427b40af8d8a335a052c289169d012e02588e4813b03cc36b4097872e0292043ce7f1d06354c6768e7d0a0e019a029c16f0ef900a602980870dc10016194827a8007403404b4001a14e)))) (q (q (q (ReplayFast.packedGroup 6 0x71c32380e7014a41c435280450662071c32385990ae215d436585870e961f8c25c80490be502961d489d5179100ee0438a7c806b03141b281c7007602941ba857506ee1ccc0e180ff01ce03c43a580550d560ebc07286ad0db607d41468f1f21c2100429f85f30c8e2e1c01a40e580761ccc062836501c21d2c02a81c301fe071c3238031038e039c05283750d560ebc2ba874b0ac615c464586db10960fe45c382090a7e17cc01ac035078a2b0a052c6ab075100ee0708733018a0d943a58055038603c407f80a500760e7c0ba81c701ce1aac08380e9029e0392083c1c70fca0c4c02640e987620d0c026882712ce108452085ef1d621eac2568a028077038439980c506ca1d2c02a81c3029e00ea065cc510d0a31a201dc0ff073e039407880ff014a0de41e48775066201140e380e70d5600ec1478c1b0be6159c2e0403b87921dd40788c19073e1b2c07f80d9038e1aac0748c1b01960a2419686470b3244fc0ca890f084217cc29f8725015a00ec63d822b0fed03a62f986470b8102961cf81c701ce1d2c36d80e921a6403c3ba837b046e188435686fb020a100407286ab183602943ac83c5134904162b38f7081d31d2c0e3839f0db6039c062855d12ea15d435586ad13aa07d41fe80e5051202941f9905b058e1d62073c0090dbe1a72072c941130a064460e40e1818a0d6a06ec33706f502b66678cc705322fc2053c6ff13d5023e50e8ac9153a1954083408b8eaa06ba043ca810dfe2a0a03ecb5717d2064462e40738602098c4a940718c7e1262033c647023d00ee0338d3d00fa00ea033cd3d1812029c033808b010e01c2033c0a7191a022469e8f4d06f230246a6808f1a52019c5c08289065a1f940c8909900e5023e6468f4d181235345b888fd00e20c0c2b18d2f00e60f2c291835d124e1aac209408b9a9a3d340458b81011e34a45b880a79e9a05e40448128811f103c02f80671919022e0c8818f191a103c69440719a8e35340388c8c80fb353413082651a5e01f45c0407391f21074039407d9e9a01746a6807d0112306c35881f880773d340bd83671a7a30246a6808b1a5200ec0db88f4807735346048d3d06ce3d340bd808b1a5207cc047803b11e9022e06f840f230a32345c0819101161e1c0568d330e6e1ec41cd82f70606435c697408f9e9a05ec6a68d47011e103c8c28c8d01122e0417f819111f9023e69488f51e9a35345b8818f1702017403d90b0807735345b8818f06222e04697873d0076088c6ae868521fa10cc15b8d60810f0f1c19888f900e70a64699407185fe022447e40679a7a302406f81f30072353412e80f7161201846a3815505fe08a4062806721e245041698295063a074c6994067884601c46b08433085e35742428d56809b15d41e9402b809e19243588eb509d2018c054802b07f9002e04489d6800b165435580090112013403285710b0e15d40028161011e1ccc3b540058d961aac37085ed0bf217d447f8089000a215c19e833b1e0e002c0308563017a28c4033825b059e306c07280a680cf19044f6824a80170cf437085ed10ae17d42fc85d90d561b2c2b2861b0ed6119c30180fd0e66349405d8f3102920974125838500e6019c3978c85010e03740648b5d17e2302462280e7001503764948d511265021e0a18dff01e6141c64681a51941019e532806701e6032453b406780ce201c2874073810e23e2002c857211600142b280dd0c361dac1e88603034d00160308563017a0f8400282cf01c20f4425583a9007d001665a800514ca1c9403980a7075e28c44f686370069029e84d81f91256306c6718e791a9a029c73840dd9e9a1a9413383ae800b32d40c383a9146210fc7d7800500ee263a033ce99190a3574749806719ed00fe7338d4d035631aa004c009007e13bc07e86db0d39021e6fb80f319e637fc25189b3135a0fbc4db404999ca01246998c4d034a360a024c21d053231fc63c8bf1014e302201fcee300131b6c31684ef09da01440f481c1001208ec0c4803f0d5a0124316869108f60194345907d09ba15c4276841f0d561b2c04381f9075e306c06e40878c5a13bc34580650d421a447748087049a3baa043c47b0d561b2c1d483cf0f9e15d4484808681bb385c73d8e791a9a39b473884d706c5012631684ef09da11ec004823b007e04b4316869109ba180a004c62d09de13b4028847b038215c400482c9218600043fe87ed03e218b403286cb0b0e16cc06e80491bf2372c6fd8d29045604147c58def02a2078c31d844b024206e2024c0491ac206646d9404980ca1b2c2c380e91a2636d46c68049086e08ac3d740e9a22603a40cc8d6281d31d3c11580e903c606646ab40dd996e32340cc8ca08013070431684ef09da01440f880dd001107c6365819481bb18b427784ed00a215c4861400988f6251423d80090456089c1108e0507e2387a004c47b03e616cc31680650ae21b2c2c3867d001203740f181f1064e16fc2f2843708623a320f9c049187907c623d80dd0b661b2c2c38b75115a3d2c43181f11eee194c16a871110d20a5465e41f198fe067c6b041e38cfa0f6c0a88b750b5610ac4dc40098b6637e46168dcb187210dc06f80091eee33141ed88b2838305a4780418989fe2f442b884ef09da13740288419054a0f7c8644187a13632a20bec6e50d8621cc76141358e1a) (ReplayFast.packedGroup 6 0x2c0e3866905ee0ec416f8c37165a163c56989910eca31fc1c2849d21ca11242f4810f008502a627e82f706ba34444818b43168216e43fc855280af1b2c2bf8c868083002c020402b801600ac020c6cb05ee0072015c6cb0979009607d8d550b49002e2ba800a802f02241a8910b05590036336856a801715a400690dd0d5618f402b800b005602243588571029602a400b8913004a16941568d41068e355459b82e10ac60b741d240258d62002c2b880a90d5615a486e863d030602241d2874b018a332465184810cda0b7434a8eeb0972180433c906e802f15a40a590dd0d5618f40448017074a03842d2874b018a060c4068401004a332402080b51005038600b814b0c7a02247c78d41068e355478c82e1008202d616e84cf1a2102a62b8863d0ae615a486e86ab001600ac04486b1098a3fbc2cb859b0152005c2e38915074a114402a83e511f20b7426785631a220d742308917021a1cba054c5690d5643742b88fef0b36165c277814b0ae602245328a67122602a459b88b3105a25240d1810b074902a65328569011244246b3853101c100360068056808320a472e400d805600342b4801714de1aac022400d805615cc0068920801700ac2b48089008223f400b800a80831aac0228040801b003448940418d6215a4015864b0ae61bc41d083850d56038435b80411226242c2168921123a0c3c48a85a70c6203c41b44041802e28cc2c18a62805715a40158041122d00ae35580a9016a00ac28640a98c9215a422e85651d6615c435580890d621e6c03180a904fa324432880f301da23f414889e481db14341488aaf14822a642d380ec81e714ec2738804805715a4355845d005615942cd874b00be232202bc569124e005c358858714ea2ad435585730ae22b1c02084db153e14c427e8057157a173c0228ac2816b1aac79380b50ffd03c631e8241048e23e428b89ed05b63ba433682df09da02348518f591df103b636084fd1fd903962e18a8e81b3291c37f8a4480ff3f5c000404f828a051c040802f005a083c03f404581ca1c3c3e280d9009e03b4022857b023903b602780d90cfa0114286404f81120394387867d0f8a013c2ba850c809f19f406c80e50e1e1f1438180ed093627ac1488f290ada2a444b686b1074a013c08d8ab5205e1d2c062910b03c218140fc8cc081db039438780e98aea1f12072c0d901ca25a4359892301d229c40ee829081d3248c22f801681cb0364491832104ba248c33e856901121ac400b8a710056244430c874b018a1ce42cd86051281038653880171245036633e81410a9502ae37e8a1a814b310c0cf8476811715c42ab4087878a0db203ec277135501a62318a9c80ab3ec407a8f3d0299012e0918ba68093005434e404782c605fa01ac16d0069011632380168013002437040138e661d2c0e380c5038601540228013008e191c07f874b11921ac400b8443170e29ba023c013008a070c07f874b018a1ccc3b5869d196a1fd435886008027071c3238012807303244d34037806e03244d586fd135100de54186fd1501004e39981c301fe011402480350e96031402a8e2b00261c243b590cb0072011c0258bef006e03fc34e81c70b0e166467d8e99014a39340c882291cf23b641d78e950c1a15c420440478e121b4c4f38ac5158e29c4055813112d2211c30689ed1d46199c034886c807303fc025804717de03640e385870b322dcc5ec8bbb17ba029401c843304520b5406484d480e72a0c6ac8a80809703fc384876b01e203640e381b5069a432c1628bef0b0e1b4c0ae89e700e62b1453880ab02622fc462c8847030a012c045407382ba1b4c5a68b5b16aa00e408d822908660bea034c5df158d012e56383c30695004e07f8709196a03c406c8b6700262fa403e8c4f16ae31840c283a9075e304c632837504ba428c30689ed0b3e317c3338c63045e10cc0ab804b1891004e0e380130c8e2f0a009c0ff0e121dac1a690cb19b2397c3a28cb50d3a064472b8e33075e28c4851860d13da396c333829b002627fc4cd4045808a01262ba81c6808b3c040588069038603fc078874b018a01540e380350e660114323804907a20f5403982950d561db424a8c1b1cae14cc71f8bfd16a608a473c8e75086603b2039c25305121f94196909880931aac0d48495007e306c80789d4808b1ccc01a874b018a070c02a806901621aac1a681c7075e03fc03980f10e961ab4043804507f628c40244045838e15cc02240878c9a116a022c8ff0a7e01145ae88cb18f901ce07f8d31000901a6355812b038e191c0e38599006a021c35681c301fe071c37087330e96031402a80730ae615c42b18069000a0cf419d886b1e0e083451885cb05120f4c3278eec814b05740aa8cfa80e703fc07881c70e961ab4039845920ae134c323810280e703fc0788073038e019407f80f1008a041482b8f5910d616643704073838e0194062845d0ace322c1d78c1b03f2032c03e8beb16b231440398c3e810f070c07f80d90e96031402a81c7006a1ccc32380a4808b17cc02280c9010d02960528745063a1b2c0e3874b0b321ab407080e511fe03cc3e08dff02862db40238229085e3c52072cf711916381a070c61b0ed6116c024c8ff1bee1f040e78dfe808b410c2f94035806a1ccc0628365038603fc07080f101b21d2c02a819d0d56)) (q (ReplayFast.packedGroup 6 0x3e9c0ab84cb02a9055e7b48fa70306101c09090210322091c1b386fb0ca20ee406484a701121f6c3ec87e104562084755871f092e20bc818868103090486090857f0df619d48108f6902ae0c740dc815c82af048437d86211f4e15d4119819d06f641e42b08385036e071c0378ec08243048437d867520423e9c2ba81c082433e9c2ba812103e62952090c0890aea15fc37d86750c4240847d38f6913be29e44d08aa31526032415180cd06f641e41c291090072246c543806f0e2502a6386819080df048405481570df6408433a819102c60efc1dc80c9033a05b483c8039038e06dc03740a9815207ac7d381210d7202240f081751f4e2aac49388d513d61ab455a8f1110a21d440c9811b152107ae05480f31ed21bec33a80e1077e0ee406681c114762a8c53c90790afe212c54981fb03d61ab440f8cdf15410706070870d046629f40cb80c90072071c81f8c3881c3269438689a0819b301450c40a98152408407940a982423e9c28b80a901c2094c1c18d2d155623540e3892703de03342b08ba681533e9c28b896d0cfa0a54365831d0d5a2ad41258a47048a02244f582ef01520dbc49341218de60ef41e283c30242096451d82090382095450b42598de603d2090c7010e0a04841de870107860f14379816d041207040ce82558a2e092e3ba86af029d090641b808c813b0274301423f8dfa10f2118c5c1015a0bfc6328e27053238ca06dcb9b0592036a02dc4150ac2024c02d422989ae03920e1c5170385082e2678f3c82773e4c105813a8337066c37681990b25066e68b8d0103362fda0d6c8e913023052078c0f1031104d63578ebc810b3e9c31f845d001900a62788c11020213cc0428819134600a408cc11f018706b448d408d8186087c04681db018704d40c380c31242023408c40c3818604d62ba891a818719f409a8186811b242c04688f90186246c0208186811b19b4114864113da092404681f707e908a60c380c31236242c380892711ea209c7af89028187061c2b986ad0ae22464032890b122a244c48e85a701861abc11840c388a218d4375884f108e15d43ee8ea30c1e249c59c88f90cc20ec47ee80c2842f1b842248f32840b39140d18c5883d307a454c41b9830606740dc816283d328644d28ab7054629f20dcc2a3032106b608c8186832b265c553417d8cda190412489ed011a07fa08ec0fd12f1026e000809b166d03c655089df069e258a074c5750ae205f40d680f101d206b408e8a5e82fb15d41eb85730ae205f42b885750ae61bf443a826f042e08140dc908709fa14c442c88551d560654270822882fb21d417b826f02fa090410b870719b607a20bec647141a293c11f84fd168e05f2120c87507161c1c08e89c2847b446c434409ba23604b200ac049002a3f84370407580ea026c059423b87a23bc41ea40d98cbe1b1c195400b80160362039c00b00e500ee005803a846f002c29f4069801601a2047c00b011d08d6005847c8467002c17a423180161712115c00b095508a60058906844f002c5eb4225801617ca111c00b0aed0886005842083b7002c0ed421f8016151a10cc00b1835085e0058370841f002c4ea420980162b2a102c00b062906b600581ac83f3002c1cc41f7801634e20fac00b179d07ce0058b7683e3002c46141e9801624020f1c00b17c5078600586a483bb002c51841d380160d4a0e7c00b1269070e00587088383002c3c141b980161e320dbc00b1b7d06be0058ab28353002c4b5419f801629ca0cec00b143906560058a0e8323002c4d4418980162aa20c3c00b124906160058a028307002c55d417f8016295a0b6c00b1489058e0058a8082bb002c54e415780162b220aac00b1581053e00583ae829b002c1d6414b801627a20a1c00b0add05060058a8e82570b2c51684f28253002c1d441239e920e0a05cc00b01b2290204ac00b017209f404a8d888243002c562411d81ea0474090852d05e224141c881771d6e216459c85731441048607484fd023a1b042968121120a0e443044121823a14b466a830e823b28bc10c825881d31bf4084870b01d1043e65a809508e5041e12a8868820b30e40968c2122362b4201ccfd720220e0a01bc00b006e00e2081cf732112169207fc001025903ee044803481cb002c07240f580161f52079c00b17b500ae0158bf481e31424529402b986e1454619400b8112002c1ac802b11f901f6043807c81db327c48d40e1876a34da05acf03011901063868041011227941c586e90b0e2f6c123858114fa0ee433280c920a21eb43ee84050c1612942c7901d0269010602087010b0e091c14a83670dd21f5435c808913d61dfc20240419f4e0ec42c0870b0b0e022405a86ad008102d637483670956091c05a817711fa0bf448e40b5848e0e3c3d68f610fba214c78889e114f6101433280c90eae182c2c784a480af015c26f40a983c218cc3d687ab0ef61e3c7d9825f15ee0c2c0aa8612814b0bbc1de836a80af07843198245070e0bbc3d687ab1f3e1dec3c7835f1f66097c57b830b086208a43d3402b801600ac17b86ab00830074491402b801600ac020891a80571b2c022802a8087029468d8c2b03563742015c041124200ac02b802b0cd20104365800b0afe0b9c48b89190d7613f40548819104e160448588f9122a1b9c17780c906aa247c2f886fb048e) (ReplayFast.packedGroup 6 0x74052857f147227443568a3d1e2221343f7908f146d02960468587038e04a40dd8d6b02ee291a02bca3b011a007402b808d02ee03b435681210762277c1c48f6110a63c4455040579476023407689df155605dc1de86ff047e1bf405287ad1ec21e04429886102620f0405c86f50d8604240aa815d02c62b8c46e805712dd042650b8aa303d206a4135820881731bdc30386ea816b2e5c59b837d050e02d203fc07f0aea046203fc22702121f2c37e8a1b039e03d402289db00fe02e42a6407f85da089c37183c32076216c3cc8f670ae201fc1a2819309fa04cc32e89f1065e14845588ab903f6100c0d885d2803f1cb400f40078cfa001a013c67d004d082e105801e810b021400f42178cfa085a00ac015003d05f60be801e847708ec00f42018402007a087c10f003d0ab633e87ba854b441400f40198032007a073c0e7003d00ee33e803a846f19f411b42a38d12007a038c071003d0016002801e8093012400f40098012007a02ac055003d07560ea801e82a3054400f40538cfa014a14ecf27003d0346068801e852f19f439c41e583ca007a0acc159003d07fe0ff801e8527156c00f42918cb6007a147c2d9003d0196032801e84d709ac00f42258cfa0892146c517003d0036006801e8083010400f428993da007a110c67d0441087e33e821e83cf079c00f427b85f2007a13ccef5003d075e0eb801e849f093c00f4277979a007a139c293003d09c62be801e84df32d400f40038006007a136c643003d099e696801e84cb1dac00f41fd83fa007a131cf43003d09865fc801e838b071400f425f8e46007a12dc3f1003d0966390801e84ab265400f424b87ea007a123c53b003d091635e801e80db01b400f42438586007a119c7a9003d084679e801e840f16f400f41f58b76007a0f9c523003d07c628c801e83df206400f41eb8d3e007a0f4cfb5003d077e7d3801e83832f4400f41b99dfe007a0d9c845003d06c62f4801e835f17d400f41a98bda007a0d0c693003d067e348801e833b1a3400f41978d0e007a0c9c66d003d0646334801e8313199c00f41638c82007a0aec63f003d055631d801e827f17e400f41238bee007a08ec67d0cf5040633e82e881e70b6c00f40e989d6007a070c4e7003d036626e801e81af13bc00f40cd89ca007a055c695003d021e34e801e80ff15cc03f89db01d2273203fc571068a262c2ba810900fe217c3ae854d07aa191c04380c9044e048c0ba81b3026602aa05cc57301e902be10385d48153353c0c840078aea02a41e5800701c20642054c575000e007c37d8677015100fe7338d4d007e068405e8dde815302a44d0409787920782034c8d91101013e04481e0804f04744bc81010c59001e2ba80970242001c37c83c90762007c2bf8581053a02240578027052a007c171870d033a01a40b1814b02ba06e40d486291d520bb4364804f0e3e2cc45998d3b0a261aa2057c295003e07d400f80278a9202e400f80270e1a058a013c01f099a13c432c829501921c34034814b02ba06e40cf82ed0d921ab4027902b0a3e06bc6ad8b350fb6144c82a4007815e025c09086f907920ec414a801f000e0b4445181891172285c3e4862b13be0bb42bf85810a922a4c53c8a690266032433f86810fb61f643f086ad0f7e1e6438c875f154216bc2d88eaf026206c41f588ae800f302c003809702420f240c4829505ee009c1718963072a15fc0a38069029e34d2013c09702420f2400380af0df2007c0e3857f028e16042a484f1099a09b45f04007803e025c09086f9052a009c00385810a92035c53c84f1099a050c2854007812e048437c83c9052a007c17189631816090c0168a17031204841d8829505da0e5400383b3019a2a8c06c85d90bd620c455040d98dc2077c2e840cd8422207406c40af811202ba05cc70d033902be04b857f003e04841e4837503e2071c1bc855700d202bc0dd85611a5102be11a8d1d0ac207445b84069803e01a4066870d02662a4a04bc045003d0016002862c812b11c404a407f878a198a020c1010775007e545801f00fe161c079857f1531007e0aa807f0b0e007c0798121012e290402089a5079a28647ae85a70c29025e0aa807f0b0e03cc00f858114fa0484297851107960f244d281e914320324337804f0266065c6b08c091d72035203fc193153207ac56181550fe602e427e807f027e1dd483883c701320e1410f88c502ea022435681d3156e27945578f11012e02bc537876714f904fe49081eb158613f40aa87f3011228640aa89e50d5a04fc557407f83d601fc112413f8b4e18bc09f40b9817207ac5618155077a0704046839102ee3adc42c83e70c22181c85a8fd480ff07ac5618155078a01fc1b381c10cc621647558817011901fe0f58ac3032605546a581eb0172087c0f58ac3078a198c42c8719154a15cc01d80c90c8e0a5403f8c6f03de29bc3ff815506ea02244248c6a817307ac05c41ef83d62b0c0aa87f30d5e0554490813113c907ae2ba8aa48383064c54c41959e9e06b20c9c5711549061608d8cb72212060e75e80fe82af191c7a64121a0423e9c090815703061c3402089a4830715fc2ba818503062a4a0c2c6fb0cea12da0c1c1571f4e15d43658f692042048455280e11546101c1dc819520a21eb43c087dd0609055e2ba81890afe1bec33a816302ba))) (q (q (ReplayFast.packedGroup 6 0x22e32387cf0e7a029c400848b0516165c2ba8065059208e403586db02e6022411080570116037401f8775023602b4112408f8c8e027c0478085010d027e323809b856e1692047c08f0c8e16948a8880b0d022342047c647214e0b2404740979a1a009402e408f9b6e1a146de40858db2169203ac00b06f20dd40e840618dfe023a014c089038e03f409b800b0c8e00a4003803f043e088402cc11b19c500f603f8e56805b005c01680610ae22edc2078573017a00ac2ca85990b3615d401e4047847222c201ec03d046e00ec10f83e30816132404f80eb1aba39d40d5837501a500b600b840f0ae600ac2ca85990b3615d401e89750c71005e3a5802d005616542cc859b0aea15cc00b803d846e00ec5cc8220805700a402b81570ae616642cd8005005500b61ee87e2805315cc05e85990b3600142ca85710aea015c0128029005a01cc0448219199900b62b9859b0b32001402b802b804a074a014c025081e102c044814f043208a200fc2ad14c2349200cc163049205f40798289051a0aa400f83d104b6009200ac57500ae00542b1819101120a4c88481c7029e006422381df003b07d4313401980b2005404481c70322158c1498219029e15845ff891a802b005402b875b0b02064448d81c7003200a200ac0570eb6022400a858100b2064400e81c70d5a1b842ec8019005203c42a482730286026a00cc0970bc60a4c0e94015802a07bc02a8118802b005422e82a302ba15fc8618581003200b47a781e700ea05c42b240199d8e006200ac57f2186160400a808905963b4c3ad80d50055005608c80590afe16040ef83cf0112430c09582cb05123b4c00a816901dd00ae015831d005a00a43e281df0b0206441e5808902560b2c096855f05261f7c36d8086805b00a43e281df03220a8c22e802d052602241b981f9035900b60ef83cf010a07f4005402b80521f140158a1700530464014802b8d5e0392014c119005a070435681df0b0215fc02c8191008e30640cd812d0abe0084193802905460224005829306e60272014c0211fde2cfc10d803d01da00a445b821d005606fc0de858d05aa0a646038199183d00ae10e802b01be0a6416a8535025e349a014c19f054e00a41e74021804220f40f681a50271011e2c0857f00b205140238d691035011e2bf814502321ab402c81df089a1b842ec807b011204d40c8855f02860a8c0058ce105260dcc22388fd030e24741a788f4805b04640ef857f00b202ac02383370dc2051c09f81a9005a084a055c119025a157c04480ab01cb07bc00540ab80b202240ef85810afe02ac15182b503ad02ae05588ff02b611843708b3f027e06a4772803d042a3b3459d821b052a0ad445b8279159a14f2055c2cb0db604ac0728ecd010d01660c8857f00b23ae405582a3020609146518056820715fc85440ed81da2a12077c22b029a065412040ab83be02ac1e5805681db299c1f78a9481cb06a40e081eb010e058c79840ab8afe3ae417385810d9e02ac061c6d9010d02ae0c8857f05ce3ae402c82e102c61b64055409d843206b204bc61b013a025a054c007043d025e7d8826480ab1abc005404386ea0e740b18025049a015485380ed0c3e010c1318fd6808703cc0ff824302b23c1a012c089012e00742ba80a90086022404b816f004a0f5402282888153025c044802500fe0d7400e86470aea070c72d857500f9010e044802506ba01fc04b801d0c8e15c405480c300863752061c461214e1ef2021c6472212368c4fc90a700862f9c1ba818d054102a675e855713f1025e06180398aea076a01bc0c500e5009604b81db012e022407781cf004a046c072402580720f1c094809700e600dc0128089002602a4844859502ce2fc2077c0250112004c0548097007204a403983c7006e42242ca816702622fc2012c0a90c8e00e41e38129012e01cc01b80a9008a040c0128571053a091c11980ef050a15640b28107187204260c68bf0804b040c01c83c70252025c039803701520ec40448109219e042c20a85710049042604d80ef0209040e01c83c70252025c039803701520114316810301c204140b1824d06ea3bac40082908153025c07a403981520a54084824d0706025c04480f5025201cc01c8037024227ac88480e50236191c5f8413190260392090c3c50c8e31ba054c0970242070c0544129808a07c2090c0971356025c0e14109812e076a076c24d04c207cc01c40978112001c1008563012d03162508036814f093402bc0890015013604481dc807f029c0a5400b80ae071c01f804d0016015c04680b1007e00d400980ed0e9603144ba85750ae215cc1e884190392166c0b0833d057a014c022827680a7166c00286ad00a503b615581610aea0cf41e8403f8016015c0468129041e004c0b081c70ac215cc01f40578016015c853808d041e0e8c09485610f41015e0468129088e4424005c129001608ac046805701d902ce18d8441016503b6005822b011a308c5cb8ebd214e06b205cc1610025029602280e0801704a40e38575038e08ac04686470b360294009807b02ce2f240058045051206ca005c6470b36166400585730009002e00581771b3902960e3822b0c8e0f4c35c8e6680af191c05c8d6b02ee015c0b687010149015e02b817e817302340dd8057036d029604681290376161c0e38d6b02ee) (ReplayFast.packedGroup 6 0x46c5d5400d808e166c02380c7001e00347008b37016a3202006c047018e001c007810d01fd001e009801f0d5e002c0208007001a004c0e380230036007c357800b03de15843e7873d0c4e13e410c86ad040e161428880c31cea001c0068013038e008c00d87cf0c4e11a439e809109f211bc00f86af04321b2c0a98c250a8639e2006c0230036007c357800b000e004c0e38837172e2d24183800d12b9008e00381d28037001c0e9801b003f004c08f401ba236045400981c7000e3c0403d805520e23cec04480cf0139004e3238013000e008c02f801b00ae15d42b88573005a2edc0078599017a00143cf808903a6007c7df8219044a032c064803a8047191c0098033004615cc7eb403380ae001c0e987748047004c019800f0026026c00d801300ae001c01183ab0582074c04740338026008c8a8862c80470024009c01b000e15c432380130b3600cc3579071029e086421d8023172d00ce0038c35093a308c5cb80910047057c0d640138026191c00d862d0aa2001c78080328027191c00d80070d5e053c0058013043201ec0b38bc90702008c060403383a62e5a00dc00703a615cc32380570aea001c3ba85e3006e022410c8c6a800f006c0038033009a015c2b88599176e1abc0098035067a1b842b9802d00a6172c2a440078066013402b824d000e1dd40248561001e15c40478089010a07442b18f3b088e15cc07c8cc30176016c2358065020202bc08e404d806602240e380490ac2013411a822303761c040a5818502810136044800b000e00cc0e38561201e0ec402681bb1d810136044800b049a001c0e880330ac2277c02c8a868093001c1fb80568067001c47d800b0d5e006a000c001034d001e003801b804a015a003c055003600cc003858503c607c2003c00703dd006e00d86af001600d405c833b06ea01163ff8016803701541ce8033008a078400d862d229216da022c0550c8e15d41ce80330d96097418e8375078e060c59b827d214e1d1c08280df008a012422680fe809327e44cc834a808b2cdc8538105044a30c406480b5096600ea019c5710d5e002c0208571038e1abc0058163049a072c1058263006615840a1800d0abe3c4c0c48425008a15540cb80cd01d2013a022c1cb09120122019c6af001609342b882630d5a058c10581cb070a00cc01091091dd605ec0268045009202dc0cb8255009f0144370404d838e01bc0854045838e0e1413e880102a2206c543806f0f2500ce0e3800b06ea1594233846501fe0ec40058ebd027a0cdc085803305060762020c00703c500360138067001a15840e38027008a1314044800b12e201040a7883703c6043c1c0404183c60934326827103960e02006c1c7008e1584006402181120102006c15d004e047c02284c503d600840068a090dc206bc0f286af084a1612006c4c5008a00840ae8027023e11740068cbb021e075413882670112002c0a7804f009208ea006c027023e00343578041809e002a006ca87098a01140108027023e1b2c0ae845d08d208ec00686af0d5a053c0f285850a220124020807113be103408d852b0f2a0ccc45f8542809309f405b80870092048c09d4021804e117401081cd106e1404087812504ce340a010c0272236008402681ad011208d2026d11b02ba009c08f90a704f6180c038858504be10342954021804e008441f4047808a078a010d0a70041011600a800700ad01060c5856119d5009e0138186807300641e3828c804f00e40138089053d00e60468027070a010448d815702f205ec00486470ae600e40b18025049a0a240f58065000a23e47eb91250aa2153c044822f024e071447e80e70461009e01380a30ae6011c01c806500d223e4035891f017e011404682530072064c48a891308a22464788804d109e0ec4254406b807201940468027013209a40264069804e0f14026c027008a245448c89130cc2149a025c025049a058c32385731dd600240c980051fae153c08b9149020d011e49186fd004d01160138571014501063808027807200544934009808e0b3400782c90b2e191c0468027008a00242b18179033a065c02082110142095c47c826d00ed011e013800f011a0b242cb859b0c8e01140048179034206740cb8dcb01420812022c00f007302a404640278072003e00d804d0112166c00d802700ea003a020c2790011009e2cd8647004e1f3c0528800804f011488d82c90b36191c2ba80d701b2025c03987a10096063c61c80c50496022410c401b8592165c2cd8647003608f42ba8ca50f9e2004242802701c1006e164859b0c8e08f42ba85710592165c2cd80411002025464b873d0506024c101847901c21364310804503ee05e400d86e108120f84019804703b201ac2e58173023a09442ab401b8a361b6c00d868100d101062ba85710592165c2cd864719d621a44a48f7920ce146c2ab8563010205246d1831d0da6020c04f808b00820d5c563409f81b62e5414d8612810715c4164859b0c8e21a483380810106155c28d8f79129215d42cb804501161b840448b950016053c356829b049a17fc39882248117003c2b882c90b2e191c434851b0aae1b8419c81a1045a083410b4027844222cc26b81a30211003e2cb8647001e01343e780e301a20ac4013400f809a0b242cb86470f9e2004032808b194e1b84340800f1015)) (q (ReplayFast.packedGroup 5 0x191c00480050079002e0e38057001e0094044800b0002053c10c8028801f0034032802c80170224000800d038e002c007826f00ae0dec1c2804b029d003e2b881c68017166c0e3400380ae0034003800300220004001837501120de40e8800d0006001c12c8001076200342b0801d0215000e00185610001000e0448001000e002c0078f6f00f6000c3e7900f00b9000e001808901ea001c000800b001e3e147f486e10222158c4d7800d06ee053c13c80430032098440d8a7900fa277c1a08a86801f0004006800f070a053c0218106801f1f3c85388688017022488480008007191c0018001216205ac007862c80070004006800700ae000c03285710aae002c1d588690c4e004600c83d48017000400690a70f9e010c0e9400380ae0094044800706ba01fc0a782191cad000600d8003001a00040b180110016064c0798289054a02d2005c00b0036000c00087c90aea191c00f40018006002c3e4800d003615d400385710c8e166c845828907ae0002005c01b0aea000c009800700160094010801700f10086006801b0006002c2b880210aea0044003908b00720f540894021803600340018163002600bc01880210016008c01285990b3601b400240238036001c2b88647028e03fa010c0030f92006c32380628037071c00d401f8022060200dc11f0036005c00383d50041005e00680030022001c0c9828f016a0a22001c1d301120034005801306fe005c0018011172e001c2bc825908fe050a001c00d000e03dc12c8002802f004441b8219038e191c5e440138022003431080170046007c0098836803f008c0e940178c461884006801f002d008e00686230c42007e1498056802f0224310861d001a002c12984810372071a009cc81021d004600986470112071c003810d002e234c00d89710166254450085890a02004200bc013001a006c00b801f055e0afc15c824f0285007e00383d48037003400a40178026071c003810d001a019c00383d107aa00e40e986af0139004e0098007021a071c07f4013800e0434006802b01fd00360238647001a001c009810d003603fc023800d0c8e004c00d9097005e2f043a58023093e005a00dc40f0135004e02386470026006c00f8b368037004c0238647001a01145cb801b1861007e75a802c803709f40e94013808e15d402b8047000e0034009801b01f20b04140827d04ea10542818491084e403a00dc013008e15c400385570c8e006c3e783ab125a12ec260877903a5006e009804702ea191c2b8800d000e06d414b8061003609fc00f402387fa19141fc401f9e1600b200dc0290112088a009c00d008e191c1108089007e) (ReplayFast.packedGroup 1 0x9c0068001002a000a000c00501120002002c00b000e00340e385750021000602b8001001608640e380b101f60dd400680070ae6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29633 : (runProg 6 (evenMask 217) (s29633,get4 s29633 0) p29633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6187 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 45] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h79 h96 h106 h109 h111 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29633 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3724,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,Z5401,Z940,Z940⟩,⟨(R Z1764 u106 106),Z6909,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2716,Z7492,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4202 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1118,(R (R Z5606 u32 32) u96 96),Z1118,Z1118⟩,⟨Z1961,(R Z7032 u46 46),Z1961,Z1961⟩,⟨(R u64 Z2877 64),(R Z7783 u46 46),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4796 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1302,(R Z5759 u106 106),Z1302,Z1302⟩,⟨(R u57 Z2093 57),Z7175,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u64 Z3267 64)⟩,⟨⟨Z654,Z5176,Z654,Z654⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z6760 u46 46),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z7323,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3787,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z5461,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1817,(R Z6928 u46 46),Z1817,Z1817⟩,⟨(R u117 Z2745 117),Z7576,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4421 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1153,(R (R Z5632 u32 32) u96 96),Z1153,Z1153⟩,⟨Z1977,(R Z7064 u46 46),Z1977,Z1977⟩,(R u57 Z2921 57)⟩,⟨⟨Z464,(R (R (R Z4834 u32 32) u78 78) u96 96),Z464,Z464⟩,⟨Z1346,Z5859,Z1346,Z1346⟩,⟨(R Z2215 u47 47),Z7194,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3341⟩,⟨⟨(R u15 Z711 15),(R (R Z5240 u32 32) u96 96),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1535,Z6784,Z1535,Z1535⟩,⟨Z2495,Z7362,Z2495,Z2495⟩,Z3583⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3862,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,(R (R Z5517 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u68 Z1857 68),Z6952,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2783 117),Z7650,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4452 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1176,(R (R Z5648 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u111 Z2023 111),Z7093,(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z541 u79 79),(R Z4885 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1393 u89 89) u123 123),Z6513,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z2266,Z7238,Z2266,Z2266⟩,Z3415⟩,⟨⟨(R Z784 u32 32),Z5281,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1571,Z6830,Z1571,Z1571⟩,⟨Z2623,Z7414,Z2623,Z2623⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3886,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1087,Z5586,Z1087,Z1087⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6986,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2820 53),(R Z7723 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4502,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1229 u96 96),Z5679,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2066,Z7132,Z2066,Z2066⟩,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1444,Z6733,Z1444,Z1444⟩,⟨(R u111 (R u109 Z2325 109) 111),(R Z7283 u46 46),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,Z3470⟩,⟨⟨Z882,(R (R Z5346 u32 32) u96 96),Z882,Z882⟩,⟨(R (R Z1706 u105 105) u113 113),Z6884,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2677,Z7451,Z2677,Z2677⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3729,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z954,(R (R Z5418 u32 32) u96 96),Z954,Z954⟩,⟨Z1787,(R Z6913 u46 46),Z1787,Z1787⟩,⟨(R u53 Z2722 53),Z7512,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z175,(R (R Z4262 u32 32) u96 96),Z175,Z175⟩,⟨Z1123,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1123,Z1123⟩,⟨Z1965,Z7046,Z1965,Z1965⟩,⟨Z2892,(R Z7804 u46 46),Z2892,Z2892⟩⟩,⟨⟨(R u1 Z395 1),(R Z4812 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1312 u58 58),(R Z5773 u106 106),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7179,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u64 Z3275 64)⟩,⟨⟨Z660,Z5192,Z660,Z660⟩,⟨Z1506,Z6768,Z1506,Z1506⟩,⟨(R u64 Z2471 64),Z7337,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z5480,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),Z6934,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2754 53),Z7586,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z243,(R (R Z4426 u32 32) u96 96),Z243,Z243⟩,⟨Z1158,(R (R Z5636 u32 32) u96 96),Z1158,Z1158⟩,⟨(R Z2003 u47 47),Z7070,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4838 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1358,Z5867,Z1358,Z1358⟩,⟨(R u111 Z2233 111),(R Z7198 u46 46),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3355⟩,⟨⟨(R u15 Z719 15),(R (R Z5245 u32 32) u96 96),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6791,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7373 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3874,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),Z5531,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1863 68),Z6960,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2787 117),(R Z7663 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4457 u32 32) u96 96),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1180,(R (R Z5652 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2033,Z7108,Z2033,Z2033⟩,(R u57 Z3015 57)⟩,⟨⟨Z546,(R Z4903 u78 78),Z546,Z546⟩,⟨Z1418,(R Z6615 u46 46),Z1418,Z1418⟩,⟨Z2275,Z7248,Z2275,Z2275⟩,Z3422⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z5311,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1592,(R Z6844 u46 46),Z1592,Z1592⟩,⟨Z2645,Z7428,Z2645,Z2645⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z3986 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1097,(R (R Z5591 u32 32) u96 96),Z1097,Z1097⟩,⟨Z1924,Z6995,Z1924,Z1924⟩,⟨(R u117 Z2834 117),Z7739,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4578 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1233 u96 96),Z5700,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2071,Z7138,Z2071,Z2071⟩,Z3158⟩,⟨⟨(R u68 Z586 68),(R (R Z5124 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1469,Z6738,Z1469,Z1469⟩,⟨(R u109 Z2377 109),Z7296,(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3491⟩,⟨⟨Z890,(R (R Z5350 u32 32) u96 96),Z890,Z890⟩,⟨Z1723,Z6890,Z1723,Z1723⟩,⟨Z2693,Z7456,Z2693,Z2693⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z966,(R (R Z5432 u32 32) u96 96),Z966,Z966⟩,⟨Z1799,Z6920,Z1799,Z1799⟩,⟨(R u53 Z2729 53),Z7522,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4302,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1127,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1127,Z1127⟩,⟨Z1969,Z7055,Z1969,Z1969⟩,⟨Z2901,(R Z7813 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z424 65),(R Z4825 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,(R Z5786 u106 106),Z1328,Z1328⟩,⟨Z2189,Z7183,Z2189,Z2189⟩,(R u64 (R Z3289 u32 32) 64)⟩,⟨⟨Z669,Z5220,Z669,Z669⟩,⟨Z1510,Z6774,Z1510,Z1510⟩,⟨(R u111 Z2481 111),Z7343,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),Z5508,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),Z6938,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2759 53),Z7633,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z251,(R (R Z4433 u32 32) u96 96),Z251,Z251⟩,⟨Z1164,(R (R Z5640 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2010,Z7074,Z2010,Z2010⟩,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u15 Z506 15),(R Z4855 u78 78),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1372,Z6185,Z1372,Z1372⟩,⟨Z2245,Z7220,Z2245,Z2245⟩,Z3373⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z5257,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1553,(R Z6802 u46 46),Z1553,Z1553⟩,⟨(R Z2582 u58 58),Z7386,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3603⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3878,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),Z5557,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),Z6972,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2806,Z7688,Z2806,Z2806⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4461 u32 32) u96 96),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1192,Z5662,Z1192,Z1192⟩,⟨Z2052,Z7116,Z2052,Z2052⟩,(R u64 Z3070 64)⟩,⟨⟨(R u4 Z555 4),Z5081,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1424,Z6716,Z1424,Z1424⟩,⟨Z2287,Z7260,Z2287,Z2287⟩,Z3456⟩,⟨⟨(R u1 Z819 1),(R (R Z5327 u32 32) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6854,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2661 u113 113) u123 123),Z7435,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1102,(R (R Z5595 u32 32) u96 96),Z1102,Z1102⟩,⟨(R Z1948 u46 46),Z7007,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2844 117),(R Z7750 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4672,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1248 57),Z5706,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2077,(R Z7148 u46 46),Z2077,Z2077⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u68 Z592 68),Z5134,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1473,Z6743,Z1473,Z1473⟩,⟨(R u111 (R u109 Z2428 109) 111),Z7300,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,Z3503⟩,⟨⟨Z911,Z5360,Z911,Z911⟩,⟨Z1734,(R Z6897 u46 46),Z1734,Z1734⟩,⟨Z2699,Z7469,Z2699,Z2699⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R (R Z5439 u32 32) u96 96),Z970,Z970⟩,⟨Z1813,Z6924,Z1813,Z1813⟩,⟨(R u117 Z2737 117),(R Z7535 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4332 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1135,(R (R Z5621 u32 32) u96 96),Z1135,Z1135⟩,⟨Z1973,Z7059,Z1973,Z1973⟩,⟨Z2908,(R Z7833 u46 46),Z2908,Z2908⟩⟩,⟨⟨Z453,(R (R (R Z4829 u32 32) u78 78) u96 96),Z453,Z453⟩,⟨(R u122 Z1334 122),Z5814,(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z2209,Z7190,Z2209,Z2209⟩,Z3331⟩,⟨⟨(R u15 Z706 15),Z5233,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1520,Z6780,Z1520,Z1520⟩,⟨(R u111 Z2487 111),Z7356,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3840,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5512 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),(R Z6942 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2763 53),Z7645,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4443 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1169,(R (R Z5644 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u111 Z2014 111),Z7080,(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u57 Z3001 57)⟩,⟨⟨Z523,(R (R Z4867 u78 78) u106 106),Z523,Z523⟩,⟨(R (R Z1389 u89 89) u123 123),Z6273,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨Z2256,Z7232,Z2256,Z2256⟩,Z3380⟩,⟨⟨(R u15 Z760 15),Z5264,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u15 Z1567 15),Z6823,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u122 Z2601 122),Z7402,(R u122 Z2601 122),(R u122 Z2601 122)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3882,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u117 Z1069 117),Z5574,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1900 117),(R Z6978 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2810 53),Z7695,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z334,(R (R Z4466 u32 32) u96 96),Z334,Z334⟩,⟨Z1211,(R Z5670 u106 106),Z1211,Z1211⟩,⟨Z2058,(R Z7124 u46 46),Z2058,Z2058⟩,(R u122 Z3092 122)⟩,⟨⟨(R u4 Z563 4),(R (R Z5102 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1436,Z6721,Z1436,Z1436⟩,⟨(R Z2292 u106 106),(R Z7274 u46 46),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3463⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R Z5341 u32 32) u96 96),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u1 Z1663 1),(R Z6870 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,Z7445,Z2666,Z2666⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4126,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1110,(R (R Z5601 u32 32) u96 96),Z1110,Z1110⟩,⟨Z1954,(R Z7018 u46 46),Z1954,Z1954⟩,⟨(R u117 Z2848 117),(R Z7759 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1291,Z5724,Z1291,Z1291⟩,⟨Z2081,Z7161,Z2081,Z2081⟩,(R u111 Z3257 111)⟩,⟨⟨(R u109 Z644 109),(R Z5148 u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1487,Z6749,Z1487,Z1487⟩,⟨(R u111 Z2433 111),Z7305,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3530⟩,⟨⟨Z916,(R Z5373 u106 106),Z916,Z916⟩,⟨(R Z1760 u106 106),Z6905,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2710,(R Z7479 u46 46),Z2710,Z2710⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3725,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z941,Z5413,Z941,Z941⟩,⟨Z1765,Z6910,Z1765,Z1765⟩,⟨Z2717,Z7502,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4204 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1119,(R (R Z5607 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1962,Z7037,Z1962,Z1962⟩,⟨Z2878,(R Z7787 u46 46),Z2878,Z2878⟩⟩,⟨⟨Z387,(R (R (R Z4800 u32 32) u78 78) u96 96),Z387,Z387⟩,⟨Z1305,(R Z5760 u106 106),Z1305,Z1305⟩,⟨Z2140,Z7176,Z2140,Z2140⟩,(R u64 Z3269 64)⟩,⟨⟨Z655,Z5185,Z655,Z655⟩,⟨(R (R Z1499 u89 89) u125 125),Z6764,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u111 Z2444 111),(R Z7328 u46 46),(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z5476,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,Z6930,Z1818,Z1818⟩,⟨(R u117 Z2751 117),Z7579,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z228,(R (R Z4422 u32 32) u96 96),Z228,Z228⟩,⟨Z1155,(R (R Z5633 u32 32) u96 96),Z1155,Z1155⟩,⟨Z1984,Z7066,Z1984,Z1984⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4835 u32 32) u78 78) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1347,Z5860,Z1347,Z1347⟩,⟨(R u111 Z2220 111),Z7195,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3351⟩,⟨⟨(R u15 Z713 15),(R (R Z5241 u32 32) u96 96),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1544,Z6787,Z1544,Z1544⟩,⟨Z2498,Z7364,Z2498,Z2498⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3866,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5518 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1859 68),Z6953,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2784 117),Z7655,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z281,(R (R Z4454 u32 32) u96 96),Z281,Z281⟩,⟨Z1177,(R (R Z5649 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2026,Z7096,Z2026,Z2026⟩,(R u57 Z3012 57)⟩,⟨⟨Z543,(R Z4887 u78 78),Z543,Z543⟩,⟨Z1394,Z6515,Z1394,Z1394⟩,⟨Z2267,Z7239,Z2267,Z2267⟩,Z3417⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z5282,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u15 Z1572 15),(R Z6835 u46 46),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2634,(R Z7419 u46 46),Z2634,Z2634⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3890,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1088,(R (R Z5587 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u117 Z1913 117),Z6987,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2821 53),Z7733,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4542,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1230 u96 96),Z5687,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2067,(R Z7133 u46 46),Z2067,Z2067⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z580 68),(R (R Z5120 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1445 u96 96),Z6735,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u111 (R u109 Z2336 109) 111),(R Z7288 u46 46),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,Z3471⟩,⟨⟨Z885,(R (R Z5347 u32 32) u96 96),Z885,Z885⟩,⟨Z1712,Z6885,Z1712,Z1712⟩,⟨Z2690,Z7453,Z2690,Z2690⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3730,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,Z5424,Z958,Z958⟩,⟨Z1788,Z6915,Z1788,Z1788⟩,⟨(R u53 Z2724 53),Z7514,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4264 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1124,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1124,Z1124⟩,⟨Z1966,Z7048,Z1966,Z1966⟩,⟨Z2895,Z7806,Z2895,Z2895⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1313 u58 58),(R Z5781 u106 106),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7180,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u64 Z3276 64)⟩,⟨⟨Z663,(R (R Z5195 u32 32) u96 96),Z663,Z663⟩,⟨Z1507,Z6769,Z1507,Z1507⟩,⟨Z2472,Z7338,Z2472,Z2472⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),Z5494,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),Z6935,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2755 53),(R Z7593 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z248,(R (R (R Z4429 u32 32) u96 96) u106 106),Z248,Z248⟩,⟨Z1160,(R (R Z5637 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u111 Z2005 111),Z7071,(R u111 Z2005 111),(R u111 Z2005 111)⟩,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4842 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1363,Z5872,Z1363,Z1363⟩,⟨(R (R Z2239 u105 105) u123 123),Z7200,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3357⟩,⟨⟨(R u15 Z722 15),(R (R Z5246 u32 32) u96 96),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6795,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2560,(R Z7379 u46 46),Z2560,Z2560⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3875,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5544 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1864 68),Z6964,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2788 117),(R Z7674 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z304,(R (R Z4458 u32 32) u96 96),Z304,Z304⟩,⟨Z1181,Z5659,Z1181,Z1181⟩,⟨Z2038,Z7112,Z2038,Z2038⟩,Z3052⟩,⟨⟨(R u4 Z548 4),Z5069,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1419 u32 32),(R Z6673 u46 46),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2276,Z7251,Z2276,Z2276⟩,Z3424⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5312,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1594,Z6846,Z1594,Z1594⟩,⟨Z2646,(R Z7430 u46 46),Z2646,Z2646⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3988 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1098,(R (R Z5592 u32 32) u96 96),Z1098,Z1098⟩,⟨Z1937,(R Z6997 u46 46),Z1937,Z1937⟩,⟨(R u117 Z2835 117),Z7742,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4588 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1234 u96 96),Z5701,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2072,Z7139,Z2072,Z2072⟩,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u68 Z587 68),(R (R Z5125 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1470,Z6739,Z1470,Z1470⟩,⟨(R u109 Z2382 109),Z7297,(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3493⟩,⟨⟨Z895,(R (R Z5351 u32 32) u96 96),Z895,Z895⟩,⟨Z1724,Z6891,Z1724,Z1724⟩,⟨Z2694,(R Z7457 u46 46),Z2694,Z2694⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z967,(R (R (R Z5433 u32 32) u96 96) u106 106),Z967,Z967⟩,⟨Z1802,Z6921,Z1802,Z1802⟩,⟨(R u53 Z2732 53),Z7523,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4312,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1128,(R (R Z5618 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1970,Z7056,Z1970,Z1970⟩,⟨Z2904,(R Z7819 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R (R Z4826 u32 32) u78 78) u96 96),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u122 Z1329 122),(R Z5788 u106 106),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z2191,(R Z7184 u46 46),Z2191,Z2191⟩,Z3317⟩,⟨⟨(R Z675 u46 46),(R (R Z5222 u32 32) u96 96),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1517,(R Z6775 u46 46),Z1517,Z1517⟩,⟨(R u111 Z2482 111),Z7344,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R (R Z5509 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),Z6939,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2760 53),(R Z7639 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z254,(R (R Z4434 u32 32) u96 96),Z254,Z254⟩,⟨Z1165,(R (R Z5641 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u111 Z2011 111),Z7076,(R u111 Z2011 111),(R u111 Z2011 111)⟩,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u15 Z512 15),(R Z4857 u78 78),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1373,Z6187,Z1373,Z1373⟩,⟨Z2248,(R Z7223 u46 46),Z2248,Z2248⟩,Z3375⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z5258 u106 106),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1564,Z6809,Z1564,Z1564⟩,⟨(R Z2585 u58 58),(R Z7388 u46 46),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3879,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),Z5558,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1877 53),Z6973,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2807 53),Z7689,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z330,(R (R Z4462 u32 32) u96 96),Z330,Z330⟩,⟨(R Z1203 u32 32),(R Z5663 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2053,Z7118,Z2053,Z2053⟩,(R u64 Z3071 64)⟩,⟨⟨(R u4 Z557 4),Z5084,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1429,Z6717,Z1429,Z1429⟩,⟨(R Z2289 u106 106),(R Z7261 u46 46),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3458⟩,⟨⟨(R u65 Z840 65),Z5333,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6859 u46 46),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2662 u113 113),Z7439,(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4010 u78 78) u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1104,(R (R Z5596 u32 32) u96 96),Z1104,Z1104⟩,⟨(R Z1949 u46 46),Z7010,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2845 117),Z7754,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4682,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1253 57),Z5707,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2078,(R Z7154 u46 46),Z2078,Z2078⟩,Z3211⟩,⟨⟨Z595,Z5137,Z595,Z595⟩,⟨Z1475,(R Z6744 u46 46),Z1475,Z1475⟩,⟨(R u111 (R u109 Z2429 109) 111),Z7301,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,Z3505⟩,⟨⟨Z913,Z5362,Z913,Z913⟩,⟨Z1735,Z6901,Z1735,Z1735⟩,⟨Z2701,(R Z7470 u46 46),Z2701,Z2701⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R (R Z5440 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1814,Z6925,Z1814,Z1814⟩,⟨(R u117 Z2740 117),(R Z7542 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4370 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1137,(R (R Z5622 u32 32) u96 96),Z1137,Z1137⟩,⟨Z1974,Z7060,Z1974,Z1974⟩,⟨(R Z2909 u128 128),Z7835,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z459,(R (R (R Z4831 u32 32) u78 78) u96 96),Z459,Z459⟩,⟨(R Z1335 u89 89),Z5815,(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨(R Z2210 u47 47),Z7191,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3333⟩,⟨⟨(R u15 Z707 15),(R (R Z5235 u32 32) u96 96),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1521 u32 32),Z6781,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u111 Z2489 111),Z7357,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3577⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3841,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5514 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1851 68),Z6944,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2780 117),Z7646,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4444 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1172,(R (R Z5645 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u111 Z2018 111),Z7085,(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u57 Z3002 57)⟩,⟨⟨Z529,(R Z4872 u78 78),Z529,Z529⟩,⟨(R (R Z1390 u89 89) u123 123),Z6329,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z2258,Z7233,Z2258,Z2258⟩,Z3385⟩,⟨⟨(R u15 Z762 15),Z5266,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1568,(R Z6825 u46 46),Z1568,Z1568⟩,⟨Z2602,(R Z7407 u46 46),Z2602,Z2602⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3883,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1070,Z5583,Z1070,Z1070⟩,⟨(R u117 Z1903 117),Z6980,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2817 53),(R Z7701 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4468 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1212,(R Z5671 u106 106),Z1212,Z1212⟩,⟨Z2059,Z7126,Z2059,Z2059⟩,(R u122 Z3093 122)⟩,⟨⟨(R u4 Z564 4),Z5108,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1441 u96 96),Z6725,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2293,Z7278,Z2293,Z2293⟩,Z3464⟩,⟨⟨Z864,(R (R (R Z5342 u32 32) u96 96) u106 106),Z864,Z864⟩,⟨(R u65 Z1689 65),Z6872,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,Z7447,Z2667,Z2667⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4138 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1113,(R (R Z5602 u32 32) u96 96),Z1113,Z1113⟩,⟨Z1955,Z7022,Z1955,Z1955⟩,⟨Z2857,(R Z7764 u46 46),Z2857,Z2857⟩⟩,⟨⟨(R u68 Z373 68),(R Z4780 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1293,Z5742,Z1293,Z1293⟩,⟨Z2082,(R Z7163 u46 46),Z2082,Z2082⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u109 Z645 109),(R Z5150 u106 106),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R (R Z1495 u89 89) u125 125),Z6751,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R u111 Z2435 111),Z7311,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3531⟩,⟨⟨Z917,(R Z5375 u106 106),Z917,Z917⟩,⟨Z1761,Z6906,Z1761,Z1761⟩,⟨Z2713,(R Z7484 u46 46),Z2713,Z2713⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3726,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z942,Z5414,Z942,Z942⟩,⟨Z1776,Z6911,Z1776,Z1776⟩,⟨Z2718,(R Z7508 u46 46),Z2718,Z2718⟩⟩,⟨⟨(R u68 Z173 68),Z4242,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1121,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1121,Z1121⟩,⟨Z1963,Z7038,Z1963,Z1963⟩,⟨(R u64 Z2879 64),(R Z7799 u46 46),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4810 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1310 u58 58),(R Z5768 u106 106),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2145,Z7177,Z2145,Z2145⟩,(R u64 Z3270 64)⟩,⟨⟨Z657,Z5189,Z657,Z657⟩,⟨Z1500,Z6766,Z1500,Z1500⟩,⟨(R u111 (R Z2452 u79 79) 111),Z7333,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z984 4),Z5478,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),Z6932,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7580,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨Z237,(R (R Z4424 u32 32) u96 96),Z237,Z237⟩,⟨Z1156,(R (R Z5634 u32 32) u96 96),Z1156,Z1156⟩,⟨(R Z2001 u47 47),Z7068,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u57 Z2927 57)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4836 u32 32) u78 78) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1349,Z5862,Z1349,Z1349⟩,⟨(R u111 Z2222 111),Z7196,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3352⟩,⟨⟨(R u15 Z716 15),(R (R Z5243 u32 32) u96 96),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6788,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2506 u128 128),Z7365,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3868,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5519 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1860 68),(R Z6955 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2785 117),(R Z7656 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z4455 u32 32) u96 96),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1178,(R (R Z5650 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2030,Z7098,Z2030,Z2030⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z544 u79 79),(R Z4901 u78 78),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1398,Z6581,Z1398,Z1398⟩,⟨Z2268,Z7243,Z2268,Z2268⟩,Z3418⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5309,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u15 Z1573 15),Z6839,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2635,Z7424,Z2635,Z2635⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z3923 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1090,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1090,Z1090⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6988 u46 46),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2822 53),Z7736,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4556 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1231,Z5694,Z1231,Z1231⟩,⟨Z2068,Z7135,Z2068,Z2068⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z581 68),(R (R Z5121 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1446 u96 96),Z6736,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z7294,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3488⟩,⟨⟨Z887,(R (R Z5348 u32 32) u96 96),Z887,Z887⟩,⟨Z1713,Z6886,Z1713,Z1713⟩,⟨Z2691,Z7454,Z2691,Z2691⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3732,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z961,Z5428,Z961,Z961⟩,⟨Z1789,Z6917,Z1789,Z1789⟩,⟨(R u53 Z2725 53),Z7517,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4290,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1125,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1125,Z1125⟩,⟨Z1967,(R Z7049 u46 46),Z1967,Z1967⟩,⟨Z2897,(R Z7808 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z415 65),(R Z4823 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1326,(R Z5782 u106 106),Z1326,Z1326⟩,⟨(R (R Z2161 u46 46) u58 58),Z7181,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u64 Z3278 64)⟩,⟨⟨Z664,Z5204,Z664,Z664⟩,⟨Z1508,Z6770,Z1508,Z1508⟩,⟨(R u64 Z2473 64),(R Z7339 u46 46),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z5501,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1831 4),Z6936,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2756 53),Z7600,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z249,(R (R (R Z4430 u32 32) u96 96) u106 106),Z249,Z249⟩,⟨Z1161,(R (R Z5638 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2007,Z7072,Z2007,Z2007⟩,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z493,(R (R Z4849 u78 78) u106 106),Z493,Z493⟩,⟨Z1364,Z6081,Z1364,Z1364⟩,⟨Z2242,Z7205,Z2242,Z2242⟩,Z3359⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z5247,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R Z1551 u78 78),Z6796,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2576,Z7383,Z2576,Z2576⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3876,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),Z5555,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1865,(R Z6967 u46 46),Z1865,Z1865⟩,⟨(R u117 Z2789 117),(R Z7678 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z310,(R (R Z4459 u32 32) u96 96),Z310,Z310⟩,⟨Z1182,Z5660,Z1182,Z1182⟩,⟨Z2044,Z7113,Z2044,Z2044⟩,(R u64 Z3058 64)⟩,⟨⟨(R u4 Z551 4),Z5074,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1420 u32 32),Z6713,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2278,(R Z7253 u46 46),Z2278,Z2278⟩,Z3427⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5314 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1597,Z6848,Z1597,Z1597⟩,⟨Z2649,Z7432,Z2649,Z2649⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1100,(R (R Z5593 u32 32) u96 96),Z1100,Z1100⟩,⟨Z1943,Z7004,Z1943,Z1943⟩,⟨(R u117 Z2836 117),(R Z7744 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4610,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1239 57),Z5704,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2073,(R Z7141 u46 46),Z2073,Z2073⟩,(R u122 Z3203 122)⟩,⟨⟨(R u68 Z589 68),(R (R Z5126 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1471,Z6740,Z1471,Z1471⟩,⟨Z2388,Z7298,Z2388,Z2388⟩,Z3495⟩,⟨⟨Z901,Z5356,Z901,Z901⟩,⟨Z1726,Z6892,Z1726,Z1726⟩,⟨Z2697,Z7459,Z2697,Z2697⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z968,(R (R Z5434 u32 32) u96 96),Z968,Z968⟩,⟨Z1803,Z6922,Z1803,Z1803⟩,⟨(R u53 Z2735 53),Z7525,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4318 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1129,(R (R Z5619 u32 32) u96 96),Z1129,Z1129⟩,⟨Z1971,Z7057,Z1971,Z1971⟩,⟨(R Z2906 u128 128),(R Z7823 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z440,(R (R (R Z4827 u32 32) u78 78) u96 96),Z440,Z440⟩,⟨(R u122 Z1330 122),Z5806,(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2198,Z7186,Z2198,Z2198⟩,Z3319⟩,⟨⟨(R Z677 u46 46),Z5224,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1518,Z6777,Z1518,Z1518⟩,⟨(R u111 Z2484 111),(R Z7349 u46 46),(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3570⟩⟩,⟨⟨⟨Z35,Z3837,Z35,Z35⟩,⟨(R u68 Z1006 68),(R (R Z5510 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1837 4),Z6940,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2761 53),Z7643,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z264,(R (R Z4436 u32 32) u96 96),Z264,Z264⟩,⟨Z1166,(R (R Z5642 u32 32) u96 96),Z1166,Z1166⟩,⟨(R u111 Z2012 111),Z7077,(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z517,(R (R Z4859 u78 78) u106 106),Z517,Z517⟩,⟨Z1375,Z6211,Z1375,Z1375⟩,⟨Z2249,Z7228,Z2249,Z2249⟩,Z3376⟩,⟨⟨Z758,Z5261,Z758,Z758⟩,⟨(R u15 Z1565 15),(R Z6814 u46 46),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2598,(R Z7393 u46 46),Z2598,Z2598⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3880,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),Z5568,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1881 53),Z6976,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2808 53),Z7691,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4463 u32 32) u96 96),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1207 u32 32),(R Z5668 u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2055,Z7119,Z2055,Z2055⟩,Z3072⟩,⟨⟨(R u4 Z560 4),Z5086,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1430,Z6719,Z1430,Z1430⟩,⟨(R Z2290 u106 106),Z7263,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3460⟩,⟨⟨(R u65 Z843 65),Z5338,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6865 u46 46),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R (R Z2663 u113 113) u123 123),(R Z7440 u46 46),(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4026 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1105,(R (R Z5597 u32 32) u96 96),Z1105,Z1105⟩,⟨(R Z1950 u46 46),(R Z7012 u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2846 117),(R Z7755 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1254 57),(R Z5716 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2079,Z7158,Z2079,Z2079⟩,(R u64 Z3216 64)⟩,⟨⟨Z599,Z5144,Z599,Z599⟩,⟨Z1476,Z6746,Z1476,Z1476⟩,⟨(R u111 (R u109 Z2430 109) 111),Z7302,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,Z3506⟩,⟨⟨Z914,Z5369,Z914,Z914⟩,⟨Z1736,Z6902,Z1736,Z1736⟩,⟨Z2703,(R Z7475 u46 46),Z2703,Z2703⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R (R Z5441 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,Z6926,Z1815,Z1815⟩,⟨(R u117 Z2741 117),Z7568,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4372 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1146,(R (R Z5623 u32 32) u96 96),Z1146,Z1146⟩,⟨Z1975,Z7062,Z1975,Z1975⟩,⟨(R Z2910 u128 128),(R Z7838 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z461,(R (R (R Z4832 u32 32) u78 78) u96 96),Z461,Z461⟩,⟨Z1341,Z5855,Z1341,Z1341⟩,⟨(R Z2212 u47 47),Z7192,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3337⟩,⟨⟨(R u15 Z708 15),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1531,Z6782,Z1531,Z1531⟩,⟨Z2491,(R Z7358 u46 46),Z2491,Z2491⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3854,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5515 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),Z6946,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2781 117),Z7647,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z277,(R (R Z4446 u32 32) u96 96),Z277,Z277⟩,⟨Z1173,(R (R Z5646 u32 32) u96 96),Z1173,Z1173⟩,⟨(R u111 Z2020 111),Z7086,(R u111 Z2020 111),(R u111 Z2020 111)⟩,(R u57 Z3003 57)⟩,⟨⟨Z535,(R Z4873 u78 78),Z535,Z535⟩,⟨(R (R Z1391 u89 89) u123 123),Z6453,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨Z2259,(R Z7234 u46 46),Z2259,Z2259⟩,Z3412⟩,⟨⟨(R u15 Z765 15),(R Z5270 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u15 Z1569 15),Z6827,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2609 u113 113),Z7411,(R Z2609 u113 113),(R Z2609 u113 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3884,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1076,Z5584,Z1076,Z1076⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6982,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2818 53),(R Z7708 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4487,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1221,Z5677,Z1221,Z1221⟩,⟨Z2064,Z7128,Z2064,Z2064⟩,(R u122 Z3094 122)⟩,⟨⟨(R u4 Z566 4),Z5113,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1442 u96 96),(R Z6727 u46 46),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R Z2294 u106 106),(R Z7279 u46 46),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3465⟩,⟨⟨Z869,(R (R Z5343 u32 32) u96 96),Z869,Z869⟩,⟨(R u65 Z1692 65),(R Z6874 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,Z7448,Z2668,Z2668⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4166,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1116,(R (R Z5604 u32 32) u96 96),Z1116,Z1116⟩,⟨Z1957,(R Z7023 u46 46),Z1957,Z1957⟩,⟨Z2859,(R Z7772 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1299,Z5750,Z1299,Z1299⟩,⟨(R u57 Z2086 57),(R Z7168 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 Z3265 64)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5154 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R Z1496 u89 89) u125 125),Z6754,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u111 (R u109 Z2438 109) 111),(R Z7316 u46 46),(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,Z3536⟩,⟨⟨Z935,Z5384,Z935,Z935⟩,⟨(R Z1762 u106 106),Z6907,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2714,Z7490,Z2714,Z2714⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3727,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z952,Z5417,Z952,Z952⟩,⟨Z1782,Z6912,Z1782,Z1782⟩,⟨(R u53 Z2721 53),Z7510,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4261 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1122,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1122,Z1122⟩,⟨Z1964,Z7042,Z1964,Z1964⟩,⟨Z2891,Z7803,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z392 1),(R Z4811 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1311 u58 58),(R Z5770 u106 106),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2151,Z7178,Z2151,Z2151⟩,(R u64 Z3272 64)⟩,⟨⟨Z658,Z5190,Z658,Z658⟩,⟨Z1505,Z6767,Z1505,Z1505⟩,⟨Z2454,Z7334,Z2454,Z2454⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),Z5479,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1825 4),Z6933,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2753,(R Z7584 u46 46),Z2753,Z2753⟩⟩,⟨⟨Z242,(R (R Z4425 u32 32) u96 96),Z242,Z242⟩,⟨Z1157,(R (R Z5635 u32 32) u96 96),Z1157,Z1157⟩,⟨(R Z2002 u47 47),Z7069,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4837 u32 32) u78 78) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1351,Z5864,Z1351,Z1351⟩,⟨Z2224,Z7197,Z2224,Z2224⟩,Z3353⟩,⟨⟨(R u15 Z717 15),(R (R Z5244 u32 32) u96 96),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1548 u96 96),(R Z6789 u46 46),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7366 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3873,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5520 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1862 68),Z6957,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2786 117),Z7658,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z4456 u32 32) u96 96),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1179,(R (R Z5651 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2032,(R Z7103 u46 46),Z2032,Z2032⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z545 u79 79),(R Z4902 u78 78),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1415 u32 32),(R Z6585 u46 46),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2274,(R Z7244 u46 46),Z2274,Z2274⟩,Z3420⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z5310,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1590,Z6843,Z1590,Z1590⟩,⟨Z2639,Z7425,Z2639,Z2639⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3978 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1093,(R (R Z5589 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6992,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2833 117),(R Z7737 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4562 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1232 u96 96),Z5697,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2070,Z7137,Z2070,Z2070⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z583 68),(R (R Z5123 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1447,Z6737,Z1447,Z1447⟩,⟨(R u109 Z2376 109),Z7295,(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3489⟩,⟨⟨Z888,(R (R Z5349 u32 32) u96 96),Z888,Z888⟩,⟨Z1715,Z6888,Z1715,Z1715⟩,⟨Z2692,Z7455,Z2692,Z2692⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z964,Z5429,Z964,Z964⟩,⟨Z1790,Z6919,Z1790,Z1790⟩,⟨(R u53 Z2726 53),(R Z7518 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4298,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1126,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1126,Z1126⟩,⟨Z1968,Z7053,Z1968,Z1968⟩,⟨Z2898,Z7810,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z418 65),(R Z4824 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u122 Z1327 122),(R Z5785 u106 106),(R u122 Z1327 122),(R u122 Z1327 122)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7182,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u64 Z3281 64)⟩,⟨⟨Z666,(R (R Z5209 u32 32) u96 96),Z666,Z666⟩,⟨Z1509,Z6773,Z1509,Z1509⟩,⟨(R u64 Z2474 64),Z7341,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z5507,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),Z6937,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2758 53),(R Z7601 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z250,(R (R (R Z4432 u32 32) u96 96) u106 106),Z250,Z250⟩,⟨Z1163,(R (R Z5639 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u111 Z2008 111),Z7073,(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u15 Z500 15),(R Z4852 u78 78),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1367,Z6133,Z1367,Z1367⟩,⟨Z2243,(R Z7211 u46 46),Z2243,Z2243⟩,Z3372⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z5254,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6797,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2581 u58 58),(R Z7384 u46 46),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3877,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),Z5556,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,Z6971,Z1871,Z1871⟩,⟨Z2805,(R Z7683 u46 46),Z2805,Z2805⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4460 u32 32) u96 96),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1186,Z5661,Z1186,Z1186⟩,⟨Z2050,(R Z7114 u46 46),Z2050,Z2050⟩,(R u64 Z3069 64)⟩,⟨⟨(R u4 Z554 4),(R (R Z5075 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1423,Z6715,Z1423,Z1423⟩,⟨Z2285,Z7259,Z2285,Z2285⟩,Z3430⟩,⟨⟨(R u1 Z814 1),Z5322,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z6852 u46 46),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R Z2660 u113 113) u123 123),Z7434,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,Z3672⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1101,(R (R Z5594 u32 32) u96 96),Z1101,Z1101⟩,⟨(R Z1945 u46 46),(R Z7005 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2843 117),Z7746,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4662,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),Z5705,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2076,Z7143,Z2076,Z2076⟩,Z3204⟩,⟨⟨(R u68 Z590 68),Z5131,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1472,Z6742,Z1472,Z1472⟩,⟨(R (R Z2400 u78 78) u106 106),Z7299,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3498⟩,⟨⟨Z908,Z5359,Z908,Z908⟩,⟨Z1729,Z6895,Z1729,Z1729⟩,⟨Z2698,(R Z7464 u46 46),Z2698,Z2698⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R (R Z5436 u32 32) u96 96),Z969,Z969⟩,⟨Z1808,Z6923,Z1808,Z1808⟩,⟨(R u53 Z2736 53),(R Z7527 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4320 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1134,(R (R Z5620 u32 32) u96 96),Z1134,Z1134⟩,⟨Z1972,Z7058,Z1972,Z1972⟩,⟨(R Z2907 u128 128),(R Z7828 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z446,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z446,Z446⟩,⟨Z1331,Z5809,Z1331,Z1331⟩,⟨Z2204,Z7189,Z2204,Z2204⟩,Z3325⟩,⟨⟨(R Z678 u46 46),Z5231,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1519,Z6779,Z1519,Z1519⟩,⟨(R u111 Z2485 111),Z7353,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3572⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3839,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),Z6941,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2762 53),Z7644,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z270,(R (R Z4442 u32 32) u96 96),Z270,Z270⟩,⟨Z1167,(R (R Z5643 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2013,(R Z7078 u46 46),Z2013,Z2013⟩,(R u57 Z3000 57)⟩,⟨⟨Z522,(R (R Z4863 u78 78) u106 106),Z522,Z522⟩,⟨Z1384,Z6213,Z1384,Z1384⟩,⟨Z2254,Z7229,Z2254,Z2254⟩,Z3378⟩,⟨⟨(R u15 Z759 15),Z5262,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1566,Z6819,Z1566,Z1566⟩,⟨(R u122 Z2600 122),Z7401,(R u122 Z2600 122),(R u122 Z2600 122)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3881,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1067 117),Z5570,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1887 53),Z6977,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2809 53),(R Z7693 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4464 u32 32) u96 96),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1208 u32 32),(R Z5669 u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2056,Z7123,Z2056,Z2056⟩,(R Z3076 u58 58)⟩,⟨⟨(R u4 Z561 4),Z5095,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1435,Z6720,Z1435,Z1435⟩,⟨(R Z2291 u106 106),(R Z7268 u46 46),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3462⟩,⟨⟨(R u65 Z849 65),(R (R Z5340 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1605 u79 79),Z6869,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R (R Z2665 u113 113) u123 123),Z7444,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,Z3680⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4038 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1108,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1108,Z1108⟩,⟨Z1952,Z7017,Z1952,Z1952⟩,⟨(R u117 Z2847 117),Z7757,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4761 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1288,Z5721,Z1288,Z1288⟩,⟨Z2080,(R Z7159 u46 46),Z2080,Z2080⟩,(R Z3237 u47 47)⟩,⟨⟨(R u15 Z602 15),Z5147,(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1481,Z6748,Z1481,Z1481⟩,⟨(R u111 Z2432 111),(R Z7303 u46 46),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3527⟩,⟨⟨Z915,Z5372,Z915,Z915⟩,⟨Z1738,Z6904,Z1738,Z1738⟩,⟨Z2709,Z7477,Z2709,Z2709⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),(R (R Z5442 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1816,Z6927,Z1816,Z1816⟩,⟨(R u117 Z2744 117),(R Z7574 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4384 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1151,(R (R Z5624 u32 32) u96 96),Z1151,Z1151⟩,⟨Z1976,Z7063,Z1976,Z1976⟩,⟨(R Z2911 u128 128),(R Z7844 u46 46),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z462,(R (R (R Z4833 u32 32) u78 78) u96 96),Z462,Z462⟩,⟨Z1344,Z5856,Z1344,Z1344⟩,⟨(R Z2214 u47 47),Z7193,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3339⟩,⟨⟨(R u15 Z710 15),(R (R Z5238 u32 32) u96 96),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1533,Z6783,Z1533,Z1533⟩,⟨Z2493,Z7360,Z2493,Z2493⟩,Z3582⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3861,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5516 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),Z6949,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2782 117),(R Z7648 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4450 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1175,(R (R Z5647 u32 32) u96 96),Z1175,Z1175⟩,⟨(R u111 Z2021 111),Z7090,(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z540 u79 79),(R Z4875 u78 78),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1392 u123 123),Z6455,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2264,Z7236,Z2264,Z2264⟩,Z3413⟩,⟨⟨(R u15 Z767 15),(R Z5276 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u15 Z1570 15),Z6829,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2613,Z7412,Z2613,Z2613⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3885,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1082,Z5585,Z1082,Z1082⟩,⟨(R u117 Z1909 117),Z6983,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2819 53),(R Z7719 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4498,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1224,Z5678,Z1224,Z1224⟩,⟨Z2065,Z7131,Z2065,Z2065⟩,Z3098⟩,⟨⟨(R u68 Z574 68),(R (R Z5115 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1443 u96 96),Z6732,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z7281,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,Z3467⟩,⟨⟨Z873,(R (R Z5345 u32 32) u96 96),Z873,Z873⟩,⟨(R u65 Z1698 65),(R Z6879 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2671,(R Z7449 u46 46),Z2671,Z2671⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4178,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1117,(R (R Z5605 u32 32) u96 96),Z1117,Z1117⟩,⟨Z1959,(R Z7027 u46 46),Z1959,Z1959⟩,⟨(R u64 Z2876 64),(R Z7778 u46 46),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4792 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1300,Z5751,Z1300,Z1300⟩,⟨(R u57 Z2091 57),Z7173,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u64 Z3266 64)⟩,⟨⟨Z653,Z5162,Z653,Z653⟩,⟨(R Z1497 u125 125),Z6755,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u111 (R u109 Z2439 109) 111),Z7321,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,Z3539⟩,⟨⟨Z938,Z5387,Z938,Z938⟩,⟨(R Z1763 u106 106),Z6908,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2715,Z7491,Z2715,Z2715⟩,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29633 ok29633)
