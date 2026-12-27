import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s40135 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178809) (lf 846759199223808022) (lf 90117)) (node (lf 1026919682631049378) (lf 12482723868) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 69823216607263) (lf 138550545711156) (lf 69823216607263) (lf 69823216607263)) (node (lf 132506789404841) (lf 1130491477466808342) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7453250302387237781643) (lf 3375461) (lf 792721501253402656) (lf 7453250302387237781643)) (node (lf 59927477723173) (lf 1144046255204073500) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893198019) (lf 12482986042) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 1022418282294476848) (lf 8523735143) (lf 8523735143))) (node (node (lf 1482899) (lf 139646432673799) (lf 104465953177656) (lf 1482899)) (node (lf 62125695688721) (lf 8855401012569777553438) (lf 62125695688721) (lf 62125695688721)) (node (lf 132506252353741) (lf 14362034262) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523817079) (lf 6789077436038792790028) (lf 8523817079) (lf 8523817079))) (node (node (lf 17044242358287) (lf 1008919575289135182) (lf 17044242358287) (lf 17044242358287)) (node (lf 11511308765289750265880) (lf 9372080991117006307372) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 193520556769360) (lf 8486529212276024311894) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178761) (lf 7010456380421731205134) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3178821) (lf 7010483408616565243930) (lf 1597579)) (node (lf 1035923583015338118) (lf 16107044892) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 55530505150531) (lf 9372062981116543303732) (lf 55530505150531) (lf 55530505150531)) (node (lf 909411) (lf 1022408385213284378) (lf 909411) (lf 909411))) (node (node (lf 43433863667727) (lf 3539307) (lf 114359947362336) (lf 43433863667727)) (node (lf 130304812916909) (lf 7895990176750040891422) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027432077) (lf 8265069188806141919290) (lf 14027432077) (lf 14027432077)) (node (lf 9372026984762097385646) (lf 12348842040) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2214797335) (lf 11543830572) (lf 8560226102284798001212) (lf 2214797335)) (node (lf 1080961229026328720) (lf 9298185920734395400222) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 65426915254343) (lf 126458870415456) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144050661371723990) (lf 6936714439023520940044) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 105014032031887) (lf 1135043454599921784) (lf 105014032031887) (lf 105014032031887)) (node (lf 94905178124558541550600218) (lf 112161863598126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 8855464099248444571744) (lf 1876069) (lf 1876069)) (node (lf 3211543) (lf 91268994875406) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3359055) (lf 96767358402586) (lf 1630343)) (node (lf 11879653541) (lf 1035941170838618140) (lf 11879653541) (lf 11879653541)) (node (lf 127008023044291) (lf 16643981366) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859787) (lf 1022420480244023328) (lf 1859787) (lf 1859787))) (node (node (lf 1187857) (lf 3449251) (lf 96768163708966) (lf 1187857)) (node (lf 34637904994319) (lf 1134993975837900830) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448463) (lf 1116994970223067194) (lf 14027448463) (lf 14027448463)) (node (lf 132506789224625) (lf 15235268670) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 50029725442067) (lf 963872583899070522) (lf 127550328864836) (lf 50029725442067)) (node (lf 11363464596172608782372) (lf 1116987273641377836) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 12691792317210438467608) (lf 139654083887216) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1007707) (lf 7010591487311040937996) (lf 1007707) (lf 1007707))) (node (node (lf 1008894837821472912) (lf 1144001175226662940) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 9224218816401005428890) (lf 9371873826633658515502) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 131407277777095) (lf 1022413881831981068) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195173) (lf 127552879132686) (lf 3195173) (lf 3195173)))) (node (node (node (lf 900812294652559494) (lf 3227993) (lf 114359544709146) (lf 900812294652559494)) (node (lf 11611234467) (lf 138546787336220) (lf 11611234467) (lf 11611234467)) (node (lf 7047094345) (lf 126450683035702) (lf 7047094345) (lf 7047094345)) (node (lf 7315497005) (lf 1022425978070679588) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456909) (lf 3506559) (lf 855780690787549232) (lf 11879456909)) (node (lf 105015105904807) (lf 131951999451166) (lf 105015105904807) (lf 105015105904807)) (node (lf 62128917192781) (lf 123158993305676) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 13959651408) (lf 811059) (lf 811059))) (node (node (lf 837756402512576650) (lf 15033171975) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638441930775) (lf 136350985551916) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101255839) (lf 963883575995449422) (lf 15101255839) (lf 15101255839)) (node (lf 1720444884832141374) (lf 9395961868) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 55528357437477) (lf 1116988373152940060) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100905971885) (lf 837768490630168628) (lf 139100905971885) (lf 139100905971885)) (node (lf 66528037642343) (lf 1022405085873045518) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440943) (lf 7674566193072293806102) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 155659) (lf 3309881) (lf 10066886678) (lf 155659)) (node (lf 30239724199971) (lf 1008908577555300380) (lf 30239724199971) (lf 30239724199971)) (node (lf 140200551866543) (lf 8412634130898297126964) (lf 140200551866543) (lf 140200551866543)) (node (lf 136904835899593) (lf 828744801452490774) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81000833945388945089052676) (lf 3506533) (lf 101165807632416) (lf 81000833945388945089052676)) (node (lf 90673421238057828838834188) (lf 6641602572536254922782) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921925) (lf 131953878499386) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735087) (lf 124806381633584) (lf 8523735087) (lf 8523735087))) (node (node (lf 47832447049751) (lf 10603446277) (lf 12348751928) (lf 47832447049751)) (node (lf 11216124826914795094032) (lf 1008893184392773662) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8855446076609906966728) (lf 131955757547606) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8523800679) (lf 6493947545257412608012) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551816850933027127318) (lf 1144027564110495822) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 101716906541208) (lf 8412526041208705155118) (lf 101716906541208) (lf 101716906541208)) (node (lf 1843409) (lf 9372026971011221946454) (lf 1843409) (lf 1843409)) (node (lf 3293449) (lf 693632413846421518) (lf 3293449) (lf 3293449)))) (node (node (node (lf 873787397950750854) (lf 3293509) (lf 720660608680460314) (lf 873787397950750854)) (node (lf 3825541159) (lf 927853678659469340) (lf 3825541159) (lf 3825541159)) (node (lf 11953940559313576148996) (lf 1008908577555300406) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811051) (lf 1130506870898262042) (lf 811051) (lf 811051))) (node (node (lf 96216999387275) (lf 3441009) (lf 91270471270436) (lf 96216999387275)) (node (lf 130303739076749) (lf 9150368773764572102686) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 9298086856935755857978) (lf 1695823) (lf 1695823)) (node (lf 62129722695761) (lf 124807186776124) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5972959257) (lf 11678048302) (lf 12751241278) (lf 5972959257)) (node (lf 3691421747) (lf 9372062969021915398174) (lf 3691421747) (lf 3691421747)) (node (lf 103367511405016791359471638) (lf 139653010145376) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13872496543863466164312) (lf 7010510422517748121612) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12819095703) (lf 837756396002066460) (lf 12819095703) (lf 12819095703)) (node (lf 105016045559979) (lf 123156980039726) (lf 105016045559979) (lf 105016045559979)) (node (lf 107598678076773038304280612) (lf 9150666049822886068324) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326231) (lf 96766553096206) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598033) (lf 3490127) (lf 7674674281662374150170) (lf 598033)) (node (lf 15637815465) (lf 1144027563506122780) (lf 15637815465) (lf 15637815465)) (node (lf 8486466154191170060422) (lf 1144026463994478646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 124805307727904) (lf 1663147) (lf 1663147))) (node (node (lf 5435957263) (lf 3375485) (lf 103365233573926) (lf 5435957263)) (node (lf 91277957943850287122169870) (lf 837756398149779486) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040714439) (lf 9298167921729048674362) (lf 16040714439) (lf 16040714439)) (node (lf 1085498367919390896) (lf 127558583386180) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 50031738740763) (lf 1135009369739460666) (lf 13288276038) (lf 50031738740763)) (node (lf 103916265447603) (lf 7896044227642150830124) (lf 103916265447603) (lf 103916265447603)) (node (lf 1558312547387064394) (lf 7896134317226884448332) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2056379) (lf 101164465455116) (lf 2056379) (lf 2056379))) (node (node (lf 123156108083344) (lf 918828887084204060) (lf 123156108083344) (lf 123156108083344)) (node (lf 33539064504349) (lf 1116988373153300526) (lf 33539064504349) (lf 33539064504349)) (node (lf 128108608413863) (lf 1130506869958737932) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326245) (lf 6936669408524805292054) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1812062219) (lf 3359067) (lf 6493992592248802672672) (lf 1812062219)) (node (lf 12550791339) (lf 1080987063388209180) (lf 12550791339) (lf 12550791339)) (node (lf 15638077641) (lf 1080987063388209206) (lf 15638077641) (lf 15638077641)) (node (lf 16175177901) (lf 1044959919126413348) (lf 16175177901) (lf 16175177901))) (node (node (lf 14027202705) (lf 229381) (lf 11811717168) (lf 14027202705)) (node (lf 131404458746023) (lf 7600977379558972555294) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192721) (lf 136353133035596) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023651) (lf 2056280) (lf 2023651) (lf 2023651))) (node (node (lf 33537319477261) (lf 15436144742) (lf 33537319477261) (lf 33537319477261)) (node (lf 93696104730989123407855654) (lf 9371864818334892130348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 17114521807) (lf 1117005965339344974) (lf 17114521807) (lf 17114521807)) (node (lf 17114783935) (lf 6124994650483552600078) (lf 17114783935) (lf 17114783935))) (node (node (lf 88255274378863047984037892) (lf 1080962874132037660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1135011022429913260) (lf 7600896326860307644468) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 62129454227529) (lf 1022413881966198798) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178801) (lf 6936723451720333836310) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548883) (lf 3473723) (lf 936831191771381782) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1144016568389681180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139650796044462) (lf 8855401024664405458996) (lf 139650796044462) (lf 139650796044462)) (node (lf 9150666052579048063144) (lf 1022425977131155478) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 112711552868493) (lf 3457383) (lf 103364830920736) (lf 112711552868493)) (node (lf 97318390292621) (lf 7895981169550786134046) (lf 97318390292621) (lf 97318390292621)) (node (lf 12248998395249496195084) (lf 7600977394952135344186) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175194319) (lf 16845766704) (lf 16175194319) (lf 16175194319))) (node (node (lf 84023517546408279848181766) (lf 963857190736281630) (lf 7674701321951836094524) (lf 84023517546408279848181766)) (node (lf 132503030849709) (lf 1144001175227154462) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906933904) (lf 15033172058) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7986798647) (lf 693631314334793740) (lf 7986798647) (lf 7986798647))) (node (node (lf 105014166282395) (lf 131950455947354) (lf 105014166282395) (lf 105014166282395)) (node (lf 136351858360472) (lf 1116988373153005614) (lf 136351858360472) (lf 136351858360472)) (node (lf 827491) (lf 1080987063388209242) (lf 827491) (lf 827491)) (node (lf 3244301) (lf 7010483402019495477262) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3260743) (lf 747682206444732442) (lf 1105927)) (node (lf 7046766629) (lf 1026932871938015260) (lf 7046766629) (lf 7046766629)) (node (lf 56630151012419) (lf 13690830902) (lf 56630151012419) (lf 56630151012419)) (node (lf 1941731) (lf 1022431474957811738) (lf 1941731) (lf 1941731))) (node (node (lf 113810124955787) (lf 3359091) (lf 7010609514903689986084) (lf 113810124955787)) (node (lf 8707655931444491223180) (lf 810734800385507358) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920481182758518798) (lf 8412679170193105797178) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 111225344864161882050265136) (lf 1130517868296405052) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12416393367) (lf 102263641554998) (lf 12751405118) (lf 12416393367)) (node (lf 12148170915) (lf 7895990184446622285868) (lf 12148170915) (lf 12148170915)) (node (lf 16577650839) (lf 138553766936676) (lf 16577650839) (lf 16577650839)) (node (lf 136905775456441) (lf 6789194529629104635916) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 53328528793629) (lf 963857187447488540) (lf 53328528793629) (lf 53328528793629)) (node (lf 103916399583387) (lf 136351119769646) (lf 103916399583387) (lf 103916399583387)) (node (lf 1062977070778040484) (lf 9372081032898448162936) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3490077) (lf 7010609502809062080526) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1384583) (lf 3260753) (lf 7674692296060883664922) (lf 1384583)) (node (lf 3020251171) (lf 1080981565829988380) (lf 3020251171) (lf 3020251171)) (node (lf 4899528773) (lf 1144027563506122806) (lf 4899528773) (lf 4899528773)) (node (lf 8389533805) (lf 1044959918857977888) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288604689) (lf 3473789) (lf 114360350015526) (lf 3288604689)) (node (lf 105015240155307) (lf 9297996769550045495326) (lf 105015240155307) (lf 105015240155307)) (node (lf 1712209) (lf 9371972912422530613306) (lf 1712209) (lf 1712209)) (node (lf 958563) (lf 124807858028614) (lf 958563) (lf 958563))) (node (node (lf 85232590831888008332066826) (lf 13825531982) (lf 127557308317776) (lf 85232590831888008332066826)) (node (lf 12148170917) (lf 112161729380396) (lf 12148170917) (lf 12148170917)) (node (lf 12765696388194831515674) (lf 8855401037858544992332) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756220) (lf 103363488743436) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 11476967587) (lf 1008900880973791260) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860061) (lf 8855446057362144362542) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076870068535266394278) (lf 124803965714444) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260711) (lf 7674539171474529533974) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10403029131) (lf 3490139) (lf 90170691190816) (lf 10403029131)) (node (lf 6862972516324592599178) (lf 1117018059967332380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5167996995) (lf 1135033558256894006) (lf 5167996995) (lf 5167996995)) (node (lf 16980484301) (lf 1022420480646676518) (lf 16980484301) (lf 16980484301))) (node (node (lf 1237139) (lf 112159246352412) (lf 114361021104176) (lf 1237139)) (node (lf 8781505959783715651750) (lf 9150503881753393463326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461164236816) (lf 13825163342) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 137455464104114) (lf 5903597691702104670220) (lf 137455464104114) (lf 137455464104114))) (node (node (lf 1279055281669775372) (lf 16643981319) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 1515577) (lf 8855401020266358947884) (lf 1515577) (lf 1515577)) (node (lf 139653010866382) (lf 9371981930616901648462) (lf 139653010866382) (lf 139653010866382)) (node (lf 3195139) (lf 675618013994729486) (lf 3195139) (lf 3195139))) (node (node (lf 99517413499043) (lf 113254932594716) (lf 99517413499043) (lf 99517413499043)) (node (lf 34638576148511) (lf 113261777895476) (lf 34638576148511) (lf 34638576148511)) (node (lf 66528037642281) (lf 1022431474152505358) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375413) (lf 6936768487716607623190) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335431) (lf 3277119) (lf 127553416003606) (lf 1335431)) (node (lf 783718705347707014) (lf 737308) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1597507) (lf 1116991671688183860) (lf 1597507) (lf 1597507)) (node (lf 9150666052578913616040) (lf 15234940950) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 112161729912970) (lf 3359083) (lf 87966836359200) (lf 112161729912970)) (node (lf 103915728511141) (lf 9150359766565317345310) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027432139) (lf 8855355991966666555450) (lf 14027432139) (lf 14027432139)) (node (lf 16040911023) (lf 124806918340664) (lf 16040911023) (lf 16040911023))) (node (node (lf 963853893275631750) (lf 1116979578067157022) (lf 936852081955340348) (lf 963853893275631750)) (node (lf 132503030833297) (lf 9371954882630858309662) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586579) (lf 16643981402) (lf 6107586579) (lf 6107586579)) (node (lf 16712130775) (lf 6789122472035066576908) (lf 16712130775) (lf 16712130775))) (node (node (lf 105014166282383) (lf 1144037459715145824) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638710399003) (lf 7896044228741662457902) (lf 34638710399003) (lf 34638710399003)) (node (lf 1876195) (lf 1144040757645852762) (lf 1876195) (lf 1876195)) (node (lf 3260687) (lf 720654011610693646) (lf 3260687) (lf 3260687)))) (node (node (node (lf 581639) (lf 3440973) (lf 7010555466210603302938) (lf 581639)) (node (lf 11342766245) (lf 1144026463994478620) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821732469624815622) (lf 15033172022) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958115) (lf 1022407286104293408) (lf 1958115) (lf 1958115))) (node (node (lf 7600770206283894702214) (lf 3252619) (lf 114360215797796) (lf 7600770206283894702214)) (node (lf 1433647) (lf 10603642910) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 9371909862027747311674) (lf 14027448519) (lf 14027448519)) (node (lf 132507191877809) (lf 15235252284) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 139647037456438) (lf 13288128580) (lf 1269787)) (node (lf 837768498751226002) (lf 9371756731943835041836) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526963769431) (lf 138553901154406) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905708339384) (lf 7674638245168773726220) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 87046200935750735069642768) (lf 1035914782559158300) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 102816351084699) (lf 927837186790375470) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731273252903) (lf 1022405085738827788) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211553) (lf 9530015758) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646737) (lf 3424599) (lf 855768597501820954) (lf 1646737)) (node (lf 3959808043) (lf 123151745499164) (lf 3959808043) (lf 3959808043)) (node (lf 5436416069) (lf 1117010363385823286) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 1022413883442593828) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715087) (lf 3383707) (lf 101166881374256) (lf 10805715087)) (node (lf 131403519221927) (lf 10603937822) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192783) (lf 9372080998813587701818) (lf 62128917192783) (lf 62128917192783)) (node (lf 974931) (lf 124808529117264) (lf 974931) (lf 974931))) (node (node (lf 86871821664394) (lf 737285) (lf 86871821664394) (lf 86871821664394)) (node (lf 12685058213) (lf 123156845821996) (lf 12685058213) (lf 12685058213)) (node (lf 2072781) (lf 1144026463994593356) (lf 2072781) (lf 2072781)) (node (lf 139105000063164) (lf 76971720081420) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 12013887651) (lf 1135001672419213340) (lf 12013887651) (lf 12013887651)) (node (lf 68723570745373) (lf 9298194936729743179822) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908841) (lf 1022399588314824718) (lf 1908841) (lf 1908841)) (node (lf 3457325) (lf 6936696430122569564182) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11476787339) (lf 3408225) (lf 91270202834976) (lf 11476787339)) (node (lf 33538393350181) (lf 1117019159478976540) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521091) (lf 1144052852273938486) (lf 6107521091) (lf 6107521091)) (node (lf 7584211047) (lf 1022431475763118118) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013723795) (lf 123154362794012) (lf 846777889579302968) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 8855364983772758523934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178595529) (lf 131955220676686) (lf 132505178595529) (lf 132505178595529)) (node (lf 8389566565) (lf 7674485122781442850828) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636831121435) (lf 17046683653) (lf 34636831121435) (lf 34636831121435)) (node (lf 66524279136281) (lf 9298167914032467279916) (lf 66524279136281) (lf 66524279136281)) (node (lf 1144037465017401502) (lf 1080981565830021206) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 3416479) (lf 5903651735997144842254) (lf 3416479) (lf 3416479))) (node (node (lf 125906229502117) (lf 131948911968284) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216705567) (lf 125356405981236) (lf 69823216705567) (lf 69823216705567)) (node (lf 136904835916005) (lf 16845488142) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408183) (lf 101165136543766) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3211577) (lf 103364159832086) (lf 155653)) (node (lf 1026919682631073957) (lf 927843783054671900) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 11732412989545260630046) (lf 139650057355316) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136905372803301) (lf 1022408384944848918) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155085) (lf 3391845) (lf 96767761055776) (lf 1155085)) (node (lf 90671650296583557193433100) (lf 1135043453861691420) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893197963) (lf 123157785346106) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 1022420481317765168) (lf 7449927759) (lf 7449927759))) (node (node (lf 1482905) (lf 783713205641134110) (lf 12348588088) (lf 1482905)) (node (lf 62125695672361) (lf 9150548917749667250206) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579089) (lf 123159664394326) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147495) (lf 6936651388628737638412) (lf 8121147495) (lf 8121147495))) (node (node (lf 34636696870935) (lf 1080977169327194190) (lf 34636696870935) (lf 34636696870935)) (node (lf 11511308765289616048152) (lf 810743594062610478) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1585320401054597152) (lf 8855473100950141190230) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211529) (lf 693632412504244238) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3195205) (lf 720660607338283034) (lf 1335443)) (node (lf 1384489) (lf 16643981340) (lf 1384489) (lf 1384489)) (node (lf 55530505183301) (lf 9372080995515052818484) (lf 55530505183301) (lf 55530505183301)) (node (lf 909387) (lf 792718203456716826) (lf 909387) (lf 909387))) (node (node (lf 81604190059559036492267526) (lf 3285391) (lf 10738139168) (lf 81604190059559036492267526)) (node (lf 130304007577741) (lf 8264925058224903012382) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 8412643141396086767674) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974385) (lf 15235219512) (lf 1974385) (lf 1974385))) (node (node (lf 3825410071) (lf 1144008872412823596) (lf 114361826410556) (lf 3825410071)) (node (lf 1080961229026295952) (lf 9150620975343705309214) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106488855) (lf 131956428636256) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 738667309266403340) (lf 2039929) (lf 2039929))) (node (node (lf 10671579279) (lf 1144052852877934716) (lf 10671579279) (lf 10671579279)) (node (lf 94905178115550791936065562) (lf 113261375242286) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 64328477483045) (lf 9372081019704308629600) (lf 64328477483045) (lf 64328477483045)) (node (lf 3227927) (lf 6936768483318561112078) (lf 3227927) (lf 3227927)))) (node (node (node (lf 139271) (lf 3408207) (lf 6936804518712649908250) (lf 139271)) (node (lf 12416524453) (lf 1080977167783411740) (lf 12416524453) (lf 12416524453)) (node (lf 127008023109831) (lf 16912449590) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859755) (lf 1130506871300915232) (lf 1859755) (lf 1859755))) (node (node (lf 1140973581) (lf 3473785) (lf 6936804525309719674918) (lf 1140973581)) (node (lf 34637770743823) (lf 102265185058846) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967695) (lf 1135009369000984634) (lf 131405666967695) (lf 131405666967695)) (node (lf 1085498367919587536) (lf 16845881406) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 50029725442059) (lf 1008908580172857402) (lf 720964) (lf 50029725442059)) (node (lf 93091568025198314593337380) (lf 1135001672419295276) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691900403601495359512) (lf 138555109113976) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1007675) (lf 828739301813977100) (lf 1007675) (lf 1007675))) (node (node (lf 123156108132504) (lf 94561624227868) (lf 123156108132504) (lf 123156108132504)) (node (lf 9224227823600260169882) (lf 963865983809404974) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 131407277777063) (lf 828739303894351884) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227941) (lf 5903651740395191353366) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138699) (lf 3277145) (lf 10335485978) (lf 1138699)) (node (lf 12550774955) (lf 139646433181724) (lf 12550774955) (lf 12550774955)) (node (lf 7047159881) (lf 136347495645238) (lf 7047159881) (lf 7047159881)) (node (lf 16175177957) (lf 1022431475628900388) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940557) (lf 3539327) (lf 8560145030894435418160) (lf 14026940557)) (node (lf 96218744414351) (lf 136350046027806) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395921) (lf 125358016593996) (lf 53331750395921) (lf 53331750395921)) (node (lf 679987) (lf 16846028880) (lf 679987) (lf 679987))) (node (node (lf 18143888236557) (lf 15033491552) (lf 18143888236557) (lf 18143888236557)) (node (lf 31339772698647) (lf 138550008840236) (lf 31339772698647) (lf 31339772698647)) (node (lf 17114603727) (lf 8855401038958056620110) (lf 17114603727) (lf 17114603727)) (node (lf 1720444884832075838) (lf 127552744914956) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 55528894308389) (lf 1135002771930857500) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916332548268) (lf 12080037940) (lf 103916332548268) (lf 103916332548268)) (node (lf 62129454243881) (lf 1130491476929937422) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457327) (lf 720658409657204758) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286731) (lf 3359035) (lf 7674737329858134196246) (lf 286731)) (node (lf 56628540137507) (lf 1080966172666970140) (lf 56628540137507) (lf 56628540137507)) (node (lf 140200551866527) (lf 9371864822732938641460) (lf 140200551866527) (lf 140200551866527)) (node (lf 136905372803273) (lf 1022418280549646358) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 81000834017446539126980612) (lf 3359079) (lf 7010609512704666730528) (lf 81000834017446539126980612)) (node (lf 90673421238059478307602444) (lf 774706000950558750) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 42336231399437) (lf 136351925076026) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 11811971120) (lf 7449731119) (lf 7449731119))) (node (node (lf 84022336846697872777953286) (lf 10603446279) (lf 127555697705016) (lf 84022336846697872777953286)) (node (lf 11216124826914660876304) (lf 1026907583170691102) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8265082710607389065360) (lf 136353804124246) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523800663) (lf 6789095450437302304780) (lf 8523800663) (lf 8523800663))) (node (node (lf 10551816850933027127310) (lf 1035945571099918422) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 136351858458792) (lf 11677384750) (lf 136351858458792) (lf 136351858458792)) (node (lf 1843361) (lf 9298276023513268551766) (lf 1843361) (lf 1843361)) (node (lf 3326217) (lf 84671925010446) (lf 3326217) (lf 3326217)))) (node (node (node (lf 106501) (lf 3342661) (lf 87971265249306) (lf 106501)) (node (lf 7046766631) (lf 963882476215304220) (lf 7046766631) (lf 7046766631)) (node (lf 11953940561512800755716) (lf 1080966172666970166) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 614443) (lf 1022421579353014298) (lf 614443) (lf 614443))) (node (node (lf 96217938927759) (lf 3457393) (lf 7010555471708161441828) (lf 96217938927759)) (node (lf 130304812884109) (lf 9297942726354516951070) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523106831) (lf 9371873833230728282170) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129454063665) (lf 138001326309436) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5973155865) (lf 963865986829303854) (lf 108864402407486) (lf 5973155865)) (node (lf 3959857203) (lf 9372080983420424912926) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419007622332438) (lf 126459138850916) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872496543863466164280) (lf 747674509863337996) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12819095695) (lf 10603446300) (lf 12819095695) (lf 12819095695)) (node (lf 105016045559963) (lf 125356003328046) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598382910851810972958756) (lf 9372063007504822370404) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3195163) (lf 6936804512115580141582) (lf 3195163) (lf 3195163)))) (node (node (node (lf 79791760605869320014184452) (lf 3178833) (lf 101165404979226) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 117653784674332) (lf 15637881001) (lf 15637881001)) (node (lf 8486466157489772093574) (lf 963883575726948406) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9224444023323630321834) (lf 1022425977802244128) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214731789) (lf 3391869) (lf 104464745218086) (lf 2214731789)) (node (lf 91277957943850287122137102) (lf 8264979101420431556638) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893165199) (lf 9371954898024021098554) (lf 13893165199) (lf 13893165199)) (node (lf 1085498367650955440) (lf 1859652) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 50031738707987) (lf 1144016568994218042) (lf 127556637229126) (lf 50031738707987)) (node (lf 101716973740197) (lf 8264979109117012951084) (lf 101716973740197) (lf 101716973740197)) (node (lf 1558312547387064346) (lf 8855365009061525962828) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2072701) (lf 7010609501709550452748) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 927836086473162780) (lf 1335331) (lf 1335331)) (node (lf 68723570860085) (lf 1135002771931217966) (lf 68723570860085) (lf 68723570860085)) (node (lf 135805726941351) (lf 1022421578413490188) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162407) (lf 7010456384819777716246) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2885804043) (lf 3391835) (lf 6789140497428692369440) (lf 2885804043)) (node (lf 11745452171) (lf 1135030259721961500) (lf 11745452171) (lf 11745452171)) (node (lf 127557309112518) (lf 1135030259721961526) (lf 127557309112518) (lf 127557309112518)) (node (lf 16980484325) (lf 15235055652) (lf 16980484325) (lf 16980484325))) (node (node (lf 7674638256168252850316) (lf 229383) (lf 108863462883376) (lf 7674638256168252850316)) (node (lf 131403384938639) (lf 7896125284738862252062) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553310987325458780586000) (lf 138552156323916) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 15571116136) (lf 2023603) (lf 2023603))) (node (node (lf 1279055281669775386) (lf 16107044869) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 93696104730989123407855638) (lf 7896134299634698403884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430101663) (lf 1144027563506221134) (lf 14430101663) (lf 14430101663)) (node (lf 17114718399) (lf 6789077437138304417806) (lf 17114718399) (lf 17114718399))) (node (node (lf 88255274414891845003001860) (lf 1144013269854748700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 138551150149804) (lf 7896044232040197341236) (lf 138551150149804) (lf 138551150149804)) (node (lf 62129454227497) (lf 1022418280012775438) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211569) (lf 7010510428015306260502) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 8560226081394077073430) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 13690830876) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 139650796044446) (lf 9298122882434240004148) (lf 139650796044446) (lf 139650796044446)) (node (lf 8855486620552901755048) (lf 1022431474689376278) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 94567664820362) (lf 3506535) (lf 7674701306558673305632) (lf 94567664820362)) (node (lf 103915460059301) (lf 774706003366477854) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124497688531386380) (lf 7896125300132025040954) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175194287) (lf 1022420481854636088) (lf 16175194287) (lf 16175194287))) (node (node (lf 118208171532435) (lf 86870479028254) (lf 855787289199493180) (lf 118208171532435)) (node (lf 132503030849705) (lf 8412724190796216795166) (lf 132503030849705) (lf 132503030849705)) (node (lf 8855446076609772716176) (lf 15301640282) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7986667575) (lf 84671790792716) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805829787) (lf 138547525812314) (lf 10805829787) (lf 10805829787)) (node (lf 1116994424494424216) (lf 1135002771930923054) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 843875) (lf 1135030259721961562) (lf 843875) (lf 843875)) (node (lf 3162383) (lf 720654010268516366) (lf 3162383) (lf 3162383)))) (node (node (node (lf 122887) (lf 3342663) (lf 91269800181786) (lf 122887)) (node (lf 3825606697) (lf 1035940071326973980) (lf 3825606697) (lf 3825606697)) (node (lf 56630687948871) (lf 13825065014) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056429) (lf 1044959918455324698) (lf 2056429) (lf 2056429))) (node (node (lf 113811198697611) (lf 3391859) (lf 7674692301558441803812) (lf 113811198697611)) (node (lf 8707709976289488486540) (lf 8412526032412612132894) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920480632667160590) (lf 8855401027962940342330) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13577312605488510795824) (lf 124807186939964) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1319065) (lf 1105974) (lf 127556100358206) (lf 1319065)) (node (lf 12148170899) (lf 98967589650476) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 139653278580836) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712122600) (lf 6936768482219049484300) (lf 16712122600) (lf 16712122600))) (node (node (lf 53328528777241) (lf 86867458637852) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911276715) (lf 138550143057966) (lf 105015911276715) (lf 105015911276715)) (node (lf 127558718603428) (lf 1022395190134030348) (lf 127558718603428) (lf 127558718603428)) (node (lf 3522845) (lf 7674692289463813898254) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1646727) (lf 3342673) (lf 846761398247063578) (lf 1646727)) (node (lf 3959791659) (lf 1117010363385823260) (lf 3959791659) (lf 3959791659)) (node (lf 5436416071) (lf 117653784674358) (lf 5436416071) (lf 5436416071)) (node (lf 7584194637) (lf 15235022880) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436088337) (lf 3506557) (lf 11140792358) (lf 5436088337)) (node (lf 97318524510351) (lf 112160789856286) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412365) (lf 9298239979323086733370) (lf 53331750412365) (lf 53331750412365)) (node (lf 958547) (lf 1044959921408114758) (lf 958547) (lf 958547))) (node (node (lf 102815008776339) (lf 14362001413) (lf 15570108504) (lf 102815008776339)) (node (lf 103916265447589) (lf 113261241024556) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843405) (lf 9298122895628379537484) (lf 1843405) (lf 1843405)) (node (lf 1711436586065690684) (lf 7674701295563557027852) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12013838499) (lf 1035922479140667420) (lf 12013838499) (lf 12013838499)) (node (lf 33538661785629) (lf 9298167915131978907694) (lf 33538661785629) (lf 33538661785629)) (node (lf 8781695141208057757862) (lf 1044959917515800588) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309863) (lf 84672461881366) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11476770955) (lf 3539291) (lf 7010510433512864399392) (lf 11476770955)) (node (lf 1417261) (lf 1135032458745249820) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 1135039055815114806) (lf 6107537483) (lf 6107537483)) (node (lf 16980484269) (lf 1130506871703568422) (lf 16980484269) (lf 16980484269))) (node (node (lf 1269907) (lf 113258757996572) (lf 11811881008) (lf 1269907)) (node (lf 8781442908838841073806) (lf 9298077834343338311710) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858317001) (lf 123159127523406) (lf 114912858317001) (lf 114912858317001)) (node (lf 8389599349) (lf 6493893502061884063756) (lf 8389599349) (lf 8389599349))) (node (node (lf 1302559) (lf 16912449541) (lf 1302559) (lf 1302559)) (node (lf 31339772813353) (lf 9298122878036193493036) (lf 31339772813353) (lf 31339772813353)) (node (lf 123159665295518) (lf 9372026966613175435342) (lf 123159665295518) (lf 123159665295518)) (node (lf 3227907) (lf 7305586271203111387150) (lf 3227907) (lf 3227907))) (node (node (lf 125905692565667) (lf 117653515976732) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823216705591) (lf 117659824472116) (lf 69823216705591) (lf 69823216705591)) (node (lf 108807751456828358694338600) (lf 124804099932174) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424565) (lf 96767089967126) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597575) (lf 3309887) (lf 6493974574551758274586) (lf 1597575)) (node (lf 8486285992611741450374) (lf 15033171996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4765294659) (lf 9371972909123995729972) (lf 4765294659) (lf 4765294659)) (node (lf 909421) (lf 16845553686) (lf 909421) (lf 909421))) (node (node (lf 112161729937549) (lf 3391851) (lf 10737975328) (lf 112161729937549)) (node (lf 97318390243469) (lf 9371720695450234617886) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 9298077849736501100602) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718415) (lf 1022431476971077688) (lf 17114718415) (lf 17114718415))) (node (node (lf 963857191877664902) (lf 1134993976576671774) (lf 103359999148092) (lf 963857191877664902)) (node (lf 797232803100295312) (lf 8486529181489698734110) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 16912449626) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 7674566187574735667212) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805829775) (lf 1144040758250029158) (lf 10805829775) (lf 10805829775)) (node (lf 33539064422427) (lf 8264979110216524578862) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892579) (lf 1144050653250650202) (lf 1892579) (lf 1892579)) (node (lf 3293455) (lf 87970459942926) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1171591) (lf 3457357) (lf 792718201376342042) (lf 1171591)) (node (lf 11879653543) (lf 963883575726948380) (lf 11879653543) (lf 11879653543)) (node (lf 127008023060679) (lf 15301640246) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056431) (lf 1022408385615937568) (lf 2056431) (lf 2056431))) (node (node (lf 7600842263877932630150) (lf 3375481) (lf 11006574628) (lf 7600842263877932630150)) (node (lf 26941189349391) (lf 963857187447685150) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405666967751) (lf 1008908577555562554) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057856721) (lf 16845865020) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 17044376608787) (lf 12482723845) (lf 114355115524164) (lf 17044376608787)) (node (lf 1482805) (lf 837764092583657516) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 139653412798566) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712007864) (lf 792710506137124876) (lf 16712007864) (lf 16712007864))) (node (node (lf 10625756950164884619280) (lf 1080950779503951900) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 9224227824150620029098) (lf 8265069182209072152622) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108203214782563847118798918) (lf 1022407284762116108) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244321) (lf 108861181181966) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1384601) (lf 3473751) (lf 104463939911706) (lf 1384601)) (node (lf 3959775267) (lf 126450683035676) (lf 3959775267) (lf 3959775267)) (node (lf 5973286981) (lf 1135024762163740726) (lf 5973286981) (lf 5973286981)) (node (lf 7315693613) (lf 1022418281489170468) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456911) (lf 3408255) (lf 7010609521500759752752) (lf 11879456911)) (node (lf 105015240155279) (lf 123155906297886) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412305) (lf 113263388508236) (lf 53331750412305) (lf 53331750412305)) (node (lf 974899) (lf 1044959922079203408) (lf 974899) (lf 974899))) (node (node (lf 102265185853586) (lf 737287) (lf 102265185853586) (lf 102265185853586)) (node (lf 846777897163571364) (lf 125355869110316) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16913268940) (lf 9298167931624653324364) (lf 16913268940) (lf 16913268940)) (node (lf 2089087) (lf 1044912086343778316) (lf 2089087) (lf 2089087))) (node (node (lf 8338730055520019054755) (lf 1144008871808172060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103916399665325) (lf 9298276001523035996206) (lf 103916399665325) (lf 103916399665325)) (node (lf 62129454243941) (lf 1130485979371716622) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506477) (lf 7010483406417541988374) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13624270987) (lf 3473761) (lf 6789194540624220913696) (lf 13624270987)) (node (lf 26941055082509) (lf 1135033558256893980) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 112162668904506) (lf 13893214411) (lf 13893214411)) (node (lf 8523751535) (lf 1044959919260631078) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013756563) (lf 125351036682245) (lf 7674692312553558081592) (lf 12013756563)) (node (lf 1450033) (lf 9150512888952648220702) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 136353267253326) (lf 132506252353743) (lf 132506252353743)) (node (lf 8389566517) (lf 78074720927756) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022421519) (lf 17046683655) (lf 18144022421519) (lf 18144022421519)) (node (lf 11511025036863824265240) (lf 8855473077860397006892) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139652339712158) (lf 1117010363385856086) (lf 139652339712158) (lf 139652339712158)) (node (lf 3514795) (lf 6493947546356924235790) (lf 3514795) (lf 3514795))) (node (node (lf 810742502202319010) (lf 136347495350300) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 34638307647519) (lf 126455917625396) (lf 34638307647519) (lf 34638307647519)) (node (lf 128108608659657) (lf 1022401787874983958) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424567) (lf 7010609507207108591638) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90119) (lf 3227961) (lf 7674701301061115166742) (lf 90119)) (node (lf 1368103) (lf 963872580610506780) (lf 1368103) (lf 1368103)) (node (lf 11732696719070832476190) (lf 918833286070501428) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 132506789388489) (lf 1130494776001740822) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42334217805837) (lf 3424613) (lf 7010591498306157215776) (lf 42334217805837)) (node (lf 90673421238059478307651620) (lf 1144050653250650140) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 927853687049044106) (lf 125356808634426) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449927727) (lf 1022421580829409328) (lf 7449927727) (lf 7449927727))) (node (node (lf 12080840850) (lf 86870478733342) (lf 8560226100085774745656) (lf 12080840850)) (node (lf 11215841098488869093392) (lf 9298122870339612098590) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132506252353737) (lf 125358687682646) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121147479) (lf 7010438364923710062604) (lf 8121147479) (lf 8121147479))) (node (node (lf 34636696870927) (lf 1117005966346223694) (lf 34636696870927) (lf 34636696870927)) (node (lf 136901614280873) (lf 98967723868206) (lf 136901614280873) (lf 136901614280873)) (node (lf 193520556769312) (lf 9298194958719975735382) (lf 193520556769312) (lf 193520556769312)) (node (lf 3227913) (lf 7305604285601620901902) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3227973) (lf 7305631313796454940698) (lf 1597587)) (node (lf 2751782949) (lf 16912449564) (lf 2751782949) (lf 2751782949)) (node (lf 11953832472922519257092) (lf 12482723894) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909355) (lf 1022418280818081818) (lf 909355) (lf 909355))) (node (node (lf 81605370651179753903570950) (lf 3375473) (lf 127554087092256) (lf 81605370651179753903570950)) (node (lf 103915460010125) (lf 8486285987109820284958) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480269) (lf 8855364999165921312826) (lf 15906480269) (lf 15906480269)) (node (lf 62129856913457) (lf 16845832248) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5972893719) (lf 11677319173) (lf 12617187388) (lf 5972893719)) (node (lf 1080961228892078224) (lf 9298239963929923944478) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12618104419557713788998) (lf 136354475212896) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 66528305946681) (lf 7674584201973245181964) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12819095707) (lf 774706000279355420) (lf 12819095707) (lf 12819095707)) (node (lf 94905178124557991190806554) (lf 117659421818926) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 57731139018789) (lf 9150621013826612281444) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277079) (lf 7674638246268285353998) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204817) (lf 3440975) (lf 7010591495007622332442) (lf 204817)) (node (lf 15637749925) (lf 1117005965339246620) (lf 15637749925) (lf 15637749925)) (node (lf 7896134315035445444742) (lf 17046683702) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056395) (lf 1022421579755667488) (lf 2056395) (lf 2056395))) (node (node (lf 2214731791) (lf 3187075) (lf 101166210285606) (lf 2214731791)) (node (lf 34637770711055) (lf 7600896314765679738910) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893198023) (lf 1144016568389943354) (lf 13893198023) (lf 13893198023)) (node (lf 1085498367919587504) (lf 124807857881156) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 50031738724379) (lf 1080966174210916410) (lf 15570108484) (lf 50031738724379)) (node (lf 11363716799950966136882) (lf 102266124582956) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 103972048137830297584074776) (lf 139654620758136) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072827) (lf 7674674273965792755724) (lf 2072827) (lf 2072827))) (node (node (lf 123156108132496) (lf 837764092583575580) (lf 123156108132496) (lf 123156108132496)) (node (lf 1548349) (lf 1008901980485795886) (lf 1548349) (lf 1548349)) (node (lf 135805324288199) (lf 1022418279878557708) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260709) (lf 6125012669280108625942) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006739467) (lf 3293529) (lf 127553684439066) (lf 1006739467)) (node (lf 11611234443) (lf 1026943867054456860) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 138546787336246) (lf 14027399367) (lf 14027399367)) (node (lf 16980517101) (lf 90166597976100) (lf 16980517101) (lf 16980517101))) (node (node (lf 11879587985) (lf 86870478536709) (lf 104465416306736) (lf 11879587985)) (node (lf 105015105904783) (lf 138549069316126) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843418129) (lf 126457528238156) (lf 62127843418129) (lf 62127843418129)) (node (lf 111830139851395718072385586) (lf 127558583386200) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537319477275) (lf 15301640197) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638307680279) (lf 139649520484396) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101190303) (lf 9150548944137946316878) (lf 15101190303) (lf 15101190303)) (node (lf 14093884496544902529086) (lf 5682272792713718054926) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 55528894341157) (lf 98959670804508) (lf 55528894341157) (lf 55528894341157)) (node (lf 138551150198964) (lf 98962086740020) (lf 138551150198964) (lf 138551150198964)) (node (lf 66527500754985) (lf 1022407284896333838) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506479) (lf 87970996813846) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 548875) (lf 3391803) (lf 891795195497594902) (lf 548875)) (node (lf 56628540203047) (lf 1116994970222805020) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200551768223) (lf 8855364995867386429492) (lf 140200551768223) (lf 140200551768223)) (node (lf 136905372803241) (lf 1022420479572934678) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 112709673787531) (lf 3408231) (lf 7674692299359418548256) (lf 112709673787531)) (node (lf 97318390292645) (lf 6862963501421172195358) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 138550948364346) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 15235153968) (lf 16175194343) (lf 16175194343))) (node (node (lf 84023517438318590189256710) (lf 10604306462) (lf 855787287857315900) (lf 84023517438318590189256710)) (node (lf 97318524526761) (lf 1080950779504443422) (lf 97318524526761) (lf 97318524526761)) (node (lf 8855378520966094717072) (lf 138552827412566) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8523800631) (lf 6936669403027247153164) (lf 8523800631) (lf 8523800631))) (node (node (lf 10551816850382935736334) (lf 1135024762902249558) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 136351858458776) (lf 918829986595913774) (lf 136351858458776) (lf 136351858458776)) (node (lf 15101206689) (lf 9372081014206750490710) (lf 15101206689) (lf 15101206689)) (node (lf 3178765) (lf 6493974567954688507918) (lf 3178765) (lf 3178765)))) (node (node (node (lf 303109) (lf 3162439) (lf 90170288537626) (lf 303109)) (node (lf 3288670245) (lf 112156226453532) (lf 3288670245) (lf 3288670245)) (node (lf 1630279) (lf 1116994970222805046) (lf 1630279) (lf 1630279)) (node (lf 109412288176133264657432618) (lf 1130507970409906202) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113811198713999) (lf 3482023) (lf 96768029491236) (lf 113811198713999)) (node (lf 6936768500368374268044) (lf 810734797969588254) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920481182758551622) (lf 963872580879171642) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13577312605488510992464) (lf 1022425979681292348) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1253527) (lf 1080959577141149742) (lf 8560226103384309628990) (lf 1253527)) (node (lf 3959873587) (lf 6641611587432091074604) (lf 3959873587) (lf 3959873587)) (node (lf 16577650887) (lf 131956697071716) (lf 16577650887) (lf 16577650887)) (node (lf 13872496543863466033208) (lf 8560036924712169029644) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7010483411371519295630) (lf 918821190502694940) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103916399648939) (lf 126455514972206) (lf 103916399648939) (lf 103916399648939)) (node (lf 107598678076771388835266596) (lf 9150666050922397696102) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277083) (lf 7010591488410552565774) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1187975) (lf 3211601) (lf 7010609509406131847194) (lf 1187975)) (node (lf 1400875) (lf 1008923970718318620) (lf 1400875) (lf 1400875)) (node (lf 8486466157489704943750) (lf 1117005965339246646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 1022431475360464928) (lf 1941613) (lf 1941613))) (node (node (lf 3288473613) (lf 3416479) (lf 11140628518) (lf 3288473613)) (node (lf 91277957943849737030778894) (lf 8855274911780210950174) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16040714383) (lf 8855464078357723643962) (lf 16040714383) (lf 16040714383)) (node (lf 1085497268139327664) (lf 2056260) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 50031738707979) (lf 13690830853) (lf 1044949469739286608) (lf 50031738707979)) (node (lf 12416622771) (lf 8855274919476792344620) (lf 12416622771) (lf 12416622771)) (node (lf 1558312547386998810) (lf 9371873843126332932172) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1711436586065756268) (lf 7674692288364302270476) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2617548835) (lf 963864884028997660) (lf 2617548835) (lf 2617548835)) (node (lf 33539064438813) (lf 1144009971320176686) (lf 33539064438813) (lf 33539064438813)) (node (lf 135805189808295) (lf 1022425976460066828) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211559) (lf 693636810550755350) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2885902347) (lf 3440987) (lf 738678304382681120) (lf 2885902347)) (node (lf 12550758563) (lf 1035953265466703900) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 1144037459110920246) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 16845668388) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 1105948) (lf 936845485422542896) (lf 1204243)) (node (lf 131404458745999) (lf 918821191442595870) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553901283135817486237712) (lf 139651667968076) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056371) (lf 5534662810227242549260) (lf 2056371) (lf 2056371))) (node (node (lf 10478020867438799962124) (lf 16107233392) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 93696104703966975552176150) (lf 8855364991469339918380) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 17114521759) (lf 9371972923417646891086) (lf 17114521759) (lf 17114521759)) (node (lf 1148555360443678910) (lf 6936651389728249266190) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88255274414894044227608580) (lf 102258474139676) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1564735) (lf 8855274923874838855732) (lf 1564735) (lf 1564735)) (node (lf 66527500738601) (lf 1022420479036063758) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244337) (lf 7305658333195195957270) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 114359276273686) (lf 1138823)) (node (lf 127005338443943) (lf 13825064988) (lf 127005338443943) (lf 127005338443943)) (node (lf 1144019321196232862) (lf 1008905279020679220) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9150634525732254580904) (lf 124804636803094) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112159850864778) (lf 3309929) (lf 104464342564896) (lf 112159850864778)) (node (lf 95119232770189) (lf 8264916051025648255006) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124496039062568972) (lf 918836584605384762) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718439) (lf 1130506872911527992) (lf 17114718439) (lf 17114718439))) (node (node (lf 711652314142883974) (lf 1035914784774340638) (lf 8560145037491505184828) (lf 711652314142883974)) (node (lf 132503030849681) (lf 8855446048566051340318) (lf 132503030849681) (lf 132503030849681)) (node (lf 6107619411) (lf 15435874394) (lf 6107619411) (lf 6107619411)) (node (lf 17114800375) (lf 6051252709085342334988) (lf 17114800375) (lf 17114800375))) (node (node (lf 105014166282391) (lf 139647037456474) (lf 105014166282391) (lf 105014166282391)) (node (lf 1531963) (lf 102266258800686) (lf 1531963) (lf 1531963)) (node (lf 811075) (lf 1144037459110920282) (lf 811075) (lf 811075)) (node (lf 3211535) (lf 7305631307199385174030) (lf 3211535) (lf 3211535)))) (node (node (node (lf 188423) (lf 3375437) (lf 6789194537325686030362) (lf 188423)) (node (lf 7046832169) (lf 1117004865827602460) (lf 7046832169) (lf 7046832169)) (node (lf 98530627489893313900199942) (lf 14362001462) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941707) (lf 15234973722) (lf 1941707) (lf 1941707))) (node (node (lf 113811198828687) (lf 3424627) (lf 103365099356196) (lf 113811198828687)) (node (lf 8707709974640019669132) (lf 8855247890182446678046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448523) (lf 9150548933142830039098) (lf 14027448523) (lf 14027448523)) (node (lf 132507192074449) (lf 138001326473276) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1515673) (lf 9060433974) (lf 936857579513495620) (lf 1515673)) (node (lf 12550824099) (lf 7896017206044386557996) (lf 12550824099) (lf 12550824099)) (node (lf 135254360244374) (lf 131956831289446) (lf 135254360244374) (lf 135254360244374)) (node (lf 136905708339384) (lf 7010555458514021908492) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 53328528777233) (lf 1008893184392282140) (lf 53328528777233) (lf 53328528777233)) (node (lf 105015911276699) (lf 139649654702126) (lf 105015911276699) (lf 105015911276699)) (node (lf 129757741858980) (lf 1022399588180606988) (lf 129757741858980) (lf 129757741858980)) (node (lf 3522847) (lf 103363622961166) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1253521) (lf 3359063) (lf 103364428267546) (lf 1253521)) (node (lf 3020251147) (lf 1135024762163740700) (lf 3020251147) (lf 3020251147)) (node (lf 5973286983) (lf 1008923970718318646) (lf 5973286983) (lf 5973286983)) (node (lf 7584194605) (lf 16845635616) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436219409) (lf 3539325) (lf 127554489745446) (lf 5436219409)) (node (lf 105015240155303) (lf 113260301500446) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843434573) (lf 9372026955618059157562) (lf 62127843434573) (lf 62127843434573)) (node (lf 958515) (lf 15235334214) (lf 958515) (lf 958515))) (node (node (lf 102815008776331) (lf 14362001415) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685090997) (lf 117659287601196) (lf 12685090997) (lf 12685090997)) (node (lf 2072801) (lf 9371909871923351961676) (lf 2072801) (lf 2072801)) (node (lf 14020088513050675347516) (lf 104463000387596) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11476983971) (lf 1080958476085461020) (lf 11476983971) (lf 11476983971)) (node (lf 68723570810925) (lf 9371954891426951331886) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076843046387410583718) (lf 15234859020) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375405) (lf 6125039690877872898070) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13624254603) (lf 3318163) (lf 747685504979615776) (lf 13624254603)) (node (lf 33538393350187) (lf 1144039658134208540) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107553867) (lf 1135043453861691446) (lf 6107553867) (lf 6107553867)) (node (lf 15906480301) (lf 1022421580158320678) (lf 15906480301) (lf 15906480301))) (node (node (lf 1466515) (lf 117656804573212) (lf 127555160834096) (lf 1466515)) (node (lf 8781505959783715651726) (lf 9371864810638310735902) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178595533) (lf 125358150811726) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121131109) (lf 6789041407241773760524) (lf 8121131109) (lf 8121131109))) (node (node (lf 18144022454295) (lf 16912449543) (lf 18144022454295) (lf 18144022454295)) (node (lf 66524279136309) (lf 1080958476085837868) (lf 66524279136309) (lf 66524279136309)) (node (lf 139653010866334) (lf 9372081009808703979598) (lf 139653010866334) (lf 139653010866334)) (node (lf 3260675) (lf 7674521152677973508110) (lf 3260675) (lf 3260675))) (node (node (lf 125906229436579) (lf 6040240156) (lf 125906229436579) (lf 125906229436579)) (node (lf 34638576082975) (lf 12080332852) (lf 34638576082975) (lf 34638576082975)) (node (lf 108807751488355205353373736) (lf 1044959917650018318) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473717) (lf 6936804516513626652694) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 6789122479731647971354) (lf 1204363)) (node (lf 1035920284480454790) (lf 15301640220) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13624729795) (lf 8855473082258443518004) (lf 13624729795) (lf 13624729795)) (node (lf 893003) (lf 1022405086678351898) (lf 893003) (lf 893003))) (node (node (lf 1171471) (lf 3457387) (lf 108862389141536) (lf 1171471)) (node (lf 130304007577765) (lf 6641611579735509680158) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980237) (lf 7896134307331279798330) (lf 13758980237) (lf 13758980237)) (node (lf 17114718383) (lf 124806918504504) (lf 17114718383) (lf 17114718383))) (node (node (lf 963857191810515078) (lf 1144001175831429150) (lf 12617023548) (lf 963857191810515078)) (node (lf 1080961229026328744) (lf 8855464062964560855070) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 48934106587207) (lf 17046683738) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114783959) (lf 720652912099065868) (lf 17114783959) (lf 17114783959))) (node (node (lf 12819112095) (lf 1135039056553410672) (lf 12819112095) (lf 12819112095)) (node (lf 94905178124558541550665770) (lf 9150422825756193669166) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1859779) (lf 1144052852273938522) (lf 1859779) (lf 1859779)) (node (lf 3326223) (lf 90169483231246) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1237127) (lf 3490125) (lf 7674638252865355120666) (lf 1237127)) (node (lf 12416524455) (lf 113255738097692) (lf 12416524455) (lf 12416524455)) (node (lf 118211393151171) (lf 15435874358) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958091) (lf 1022413883174158368) (lf 1958091) (lf 1958091))) (node (node (lf 7600842271574581174406) (lf 3408249) (lf 127554355527716) (lf 7600842271574581174406)) (node (lf 34637904994343) (lf 1008893184392478750) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858267791) (lf 1026922976333479994) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057856689) (lf 1022431477373730878) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 32437673631771) (lf 12483354682) (lf 1044949469739221060) (lf 32437673631771)) (node (lf 33538930286643) (lf 11543167020) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526963769417) (lf 136355548954736) (lf 66526963769417) (lf 66526963769417)) (node (lf 1024123) (lf 96766418878476) (lf 1024123) (lf 1024123))) (node (node (lf 10625756950164750401552) (lf 1116979577059786780) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 9224227824150620029082) (lf 9150512897748741242926) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108203214782563847118798886) (lf 1022408384273760268) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277089) (lf 114358739402766) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646745) (lf 3490135) (lf 108861986488346) (lf 1646745)) (node (lf 3959775243) (lf 131948912263196) (lf 3959775243) (lf 3959775243)) (node (lf 7047028805) (lf 123151745499190) (lf 7047028805) (lf 7047028805)) (node (lf 8389501005) (lf 1022420480512458788) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940559) (lf 3441023) (lf 7674692308155511570480) (lf 14026940559)) (node (lf 131404458762415) (lf 125354929586206) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843434513) (lf 117661435084876) (lf 62127843434513) (lf 62127843434513)) (node (lf 1007667) (lf 13959454800) (lf 1007667) (lf 1007667))) (node (node (lf 102265185853578) (lf 1106010) (lf 102265185853578) (lf 102265185853578)) (node (lf 31339772796967) (lf 126455380754476) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101255887) (lf 9371972922318135263308) (lf 15101255887) (lf 15101255887)) (node (lf 1720444884832141422) (lf 936825694213242892) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1351717) (lf 810743593928343580) (lf 1351717) (lf 1351717)) (node (lf 139100906021045) (lf 9372062977818008420398) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500755045) (lf 1022401787338113038) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522861) (lf 720658408315027478) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11476885643) (lf 3490145) (lf 6936768493214165762080) (lf 11476885643)) (node (lf 33538393350157) (lf 1117024657037197340) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980291) (lf 113262180548666) (lf 13758980291) (lf 13758980291)) (node (lf 7584211023) (lf 15235072038) (lf 7584211023) (lf 7584211023))) (node (node (lf 12147957907) (lf 125351036682247) (lf 846777890921480248) (lf 12147957907)) (node (lf 62125695688749) (lf 9371873817837565493278) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178595473) (lf 138552290541646) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852564533) (lf 5682272791614206427148) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636831121431) (lf 17046757502) (lf 34636831121431) (lf 34636831121431)) (node (lf 11511308765289750364184) (lf 9298239971626505338924) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1843297) (lf 1135024762163773526) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 6789095451536813932558) (lf 3547567) (lf 3547567))) (node (node (lf 1026915284316102818) (lf 138546787041308) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823216672815) (lf 131953475846196) (lf 69823216672815) (lf 69823216672815)) (node (lf 136905372803303) (lf 1130488178931875862) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473719) (lf 846759197881630742) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 548871) (lf 3277113) (lf 104463671476246) (lf 548871)) (node (lf 30239724216359) (lf 102260621656092) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015911243935) (lf 8265060178308352278580) (lf 105015911243935) (lf 105015911243935)) (node (lf 132506789388457) (lf 792716004433461270) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 80999653353768227677749252) (lf 3457381) (lf 828750298272432160) (lf 80999653353768227677749252)) (node (lf 90673421238059478307651596) (lf 1144052852273938460) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 126456320278586) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 1022431476434206768) (lf 8523735119) (lf 8523735119))) (node (node (lf 1237015) (lf 837756401169678366) (lf 114361557975096) (lf 1237015)) (node (lf 91882494582086001678942224) (lf 9371909846634584522782) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353681) (lf 126458199326806) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147447) (lf 82472767504396) (lf 8121147447) (lf 8121147447))) (node (node (lf 34636696838159) (lf 1135020364855738446) (lf 34636696838159) (lf 34636696838159)) (node (lf 136901614280857) (lf 7600869301964008489006) (lf 136901614280857) (lf 136901614280857)) (node (lf 193520556703776) (lf 9150666042126304673878) (lf 193520556703776) (lf 193520556703776)) (node (lf 3260681) (lf 7674539167076483022862) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3260741) (lf 7674566195271317061658) (lf 1597603)) (node (lf 3288670247) (lf 17046683676) (lf 3288670247) (lf 3288670247)) (node (lf 97926681079912863791333380) (lf 963872580610506806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811083) (lf 1022420479841370138) (lf 811083) (lf 811083))) (node (node (lf 81605370723237347941498886) (lf 3408241) (lf 8560036937906308562980) (lf 81605370723237347941498886)) (node (lf 130304812884133) (lf 8855220868584682405918) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062963875027697804) (lf 9150512904345811009594) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129856716849) (lf 1130507972691607612) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3825475609) (lf 11677319175) (lf 127555966140476) (lf 3825475609)) (node (lf 1466419) (lf 9372026940224896368670) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788950) (lf 138553498501216) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66527500640313) (lf 90169349013516) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10671546511) (lf 86865042718748) (lf 10671546511) (lf 10671546511)) (node (lf 105016045559987) (lf 11677679662) (lf 105016045559987) (lf 105016045559987)) (node (lf 107598678076773038304280644) (lf 9298194966416557129828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293463) (lf 792711605648752654) (lf 3293463) (lf 3293463)))) (node (node (node (lf 335889) (lf 3457359) (lf 828746998395371546) (lf 335889)) (node (lf 12416589993) (lf 1135020364117164060) (lf 12416589993) (lf 12416589993)) (node (lf 8486430125394151096454) (lf 112156226453558) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056363) (lf 1130507970812559392) (lf 2056363) (lf 2056363))) (node (node (lf 3288473615) (lf 3219847) (lf 7010609516003201613862) (lf 3288473615)) (node (lf 91277957943850287122169894) (lf 7896044219945569435678) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893197967) (lf 8855446063959214129210) (lf 13893197967) (lf 13893197967)) (node (lf 8892402629997261095088) (lf 124808529051716) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 32437673615379) (lf 1116994971229945914) (lf 114362497499206) (lf 32437673615379)) (node (lf 11363716799950764785700) (lf 7600896322462261133356) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12691900407449987383320) (lf 139654889193596) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2089211) (lf 828739303156154380) (lf 2089211) (lf 2089211))) (node (node (lf 1008894837821472912) (lf 11543085084) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 33539064504365) (lf 1035923578652672046) (lf 33539064504365) (lf 33539064504365)) (node (lf 135805324288167) (lf 1022420478901846028) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309861) (lf 6789095455934860443670) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1812045835) (lf 3342681) (lf 6125057710773940551712) (lf 1812045835)) (node (lf 11745452195) (lf 1035951066443415580) (lf 11745452195) (lf 11745452195)) (node (lf 15638012103) (lf 139646433181750) (lf 15638012103) (lf 15638012103)) (node (lf 16175177933) (lf 124805576327204) (lf 16175177933) (lf 16175177933))) (node (node (lf 14027071633) (lf 94560953008133) (lf 96762929381424) (lf 14027071633)) (node (lf 105015105872015) (lf 139648580960286) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192777) (lf 131955086458956) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056439) (lf 1859672) (lf 2056439) (lf 2056439))) (node (node (lf 33537051025421) (lf 15435874309) (lf 33537051025421) (lf 33537051025421)) (node (lf 34638307581975) (lf 9150503889449974857772) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114603679) (lf 1008919572671840334) (lf 17114603679) (lf 17114603679)) (node (lf 17114783983) (lf 5903633721598635327502) (lf 17114783983) (lf 17114783983))) (node (node (lf 88253503491431971867082756) (lf 12080021532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 138551150198956) (lf 102266661453876) (lf 138551150198956) (lf 138551150198956)) (node (lf 66528037642341) (lf 1022408384407977998) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522863) (lf 90170020102166) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 108861718052886) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1135009369000722460) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015844126878) (lf 8412679166894570913844) (lf 105015844126878) (lf 105015844126878)) (node (lf 9150666052579048063176) (lf 1022421579084578838) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 112711552835723) (lf 3424615) (lf 846764696781946912) (lf 112711552835723)) (node (lf 103915728511147) (lf 94568603549726) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124497688531386436) (lf 139650460008506) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114734831) (lf 11812167728) (lf 17114734831) (lf 17114734831))) (node (node (lf 84023517546404981246148614) (lf 927828393717252126) (lf 7305766440476973973564) (lf 84023517546404981246148614)) (node (lf 97318524526737) (lf 1134993975838195742) (lf 97318524526737) (lf 97318524526737)) (node (lf 8855446076609906966672) (lf 139652339056726) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7986798679) (lf 7010456379322219577356) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521357615247) (lf 1144031962157006934) (lf 88521357615247) (lf 88521357615247)) (node (lf 1116994424494424216) (lf 1008901980485500974) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 15101206689) (lf 1035951066443415642) (lf 15101206689) (lf 15101206689)) (node (lf 3195149) (lf 6789122473134578204686) (lf 3195149) (lf 3195149)))) (node (node (node (lf 565253) (lf 3211591) (lf 7010510430214329516058) (lf 565253)) (node (lf 3825541157) (lf 1008918473160097820) (lf 3825541157) (lf 3825541157)) (node (lf 47834058006599) (lf 1135009369000722486) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958125) (lf 936833391532834842) (lf 1958125) (lf 1958125))) (node (node (lf 96217938911371) (lf 3506545) (lf 101166076067876) (lf 96217938911371)) (node (lf 8707709976289488486564) (lf 98966650126366) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920481182758551566) (lf 8265105217603160948794) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13577312605488510992432) (lf 1022431477239513148) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805780631) (lf 12080021509) (lf 114361960628286) (lf 10805780631)) (node (lf 12550840499) (lf 95669054717996) (lf 12550840499) (lf 12550840499)) (node (lf 14430036119) (lf 136354743648356) (lf 14430036119) (lf 14430036119)) (node (lf 113643491687329514818043960) (lf 91268860657676) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1318945) (lf 927828389891653660) (lf 1318945) (lf 1318945)) (node (lf 103916399648923) (lf 131953073193006) (lf 103916399648923) (lf 103916399648923)) (node (lf 129757943210210) (lf 9372026979807314968678) (lf 129757943210210) (lf 129757943210210)) (node (lf 3375389) (lf 101164599672846) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1253511) (lf 3244369) (lf 846761396904886298) (lf 1253511)) (node (lf 3154485291) (lf 1035945568885194780) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 1135020364117164086) (lf 1646665) (lf 1646665)) (node (lf 7584194661) (lf 124805307891744) (lf 7584194661) (lf 7584194661))) (node (node (lf 5435957261) (lf 3441021) (lf 108862791794726) (lf 5435957261)) (node (lf 97318524510375) (lf 9150422816960100646942) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781587041621250719886) (lf 9150611983537613340730) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974965) (lf 1022431477910601798) (lf 974965) (lf 974965))) (node (node (lf 85231410240267290920763402) (lf 13825064965) (lf 13959364688) (lf 85231410240267290920763402)) (node (lf 12685058227) (lf 9371783753541599313964) (lf 12685058227) (lf 12685058227)) (node (lf 12765696388194831515674) (lf 963882476483821644) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14020088513050675347516) (lf 846753701665669132) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11208532131) (lf 94564040146972) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860077) (lf 8486511175887282241582) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870068535266394310) (lf 1022431474018287628) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227943) (lf 7305604289999667413014) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9597722763) (lf 3473755) (lf 8560027928508030550048) (lf 9597722763)) (node (lf 12550758539) (lf 1080989262411497500) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 1117019159478976566) (lf 5302231115) (lf 5302231115)) (node (lf 15906676909) (lf 1022418281623388198) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 112155286536197) (lf 8560226095687728234544) (lf 1812127763)) (node (lf 7010555477762724118670) (lf 8855355976573503766558) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553901350691461298454544) (lf 117661569302606) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859763) (lf 5682236762817187397644) (lf 1859763) (lf 1859763))) (node (node (lf 1279055281468424204) (lf 16643981317) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 93696104730988573316399126) (lf 9298086849239174463532) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 17114456223) (lf 8855473096552094679118) (lf 17114456223) (lf 17114456223)) (node (lf 3162371) (lf 7010438366023221690382) (lf 3162371) (lf 3162371))) (node (node (lf 99517145063587) (lf 442396) (lf 99517145063587) (lf 99517145063587)) (node (lf 34638576148527) (lf 112162266251316) (lf 34638576148527) (lf 34638576148527)) (node (lf 66528037642313) (lf 1022425976594284558) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309873) (lf 91269531746326) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204359) (lf 3244351) (lf 10067050518) (lf 1204359)) (node (lf 127005338427555) (lf 14362001436) (lf 127005338427555) (lf 127005338427555)) (node (lf 139650795946142) (lf 1080962874132348980) (lf 139650795946142) (lf 139650795946142)) (node (lf 9150666052579047833768) (lf 1044959918186889238) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 918828891648401546) (lf 3342697) (lf 936836688792551456) (lf 918828891648401546)) (node (lf 103915460059277) (lf 8855211861385427648542) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124497688531337228) (lf 8265060181606887161914) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16040911055) (lf 1022421581366280248) (lf 16040911055) (lf 16040911055))) (node (node (lf 7895918115861830975622) (lf 1080950781048127518) (lf 104466221613116) (lf 7895918115861830975622)) (node (lf 132503030833321) (lf 9298167906335885885470) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107586627) (lf 16107044954) (lf 6107586627) (lf 6107586627)) (node (lf 16712130791) (lf 6493974566855176880140) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805829783) (lf 1135030260460388448) (lf 10805829783) (lf 10805829783)) (node (lf 34638710399019) (lf 7600896323561772761134) (lf 34638710399019) (lf 34638710399019)) (node (lf 811043) (lf 1080989262411497562) (lf 811043) (lf 811043)) (node (lf 3244303) (lf 7674566188674247294990) (lf 3244303) (lf 3244303)))) (node (node (node (lf 319495) (lf 3391821) (lf 6936768489915630878746) (lf 319495)) (node (lf 7046897705) (lf 1135019264605519900) (lf 7046897705) (lf 7046897705)) (node (lf 98531217785703672605851654) (lf 737334) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941675) (lf 16845586458) (lf 1941675) (lf 1941675))) (node (node (lf 6420178585566483398790) (lf 3506547) (lf 104464611000356) (lf 6420178585566483398790)) (node (lf 8707709976289488437388) (lf 9150395795362336374814) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858300559) (lf 9298122885732774887482) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192074417) (lf 1044959920737026108) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12416458905) (lf 138547525812278) (lf 108857557303364) (lf 12416458905)) (node (lf 12550824083) (lf 8855247897879028072492) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348809) (lf 136354877866086) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712122552) (lf 792710504794947596) (lf 16712122552) (lf 16712122552))) (node (node (lf 10625473221738958618640) (lf 1026907583170199580) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105015911211163) (lf 7896134300734210031662) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892455) (lf 1022401787203895308) (lf 1892455) (lf 1892455)) (node (lf 3178785) (lf 104463134605326) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384593) (lf 3408215) (lf 7674701303260138422298) (lf 1384593)) (node (lf 3154468899) (lf 1144031961552699420) (lf 3154468899) (lf 3154468899)) (node (lf 7047028807) (lf 1035945568885194806) (lf 7047028807) (lf 7047028807)) (node (lf 8389501029) (lf 1022408385884373028) (lf 8389501029) (lf 8389501029))) (node (node (lf 9731956877) (lf 3359103) (lf 6936804530807277813808) (lf 9731956877)) (node (lf 97318524477583) (lf 117658348077086) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434569) (lf 9372062984415078187066) (lf 62127843434569) (lf 62127843434569)) (node (lf 974947) (lf 16845946950) (lf 974947) (lf 974947))) (node (node (lf 837756402512576650) (lf 14362402902) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12416622757) (lf 11543461932) (lf 12416622757) (lf 12416622757)) (node (lf 16980385997) (lf 1117004865827717196) (lf 16980385997) (lf 16980385997)) (node (lf 16980484285) (lf 936825693676273676) (lf 16980484285) (lf 16980484285))) (node (node (lf 12013854883) (lf 1116987273641295900) (lf 12013854883) (lf 12013854883)) (node (lf 68723570810909) (lf 8855473078959908634670) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870067985174806694) (lf 16845471756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440941) (lf 6789122477532624715798) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10403045515) (lf 3375457) (lf 8560036935707285307424) (lf 10403045515)) (node (lf 26941055131661) (lf 1080990361923141660) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214667) (lf 1144050653250650166) (lf 5302214667) (lf 5302214667)) (node (lf 1957999) (lf 1022425978204897318) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 6040027141) (lf 7010609525898806263864) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 7896134291938117009438) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858316945) (lf 126457662455886) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121131061) (lf 7010402336126691033100) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022454287) (lf 16912539772) (lf 18144022454287) (lf 18144022454287)) (node (lf 66524279136297) (lf 1116987273641672748) (lf 66524279136297) (lf 66524279136297)) (node (lf 139653010800798) (lf 1008923970718351446) (lf 139653010800798) (lf 139653010800798)) (node (lf 3326211) (lf 82472901722126) (lf 3326211) (lf 3326211))) (node (node (lf 99517413531813) (lf 126450682740764) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216705583) (lf 123157382692916) (lf 69823216705583) (lf 69823216705583)) (node (lf 132506789404901) (lf 15234875406) (lf 132506789404901) (lf 132506789404901)) (node (lf 3506485) (lf 7010591492808599076886) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 6936696432321592819738) (lf 1335435)) (node (lf 1035923583082487942) (lf 15435874332) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 124258371551427) (lf 9298239976024551850036) (lf 124258371551427) (lf 124258371551427)) (node (lf 892971) (lf 1130491477735243802) (lf 892971) (lf 892971))) (node (node (lf 43433863553039) (lf 3506539) (lf 936836689329520672) (lf 43433863553039)) (node (lf 103915728511117) (lf 95668115193886) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906513101) (lf 927843783860142138) (lf 15906513101) (lf 15906513101)) (node (lf 16040714415) (lf 1044959920468590648) (lf 16040714415) (lf 16040714415))) (node (node (lf 1253401) (lf 11543085061) (lf 108864268189756) (lf 1253401)) (node (lf 8855234388183685070992) (lf 9150611968144450551838) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106587159) (lf 125359358771296) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 87970325725196) (lf 16577781975) (lf 16577781975))) (node (node (lf 10671579287) (lf 1144046255808168048) (lf 10671579287) (lf 10671579287)) (node (lf 94905178124558541550665754) (lf 9297996778346138517550) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1859747) (lf 8486529217773582450784) (lf 1859747) (lf 1859747)) (node (lf 3162391) (lf 6936723447322287325198) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3539277) (lf 792718202718519322) (lf 1368199)) (node (lf 15637749927) (lf 1008919572671741980) (lf 15637749927) (lf 15637749927)) (node (lf 127007486173379) (lf 16107044918) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958059) (lf 1022418281220735008) (lf 1958059) (lf 1958059))) (node (node (lf 7600842271574514024582) (lf 3424633) (lf 6936768496512700645414) (lf 7600842271574514024582)) (node (lf 26941189316623) (lf 1116979577059983390) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040730831) (lf 1080966172667232314) (lf 16040730831) (lf 16040730831)) (node (lf 132507057660081) (lf 1044959920871243838) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50029859676187) (lf 918836587625283642) (lf 13959299140) (lf 50029859676187)) (node (lf 33538930286629) (lf 1080958476085542956) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769369) (lf 138554572243056) (lf 66526963769369) (lf 66526963769369)) (node (lf 1040507) (lf 6936804511016068513804) (lf 1040507) (lf 1040507))) (node (node (lf 88521290481808) (lf 1134993975837704220) (lf 88521290481808) (lf 88521290481808)) (node (lf 9224227824150619963546) (lf 9298086850338686091310) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108203214782563297027211302) (lf 792710506875322380) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178789) (lf 9530179598) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1646761) (lf 3178841) (lf 936833390794637338) (lf 1646761)) (node (lf 11745468587) (lf 136347495645212) (lf 11745468587) (lf 11745468587)) (node (lf 5973352521) (lf 125351037190198) (lf 5973352521) (lf 5973352521)) (node (lf 8389500973) (lf 124805576163364) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805715085) (lf 3473791) (lf 103365904662576) (lf 10805715085)) (node (lf 131403519221903) (lf 126454441230366) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843418185) (lf 13690945612) (lf 62127843418185) (lf 62127843418185)) (node (lf 811091) (lf 15235416144) (lf 811091) (lf 811091))) (node (node (lf 102264984453258) (lf 15033171973) (lf 102264984453258) (lf 102264984453258)) (node (lf 34638441930791) (lf 131952938975276) (lf 34638441930791) (lf 34638441930791)) (node (lf 17114603735) (lf 9372062994310682837068) (lf 17114603735) (lf 17114603735)) (node (lf 14093884496544902529086) (lf 114358605185036) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 29140078338083) (lf 11677319196) (lf 29140078338083) (lf 29140078338083)) (node (lf 139100906021037) (lf 9372080992216517935150) (lf 139100906021037) (lf 139100906021037)) (node (lf 57731273498665) (lf 1130488178395004942) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408175) (lf 7305631311597431685142) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13624369291) (lf 3514795) (lf 7674638256163890004000) (lf 13624369291)) (node (lf 33538124849165) (lf 1135039055815114780) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980235) (lf 117660227125306) (lf 13758980235) (lf 13758980235)) (node (lf 7584210991) (lf 16845684774) (lf 7584210991) (lf 7584210991))) (node (node (lf 1253523) (lf 126452897726492) (lf 103366441533496) (lf 1253523)) (node (lf 62125695688745) (lf 8486466131094915432478) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178579145) (lf 139651802185806) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023543) (lf 6124994649384040972300) (lf 2023543) (lf 2023543))) (node (node (lf 34636831121423) (lf 963883579015348302) (lf 34636831121423) (lf 34636831121423)) (node (lf 94300641405253634983526424) (lf 9372062976718496792620) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332287299617) (lf 9298167937122211463254) (lf 53332287299617) (lf 53332287299617)) (node (lf 3383707) (lf 6936669404126758780942) (lf 3383707) (lf 3383707))) (node (node (lf 1026919682362613922) (lf 139646432886812) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 69823216672799) (lf 136351522422836) (lf 69823216672799) (lf 69823216672799)) (node (lf 132506789404873) (lf 1022405086409916438) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522871) (lf 7674692293861860409366) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p40135 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcdc19a9238a49f1d1c34e924ea5871d04196814922fe152c960c815103e21ca95fc7470e361a543b652bd8e860fcc93552bb8b0e46468c88868a52f1c4c94b52b981ca071a93fd27f0ed94ade436852b10b3230442c489b8cfa1354316889b09594ad643f8848a3471d0c0a291a2a567207c40a52b18ffa22464568890a3fb1d0c1f991fca55f1d0c19683f107394ab622185ce91af235c405875f8e7e1d7c36d839ca557465446452a98a2a1522953c74302921532952c0e90a264a8e02f8324a54310cc76a529f8326070a94ec8cd10f14a6e464884191b22102902c59324094a6638486810eb94a5e084836ea52b10cc2dd522f90fa48ba949c661010a463a948c24707254a3e27a84cea51b13442ec86c2a5171ef4944c7870095201645c88049137226c466884290cb2194404c87510114a1e28a8526a50b199c36152838cf649da940c77f0eb949fe37583baa4fb19ec3ae527b913a18b28ffc69305e11de63bc88ca8eff1d0446b88db0efe1de4464886b23fe18743a9521d8e8211cc32e921ca4f309a432552778e8221f493b922ea4bf497c42c527790d21d743bf86cf11921d3293ac8d910d148be3a0854d0a96188c91747638e7e1d8a939c05900ba0702938c8790b0d49be3438762a4db4644420526b8e1a1d8243ec73d11ae236c3bf8779119221ac935477b8ef621f2935c54d0a961874369874ca4d303dc08e52678cf61c343ae52518cbe49443ae432184920c6a18ec32100ae0c727f5c10907f608347f552658cd20faa931c6890e7e1c341fe875ea4c31a44325525f9182237292ec483090200a292dc73f0e9a49663f392578e7e1c24340875e8b7f164c2df52558b361a5c221871f0bad494e23d9220a4a31f9c3a9524f88121db2926c23f047216c2925c59b0b3e086a924c49323ee20d436f88998efe22643165247907a21fc3ed52458cd2473c15783110435490e3bd8870a483197491fc73f247a1d348c0c8c90efe21a446b9180a47b11d4343873f0d9e1b4c3ae850f0a9148ee466886aa47311fc23e80288a1f143c4355237804a056291ac3df0ce60aba919c5db0b7948c690488dca45f1b643ae522d8b3a167c014522b8e161d7241dc8ad107548a632a84d508de021424952278d5e489646588cd114d488e8ad88a4a44319d48e5521f88e61cfc90ec8db0ef221ac46b877f11921d343698548a43719ec90cc73f0ebd485e336864aa42b166433585b0a427075c1105211816a09a420382f4a41f09a417a520d8b3219bc8e547e7a3e2235a3bec77d0fcd482e2de87e124132304447520784b20b1a1c6c38d0c59481621985bea4072244456885aa3df1d948f782c6a40318b443788ad113946268c48764a3ff1d042a486d30ea147f6196839ca3f7187c31586b3057612ba8fcc259065a0e923aec73f0eb947de2a4849323eb21a446c8834a3e721a48f8c8d911911f8e45687e2a3df1f8c45688dea3db086434c821ca3d700fc10c8699235d0e061c0804b100e1e1e45187868b8700fc2e182d9043547a611c81cf03fd479e07281c8a3cb00fc11d82d50431478e14f8092a3c3231c3dc51df819606da8eec0f50de1476e19783baa3b31a4c04d80930cce01d4135864aa3af04d403051d58b92119c8e051d3839e07f28e8c041083a11ec22251cf847608e415751cd83aa09c28abc4c522ad472e3a482630c9541de34b847b0c95419e113822d20cd41be8e59077044a41ba8e5c22b0462419a8e0c03f238147260798104a38f08cc1bd51c581e6470e09a8104a38308740138448a37f14b437851bd88ca12e428851bb8082119c030438f871e17e40ff51b9a14a1aac85051b7853e0c928dac59b0e8e1c6c37851b381e60d5c08246dd8dc21b7436d862d0b7a226c466888c8f83231c3e051af847246ba8d8c137038d46be01f81cf04393cc606f80e51e6146b616a91a8a35700fc11e8060a35300fc11d821e800300340028001009610d43c0882d918a20b28d3c73d234a15341cf88690daa1d563bf88c90ea9469639e880b10261dfc3bd88c910e2152c2a686d30c3a1d528d1c3a30dc6153a8d0c263056a0abc1e08071233f038404a519d8e8a19ac3ac519b8e7e1c341ff8764a33311a40305197916a2304407519591b2202a8c9d17d0b01464646c88768a1f1de446d45098a120164287518f89a611bc249518da21a3d2c2469110a317134c2c3480d8e7e203440987790ef6236c438875d0c4615328b8c66122e146268bb83a0a30f16642d751858f4622e43cb518383ba0bec14251818e7e1a1c23a875d0db215228bfc149074945f68ad8876a2f704240c4517983f216d62cc85b4a2e71bec32f83d50e9d45ae39f91730efe23248b5880d0ef2236c3b087630d9e186c3a7516b873e1b548b5517791b645d6466880ca2e71cfc40588d7073e1b6c3b05171810a0a228b7c32b073945b62698580a2d70e8430f874ea2d31cfc434886b0efe1de446488db0e9a186c3ae5167829209642a586e30749212e3c988c51095459639f876111b61de443584730cc2458c36f8548a2c71cfc344824f0ebe18b446d838d919a226a1c5c38d00b60e2a8b0c6f30cba1d3a8afc32d074545763a081490741456e46c88d6a2b31dec47041c5810a05b20e1c1c300aa07128abc41d0899455623784330959184602a805b0649183e307805f0c21) (ReplayFast.packedGroup 6 0xfe40a4839f0dc61cfc1d0862b0db6189490c88db119a21ac2a7526f8e7e49ba1cec74307390e963a183a4873f1d0c1cf43a38e860e8a3a6c73d0e991d4e39e8752a2c31cf48b0454d8e8215322a4c7410a91152e3a0854a8a9f1d042a745a98b2216a22d5c5910b5516b62c885aca6b300ec9ac53498cd24d2299ac74726694c5e3a39316a627166c989533d8cce4cf2283c7450a0d4b2612f92c8a42700fc90945c38476170a8f5c23923d547b601f91eca3c703848f1524d8b32493291ac2632469484634f9210a4d300f493453778d0e48aa8edc74923b5455e0209156a3a708e48e951d5847e47528d9c1352365086601f8218843700fc10d421d807e0872110c03f044111260208448889b010422644478082111a222c0410889112e020844a8edb1d1c3b6421f807e087a1e1c7490785076e2cf81da883f167420f40bb807602ea05fc03b017d175e2cd85d6822f00f408b4119807a046208ec03d0239046e01e811a817b00ec05e40b7807602da05cc03b0171045601e81148b6316642d845b38b3216ca2eac59b0ba9174e2cd85d28ba3166c2e845cf8b36173a1ddc74907750ef63a483bc877f1d241df43c18e920f028b9c73d22e51d663a28758a6bf00ec9af53518e7a4d422d7c6630b5d492e01f924aa6eb0f3c0a491a522b94dce13e82791e4d1dbe3b78012a6e302dc03c936f80f6192a9b6c539202d4dae87a90f30e4e43629b4cd3f17660bf45b15367889216743785365a122448c2bf9124a6c7190c320808124594d86012801d0909456625a85890a15212634085bc8ecb1cfc34384af0eca4564424535f81ba12dc9ac535d84be037407182f3235e0ac29adc6e90e654d6603d80b8a6af00ec01f82f2a6ab180c39953538cb6079414253518e821cfc6ce52ad8e321a442cd85fd25594d3e2cf864303fe0ac29a6c5910b26369a9a5c46f09a612ba9a4c31926753616384870b1b094d1e7db82bf21954d1682081631e794d0e38c8736a04704c439b4fdd9a7210cc6864f939f263f740c09022a683005400b8158a67f2b9469381b114494cf634884f50d914cee34884fd0d914ce6348860b09f21b0a443c815103e221a3aac73d0ea94a762c986850e224ce2465d29d11954ce610685bc913b1cf444e53378df2195c3a7c73d0e9d4cae2cd932aa66b1c5498b47fb8e26042446087fb06d54cce17d86c4a6631c54927532f8fea1f6645687d8a65b1a4436247518e7a1d428b7c25922dd4cae2fe871726254ca6147864aa64f47c4992c20505f60b1a92cc69109f61b228f8c5fd222b1a3436248d78a2a152a44ec74f23e2235a405c80b2229211e45688469017169488647558eaa202a245c73d24b21d3a244c6590dfa16443a1825906560e74405881111b222b4440889d0b4e18b424584891b9d4c8e19c86f0a6431d0c12c83ef0739221e4719256910b0d0c44388ad0fe91f5e142888511821f5a98fc63f0d91482e3f18810a32f465c37242cb8d0a1c44106920b05954c761128e7aa6134c24025531b85a60b6c1e153198d2213ec36153178d1e1db298ac63f05614c4e34685d090d321a446c88770b01223e38c87328b5f16642d74845911e230442252e7915a221a968cac3259b0ffc6124dfd89de06ec42888a30f791e1645c8785009525fe2778861a5a2012a283cdfd25ce4b34306863b0a0e1b244bf86a310c14b8602592e103cd3b5e44288c1119d218677186e71c02395406987231dd2117c094857f09de213c45c88610a8d37f637392e7259a183431d85070d9225fc70085fd0d461c8c2548ee31caa034c39b8ee9025215fc6fe844b1dae036c8eb4dfd9dc63ba422f84a90dce146c2a288611172213c2788dfd1dae14d406d8e1f826201826fec487088e0084766848d233e375a6efc2d50435376e6fe8ddf0a5e05d46ed4dfd82f605dc2978dfc9c0339fc39b4de39c3e378c29781811c014c4642f879f918a1e7a977c89110dd39fe09b92ee92ff18ec322803b0082133c73f8ed712fd22ce46688b30dc93b5e7718ed7095637e24bfc03d00821b9c29a897f1dd2148c76b4e7f807a386a283d2cd0c1a4b9c36085071cfe1b9c8eb8736a61f4c3c5a283cb16654c3e1e783d517cd4c36025878511721fb4184530b83724be697c87a29cff3ba474886e70c8e18ec01e803b007e010470d8df91cfe0bcc76b853512570afc291892a8a0f141c281855aa6134bc43c153078f7606f23cdc7ef10ea1e6a6bbcd8f1ace10cc6bb51e1900a1fb23c7d1e10f1d4bce2838060a5d74bac9798bdea60b23043fd5303835214d42b853018dfa22d646088b50dc94bfe45c8860a5fb1edc3c9c8c50f254bee43092f991721eea976d2ed19194bde3848681099e10b43b292310b754bd64488810a5e70fbc63c484d909a4bc6463878e87030d8c1c052ef81ca0182976c3f318854bae1f983f7172516be30185aea5d3183436252e78dce182c39952e58d021c2494052e38e8e15c2970c7c10f054b7e09b92dd81ce163c0e452db8afa156a96cc5470f0f012c3c38862a5af0d541f252d1a5a21e1296ac45f025215fc2a384f125a72184968c8b9109d4b3e18c8060a59b1b9c39952cb8e920f9a438c03b05f11f0e45c87c282bb1c2c28a854b10e221fc40988e1074218943b2415b82ba00740ad52c986224b1e34982f48aa30e849608550a58b)) (q (ReplayFast.packedGroup 6 0x5206343919aa8ff19749cc547d8e221c4c6c1547b8df651e68b4922ea8ef04b408a547590e6490c95988e1119a18948cd547383f216c2a38d231253951be388820d253a4ac69588368a8db164c38888b4a8d70cbc1de4cd587e23352a34c87d0ec149263459248a8c71c1c08485150a72518c9ae54678bb21742a32c54d0a9611cc28a8d50a8c74ec42934d4b88ea11cc6a5418b87f6062aa30c3f1065a05241d2862b254d517e1eb86fb0ea14abe12983cf255d5176415872c8593028434582c8a8b7047493480f90779516630f874ca8af1e2c464528ba51606daa2ac32d252d514e960854ca8a31bcc9c8544fa3e64d72a26c47501421a2c257544b865a0e7aa24d1a5073d062e23a80a10a9a062c3da8872983f512460f83c919a551261eb83d117d905ae0d8813f0de61d4446987b102d5511e23d8572a88b08f410f54438c5e18dc46c54418d3a09a446c543fa87e0f5c1e98b7ca87f307c1ec8b36a87b47cc2a6543b826e0e42a1cc0550a2550de09e839ea86b0eac0ad5433854e192aa12c68724de134ca12934aa86307e4a17c66f0b6950b619583a2a857094c1d054298d3e192aa13c263077550960bf8586a8470cbc378542184d2105aa0fc461046e218643084eca83b490c4708760a8371c043799408a833236c3bc874ca82f195ca0ac6f90e99504e03c80bea823098c8ed540f80e6024aa06c1f1055d175638b85d4a81717e49c75409a2d2152430e86230e9a1f9c3ae5407a2ee1d8292fd25f0a4d501645e88bb2476500e8ad85490c461d72a00c42d0a494ffe2ec8732a7c71c5c2cd844327c64d0a0e2c13f03894ff62ec842d0b9d17562fc85d4a7f3490c2a5524d81423eda2eac5cf0baa18bc34c924d27f208629fdc7e70e9d4fe60e785b0a6e34e44269937111a54fde0508faea7eb217437253f382ea401a9f8c22d261902a613580a905e94fbe850909d09563e6a213c82f1046109a9f6c23f04314fae469874ca7d304d41c453e7a3ba4f961a68104a7c71bc429a80f927794f8691d8548a7bf0f5c3a753dd884a4f6e40e804aa7b3468c26753d79bbe1ca49eac85511754f4e851909d0a463f929e8c77910ad4f0e38c805f00ba016439991bb27854f3e45988daa79b09a417c53cb86e20d6a9e4d2430dc94f1e3359186a78b01dc05b53c38a6a03c408a53c18ef222f29dfc0f7277b04c408a53bb8496184a9dcc24b0c2d4ede1238388912711d428a888d112648ec95a885d0a9e12cc0c0852aa76b0bd417b826704394ece29293b190b221b23f7c7ef0f054ebe1158784a75b09a41dd53aba73215329d4c32b073d4e9e03b80bea74b16649d1d1dd02094e8685290a30e4e42229cfc7ef06114e760fc835aa737401c2919130a73347cc3a75191836204fc8c85397821e4e563cf8776a72701dc05c41c5836207128c8c54b232216129c8c65d0e994e3e3369186a71b47cc3a8538b89a6231a9c1c25927054e2637993878cba4d749c2d1f30e994e0e1e8874f27034aac1d0537f81ba02f29bec84710dd4dee3388758a6f3039c0e0537582ee161a9b8c77b0b014d7628a934f88e6152298dcf9b02fa3dda97bc2490c254b5623a8548a58704fc954c4730a994a563c187ef061549fe29c8728a4f709641d2526b8492185a928c0db01794926127889ea48b1cfc97b521f8e8249228fdc1a502b115463a18550913711bc44d51f98d1647ea8f7c73f23dd47de3a091f6871f090c1c751a18e9246828b3c3f522cd46de1299374a34700ec9b8517f861e4d726f1c599269d376e6ed8de2a2df1cf4928515f88e6468a8acc3f1258505763a1815ca2ab00fc92242cb8b260b2a73fc0d325a9377e387929491b31d1c93f48d78ca2487a466c74322fd231e3419154918b12648ac48498b262122460c749263522fe3a1916e917300fc6ef48b7848e39fa458c73f11ad22b638c853491571d0495448a387de47e2450c73f24d5222e07091b687431d0c1d045a78b22169a2ddc5930b7507a601681e883d700b40f541e7805a079a213c02f084d10960178424885300bc214408b8056022a043c02b010d02260158088821f00d4087410d806a0432088c0350221042e01a810a814700cc05140a78066029a052c0330149084601b8210841f00dc107442b805e10aa0f6c02d03d9084e01b821291071d0c8af4437807210da21cc039087110d601c84348ec31cfc3b045bd8b2616f241bc8cd106d21fe46688828f1723643c5485591b2222a428c8d910a91dd64518774904f228c41347d191461f423e2c8a30f891e6645187989063228c4284825914620c23b9c8b90ee5207e45c88248f9f22e43e747a391721e8a3ffc81f0ffd1f7640f87dc8f6b207c3da47b3903e1eca42ec87f10b920f643f883c8f6321fc3d8489f915a49ea44bc8ad115520ae46088be8fe723043f9481d903a20aa44ac81d112d219e40e886690a720744294833903a20ca43ac8751129206e43a881a8fdf21d43f747d390ea1f4a3e3c8750f8d1dc646387709047231c41147ab918e1eaa3b7c8c50edd1f2e46287ca8dcb22dc372478b91621b92316c8a10c591e2644f862c80971e2c02547838f12012a3c0c78300951dde3c0804a80271ddc00947758eea004a3b9c77300251dc63b88012a3130fdc344873f028a09648c44815902a207c4719218a46719e42c9923290d7) (q (ReplayFast.packedGroup 6 0x18941ce55ab905622a2ad4c5f70d1a1b0a444c83d1111569e194878aab4b470c39b55a3908e12b2ad0d2d52486234c3a9559f83ba16d2acec67b0ca6138435655698bb24e3a8bcc67522f1505632894152ad14f2e973882b0b521cac0ee93caaad355a4acd83d11729566e3288752aad31944ab49599878a1d4aab4c6510ea61d34a2f83d90d9e2e1459786510cf6098c8ed83ed2432237c44b95690bb21abc17d8bab2b2f07e433782aeaad355a40fc8baaaad355a45d5559590fe229aa91d52311b9564e2f385a6ab230f443a9558f8ca21d32ac6d15b0eb9562e37d83cb0e9d5626911875cab0f194437d874cab0b05942c254738cde51caac1d2230d5956063068060aaff03140bb81b6aafb0464abdc0f90de155e603780d70126025405c80b72aef11ec34f9554aaeb004400484ab014a10d4ab9c8330f3955c6317863d094d55be252849d0c9555b619a826d07811f1e3e38828aad70bacaaa55698cde16c23e5c79f0f96042c1078173057202da35dc02b019e1dda35ac6bb0d6a192aab3c6630c29559641987a8aac711a402f805d0e660e42ab0c0e90a25557e2508512a99b016ca66555d8216003c107553f80d254fca8b555b826e0722aacc4670895555e02c81c8aaab19d495b55538afa0722aa8c05d0391553e02f80570a2154be328952eaa9b03a4288954b80be0c8aaa4c6350c920aba251c49b0946192aaa3c22f005a00d40919288aa8b12f405d40fb81f61bc2aa1c2390431550635d85b4aa7f54e4045553d80e20252a9dc07d02b154e69788794aa6f019405340b980de035c05c475f8e8654dc44f881111be1d7aa9bc6d70dc254d690c9533a2ee0e72a98c24103fd54be913874ca9cb4974a72552d833a03948d8552b82f60484a8b80ef0f2e1e8c086552988be15fc069897e9c0b00dc01a8e04aa4f30045b183c71919549620880b50825548e415872aaa431c1429c8524aa3f1e2c45d551d81de042aa8dc0c7018a41faa8cc13506aa0e4aa8bc0690149545606980c91f19439e22f845921cd21d6123950c8beb1e0c43a85f4aa23015ca885513a7821d42a88c0550721543e02e8390aa1b04d41c8550b839a079aa84c29b03f9541e1e689e6aa0b54141e383c9138d54165a283d314014d9e0209366aa070b6c06d831aaa030f5c4e354ff8e1a522aa7ec76329f745f42c354f999ce134c67c54f7865e50861e09421077953d61ec94f38cbe1d4aa78c263077d53be3f38752a9db12ac29554eb81be026aa74c12f0235539e06c80bca9cb1a5c32554e380e20562a70c07702b1537e06b809aa9bb1a2490c4f9183023e42a6dc7f3068953661ee832f0eb218dc1e048c789a64a4c46388411069535e118928882d705ac68b54d5881209a492786eb0785534e3798750a9a30ef41df86eb0c7e1db2a67c4c50a69533602a8322a99709a41e154c988e61252a62d28929892f463448bd0a98f1c043b0544188125102a62c8630a85530e33983df0eb153063858760909b033c278884d011552fe32e8752a97b03dc08b54bb8db2188c2a454b986520daaa5bc24f059152d6367874ca95f04241b54c99994a134c64c54ab881e1db2961c3dd17f905aea5792c3248623840b594ab1a814b0e2ac8ce725862882a59c6730eb152be69f816b295e3502a58c701291552be510813f10fa52aaa56c70d187d352e4399243256623846a554aba94630fa8f7c68923dd52a609c824d0781529e34b871f0886173aa52c1e50dfa16a2a51c3ff1141518e19488b49b5310043b04d4b87f21d8c3b086250db60e920c4c3cb117d05ae0b58c89029206246d485591a9536a60c48c3f02d632240a4832d07e221cc95988cd073e094c5af86731aa30f143ac4189987e05ac644832d07e234fca448a2082d705ac0c48cf90ad2342428a8da90a95062623a8da90a9905ae43987b502d630fc0c485690ac61a6c6848d230ab2339c5109463027e34f46a8871507da1db20c4c16b0aaa30fc0b985730e3a493c5d78a21027e06220b5c75b02e605ac69f5443a8861d62a50c7031169527e1fa82591199527630f83a2a9330fd412c887325662332a3ec25f0565519612f82f4a56f097c325517b82920e8a8b0c1e5068536b638a873282d705ac6a04d4ba8ca15342b48d4a9b0f11d434584b29aa3348c684949722f5062e1d786f08313348c67c9497031505ae61f816b0b12157c2b1818907da4afc5108d351a1233e4a3e813f0866042428a8475256e15320c4c5531b5230fca32886d10e6490c42c87b511a6062420482692662493c95f94411b5a1bac1e283c324d2354408485150a56063480284ab19f135466a891611b0d06265d78d09021206340508cf882d7156c0c483ed07f6348c5108baf2662510469e83c502d506260c48da9827e28820c4c7492932490c0c488d30d3a10241349331249e5104374871d078a15cc23d864b0c9a19b43a786f30df236a2a4cc54d08ea152c28a9498a937526c84a41899a462ebc43987b5292e0624084818b29335264684549b875640aaa4cc56919f1525e0d88a20a8eb0cb41f89474a92b11cc95354938a1e1532a48d25d0c95523e050846f059a1df4316548d8fda20141c1548b8e9a1f9c3b0548987a20514a2454878c4e1522a42c06f0051520e32f874c9b5b1c443838dac97af1a245eb415d828a05729efc6fb27bd) (ReplayFast.packedGroup 6 0x3a642468dc4891316642cd8d1f17ee34846418d2919c22ea434083f7091158ae339824900be063c391859b0b32183c31c962b0d9159061ba8c38ac7f007404a4e498b4a3922a4bc59b292e178450f563d82420432b1dc0bb2c6710440d64e11807200d47084de381a24a526cacd95031e378c02f84692c65378e33983e11b2a378c0c787230c7258acb1985592c1638ac28956338e465464b05562b8ce60f846f186430b32166cb1a86150492156402d82b12c470254b10c01d0209583e374859b0b3a14d425c84469b2b063c39183e10b32166c339946d1b2a583c0e4805d00b61854b05ceeb1dce1c9c75154978b32166c53b85dd14dd078ea4b8ae0831f0f8433981e3031e588cb0583e12c56063cb1086e92c661cdab1cc3a32c6f18ac2a756358b32167c12281feac6758bcb18c017009e0412b17c24b23ad58b626080b8ac574d6c0c756298a2a152ab13c3190d9158860f183e10ce6378cb07946c9bc7015c07180e91bc5582eb0e946c831f063c51155fb8d0a1222a36cee71dbe15fc729418f8b32166c0c7860f1a6e34bc69e85db1dd5063e33983e107be063c0f14e2b862e092c362418f878a1ba431c85990b3634dc6978bff19161bf43a1832b031e38ac6a2876d2bf6203cb05856d1a16310468c851528d9582e0e18ae3027a06c470e55fb87da0cac45f839f176204f42068ae29c572ffc2cd8d37078a1c243408e2b07da486446d9175117e2ec4188859b1a6e1c2431c86430b321b1436484690c2a015c11f82450562128404a806f05e6582a715c59b1a6e18e432185992bf638ac36286c908d2185411f82f11882589c5d84e2b853e0c445d883f71c8a38ac0b18dcaabf7583caafc1330391063e645859b1a6e57ec6a287092abe070c0c8818f2592582e68c9189176157ee37486390eda560e0d2815aaabf322c2cd8d370e12394c0d88ae31a3246245d881a503464b22981c3631bfd4ba62cc859b14fb29c453e85db14f13a26025881d08553a168ba839e9aef560c94c488787ee221c45f41e39a4a35dc98192e92c1619cc1f086e90e6e2fdc14f82a50c72190c2cd859f04e636540f186c50c1a58a410e82f083c7166c69085991a3e25844af8d230bb6078cb0e87ef81c6557a0f1c5990b363bac9dd844f0fde3a1471e8e591d0e3a241fc80d303c604a43c295fa8fdf58847268e631d7a3b6406887eeac4303547298ec11cd63b9c3f7c3f703c604a4182c7ef06094c0e1f086e92c424c0cb0592e92c531ba42cd859f26b61cdc125821b0b3634845d48c392c4f0fdc1068e74ac471ba46ca8736a6074ba41f086e90b32166c33993030c72190c2cc82b123d20bc2974c3e10dd2190c2cc859b0b3e19ccb1192e92c4e58a40ff82b126070c4497b8732a5d31d6c1ef8411053e4c0cb1186730eb60f7c31c86410c86166c2cf962b2c5a02d426782f301c6557c974821cac5b1d6c1ef8412ac57166c2ce84490ad6104a981d6230eb61ba42cd859d088e4c0c2bb56298c8619ccb0c830d04860ac2b13c75b07be1042b12c0e30a15588e1f086e92c43017402f83890e6d587e30586c2ac3b1ba42348732ac37090c0ff56198dd21cdab05c3df19053656b07955a9b1f0c443624d7787be320c50d960b028a04f437486390b36167c2ce8d771b2a1db4584840d0ade15b462e8221178a363c226820d1ced35de6ca859b161215bc2b68d76ac171ba431c960b1a521db40d28e34ac2f092c1c4561581e601c491656138b32166cb08c05d00b6184ab07c05701ca037c6f1560d80ae0722b05c3df02b638d2b04c87325660e7ab03c4750a99527646888c9112e4654a4e86acac0b11a436080e90a2114ce01a85331eed1e1e3c38540ac071e0c40491c6abfb18bc31b82f49bef20944314533abfa00dc7d08df71bf200e47dd85330b9a55ec0968104ac03075c19c51c18cde461a299c0371f4200e47dd8df91bee580410e802303ae14cc8e08118ac03016cafe95ff81e20412afec0391f7614bc08195fd006e3e8401c8fbb1bf237dcaff55fd80be017402c95fc904f209c43155ff82320094abd85cd089157f601b8fa100723eec6fc8df72bfa087401181d70a660462afec0371f4200e47dd803d1bf237dc2e6957b023210ec03045338a661bc2afdc7bb0375470602e805b238157e611e821cabef03c40968118abeb17242e68732abe7073c0fd55f181c2024a85fc2c5217d548628a952097131bec37c8b88abdf0cd413683baabdb175c9f685ceabd716d41229186ab271bd4ac955e981c203a425346bf8d7e1ae432555e78a2a153aa2ed45d11b957963869218abc7563445d55e18486080aaefc68d0bfa1b0aaeec1a50aed576e1e095d9834a105aaebc59b0e3e1bc2aeac6652ba70f743ac55d18e161454a0455cfa48623849bb547fa8fe4d72ae6d3fb0eb91b3628a95c88d971b3431786ca9bbf164c6ef55cb84da07f2ae4c74d23e64b52ae3c7050a7257163a693c10e511e2e19487130f154dd626c84750cfa19443a688d11192234c42392750ef612bc9ba854cab87490c32893eaa7af19f42c985e127ad5706098811aab7f215446455bd91a2225c35655bb8ef21d3a983c785260d56e637891dd065e470aadbc46f095956d62ec86acab67179c39455b180e20efa83bc59b20ed1fae0668305010e4bc43f555af8e524f542dd55ada432)))) (q (q (ReplayFast.packedGroup 6 0x5792b92c4632e755a6e064969a85170334145569388ba5a4ab45c1252d1559fe06d967e9c5719a47155507878e541aa80c3d52a014dfe260937eae03119cb9356d188d25c92b5ac47f2e015a4606b96b4acd708fcb68550b844a542aac9c64f2b25383e3188e0eab53058cb354ddf8d06377aa9bc6632b51546e0619536aa130904a8455158192546a74dc0d52a2921263848848917308ec45c48a38e86228a445c24711151fa606383091d361fa2b40c06f2d21593606d96808a6700cc299463381ae5932283c6330a0d47ae0e791eaaecb1a7c05a82f8aec70fcc40a91fcae47094c1f9839ca8335064af2433386665c8abb0c31128f95d7e95988d50ea15d76302938eaeb705142a6575987c21d62babd2c107455d562a697538a1e4862b52c61b0c3e54d2aa0c24103f5209e092841b0a4610a44138542a773117c06a87768f8f038c04d442b88d24ee4aa096a483d311742d280950126121c139842b0f8e07a2ba8c4650972112a6fbcdf70a814dfe0d3937eae9f017c02e821900460462ba6c035024a1e12ba5d18703f907a611585a5039a07a2ba4c0db01765a049b742eb84d60bac9b757478aa615daba2c0dd0982068c9c957438d3e133aba0c2372e7f04ac3c2573d8cd21b1ab9dc12b0e4e151a003c02f103e1e140038424ae730384b82484b909613aa7fecffd08b64002ab0c6c12ac25bcc30c573781ce0722b9ac0e3094254f2b99c7b9036d5cc60bb967aae5f18bc31f82aeae5b037405d519984924662b95c07f00fa192ab94c07f09095c9e2e084bb088d5c96360926aae470cc40145543839e550ab90c4c12e3f0374285571d8d2211ec333864aada75b4c212571b8e3a4c5aa11c74928455c6634e840d0ed95c5e169971581b6468a247c46f091d5c4e91286b2a8af4f7c1949456ae23119422356d5826606fa17bd69501de5b52177c2f70c7e0bba57bc5670abe158c57b570f91b645d4a25570d879e2822b85c8d125ce16b2b84c523223d5c1e1e4839eae0b01c4049558b8ca2562ab81c6f32b995c0604796ff84ca0202b7ec68d0b9d5bee33185b0adf3163c0e056f786fe5b0c08556f58c1e5bce33685b4ac1b016cb0656f1852a192ab77c1cd041d5bb62518094add700bc22c92888f1f1e3c044569b80d25a6ab55c1630056034c09096aaadd312a428d84448913122469a56e7820207fab16c1a72c595b9623284bd08895b8e86d836121ad5b860b981beadbf162c0e156dda5121ef40dc56db86c227bab2fc0e32cbd0ade03396c8855b0ab431b82b6adb30cec1bd56d789425892b6ad18502155b4e4138540ada3172410e56cf88ce1122b66c1fb238207fa74cce99036d5b2e06f8092ad93033c2468088ad8f019c044530b824205d4985810cad8b092c03056c390121e9ab60c23d07115afe03280c301495af630196bb8cc61b12b5cd57b022d5ade03780d701295ad605c84072c995ace12291ba923b2474030439384960e4ab58c01700c15abe0e98338ad5b0054030434b86961bc2b55c03502ea4a2ab54c7190e2e1122b53c03908364f72b52c24b0c295a8e1aa91c2ad430d548e2569f80e601d432548658a8e21941c1569d858a028aaf9c2392be55a6e25580a4ad330604b4bc2bf01455a560c09516ad27106c2dc8436834306849e256278cd2589ab48c0d701255a3e06f8060896f12dc261864aad1b114420d8435084a208c41742df8cc64c62169c2d305be192aa5ec19f29795a2e291810c851709ec04542838506187c14552fb83724bec2a047838f065a26404837aa9af00b4092803508c6535a9acc4c726b15a1e117836106f55a16225844d00b2008405d5683844a07340f5568180f20b4c05d519981d24662b3fc2d70436007c05d567d805e116c944567b80d2028ab3cc1ab234559c6b38816902ca36da8cfc2af233e0ad2b3bc6430b32167c707809500ae03840ff82aeaa57148c70b487f90fe223298ec07724593afe062952a9ceb1ba439c4e0f8c864c721c0cebf1b963a5c73a8e0f046e00ac065812707014b469688c8f188a0fc457352d1a5a20fcc1fc8ab8acbb320c1f98c38aa6303146f8418f8ce6063c3ac531d856a54c41594ec98bc234aa763cec71d92116476d4e69acba4c74734400f801e079ab3ac0d72ce701bc05b56719c4e058c6e3566fa5121c9c4038382acdb156404a566b819659a60338086aa6316642cf9530aaaf0174aab566781aa031c6f8555f81ca557ab32c19b05f1598e099966181be0722a87c59b0b32092ca878614acbf128404a565d846208ac72b4ec788c2117476352e1839a4b82b2dc5592a79596606580d31b9d595e06287850f2e02940bb817b02fe3f2ab2ac015009a0252b29c3571b2959461238390ac9f00dc0198de6ac9b01bc05d51cfa39e0872b25c6c1277559260328df2ac8f4ba4775564580ae01541c9564380ba017c1c9562b821a586e9888540abff176c69b4a6d8bc2179c5365497a392013cb0a52e9a92e4ba2afdc12d2bfd3a6e3c980a28f1f1e3c0dc4e998f6e1e7c0854da186ea27ba0c7c555031d36562cc859f2c3512262ee85e11b41063e2448d95031e16642cd8d1f1a42177477544899b2a063c39183df07c20f1437486390c8216642cd86730bb2183cb15861508d21b2414f8311094e12243b683ed1a3e2fdc6908c8319c257ec5d44dc59d36) (q (ReplayFast.packedGroup 6 0x93c17e97d2a9730dd4a5c58c584c60c6ac61d6a525e547f64648625232a47f2c60c69f256d2c260a28b08b17f0cb41d258bd8e920f04377971c81f303e408e562588d25892957c3cf0eaa4abac3fc68d30fd5f862f397e0afaf1a5438d97d6b1771fcc1a158b98882175aa70c1a329c1523e1fd8593291d62de12391d6b16b10f420f58b3807a00ec0d658b1a9b6233ac57c833002562b61e69722b157094cba053fd88de1ab49fe84ac8157015c05593b4a90f233c46488b524ea521ac54d57b02395e66bcc885ab14f20541d258a585de08fc9da587f8cc661fac51c4690a15628633d9418a91f0834a47559784be565ab1bd6370749627e1ee91db0c6e574a9d8c109027e4a1c9d8854ab13b1d0c12997cf88de5f3ac4dc23f043d626610685bca32f18ac31391971199625e1f8832d02925f6ac4ac70124f9624e458850f2455624633d922a8f13196c3c4588fae56057ac46c59b0c1e3baac45d85d1ec154d61fb868904b254d2c44c6890eb9621e3449792b10b22d44368548b107192417a5881813a0be2c3fc5f70d8961f6345846f1131600e23a9802b0f71db434d8572b0f34be4088587789a212bac3ac663230d61ce33482b0b0e31a1c3ae586f8cd20aca2dfc6810b7d61b631283a2b0d7197ca45586991a6517a9c0d3810ea1619e12c83a29b3f179c6cf56038466580abafc3cb2ebd61962b48cf2b0c7193c44f567f847659fac30d24910dd519e1889466b0bf4494893872721fd61763e397bd0d91616e38e86f0b0b307741a1585788861c7c34b95ecb0ab234c9c85853816a0bbac28c5d90e5d613e06f955ab09b08342df584b8d2213d43635849a146405c0ba9062b08f143c96a5845901e2374ad65843a582153ac20c67b2e055d7ebaf88beb07f1a4c93c57718d265dc2c1ec7470d3a49e2c1dc3e521fd552e02c954a8aa305142a85819b0320f0ac1cc3b10c9560de27a983588f6129ac11c3dd30455fa6b9597e8b0675444aad5831888257b2c17d7d30fba21cac16c4092759569e38395a6b0571a542e752b78ce6063c95b5829afe20432c13c89710f5609633585b4b0471024bc45821809a00a2c0fc5930d0611d444f54a18b2652828c1c6630d8e460c2d8581d8d26105ac0dd69f0131606613183eab02f18a4370839cb02b1dbc3c6581387860efc19783eab02319b425354ed82121c4ca76818cb01f05d43c754af8e2652bac06c4172821602e1348407077d60261979794b00f1c5c2e7580588de227ac01c68b113d600601f80410bad1f4632482b0841f083c3e887a4afff1eac0a757fd88e6124a2dec6790bc21c0c2de57fb8c46124a3c7c0670196058c3c757f98bc21c0c39557f780aa58fa991c025004e4c8abfac4d5091d5fce4488dde8b4f196c2d357f18eea1e92b9ec68d2e795fbe2c98683113d5fb6013979aafd7153c31583a0afc719f4bf15639a4ea4654b1c57e981f6057abf3c05d00b61862bf2c64f0bce1ab240dc81b0f4d5f8e26a86acafc3564cacad5950d595e9e93a854ea8cf097cbd497a723d60aba163c7e3112e0b1c357820528cd5f7e2ec9472aeff0cc4bbf57dd8d2a1c6c2e857db8e8621b443988b5256618a41d248938866224c6ef577f84c25dfabecc267042e076abebc2050ba15f5607d8160a8c71c1ca3157d3810a198414357d180b6015418d57cf8cc2227abe6c24706355f2e131832f07b60f02a08c3db28215f2623a854ea7ab08349ea57c78caa4922be2c4092f8709a41df54cb8812532abe0c4730a9d5efeb4f8094a33f467c03882b4af7b038404d57bb8cfe1ababdac7170ba141f6bda907ca46f008491b57b9880e5e22bdbd01b02ce3c5abdacf3302c640dabd9c5d903ba16c2220c041088200a2bd8c23d04355ebe900854eaf5b038cb8253d98c7e190c32493d8af57092419252a380b24a8abd4c2b32d6e0bbabd3c2b32d6e5192bd2c4672f415e8e19a976b07855e86af58617230d4f5638186790bc216f49ea872aaf3f1a0c21988930b7d5e7633782990b695e6e2da95eb03f55e6644885beaf2f0c44908579584d2101c1e1462d88e618b444f92b310de457abc9d22b27c314549f088daaf2301c404c578f8cd21b22bc6c20d2f170da416393258fc61ff2989c68d0d8e4c94989540d84c25032bc4c26923b55e1e096811aaf0b1a4c18886690d8a0abc2ec81dd2f07195c37c85a8a87b11cca1e9416af0354341ad577f83e2076abbec13f245d5dee13182aeaef35dacab657778cca1d62bbac6590b22079412783d311321f548b852b1841a4ac4bb9c5dd25394c9e993932aaee3097c334864aaedf05243b187610c4a188c36c8550aedb119c222576b803e008c0ac53ab88e64eaabb4c6e30a9d56c600f8261233d3c8604283d31e414fee04c80732b614bce9fd92188a0b141497957678bb64a72bb1c3750e0e1caaa47c68b291d21960958864ab03182cac054e58b365392922c5932489487e239921ea8331944a0c556184925582b69c45b2da55a9e22896a6adef048cb7b53d78e1e4f5aa94c1292a51226e329889aa3ef11cc8fb51678e86459aba0c70d2ec5209e22a8826ae77118cba042f783020bda985c0ef26155a1e0909686ae071c04b81569980d25a62b93c19d2dbd59de3189676aa7f030ca9f5575819255d2abfc1272afd51de0789476ae470cb4b9155e58cf6) (ReplayFast.packedGroup 6 0x234c973883b0fb2224441587b12f0a33fc27d869123062ed412a8d330bba5e0c0f085a708463474239849302e225fc069928d02d905c638383790e5e04a40b8425584d2021435187490b32198cc1f846d092a124c22c85b5230e07740fa85d9050645c4a4880d50c4a095412880ed09de16ec427841b0ee55e16aa88ced0de619741ec874f11a20214237873d0b2649245da88d30f6252746479923065e05bc68e928d827204fc94655d98a2a4b52aa8c5532419460e1279773253a34cc2ec9182a51b5e545734ed7af063b5ca0b520db2461bcca4e8c8f2bb233b49468b6528225f2caee869108f6554490694171a654a36a4e8c8f3246576467686f30e0e520c46888912aa24a34349868d176a34ec94e97730bb24e3c699528d9a521bcca4188d30ef6232493a88cf1056234432f86670e7a4a346878cff2f0a15da946c5390b024a343945785865e1d24aeb8d3b0b26347423a854d249204e4bca8bb4aaa3233c41588d11122199c694949d191e0cbc3a487070e464cf427a869108f61b0c2ec82490e5214e468795d71a764a745da983f062a1664a3695510c295766694945111a22324469883b24ea1ec4aec8b6507b24a4c67f8b651a5234740e2935d32722b9aaecd45111a24b9c24383db28225f2c3348263233e07e469997852bb1648e379991f18060ca41eb98b10ea163ee379947eb077198c2da549da57a289cc7d8d4707a21bcc4bd8979065a1c1cc988b6532463504328874f11a2233c464889710564654990992f11061894c1d9937293a1abc395872908be03541bc8377060960eec7d8723307564fe2a98d28b27b34cc8bc8cecb2630f4432f874f11924654c98593b8cce156ac1dd2bd1a8e289c1e88395323e60eac9cc56b1a1d64de2ec94732fc9648e95e8a2731f6351c1e886f30ea223248ca9321176a50dc5739275065a64bc441839f04a60fb45b292c9016a33fcc9a8d1cb1f74af4513992316ca0f3412985591a3a33b40a288831026490cc7d5935828a581ac91d2bd144e648c40992430ab23474c7d8cecb247648c0c78555257a1d14513832d072a1c8ca1b932115ce2ed42ac8d1d028a0e7c1f697590716647cc9a9771259201ec05a904b26c2057ac9acced1a52350427091070a1212d4c605923a57a1d2cc918a26b26711cc68e593184a60f34441992f828a3472c1dc38b3075633e349825f0622633c159591b8cce646ac96c473113d64ae90a95f30ba121ae1fc886ab11b1664c46583f8e9260fabf6c66d2fd95e8e13697a2ad33031cb4c557588a655d2abfc1652afd630e38598c28b7f1c242df58378cce60da95bc745256d529632d94a4acaf00ccb2b54578df6515ac94c0570c31221632d94a503ca2212c93c5f7271d64963f9882b06865ecc397592387920f346018d472eb22d92c90c3ef153d647e1ba8c02b23b18bc3ac582b8e3660aac8dc5010d9118a64368873116a4acc31483a2b2334c845c252af8cbe4abac8bc109200d64560ea8220b2270f2c4f354018e365004c155911a47622aa294c039006a14a2c87c3f1074956ce02a850a891f134c24755ab8bce56ccad598e2b21706c484a58fda5564c82c78c56d135550de19683f1286d638e33e84d90d5962b625887e5a56a1f92c22d4172b7e5dca9e3c5d9278d4c861969320aa3f1644a8f95b2afcb34cc2f38d40aeab09641ce54618cfa1364bf252bda57a638cc22870707e6236c8ba923b0ab25d544e38a1314324d74c789461142e28542b589aaaeab0fcc19698ad2eaa2d5ac22d8452966638ac7dc1452551638ec8598e331f60f444e3990b31c60f2c1e888db0ef20fcc38389e731fa6436a0b8a1cb1fb1bcc8bc98fd1425642e5128d1b065a1c1c1f99754ac6f45d491d9636b2130dd46005665833a59926c7c6690d26363ac83c691099d641626c86b2afe3138432986b2af9f1a1cbe755b789a656da105c20b2fe1640e32e8657146152463489490ac570494b1544dd89ba12b2c80c037006a0dbab83c1452e0d601632e9804b1ff55a494e58fd8cba522ac7dc3cf31c563e63a1868904b2227abb1c6f72ec556c60f895b0b1ef13642565755828a2034baa58f5827a2c32ad9c6f52b6563ce068928ab1831d14c6058f18d0e630cc2398f111bd611ec2398c2aeab0e94312862b2ea963c636f989cb1df1bd432c85a8aeb319ccbac5845878a0fccc719845257a236c8ba944b31d763ac51258ed8d3e5192bb7c5390b0145de231878490d721ac8bb976eb1d7051468d58e984be1a4c18882f0b1cf4acc47188132486145490c86230a9d639632482f2b1c71c1c37991fcb1bf17846ef5845b08a1b4c1e2870731c6637c1f083f3138e639431286230aa22d5ac72c3f32432236c8ba944b028a2d5ac6fd8450dee6392c22c3c507e60cb438398450fe6637c1a2c3750689637e1e283f30e0e0cb4c7198e507c2271c5ab814531bd63961e283f3065a2fd495e89e711b6051474258e3878a636ec6d9722b1c32dd40a289d4b1bf20341cf57dbafb6153ac6ec1452f81636e95988e3257963663129218b1af1a1c60658d384a6634ac61c687243147f619683f32d4a1d3c8fe98c2b1ab097c17958d38cf65d02c68c6350c7a1b12c67d6b705e50a76146829d0c9563360b38f1eb197224494e443b8bfe1c7c346843b0b9d632621684aca96f0bf4a5b58c787a6))) (q (ReplayFast.packedGroup 6 0x1a0cad7418d90e61ed40c658cbb19621ba93fc70524fd57b634695ecb27f119c22358bb8b2262eabb0c6692ec164e61e88a26b26f1b0c36280e90a1564ce87485a5215964c6892992fa14605a47b0416d82da3112c91c5e70cfe0bf4a974b8d87fe2e32c77c3f731dd2aae1fb8aaab23f0ffc61b55af8bba56babc1d78306f563be1fe8c24af0717b41179782a80749d4a0158cf8a1e61c26fec12901a637f2c5dc65b249162b620083fd134d2e5e3438689172d2d0e1e68b42b133051491758598e16294ac2ac7e70ec5600e1fa83a0973b2e441f98b9caff7093c1c657f384b2600a8d3c3d1234d202e40590b08f8b1f144035799af3214aa591c5db16455f963868c40afab19ec3b148938bb6377a3f5c70f112517ae2f587eaaf835fcc43751fd8e1a47f2bc2c67f014252dc26c98aca2cf49d48ca9166ab8b1af432555bf8cce60fa381c7030ca21784ae245bd8ca216f4adf874caea7201c1bd56c5aea622c2a88c4752a21548e38095233129596e38a9354a70b197436c86cf270a4d3aae9c6fb26e9572eb9597d4ab27039419253eb90fa48bca34876324861b3c30d93eaaabb12ac80a555188d25b12a88c6872f2550a633d9792a797198404291f6a73b1364328858111961d32970c7010eb94a3626882fb0d914836369874ca307007c011815e859f08ec0ea82cf04313cb642384b292ff0894970497b8f461f3caae488580ca028a43fc29f2e71215614c95f28fef046c08a87192af507be09991c8838b0cdc1e1416d9a3a05b46a3949d191e07bc699866b038a574c60147f1865e1d2413497b907825cac0ac47ad81325e4413783c0838b05b46a3855902da351c0e285551a511dce00e872f80aa04122d3c0851e9107160b68d47293a323c0e285a689e7083469d41c599da1bdc1ba8329144e527464783d3010a13cc0ee83430fea1fdc41d87d90f624a4c8b88283038a33fc12782fb15ce48445da44f382da351c0f798251a6507be3a08a2702da351ca4e8c8f0b221bd40f7991f18060ca42aa8d2929862d941e981e509e60d0c2ec85dd0fea1fc469d883b2b4e145468794a719fe4a4c2ac8cec8ba71d049ae85152791169ea618b6489e70f4c44241ef82da351ca4e8c8f07ba1564676865908e6289c19785a10e9225f438387230b4e1554332872f027207bc1ad91a1020654345b29651049602142e98d3b0bba13cc2a645d3abae1a3468786c70a2a13448fb41ef8b4e527464785a1020207bc02b85d304c6572a2e9c723293a323c4be816d1a8e0f742ac85550cca1cbc02b85d30ee605640d291da8ee709bc0aa841723b5174e33283dd0e921a4cbdc976b02b207f40c7972a83df040c391949d191e25f40b68d470b420f742ac85550cca1cbc6948ced144e596c0e481ef04de01fc0aa91db15ce105c0d88693307e4adc6dc808516c907be0b68d4702061c8ca4e8c8f12fa16841ee85590aaa1994397965b020207746948ced065e1d2438381592f722ed4aa181ef00c2174c69d85dd2ee621fcc7745d3abae1a342ff8d0f0ba64d7428a8539085a4eca0f7c16d1a8e19946768a2712fa017c0fb8241048a07bc5b28029010a1dcc69d868d0ba61b1c21f850a8ee717741068f2c8e5f0cbc3a4956d2f960f0431f86430c9209bc378877303fa017c02b8241048a1b1c080850b00521cbc20f4773865e1d241e086430de209bc324863f2ada0d6c08181012a225434b288029083e017c12586c70a161cbe21e843f0e41169ea4e8c8f02da351c2d3813929b1169e383816d1a8e527464783dd065e156467686590b425f9495484f38dea21bc9e5886c89cb1dd43d6814e86f3199cbca86ef258a60fa0b6c16d144d09568b983d503ca62ec467417189ea1a44942416d8de6527464787490e4605b46a0865102e20de45b282630cea1d3412a88d119fe224483b8d3b0bc26264c469577176909560b68d410ca21bcc3a688cf0fe6234444b816d1a820de45b281710ca20954c71993e86f30f641bc442384d250a21bcc16d1a821944379874f119e20ac468889711224b9c0b88487293a323c3a4870706f25d8c601832f084634ccac985531a52638cae38d0f2d1a575c69d86790b75108ec9f866d2bd65bcc9c783791a821944379874f11a2225c391857d31c6571c67f8d0f2bae185c081835900b213cc0e4936486f317649c797e482e305b46a086510de633b49c888d110761f6444b81711a5213841bc8b6507b2021424983770c561764bf2917103ba16ca1bcc37919d905c60b88cec86ef5fec35641718afa05b46a086f3272223443ec883b0ca225ec4bc99331a3a0de45b283d9010a124c27284df02e21764bf286ab0b66077414141718de64e4446987b1119e20ac38387290e5605c41bb93870f0d0de63799391119e20ac3f988d125ce5274647870704aa5d8c3958c0306e20cbc1ed835b273a0774c778d3284ab05b437985d92fca64dc337991f180616c419483d730b105b6379949d191e1d24c91832f2aa233b40b68d3b04aa2d941ec95d71a1e51fc68e425599da0cbc3a497cb02723474aeb8d0f0a2a5f04921985482db5544c91949d191e16dc0b68b6507b65f2c3348263233e07740fc91af1a66633c2ee9783176a220442a977282db5544676865d241a15f4a4e8c8f32460cbc35186f312fa25ec4bc870707b202143a788d1119e) (q (ReplayFast.packedGroup 6 0x1fa2cdbc133336e0722cfdc0f1245967e61cc836713d967de0d38534b3eb04ccb9b59d580766752cb5c59b0b3a65aacf9c19d0385492e11d82d7249567c625087c6b3df019c0668086b3db22f439459eb83265b7acf4d74d0f2d4ae609b87c58b1607220d0c1ab048e0b6c1c49503081e0684be541e786fe1f140f3419983324ae2cf3c06f23c5679613f950ab3c70be4b0982f4b3c30fcc5ca59df9a2607945ab59dd818a03446f459d7847e66826ecd9d702ea05dc6ec59db807600fc17c59d986ce382ab09c59b0b3e08ec10e4871ac2600fc4385303a60638fa438c6390c86101c43896138dde584acebcdff03023782ceac59f0b3a01dcce9c0f300511e6e1d583e4860f1e6c18357abb35a5eaace8c59b0b3e673e11f821c9c4b06a4a3b4e218f6e06da6fdce211bf60d8c7125303a60638ea06dc92301b65862ce1d615009a5c12cdfc56128ed66a6cd48d40b327664c72559b5826e479acc9ce3b0b723942c9cc1a505f158feb1f8eeaae17195c37c970b282d599609a9992ac97166c2cf95f8ac7f39f42dc8ed4ac27266cbca55db803a597a06dd65301b5558e7758ecb0b4a39aaa87ce491ca1036e06d85991dd63b2c73585a51a65266e0a981552459248e0b68d4481b7092c06d96130712248c1ab899aa543323cc9c8d46933718c43ac8eb90c8618c46a399c3144e0ad41ec8b649247036c1259613332513ce8e185532c7d036e06d892309e61ba431c86410b3600f401d80411336133c29a89892542263a279c59b0b3e092c10e8e7d09e6036ca87860b0496475c18a8bb489e7166c279552d8c861bbcaed84109c0306941e044f389e6311206dc0db0c7218c42c486c881b7036c69449238b32166cab140db9246166c2cf824b043a18e432185991c020bc417c80db2a5a46c4a36956388d2592aa96c6390c860bc4bb296052cca51b2700c9230b36167c125821d0c72190c700952d0d820bcc0d589230c8618e42cd859f04960874700952d0d820bcc06e950f0c16558cb0784c10af1558e09896b1277954b6700946d2a5a66fa700c9230b36167c125821d0dd218e43218599277666b4ab1946d2cca46c2491cd290b36167c125821d0b3204d41c48923176a3804a368e7d08d20af49dd86c11d195f3664783ef1889248e760824b0822105c69481350712248c0c8955b2f965f34cd649238c86092ca878135071218c437785990b3651b423493bb0d820404cc98357055e0f04cda81553042248a700c6390b3218c42cd8e012776673c36480e72ab5673e2cc859b2776543c1c380e512fa5602700c0592ab5336612586e90b32166c9dd8e01337d2d3e66c8b8113b60f445a74cd9b39e33641ec8a10b39f0f3c6a359cd81c2672eb568092924766bc4919580b393092ccd059c78492659ace2c5990b3e668a72fce631b76123472f59c392fa190c3779615078264e464759c18aa6026acdfc6390c621b22754cdc71d52123475757cd8c7218c4be680e70d9160862cf859d304137766fd8ddd02f63872cdece391c7e0cfc72059bb8476492acdcd1f332e166de02c805732cd66d631c86310942617272cc22f04663962cd9c57f0a8166c611980d1061539267248e389d9f1c3c2e94d718cf219f46b84ec59d9e3b142468dccb35f39ac746827b1ba906560ca81c6b35b16642cd861380b2015c30959ab8b361674c9f59a9976a0bf45b259a78d563a32cd2c5990b3e0a64cd1c24103f94c7607b931cb0ef1a4cc3b59a188d2659accfc6370c7e1b12ccec47308ea336abe6c0e52f99666e328923e8b7f4a6491885beb3332e9c17e8b56b32f43c485c827b1ebd6066c0c83bcb32b19bc2fc85b0b16362c43a7599386aa0e22cc8d38b108a377acc7c51528351c0e3798702a51f1a44020803b08f64a3abe3d7c710dd663634392e0b3171a5438d9800b31311d4bc959878d2218d425a86c2b30b17f4c03598387ae658abfdc65f2ff561de334831125921b2404e9876b3030dd479f597f930600a25c8c095013619a4b4f4aa997220ffc1fe8aa897232e442008abeb2fb08cc6f15325a52e4c94166570786565c1aa15c3cd285562061029880b2f74bbc9025979826252f2cbbc3cf04a60fdc44ec689113965d693a86df25a965ce1c59100b2e3197c1ec874ea8ab0fc4a2a596f88ea57649be84b2b2db1bec9c358e78a2a639cb1b83a511b66362be4c5152f9165ae2328448b0c70bec177542d8daa1d3a902c70f2409482e0a2942ca2bb1644c3142c984b20b24905915cb2d323243a947558eaa0e8ac01d2b311aa1d4a24bc2593005124624b861d0921659e2cd85990c2954ce32e97fc913b2274cb386d52a65659e90c86cf113965961f995e4b2c719443a755ad8e1a56b2cb0c3cf0cbe094c40988d3028a1d3c36a83a2b2bf196437c874e8f1316443a182530f1110762eb85d1083a5db2caec4690c2d656eaa18219047a0d6acacc24503f9655e19a826d07856556b4f91e2b2a70d6c11e950cb2a3400c0bd8fb4a40b1a0c902594f8cba4f7aa0ed41d0a9965360f29170a4f71b8c36c83f7102a49eaca5d2ab2ea965262169520b28f179c2ee8d34b28b06c450c59438abe3432ca0c56319dd25fe01b897ea93f1d0ca4f52858d1e4a128bdc14922f61b8c2a557698a2a05242a7418d831a153aa4fc14908ea5fcc408886f2ed2527aad7c7050866) (ReplayFast.packedGroup 6 0x834902462d8e8218b297cc6650d1e1b1295cc3f70aa309642a85273a69e1b648b2517d865654d244ec3f7113945ee3469984913b096444e418987ee06228b6c3291bc13e4693e8f218fce563a772c67b07fe506274cc67b0d5d3a1e37c947e9c930bec9084e458e2e17f43994e31a4764d3a709c163214137ee17a91ed05dd37de23997929beb0dd419483429be700d49cb4df183ca3b5a6f5d16d22fa66326f4c6d924f937968ad98949bc316449804dcf83ca3c826e6c5152b4136d6953862b22f5369e0a486f31b0319749d54c27a56e0f8a5f0d0211f223f6a590d6090a95279637995c6810f01940618087110920ce24c86be8f9b00fc01d86490c7a0be23e5c153066e5e523dfc1852cf508468f69465043107a65da81a187f22e520ccc0c92dd504be0ba81211d3103f697c81b6813f1d143a483e4808b0a44a074043831e156a009ce190026010c2c68045008667c40c78043008a0126250855a8087004c02280430182012400e8095026603f2024c13301821bbc2cc859f0092041404f950906b60a7cbde80fd8aa6072204fd6671bd2032474340438026030495c4013808a36940608ecb0dd2190c37785990b3e04bc0cc8e1d01de004c72680c901aa378471e803b00de492c02496812a12679c71d82731c7239041e080fd1c9e010c12391d703d239446f284671c8a392c29a839906ce148c61340439c8266f49818be107a22792009cda50332387407780132bb60112009cda51c3a01142cc859f0092378406380691c7a5424cee8e392c2668ac7658da51c96106c7288043008e00bc71d9993039a004c3b888330f9a5a4c04f8210833336940cc8e4d2e6a01120cccda5034104be6d2812f033239340d0c0c933aa37820ccc0452e6a04be0228da50b32167c0cc81a1009237840638e3d2a126774a87812f031e67c2097d9dd345604ba0d0c0452bb606666d28e1d008a030432186ef1c9a032406a8de11c7a492cb4099e71c76063c72083c11bca39141b38399185d03f66d28e39249638ec0e680c10dde0cec1ad80fd2a161efc3e581a11c8904be70e8dd90b32166c2cf8b211b4e06b445c99928093167c2ce9484808b04bc0228199019a030c6f48da51c7a030402441999b6a36f4cb58da50b32166ccee81992c2637346ff8e4f1ca2664c72585231b02594c7244dcdb3ba04dc9ad9650833336d4cee8dbd32d6011409780c31b4a584c0cc99f50dd21ce471f859b1c9e3944cc9872718dd0666b0993030266066470c83631cf90666b098deb033237ea6dec6e91b7a14d26dac045025e030c0678da5018239346f8804982666862022c12f019e369437480450a6a1574b888dcc808b04bc6d28db51b9e0124022858d1bfd01262c68e4e808b15f406680c31b4a01140248ecb0b1a378471e8e4b33ba492c20d8523332637dc21c4dcf825e033c6d28dcd8b1639326dac12f0186033c2cd859d32d611342658df0825f04bc6d2858b1b7104be0978dcd1b4a36e46da819b1b6603246e7996b1b7b1194b074dbb818207226dbc133038136d60978dcd0b3616746db996b1b6a11326dbc12f1b9a36946dc859b0b3a49cc223960f1b6b132c6e780c91b6504be6da8df3025e373c0648db31b4a36e4060819b2da904be6d28db91d96106c6da8045009236ec6d980c71b8267746e993791b6e03bc097810d0f4a209421c85b9344d36ee6d28db9018204cc0cd96f89b4b012476580cb018a67646d296591b6667749258dd31b7a68446e6841b0b7236ec6da97451b6e03bc0ba8df508725594b1e4df5b42237346f9c5231ba136ee0658da5018a36cc01d931d1b4a032ccec80c51b66492c6de965933ba374cd088dcd0b72190c377859b1b6e36ec6e383c1190e0e646f94dbb9b4a032ccec80c51b66492c6de965933ba374cd088dcd0b723b2c2cc859b334a36ec2d28d2a9be7372c6f3c2db26fd36966d2952b007601bcb0a92d301a6369470999d92a56492c73c99e71d5e030432186ef1c620f040b28de533f23af26f2c06f1dc91f2e022804701820d9c3e54da5b3b2584c0629a29345637bc76599d933ba37d42cf85992a1237942d286e90b36379c2dc8df3345a1ccc6d25a2d848e1c8ca864df39be637d437485990b361ce46f587271b4968ae25c9710b42312f4b8858e78e1a0cb4c7357118b361674b8859dd88d2684221ac41b0869083e107810ab3b3034406999dd33b23a1cd14c06f2cbd689eb098dbc9dcb0b6c7725a258f024bc4b635a2382e65702b63c1632d8d6886b0c9966b43f140ccd659fb8a461502969c03d33f513ae22f84eb25a61502d0ec1753435676606880cb1b81385609481211c2954c629187869cef00e401b8e769d3b049c74e552b81a654c2772c1ab016d3a5e772952b1da537ee73799d91d2d35ee5298d7b18b232d40a28dfab43703bcb15563586b258d2d0cc19b038d685e31c85990c62166c30799c70d9168563619646afc3193cbf05a1382664b729bcc58d26f106560cf9476825f039c0c281811b9636d42c6812f032968462cc859b34215cfe22a973eb4231b0497b5a0f879e1d3a245c6570df2122acd3ceeb334e3b7ad06c04f0391682e1178786b4131be4ae85a078d025732d02c0df038154e6a3b8534a6f304cc0c99378810f54e40435a038dd2680601e80410a69521601d9484b3ff0ac41f559fd8582))))) (q (q (q (ReplayFast.packedGroup 6 0x24ee3a2868d0cca192a497c4690a2523de2e391ae91df1604c1386ac91cf4d740a29756911311ecaf4488185fa5eea41fc741325911f623e841e9073041401181fa8feb0d8c09747b1805600bc7ad8f430e4e3d622d6c66d0e92192c910826f2fda00a22d5c65129de624224ac02b005a00bc47b88ef11ce11cc33082530512491c24a43418c061b0a06bc7dd12ce25bc06b89530b5a25cc2d5896b0ab25ddc3a28719005e3b2c4a6934306821bc49aa83490fea259449792e70cb268fa2d5c5ad12e61d1406b895312be16ac2ac894d123e20e43f98341878a1c640178ecb005a4d0c378837106920c9c1a0892e8b5746743ac89650ce216ac4a645ad81ae254c4af802b005a00bc4ac85ad12d61944b858965107e25349c785d911d2695c3a988d111a6225c3d898e302de253c09f856b121120fe328802b2992138441d88d12b1e1b4c8fb45ad805a00bcb8585af12c9035e4af80d712ca00b4017883f129a19642d5896b348a25ccbbb83c5110216b4d1f892f2baa23a44ac9639127522064a691f5110116ae2d58889123d20fe016802f0ab25c2c4b940d792be035c4b9883f12f2596c4b59a410ab22532d20c91f106a47d693a935d12b1247e015802f348120fe340855912b237dc4a640d792b220fc06b894d299247d49ae40d78e8e1c3c0178ecb0cda695c9c785af2de617644b586790ca21d4c6e688d1129e224444b847b0d3616ec356864b085a134426784a700de035c14a8092907f145438789790d025e4ca01861d1192695c3a947ddb49a2564015802d11d269144b29a570aa6253432e94c9107e20ec3d987dd11a205bc9ef8139027e0514497890912760cbcbe59795123e24941278288a9931974a645a5791d20f141eb83d107b224bc49d891f03f245e4131866f233e5f2ad2ac7150e6d694e3019472b4a30e148eb5a4f84860e22d26c55512e5692e33493492b024c622d5c64f0b55692638a9718a463377c9189376a4bf042492f919ab1cb6394ba15a47865251baa97c2fb2a5d52361fe948cb48b00b4017970aa99300ac01794c8b4870f4424b45ab805a00bc2ed85aab48313842485a3f805a00bc37e85acb3df1b8c1d156398daa1b4c015814502de58e43d7532f8fb20a0a1a3c347265e0a22b61c66f04c60f6cbe581f922f2467a8e3c18302460d8427596c3238d54ae079952aa6130334113930933dd68f610f822100be009c2235a3b8e92056aa98c1252a61688634496c4831b02840c6548d841a688294ac27d25290c2e091948d06153c9613e82791e492dbe0918854968f2d1c5b783d1139568e6cac873ab46f3d4413d90b4b03b1a3cc0e4b9d973a0ff41fb8c2cb46b1d1cc2d5a338dda0cdc19a82632921688690292313185683e10f9445047e1ceacc1d38d0a954c6e98d818702fe3f92275c1230215029e0928523095613aa045c06501861e443cb884f0116029c17e84ec9bfb117c6fe51a7828a469ab8ad7152a8504be077812eae7f00e4b9f57fb8e7a5fea164c3f50591648e379992292ff00b44bf55af8dea56bab62c70b2d895fce3a097f284ab1bec12a53b18e264ec29ecc64727b1583e26a960e88471d242114199806606620d0c401034160162349a20afeb197cd07441d8c7a107293dc6fb33051fae344927a8b7b1a0c3f544838de616f221ac451086902ce24180b2addf0894b775731818a5cc2442c0c311095f3e09a873aaf53097cbd454578e7a515a8fdd72b23f54ec628a93b0a90f1d04a4353d98c6e4f62958c7112561137633e84dcaebf1cf4c0256a78e7e5f3aad3c6fb2ebd558637b95a6a8c71bdca3153d588d2558242ac02f2d4d003632997f4800f0d6442a4005891a001c3c88089000a00349ea5a31891a599a4f5c3d907aa27aad17d50107b20f5c599538187a24e02d16c7190de150de1e89436892f04f424b5a298292352c95358018e3e6002d13c62f0c6a133a456c041007a22b2d12c129024e1cb20e3c04f009a071a9bed35d26fa4e2ab39c171267a13d4333847b0d2216742cd96cf099e60dcaf4967306225a02d0cd49d15c55c568d787170bfa363c9aa91d2854f0a4c15391d1899a131c3254ebd8262045408d85312af5372e7658dcb091a3af28bdd251099a5c522ffc66722f64cac2cd850723e2577c2ff82cf23a21afa88ac601222968460159a24b3f305d408659e79e923d8c3938f60aa0354044f359d98836114421453e5826a4f92145c48d051566f601580c30eed206e06580d31ebd100e085881b0805664e26580b8b30b1d5c9b257d78e920cbcaeb571188665482b7cc05900ae185ab63c7050cfa10cc2f088458b76211425653cd816a1a7c20393ccaccf032cb6355ab8c9e1c1429c95aaa7fb19f444b884709aa4ff2b2cc82b260a1c1c1ba976306d21764beb560f88de19f4256560989c24d7493a88772edd4b161e3832b03ca1bf446787f3068d49e637692c524f1576e010802502bd551606e9544ab8f116c21255358cea099404782b0aa57068c0ab550f96322af41f98acaa90b049408640b384d602cc0404ca189c21354650541990264acc92188d50a9e18743a945b18cc6180c2d84e1f807a387a2ffc6670d1a13fc2ff86c2a7ab00bc246845927b94eae32484a6a72f1bdc9ea537f8a7244229bcd0df1e7a09fc856531d8a72418a8b0c6fd22c14c0e38285d2a603) (q (ReplayFast.packedGroup 6 0x4d0c509825b942e4d7450c4147944227bcd379407350619943ac83c534e60c9c511814704b6156450c8149073e204c921854d08e6284a12dc6650eb20f14193855904b626942b789ca84b7094c1ce881324862864509935d3509051e3328759078a69bcd39832728a615643838495028e6a1c50c414790de21b44399305256664041ce944b2eaa187c312825304b609744e8814713916a1eaec9a85935615b450b5453943211d40a49453073d501e3328759078a69bcd39875b280e5274c6d89d6a80f1d641e28327138627ec1298701280e0e72d41c9ff293a2a12d40c2b9081d1ff610684330ff9572632f824f0e7a11d434595c9113e21bc46892d50da6520aae4c6df0da25722c8ed91d0ed969ce1979a73140169fe3f39482b4fb4e3c50e529b89b219f423a84ad2536563ad3dc8a931c569e64f783ef13bd5e96bd2860eb4ef48e42535a73b4e61bacd3b89ef07de5c644ef5a7793de0fcc5135a75823206b2d39da6f34e326ac1f889eeb4df0cbc5005a6d869a47129d9c51527665762d35c71b262d50b61e782530cbe50b41ce571fae3e6632d14c473345169a64388422a78f194c44b93c70d59699e64688a31885699691c9220b4c7154c50959778ad62852ba0c25f0b3219bc32552798dde49e2ad6d19522b60cb41f995aca8e3197ccbb532584a60f3cba05297a8e2498a796c0f329c51ff6050868b252e4c943fe862b1e5969860e881fab437117cd0d5a5f8c8218e42675a5d80ee01f417a5a5b8082119cb1752fb82524bead2cc7e72721695e33d984cb25b1a7cc965a4d828a0e8c96088b0b307007ccc141d783ae0872d22c3ef13fd69060a28b20b47f05145664b09827e688252cc25308e614542a4886f14b2164c3708b0914cd689612c88e6b3df008c0824c578e1a1c243858c56b13b06b405a8570aeaf15fc8304d6789c24f2a584c1452eae637252cc2530cc2627441f8d66936b28244da8b091595282652c8a09027e32ea52cc13d02922962cf0d089221215fc88358d78cf6635acedc25311cd660e00e8338b2cb0964ba0594d807e08fc030592d816a4ed2c5fd7bb11b64a62939c8df2fa9277641d923b0ef65c3a41ec3a124861dec41e92732e1e27728c9d1932fa9074e0e982009e4b094cc5f4f239e4a3c8ac6cc4e109a6290a51fca69145e135451f48cd865a094c466550f87fa277a650c7130ba52f56a8783f917a915162918544993309fc2d28b5a992f325c64c8cc6992f328464b84d91921621682090610d564192791d0b304f63d32636c0b52bf918b61e6862c97ab31b41f88cca97073ef44428f5e955b18dc31799da953b2a745c1840115592a761fe83ff15392e6e017802d00563c8a5c7cb8f199631b41f78bd4971f2e3c5cd83fd18512e3e1fb83f3171d61d68d481dab09b0514c495827828a1b3ab58c025004e0ce2b56d6ad2d62057ac0ac1450fe918b612986610c5917d62d2845d0be95ffe172935f0c955eee8ba923b028a5d6c2a5862b33dd274e94e89d2af5f18743698548ae3f23843bd918aa9f71384a7d51fd8df60f2c8fe517d879245f29f5c3f902924faab87c4730ca6138444d854ca9d353a480348cb8b0e232c3a9570b8866568ead1886ea9435c3ccb245bb80aa0e2228ec705241220aca5085bb0a3a1ca2b76c68530995af623984e1257704fc0d892bb0a9959a61ba87070e5958e63a097aea8730174a1c55e9a02a123478355b789fa0c540569a270d915326a0188c8a9830cac6f054bb8bee61d28fbc53924fe17848fb54b5897215c213cc279067e2cca5ebc6810cf62f5aa56c3552bf550ae0658163025d507e1ad833104314c46b4f96ec8a8b04942a2931129094fe61e0956d0dde0cdca48489b8b0e058cbfe448f8b2610cc44d4147908e20ecadb848f231e4d2c20d80c3010e59a40a39814a70315a45d252c3a94a2e128fbc0d30e5a1ca4d12941e91df19f426c88eea3eb188c31098849e8763bccf08b8a82a303bc0c0815092f7339c17e8ba08d9f4fe41d0420f8d9e1b64cc1400b87421d843b1924329750026113897b0f2e028c004800b041d31ce0be8361022125e61b3852a92d70fdca6e48a184820d6a3edc465097a5c7a1d2c32d028a0e921d0c8a112f239144bc8c731e860f1445088e124ae1f6c39f855919ca287c1d094c32baa2d745fd896b0dfe1c6490c8d07187a189433b851526ba0ca4be9886d1bc20becb5e8d2a92d7238492b87db23ea48643129355329a34aa1d0c8e124ae321c4b583a0a3eb1c3461e497998e62384bea8813144225e45af94c32eb23224b838bfc92f331cc47097d51442156467392571a6a3d0c1e288a10fb6204c33091f5010a47dc90c89790c4a0a240ee81e51a5a17e490a4f4398e623847a151f7828a50aa8fac8e12faa52b27a1d7d52eee3d0a1d0c8e110260e7c37183a09eb31b8c1cf48a191c2531c4508c4098e72384a638c7311a61d843b188a10d9e186c3a68c7498e72384bea88d323ea47dc961926f0ec21d8c367861b0e9a3d6463952c391c253028fbc8e1114147d647088a111c21d8c47088d30c3647d4a5a8760a3eb238492b8c709eb3316c9568c4e9e87228461f4979a58632224b5cc87028a287a4b3c3df12cb11ec0b8933d0492257eaf4831a8db75ddc69c43a196420e8436d98d8929f04ac3c14795affe1e524a6c1452701) (ReplayFast.packedGroup 6 0x6c348a25af9b5f26a52d87c1f30b696a7e06480d51f516a56d879a9eafff5ffc8d14fa5819a3e92af4d5e9201142a6117822921513e36d4a8f8cb62f117422b9138b62b135450a5b13a846056ad88c3cd07a22d8ad87d01521a20d8c8835951b2a24242af0c3572bc16a46d4890a4b61b26948855abd8ed26af2d85c0c501963bead84c01f339d4416987910518016c1e06780d501923bca004d0831f366c047f2800920f16c160aa833500511ff61fd87fcb5636ac48505b03a6fa31ead80d0891fca0d8c83c4f67a57e3d9a0eac1d504314f4623d97429bbb4f44a904dd99bb23772d4ac0d135296bfe33a82b2a28b442c87a91512296451480c812301aa2152d7ec121024e3fe2d7dc6ab22653d6e33a826105613a6e74d8f5ab53f43c48689107202a3ef4063812300113e5e1b3836322013e1e8038fef06be3fe27bacf971eea05dcd4f4f759f0e05d47ba5aa3b5463382d7ccfbd20c2060480a5af785b64942d7ad4b30ab56bce8dc988502ea6a94d5a86ab20316bc64348a8e9f273e4c8158fe5030642529f9cf3d1ec61aac7af4f939f26416c0be8fd29f2705e49f94f8384664a2a7b8cf931f0605dc0ba8f70b5df0a7cbde5ab3b5663f847c5817b1fa56bb6c9990f49fc305dc0ba8f769f2f3f847cb8181204d6ad6d5a9040b5d7604c1f351b9a372420ad74d7590ab55bc6ab696f0b5cf129c2ad5093a1263f840c19026a5574aacac85ad782466b5a04bc071012d4eae31b93aab5cb11fc04047ad865e1eb2d71c6790cfa2902d70cc7b079a2d4205dc26f01756b7e91c9ac2b5bb0eac1f359e38c86678ad6dc9c705fa277ac01d803286d6b663a380fb2fd2102c0ac5ad786c60022805c03520156b5601c80351fbd3cde017802b1e6d4ca61509328b5a726acd68cac307a22b92d67cac30362320a6d0ca231b42279ad66c3c907ae32329b1c10126c567b61ac82b0b1b34724c0c83e4856b18c432182b4a86703ec1d5988e85470a44151864a94fb18c432182b291671bdc45999ec94db1a8c5364a3f8d4628fcc6c84d9145129b65368a7c85270a4ca195aabb5562d82966c3f925996aae59e949d168944b6d558b609ae319ec6b85013a02644b2b78d7c504315b8e92e84cea20b4c3c1e38b62a02744141b09012a2435b8c7f850c39fea43dc1b390c285530aa4b7847d18c6a1f4288cd0b32242169488c5acb97e213645fb5ac98ca2193c6985ac7990e176c6425ac597460bf45a95ac3883e00a2d4bcfdd19f9658e13b82bb010d56f632895bd276b1beccb14f1bac122d4278bcf171e35402e01c9a969eaf00e401a900a9d934ed47648d2e82c315b40b04f379eae3cdad60c2db081d6afe01b80351fa93c5e0688f169e373c5c06a80cd1e356af61da86f0b5432a7c17e8a8e9edf2e945d0960917612c8e26c84e119b52c6e5918b1f0bc22c6a5f0cf6f17c12c8e2f38b22a6474c8c22355ff80d23882991c59d26454ed62f395fea3d3060c80f4fcdabe647048f44f69806a3da27c1cf8302f63f327f6dab915b53f0e01a8fec9d37034474d4f678d3a4ed25f0cbe11ece3de40c38fc29eb73d6c74d5879824261e40db59bd874e1bc2835c22d046641aa7adc0d535413d5e7ad86ab1ead3a2601685a508ba3a22a8dd9bd0f26546a7f6c039006e3fb27b4c03700663da211dc03f04760182d5dcfad02fa3daad5bd0831f5205ec7f95ab5a10605d47f9531ba6363edc84a817b200d59be11b966eb55f033c0698f1e9037206c0678f1e9b3f367c692551581a65452d18d0411e7a68c48744f6f9ece3dbc0bf817d1ec90dfe1b1837e9f4b030c0678fa49e2f3c5c06580d31e713c5e78b80cf20fd3e36d578f8d01863c5a77ccef9356e6ad2d5cc4e109b22ba2d5bc0cf01923bc2d5acf1b01863e5a77cc0cb01a6031477c5ab3a0563e6c0c08fe4b5633ef40bd9014aa2b03147de4e9baa2a3a6c7d24d9f8bc2367ad57c0cb018a3bcad56ca9f174e2e945d685bd174552ae34d856f295525ee4bd8b50b5570bf45d85aa9815a03aad53c92905fa2482d52d061214205d480a536f84d64dbc1795aa389aa33cad50c0c71f2d137e26f84e719c16a7e0bd8fd0b53b1c7c8d75a9b82ee5afad4cc27b16b56a5e0198f72b52b031c0668ef0aa6300d4a985a9396b60bf45d55a91a03205ec7e04e21814a1e4c7105a8f96b20bf45d4566f88c659ba8e3c0ef238d6a367a18bb4b51700bc9ee498b8a46262ad44c7470ae96a1e3188641094d55ce255969b205355cc21a4089819e1ddc3c287930f225afc26980889e3b3c740b39028b50b0d443785a37a18a089c86c52fd836e4bf4051590181e6623abaad7bd012619b4b4f56878b12127ca1c480384760862007c22f06c25a1c40088030f3e1f04007810aa4bf1c2c92f4b8d88022e32a49c71f0a69514ebea98951551512ea4992e09edf3f2c810817b1f013d9e7b7818502f2060c7b34f6f97c205dc0ba8f6e80130afc0045407940226ac0a48a18a6f30b041b3800886a7162cd2a81370e2a070c9bc862f0d1e1a543ac83530392184c3995379833a1db29b9cf61091a450a4d2c22f046642b2002c459000921a69bc9373346d204e87890b9220e09e48914353a30e04dc2da83532c2d125695e8a80873f14e443495d8828f5d642aa814734de69cc1938a21138e5ddc12983c506920e7440992430ab2))) (q (ReplayFast.packedGroup 6 0x1a477d418580d20614cfe5ba3b746031c0618f08b7473dec0668eeeb74309acd725b9faada0efc1379adeb73b06847a18ae6b7371334b8b5b99844e0c12dcbc7310de16c3e31b863f0d8d639e8158f9b030a4252802d01d030a42127e8cfd102f205d48024fd1a0ae05f47e855ff82ee57faa15d01728563d8283ac6bf0a1113ae1b084ea96f301c4d864b4ba0ea2de41ec83d116952de65bc83cd19915c360cf9268a10f1be4c504d5b9bee356a840c14531cd19be3379b0ea0eb29acb8689d097ab2f546658acb07fe30a2836c12520d9128e07184a30f8d41b60958fd69f4f00bc016906c9f333e9c8408f99210e3f8cd6b9074b72b09248dd93d1063d128ea0784a2b727034c0975765abe66984bb25b9182524a2adc7ca0b14fe0f3c4ea45cb8b961a824ffc9df315a27fadbcc70b0e1a27ca66adb7919a95d06328865513b1307e34f974093d3307c4f48a7f0796282ac94c0593251335661f8cd5164d2fb65a683d517d93e9edc780d1018a3e9adc7d081018e3e62710c0c51c4159be095966eb71b315c3b049ff93820fec4ff5b8ba962283270bc65f1c2d6e2610b82f2955708f40ea43f987f22aac56854b18de652c2555c401173d0fe61fc8aaaabc718dc179472b8e02578c3954c558e161c3462a5b8788e650a2dc2c5150d9d6e0edbd8bfd24862384c4854c18e865302dc0c67b31256dfec698c34aa0f5414a838b32b6fb0f245f84d4b9a965252dbdcbf526ba2fba497c613125d6de664483f915c16dde1f989eeab9b195cae65b759a4e286cdb9c3d717ed6dc6d178a2516c60f4c6005b11b6e26c445a283d919196dc650089c7079e2892db7d5810e656db6d2891c2b6d7140c27f8060ab670174ad95b6984825d2a2fac2310be96d9e29c8c8aa76f53349db5b659a4e2d641ec8a1aabff0314aff523da47a5742db1c6f92b996d86be581a528216d7e97698e718856d763868c34b6b76d5c6924da39a4e320c1e58bf69953368c6644c9b9952134c64d52618cd2498231ec6350c7a1b22730cecb1d1221547305b59aa6a6b7ad9ac69109ea6cd499e4495892a34f262ed49d18b96d5e61c949d19056d56633949d19891256505849513f16d4e64481451a2d6d4669e8c3f06ea2ff2da7c08f35bd686655c9a1915856d365008a23257a27bada5c923190230dc95e8d18b66f128c3644da3b66e368ada4c66d2f356d1e31c8631342e1b0ada2c68f2f1d6d0e80790190b723fbada0c7d105620994d6158a58d2662943624fc79f8e3df40bd901ca7834f04b345b3f951e6cfc55781e515b93b4e765845d08a23b4ad9fcae515c62b7456f9b3d8bba3b5aa2ec7010dee528c1ba945cb6773224a4e8c3eb67330cc1ba8bf0b66f4af46354edb8cce3b6a000c45109560002d9ad717099d6cce20b83c2b6630cdc1d69490b65f101c18e431586260c540305b2d80a2013418d52cf862e4b3ad95c3f3187d612ea408c42af5f1d4cbd78750a79f1cfc38493cf2531567e24c86c8a303199cc254edbaae21b22763d3370cae5fcc4684e51a47a46043a84e338cd6567a5f2c32d06562f9270bc65716b52be630f93de95df2bbc2698af89ba73b1c7288edb1ba638ccb558e16acbb59746945b29813e66f41f25b278ca22272941cb1b3639489e32892272b350b76328928285a30b4416e864ab64b1844c6094ccb63b40648529b1d20c95c4e32897132b3562362cc859b0d4629b4c465a8db35e271a9a3d347057a0b047d04183b51a6c940c181851eed6c967c581871fa56a367db90070302416abe6cf432f9a6a32d91c41b08a210e2812c453251507660ec80289fbf08ccd1b4fcf8d3e10427cacf9b214240ac84d95732139221e5618aaf15ce2b7c4438a9e9f0b3dcc7ca8fdf030240927b9cf731f0a05ec7e74f7382ee05d47b940018a661e1400087770f2e20b405284351f715ffe24f97feb64304840db5b1f81de03f408659f981de67e26fcce371caa386c75f8df8b63b3afc7e049a9937a27044d492bd134d68ce3779a32800b033c0024dfd8afe37f2a22d44536396c160a99b04b03f1d04c0f592187e26482466c3f11199681603f815eab6f1a4cadb4c73824231ca440c655110154ae03b952aa7cb03d49f259f9824267e2bcfc65131c50b8e387979e80f301e417159e38c72678ac92c133340924ee2cd893ab16b1204c5a42c78cfe0b1ac58c66b32495e0e37d98b086fb5e0c1be43778ca60ddaa8fc6f52a3d21163418844b423032cd0841e7845e079ac18c71f306162e638f98b8a05b3c4c13d902c85970fec1655afba0f23fbc0bd8fa0b47b6bec8975883a59a31120f4c18b02b506860f481a107ea323ab46d09d2d1a426aacac3ab0821488e1f09680a39b15ac28449c593ae271495e89c2a0f7039c288506ba1ca3fcc1b090d8a0d31724d1e418b8e92062a001c0032c7900268418f9b018e00220a8c06902a12dbe84490831fca427484d823316dd31de34f98832e8516a6aca85a897bb41ac834822f20f50b8e17191cc973b2e745ee8cd707de31da5eecb9d17b902e605c96752d6e5a0423d98c0861f486c9118e9885e318bc31b82f0861b0c3c1868060b0831944c205b1daa860884198835ab6370ed42095aa396a22d549ae8b5696472c8cd515589ab121acad8cc64f0caa2d6aa93ca1309c2286a987d30f2a4d6c36079815ea28b) (q (ReplayFast.packedGroup 6 0x34345e88d791966358c1e88e5097a319445e88cad247e32725e8c3d117a23944629870d2d492f461e88c4b1ac20fcc386814517a107e60fc97ef1a8d5fe6daa8d9aafdf4a846a08cff0ca25fae6e68d1c83f307e464698eb36be346ab81c75d28d3236c91d92f399fa5f2468d41f983f2322433d921ba456236c91d8e8598fa576464041f983f23a1469e998f1a2d3a161e886510cf66134b818d1897a3194433d921b25e6236c36a8e8483f32f441e881f907e630dc8b5d5d10daa69320fcc3d128d233c49bb916b11b645d43bc942d266e566c0fc4d9799be502c68941f9b1c2365c0fc9994a8d31c2c0a2946897a31c2c5e896a587e60cb41e895adab5a5a94cb44bd197a230daa31c3d10ca2486c44e941591b61de4a0a4ec78a2a0514c6e97c886db147c1b64bd18e160514c26947b31ad2c8e2c88ec694b3286c2a8cbd10aa229642058b23266a69acaea8d250ade340c6908d1117ee30e4bf585930e821454a314b2397a215bcbfc97ef0aa234942ac8d111a4633cc6818d21333a2c8cb635463a8c621b2bfccbd10aa23444681871b0d2a348c67985592bb24e3467057ef97a2154452c840b266215bca6192bf1a221d046918cf31a422ea45ac97eb08ea195412797ef10dd29665e8856f14b2320a977c311259263a4bb896b7235e1f4252ccbd10aa24bbcc2186651a0633cc6888d212ff21a0c23a8515028a10342ac87590a9e0f14437884730ee2962c21da6b081a5fe6bfc8d02a5df4bbc2b78bd0a5df340c6418bd130863444c428d251a46051428a8d2119e611d497758858e2a5c64bfc52ef8a9e4bbcc6f58439a062f442b78bd10aa21c6c34a8d231906344467981450a2a11d42a7886f27fa156467057f9990634446798c391752051428a84753086228a9c6d3fd10dd15466938bd10aa2102cded8bd1310a154420593351a4a1bcc2b7938c8aa32f442b78bd1310a6ecc2a886f3271b34449c697ea8aa3349499a856f07da10342a857eb9a0657646795659865259627accf592fd548060a287550c3a153228ec51524024b521aed7f906ba1472c42cd231a4e6ee45e8840b310a6f6edba941136c962163288bd10ade6212ddcdbb91a4d1d563a788c924ea05142a6854b0c561b8c3aa5bb997a26ecc2b78d230ca262166818d111b9a33cac34d3cd042e5392bd3c6972f69519e3758736a8af18a42a74bd197a2286a9abc71328ad48069219868a1031bec1eb874f28ae232431397a697a32f446944e4990e2101cadf87cd06f11f5e32d81e502e24cf42ec82fb0fae529262ac47524025762603c59328ad2f4e37d8d8097a3301c2ac8bd1180e199c5e98c5521020cbc3a4935736ca519c43882692f2a5c74724546797521a24ded535798aa5044b6183ed37ba1d82603cbd32102156c1ee97b9180d392609c8d0319e6573cdef4d5b8cca259cbbb4bd397a615648408d5b180e2fdc6818b5937723444670870b0a2a0f4c3128687280633cc3ea8e489ab72f445e9866521020f7c603840728cd301e5d4868937712f4e5e8908117a60fac2ad8c07182b21c43e584072b7e57bc3e69238980f349cdba8c0697a72f4c5e8908136ea30546038d26982b19a413184070d260c449ab9279303204e4c424c079a061c2cdf188c90ea6517c30d8c1497a74204dba8bd137ce301c6bf8bd31b261c2c3448d5a980f301cdf288c8b7cf5e5c2b85be5b7c6340a603d4bf28be301adf1c70b22b61d743448bc50a2a500adf0c37504a9212e064884b2a2d2f465e88d229c933924be95bdf9a2214542a7846d08ea69a46794bd197a219ec2ac9bb897a3340c6918bd136ca1c2c33d9bdb9a224a046934bd1a1026f6ca0896c307da101c5e88c5524326f7646d87791a3e505c6934d5ba502356adedcc5536ea349c6888d230efe49f29fec65327f96f662198844a103420464152f5a5ea4812d26c145349a1894c4958dd86561bdc314c7430c515f260a297c8ae2b1454c6e565dae2a1f42840cd292cba340c61c90811a216f5ead688c8b7ab1be468f4f218de63c84c4a5bd38ef2563a52ccd031a22320c6798b5919c234843418a58b7a31564d775bcf898206b2de6c7cb0209631613498c4b7971a4c319539fa73e1e9ade4c6970e4115466798d111a06320c5d484750a2a1542de3c713065a22d2de2c69337870c44bc75bc1b51e348addfd34521056ef664183cd16b16eee1ef94f0b77334446818df719c12f4633d8bd0982b4a0460a5bb7862e5ab2ddada5107d56ece69383d119056ec695988d52b356ebe246884cb10b340c6948d111a4e2fdc385947aa7e762148dc816327e5546e019951ab5af031cd6b418584660612054d1ed0151202e40590dab75b43948038fb722026b5c8655bab9646348a6cfd25d358512266928d9f091153be32894eeb47b68f487242f781860bdaa15d0172146418c898910906c250aadd4c22904664302dd3db0b01863e6aa7ccb2329f1651e29e85371a153b267648d2d328e34f253eca7d350a0ab2d4ccd09353234fad5ccceb1a364d74686596d80ba0154288509395ca2b5c56c8ad332da2aba7e8cfd121256a666738bfd32da345a4b8c9710a722552babcd0d18fe0f2c5f94aefb5722bba94ad757205542c678f857f1ebd202e40590b135323d2a303c23325291816303860500c107460e899a2a00b40147c75ba580ce) (ReplayFast.packedGroup 6 0x4e5c68a52499bee339a923c70d0e822ccc5aa8b5116b60ca428a85910dfa4f249a7522999da0ff4618521b976a2ebc5d28ba7370e2e828afcb6516aa37dc5a850819a7e310c6988d392ece2eca6d8c3d916c136765fa8c3706ea3462615c70b185536666b88bf29b1b0fac18e99a921bd35c637d945f2ba235c26c3cd171af335e46844c079a76301c6014d7daba2663c4514d79aba21bec5fe4d75978214726b8c8c922b630d49318ba49adb1c4c8b64d65988a1c4c6b24d6b87ae300a6b2cc0322da34ca28eca590ace147265ec3d91b99228e37d8bfe8a3b14746a3851d1a1a228c28e8cbc9ac7310c8b68d308a1f143c2a64d6197660ff46214cd18e264202662c6f32b1d2cd61eb83d91669147645181f90a3a331466881f89a9f633cb034cb98b5e34ca28ec8a30a3a228c65c8cef1ca2335e1eb8bf299735444ae886fb17e1308e32f924892f310cc4bc48a39a36228c68e4c058d0610cc42388910966620490248a383f2228c6789b61184653d45ab48a39a3a34046028cf119722fd49bb88db0ef24cdc9da88a31a2d301665c8cf11a024ddc46d877919ae52fc6024cd7a6ee236c3bc994f19bd334667f8d0f2bb2490c46994171a665b0ca7a8b64998b334466b8b5319de0f646624cd788ea394434383d92f262d52668d4112f960fb4203813919a221f49374cd199de68845d14b67a9e6534ca5f8b66998b53cc28a870b299132f6a888cfc8a3b33fc601851d1a1d32e61eb8bf49147344c680992711453066a69945f183132aea2f959b182d308e464915b26ee34025c0cc2307a62e02609c09901365a0400e805534e92dce60983d316e5329634c82f499471bcc610cc210df636c264fcc8919026e1c63d4c9584a65f4c3ea9275232a457a5dbc4730c5a0f345db4c93879a2d5a648cb57079a62ac61b4c6785fa2e92630cbf522fa2e9a62cc55514b12fa61e48be898a762546854c518b264f3a625db3b1a7907e652c855503f1311e26a93c698571c043868c5897d7631c923922897d31c14763475f84b20fdc3af4bb78da22eda5f2d0911ea2058c82a4bd1a1163d2c0b19b0d20992f361339b8897874bac6a398eb1a1a2eccd108d1a9783159452c4bbd87ee0514d1041f994b215940fc4b9999d25c5468c4b9787e631025a4da510e6d2536098957c91071c2c3878d3a83f329642b381f889172e9c61b8d15041a4bd499041f983f2122c4418d47191a346c6868cfd2b9e5f22441c94d1692331465c8cab2bb2490c46992a1266e220c66885af19ad2d266408c7f2a2231f24a6c94d1692343c49183d119fe576492188d332c24cdc5a3cb65168e34ca5a4cd1d129b0f444a6814516922f4461a4b4987a205140ae88b107da0fcc4379243108e65846198b3d0d0e11d4c3b4b478c06363a4a6ccf11a022d1cda5894d3186236c3bc917507a250b499b8b5734a6344a5a3c94d3186236c3bc917507a22f941ce861f0ea525361f98c369147358468a448b89163234245894d17be36346ba8d9d2f92051443992b3114631e24a6c94d1a1a1c2c67e97c9248623844b58bb2929b35f45e5870b28d225aa245ca59091625345a38cc5197232ac66b92a111052d1e6408b47193a2e6465a85e3247e4904ae483d70cae324c5a48beb22f232c25a3cb97331e66246534979a40a0b146c3494d929a25e45a38d0e976f1b7c36b86e128ad2d1e1e88cff2bb2490c4699961266e351438286f31d8e51fc601993d16c925e6bfc894d87a225e47288b471aca2edc379825907ee25325a3c3d10e16663c8c48bbc92f30f4467889791786227432e85531a9d25e65d383d10d0e1c2c4b588df04b20fdc46d9175302e5d7c3bc9471266e1c2c6898b93168e45e45ab48d58bc63462245c1f9091623546628cb91956576492188d325424cdc2d78cd091ab122c63f848b172e486a245c48b1a1e0f4446a8979028a5f248d2924311a6658499b8bb5028a619c5b28d330656694c601497987a2319c5e693211022391444893011b3123566b58bc1028a23544518c5091ab0f4495988d5266e16bc6b6448b87a2122c677868712f26d741e89189174925e65e1996518a5122e4bc8be91c8a122c5d34be987a22f6e7a1815c89171a1c38583d104b20fdc8c4896b11be236c8ba9321302e3184baf848b188d2f4619683f328912e4e8be918917e925e61e88978968f337c8c48ba092f31c2c67891891745224e5c992bd17b51aa6a188b648bc766343f394d28a9f25cc68d8d3909ae33f226ed5d9041a65ea0fcca590ace07e45e844d788661a0c38785930a2a11d4be4886f10da211c4488859096612b426e8ddf0a4a14ac35484d70bc65d34bf9981f0f2e097405141f983f2153c6a34883abb21dfe92188d329a5153e0fc8d41191e0f4432897eb07a235ac28a81452b36506446492750a9e18ac4418c5083f31dfc69f81f90efe224a287c50f312922ce19588b2912732346b8870b2e051dfe38581f91896321c3bf8cbf194a30ac28a84332bb2611c437886d112221644bc92048eff1a0491588df11b6211c448923b0efe10ccaec92312c1e224c2ec8c95271e32f23bfd22b11b61de493d8c9f17d237dc3bf941719220f645a391791945312e0fc83d11896345c62fdb2b02b9312e1e88d71189653bc9bb4c4798c2317c6238d61aad248c2625d84d19e107e60fc8bd19a1e)))) (q (q (ReplayFast.packedGroup 6 0x2fd45f38c0107a245aa59adacd166919c633384f5251e1a443a4826324a6266cd43957d27f2024414f922d230203fcac0437386e60a0c23d85a11a1234045f9887116aa0f4c5c98bc30ce269a4dbf8c7e978734245aa8bf307a619ec6869b5d22dd2e4e1b98bf30b420a0c6848d0110e22d541e9831d174a0bf42ac83eb21bd21c65f9847b0cea21c4c609a691a1a31fcbab86512b9d21c66cc85591a191fae344916e86e70dcc2d082830ab213a6db883eb08f2346c69f9b81027213a40a2980b191913a618e936921bd11e62d58d8686e70a0c2ac82830cea2f042d0870b08f6121c3f583c510e2346c6008d3f12ea25cc28a9acd0cf66244dc094030e92098cd34979311ba04e40b2887720ee2ecc23c93052ada0f042c385851a7235846218221064e13a4273853b041a0da41b993dd219921c633a847b07ae0f445fa8bfd17ce5744c48874904c669a437c88df20ee2e145fc889117f663fc5f147eb8b421c2c141887107ca3aec75c957717261454a0188c90fd62f0c64648718cea1c2c23d874904c669a483b8bd70eba237c46d88910ef21fac5d98d39188663fc84047eb8b5635e465542838b421cfc5e082830d222f6c3f592db0cca5ddc6808bf319ba2d544ab8e45078a0f8c23980851a0e1a046098ba510e2101c3e59211279a108c92e82fb2be6655c2d881391a0a15340f2932f10dd304e042866108e6093cbba921f1a0a13441a0c66306811fae62f97772986304c6808cdd078a31fc5d28473028a1fac95c4c5f9a1a34045f98cdd19ae1bec32e938525021d543448c7f2f2e2e925edc5a105061a4439f870b180e1994bbb83c517b60f8c62f851518c232444389211279a108c17d95f308da16c4455886f10da491c3ec8cb919c630c48b68bee99735f4c3128df6992314545978ba127964d74268886f0d864b9c2ec860325862eaa630ce450cca31845a88ce5049e48a4344870b2432237c4488c31253a08342ec933323dd318628a9777078a19949ae886f24861f641d083fd167a198404293cb049e4a341434c5faeee2f6c1f186650d2261741e28e4517ea337c5ab8d15010a317c6308ba7279a57cc7934c61849e45c43ea915b24ae0ff461b4c5f83ba16c4cef4bdbaeee0f1438594c318262e4c5ed8c7b26ba490c7a183a09673317c59c8b9498bf1c2c34491891bee31ea5c9cc8117262e9a609c18f0d221d149a48b91016a6304188965d31a9301e96d8bc097035e44a758c1296e76b345f383d118012cd659a8b479a36323459cc32b34992cd6385945f0df62324ae8915b19021d8463083ed016a4b2257ccc7f22fa2e924eecb3516e50a0e2d08bc10506340466e8d090b7e499c61a45bf91be236c4ee88e0850716845e09b83050616fc4b3d50512ce322468b8b5f15f2339a4b3c67b193e613464845bf84e611c46448d170792317a238c70b0cf6624464f88df11c245f4c2688970ef625644ad8cdf2b3a5fc427082350b02161c29b853b036a0c12141c5a112ce6e0c23882851a2e2d7c67383d326ba0214239886f0fb216fc5d79211279a0becaf9828303ca609469645bf87a61cfc344824f2eea45c47198d2c850b2f0433d989111be236c3ec889724766a8c32a83d309223a64bf885d919be5e4c315828526a6077490a8ce289230bec908939688e31d14131867308e225b492486890d022ebc69a87cb30d111c61ef818f0ce62f04385867b3122237446d9305247611c4c49979326ba04e4315846d18626eecc0591cb06520fb490d869719ca083494b85bf06de47bc29186ab232511c6c4888e10ef6237c44b8891107619ec1ef82630ce609cc385895912b6337c61b84e10ca65674bf885810b0e176417d82350a6e14ec0da9211246a0acc182804b2a86020c40e97a70926124468a8471041a48cc2144af98656676a4b3c5a112ce27ae6808d0d19ba342446bc8d7270a49f24b3c5a111cf6e0cd4c989111b648ec3bc927b3571174e5c089eb07ae2ce22d0c5d301b6300c6878b651a3a239c34885a10cca5ddc1f18af919da11ecadf896695f314549e5935d09a221bc36192e70bb2180ca528d328b4314543a08b651806351c8b988cf197216846b248e79782343c68e85150ba62d946a08d6719da1564441cb651a82195460183d307d6351cacd86fb1b1a23243aa9275191e58a409c980a8dfb18249c745d384e6301c57c8c8f1806343c1e4832b2382391469d88830b26156468e8ced11ce174c12c86fd168e2ed28e0cc0715f2323c601832b07921d0c687874501b62f046a08d1d0a2a051459097bb2c520fb4453886d10e64acc1d198670c3e18945da80b52aee63b467682fb09c21ac42ec91c11ac92be66038af88c5318a4b1445a98c9e16a2ae7c6fb0ea955f605896b495f34a846a38c8f1806343c1958d1d028a58a48d292430746234c57c4c07a986301c6b5cd6b1a8d301e131874901b6351c6018d0f1a3a1bec28a947f19da19d4b8e90771a82220c3288c07188955a6255884aa48f491c59e54ef98b235d2201c3610805532667884d519bd51a659e83fd165d512604c87730135314ec488c52a72f4e5c90d542d803e6d229e7c31d0c226f329cbc689272d3d167d29b071e894ed6bdb816502d23c229cbd24933320bf48af52499a12492468b503b9e1240ec246903ca5eb57bc92e52eb9b3a2fd468b8c371a32) (q (ReplayFast.packedGroup 6 0x4b543718345186911de1288d0d07ae050c28e895512a6124467787231a0211dc68493352cb6102c2068d0518fe2c8c5d2447787ae1bec33e865109b24e74b8995bd1196118c11a81b5036653121b6c25924150a0e2259ac284a309440a1851d0c52124414183e5359a3234195836d1a7e11dc6a187051d8e346a23bd335034a63ac82a436d8a3a05cc33e84d91a364bccc75854f08ea5eec4398843114e4acc25683a3085a187cada982a8507346caec886f10da49d44238859105621dc1418d430dee0e7cb88952124fe136469c842d0bb234fc38d96fc8507346c23a85150e82102c99a8d3f0cfa13642568581085a3f7429085d51ac509461eb81430a3a18a4248945f119249d4aec836d08ee0a0c68b933507da1034128447786da18a40a1851d28be232493a95d911a61dec468889709221364bcf976f1a32176432888c924ea0f5c38a8e8506561ce41b8978286db18a40a1851d28be232493a95d907ae1244205836d1a2e4cd4141cd190a720a0a1b6d45f119e232493a95d912b62564469877b260a234444b83d70df605cc33e865109b25e7c9ce976f11965c4c2ec84630a7634640da82350e2a012c3bb8739112a1e4c1b8847706da1c4c61b44779122211c2199205095a12c423b969686db346423185d91a2a17cc34a97b50b2230dc102935706520db2314c1430c5233f2367c5d9085a60ac64346298286517c464927519e21454455861d0c4e4d5c619462588ea512a292c1392c0d145e2ec979e89d3350c646949d1885138e94c937719ed12460a1851d0afa15c21e9cd611a8d0dce64381df1a290d96b2c8d06868f4bac5d3433d986e30941e481de850f14e438142858dee59a2141c6f71a3630dc9e08c18828715bc0a142519902346cad38ba683bf145419581450c51050e1b9828317820a142488559050a2f041418373092219943a2869112460cf466e8d011a16254c4aa8bf316aa021438083d309c631fc0ef87d70dee1c0429f814283bf2fcc685838b186a0d941ba8e933035050e34887450cca0f4c042857d30ba375414386e30a2e050c94f83b1216212d4325414387a6021433081731e2657ec783814304a2077c1a34287810a1984a0193cb1c621f5426888db0d921d7417d8625050d050e0a081433051138e1e982530656051440683a286cb2fcc685838b330230d219ecbc105060a14491870b067a2fd45ff8bef36f614e46fb886d24861884340885907422fec9438be329760d945fc86f526050cf65e0828306e60a1424889230e161cfc35184e309d21454a0188bb0a4a0f4c5b0915f0dee1cb419e91f48a4b1c2c28a940310ee16142c084d10cca1d1434887d70106058cb1498930d9e21b434083ed10b2149421687eb07c63b9c36486c320c60924b9583af02a6472402797d126e6367cbb297d919c91fae3488eb320a65cac0d191c901fe641c02792f502bd13a65e0828306e60a1435184911246138c34884e90faf1994c4544e3b28e14ec29c897112de33a468c8b6126ba19846fb851507a6021443786250d124f2c3ec97d30512138c9f844e996ae021466f44918afa0facdb88eb91d76156c99e81712e3a09242ec824d34c242d4b79849109d22fcc5aa87d71a0913a638587eb12e61bdccef927f0a2a5012248cb6518061f5c6994471aa0a541c5f3428588e215641424479b332345a142c283178216844f58bc10506168423883733706259c142849116be339c9248d1707a64d74312982e88e30dcc23884e9178511c668788831a390dce23c855908f20dcc2388283178221c44498cdd18fe34046858bf308e60cac1e481450e022034c36944a91271c2c44980b531824b2423683ed0ec24f84da5489391262fd45f38bbd1709224e4498ba7172a0f2459c48938e161a248be8c7b1bee3202438c18f0e8a19a434882632f2e0f7c8e58c2b08da21c46808d0b12ae2e949fc86890272512a438c87111262fd4c438b84912714e437b88930c421a245d38ba117160ca498148938dee1d74bc988dd186e20acb3448719a32621c5d8467191262e7a23cc37308e20a0c603933d062211e459a8d0b0ce22fca23cc4f5251e1a44131925313366a1c14f98bc88e311c42ac88e706e611c4141887112e66b3423c8d3f191a346cc759b8091cf0dcc238867508f60a0c5e084a90e92098cd34907711ce21c668088711a11239e5eb84870e161d7446e88e110561dec3f585390b0a25cc473858092e72fd46be8c0091cf1c2c5c986f712ea25cc8fb8d388fd7350c6be8d1888e309cc1418bc106e6239c3f586730eb20f1423889eb9a12337468085bf18a511c664f9b8308e20cacd268d168fd71fac1b948e7a9861fae47389ea8ce31c0457c45a19a8a343c68e8ced2c1235021b9c9230507168414183730ce21fac5a383e318fe34045f99777220a05145ed8d0c968f121c1f19777168e2ccc5fa8be7180265849219898968f6dc45a3945f0df62324ae8915b16ae320494c92c51b2e34523f5c66708f669a46ad87eb1a022fcc6b88d0c8fd71c2c333847b34d2356cdb88c13166630043f58b8498271c2c39f8b931766346c344851524562374621916d0b5e34c25c9c70b28be1bec46495d122b662245d3467185060dcc2d08b930ce22cd46808bf318fe3434bab814517b7083ca3d4b938d2211ec3a29777031e4ca499e4b35966a) (ReplayFast.packedGroup 6 0x3fa2655c7a50f524a2443399b320dd327e1188e88901b248c5cc880c99232dccdb8826330dd2f7e9f6973d044119c63388bde98df038c9884c618c0a4e3a62fcd252c822fda5cfc923172e1c043868b9e98b31924623c26f3585304e6238c131e3120366ce8b97028a20345f34c53ab6636f49d14c4782ca05a47854c2b9b3a248c38183a124861decac2960698335f344494c1382ce40720ecc03d0a6214bc23e81d90de1220e15e8882912743dc44990da980f03246f940d5818e03547d94393826a0e4a5f8cf39207a058c83f4beb8afe40fc0b18f3a97d32cd40d98f9897b715fc22c8453226d2f5e3a4983897870a5c155864a978344b469e4bbdaf2a09a41778ca503ad2d1e12f8b4705612e7e3848c6e97331c04bf24b979b3a248c6a7870292e70d846f94003806a1edc3dd879f00061e1225ec0dd09791186250965f2872588222ec46112e6453422e913a97272e0484f845b212d2e0622f84592131118622f8460968f51948f582ee967340c40b18f2a966b04a483648bda11e22f48294b23804e008c22385bb80ba041225ec4bd0b752c8682b81671ea52be663e8cfb293a30ca4f5d8750561118622c84612281279622a845b2269266eaa191eb241d25ce22d84632279259ec4d81da92b700d40198f6c92b3310c61b8c331ca23112473c45f08b2446a463ce291c86058c6e448bface2390245ec1631e9d22567a6905102c64232449cfb11ff66b5c863488385823e7a43ddacb17f920d6a348b64902315fcd0d480d99160dd461247d7a9f26eaa3eacce906ea30c2381db3919f518a623393228bab57bc8c145bb88ca14422a7c40b26690d1619683448a4b42fc7d1404581c20114ab74521b3ea04cc8f386c88a3b015c2dd44d782664e8a248d5b32e6d123e0c9819d37750dce0269a0c868b1454d20433da8725cda128d2090c3a69ea0efd4fb3121050e12881430aaa15420a1c14303be33bc19e82510a9e0d1420594c31a0269ac98b8b551a0e1bac341855919ba134c33080852526487c41a824d24ea14941e143458286077c6778bf3067a09442a786650e8a15643ac8d0107c60d140c78ba52e321c6c381433d892209440ef833d1a1634240a18cef1a022fcc2a787152e322e941a28b5517d6156466e4345a98652cc63f83c506560d1219ec4910286077c6778d011a122fcc128857d09b215c42ac8cdd0a120cf463f840b06e6510a245c5590a110dce66e83df16aa2e0428e433d8cfa0f24c9a97bb10de229c62394611a09077e24881df04a2175419e8bf508ea5764437886d10e649d44238891260a2164959887706e61c54b8c8b850d16122c5fe84d9095a1cdc216843306e22fec34a92bf0bae0fb42058be3040a2f9c389832d06d1122e38a9719170a39145fd930117c50dce5ff971117f61c6c1b98bfd262e102c5f386650eb25c645f183c532310cf62ea849103be09440a1833d0ab21c542be848b0816530c99a876d257e53e433b85210a2a11d4aec970b0fad122e38a97190916123c3a085152bb221bc436887311224acc39985d91bbe135c95f85f907da5c1c6128d6d1909135e6438ce5175a0f241959a24891f1c546408d1719be2e9c3a183c90cfa11bc12c8733091e34542fc92bf1a260fb48ae8811117d122e38a9719266a5ddc72283ed078a122caec887325665c1c3148c868917122c640437389b25dba19ec5d50922077c2be825102860cf420584d7101a53e41b98ce91a7a34649be95d90faa34da438c6950e364ff21b9c53906e61602406da6b2986148428a95d910da21643eb97110fd74df467447d799ca2d7426993ca89af1564128433d8baa12440ef857d04a2050c0b98559067a53e426b83730b0214e46458ce91a7a34dc5cc87d58d2a1c6c9c6437390f621e491d95d91a32345c66f95ab0cfa311c689433d8e8a19943ac83c507c6063c3ea87d70a721c1437b8373067a1c6c95f837506525c641f687eb0e821454aec8be910da62c46f08c848fd71bdc6408ba7117e536c40747d79916346469b832b0a2a051495f83ed16411f562db86290e06122c9be8be919d11c0e20692ee89af1c0c29c8c8b12de34f426b8d188e0710cc38793b31a32345c37b93d68c536c0c64045f38a7259a22eac4910a9f15f40a185708a43337c5ab88c71a290db65cb8c8a83bf050c5f8836d19f61c1437b8cf10a4231f4dbe81de8a4309440a18cf117e20db467d86f70a42102c95f855919ee336c2c99303065230ca1b6c52102862fc424882510e2a5c645d18cf10a2a156466d935d10e64acc2a78c7d36fa0db22a7c40b29864cd45a98d6719f114860a18bf1092233fc3858cf10a2a148467d86f70a72500c45d9b390e5914860a18cf119fe09442ac8cdb26ba490c470989119f23914271451d810a3d7a248cc5904a309442488bf289631784ac792252f3d1246128849118010e7e26c839e8923050c28e84b104a212442be852117f61c3c219868317ea576423a93b310de490c29c884711a62ffc256941735962fe4b2d8bfc8a43050c28e84b104a212445fa95d910de490c42388d308ea505c5fc852117fe1bcc9c4958f17de649c5fe4521acb617e45fe982b0cfa1364c6444b1828609445f84477a4fe279445e861d32210d160a299352582619a128c14304a233bc68686fb07ae11dc68594d3119e23243f992751a02))) (q (ReplayFast.packedGroup 6 0x35e45f49ba9091635c43d8896f1ad920ce84488332095266e6de946c8f63050c43d8d9d0ada1e6c2b5892317322e5c0a08407021a0e9c0d580072bf6530c2b087450a3605cc37891bf0e3e37846bc8be9375235c43d88d6c90f71e6c0a1856b0ada2036da5892317322be4c3888db24762034b0390891067058c7a44813880e09a4963479b800e1e6ca618cd68f37050c2b5856d03661e6a3f6c021004a041402a966c8f37050c00395fb021a0f8c14b818f0ce615ac2b0856d0e8a09e4245880d133509e66b081ad08221a4c6c79b372c4a5e3a0d9c13902276d2c4918af91732353a086c007233a050c2b585610ada0434a618cd7036606948e495ef0eb215641008665022506ce4918b992ada2f9410093b5182609e45cb816520e10436003919d028615ac2b0810d2392460c3ac855900b607fc332867302275a1c3eb8812821b001c0868be5296611c2086c0072966335a003c007028615b42b0819f032e14c408687371ad504360a180070a5e06a40cf85610ada044c01e855b26866e7c3cd40d581a65baa003c0d502861584aaf81b301aa0fac147829f02860f9404f83c5021a15b42b0856b0ab64d0c3f68d6b21123a8c0d281a323920ebcd7e9b0b00ba5334cb699e1000d06ce0a1856101aa557c0d944eb9c020eea0d9c10d028615b42b0856b01aa146c2ad9343090e06cc9e7826309d604e40d291c901e60554af783bb009e047ccb69adf08826c145cf841933c24424b69910289d74f3c131980b0782533419b81048367050c9a181b2821b050c2b0810c89b70c64ddb410d82864d0c08641b38ada13aa086c0d52abe050c2b6856b01aa156c333879b0e9204341e283eb1ad61fb4188829f051e0a640aa8153075e472475191bf009e524c4f59ade821b050c2b6879b01aa043484490ff02ca05a4dba904b1e925cd4cf0410d8286156c60a87490ada15ac3f68c5f36e2098c26d81b3021a54b441944db8ad604e40d2815502a62e7caf7868d30610436a369b7104c6050c6ce856b0e0611d42b689230d0e1d2428d81732ada06cc1e091e507da06ac37583371ed20e8461593a30a6a4ad40959295009e10b4256816502ce0504d328b8109b63f9484d8f1f021a1adc017829b19551e6e0a184eb8ad60f9464840d58286158406a446184c6503a183cd4318020dd4621419985de5f3206ac14326860c1caab8199028615ac94f819b032e067483d80d5013e0f94c0c86eb0dde135a06ac173036641548018fb521fe437c88b80d501de0b0427591850f7d0c1e0cc81430ada15ac1838461078a248c3f690d9239265b488399e110f6348c69286f70d56548a230c199028615b4183856b0f36248c5cc813936ea2e5c84481691e921184cf04c9196e61e6a183c1430ada35ac18381b3028615b4648479b8fda43fa183c199028615b46b5851b02e606a40d5830716e66dc4dba874904c6602c1e0952d0dd6156c33a82b32ef61184aa18f06860f06ac29990ff21be4244119812701a23b1c89287a52cfa44720ccc79b2c1a06641f5827302860f941e2856d0d4615ac94f819b033a1fb49649957209643648808faf0432031c1608fdf060e1efa6b0d6b7267a6f2cd9b479b828606642b68f190f36248c1f583c50ad6068c3f692c91f5e436488082c11ac22ec42f18ba29e3306640a1856d1ad7050c1e28c918ad61fb4844904b02c63d24024899ba20e412c0a1851b02e657ec7fc910933c2686a3f6c9230e0636747288d43321225620ccc6a303324a7c0cd819d030a06ce5b994f136e1061687f90df20aa3ed40c291168333050c351851b03666dc484890ff21be049c1198199046603440d2819f0346445c8018fb518e60b049cf4199b6e242440a1851b17ca4154afd968120063ed4cfc99f103321e920d9c66904e6050c2b686a302e615ac3f68b7336ea35ac131977b17323244a788139033e068c5cb899b211244047d78ff921b2431406881b326f132460a19b7516e61d24648856b0ada05cc203969103520694a96954307821bac0248f07a746047c4cc47ed8286146c84890ff21be66c43f687a31d8e445c63995fb20053b1e0d481a5200667e482a4cb99972430c7fd8363218d301edd38f1e8333448c0cc911c92e742c40b19294891342247f2902b212a2e4c850909b1e3e41e4077802f019e08a44b940a79fca3e6c7d39b01180d001e2438533237e55c4a4982f924d6001c9c78c9f0912454c80c8fc1014e452a64fd0b9227e327c8a84e9981e668142534e93b2da04124b9c12312e53a16afe8b469c67400c7da90ff35ae43226f0c21f0442016ccf74d639ac639525cecee31dd215fc72a4999b3c20024d7c857f1f7e43cc80b9ad721a5265e9a390e521820b147d44981932e26042f189988003403c8048f77000240525c7c45d285637845c78b9d252a42c40b193a09bc34254803905b225e15fcd0e4d99a22e617c5ce443b84424fb421d98570a161b2a6becd7d0431365e31b931e9b1b1d2431f863907861bac26b4d878d921b2c346989a9afb44541104d7997d20024d4a857f1a7535c623486650e8a1564ad9850b18a6041402b871f00465e6c30a4d6d9ed23e340048d652c7a1e949449b171ab6454a6b2cfd302c63c1a6b1ce3702c6375a6adc45508b644e269dd06319c7058c7b046298a5a18a266bc559289132e6861836106be) (q (ReplayFast.packedGroup 6 0xeac21584bf0aee553c95f995d2d992a8e2ad809f075e0ec400387492e3a2a562bb9a350ae5221e99f81b1153e2b8c56f8add308a2ae2441c07f02b121ee8df99068fdb039c8de472f8e9215d42bb91bf08461a7cb4384ce8dbb34945518b17152a648c589448b9a7a05ac5868b2529a62c546ee8b008857127c24c8bd6849b2c5458b98411631027e04f824d2d020f8c2388ec7000e070c84890552bf66b3c7f08292849b027c1f18007085505f6700817d23d23f6204fc24d0ce6027c3ac4447a52a418a21dc01f002a007413294908857070c76381408527051456c424d849a001c763809f16e6070c82a89b50ab612849b2424d9d8e027c00381e38386050205cc6690d1e5efc0719626813f093421595fb07ca19cc0c7809f1d8e001c2ac80b90aee15cc38e93a30a6a017402a81e3000e070c3eb8e1283c71fb4bdf8695088d02e61f28559085657ec0c7809f1d8e001c0e181e30d3615a421d80b90e5e59545e1925d23ba1da45f0829315b510ee04f83e5031e078c2b4824d085619cc7638007038610ec15384cb23a216d4147825f27b264a49f98f0688770f940f185690ab210acafd8ec7000e070cd598f1905273c1c56b8ad915a6582457141e389520f942ac842b2bf619cc7638007038615d428d8aa705260a9405c8d6b0b6a6acca8c8af90c1e34f458a81e327410a4eafd80070aea2a9c28d842b09520f94339818f013e3b1c0e1829304be4744d598413168e220cbce8af8852757ec0038575154e146c215824d07ca19cc0c7809f1d8e070c20a8293054e132c8e885b527b2183cb228b8e8527001cafd8575154e0f1476381c33566221a126c42b07ca19cc0c7809f091612fc25a92b705261564763848b097e12d4325824d098257ec00381c328724e8c2da843b0ed21c6c38e8be11d921b7221dc4a91d8e001c0e1887b0aea6acc28d8aa715f110ae1f28673031e027c003842b192231ba215c3e50ab210acafd83e50ce6063c04f8ec7000e070c565868f368a0a649948317062245eca8c8ef9087615cc9b0851b346a0414b00811f356620cc78c90a9014e25cc6b29acf1672418cc0a8ad89e3b05145674f19800e2b6a6f0c48d208d10eeafd8007038612a42079a6b0875314e8658f97200d2b2e21595fb07ca19cc0c7809f000e070c5cf85750aee5e3cb138aa709520c5c18891a32a32105421dcde1159510ae1f2855908561a3c1f2818f013e001c62984b526520f94339842b0d1e027c0c7800718a612d414985b524c2098412698c10ad212e4afd8ec703864be42ec84692e426acc21d871b0db9314eafd8c2b0ae61da462946dd95b22b745698a9f15be2b8c56b8ab908e6164437a8659041a1a1436e8ca088774e8c8ee804f368110aeafd83e5031e027c763800703862e7c2ba8577154e4d2426084b524c26304149932904c2667c20a8f8d087610ac5f09b9d37593c4e20792be9e0f34f46848d2336a64c72768db5133c2348a637c297173e31bcbc74ec7800e056a709cf5f1c2641820bec17d02f23f22700d08b1ff605d48264d9d9eba058c82f4773817e1dcc05e4d8d8d96559c3644d7988a2116c7684d719f16058c77d487bb566001c69e8b270e0221ea397c01f00461cbc04a4d6d9fda2c526b5c05700b6588a6a7c0e51b6d32ae7b190a502c64192648c29f19ae0fa245ec8bd1e3a05a40b28f10985715ccb8d8576982b1c9c29c9b1c9827425482d8fb7374a595a565c15b17c250ac60089b515962a8c55e83ef20b5300659a897321624a547cd9b0105ee3f925ded8370ab505060a08be4973f1a3c34885769733017441c4a9b9a6a2c9c56698bf16192a3657c888295172a3454d8a8b257a2a625cbc67509ee60d243ddab310f52e0699e855a95f3183c9414203b4c2485c1014ab58e4e5312553c44329250b9617291d09337116418248839a7a30fc59392bd159921ee0038b27154e2ad48be8acc8f3700748e14525910614922fad53502bd1246ccf9872891f030c2fa4143818e4de2003c143000e0e2c09a9617111d0de65cc8922821b08bc11b90bc800f050c2b08007268604340ce819703364a7c2b5879b091e0de4248480d86ce43121bcd95706e6555cb0680e52b260c6cc6286650d265e541bc82f9326e1bacb35853489235834cab8bbd043215642489af90fae19946c686c88f37050c0038561268604340d7856b0ada1c0e4918af936962e64c3888db11c248ec3bd9b5b326a462c2d3c55918f5029e8158fe521422e4c07780a682830504c66902a828305940b48f12821b04340a1856b0ac215b400381410e06530cb9c85a68e072de44064141828615b44918b99021a15ac2b080070f36530c3d888332bf64f3c62f8703172e1994343987111be1d642ac884710f606b404e814090f7050cafd80071336530c2b585610e8a06ac1d483a7080e46fcbe8810526c241d49f7897319c51ec62ac97bc8f37203466b829f29650436003887b2986050c3cd856b0ac215b408685a78f62156462f8b590b4e33823d8c13912462e648e485592b662e5ccf0410d828615b44918b990f3615ac2b080072bf620cc62f87030d0e0434c3881ad11be156404e884702834d2c3ea8bee821b050c43d879b106636742b6856b12462e645cb81412bf6001c2b08c5f13360434a6187450a3605cc0d583a7080e1bc48df871f1bc2) (ReplayFast.packedGroup 6 0x78caaf81e3051e0a8414c81d9013e0f841a7800f1ac6338c0ed855b182a45e423d85712bae0b663078ec91955076e07491bd0ab6126432584bf2a9a144416982d137420b6402981ad03b6107c078802899c7338c2ad98350aed338e6b1855b0932192c25f8576801f027c1ed83e125ae078c150829903b209cc1e2833b02b6156ca9580f302e606940cf848722f23a6429993d5001e623c25f954d05b21a6464889591d923e1c1b390d499233d548989095220242dc8999129019604a40868e88801f39547368ea51d86386cd7e800e83c7027c1f081e318df0d64cfa87d11829317e3eb9061220e43c48e3901486331f5cd7c41e3813e0f840ec81e307b60d3c1ac87d1063230562ad8675094d136e2659ac28633358c04f855b0cea3d6c158825f02021bc437f8319082262ccda08491a37e52d218cd477082a3e4c5708ae715862a7c57283f728c507660ec955f013e0f6c1f081d9062212441a7828f063219a426d8d630bea156c5de95710ae2192c378847f0a6258ea600d3a10e4e338a2fac6bf0932156a26dc09f07c20f6c0ec8311082a2a8a248c1d90cd2027c1ed83e10ab6040c74c84ff09b5076604f81d90cd20d6498a852083b317d40f18669013e0f841ed835905621f44248864704c2097c6cb826508d2156c99e85032e5a10440d698b3025a03c40309ac303b24454ba845f5813e0f8431a41e3813e0f842ad83db02020d642fa409f9802027c60a81e30dde190ca4b83c0982b3054600818f19ae078a60ac3eb03c6300414f86390c621cbc36486c5334212846b54c01849a078c66b809f2986093236ed56f0ab5093600381c3049a1b740f1809f0e9255e4afd9ab3000e0e2c59c90ff20960594844499bb75268da126c6dd03c6027c3a480072af209340e183eb2bf6156c24e84a124421dac98d838b182a678456d424d8dba078c04f8749000e55e42ad84a103860fac139829f054a14cc74d824d071630547d790d9211242bc880910722060b04afd9afd005a08b44cd424d8716001c62f83c50dba070c0f1809f0e9255e4afd9ab3049a156c2508c0098bf027c0f180070ab60fac24e981d2441305600381c31672317c0d898e698032ce4cf04b158d1e199c25199550d911b760f180071e590d1e36e8b14849b093469241e383c6001c0e1834717d3375472981631c69078e1a3800703c60e2c59c81c310652e3eddf883316322fa40044abf957e0d841af8eff1f8a058c7ea4abf954e0d8c794907302c640ba16dd3b520f9078e1a395fb000e070c7c9800703860d1c0a0809f0ee6078c04f83a9000e070cafd83470e926acc3ab91d10aed078e04f8773068e57ec00381c303c661240b583eb04e66acc1f6841705720b6c173838b377e3f7c4198b351246317c33d81b129fa3c7cd5f84d11036117c015830483c7001c0e183470716078c59c88328ee71d243b499bc83c7027c1a381e329aa1d240038abf0cca1dca55fc00703860d1c55f866907d6050255fc09f068e078ca6a8749000e1dce55f877322f613046cb91d0957f57ec1a3800703866aca167cabf0a722aea05bc0bf22f64cec05b41e3868e001c16781e2968f198cbcd4b39955e2b8c1ba8ab89553048c0958fe2954f3f6c78281631f950b3e0038577000e070c1a395fb16722e3c5a3809f0e921a445de9bbb071615d4419892318be31bcafd8aa7071650ac59a883332ae55042548749000e19241d68269059e6e6c8df90a918025b4460a8b9b1ab62aa46094c6f8786192c37594ce971f0d1c04f8b4732ae001c0e19bbf167257ec2bb87490d222c9499d826923464c6c6be8b81a68e2a7a5a3c0070aee2d1c00381c3068e2ce4afd809f07521d24254869123a2192c25a99870aea092428d9519154e20cc8d68c5f1802111c8518fbf1d7e405a5a3c0071672027c1d48749164a15da59cc75724c92c96348864b096a1b2258ccd651ae26b5c81981631e5d2c5ed5281752a52418a580cfc716023e3c0c08fd6960305dc0ba8f6a8c6b2e042bb4347868e18d4397c5990b36183c7648eea8c6b0d1c31886350eb2027c00383470dd20eac98b85752bf6472402e8dbd368d18d61a386351c1e6dc475c4635800e027c2ad9837075630aa1a3c72f068e001cbb581c3013e467458094c3288608042bb97770eb257ec07991c90c6a5384d92931b35e12c0604f8749076a2c043b486f096032c0404f83b50e5e0d1c003976b26821d242bb85750eb203cc8e4862f2d0e53848df96e296031cbc1a397768e5f156c1a380070386027c3978aa32bf603cc8e494e12a76017402d8b0111b21a6ccb6957096030eec375931b0aee15d455385350c2e13249c79253367d2a8e2ad8a95b06e30aa397c007013e1d241da8a9501e6472444194e10de21da43978416952b027c2ad80070e922e7c33380f323f50d1e003809f075e2a545518559013e2a8c3ab8b0d07621d248e88b010756001c0e18b170d361a5c34f85750716062c29889231da20d1c98d945315b616fc5694b1795461d5c04f800717ae03cc4414b1382d62b82586c4b5097e2f5a580c09f15461d5c1d583b1000e5dac9a0874918562b2e07994909547027c1d78007152a001c04f855b15462b2c5868b0107d52c3621584bf0aee1a74aa64acb95460fac2ad8675013e0ebc1d880072ed60ac45658a950ab62c0633a98349597)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64dc02f831a827751dc09d421b827e04f4640413b813e086c1a39223027600041a782ab346a1bc43b48f93050d0d1e10d85590276027c1a3871d03c50d1e10d813b001e0d1c2b9869b0eae606a1a3c00128ee6acc1558287850e2b8a174d05b212a058c7aa421b8276003c04f83e7065e616ca3b813b013e003c1f3800105d25a0410d82971f250ba6a3b809f06b204ec000800f07ce0cbca6582e93566086c58a831d33e212948da85b50c1e0d1c44391b915c10ba6a3b809f0276000400783e7065e6acc10d809904de0f0c14bc7692845086ea3b809f06aa04ec000800f07ce0cbca658833284646d43b49aeb052e645455f413b827615641e2800f000204ec04f83dd0aea1d5ca3b834f237e0d641aa851b0206575c2bb85b509526d6c174968133e26bbc10d863d320d0ba62098f93121a2a2c2bb84a928562e6c59a8d5b091613042098f9309520ba457c8a9a891742c44b980852d190ba6254841309f213f4030822318266e7418a98a485b3131c34884c12e2e1b2209dc001001e027c1f3832f0aea146c8df855b099e122c1aa8359292604ec16c968133e21294cf085b504f20ba4d75863f04d2645402288871336029a174d9e104f2129424e83a9082e55bc16882e913310b660078001013e0f9c1978575237e156c267835929265d1cb79983705b104eed598f93309206c4b408417166a3c7c8449071213a0bb4173802b045e11545c09b010275133e29894228917156c04f800f07ce0cbc2ba91bf00020d541ac949315b63494d598f9330925a041d484171066230417687270c8e5bd4655440587ce6baccab8c46850f2b6c29c8ad68277111c0d89aa502763f949e9881b1be5000604f8139050e10142b6856b00020f740894001880a0a1c04f8355069e06942b5856d033e068c0b991bf0a360d6409c800f078a0f9c1d8855b0de2524c37f8001010655bc0b786770f5e56344914001ade60f9c8058139078a2e6c2458ef90932678413c8001099e0d844ac44cf86f6526a000cfe7045e000224ccd111a52349c7288cf28917121c1d883c5093210ac33b848b0c1e3244764895920320d84885448b890e1ad4adf8c9112460f4c8b78834880b0a1c04f8bdb013e2bbc00783e701e6220c04f834f050e46fca71855b29c215dc5869571099d0a1e079809f069e0a1c20283dd0eae1bc43b3988e880b122c143856f034a4afc2a881a302e6027c08194bd06b20d3c1aa800f07ce0ec42ad86f1090e5bcc3b3956f08562e6ccf08ef904f214cc202860f1922327c3078ec9173a0d8480c440588563be424383b1072a4afc3ad86a30f0e199c9428bd70492455c30a8059089e0c6c15c8405102f14cc83890a127de08bc43044058a660dec202881710321e143cc822f170615fc85d437ba25e15fc8984287813e03cc1a7828707ba1d5c2b886f13792623a143c48b0346069404f8103297a0d641a78355001e0f9c1d885710ab61bc424396f3161a5c741bd887f2e0a1294ab7992920ee1324143437b890e15c41bd9834891703cca71809f09162bbe1ee815a95472bbc6b6448b8aea03cc441809f020652f41ac800f078a0f9cd6e92bf0ab607a4a7092370ae62a8cb798b0d0ece133c307842d08924c6c245805900be2c6c1928f67214a221c1a34bdb8ada1c74d894b9d9866136461f4b8f85de173463b4b0d893e2c322e5c4a93512146c3738535099637e2258c6f30961171e55e85cb088e2e3c2e3989a971f20cc9f98cab180234f22e5c499093e192c25f85ca97030374bff4abdb5662e3a554cf170f06580c5ee8beb17e12a3601c80351eae6b542bf900c93cb113c22e89e50b8a112a4f2cb9317b627946ce49618d6e571236edaa508be61221bdcef90a662e6c04f833b0aa215c4cf09a2704f21c842e685c506f6324422e86dc901b3e1c1b0880c8fd717d43338e988fa30fec1fa8c288f0f1d1c34786468dbb1e0c1b08f868c8f199cacf864a8c6b14c4afb447f8c6e06b4b26855b379e60d220fc1b5180d0dee11b8229045e429a184d7510896119cd8742d78c7e191c31b9900855734ec8514297957a0b3ca15428f84660c248f0837a84f3049c554426582665a3a0f1c34f0de102de55c99211585003e05b8747001e0a5c04f83e1069e1bc43b386dc816f003cb31809f07c2003c14b82ab054a0a7c1ed81e304ca4b5c1a7855b090e12848bc80b70a3609e47488e551cda3b8c7668ea51dd20344093802d045a11642bf89610f0d09e62b586f1237e575c29882790c1e0a1e7649144816f156c2508551173a156c2b880b70de109960f1809f07c2003c14f83db069e156c31a85750aee12848bc84a9043638dc72a8ee91dc615fc4da421b8a3651dcabc95d735662a320f1c09f001e0f6c5bc40b7a0ee1c82007c0b72abe02dc150800f0e8e027c1ed83e1069e1bc48da9a350ed21d9cafb932922ae156c23d9447093211fc0808e99035a62ccba482d72efe6b7a05bc09f07c231bc0078747013e0f6c1f092d7069e0d643e89a350de246d4afb8769016e1d9c0f181730ade15442ad8c152a9e19d47ad95352aaa040410d972d311e2e3a0f1c15b1f262b845718ae515b62b7c1438ad6816f1d1c3478669368a0764bb8864b04c209946be80b70ade5cb40d640b7816e2f845c09bbe83b734646858d370fd633ea0ecc0f30e8e1a3c334988e801f) (q (ReplayFast.packedGroup 6 0x1cbc0078001013e01240479bd107ba190432180dd25a602040d39476811f0124000818f0c7218c41688001001e027c02483dd0c72190432186310d8a1b2423492d30ab25c8406e80808093003c00086430092023c14f887f05c1023e0008049001e1904321863125a6023cd7383190102379cd754319833e156c13c8a94811f04b401e8641259e305427f855a8093003c00086390c62012404782d1b3e21b22047d2d3011e156a024c00f0002190c04f82d100920b867129aea85a30654007c0010e5e027c1aa800e84f30694a1a40bb8c7218c405d86c4821b014c02899668093190c31899ec801f003c00086e90c7219043189317009204343619b470492119c29a946d0aa209e40c79503320e15ca13cc0010c7218c43619b4700b2092400781db053e21fc1f394d50635076e320863135cd043604f8001009266942cf86e9001e4c5c2cd88b904f2004c31c863133ba39a4086818f07ba67c4b058dbd32d63844168856f2e3206941708346821b000402499dd013e66942cf86e9001e4c5c2cd88b904f2582c6de996b063204340ed83db33e10c667088e6900260694205855b05c335ec2438e611d2d076e00086e9001e4c5c08683ab17d104361f38d8f081d012600086e9001e4c5c31c8631013e1b1436499d73342015c122804907ba36f4086856f0ab2628a086c6390c86103c17984c10ae5012602480010c8618c41589add17d1003e04f835500021ba431c8631001e1b0cda384670a6a51b42a8857934be59ccb5b99d517d1003e00081db2c26027c06d83c533ba04340c783dd33e20b44007960b1b7a65ac7088ed31ca60db41c042d182b62fa20edc00103b6027a13cc2791c7e048c6ff42798242049c70541db8c7218c41e286c50d92675cce499a1048a04340c783dd355667c4cd7410d86f2036c2cc859b1c323a8c73e8363188230f46218c3b0de61a04ae640dd833e056a05dd9c90d9101e60d49786801f06945f44001801e01e4000800f013e4a7c0e183732aae58340cb819d019e15ac06e959320f650ec1a78133237e5a3c1ac834f0676575c30b810d07ba02ea086c3e70ab2317cd1e905b225e0434c708c9681bb027c0078001253e070c067856d0ad658340d780dd01ca0c6cc04870307cd037600081c3019e15ac2b6819d253e06bc007809f069e67d46cb9aeb07861c0a067c001038606740cd81972c1a555c1b9929f001e076cac9943b33ea04ccb4780cf0ade3d9c95f821f04f2156418c40cf8ae2027c19d800103860674b06800f03b6564ca1d929f032e1544aab837302665a3c0e499f506b20d3c0cd827907ba156406782790eae1bc42da8721171e64a406e8f430b4109e6d7593ab0ab5078e68a8cf11a02345cb638d1881bb2e6cd1e80dd1ea9076e000955f0002070c0ce960d2aae4a7c007809f33ea365c31e9aeb127604ec39081e282771a3c6c6410d9eaa42dc13d90e481bb14cc80391331f6e42dc8809129024a1c9c24740cfa0c6405c8989109238e43ca000c00f000201e63a292ca80eb104c5f09a188003003c04f8001027605cc03a803b0356069cb4080790ada15ac1748355069e50ac41991bf166a02ec1ee89230e06044cda598ef1aca03bc0a2840281770f9cd7599570202316203cc13b0aa2003c03a9681034e06ac0b98001013e0ba41aa834f06b250ac41986f117362cd405d83dd0ab21d5c03c80dd088e27944b990b11fca428483880cf006a03bc1b0810b045e4e5206ec571257e5a0406e98a319561c9c0ed4079ad0206ac0d3942b379e132c8e8897327a601e424440bb813e003cb408355034e06aca158b3506b22e6c4198101069e154401d833b07ce6bac23f97950c9209bc2028971328e132caa296851552173455f40a787ce6bac1979795017501d604f8075014e14c40f140a7abee01d6170813b05a215ac2b6851b0a6601d42438001035a05cc00783c5013e15641f394230752101cbeb852d06aa0d6425299f1093a55bc3508499088e678413c841f091625848d4810d014e54542bf8c9e89173a6c6c39a950afe2dba20fcfbf2286453cab9914885c3027c000834f06aa20cc13c82ab05a246fc1ac813b0ad615b428d853300ea121c0d6800f078a1564aeb81012de60f9c23e8b9b1ab60ea42039ae50916107c170860f31361a8c55e85f512e6205a245cd2513021c9c014896719550b4603a8001027606b4007848b05a204ec03a8001035a003c04f85590ae20f9c1d484a520ee1c84a1142d180ea000409d81ad001e0b44245c40b0ab20f9a168c09f00020d5409d855100ea06b400785590ae20f9ca118bbd0752101cd9785c680eb000409d81ad013e01d43b481e280eb000409d81ad02e6003c04f80750ad6156c1ee8355069e46fc168809935de026c3e3801f00e6015caeb821d08226a5417986930fad0b461ac835507ba146c299883303c60aac3ab82790e3e10445cd85b51ab66d6c20f82e10c1e1a4c16889731f290b46307960505a10b86655810d15690b4655e86c508d208fc30a4075800204ec0d6800f078a027c2a8855b07ba0b4404c87c700ea01cccc2864b1f9e15c2168c09f0ab60d641aa83dd027615442998173000220cc3ab8279055615c425482d11df2111c4b98f9b216242845c990712a2e08bc3c986ba85a306b425a84bf0c96104416882e115790d1e28486c101d2) (ReplayFast.packedGroup 6 0x1d64b298525056a3b2c32084a70102190c377859907826c447548eaf1b8e39742a38a311392078400245479c8204a47594545aca6190c31884f301c21e6c2a982af0131149637487330552670409a86e90e660aa427999d1067618c424496530946190c13982af0aa60404b2a96b736da5604aa599e31c4a004c1b684ff9cd625fc73e42a98c7218c407082a889b74b344d544cf9432287c4d58a170b7a2852201c4031cb208b472d436d9c2a0db220fc41f1d3a393a252c039006637ba251cecb08b2116c76c44898dd2122c39b428b82d626ea071c24506b502060718489000e040432180e30912066c0c9864109460204099828b30420722251c0e30516598a071c6e90e6e038c2478135238a5a841c284a326b511fe23f8e4e89470a2c32186ef0c621d642ad9a87343e5874aa896ad09d64d02247c0f3292e670ca719b6116f1038e374873701c6122c1c040e389221ba439981350516190c377859f01c651b42478551000e680c2b583550202156ccd583c1369e12665a58eb8891f04d4374873301c6124424740e38942038cb2a9550892318c40c78cd706aa1d62247d46d0516190c377848b078226d432186ef078238747139acf07a24cfa245c6e90e66092cb3244898516070a20fc12b025238fa201ce591d010db672781251bfd0a7e01b80351c050a2e14f836d0b1615f43918ecb0dd218e432186ef0c62166c2cf859d0e661cdc09a9653080603ccb5099d5077613ac15a858928ee57e49a081591df2018c14597ab0d46587c18a952d0abe5b3c20f8db91c8239345c98e3904fe6eba20fcecb08fe04a422d841e88ff37440b48eb2883f593c765802f25b2151c4318831083e118673c82251cc5107e7658e7f09de3b1424684ab1b650a2eb278ef92ca63b2c01786390b3218c42cd86c901d64eecd2d844f0516392c7278e3d1bfe419ca98428b88c2107c70a8ecb005e1e1496c879105163b62230ce8302d23702201c6e90e6e04d4399836d0c861bbc1e083552c2d0a2e6e8828b1ccd0a7e2018555053d100eb0a85532ca90a7e37487370e660db431c86430dde0f041aa858907d613cc14f978f33590a7e31c863123c60384445829f002a587cdda42bf857e6bea1b6c58b0afa1c8c37482e108060db42c487330e6e154c2aa96552d6e594c96b847f01c262dcd2d844f28ee3764d6884611c4e03bc706447f8c72190c31886c9055e66b404d4461b5a23acc70685451d59107e11682271cad100e2c5836d07021ba439b855525ad0e06b3888bf1b72059c70e436d82b60b862be856103f10b5e15a9b1085531b24cd641b3879a32520c2c69f31c9044e029804d0a250376bc89729055101ce039807528ee15b4afb407380ea000404f80dd0352067ca35807501ba067c000836d036601d406e81a9007a000404f811301c204b407882d70a5e14c43788331069a06142ac923935be6d3c03991d912c26c446cc418581c25ef45c892cf0d721adc235411380ea03740d3819f035200f43518001013e03c4089855905ae14bc29886f1350a0cc41a69b5936220612089c07501e206cc06e803d0002027c16b852f0ad614c43789a850662156c33282e130361a4c089837912466d2cbe69aab028a31ec8b28b9485c35524b97969f358506ce03a80dd033e06ca16bd5f700e90376a3b807581ba01d43478747008a01d43a380dd0d1e0004bbb855b0cce0b84364407581ba000404f82d700ea1d2419797cb078218fc03984a32be2365a03ac2d7000201d41b6ce551d76059471b407585ae0db406e80450d2201d434986332c650db603a82d701ba0db433384a10d92365c3498d612c650db60008318808b03840228b9080eb0b5c06e8001013e01d43a4832f2f960f04abc863f0c92128c2ba887b0aed01d616b80750613172c2bb407585ae0374abc807485c3038c2508b9085af0374000809f00e20b5c19782e1034a054c2759b6127f618dc31f84612f5a5ce4363804d000257bc04f832f0e926b7ca1191bf0b8a1c82170cf2d01b90b5e5bc80dc8163131c05884da81bb000406e814083b312e428541b38002050206ec001013e03742ea81b30e8e1a3cbbb855b0cce0b5c079810305a2623c0ec832f23b659449d5835b0d826da216bc1b30e8e1a3c06e80012eee156c333972b0baa027c0798bbd02065384168988f2846204c0b9856d03b20cbc8ed995b0e3619241849ac300a20e44170897707b224820d9c00101ba175404f80f305a206cc16b94112f120554be894232ca2476c3249411065e1d241ad99a3048252ecc628721009a46fcd6142d78002027c16b836d06321564d888ebb0fd50c662ad866506310db6079815f002a68143348319068e5d6460a4347862e040cdb543198eb2156a0d9c09f0002037407982d10baa06cc3a4832f23b605543248319026a0e44028824b35861244d874319813e000406e81b323b6192431f85d501e653841688813065e656c0aa94110e920d6c18c8571237e62e41a3805135850d1e32486372e961764d61892312d224cc94b89288633027cc4f8bbc85c3224c65c8525171506ce0d980f30d222ef43a28665311d0766db081d885a3056ca9d91da81bb03cc0d29a3b173e47ec332993a811f00ac78a400f879a0f645684001801e04ccb308001001e027c94f81c306e6066c9b14049aac666bc5ad400f8002))) (q (ReplayFast.packedGroup 6 0x669405dc0430b32582cab18a708027003c0028043338e01748f3859b0b32003c021863100261d64ce3846700ba6774251860f000a190c377946d00c60f0405d8b4b1d5e3ab47138195070212420cad7bd2d02121c6f68a092ad102eea3684a3017606541c08a1a832b1bbc2cc859f2a1201241ad40bb8086020604f8a1a809316642cf9509062266ec139804325220cec2474013801e010cce3805d33ba001400091e728da286a007c0050026012404080430c7218c4000800e8093004c0028049010318c43ac4049831e1664021859b0c1e18e431886c933e2010c2cc8001031e167ccac9a8c8027004c00299f50102004c00286310c721b1402199a71a7a582cb29984f009102060098005008666da031c0052c2a076a009c013000a010c31c863100c6010c31c86ef0b3218c42cd860f0d461b2405d99a133ae68ac11182451cee191c1ad809f0329004e00280810d46010c00086390c62004c36480bb2c6a675cd1584031cee191c0cac41f002617640218ecb005e16642cd8a251446287c50e94171dae3a347298ee71d4623446d28de32cfa4b9c98681e5100e61141be4081808600042cc859b0c1e004a031c6c50e5d004e02186390c62003e3629646800b16242aa858b0a4a003c002857d0102004c03140dbaca20d6a031c0db338a010c37782a9342e01748e4835b00865942009c0f30c8618c42cd859f056a594c8e78013056a07742784013853e0db400984a31d9600bc23f80632c160ac496c406384e6167c2ce802900c6128c02185990b36183c35181951ca605a46ea41959d5e371c754884c81b7010c31c85990c62166c36484990c1e0652040c36d0026003c00284a30afa010c32186ef0b32166c2cf8381078217d404082b32c260a7c16b860f0d46036ccac81bd056e37141178e5e81b7003c002838106da0acc32186ef078215f42fa80812c260b5c70780db26c50b5e02186390c621b0c15892e91ba5036e02185990b36183cbb082d70ace06ac24580da85af6a1cd60854713fe372c50942b38c861bbc1e0857d0bea594c16b4081808618e432185990c62166c36482b30c1e0202279cf93135113c602185990b36287c5128a1d367a288a007c525001d123e7298ee71cd639f46d2812912fd12261709ad0801f5854002857d0c721bbc2cc86310b3e004c1b6800f2a12123c1ad9613053e122436185a08913010c2cc859b342e183c02e8489020a154c00e9676891f0014b0a80430c7218c424786c32c8e12967298eb902ca38d2247c0052c2a003c2a2833b0b32167ca84836d0026190c25180430b36183c244827322aa13fa244c6390c62154cc2e400f8c861bbc1e080430c721664318859b0d9212643079653334e0abcb408dd9001e4ba4dc78eb6801f010c2cd85990c1e0b8454b8b1d001e1222230c0430c7218c4d0a41bd891e172c0de87bd106213c4230448f9d9600bc025930710a613c47264081b34e6e3a002c4a30afa010c24784a5334a129c20f84f304f203cccea8ef9000a04b4a5e851b0a5e0204765802f1dce39acd058ea2800b1ba431c876d334a010c318859f2c260a7c2d086c3368e119c29a96e30af635d400245a18946010c765802f0b32166c307960b1cd24b6477344f38086123c25284a72c26669427945478dd218e42b19af70ed913ce20f8be9000b3b2c76f8dd50b8e0012253c2472a31129624c83550d75123e2a9848e8933010c31c85990c62166c364860f334e582c69e448f808618e42cc86310b366bbc364860f334e34f4b0583552c8a13ca245cf431d81010e021858b09160dcc021448b891e122c73a980500b64b74021448f80864b7c245c6e90e6e122c37487330086555c66c448b8b16010a244cecb1cba169475b42b1856208dc1158e6e85633a7c1148e7a85533b2c2cc8eb91dd6375464c8e6a84ff558c537427b8e1e681a0f0c6811aed0656b2980498c8618c415885990091010e0219618810312949258e768087010ccea81e101024d6c2cd859f2bf218e432199dd05e639f42cd89df143e08344f7404383c2592cb2986e90e66677404081950086122c13d86310eb20ad432186ef091109ee765802f1d66389c2a38dc71cba3a0c738845b04f600dc98440438942010ccf841e1855267542cd859f2bf2593c07996a12ca6123c77c946d056a190431884a7032a02042cc859f0b3a28bc53288f913a2397c754802903c209fc0318db91ba204a42d042a981020654154946d0916190c37783c10c621d64b2982b50923190431884a7145e2d2c75442a9832a51b4374873305521764b2981350102190c37785990b3612445358a6511f2299c37c9b6f14d219e424583c12a5e190c31882af09311b1ed53896c8d8315cc20585708d77190c3188d9533fd1a860d495c0832b1ba439b8195026a134404086e90b3218c42cd87332c3a1764cee824b27764964280850511fe680c47a88f311e21c3c219846f1089191e6bc8eca832b1ba40ca8736856f3b2c0178781260e4bc47268e1d056e36e22face411c4e38340ba8e411d52371c3c78e268a4b66fcafb448987826c420cac5252ca615f42cd859f09126754afc85f5032a0db22fad64f1df2128c3918ecb005e171c96c85a12c9237422e5ce39044a38ea2e3ce6b044a39f22d0c4a301021c8c765802f0f024b649788ed92d923742244c6310912) (q (ReplayFast.packedGroup 6 0x105c37497a30cd20744131872795966062381c6fb0df23022318caf51aaa31246ae8c0b027e195c31846e98e061ba437d86f9153a306a374c6e9153a0f5c5e9947f027e2aec1fe8aa08e071c0c37d86f91712306c6078b0915651c0e374870307b20f5c4ee8b2d16122a22381c65d28fe36043a7813f11922bfc8ad92568dd3174c27f45cb95a6337467685cb19c919e65698cdd19da2e8409f8b8d344117d613497a307860564a709a5d05f20c4c10e450f8a1e107c37c8add1a6634142e58d2a8a1f001419783c507b250843f881390cd22d545b2854716b913fea3f84ff1b01129e15a841f0df2129c61d44f1865e0b44a1044a795ba34cc682813f07fe688220fd47f1b0204fc56b42b5953e2eac597813f0df20f646c041e383c6159c15a841f1a7a078c2538a5d14fe2a04cc7856114a1107e20f856703c5107e20f81e3094e2a1c33d856109e1107e0f18567094e0ad420f8a5f1e42298a20fc1e30ac20ad4253841f03c5135651c998f1455107e3288565083e17d43798a39270e295a253c5c703c72c4c15a81e3144a28642538a231356284c2b1855f09a9129e28784a68c87157c9c489b089ab1bccac788c924ea234442384732712153426a8a3a8a1f107c379958f11a22324423927522b6625451c84732712153452b855d1492135633e84d5214205dc257441f946a235c54241e3856a078c68d81e315ca143c20f813f03c633ac23985630abe153467e8d0d10de21b433e84d5108e4c14b6384ad289a34e42168bb30e361a542eb924f040a310ca2a8c8c8a1f107c09f81e319d6351c239850e883f350c0f1c41f0c86078c68c435d8de6563c467882b0e7a19e42f0835d0905078e379958f11a2158c2af8cf119be5324237887103c5190e68c86f32b1e23248ad98951a39116633d98552b35107e37486f32b1e23248ad927511a220ec328989508b2158c2af87210c8611cc20f87030a991c8609f96292c0e15342398d4888b31bbc57a845908e615742a68afd09aa1c0e85081632a651bbe09f96292c0e15342398d4d0aba3552374cae3027e33a4239943d0a9a490c469959b24f60f645ff8d2f28622d82320d7870c811aee09f86a9ab86581a323cb2915ea4e24583464395e22bac57486f30d99107e2b1841f09aa4e2457b4641a6363e4c31cc0f329c118c628a8cd089ff04fc58342b5856a28840028b13000e13fc38c85a1284634fc2478d4119ce30fc6449bd7297d172e09f85478d025b1215ac5a1056a172c2b085470b42289a2fad23f11ae28a22e5c5a1056a171e2be85a58ac235d22d0c7470b3f1c546d6859d34a916666fb8ad288b32c1c5888b2b15ea513c32893df2b36505c60183d90d5234ca15ac57d056a166428d888f0e324d0c2ce9a3b1caa3b8c71b80d32616149470d42b58afa0ad428d888f0e324d0c09a84a302b616747748e551d9a3b8c71b816508b23aecd0e94ad1c351676002813527ce6e5a251c0050e92508c9d14499a34a50da15ac2b502b65e1c2098f9315ce19ec251849886ff0dfc0a042b58af65e1c15a859d01e6220ca708d470b3e4c6c573459f800a48dc09c8749082e0ed4ba186f12d52119c39d91b30b663474676943d1a6516766a3859b078a566c245c8c924ea343c68e935d19d90ad600287490af65e1c391857d0cf60ad409c80f32ed648dca71888329c23be4299848b09324c6cd589435082e0ed4c9897430de2117cb54871700be119c3ee821d35226bec11592d9025204947f2448b8cf6194493b8ad91a02337c61b81092bd10ad6002867b0e9215ecbc387230afa166c1e2848b09326acc7c998490dba6a9415a84cb082e0e9cd5782e711821bc47e19af30e621f7459a899b25b1166ea1094f701ea470ca334599944e151e33d85459432284c6fb8a1689ff15f46ba44f194c228dc6fb8a54894f26cc4d689bf11ae2702252d24f13bd128ed69848bab36122c464915b24fa62443868aba89332c3c5828df715e512467ba9af71fa102a604d97bd00ae02a2182c2350609123e1e88c888917566c464915b3122528c61a447fb5666bdc7c9446198ce2d5220fcaf109aa2bea201c70130b102a6b5b809901360bbc00f80a887031c043858b0286ff5f2c3d642b5ad6e0ad21bec9ab07fe27ba1b6c67b0d0e290a1a3cae507ae2aba178c41735d50b5e4ef83f714010ade5148a2b246228ca15adab302365fdc08e42b3800a3af2158c80317bd0aa6344875e853f02445cb427f81066e9a0edc32d321d003e091800e83a319a4d1941958d322f320c7c28d03a102260198088821b1c54a5540bb818a4bf2031c74927f10126387979880871154a98401385e25ea2007c22906fd00160029a0300860434020803f007a166c7738e192c7e262c76a4005801e004c002955e8027063c00781950026012405d99c5017616642cf95090086166cc46960b14f234f4bb099bb13c239f410689fa8093063c009806334563b4c00781952ca60a7c09a9653056a010c2cc988d009209fa0c7c063001e010c00281950dde027c0ed835b338a063c2ad83470e5d076eb298063032a004c0ed829fb3e20aa20edd653032a0ad4b0a84a480c7018c009846080c7018c0c7800f000a67140ca8043013e1bbc0de4063800a010c04f8195001e1bbc2cc859f00c60e04a8481bd90ea0d6a0cac00f000a010c0008013094e) (ReplayFast.packedGroup 6 0x29ec52a84730cb21a0428a854910de21b492188471122227c42c88e124ae05f44df8565148e10cc2598ddf12f24ecc256852b019201ac05185df08c667a20bed19b13f903762d7817d0aca03741e28283345e098c2759467066e470a141c3951c8a69bc08084eb0c6e18fc324826d04de587c14140dd8aca640c72280dd0ea623248ad9299149e296ca888a4082fb16bc2bd80eb078a05f42538063345d05f651383c5072a3914d37942106fa04e450c8a170a8e287a0b7c10109e103ae50c8a1714263a1c50e40dd9472298c53a8e8714ad02de2be85a5000a05bc1e281e3016e6b4c1a3828d0e925de408097cb282219a4131919f246e105cc0e949101ba05f205bc0eb02de02dc0f1837f1a8e346c675813f08e6153492188e10aba612c67e437f86fe248c38086f30aba10046788cdf34b261c21bfc00507ae0f441e2837f19162ffc33482630e9204048ed97cb02b26074b95416f82de03ac2458ae515b239442ae8ad489172b9c0b7c0eb016e15740b7848b1a3604fc67e86872c0e490c470919b1885122e24588d519e1122e2008e5119f5100638086f322d25df20b7c16f1a8e100468e877f0ddd10066cd8d5f0dde04fc32e92431b02234c61094310cf105be6a3816f0de6100432e874f119249d43778d1c880335645b499b90ddd05be6cd8b7f1abe1bbc09f808510e61ecc0b7437f9b62350a146ca8f07b22b920ffcb5507b234320d0c3c506fe6dc2031c66904c6018a0bec66904be0c44cf69760822f0014bb586632f365cac28740eb816e078c2bd869101d619a49a4978f37864c640ff815b051a045cd6992a102fa100468d417d87a231fc640998f1915045e2bd817d03422b9408b8ad883431804595417d800a10540d0817d35de172cbc382d9154e38b40ba8e4682fb5e1c0be428d800a19a4a18942f0cde18145b983e505360a3446380ff292107fe002857b0d225e3c18b9bc30cd21d240e8826323960b642029b332ed6220c08080f703fe467ca1a931b2125101600286690d22472c131942f0cde0a6492e80f300c503ae2bd84a903c61a8c075815b07ce6c440a09091224a448cbc396b732a237f21c0c13506ae4a4208bc381022e1bcccc7916924022b1a08bcb1f15e23a1c58140eb81d6045cdb881bd87d651245f2411783c602dc07581bd0afa04042028ae50202045c2454401827e1002245c0050e9215ec25486a329ee0aacbc3835906aa2cd4d599aa50dba2e6c41982d909966abc277884f25fe5c942a08cab27a61af46b289a5006a2c5a202c48b0af613fc1c094f7078a2d9c46481030946456c3b0875d25320fb434497a33026497431b8269080a4c642e28aa489ff53dc1e28b670c82232408184a307da456c37f87608917122c6a34117ad6e026c02a81173565122e6a286f329ee0f1468e84ff0916357432d8b68837b15ec348866330ba06f4100d79b07d65de20dec6630b6a0d640a040eb8e9215ec05b81e32ed648dcbc883f901d66dc41f581bd223a448c7a8848d19d506f6bb5820107d604e40de85d3070218c20dec3eb36e25e1c07994e132a103ae0f1857b0e925dac91b83f90d2202dc08094e12dc606f4075864115c9100631e924311c22ecc2009a211b521c046c540eb837a0b441e2813901d618045b388c924ea48bc56c46018c8e2c420dec005246e06f436596cf0b8a6c4a0ded76b334606f2075d4e12f2248dc36d86cb01d65b3c300810323751b6ebb599a3037a1902245c48b0cf31d3c99b86f31b5506f61979435037918f62a688b108e6354a318c6310de645a49178a9316162bb46e78ab08c632a645788b1f1b9e2ada2e9cb1115ea174c6518d808b374f1498d43f9800a1a44331953705be5e6c16c96cf02025b8a05bc1e30a0e02dc178c71902bb1ccc2ce8736816f00140f182f102b602dc283857b0d22166c3349bc305b2172c5959ad3161e2c1456883f902b9172e20a978717c1166e1f39b1115ca5e1c209817c85e300140f185070af60bc4334843b0b365f2c318459b894e143e080815885e3078c2bd82f10a1e129e3488e452ed648dc8e2873b2d9e03cca7096e285e3078c2bd80b70a0e0404197811d0b36508425382f115c9129e3488e450a0e09a425383550e76172c3058103062a18f22e5c0050a0e1cec4b0810335525602178c005082e0bc45f0863705b1166e080857b0d220cbc7228139246e220c0ac8077320e5b3c224873b0d96016402f831b0bea0d541f686db1a36351c2a38d0c8a1f0fac2cd44a7800a5adc02280990d966c2417940b783c6129c2e583e516e6056c2bd850708265e1c0be850f000a1a443349349378610ecbdf80b717a1172e2bd8101023a172c287c15b0a1d172e0819a4a8a1f104c1f39b1102fa143c05481408a1f104c05b9116894f078c2bd8e450b5e129c2e5850f0c63001434885070cd207441319bc3082e5e8c39345cb8af61a4472285070b5e0404278850f9a3a2b6468a8d1316ae647c92b86f90fce65c2278c0050cd25f2c8fd9410894f078c722857b0b5e129c27886310e06315cae891692efa2baa278c5af0d2248743749bc3345e0fac397911d22466e3424683ed01523d42253c57b0d2239142d78101065e129c33c85f507da172a253c32f0af61a4425385f507da143a253c417282213c41e284a68e5f13fc37d86f918351ba600285070b5e)))) (q (q (ReplayFast.packedGroup 6 0x4982320c005366118f60029b2883d300140f4418b800a062a318c0052d71181600293288c030014d6c45f5800a50ca2f1c0052fd1174e0029a648b970014baa45bd800a4dba2d6c005311d169600285ac854f001415345a1800a4742211c00508450a76002829c8acb0014d1a4547800a68b22a2c00532a9143e00287f689ff0014ae544f1800a5242277c00524a5136e002983e89ab0014b9544cf800a60f225bc0052aed12ce002977085d7001417544a7800a5c72245c0052d3d122600284b685a700141694481800a4e8a07dc00501f50d2e002834a88ff001435f441f800a55ea20ec0052af11016002956a88070014aaa43f9800a47721ebc005237d0dfe00291ca862f00148fd42e3800a192a165c0050de10ade38c8b48856b04fcb0342b187a2322a149d26313e90a0e510999b142907fea8789ee83c70fcc4fe401f8aa6007a0dec375348d0686b618b5e831b5b0c146416f87a2320209dc3d10ea9046e09f82dc82331a242a241178e021c344fd40998c6e18fc361406b828a2eda024d467078501161f89488803f0114512804500d6078c2b185670abe007c4d889b3135a26bc9ae886f248622444698099137a16bc02489b735a6657a04cc5670c8626ca024c9a70e2a391425293011371007e0228a13008a01ac0f181190ac6012400f8a19257e0fb42b38f13378a271c8db8a00803f54dc38d865d0e7a1a3c2af924f094a285450c8a17143a007c237935d0b2261844e340498ac6159c2af8049022e288c3798099140e273c95789f4822f1a3c2af8669022e1b0a04cc6f3271227cc50292af139901262b185670abe02644ef811b14b6292c51e89f50d0a10cc3fe8109041a012208dc5630abe277c50a89ef143e285c10682e28233158c2b3855f1b5a391408bc5d9099d01160228ceb008a01ac08b856715c901263718048822f078c03580450b42158c2af8d431a1a346c67e87052bb204fc239886d10e621649598117191a699c5d99bc518862d8c1f88f24822f343428a8cfd188604242959a970e364afc92783ed031a2eca075c17f1fed0326be095d8803f001433491cb083a0ac4013801f09090266de28116808b0a0c03581e30ac6159c347855f008a33a466f8ad319ba336c3798721027e1454437886d10e6490c42388590f6a234ccb88b510cd26f143618ba10bb251342de8ce5257e30c41f694ec808b0014141806b03c6158c2b3868f0abe1d1c32e80c902b604ec237816f008a4afc1f680990cd26d1405c9bc52c4e59e408d8b95234e2e9a04cc005043604ec0ad868f0e8e0f9cd8880eb203e4144b5b8b9101323dfc02c8055004200742558119088a3dca022c13b02b61a3c02280eb0cd26d14de286c324a2176408d9aac82df1224571829315b104ee63e83d1056d046ebc3816e81d7056c08d83e73622086c44a904f091a3c32022c0050d1e1d1c0228b9100b2015c09d40c9800a1a3c3a380eb0cd26d1405c9bc523961b0c18b93610bb2047444184f101921c6c95f841d0ee65bc2064d251355a0324849816f89223dc405081fe81d7046c075871b249e05bc0d0816f037a0a5e002942283ff12347778eed02ea3bc20b7d76b246e57b4222805900be119c18d86ca82372b8c56c828d052503ae00281170d1e1d1c075811b078a6dc414b94d082370adc23781ff0b261a0c16582b502361b2c2ec816f253a223491d97fb0e422d5a08dd7d1023611fa165c663230e1b242ec82fb355a05bc05082ca83ff34dc1498d14822f1a3c927944108121bac1f581010be903ae08b82b506fe0f641eb81ff16a62d5c075843301421a2ccb7437fa4d24e9c1bf931a856b0ad45d3437f84f2654216fc0050e8e6af215bccfb19e20a4e379841e8507168403542019bbe2f1a0e8c21b02fb0a4c561416f986a30dc2de8c3c81d72d740b78bfa819333bc6198cf119ee632c9ae40b7944601e6500949d13dd01ae05b81e300d601e42b0855d144a03240be820109b603aa0bec9c125422a1451c8a631b4e2842064ca2704020324de289df315a03aea58865d142503260be80eb0bc6285203cc0b7144a078c05b806b00f20a0c0e885650191074614184db144652c432e81d085074a845428a3914c663ec52b41d189aa28b20bec65f0cba272203cc1e3016e01ac03c8565144e03260be990304021bcc06481d10e99080651a8a5f248229120bec6632a6e461c2ec817d0de6032415b939103a31f9ccc6417d94a629e49188a44819328f451d9389145101e6002874903c602dc035857b0d22289c06483c52ef201e4c8180eb0cd2098c0e8978f2922468412096e681d70f14d178101065e288ca5883ed05a20ef203cc0052ef21a443a486632a6e0b7cc1d925905b217642029541022e0fe41978481077a0fb403c9245356626e2064c06b0af6289c20180c932061d4c464915b01bb0df43b040c9800a1d2433182df24b20b642ec840504020014202983b2a6e198c348810103ea4974c1f89df2fa20454c568359248a65444dc406b8a0e0bc403540a3a6861674447406b80d639142d780a3150e4d3451b8a6114e629ec52a8a0f0a2a11cc32c86810a9221bc92198f90f12278cde289d8814701ac72285af320603ac50e9b1125421be4de28c571e86522a035c0050a0e01ac38c95b9268501ae72287dd0b5e4d4406e8a871b0a4d3451b8a6114e6) (q (ReplayFast.packedGroup 6 0x3cf412190ad005a015c02f805b2356092c111817321ca20c47d48845034e3fca422c1730446015c02f805b2356092c12190ad218200b440c90831e7a43944188fa9019643d409090f329ae1e94085883583464102418c0cb218200dc87a80652d3a1e5c879881b825245da40cc5252c19205e0cb88158a4a070a409c0cb018a3cf4a6f8fa88a4b204c2928ff29027204c2c490f0902743cc22f88131f52162c84187e90afa10ac02090eb0a4655d4b1548138b1600ec215480786ae42b2401c3571f991ff6d3982ca8fef03140db47f18fd226aa3f7c3cb14011fae0cf8ff28fd31fa40d79ab50c726ada3f4c17328ed04760788173023910eeb2f99f10fde5b5c334843a8fcb092c8dd47dd8b223282163c24f05fa0b1a3e3c00713cd1b66dbd8bf289b7199426d462b828a609c1d086d90dc6490cbad862b0c46629a1d2c3f30e1a0e84921975b0c56188c40a83a48f6b0514b1447b3800e289a3cec79d111d1ebe2c5842a8f3b1c64283848b8e6e1c642ce42a38cce11ec348933d09160a8caf84725b22628921fbc3f734891c8634e876c8e0f0ffc1f88c8e8d1b46bc0e791ed300d042e0778367021502260328033019600ac04496dc8c6305fc16080ba8c0f3e841b18f768a4f0dd4cf0444986d61c9429343b382121c1a19cdb0b0f050096aef868f26724cd43a384c508924d9c1718025004e0ecc19c45f787f256922c2d0230c6113b639e8c2287ab0f548b044df83d21c5438c857488bb15b452c43998bf21cca19ec00714350c0e32997e285ef15842b6839536ad0a3ebb295f30482614a0c8c1912f9502fe000831880f7504c03d80be84cb1a342fb992a83db51343f294b682cf490c9ae40b3a4861dec42e96290b0a1604dc9928681171c54c3d4013851e0c64003819d032651ac17083732c1a555c0cb819b02e6022c00980b30fae557c0b398ed28d604ccb4782ad2a865f343d940b3867a557c1b9960d2aae0994a3582ad164207c4108819880270a3c003819d032651ac17083732c1a555c0cb819b02e6557c0b380b304be004cafe8ca5281a08720b3c1372d1e0d5c15640b38f5e0cc4390408b8632001c0ce819328d60b8419e960d032e066c19d81732b2602cc045816707323e940f687d709520c0c86b91211f4640dc7f8812305ed0c0e4ad83031ffa3fd47b6823305821f1ca8d430380560c0c8218f7f04660d84091806533fa137c3c143038056471c7d596bf21fa239c87c87970f3a1234ba688532a7e0c0c27641eda1f6414486e91c71ffd059e003819d0336064ca3582e1051e0c640b3408b81660c64003819d032651ac170960d2b2653ac147833d2aae065c0cd81730116059ea35960d2b2653ac0b3408b92b63d2c7fd904d1f62436c88890f700563e9407781230466444c473918d221a4ee43c2885535161e7c045910f08325ba4a4240b38632001c0ce819328d60b84b06959329d60a3c19e819b02e6556c060845d01661ed4be687d7057207b4d8886070ae107b619d8eb120a23ecc86e967b06ae0d343cb8f2321661f0c11681ed0cde44623dad46b069a1ed42a385708f6b1d14d888ea68c0f1d141a6854681670674003819328d60b8418c960d2b2653ac147833d06e6066c003946b02ce445c75d97cd06ae0d3463b992d2fb202cc5c7843f07f200a20b3db111aa257f4be68f5502ce416a22ec007033a064ca3582e130650a3e18c8007033a064ca3582e12c1a065c0cd81730ada15bc2a89ae90ab60d4c30387d728760d4cb06959329d61d1c19e946b06761f7414781330392030422e96f932521c6c32c982488bb117479b87b5046608dc87747b596421ed4876905f238e40423dac971129e59bc809460786a65834ac998330676181a3d9c7b30f6a059c81c8fcb1f026b5c81747af84323062303d055222e400c87f91c721bd0e66a758f4b1e063c3479f91c72abe3cca147d60d29d651ac19d87dd051e059c1cc8ef71dda471c779439980d20e643da8f3504661fa415c87ae873301a41cc87eb18fe322c29c8f3a851f6e8c3038f0f1dde3c4477e8f0902560d84160828e8c0f6e8c01587f11f123d947bd812b328e00d430347f1805600cc3f88b2120723f2c82c845f0246181a3f8c0650fd640ecd7047eb858208cc3f447dda9d61ecc7a2813303921fac3ee8f0b209240d413e8de116a11f760b387dd1e621e9416087990f7d1fae7be81671de91f761cc81671e023d1c0779b6729091f1e095812320011ed679a8f051dee6b5c79447b39e82059c82247afaa86507a18cc3190f37001c17095d50b8d1e469a390e48f1f06a495f47898cbe1d3a3c3c67d11311dfe00389de8ee7320463f938918f51d7e6cb82f28eab4c143834283944e0a0c50c472f88664eca1bfc66906fd036ebe899a301b51c9ede284b326be4b22390c1f106b51c1e38394b88e070acc39b46f18e320a5a03dc07b05c51bbe17e8b948857155421540b98d1e02e4c2e46e9827e68fa36ec13f1e391b6e3879bd881ef03dc9de93428857162400f4005800a10aa172c00505c90b6600282d88877001421d46b5800a1ad2126c0050499080e00282028173001405c40cf800a033a03ac00500e901ce00280728d7f001459244d7800a135a341c005178519e6002894c8cdf0014dcb4659800a6a12325c0053151191e0029b34854700141514643800a) (ReplayFast.packedGroup 6 0x1ef43c9879f0f82201405299f9008e1a2c3898515065a072c389868b21b25e2c1ab80d5005a42b20e5c0212106048415c80031d1e3a2c3fa90c1240e0864aa187e1039642b44d288b503d61bd41c1412f8042420c0ec8ff3000e04840628173040e000c0109083024e07647f9800727d2436404b82090d1603bc1f68069018a05cc0a8814f08ea096400382b90042420c0018e8f1d1604bc3fa90c1240e0754aa187df215a45d41c693210c9a0a041e2833f055e2cca104c021210607647f98007024257fa103c7ab2e6507660d48126832b0d3c1654127804204e404e81ad012e439416290c10572000cafb856d0432655cbe640d58a3612a4103820925121dd4227842f0832111487540978042420cb9887970f4603547f999f90a3603bc04b87930f6e14940ca90d92afe437c0ec8551024e00020ecc02121065cc43c987b701aa3fcc0b981210fed06560b9802121065cc406a8ff302421e4c3db80c5021606da093c021210605cc879968b21d615fc87895f52ea1042e0109083000e05941aa90de81ab008484197310f261edc06281730a4a18d406a90d9024e55fc0db90df0e6e000206ac6351d224f941654097813a025c17790c10042420cb9887930f6e03140b980d503526c847f940d58042420cb9887970f8604e40628033377e001c0b280890676437c856950b06aa00b4112810a812f430401090832e621e5c3e18139018a00cc04b80d5215a00b411289df377e001c0b2833b21be542c1aa810b84e64364cf8812721e2439c3c240d58112008484197310f261edc06280d506ae0d6486c957f21bd035606a8ff306c6436409a9a4e81ab00848418173025a693c86c8127036d025e860802121065cc43cb87cf2dde42b44ef80898042420c003816506b2437a023c1212a3900860b988171fe6066c0c99041033a43940108089218243cc1b38fa9058a146c0928523021643ac3d387a50fa61e64b3d8047353e084c87885b72ea10226010851b102e3fcc0ce819b0006022404b8027032a64b4226884521d5025e8798021102e3fcc29190eb0a4a146c0018a590a6e06740cd80892bfa0ae47d4803502e6087410891ed2cd6329436290f504d61fb4b6590f11e7a6a7c01588850f2e5cecba690d9046204dc40396c08113000c10c8193033a655c0ce90e50006087c95f97cc8043064c820819b1f5201a440b8ff301de0674872817321e652143d28799004243c4d4f969b2d3a59ec05290eb21820ae42549069032641040b988171fe603bc87994850f4a1e640cd8fa9004243c4d4f819d21ca01a4b4e90c12cf60ae487a94d72a8642b2010c52533e9000e0019041034a025c879812b000641041b8822300b6439440c9083239243a419d802f08b600842bf90f1033e068cb9a906b0a660ce2010c33b21e6025c1b8822300b6015c02f852510ca4dac61c994d06be4302001c4530042000c25080d50a66025c09380210006088c29290f1011243c42bf90f28113296428d808910c643cc873854081ab008400184270a4a3a44b4080d5093a0764265863283b343c4de280b5012e14947488403080a0bb486090e506be2e7461c40d580de126c25e84b32a89022625090f101aa43a2010c003090e04e404b81731e7a20648419bbf024e599c97887b923bd000e213809700ae017c0b98525101214cc7d4881903b2420c06281270272088c02b805f21e2439c01080030952545c3cb8785005e43a2010d0831e7a6efc0444003a106026c04a8021088a146c001852f1fe5000e062812701de58f400187a52afe551c86f82a52159202602d80570a4a20240e490829013109c29287db21e25adc79e8223034e3fcc87396aa884f109c229c8192105109e40490eb0072025c1118173024e213c79e93450056032c213902521e1109e0b9805f00ae088c04b90eb084e2024820884f1e7a4d142298fa90a4a5c82229c0cb0056049c229885321e1114e229808890a7149428584a92a2e1e5cb9f90f2909f109c292855b084e015c04d97591ad520260cf842721d6015ca9e88090326420a404cf3d1fe6032c0d28809108b148c8794809812e3fcc0918371044605cc872906b18e661e43d3800710125b62409c1a71f51109e04b88452106205c7f9812310263cf424390eb21d2109c061819b1f5121164098f3d090e43ac04b8223024e032c42a90e89063068c7d44813890e43ac04b84a121e243a44188813210520c68758097102e3fcc091842703366a7a409c12701a6109e1118854812f4364121824b21ea64cc86c824b108a090c856802d00ae017c02d91ab218200dc40c9083012e43c40698223109e1e043e081732d060cec003928a812f20c402f85252dae4364121824b10626bb487488451032420c87a805700be016c8d590c102e6149425480970a26121c40990eb0836109cb494813a1b220c402b852502e6206484191bd012f12a4121824b108a42b4016805700be016c8d590c1006e088c99e86911c56025c40994df20823ea4a8b87970f0a213e09490f2908b214c87a4831a1b220648418243215a00b402b805f00b646ac8608037049643d479e8831108a06a40d281ab1fe641047d4884f10a7118c879484f8196088c02b805f0a4a1ddcb559a110f2643c42439a9b0952142a426cf3d21066efc0b496a121bd2116841812103523fca418c8192106))) (q (ReplayFast.packedGroup 6 0x4aa20eac12f03b215dc2b281d500d60d349a141d583661564284812f0386053c0d887d70436409a097c74503b2070c0d98559029e07542a3814734de081c2b48509147e04bc9a14207944e2864a038d4b142507660ec81c3029e1d1416585650a8e14c404f841309e507663a286eb0bee07620f6d7cd03d70dec84a41d9813e075650d814f036615640ea856903b226a20eac1c30a12501c22341b38ab2053c5cf81b30aee1594bbb971b03aa5ac4cc18485184e103a0eac1d506924d0a0d9c14f0e8a15a40d983d703d6075404f80b683d74f949a141b38ad2053c3a281b30a8e070c03980b683b3289c50c8a013452284a0eac6a3028e072e0e18072838f0acc9a141b38dd654e20a7c14f0e3a0a5ca6185690ab206ccbbb97c5038e027c4ef828b147e26ac50a89ef138e28641fd81ec838f1c740ddc7450bed06ce2ac814f0e3a0a5c2b285690e8a0e9cb8d85090bee070c04f838b1436279c4f785271445053e3a28577029e1bac19b833503660eb41ef83a70eae06ec0e384230f9a49720e3c32f013e0eb42d083a7066a615c90989ff13be071c3209b2d0d7d071e18e8790837722b49a1925d05660b8c26485348367053c19a8337065e15dc0d988ad0376105c1df826f316a00a20ddc8ad24ba5ddc3a2869f256e06ec447934327864f8c9dd41b3829e0cd419b832f0aee027c51381b30d2e110c92a94a730ae600410a82692f8652cc92e810f05ce06ec30c84692e8506ce0a7832f013e286c19a86eb0aee06cc4ef94b313ce06ec511837d022e1d8446f88970ab21bdc0e384db051629b4a91959d0fa9071e2629538837719acbcd41b38572105c0b1c3bf02a318dc3ac414f8aee1d1416585470e3e14c4a10874507ba1d5c00081c30716286c0a799e116723e4c20b82e53565053e25f84b50982108c1718417322a27fc4ef8be12196269c10689b882870c74019412f85666a92093cc8310d634a2087c7450cca13c2035c09f2eb2043c4da815b038600040398559377a407cd67806b16b233840d98d1080d76b3c5ac8ce11a22348c954808500d621bc35286a71076225c1bb410f8386027c1ee98230ab25ddca61831d37821eb416d810102060b443b484a28217652c3a74107830e050a07ec46900aa231435a996d2d0e12fc17140d5a6d200ca04bc0fd0676013c0298051009a0354ce58273002a025404b8faf00823eec01f8fa1007a3ddc1ab81071f3a042c7cd812112fe1284a8a410b809a035400a8095012e3ebc2a9955a81fb013c028809707123eba06ac0971f5e3bec06a8f9b11da05a46b896a11f69035677d80971f5e00fc7d0801723860cec1ab83551f3a3ed4cf287c910ce01047dd8107007a3ddc06a81251f7d035604b8faf009a556c2be80411f7600f47bb99fb1f7d025e04b80d5007e00f43038f77024601047dd804d002a0254083848701fa1e9c414810f002210947dc40fd81fa00fc01e86071f4208a47bb81232d11025e0208fbb1df6041c08580d5007e00f43038f770246013c02681c9037e15f40b980971f7d042e01580fd007e00f43038fa104523ddc091853304fe1e0a083c4511f7103f619d963081ab00f47bb80411f76148c7df4089833a071a037c4b7064500de01b93ae808f10740a040338042420c001881480430084879401dacbe10ec00e85ba8043000c3f881af000614940108f3d377e05a486f84df000100862928e91004241040b290df0002011c01990f0808f597c21d801d08d25a8c39d40339d22000ca3b8ff3083a3ea43f485250afe117c40889b50a36148c2ba857321d61c54254869b098a0a5c4258683090e5122010cf2d0007000c7d4883500063ea403790f10042420c0448f3d0196011c97890f300663fcc09081730a4a03bc0b19667090e1f6c875809d81fa5a2a037c089008e4bc4010908300de68c2044d0f30042420c04e90f10afe022204ec0031f52027428d90f300663fcc29190eb21d2011c41185250fb65b9424384192b8d02262928089013b000c7d496b721e6008484180331fe605cc037904110221284878406f800620c2023c0031f52011c03787b921e6008484180331fe604840b9965f21e2034c2bf81ba808f1ee4010908300063ea479e80cb008e068cddf40478042420c0198ff3024205cc0db40339026000e0239041034a000c2b6851b0042420c06a90f12e6a3cf403290e5033e3fcc8798129006603140b980bb30f20ff45134003808e4104010908301aa43c4b9a8f3d00ca43cc094803302e638840239041034a4394019809d0006149425485711ece277c95f82c5043e430206ac021210643cc01980c502e614942bf845f25f6022628d8a588067011c82087eb21e6011c8208021210600cc86c884d2e6a43c400185251d2215fc2a89a6d0a8e5432019c02121060484003833b008e410406280330a4a022487980d521e25cd479e816921be0d644d297532cfa43a206ac12102e615fc22f85510a36025eb0d811081130dc408381a520d5011e0109083000605cc2928097057207647f980ef025e0cec02381650112042c86f90ad21b2000411787232dee0d8c860821f014b1c5c39b404783b23fcc0109083024203140b98207004207647f99083024203140b981b7012e07647f980ef00d205cc0a7825902a204bc19d80212106048409383ed018a00cc3db87b90f76) (q (ReplayFast.packedGroup 6 0x12ac88f403d86e6006c037809508a6349200cc373003601bc04a80190ada10c200cc00900820dcc00d806f012a15ac476803d0112524c9b283d10032321c2588946812b00240ab88ed12362b6c48383d126c901be00d806f02ae01d4027804d008200fc01e805100a61d2419795d70c2e159404a89171236246448a8905123a19443799b4309060d9c92d4095865e002404a855b275613aa04ac04f009a01440299b61339501be12688ec8037006c0378009007601043ac9a27009e005c082989f065e1594aee406f809e005ca6c810480370054476804d26f602541b98141009e013402880532d59006603a8017002a006400d898732fe26247908984801301bc03a8345001201bc03a804d00a615742ab850c8013055c48688ed001201bc0fc8075068907e6003857d313e07e2089c15712361944027804d00a2014c2af855d123a244c91f890e80df09c4242815700ea23b4027804d00a2014c288806f0226082c4cf8945133a245c1e896ad13220afc0a2820f0c364a02105c04d00a601d4288806f02260c8c4d1867b1292082c476856b131a61344c9432380de24f447683d100de082c3288017002a057c15fc04d00a601d4288800909a2055c47698b30ad606bc4658166841701d402680530a2201bc089800909a2055c476804f007e00ec028891b123a241c328867b07a22274b8998631205044e0ab807511da15bc2b489171236241c48989110ca21ed48f9959080df013403a8009007e00ec028806f28220c94177820a80df01d402680530a220c8c47683730e92044c0ab800707d612dc277806f057e240a191c0750012013c026803f002e00ec028810528225e2418f820b80664d1cd53892c801309c40d280090b1a0dcc004c589002a23b4b2f842f0416055c03a804d007e00ec01e805100a614440898d6302820f9c96b82ab096e20cc59a832300122c64ddf44858b8e23b2217c20b00ea23b413882e1068b1564089420b91da082c1388007080e6d8403a84d112fa25b44998921354e1c3432a84bc84e3055c486420b82ae01d40268051081605844818323057d0706097857482af055c0b9803b007a4d04d594157809e0134b70407580ea013c02681bf04e20dcc03ac1570e96082c03a928f0ab501d610588ed038200f42b888ad00e9082e10588ed002a005c3cd815884e31e6c476420b807600f41059ab31219082e476879b02ae1d2c2ad88ed007a1e6c03a928f11da1e6c10581c1809e013401d803d04e20d140b981c135660d140b99340868b0d1413888ed009e013401e81c900e90d1699a83ed02ae23b4486840b0ada24f44ab893312ba0f441a24271b31623b40208017002a157c2b1856702b210bc13889151222243c48389130866051482e4271b316157c2b1856704e110be2b385630abe662c0b08271120a2454488890f120613744894271809a013c0df8015002e0564217896912ae10cc4a841678aa22b6a0abc977002e12fc00a816702ae013402781bf007600f4d59890d02cf01340278051097e014cb5684cf3166156447684bf0f36131400088ad000e0f841e2801500320fb42428271081a136c278895d074a0e8449f81671281121647684c50f36000445686650e8a005400d84f3090a15c434782e289e723b425f879b098a000445683c50ade136c278893d074a2572278c8ed129626541a2898e89b723b449889390c5624d2267c04f009a1f12262c31911d912feaea9630886310c44d144bd8cf65622251c1210252405a24ecfef219e148c8694431926e252495e89a080df18ec026805100a61ae4289806f0a21082e456857082c3102425e40898e3a6802018c56f12a100864b6803b008202249f784a3093a662c0188017002a258c26c91470042239448a8907086610c4488816112264184482814d0296082ccfc40218082451c01d8097009a01442b6840d06460084495914e857f00fc01d803d012e00cc15f890c897b1f3455684ce896713648a844a38076025c020803d2aba403a24ec03b012e010401f90cf09564342229c2f712851146343862488871c3c29c872e885f010401d803d1f09109e0d482b2884b19f4c8244058e225bb2201c31d335200ca158ca230562350a1dfd41707a232121d6ca2306ea279a1c4c3dd06f50e0eca18d2686f7001c51043638d4611e41b18f6e86ef284c5118a172c1228621b1d12d0d46118417e8f1b08f10d7e61283d113dd0cce19982ca867f0f44c7e95908673094c1e79bb107390bb65e0814285cf69bc16542e5800e280216dc66d2f410b0e52f962914a50a2e5f98c3506ea342a140cb7304ff28945b987ef04fd021e32e86870e7a4e4446888c911a620ec423915b0ef6463c9a5926f284a1d7404382c30dae61f213fcb7313cd0896aac8732804b199c38a87470ae6511c27a80250c8d088e3349bc51b1e12cc18891f122fe11a4462421b878a52cc6d14215b24e34f2109c86f11be37a42a442098da65062103c149292a4b0479241d59a5e2fe41ba8c3a836708cc11b86ae82fb1554097414f88e64aea097c12f135604bc0ec81b30ab2053c0ea85691546142456a8ae115b22b0c569817d0cfa38bc3169759151d07565738ad915860e9455c412f838615640a7812f03aa15a420982070362086c81087073105081e20981c314122f548109acf1a5234446708c3928ea) (ReplayFast.packedGroup 6 0xf7400383df00050a4e2b78a2683a75364003829307be271ca6c82ff06025e541ef800713de1c3450c8655080e19ec2ac80a9142611cc2aa8a1b2a4e0dac17d821324224f1c28481d3332d0c0617f83df29b2001c001c31d35b6000a17fd4d906f50a4ea6c80071442602ca6c800713be5364003829307fa27ba149d4d9000e05cc2aa855914360a4c46f88971076284c33d84e12fe2567448f919329fa0c0417f88eb08c66e42149c00b0525108e186809e870f0ea4109436b89c212f215fc47b0845083ebdc833c83c3017424040cf89b2078204dc09b0e2a5c6456180cf0ad231fc640809b019e15a42b187152e321d1c325820f057e30a4084815b136a3f4a15fc47309c211da107c09b0d3a1c543b683ed1912083c28a8e4534aa321c1b8870f184a04245f3832906d638c43fc420f819e15a404d87150d3a1cccd2a860b070e061405686cb0e6a13f410540ad811213f405695b723aa1d7a0dfc2bf00ba083a0a7d343111e151c2138535069a18a2067cc7d01361c54b8c80cf18fe157c2378ac31902121464140cf81361c54b8c851b061a15ca04dc487029e322c04d8567081a15bc95f84b3190e117429c81bf2eee000406741bf992e14248a740cf9406134c9c5926d0b01026e25f8c8d01360c340e180731401026e2aa8a01029e146c3a380cf013e4674bac815b1916053c28d84870136137426d8c87257e60acbee85550ae612e416a81c300d66b3c8dc8539099d026e28d87472fce64a404d8555019e06fc0358539117913762aa81c3359e429226dc5dd0bc23332267ccbf187e4ec456644bf8e9612ce0a784bf0966330c28d84870ee51316379853926e112fe646814f271212ce0a78c2d096613142b38acf0212330428d815b141a1b7425f44c5994e33040a7851b1a4a4df4643871b2e3215ca259c487096512febc38fd28967158c2ad414f890e12fc26284b30ada15a42178cc319922b4464d814f141d12ce50284bf196e13143a38cad0966033cbbb44b388e613146578cb5097e32dc2438cb309c24aec563840d0ade000495f8c9d0a124674643860f1962177425944bf897e13162af8c7e897f322c63f856d0ad2320c32e945111a22324469883b24ea1dec25f8ac9158a11cc269854d113626aa25fcc8118fa11cc242c4d308ef4aec5004453835e05dc0bc8fb7098207aa218c13f2c5110be2b6815b025d10ae2b681ca87930f249d442578e1a12f2027c04f3181020e44b883b0ca6124c359808305f651f2036c06d04b2095c27243a989c24f1a1bfc68f06fd0dce23c814286cf1a4cbc4832f04d21d24334837f06225d84bbd940d009e5a441659a9d05e50d16a08997286670f748ce4323865a0e72085c32d02150c7e243855a86371bcc23b431582525312004c00906650c3600487ae803f002400f410f8012043a163c0090855018e0048062856f002415b42bf80122d22058c00901610a8e0048c6084e300246cf424d801262da120c009369d083e0049b6e84170024d2841f980126daa0c2c00906290586004830c82b30024d61415780126b7a089c0090ba5036e00485a4814f002493c40978012554204ac0092c5d0226004958080eb0024282406f80125a3a030c0092331014e00494e480a3002445b404f8012497201fc009247100f600491d680530024014403b80120182010c009020269da002c0050ed20a5a002c03f0076140c27a802107b65754347971b007a57dc002804e807b008401d850100825c6ca23803d142d013e05381ac807f00ec28099f4807700841ed868f0cce1b2436182490076039418d94d503265b5201dc0090042575419786670d1e1d1c00f8565007600fc020403b80125754010801f0cce1a3c3a3803b007f102c1d4944705c500ee00495d50042007c01d95f706aa00fccf096db03d500ee010803b009a29645269447007901361978564807700843a3832f008200ec38e82ca80834cd4000403b8e8e0ea425386c080430cbc01d8565004100fe80b8fe50afe405201dc32f0aca0024347991b267a199c362874700764afca6895ef2ab2135423e802902a630aa01dc40b0d1e646c01d4021865e60b4333803f081601042a985ff288e51140104041865e60b433380412f960f04be886492ca20d6c120895e808300fc3a3868f0cce13543b48600807f1a3c46c94d1257e4cd4197982d00fa5044af895ef065e60dc00480db2eba112c23e99d2807b1d1c347866705c609bc28d803f23c660dc01e403f8d1e146cc8d933d0ae500f613791e3275614042b9403b8ae61d1c018c2a3306d00863a38715265615cc99c93670c8d006e0a288c924ea46547ac40198caa0b1a00bd60d2aae185a004c4cf0011005626c88ca801309c400a801b0032005c004815700ea00840184015802a006c00c8410802b09c400d88ed000e005c00a800900ea0134020803f007601442068571030a4f44d74832480370064138804f009a0144029801a803309c4476800736c2014403a804d007a0c7c00c8032807b09c400b8015007e05849e6857080375ab4c59401980ea1b1a00bc8ed002e09c400385c705c20694c4f401791da09c400385c729b20b8200ac15700ea005c00a80190036245c089815902f9006e2b08019915a23b40008373003601bc04a856b007a006401d88ed012e002403a8041133a25144c183d12246))))) (q (q (q (ReplayFast.packedGroup 6 0x75cb3585b7071e449488f821b026e05d4848403d9d7623dc1a540178cda57ac00b975d306e024c15199cd2675005e2ac866d2bd64e3cb798487002e11a427b84a1007a00ec08f8103025a04ccda495f304ae1d2470283e923064c3c75a8e431d2a39cc7558e291b9208a422d9a1084af5bcc9c784690cda57ac27b803b020669842a980fc802f156433695eb0aa64e3cb799835012620e41ac835706a2005cb7c9a552de619b4af59835012620e408081f5271e154c2ac835906a2005c0468271005210f4b7c80e101be5a041ab83590bb21cdc47b95f70066095cd8882bf26d2100c09783d9165e2d7494b8b3c84af65447194017ad0211ecce5940f2e0a5accdca860907825d0c019801736224d94de0409380aa040ca16809280cf019c3c695a880cf00d401585970b2a019a10dd68b2aca148cd9141b98a8206e428d816680cf019c077876e84130b1c50d41f782fe03cca9d815b09be0b441dd91c528cd0786375834f090105fe56d947703863e4a0bcd00502f205fc7be40a19a520ffc61c404594361d1c38e856d15b6011415c80a100d607840fb809f00020a5c3e88a09209a2d2c8269477041240845f081692cea3c3a104cd4f324a29f20fbc71d03ee056a0f0c0a10e3a286c0f081f7852e027a0f0c56d3502011209edb731a4d0286022856d0e3a1d1c050813d021e4d0c14b91c2827b6a0499a40a1808a0ae42b68adb143604f42b482091a22095c0ad80a137825d6410d8cf32c0e320c43992b3092d02861a9856905722b6c0f0901b24a23de40508cf283c32b6cd678cf303c20b2432681f684af011409e8569041234443a082b929866f0418e82571c4633cc6918b5908ea5f1cb0342578e3a1d1c109818b2885084e1da8546841315b456d8275143504f62b68adb143609d46938d2314363444022856d15b6194412b8c8334860f441fa8209270501162b68adb14360abc5d48045266204f46414045855e084c2b68adb0e3a1d1c50d809f05960a5c19381cb1b2231a40228cc6855f2ea42b68a1b055e01ac998842e855f146c1c14213975215b40e1821315b6286c1579acf1412056c81542af8e3a493a13ac13f1a21095e38e98650d521bec14b8bf68427286c10983d10ca215b456d9803187104f61e8813d1a22126461c4213872a10bc69341f7878a0f443ac8d2682c360b433380a6825f6b6c510409182c2097c33a9aff055e02440fb803a81071764536938f146501b633e86f30ca20034509806d0bb2179cd3e406d8d5a6f4c453400d861a0c7c13a8a15010600342aa8a1b00da5184453923b08de095a036c5551432287450d846f0cfa121c1d4886f0a9a04e41098376801b020c511830d025e4674d8a8a151436003450a8a1b28c222948ad998d1202194c2379b15114e20dc24988af0ef6210491d867d2fc2108401785e70b2223bc25785870a7e019453192d50a9a02bc28c817700da02ea006c46f0cfa194c53a88fb11fa1c04cc68deb2e3e237c25e853d0a7e034441d8847112e0034256959d33b217c49ed412f825e09d60418a22825f6c5424386a3061a142413a84870d461424d8a8a1b1dba3b8450a8a27331a04bc46f42759436453c29c8a1704ea0aa638e856d031605f213ac42f142d097633e85ef0a7a638c45488a710560e3436b8728825f04bc0b98576825f11bc33e86531076211c44b889f09264d2ccb184248107020c04dc30d1435020e04d8a150cfa6c540418a1d025e289c9e38312825f15f43ac8dad0bb217e450f9991142e15b426f812e810715f450a846f0cfa6c5432980830e2a36b42ec8a190e82095c437883b108e225c249934b0d62457415d9963094a05cc217857284af28642a6825b0272084e2b6817c8107026c50a846f0cfa6c5451380831402084c129825904ba09d412b839724e5084e39f915d0426286213aca2708de194c50082a904a60974189825788de194c41d8897092656742f5842481071cfc2c8846f0cfa194c189883b112e45740418493084a0f7c13b89c68107095c4e3846f0cfa211c44b808323f2277a12bc653071227bc3869267097a237c13b883b231d026e50a9b150ca6121c35186730cd6271c50e85910136289c186850907121d5c891827504ae27ba1c4d6a70627237c180d26713dd081edbb8a0081370d4c163862f0e2a1db41f68673138e6c5424386a30a121d5c180809b35b600ca04dda492882026c4d589ef040e2862180c3530e8a0c743089a49288226ac287815b09210bfe33682be83cb179c0f285a883c30fd423a8149293e1b7c36886d70dc25f6a0e9c69b09dd06ee50a8433143d058e2c782c682330f84bbb40af8e8211d43c340038006058c0dd86eb07ba001c05789df05fe156408c83dd000e277c1ef87450a8e074a0ddc3dd000e02bc4ef82ff07be15640dd81d2821f0cdc16540af87ba0f7c2039957168e0bfc3ad83dd2f2a1bac203995704d21f2c0878e490d2619942aa8745015e0784c9b40af84d2101ccab87cb2f2a1bac0dd855506021d14afd84d7313a06b4cfb80af08810c063a299cf23fe0c4c0f0861485ff0f7400382ff0ab215541ee80071436289c2b78a19142615b4d358a15142e4df450f41d3822e284c4f78a19138e543c8b24163aeee000e0e9800329b2001a001c2ff02c6000c1c442ff8816289a001c3dd000e000ca6a8a268007) (q (ReplayFast.packedGroup 6 0x43e2308d0881fb162407e40b98e8e02e2083c3f32941010e0219b8e81e30744a0340e78dee37d206fc55f0855036e003834681a70c342ad40d18e92043a066c56708b9032e12480890649030e156880a818309844f5409d8e8622ca04bc74118a9024e01f80da80cb27b44fe83cf1385018603083d11685018659d83d9185d01469a195f680972034629404380860f441e68b7c80872d341ec8cd2807b4cd4722814e806f1a3c2af87470cca13fc0ec402b8dd263d465f401d806e0074d099122803b00f402190550096030401b80e5006603647da80df1ea200ac892845f00a212a402c84ab223e1114013801d2006060402b80612cf65a6415c82192191018601b804b01be3d4401e804320aa0304072803301b23ed4015912508be014425484ab223e44742468059088a10643cb881f2b8d014600e9003030203bcb4a87970f465d34b458235044e447c89391d52191012e01b81332aa600f401b830d14b25b52021c037032600dc07981ef2e4e0b4201ec0370b1600dc0e18037032600dc2c590550086447c296801d200603bc88e912508b6146c01b81331d76120401e8659290a0f5c85a87a5069a43fc6dd95468087415488e841b003a400c077912508b6049428d8037007a5214b15821b0f421e943d48823104a219cae38429086a150c24385dd0952134c893912301ce628a01ec037003a400c0b981811b6e03647da4037a24a00dc88e403994b22b6a01bd091006e004400e90030242116c01c90df01c200f402190ff026a012c3f28097223e4d94291841b343a5b4c82a84872a79012e8938231045642d440190c8808700440708ebb046e08bc1149127216a432414d81cf0b86172c8e94039a122034401e8233007243fa01ec011058e00748019091024200d475d967d0f4a00f49b2973520aa10ec077817508ca5a2c88f403d803a400c8488121006a59f443187bd08b600bc02181b9223e05cccc99950807308d41168227216a43241ab803d23850046163801d2006424409080351ea200ac0659125223a116c0089365007241540a080ef02ea012c02880331f0643fc09a8061013a447a030c0332ea212e42328061046a089c89385c92191018600e9003024200d4d0884870a16142402b8e4507210146025801126ca449488e845b21223d4406582c7003a400c090803501d20144291911f09721194b028445049a142c893841921fe121c11b9a8a80a3012c01c8141142d012e7a8803920aa424400e900302ea050406581210a366c7a01cc01126ca44748928f51058e0074801909102423aec07986391f6a6544032803900c201444d581a5222e18c486f80e92c0a012c88f846507ae46f4462850b0cce1ae423f83b90b59018600e90030242018201cc01d200612e4b84803880c3007480185710ae6069488b85d5257e5d4488f804b2c0a673c0198107219101468488011003a18e4ca88fb501e64d9488e91251ea2032c01582c7200600d475d851b0072014488f83d734da43fc9a1809f00e60cec19785092cde576c0af849f224e5c0426a4051a24a0074801842d009614d4a4984690e3201cc30782db0a1100e625484b92d7e40a488f4011a23a3d44163801d0022121c2469123007218e450d995115b60c648e6816680730b1c0a08a1a80233d4400e900321220484008980f20a90046892911d08b60b1c00e90032122048431c8a1b32a2059c28d96d3002258aa01bc0cb04ae3d4200ec01d032e51da00ed09100a2030c00e8039224a4d9404980d332f21a8482a91173446033409881290a663ed4034863121be091c07480611c3e44748938465005e03c43df8797006e206c8648231216a1a341c840f185720b14ba790c881a74244892812900724d942be80c300a243fc06980f120aa04540d481a7222e14cc7da8069036e388431887bb0952437cb02912730be1cec4b7973a822b034c02889aa81e30074b8640d3803a0472066c1a7135500e60288208803b14c484880c31d76033401c82b3003a14c475d90910186014428d91250a5e447c22a80cd007204b40948173033e06a40d392fb20aa445c7da9365374a18c486f82cb00c203a4126834d0e66590a00ec5311d76424406180510a364494297911f08aa51dc0b981a90ac24bec88b93650ffa0072066cebb005a42d432c95fa8187034c06580c522463d44b168fb4807304b4078811521fe4494297911f08aa00e484881290a3601440b992fb1f064d9486f8061251608dc8934051a1223aeca3b95fb033e06a40d3946b028214cc7da912505c2031409481d7223a00bcafb823f0a62218c32c82cb251242d41a6822f21fd012e0928523223a449c22b802b006a033486f805133b2209c410881d105a6c8c21a85b70b72179425490c90186012a028c035224e44742918125019a437c22b802b085a09d4416885f0a86617c2f68777019601448484275819a437c22b802b364610d42db85b90bba177c25490c9298a030eb3f80c31f69033622b802b019a08d43c08777298a208c41699d90bba6c8a028c05108d6163ccda42579d76034c06880c52246437c7da96b72d0219d424d829109120b4c319423f8a36449416381d70a824d94cf884a135e9075e75d844f08be10ec8914137807e6042076c35727d1024e22d911c807b449c47b81cf047e3aec07680fb083e4154801803d0596) (ReplayFast.packedGroup 6 0x72c38e8747007906360c68ad88437089c09d8ae10ac62b6c56c851b04362b4c115818d15c508ae3338715004a4cf444481be84372b6409d8ae127122b8c9c3965b0df22b720c6c18d03a7176418d418d95b20c6c9c48ad3271e2b74a0b85dd119e2b7c42c9949305504ee09d8ae7045a2b9456c88d715a6154c0c6413b83a622940c6813b15c636b42b185d915aa0c0c2a98ad283a7456c93a818d15b2074c56b98912bb208fc57341d3831a08b4572865115b2074c56a923f0abe2b9a0e9c55d031b04ec1168ae515b2242c4848adb031a234446488d3108e225c93a915b0ef6086c56a81d3045e2b9a10dc65108ea19f4bcf84d9084a576425784ad0b02161c11a80c708ae0c520c6cae50ca206343a941d3a4ea04ec5718715045a2b9456c87410ad22b5c28a88ab2c52189c0e98aaf0df61e2c55c41d3852e03c209dc22d15ca2b64391823711a2232444b823104362b6c09d8aaf03a62b542b48ad7013e069a0e9c6f315b24a6cbcf84b1085a1764115413b845a1c8c10d8adb046e234c3bd88c9046249d4468883b15ca1bcc3288ad91356000409d970f003a2b0c569828d065e074c2b285728437154c10d423f8ac62b5210dc22d15ca08dc464823104362b4a11bccc515c908c66f28ae6845b08b411885550ab22b4c0be8adb13562b6456b851526ba359c4399243151e4acc470989115ce530c0459759158603c41f683c9155d08c6571822d15b21564569855515b658240be8ad6845b08c4573823715ae08fc5718ad90ab22b4cb04822c847f2b6411b8ad70a2a056c09c89ab0d46530c9988a8f0ab22a7cd50831d0caa2b4cbc8867f049e11cc0428dbf2c7108de0ad871d0aca062c1da9442846326ac56c855915a6155456d85bf045f499c55c422d8aaa2b6a06dc9ab01b60a5cd69422bb0562b7a0c6d41715ba26ac0c69ad2844f15a456b418d831a036a0e5c1cb1355086e2af8ad927122b5a10cc26b0b7a0bac17a4215800e5b7a104c62f2bc5078e0068a1283af47148e180f5077906e61868072836f176c18741818cb66d8a092d5f3024902ee1f3800507d5018650c81d700c20e5405d9a6f030200142b281b702425104a6583c5027206e446492752c52285a0dcd4d329e6275a0dbc0bb00c21c5414b40bb938e0604d1789e722e6233c3f980bb036e27ba0b0c68f02c106de4f386fb06520eb41ea834303ba5bcc50e40bb8302279c8b988d30ef6232493a88d1108e075c37d8553143627bc19481b7143a596c0968a21017628520dbc7151be209542ec83710e7102ee23a84d92b924e749ba867d0a9a12bc2c38069025202ea0d3c8cf1056234c3828539050a02ca036c4d900d901860308553143615640d38a87036e285c0dc8a830e0a14e40f189ab0ade291caec839f0e5e4ecc4368a7f14f610b44159927305629cc2ec86f524fd078e28a8a0f13b2094c0f141b9836e285c28a8559034e283c4ec8253037226ac0f1d15913f906e60308559034e2a1c38a81b7142e283c4ec82530e8215bc52384752bb221bc0dc8a7f0b5e29ccb8c98bb13bd06e623a87412e8219f48ae981f14e6502c53d41b78ab2069c0308a87036e15a452341b78ab2069c0308a87141e27644fe84750ada26ac95392c11199069e0308a0103726a0c0dc8a01036e154c50d89c70cbe0f3c0d38a170a2a078c37994d30e0a14e44699487065a02ca0f1ca171b9a29120ecc6f306361b342ec938f1c2d06e650081b70aa6286c2ac81b90e32075c3a381a71396076401e89d483b319440ec86d3362256820ecd37531e1069e0d398f083af018451341b9836e01842ac8a1703722d3c4ed8a490cbe37320dcca170a2a06e4464927525aa28520dcdb1129e64cdc5ad959b2cb627520dbca0100c2271c0d382931355069e12983cf029246946da83a324861b5446997f4833f469446492751b6901860308a01143227bc0cf8181036e06e44e5812d1c2e069c5ad41b9b33648fc4ea85af1c2d06de0cf81810eb606dc2d7812d050506de0c089ef1432197c50e81a78e1a1be4a0b95d129fe3e44a3c88c92a1e0ffc09c915b13561d74724836d0ad629420cfc18100c2067c4e181a713be27d44fd865f247e3c844f6874904d227c425389f8834f1a244fd86f334fe4b820cfc1810e1a067c4e289cf13ae1bcc7909169245e275409c8667034e09a434982bf014e272c1e083c51ca1069e4ef950f24c653fc46f8e1711224e3cc9385d913a5067e38681810cbe067c4ef950f24c6237c46d88970ef2505ca4186d10de6458c52f8a7108ea4e3c52285d9002e220410a419f943201840c0865f033e0ffc4d581a707da288c38681810de63c84a0d94790dc604e4cab98091c926d244f39be114dd069e5068a07331e48fc50b856b1405067e0d3819f3715069ea588a5e833f48fca7f94b10df2291417f8a708303156451240618ab2018453089d90302067c00588db22ea5c8c4fe419f8ab201840f141818ab20e54d88413189a24912030c3950ab20184d8883f3065a1c34ad6406182620e542ac89f527d626ac4f88061029e05d62b58a16829f1c2c28a940311921d4c30d861d2f2504c62ac813113ea0e540308e5082631a1c99289c6825b502c00b40d5863a0352092c5d72eda1742035c45d00d5048618e812f006501962b7987a80c30184032411d8abe10ba08ac743378d))) (q (ReplayFast.packedGroup 6 0xcac3a186f706760c342db86950e360274681895312aa33bc680867d09b211d40f2825d1a0a64ac2ec98e3114e22948ba838d10820e8c2ca8597095a05340a598af08710276186803704da0cec0038a1b013a1c8c19d824c813b14e438280030e361a542db80670caa00dc139856f078e0cac3a186f70676145404e951f0c4e16542cb862128ae05340a5816d2a4214a4216982b0bae1764af9927f1cca230c01688970ee2638c356882f09ce10da0b6c85b10a2211c45d87290bb2173cc95842d31ee33d204ec5150a721c1419587430dee1b9442e9521085a60ac2ec809c824b1454382859327ea5c42033c33b006e001c1868067143502e6b7997ed0249019e029833b0dee00dc001832b000e1c8c4e38a170ce61c1429c816d144215bcbbb8a190ab22854cce83c50a2a4ecc50980b9071636844f7945704d606ec65084d31b8621dc3c78e0900ce160a0b6c33b006e001c00680030ade00da029c0370ada000e0b6833b006e001c50c8079000604e402984511429014e19d8037000e0c3450d872302da1c046d086f700f227bc001815300a62374415872d0a7205d2029c745331a62549319299142a28844ef8a1f279a1994134821700a505b619d87b3006f0c3401b82551435049e1868126806f05b412a803702ee15a4006c00d030f1564509417784ae1c8c12a833b07164dfc50b40eb86c600ca01bc2550e460cec6d0833b02da09b401b977704c21c8c3328745061a15cc16c81c3071609bc3b4817724d203ac7eb8f8f030e4212137c30d03861a3c3328745262e17d43258b00806f5ddc38e82a9006d09b612a8a2084d71d0493a934f0a9230c4313956084c309544d5416d82da1c8c19d830d013e28643808723067609843118423061a070409c837d2839098618687230676027c1868559142611cca2581390381095e1ba89ef04ab1c8c19d8422849b0c3404f8a1884971d04115413b87c611c400e4135826a04ecbe7424983c62882073c82b0fe65d8cbd980e6848f1d142a3423f8a8e15d211ec0310362344211cc70f0e5d08d6328874d11a61dec468889709b21094c71939d0b0e08d4231853b31e508de09f93992c51075ed8881d684632a044fc91fd141508be3a887530da61b5430f9419074508b6087803281c70cc4071422b865a0fc428a91972ed21454c4b417988ea10ccad195e682ef40140bc904502ee3eb2075dabb02f603aa10dc3490595084e030855a83fb11e4cd49b85021d07e6239867b070d07c628a8713279258a20c7d19d296607f20b1cbb524ae2eb4bea94c70ec249bc5d78bb10e162e8c9568ba4803f01d400f81630d92199caea80d282c701d400f832f1b2e0f040fc91da803f01d40b181f1031e02648ed801f03f30694c0e401f80ea063c36186672baa007c2ad418f82c607c43a481010d7a1adc301818f062e476a0c7c32f0e92063c337835a83e301d41978749078218fc04c866f0682063c1ad4163865e07a40b183812f01058e03a95d5065e0d6c0b1866903e20a6c01080d282c70b1caea807300c2034a03ac32f00ea13ac03a97b92baa058c109826303f206e41bc8923144628944e3818d0de661aa0fcc63f0c6e163c290407580ea058c2ba84fb0af5058e002977702c6156a0e7c1fd2f0101d6197856500e9038e0f899532efd01d60818213065e07e40e7807506b65e04b28824b31a101d60fc81cf065e038c1e081032e8a476c20b981d0e92575c8d782f3096a07a403a95dc839f1d24071847f065e0f048ed8213303a105c1719745041207fc0e7978083f30cbc27580e381c609a420b946b01e6038c168946a81c7158419781032baa086cccf80e303f2156a10dc32f01d207a4c6241cf865e0f048ed874905aa073c8d7987f0e3e07f407d83668427040c10d8212841f083c67e8cef19fe33c4d048cf4841f083c113cd011a1e343470b923e841f083c1138bb51a8e572468e422789c6236c3bc822b044e2eaca0b8bb2845730eca0b8c42844f0ff4a468d391a56385c37c94fe843718341c2873a84270cbc3a4854700ea084c01d84f9040d084e27e8206841f2cbc59e8b6516a652345ae42078ae21b0499a41598c9209bc136815881c7092c07141ff847a08e41ad41e9848e22820ebc3e70039072e1038a26831b07fc5134047808e6aca09dc0a52c21036e00387450aea027c9a1821303ad00f60188d25007a036c22e9b5681b734440018139143611740038d2907ba0de461c8559041e33845d4847307fa507201ec0311a4a349c379845d1a521c04688803d027251e201ec0311a4a1174dab8d27007a2ea4c04833c807b34a43798c3924c6236c3bc8a1b000e65c4a0b8b592d86347a018c03d02762b8456c80db031a2b5ca888ad51c8a141c56f80310d0216620c6c0db0e3204ec5709343111e141c2ce40df83d205f206dc03d15c61d6c56c80db15ae663c57285550ae9036e01e8ae30e0226ac56c80db15ca1bcca3c813901e2108c57289ab007a2b64beb97cb15be0a3497240db82762b842aa81ca807b2b9c012c7470b3e04ec570802515ca15540e189ab0cca156405c9777008250d415580df050d00963a5803d01b6424c2a9803d0e96036c56b909302762b8456d8025031a2b8a06dc13b15c2157c3a5871d007a26ac0e180db00e61c7499a863d003900f610d813b15c20c342b9871d052e) (q (ReplayFast.packedGroup 6 0x5af42d3403780b6016400c804f006e6d4c0518b5e806f00dc001801906aa013c18680b5028a028c0308b6534aa0002030c04f00c2006205ac037078a013c5ab8107014b03a468e405b80320504186804f168a016c02c8c8905fa2e5400c86551902320c0018355020e000405280b4820f000c1aa9a5501f706ec00c40e9b1a630da067c5bf0b4d02d600c8c8f00b2322461292670b7e31ec64380b501d2033c2b58c7c816b321c1868019191e01646448c2524ce16fc63d88df112e31fcafb95112852627463e846d07da549434f80b501d317649c781d4816b19ec09886ac815b016400c804f061a11745ac8c831a46344469483cd028a041c61c405b861a013c00c805b006206c45ac80f10147000c00c814106b240b202dc0f1205500de0a0801880070064186809f006e028c1868003003200dc04f400380320c3404f8745000e15d438c80fb29c254ecbb58059009e47241238559000605d45fe8205016a00c40db805b0c226c6c6fd8bef02da20f2055c3af0a8d028e1868019000e070204dc04f0f61016602c872300320c3404d405980320c3402c809b8cca00043ac405980b2028c04d8715037d028e186809b00b2028c0a3857081471c640df405981365ddc1ee8e45061a016402a80a3015a07e452c80ab0416061407491e7082207aa055c05500b20fb4055420b81365ddc186866503f202b499d857083f31d140c340abaf9a1a4c0c280aa815b026c38a977706aa1cda051c09b2eee0f74332830d03f24cd420780a3015a15ca0fcc09b03ca07e402a805900325ddc1ee815b061a070c33287450d224cec0c28545082a6e7417441f983ca051e0818146830f1c6410d9342828f199499c820b01121cea056d3390d220614056932c8137000c04d8bfe816b013c0018b3281370064003830d2eee00dc05a4061874a2cf200cc019009e271a00cc0610032000c50b89e7144e1c7414b811c80c3000c04d875b0032013c3a28a19142e279c0a382472bae02dc5118a1f07ba01842c986812532284c46f84730cc220fca54944a8137061c04d8a1913de499c46f883b0e1a19ec32a873f08e607e4270836b2ffa287413b915c840b000c5fa41cb863a08b20d6c56d0061022e27385e90d5900661868a190006279c00c83ed1436146cc4f8a01035a4afc50f870f0116288c29c872f142a15bcd38408b861a000c4f383ed313e28040459a4934f106b600189e700320fb4c4f81ca82fb301442d9710825f013c9514019943200640be812f26ba061a097c12f0006279c43992b32eee0f141ee8a01064627ba0bec019061a286c28d8a210ab2078c509837726ba490c1d08a270ade022a097c04f138e000c4f38253049e2804d3789df07ba4eb200cc04f003228641d0924326ba04660308a128033286408c8a270272000c4f394d9009e271c28a8a0101e215bc2068a1513be27bc96a886f10e6224495993012642287c1e286950e365ddc00c8a208233046428a854b10e64acc0278a01138e3c944f74119825e277c08c800313ce5754510412f8812289a08cc5150a9621bc28d8119144e013c35182b9063a04bc33f851b0ade26ac4f789c72f0e042432a824f0ab2381c41f8a1282330c34360404f809e5d64a61820502b5013e186804f0386000cbac87c6809f000c02740b187f25abc165404f842e05f4186804f2eb2095a027c9e707c219cc2ac95b12f9604640be81012bee092410b804f0822095405881ac84ab085c12a4257800e15d210bc2172eb200da10bc21700065d644f34255861a05f42ba424db6c2001a0bed759040a05f4a61815a8467102ca134217aeb2108a102c0030f8d079618685768027156400941d5b58e32220ddc30d000106de186800317ed05de38a991c82eb000c601416d87fe000c5f1414da33a68e20a5c56f150104ee63e8ba307de30ca092c18d3012072a063c3ef065a09643be87ff059a481c1b4836f018e08cc18540df8292459c464958f0da61b54a4c854a81b74c6c9d38f9280a71c240db400d8b263b3a001c003061a014c0064067865227ba029c0df29660c3419d8067000e014c09d80db0381037e19d806700a60c3400380b58aea028e38c80de80cf019c04ec7190e8a028a033c5591426019c50a8053144e286439f833b142e096c28a870b10da490c47083a124fa0fb4510837d031a02d4964828f0b6227bc8b68a1c80cf28643a280672bb20bc450b406780a6289c437924325ce224447083a126ee285c0338a1f1c8a0c0451040678e320fb40298a270e1249f4510873326aa176450e8849294a08144e398e929860b5a006c33b0019014e18680030676003401bc7450e2a17da006c09f1445000e19d8037000e000c0298a210ade0032029c037000615b419d800700ce014c50b40678ade2852029c30d0e4600dc0b9803d0a72014c382833b000e1cbc50c405380060cec01b800700a6102cd358a1e80a70cec01b82e500060cec01b800702e61bdc391830d0656019c1398253078e15bc029809d007a285450b87050a72049450f871b34d609941f6839d049a203c28a885910565304a0081d530a104961868723006e05cc01e832b0e860cec00386f7024a286204ec0370676001c1868a1b006e0cec00380030ade014c136809d142e1bdc50a853927ae287a04ec06704da19540298003006e09cc2b783c704a6) (ReplayFast.packedGroup 6 0x340c61a8567000a00c466e948f328106f66858c3505162fcc19481bd04264ac42ec82fb2d763412073c001143502ee37594cb027260b41e28273010a1c5438e8d030186342c37985631a0233bc6c08cdd01761aa468440858e3a1c543758085174a60b42be8260810b096c38e826516aa197c38a8d0b0de61c6c6838c350572093c0e58267078a1e2446888cf0fb2224494e97730bb2341433196fb01ce07745f98289000a33740428a1684cf1c74132825b16aa00741ec8a1684cb096c38e87151a161c6c6838c350dd609945d2825d1a1219a41338769284d099e1e283db17e6285ca2f88cf308a039c68242658afa1c5438e86eb305a09860008a1684bb0834241425b8e3a030a12bc06b03fa007212ac51b086604249349751201d094e28a92d510da216418d95212e221b3a0c8c1912821091e1349412847b08ec50042138d0a1c44bc640038006084a05dc003017504f6001813c8477000c392422d80060a02113c003060d086e00182b08433000c2e34217800613a2107c0031779082e00186708413000c654420580066d920ffc00313d1010e001804283fb000cdb841f980066b22069c00301a507b600198d883d3000cd3341df800660620ebc00325410756001981283a3000ca1f41cf80064cfa0e0c00325d906fe0018d308377000c1f341b780062d8a0c7c00312e906160018c708303000c621417b800631920bbc00318b505d60018bca82db000c5ec415d80062eca0a8c003158105360018a82828f000c6c94145800629820a0c003144904c60018a7a825f000c5234127800631aa08ec0031a71043e0018c4e820f000c63c40fb80063322075c0031afd03a60018c7481ab000c64640cf800633f2065c003177d030e0018d0c816b000c6a340b3800634fa056c00307d102a6001855a814b000c1f2409d80066c4204dc0031a4d01de0018d4280d7000c1f5406188ea45cc46888c932ea13b202dc42d0a69016638083ff29021d9446e817b0ea9015e0018d1a809f145437987050a72563c8c880b311a50066a79941729a6566c5ad8b410b5e2cfa009c00303ad00460018c7f07a23432005c003000e0f9413f801c8013000cbe58749065e151c2ad80093012084c008801907a633f468d8d4716c62ecc005824f0d12237c3f180370cce004c27a85fd0e2e4c4a01bc00301a900660018749065e151c00497cb0ab6602410980110032100c18e83730066043c0a795d107b21be45a9812d16b5006600497cb3012004c38b82968027000c2ad85af0e920cbc2a3820f0cce2592008c0130b5e0042009c403063a0dcca88822c8023000c00880131a3634745ab8d130e161a1c1ec81808027000caec924311a6004c6a38d3316ca1be4cb84013800648f41e983a08023000c11340098e920cbc11f400380060024a6c800900260edc0088003065e0f74027830d0e8a0694aee85752ef2105c34f85470666073c31c81e903fe0bca009c003313e0022008c00300120f740a8800900060f7416f91da80130044004809d00ad0026004830d0022583400181c3002606741a98571033600dc02c804f2b261d142ac810100c20064636805a80c3016418680112c1a013cac9803280b71a7c63b82f5043264b4133843f00510066008801306a6006418681c314b206bc02c804f12f666a408781fd03be6d4a004c00300220c340e18013033a0d4c2b8819b006e0164b06804f2b261d14be6869f05de31dc6368219325a173421f80088027006418680130021015e18680190027070c0008012806f684c008c03702b600440d2805702ee5a84d2a405780b600dc00891830006013c03086eb00ae05341ad4057802200dc079830d00b6018438c87170eb218bc8ce937b02be01dc03e8b7900ae460c0ad813900b2013c39895e12bf201ac95282092f9a10440fe90e12156030c79a8c9921c501ae0d281eb05f25f32030c74502b9016e01b80f302be01dc02b80112306000c02c804f061a1d5cb5083590e6e1cec38b99cf0ab2040c2da8613125e032c13c82ef03d9015e01b80ad02b5004600c830d0002006401b815b009e0044186806b2306000c3ac937b233a18bc08e80f302be007402d81a50eda1bac0e781e901d61034d2e4011806e2de48c1815b00060044080815f00ee015c0308033013646740018019009e21a41e6827d06ae6564cf38c8a8137013cd5540618006040c3ac86370c5e0164027831d025e08ecc9c4057806e2de400887590c9a4dec02b82fb00b60c3400c804f35560de449183cd19060dac63d4057806e460c02b818f16f2013c4349aaa806f00dc030801901360502030c037061a0064000800306aa0d6402c812f0e6e1cec38b982525ed00de01b803280b7016400c804f19120f345af4037806e016c02c8019009e6d4ccf88059061a111c691405b803200dc186805b03a202d4052814519060184647867b01520fb406787628153013c2ac80a8814b013c00c805b016a07445ab8c811926007407d9a49014902d602c8019009e11e40a280a38dde2d12030da490ade15b46458c7d073e31fa02dc04f006e67c402d90610d4e0064027830d088e2d64641845d079a34a4c558c3880b700640279681061a016c030823d2055018618680310032013c3a2806116b20f34093806b35661c543814061803206c4815405b861a00c400c8c831902)))) (q (q (ReplayFast.packedGroup 6 0x44aa055c04100921c543b6869b0cee18fc390830d30f602ac26c80cb1772194407b80db114e1abc0b68007021d05b638a876d0d361c84a089ac481b705b406540ab80921c543b6869b0cee18fc39092bf0156194406d8bb901ee1ab4453816d8ef20214ac383c523b62e1a07bc5d91b59036e9ff86512f3e22a4453920902160802055c16d019605d423a93ff0db5012638a8721266a2eba020c1ad0ada010402487150e421db434d80db29ce056c0c140498ada1d1c0e34041815615b438a876d0c7e03dc0208048815705e405581790e2a1db431f83c3066e5a8ca3340ab8e8e02aa0bcc56d0e2a1db434d92bf29a248dc399993f0a690516054814502b5054600c840b262d05366848cf91a4634d468b937d19cd03b612180ec828b0edc25341318e3a1d1c2fb411583760a5c035410d80d60072085d23b0ef2483496a40dfa3e608ba066c0070005025e1fc96a2811f3efc2bf8fbc8107020c50b402d805a023a041c08314020504513809713be0334a3889c6819b286404b89df140205040418a270e1625ac46d91750312279c3bc923b26ba284c8bc990c812f020c51381411402286428a80971442624446b88dd11b6284c3bc958b13ce03348bc8a1d0b221be408a89ee819b020c50c8a27028202740a74097810604340418a19144e05040a781410106289c50c83110a2a1c2c50083c50476565c50e86f92811020e0418715001626ac28d874713de192c084800b02b603c47e94083801626ac0a08a010e86288c379870513de08ac50c407981be2862005ca0100f21c54b8c89df04b2002c2b7814114422854328867f01064afc50f8a190b26025a041ca0113de0cb41f6800b144215bc50a88e911d601e438a971913be05040b99a550e660dc42ec946f143e17e450e80cd0df208d203cc00b0ade0504500808307da10345108a2313de277c32886f300f2042a041c141001604c42b7830d257e286c0418d3d148629dc29c95af028a29ba041c141061a286c95f856f14021944d718083148a29e426c859314be05e46e6839b012d020e0a0865100160c3450d92bf0262121c2b786f30e0a14e403c874f119e20ac39485e1010504c62b78248801715bc0a080c70016288c50a8a13098a0332005c0c71446033450c856f142a0504098831b03b2002cbef8a1c82631bcc32b8130828b4e3c0e98a5c825f017402a82b6821b289c04e8a0113de636c4e340c78026031c09793352cb6050450e86570df204342078a150ada285c098c6cd1431031e3348273140204bc4ef82590e461a8c1fb814113de289c38692630d1247f446f88e30fc6031c993820d143d04be28386930446004a057c51b021253a203cca19025e279c03c8a1b0de6563c46481310ca2285493a847525aa153436f839b015d04c6d378a0304a6159450b40798aa6078c03c813106be0502098c56f135615a450b978702124db42b18a1a825f0cec11e410f80321292074ca23017603a40188bb1021e31041fd812f00ee04c4af288db0ef249ecc068bfe82633514097c077021e006414b80e900622ffc93d88c924ea027c2b18cfb056a3462087cbb101d201dc6458651013200c2074cbb100ee03a405d81bd0ca2322c19f8c4081d3001c05d80e92d8650441f68c41124601dc8438d2e81d3322c10d8d45364e01da05dc6a305d9005669e8651002902669559a42810b48ec3bc97ae80834efc0e293bc8073365c190809880330c3438e80190072006438a876901ce1c6c00c8d21187205cc042871d0dd660b41dd945b01762ea200cc0850e36010400c810f01d226ac4fb856f13ea08e44f840e980820064087812f167a1c5400080e8821f05cc09840e9810a1c6c074856f003a0f640c2817b0472043a074c15107b2007200cc041025e2cf404287150e3a14e44fd80e907b20064464927518c614e4aec9629189a04fc2b782ce825f01040428715025e14e4620412f808204bc098c9ef0262070c851413183622ae2097c0850e361c542b781bd13ea27c44fb844313f5010602087150ed204bc37986fb17fe50440a28005015104be3b480410e2a1c74375812f026234f4ac788c924ea051413194110786027c09c82c2828b1c5437582ed305a00040014131825e1da402080850e361c5437f86eb0a7204c40018001003a0f645ae835d16bd04c6a089427013e0eb4098412f8ed2010404287150dfe1bac054812f000a14e404f8257075a509c098c72d078a544a097c76900821cf404287150dd602a4002838b013e077c1d689e71d42297c09c832903e101060ee856f0ed21d9c042871b0e2a01040c9821300020ec4123814d02620514097847502f9084e3758233003a084c0fe4247800205340988145025e277c98092032e2101063b486eb29960f0c131803700820ef2109d82d003e00da0eec0850e2a070c0e780770a72428a0dec40b2822001a05dd9151fd501060208140810b021405d871d1a0502ee05d87150e3a1d1c0de84090ace158c0618d0b16aa00c46778d010de61c9c68486bb142d06f63b480bb0e3a1bac2b1856703ba06f41098b31152249345b542138e2a1c74a08838b051644020eecad7174a0fec61a41bd848e4e9c1e140bb8e3a1c5413980bb03961a3c042871b1a0630d46838ba5049e159c0ee803107f606f20eec71b0e3a341c05d8ba5049e030c32f873d010a) (q (ReplayFast.packedGroup 6 0x192038c09b2f962fdc37d82630782011450d83c5046e340a02fc04f0572017c5fb97cb0285017e01380410816017a032c04107da340ca33935d06e21fec436405f81361bec19d800b0ca22b6c0228a1b1a0604f411b8d10809f006414b802700820eac00e81fd08161dac00c976b01a2044c0544027809e02b418682b900ca0204003840b257e009ccab838b1b42088488090c5058a0af47d7803301b65534cf0402780320204205876d0c5e01c415c804f004e4afc0468065061a055402f8153032602bc04781eb01520b040ab8033066a57bc8f18299018102be15c954f2a9a087c4cb4081809e0c34038857280cb02b41868080809f0234056830d001601c400c856f0d3613bc03283ed07160ae40748031009e026c113937f0185013e379958f009e233c6818c3917ee4c141d9404f8de6563c46788c924ea013c05786d8809f30d40278c36815f20ac379825d0be60d92046c0ad0572023401b40ad80320a5a04ac69b012713bc054408db45e0432038c55f00e2013404f4071808a15b42b4800b00321d241ca82e71356070c6d0838b13ce42240e799452ba62852029c64f00a501962b18064807f00fc0f6405d8abe02a2021c219017d00fe37681e080770fb40cc403585060502014c7310b39002e0b580310052002a017c3d913bd002e00580310ada00c41bd802f001600c401a97d7144234d4059803b07b26d845af403b9a7a02cca6988c922b64a646a04035989600be0058031005e350438c82971a2e02cc510848f1ca215ac67c402f86f600c2005c0311a2e02cc017856f006a102c6848cf92bb2490c46994171a5a002c95f814c806b020c059848f1a2e34246449b5301be1ed2017cd411a2e02cc68495d1029e1bec37c87c71a5a288424783d9034100ae08480af200e4254934857908a6416a014c2191441008e05e9ab2801700a405896f3271e091433684870016008c01f8723025a07cc14f803b026603fc0179835054a090401a804303fe020c003802b203e414c73f9050808707cc2648092806b04e45bc8f2d0126001c0a5867714a2624c52e402f801600fc09696f3271e091414f8023007600a4058802f006a1d2413180fc806b3b1c041402f801600fc09696f3271e091414f84a1004600ec07f8133023e02540f980292bf611ec058803509de020c003802b005d00d625d84c32dfe09c2017c1ff014a09cc45e904f203e3f248218e29005e116c01a829d32fa40da01fc00b271e5bcc12280230c2e1a5c23d8029008602cc1018749007e02b400e40438052002c9c796f3048a008c30b86970162154c27780c88047002c2a9802901624e3cb79866d00ba11a430485fb306a005c08291c901ea032a005c02901624e3c011808d0172119c2a9804300e215c42b9809f0032002c52840cb854a0a541e080c88173154c9c796f3048a008c30b808d03e602c401480b900e2010c2e081130193027c04140b9a71e5bcc12286170e3615c2046c0b1004600a4b79938f048a154c04686170ae21c6c34a80b8811b5bcc9c7824500522e62011c0b1271e502caac80290046154c02180710e2a15c2038d2e307f1010eb7981f304823a4c09b4023805202cc01181d12a01008e9c7940b016217640118b7516f62db40648b70804700a49c7940b016217640118c11182e30740648c0c804702cc32f96f3271e091401481fb004602cc37d940b005202c49c785d90086223446d91c334aa01c46c492991b0501c605980711ae609ec6b740719bbe4ddc6d740438df656ea01fcbed07960f3c59b4029ade60d640149179008500a6b7981f522f202c49c78245065e00fca0586fd025a556423e81010052056408183591a6a00ec1e0808d02aa04dc61f8cf91a120954018403fa71e01c401f85c5052d00fe059866d2de602c48bc81f51a7a01c43a48101007e056417186950d32100c1b9998f039501c6058832f2de607d48bc938f048a185c00b846908ce040409b815902ae01c42a986c1078502c6b79938f048a19b4058874901960cbc0fa97d70a8e185cbd28469020205640ab8359026e01c41e040cb81621d249c780cb0e32122a065c0b10aa65bcc9c782450726032c375871f0c2e017423488392392098c1e183c133e6039cda899e0819757ec3a4938f274a0344165853500ba0cd416d85c1012502c607b96f30aa6032c09d87470e3a02c209dc09f092903de0658553271e1764b798719281657ec05885350c7619143a38d3501ee04ec0ad857719aa12e414f84cb248a5b546ed8b26827702cc00382310f8d03dea0596f3271e09140fd812d1645032e8bc96f306b2010e021801c815700649274049865e0d6a020c04900821c543b6869b19de012499a80411a1201240208715061a340c06186511a02042c45385170e65017e0d193a6804f4afcb42844d0896009c02f954b043a265a024c0ab0091023e0478f9a80931c5439b804900821c8499a92bf0e8e683c33c80cb01ee00cc15e849c81ef1ccc39b954b063a4edca1892f681b7066ca7340ab8092010438a876d0d361c8499a92bf2d0a11342259559004e1cecbd8954b132d012638a876d0d361c8495f830d00922f3c5dd80f71bbe223491d95d91789012605587150e42012495f87330bb22eb426c86db04a2377a055c7150e4202ac020876d0d364afc3a382250e6e04ec33c80cba736) (ReplayFast.packedGroup 6 0x20ca1393ad019500ae01a803100560fb4c4888db0ef2237442c930511be225c385867b0afa1944ac3874d198a1b4c36a89ef0212497ca57852b08aa06cc4324035802a285a015c015142e0054041802300560fb401a989111b61de401c9587282e279c50e832f2d86032c13483c1027201da01cc3c50b5500d600a805b010500ae00a80830046289c50d8031002a020c01189ef02e60ffc0154015806a01b400a80f10062286400980a3025e280403c814105ba00e451383c500ba4f0c048407980f200d62b6856b006901e64ef8141006201b403c8a0080db01ec00ac06d1432050446b8015005e0462036c01500b7008c5134015816e05042b4801500b601b450a407b8e921c6414b85f680ef289cdc28a1880d30ed43a485470ae615d401180e6809f013c054404d809a04c202dc55f008901060a485150e0a0cb4125810907e258dc3fc885708910056034805b006201dc01185690abe3494020807b14be35a40d883d1002901ee01880230292086c01c40418ca233045008ca703620102034c05b006201dc32880231a1601a41868d2500f6028c04196bd0862490c46994172b22333c8bc8c7a80f7008c660805b00620c34692806900ee19443a38083013206c41e88bc9119615cc27084b71aad01a65b0805b00d201dc01180311a16020c21891f329e901a65bb80770046330402d803118c60cb41f8833880b734642b680770ade33ec0118651043637346854059814600bc12b404f810215da017c0ff08460c3401780950e9200bc02789df096e02a2027c02f095203fc1ca82b901ea0e2c0c68345082e05cc0d2819d035206ac82590891ff23ebc07780c500d21e54b4a402f809e016407f8273142a03d450d81411446248c0178687010e66343958a1311b617643bc938f3219016601180e8809f03fc1c580f51436279c3a48031038642240e7802f13de042c5118059144e008c02d80ab021e013c03d93f680b300c4a2e837d0afe53fc30e8058821728540d88cf2820b04f450d41018282288c50c8a17005e069c3a840ff81fe0644b6f40ff87b6007c01180a584c60f6c8ed97cb0e926d84069830d082e12dcaee40a3814a028a07ec4a1015103de3738736814708b400e4039833e566a019c03101ee03fc08081050822028c19780270e9200e41f680c900660bf459e95e511b61de407e8547198a02ea07ec57d29de032a051c03907da03240199a8f0146009c17e8b3d2bca236c3bc810b16aa6284a0b8cc50daa6a4c05d80fd16ba1c5c1cc410b865e1d24beb854716ba097405d40a38072028c01941058062101c009410181fe00c401b840701a903fe1ca801281fb579446e930511be22443869297041a1014355836f0a46464a07bc023002503d6186809f1b41002e2a7800a80471a8c01140e982a2002a073c14500150056351801481cb0dfc00540c7818e002a01bc6a3006d037e351837281b71a8c09a40d1840e002a00fc01f0015033e0dc800a819b058400540cb8d460482064c6a308050016002800a81831e7400540bf8632002a01ac6a30069018e031800a817b083c00540b98d6a002a039c073001502cec1b800a8163649c00540af8c86002a056cedb0015029e3518612812717fc00540898112002a047c17100150236b2d800a8103129c00540758b5e002a038d3350015019699d800a80bf141c005405b8d1e002a027c6690015010e333800a80731a8c18e402f8de6228a013c0270072153c0ae874913be001c197804f1192456c0b183ed005e2cbc1ec80430a8e2e92027c15d13be001ca7a9417165e5b0c5d54043804e00e42a78bb502ba053c5d34039804e277c01c8bb50086001a01cc9df0432016c1f6804f13be001c197802700be01d41dd801f1b2e039401c405f8002277a02dc04f13be05743ad8bb1165e1bcccb887e702c5013e12689de80870014021402fa8221dfa013c0270efe277c0ae9411165e0f640058023176a19ec5c58ba70e1a4a02013c02300160fb401389df02ba50540b1402780462ed2012c1c328ee6a94018402381a6008c01282690d3a1024a6581d50cea029a012c0230812009400c818a8047008c0ae80270d3613bc011804f005e2e9a027c04f004d00be013802313be2cbca7a88c924ea10c49c040278046277c013802f061a2ea2017c023174e002c3288023124e24945d1867d08ea136408592bb108621e44538031095a12bc2c08587084a5e7c2b68455018a04a41828cbd1749009e011815c804b009ca088025061a008c005802f0d361a745d1815d17522e14ae98ba6805f009c02d80d2804f02ac0118b2f02ba00bc00e4025804602b401397c50049009e0568023004e1a743bf8030804f57bc18680270061016eaf79427066e044a012c77f0049013e2b78030808313640859270804f054c00c80d302260a5c0664023861a017c02780270082102c15c80190e92002c0188023063a016c1b9803305fa118459e81090b0a3f4c09f812080b700c402083ed001615a403280cf036e5e140e3805a80cb0ae418e800b0ca20dcc0199ac509b2042c421944c8047009c020840b0062013c15c97cb00ca15a4020840b0e924d0c0e3851d2362008a032c02700821dac04986c080bf013c01380410ed60ae4005805f3782010461c97cb17ee0ca404d865108162b6c6888071066a0cdc0898ce1008a))) (q (ReplayFast.packedGroup 6 0x51ac00e819b2c1a004c071821b03ae084438082ef132e00ec5ca946304150036aaf80088017070c004c005013e0004004800b006206c40078e55001a056c069832f0aea0794243851b07ae12a4b46400f8016001400087470046056c006400b80120014000801d0016008c2b6821b002214e4851992f02ca03f45bc844680170014000809f001e004cbdc800a801f0014000801d013e02940eb821b1e42085a004c0050002005c01780088017008c017803701923c8405d4009840a0072002c00b000e00240028355268500260058007000a00241aa87370e2e04cc39d835901525bcc05381c8801357dc002800b000e0d5452c800f003602a407b80150012004c25b84112f9a6f3c0f540158ae2003e00580050e2a1d1c0ca80068017070c002801b28ee00940058015001d00963a38308802b1c643a480972685002e00d9477006200141e287233512003c0119ab3002a15e47c9841d098e132c26684c1054e002c1d382ab151a18140128f1735e606c43378b3508be2f7401693d32989003e00280a3032a1c54007401b800a006c1d587492d420144013802b2822001c0f7803f0062015406d931b26b2307c9c9402b800a006c08a87190dfe0f14011802b2b3602d406181393702015a015c0230272232493a915b24fa343cb148d1c804f0014b50801b00461cec2ec805107561d2401383db030e032433d8037000a0f1491385ab08c1009e00381ef007e00c402a859a80370014b50872301460cec1ac81bb04e6006c01395952f9a014439b873b2262440485b87170256626c02590cb039a079a013c00501460d3c015401b800a06ec079801b02b61a7438a874704be1034a7085e305420bd200dc0052d424d0c07b800f2a5603cc0dd9a050036181434f8570803706945bc8e84801f070c01c4005801e006c3a480050b3a1cca002c035001e006c011874901da1bac38c87312bee16cc002823f238a04e401197b9004e19fc0d29411006e037c0649b1924ed00163a480050012001a00dc01d001e028c1a6801b00571d1c38a82ca8037006c0b48165001e028c1a6803503ae00e401582cb1c6e2de46eb402b8cf6059404e827301460dc439186ff0e321c5c3988a592bee004406b84a328e606d4c4881f911be237446d8897260a45d43bc83bf01aa063c0c081e9038204740df832d06d2014c0459b988037027400780a3069a03b401a907100361c5438c87170e62075cafb8011214651cc8528fe50a3e00ac1e89ac6805703540c0832d023a31442d181be80373954165400f8066003c01e800734aa014400e803500564d0cd808c2506be006a019da55003a003c0eb816500666e049a18010806705bc02b400f807a001c0b980512f720124aa1800f00966d84019400fb4aa0074391803500a200f40078165000e5ee4013867f0de2010461a400f800e5ee4013867f0092550c19d81731fca4224d809079024608a400796f7100203bc3cf811100833114c498c36807b6954028801d006a00e43a48005007a3f94844804106c242541da823e808300c46228181023630da01ec031039e06c410281051a5230e4b619bd51dc900e601892d10826642c0fb4035807200d409981c901b2070c8f38051033a012c1778997171500e601a813303920364aab960d00de070c0b9821523ce03b4156801d006602744cb82ef004d00d6aab81332c1a01bc0e18173042a479c01a80ed055a00cc00e809d23b65ee45554035842a00aea3387370e7623dc1ad401b82f6041cd2b81768033008c04e4017802e000402281671a4a006409380fb01d601040a3401999060f4400e40179a4a082400b8ccb1976100401e4017802e0fb4692820907a2317400d94d2802f349400b82f714b1005e0ad817e802b01ac00481ba801b51dc002400b8062028404d84591a51001600180470061000e0a0800b000a285c00180151432574437c80168017288c50c8003000a663c50b40059432000c3ad80050016003439187010de600bca3c89c700b204e432f81252915003600189ef14460064386800c8033005446d8779282e005e03a8a1c801b002c001987132ed002e00180050eb60054005800d01ba236c90e887d0ef202145098139282e0f1450e85770162018c00b400d80061c344f7400b8006005406081170006037490e9a62800b000c00a80c73699000e51380030106280400a80c71432288c3798005006203c42b48a152c0e21cc92192b311a627bca2c81da800b000c513856d0105000e18680a9144e000c00c8005026200ba002c015144e2864001801913ce01ac4e380cd0ad200344ef4003802a289c1868a17000a284c0058002801b018450a400b861a00bc072800b288d001650c801913ce1bec0028a1f00ce003200cca2700320e54d3787470595001600a8a27061a00ac00280a88057289c1868a1b13ce1bec0158035005e07f40804035942e005450c808d012627bc50e8a1306521f72015ca27009a016200ac0150106008c5138015010600ac01a840701966d840158015010600d41f6840713be6de4a6e88db0ef20504ac389e6806b050400a8083006a50444f386fb142e008c51395d1143100d600a8a170106008c51380cb04ae5e241e2814f143100ae0a080150106008c51380350ca2624446d87790056016cacc803880b700c400a80f913de0df4c8b4039802a) (q (ReplayFast.packedGroup 4 0x1bc400280010012003400f83b1061a1d2400580d0801b67ac004400580122de400480f3002a0c34009800102be01fc03e800d00320044057800480230c3400b800901e6057c03f800100fa003405c8011111e00542b8401980120044079815f00fe005c000807d001a02e4447830d002a02cc2b8400d801a004200bc00923060c3405180010152010c010401580220024000958300e1004e0e1800e80230044004819302b5003e007815b0011003e1868013001268ec12b8263001d004e0048001003e0ec4d1d830d001d004600080ce80130c34004400f8002013a005c0810151002600580010012033c00885770016000400480cf001e017c20e80bc8023000402f859e801f002c018947700126aca005c0010012033c00380a90086040c0079a5500021cec9a180890ae2002c0708064801f000405480cf069a0034165854700521c540478570801b000402f400b800202f42b84009800202a4b31813323ce67d40564005837602fa000c30d000a000400499f30016008c002800d04360072006c01d0016002400780110302003400580230146002400281c3306658340718197257e087402540118016008c1e88c7d000a002c0118017198a234c3bd8009035e13642c3400f8ade070a006c0190017003400580070012064c0ce80050002) (ReplayFast.packedGroup 1 0x3000a000400680ce800b0014006800b000e003c000830d001201a4038400b801a00041868073000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40135 : (runProg 6 (evenMask 217) (s40135,get4 s40135 0) p40135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h74 h78 h91 h96 h106 h109 h110 h111 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u106 (R u74 Z2169 74) 106) 110)
  have u108 := (R u110 (R u106 (R u74 Z2175 74) 106) 110)
  have u98 := (R u110 (R u106 (R u74 Z2180 74) 106) 110)
  have u46 := (R u110 Z2348 110)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s40135 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3581,(R Z7252 u108 108),(R u1 Z4 1)⟩,⟨(R Z915 u66 66),(R (R (R Z4813 u32 32) u78 78) u96 96),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1573,(R (R Z5350 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2699,Z6176,Z2699,Z2699⟩⟩,⟨⟨Z225,Z3775,(R Z7429 u108 108),Z225⟩,⟨Z1094,(R Z4900 u78 78),Z1094,Z1094⟩,⟨(R u117 Z1909 117),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),Z6450,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R Z4047 u78 78),(R (R Z7704 u64 64) u128 128),(R u106 (R u74 Z476 74) 106)⟩,⟨Z1192,Z5025,Z1192,Z1192⟩,⟨Z2070,(R (R (R Z5617 u32 32) u96 96) u109 109),Z2070,Z2070⟩,⟨(R u57 Z3000 57),Z6753,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z716,Z4528,Z716,Z716⟩,⟨(R Z1419 u32 32),Z5192,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5802,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3351,Z6923,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,Z7298,(R u65 Z30 65)⟩,⟨(R Z969 u91 91),(R (R (R Z4834 u32 32) u78 78) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1718,Z5416,Z1718,Z1718⟩,⟨(R u53 Z2726 53),Z6242,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z301,Z3809,(R (R Z7478 u64 64) u128 128),Z301⟩,⟨Z1117,Z4928,Z1117,Z1117⟩,⟨(R u110 Z1965 110),Z5535,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2857,(R (R Z6529 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4140 u32 32) u96 96),Z7757,(R u4 Z551 4)⟩,⟨(R Z1232 u96 96),Z5045,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2197,(R (R Z5633 u32 32) u96 96),Z2197,Z2197⟩,⟨(R Z3050 u91 91),Z6796,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z745,Z4724,Z745,Z745⟩,⟨Z1471,(R (R Z5235 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2560,Z5839,Z2560,Z2560⟩,⟨Z3424,(R (R Z6970 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3680,(R (R Z7342 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4854 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1805,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1805,Z1805⟩,⟨(R u117 Z2747 117),Z6310,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z334,Z3861,(R (R Z7577 u64 64) u128 128),Z334⟩,⟨Z1137,(R Z4964 u91 91),Z1137,Z1137⟩,⟨(R u111 Z2012 111),(R Z5563 u109 109),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2904,(R (R Z6598 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z606,Z4388,(R (R Z7810 u98 98) u108 108),Z606⟩,⟨(R Z1309 u10 10),(R Z5099 u91 91),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨(R Z2264 u42 42),(R (R Z5649 u32 32) u96 96),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6830,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z806 u78 78),(R Z4750 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1498,Z5267,Z1498,Z1498⟩,⟨Z2645,Z5982,Z2645,Z2645⟩,⟨Z3489,(R (R Z7036 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3727,(R (R Z7387 u64 64) u128 128),(R u68 (R Z174 u66 66) 68)⟩,⟨(R u117 Z1056 117),(R (R Z4881 u78 78) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1837 4),(R (R Z5483 u91 91) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2763 53),Z6374,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3885,(R Z7652 u98 98),(R u68 Z372 68)⟩,⟨Z1166,(R (R Z4987 u32 32) u96 96),Z1166,Z1166⟩,⟨Z2044,(R (R Z5591 u32 32) u96 96),Z2044,Z2044⟩,⟨(R u57 Z2927 57),(R (R Z6671 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4443 u32 32) u96 96),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1347,(R (R Z5124 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u111 Z2434 111),(R Z5717 u109 109),(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R (R Z6877 u64 64) u108 108) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z877,(R Z4781 u78 78),Z877,Z877⟩,⟨Z1544,(R Z5313 u91 91),Z1544,Z1544⟩,⟨Z2671,Z6042,Z2671,Z2671⟩,⟨Z3539,Z7196,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3586,(R (R (R Z7271 u64 64) u98 98) u128 128),(R u1 Z12 1)⟩,⟨Z928,(R Z4819 u78 78),Z928,Z928⟩,⟨Z1594,Z5357,Z1594,Z1594⟩,⟨Z2706,Z6189,Z2706,Z2706⟩⟩,⟨⟨Z250,Z3782,(R (R Z7443 u64 64) u128 128),Z250⟩,⟨Z1101,Z4905,Z1101,Z1101⟩,⟨Z1925,(R (R Z5517 u32 32) u96 96),Z1925,Z1925⟩,⟨(R u53 Z2821 53),(R Z6474 u108 108),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z512,(R (R Z4069 u32 32) u96 96),(R (R (R Z7726 u64 64) u108 108) u128 128),Z512⟩,⟨(R Z1207 u32 32),(R Z5029 u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2077,(R (R Z5621 u32 32) u96 96),Z2077,Z2077⟩,⟨(R u57 Z3010 57),Z6767,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z728 u47 47),Z4552,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5202,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u111 (R u110 Z2482 110) 111),Z5813,(R u111 (R u110 Z2482 110) 111),(R u111 (R u110 Z2482 110) 111)⟩,⟨Z3357,(R Z6927 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3639,(R Z7302 u108 108),(R (R u65 Z34 65) u66 66)⟩,⟨(R u4 Z978 4),(R Z4838 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1736 u42 42),(R Z5424 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2732 53),Z6256,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z310,Z3828,(R (R Z7500 u64 64) u128 128),Z310⟩,⟨Z1121,Z4934,Z1121,Z1121⟩,⟨Z1977,Z5540,Z1977,Z1977⟩,⟨Z2871,(R Z6538 u98 98),Z2871,Z2871⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4204 u32 32) u96 96),(R (R (R Z7775 u64 64) u98 98) u128 128),(R u4 Z564 4)⟩,⟨(R u57 Z1239 57),Z5055,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2213,(R (R Z5637 u32 32) u96 96),Z2213,Z2213⟩,⟨(R Z3073 u64 64),Z6809,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u111 Z750 111),(R Z4737 u78 78),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1475,(R (R Z5240 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2582,Z5857,Z2582,Z2582⟩,⟨Z3430,(R (R Z6981 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3686,Z7347,(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),(R Z4858 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1815,(R Z5453 u91 91),Z1815,Z1815⟩,⟨(R u117 Z2751 117),(R Z6318 u98 98),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3873,(R (R Z7596 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1153,(R Z4971 u109 109),Z1153,Z1153⟩,⟨(R u111 Z2020 111),Z5570,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R Z2909 u128 128),(R Z6622 u98 98),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z615,Z4416,(R (R (R Z7826 u64 64) u108 108) u128 128),Z615⟩,⟨Z1315,Z5106,Z1315,Z1315⟩,⟨(R (R Z2316 u46 46) u47 47),Z5654,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6838 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4756 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1506,(R Z5289 u109 109),Z1506,Z1506⟩,⟨Z2649,Z5992,Z2649,Z2649⟩,⟨Z3496,Z7178,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3733,Z7399,(R u1 Z186 1)⟩,⟨(R u117 Z1064 117),(R Z4885 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1863 68),(R Z5490 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2783 117),Z6394,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z3997 u32 32) u78 78) u96 96),(R (R (R Z7666 u64 64) u98 98) u128 128),(R u68 Z379 68)⟩,⟨Z1173,Z4991,Z1173,Z1173⟩,⟨Z2050,(R (R Z5595 u32 32) u96 96),Z2050,Z2050⟩,⟨(R u121 Z2936 121),(R (R (R Z6688 u64 64) u108 108) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z666,(R (R Z4452 u32 32) u96 96),Z666,Z666⟩,⟨Z1363,Z5137,Z1363,Z1363⟩,⟨(R u111 Z2444 111),(R Z5729 u109 109),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R u111 Z3256 111),Z6904,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z887,(R Z4795 u78 78),Z887,Z887⟩,⟨(R Z1551 u78 78),Z5329,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2678,Z6054,Z2678,Z2678⟩,⟨Z3545,Z7217,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3594,(R Z7278 u108 108),(R u1 Z16 1)⟩,⟨Z940,(R Z4825 u78 78),Z940,Z940⟩,⟨(R (R Z1601 u91 91) u96 96),Z5386,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2714,Z6206,Z2714,Z2714⟩⟩,⟨⟨Z270,Z3789,(R (R Z7452 u64 64) u128 128),Z270⟩,⟨Z1105,Z4912,Z1105,Z1105⟩,⟨(R Z1946 u46 46),Z5521,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2835 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z518,Z4088,Z7735,Z518⟩,⟨Z1212,(R Z5035 u109 109),Z1212,Z1212⟩,⟨Z2081,(R (R (R Z5625 u32 32) u96 96) u109 109),Z2081,Z2081⟩,⟨(R u57 Z3014 57),(R Z6774 u108 108),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z734,(R Z4636 u109 109),Z734,Z734⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5219 u91 91),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5819 u109 109),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3375,Z6937,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3647,(R Z7327 u108 108),Z88⟩,⟨(R u4 Z986 4),(R Z4843 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1777,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1777,Z1777⟩,⟨(R u117 Z2738 117),Z6270,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z322,Z3833,Z7522,Z322⟩,⟨Z1125,(R Z4944 u109 109),Z1125,Z1125⟩,⟨(R Z2002 u47 47),Z5553,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2882,Z6548,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z580 68),(R Z4316 u91 91),(R (R (R Z7790 u64 64) u108 108) u128 128),(R u68 Z580 68)⟩,⟨(R u121 Z1270 121),Z5064,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2234 111),(R (R Z5641 u32 32) u96 96),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3087,Z6818,Z3087,Z3087⟩⟩,⟨⟨Z762,(R Z4742 u78 78),Z762,Z762⟩,⟨Z1481,(R (R Z5244 u32 32) u96 96),Z1481,Z1481⟩,⟨(R Z2608 u122 122),Z5872,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3456,Z6992,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3692,Z7356,(R u68 Z162 68)⟩,⟨(R u53 Z1030 53),(R Z4872 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1822 4),(R Z5463 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2755 53),Z6342,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3877,(R (R Z7622 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1157,Z4977,Z1157,Z1157⟩,⟨Z2030,Z5576,Z2030,Z2030⟩,⟨(R u57 Z2916 57),(R Z6634 u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z621,(R (R Z4428 u32 32) u96 96),(R (R Z7842 u64 64) u128 128),Z621⟩,⟨(R u74 Z1322 74),(R (R Z5115 u32 32) u96 96),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R Z2321 u47 47),Z5676,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6847 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4761 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1510,Z5294,Z1510,Z1510⟩,⟨Z2661,(R Z6010 u108 108),Z2661,Z2661⟩,⟨Z3503,Z7182,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3739,(R (R Z7410 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1070,(R Z4891 u78 78),Z1070,Z1070⟩,⟨(R u53 Z1877 53),(R Z5501 u91 91),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2787 117),Z6410,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4004 u78 78),(R (R Z7677 u64 64) u128 128),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1177,Z4999,Z1177,Z1177⟩,⟨Z2056,(R (R (R Z5600 u32 32) u96 96) u109 109),Z2056,Z2056⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u122 122),Z6716,(R (R u121 (R Z2945 u105 105) 121) u122 122),(R (R u121 (R Z2945 u105 105) 121) u122 122)⟩⟩,⟨⟨(R (R Z678 u10 10) u46 46),(R (R Z4459 u32 32) u96 96),(R (R Z678 u10 10) u46 46),(R (R Z678 u10 10) u46 46)⟩,⟨Z1394,Z5161,Z1394,Z1394⟩,⟨(R u111 (R Z2448 u109 109) 111),Z5746,(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,⟨Z3319,(R Z6909 u98 98),Z3319,Z3319⟩⟩,⟨⟨Z895,(R (R Z4802 u78 78) u91 91),Z895,Z895⟩,⟨Z1565,(R (R Z5341 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2684,Z6078,Z2684,Z2684⟩,⟨Z3563,Z7228,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3610,(R (R Z7292 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R Z964 u91 91),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1659,(R Z5394 u109 109),Z1659,Z1659⟩,⟨Z2718,(R (R Z6230 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),Z3801,(R (R Z7463 u98 98) u108 108),(R (R Z279 u66 66) u78 78)⟩,⟨Z1113,Z4918,Z1113,Z1113⟩,⟨(R u110 Z1952 110),Z5528,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u117 Z2845 117),(R Z6502 u98 98),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z543 u91 91),Z4112,(R Z7742 u98 98),(R Z543 u91 91)⟩,⟨Z1224,Z5041,Z1224,Z1224⟩,⟨(R u57 Z2102 57),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3028 121),Z6782,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z739,Z4672,Z739,Z739⟩,⟨Z1450,Z5226,Z1450,Z1450⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5831 u109 109),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3386,(R Z6941 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3674,Z7334,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),(R Z4848 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1789,(R (R (R Z5436 u32 32) u91 91) u96 96),Z1789,Z1789⟩,⟨(R u117 Z2742 117),Z6294,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z329,Z3854,(R (R Z7556 u64 64) u128 128),Z329⟩,⟨Z1129,(R (R (R Z4953 u32 32) u91 91) u96 96),Z1129,Z1129⟩,⟨(R u111 Z2008 111),Z5558,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2895,(R (R Z6566 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z599,(R Z4368 u91 91),(R (R (R Z7802 u64 64) u98 98) u128 128),Z599⟩,⟨(R Z1282 u91 91),Z5087,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2248,(R (R Z5645 u32 32) u96 96),Z2248,Z2248⟩,⟨(R (R Z3102 u108 108) u122 122),Z6823,(R (R Z3102 u108 108) u122 122),(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨Z780,(R Z4746 u78 78),Z780,Z780⟩,⟨Z1490,(R Z5260 u109 109),Z1490,Z1490⟩,⟨Z2623,Z5970,Z2623,Z2623⟩,⟨Z3470,(R (R (R Z7015 u64 64) u98 98) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3719,(R Z7365 u108 108),(R u68 Z170 68)⟩,⟨(R u53 Z1038 53),(R (R Z4876 u78 78) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1831 4),(R Z5478 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2759 53),Z6354,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3881,(R (R Z7642 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1162,(R (R (R Z4983 u32 32) u96 96) u109 109),Z1162,Z1162⟩,⟨Z2038,Z5586,Z2038,Z2038⟩,⟨(R u57 Z2921 57),(R Z6654 u108 108),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z4437 u32 32) u96 96) u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u74 Z1331 74),(R (R Z5120 u32 32) u96 96),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z5686 u109 109),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R (R Z3206 u122 122) u128 128),(R (R Z6858 u98 98) u108 108),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4766 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1520,Z5305,Z1520,Z1520⟩,⟨Z2666,Z6034,Z2666,Z2666⟩,⟨Z3531,Z7192,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3759,(R (R Z7422 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1087,(R Z4895 u78 78),Z1087,Z1087⟩,⟨(R u53 Z1888 53),(R Z5508 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2807 53),Z6426,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4024 u78 78),(R Z7689 u98 98),(R u65 Z427 65)⟩,⟨Z1181,Z5008,Z1181,Z1181⟩,⟨Z2062,(R (R Z5604 u32 32) u96 96),Z2062,Z2062⟩,⟨(R u57 Z2951 57),Z6725,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z708,(R (R Z4465 u32 32) u96 96),Z708,Z708⟩,⟨Z1404,Z5176,Z1404,Z1404⟩,⟨(R u111 Z2452 111),(R Z5792 u109 109),(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨Z3331,Z6917,Z3331,Z3331⟩⟩,⟨⟨Z908,(R (R Z4809 u78 78) u91 91),Z908,Z908⟩,⟨Z1569,(R (R Z5346 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2694,(R (R Z6100 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3574,(R (R Z7247 u64 64) u128 128),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3582,(R (R Z7256 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R Z916 u66 66),(R Z4815 u78 78),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R Z1574 u32 32),(R (R Z5351 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2703,Z6182,Z2703,Z2703⟩⟩,⟨⟨Z228,Z3776,(R (R Z7433 u64 64) u128 128),Z228⟩,⟨Z1097,(R Z4901 u78 78),Z1097,Z1097⟩,⟨(R u117 Z1913 117),(R (R Z5514 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2818 53),Z6454,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z4056,(R (R (R Z7711 u64 64) u98 98) u128 128),(R u106 (R u74 Z482 74) 106)⟩,⟨Z1195,Z5026,Z1195,Z1195⟩,⟨Z2072,(R (R Z5618 u32 32) u96 96),Z2072,Z2072⟩,⟨(R u57 Z3001 57),Z6754,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z717,Z4540,Z717,Z717⟩,⟨(R Z1420 u32 32),(R Z5193 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2476 u46 46) u47 47),Z5807,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3352,(R Z6924 u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R Z7299 u98 98),(R u65 Z31 65)⟩,⟨Z970,(R (R (R Z4835 u32 32) u78 78) u96 96),Z970,Z970⟩,⟨Z1724,Z5417,Z1724,Z1724⟩,⟨(R u53 Z2728 53),Z6245,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z302,Z3823,(R (R (R Z7482 u64 64) u108 108) u128 128),Z302⟩,⟨Z1118,Z4930,Z1118,Z1118⟩,⟨Z1966,Z5536,Z1966,Z1966⟩,⟨Z2859,(R (R Z6530 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z554 4),Z4188,(R (R Z7758 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R Z1233 u96 96),Z5048,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2198,(R (R Z5634 u32 32) u96 96),Z2198,Z2198⟩,⟨Z3052,(R Z6798 u98 98),Z3052,Z3052⟩⟩,⟨⟨(R u111 Z746 111),Z4732,(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1472,(R (R Z5236 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2575,Z5852,Z2575,Z2575⟩,⟨Z3425,Z6972,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3682,Z7343,(R u4 Z144 4)⟩,⟨(R u68 Z1010 68),(R Z4855 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1808,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1808,Z1808⟩,⟨(R u117 Z2748 117),Z6312,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3862,Z7578,(R u4 Z335 4)⟩,⟨Z1143,(R (R Z4966 u32 32) u96 96),Z1143,Z1143⟩,⟨Z2013,(R Z5564 u109 109),Z2013,Z2013⟩,⟨(R Z2906 u128 128),(R (R Z6600 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z608,Z4396,(R (R (R (R Z7811 u64 64) u98 98) u108 108) u128 128),Z608⟩,⟨Z1310,(R Z5100 u91 91),Z1310,Z1310⟩,⟨(R Z2266 u42 42),(R (R Z5650 u32 32) u96 96),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6831 u98 98),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z4753 u78 78) u91 91),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1499,(R Z5277 u109 109),Z1499,Z1499⟩,⟨Z2646,Z5985,Z2646,Z2646⟩,⟨Z3491,Z7173,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z175,Z3729,(R (R (R Z7391 u64 64) u108 108) u128 128),Z175⟩,⟨(R u117 Z1058 117),(R (R Z4882 u78 78) u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1838 4),(R (R Z5485 u91 91) u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2780 117),Z6378,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3886,Z7658,(R u68 Z373 68)⟩,⟨Z1167,(R (R Z4988 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2045,(R (R Z5592 u32 32) u96 96),Z2045,Z2045⟩,⟨(R u57 Z2928 57),(R (R Z6672 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z654,(R (R Z4444 u32 32) u96 96),Z654,Z654⟩,⟨Z1349,(R (R Z5125 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u111 Z2435 111),Z5721,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z6883 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z879,(R Z4782 u78 78),Z879,Z879⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R (R Z5314 u32 32) u91 91) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2673,Z6044,Z2673,Z2673⟩,⟨Z3540,(R Z7197 u108 108),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,Z7272,(R u1 Z13 1)⟩,⟨Z932,(R Z4822 u78 78),Z932,Z932⟩,⟨Z1595,Z5362,Z1595,Z1595⟩,⟨Z2709,Z6190,Z2709,Z2709⟩⟩,⟨⟨Z251,Z3784,Z7444,Z251⟩,⟨Z1102,(R Z4906 u91 91),Z1102,Z1102⟩,⟨Z1931,(R (R Z5518 u32 32) u96 96),Z1931,Z1931⟩,⟨(R u53 Z2822 53),(R (R Z6489 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z514,(R (R Z4071 u32 32) u96 96),(R (R Z7732 u64 64) u128 128),Z514⟩,⟨(R Z1208 u32 32),(R Z5030 u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2078,(R (R Z5622 u32 32) u96 96),Z2078,Z2078⟩,⟨(R u57 Z3011 57),Z6768,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z729 u47 47),Z4604,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R (R Z5209 u32 32) u91 91) u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u111 (R u110 Z2484 110) 111),Z5814,(R u111 (R u110 Z2484 110) 111),(R u111 (R u110 Z2484 110) 111)⟩,⟨Z3359,(R (R Z6931 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3641,(R (R Z7306 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R Z4840 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1738 u42 42),(R Z5427 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2735 53),Z6258,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z315,Z3829,Z7503,Z315⟩,⟨Z1122,Z4935,Z1122,Z1122⟩,⟨Z1984,Z5541,Z1984,Z1984⟩,⟨Z2878,(R Z6540 u98 98),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z566 4),Z4220,(R (R Z7781 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R u57 Z1242 57),Z5056,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2215 u47 47),(R (R Z5638 u32 32) u96 96),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3074 u64 64),(R Z6813 u108 108),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u111 Z751 111),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1476,(R (R Z5241 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2583,Z5861,Z2583,Z2583⟩,⟨Z3443,Z6982,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3689,(R (R Z7352 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),(R (R Z4868 u78 78) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1816,(R Z5455 u91 91),Z1816,Z1816⟩,⟨(R u117 Z2752 117),Z6322,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3874,(R (R Z7604 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1154,Z4972,Z1154,Z1154⟩,⟨(R u111 Z2021 111),Z5571,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z2910 u128 128),(R (R (R Z6626 u64 64) u98 98) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z618,Z4420,(R (R Z7832 u64 64) u128 128),Z618⟩,⟨Z1316,Z5108,Z1316,Z1316⟩,⟨(R (R Z2318 u46 46) u47 47),Z5659,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3158,Z6839,Z3158,Z3158⟩⟩,⟨⟨Z811,(R Z4757 u78 78),Z811,Z811⟩,⟨Z1507,(R Z5290 u109 109),Z1507,Z1507⟩,⟨Z2657,Z5994,Z2657,Z2657⟩,⟨Z3498,Z7179,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z187 1),Z3735,Z7400,(R u1 Z187 1)⟩,⟨(R u117 Z1065 117),(R Z4887 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5492 u91 91),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u117 Z2784 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z384,(R (R (R Z3999 u32 32) u78 78) u96 96),(R (R Z7672 u64 64) u128 128),Z384⟩,⟨Z1174,Z4993,Z1174,Z1174⟩,⟨Z2052,(R (R Z5596 u32 32) u96 96),Z2052,Z2052⟩,⟨(R u121 Z2938 121),(R (R Z6710 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z675 u10 10) u46 46),(R (R Z4453 u32 32) u96 96),(R (R Z675 u10 10) u46 46),(R (R Z675 u10 10) u46 46)⟩,⟨Z1364,Z5139,Z1364,Z1364⟩,⟨(R u111 Z2445 111),(R Z5731 u109 109),(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨(R u111 Z3257 111),Z6906,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z888,(R Z4798 u78 78),Z888,Z888⟩,⟨(R (R Z1552 u78 78) u96 96),Z5331,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2679,Z6058,Z2679,Z2679⟩,⟨Z3546,Z7218,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,Z7281,(R u1 Z18 1)⟩,⟨Z942,(R (R (R Z4826 u32 32) u78 78) u96 96),Z942,Z942⟩,⟨(R (R Z1602 u91 91) u96 96),Z5388,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2715,Z6210,Z2715,Z2715⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),Z3791,Z7455,(R (R Z275 u66 66) u78 78)⟩,⟨Z1107,(R Z4913 u109 109),Z1107,Z1107⟩,⟨(R Z1948 u46 46),Z5523,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2836 117),Z6494,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z532,(R Z4092 u109 109),(R Z7736 u108 108),Z532⟩,⟨Z1215,Z5036,Z1215,Z1215⟩,⟨Z2082,(R (R (R Z5626 u32 32) u96 96) u109 109),Z2082,Z2082⟩,⟨(R u57 Z3015 57),(R (R Z6778 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u111 Z735 111),(R Z4644 u109 109),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R Z1446 u96 96),(R Z5220 u91 91),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5821 u109 109),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3382,(R Z6938 u98 98),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3651,(R (R Z7331 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),(R Z4844 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1782,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1782,Z1782⟩,⟨(R u117 Z2739 117),Z6286,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z323,Z3835,Z7525,Z323⟩,⟨Z1126,Z4946,Z1126,Z1126⟩,⟨(R Z2003 u47 47),Z5555,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2883 u64 64),(R Z6550 u108 108),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),(R (R (R Z4320 u32 32) u91 91) u96 96),(R (R Z7796 u64 64) u128 128),(R u74 (R u68 Z583 68) 74)⟩,⟨(R u121 Z1271 121),(R (R Z5075 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,(R (R Z5642 u32 32) u96 96),Z2235,Z2235⟩,⟨(R (R (R Z3099 u108 108) u122 122) u128 128),Z6819,(R (R (R Z3099 u108 108) u122 122) u128 128),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z771,(R (R Z4743 u78 78) u109 109),Z771,Z771⟩,⟨Z1484,(R (R Z5245 u32 32) u96 96),Z1484,Z1484⟩,⟨(R (R Z2610 u98 98) u122 122),Z5954,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3458,Z6995,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3696,(R Z7357 u108 108),(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),(R Z4873 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1825 4),(R (R Z5473 u91 91) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2756 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3878,(R (R (R Z7626 u64 64) u108 108) u128 128),(R u4 Z352 4)⟩,⟨Z1158,(R (R Z4979 u32 32) u96 96),Z1158,Z1158⟩,⟨Z2032,Z5582,Z2032,Z2032⟩,⟨(R u57 Z2917 57),Z6646,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z637,(R (R Z4433 u32 32) u96 96),(R (R (R Z7848 u64 64) u108 108) u128 128),Z637⟩,⟨Z1325,(R (R Z5116 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u110 (R u106 Z2385 106) 110),Z5678,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6850,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4763 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1517,Z5296,Z1517,Z1517⟩,⟨Z2662,Z6022,Z2662,Z2662⟩,⟨Z3505,(R (R Z7187 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3741,Z7414,(R u65 Z207 65)⟩,⟨Z1076,(R Z4892 u78 78),Z1076,Z1076⟩,⟨(R u53 Z1879 53),(R Z5504 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2788 117),Z6412,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4008 u78 78),(R (R (R Z7681 u64 64) u108 108) u128 128),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1178,Z5000,Z1178,Z1178⟩,⟨Z2057,(R (R Z5601 u32 32) u96 96),Z2057,Z2057⟩,⟨(R u57 Z2947 57),Z6719,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z705,(R (R Z4461 u32 32) u96 96),Z705,Z705⟩,⟨Z1396,Z5163,Z1396,Z1396⟩,⟨(R u111 (R Z2449 u109 109) 111),Z5749,(R u111 (R Z2449 u109 109) 111),(R u111 (R Z2449 u109 109) 111)⟩,⟨Z3321,Z6910,Z3321,Z3321⟩⟩,⟨⟨Z897,(R (R Z4804 u78 78) u91 91),Z897,Z897⟩,⟨Z1566,(R (R Z5343 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2690,(R Z6082 u108 108),Z2690,Z2690⟩,⟨Z3566,(R (R Z7237 u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3611,Z7295,(R u65 Z27 65)⟩,⟨Z966,(R (R (R Z4831 u32 32) u78 78) u96 96),Z966,Z966⟩,⟨(R u1 Z1663 1),Z5407,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2721 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),Z3803,(R (R (R Z7467 u64 64) u98 98) u128 128),(R (R Z280 u66 66) u78 78)⟩,⟨Z1114,Z4920,Z1114,Z1114⟩,⟨Z1954,Z5530,Z1954,Z1954⟩,⟨(R u117 Z2846 117),Z6510,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z544 u91 91),Z4116,(R (R Z7743 u98 98) u108 108),(R Z544 u91 91)⟩,⟨(R Z1229 u96 96),Z5042,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2189,(R (R (R Z5630 u32 32) u96 96) u109 109),Z2189,Z2189⟩,⟨(R u121 Z3036 121),Z6787,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u111 Z740 111),Z4708,(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1455,Z5228,Z1455,Z1455⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5836 u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3388,(R (R Z6945 u64 64) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3675,(R Z7335 u98 98),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4850 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1799,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1799,Z1799⟩,⟨(R u117 Z2743 117),Z6298,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z330,Z3858,(R (R (R Z7560 u64 64) u108 108) u128 128),Z330⟩,⟨Z1132,(R Z4957 u91 91),Z1132,Z1132⟩,⟨Z2009,(R Z5559 u109 109),Z2009,Z2009⟩,⟨Z2897,(R (R Z6568 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z600,(R (R Z4369 u32 32) u96 96),(R (R Z7803 u98 98) u108 108),Z600⟩,⟨Z1288,(R Z5088 u91 91),Z1288,Z1288⟩,⟨Z2249,(R (R Z5646 u32 32) u96 96),Z2249,Z2249⟩,⟨(R (R (R Z3104 u108 108) u122 122) u128 128),(R Z6824 u108 108),(R (R (R Z3104 u108 108) u122 122) u128 128),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R Z783 u32 32),(R Z4747 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1495,Z5261,Z1495,Z1495⟩,⟨Z2634,Z5974,Z2634,Z2634⟩,⟨Z3471,(R (R Z7021 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3721,(R (R Z7369 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u53 Z1041 53),(R (R Z4878 u78 78) u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1833 4),(R Z5479 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2760 53),Z6358,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3882,Z7643,(R u68 Z366 68)⟩,⟨Z1163,(R (R Z4984 u32 32) u96 96),Z1163,Z1163⟩,⟨Z2039,(R (R Z5587 u32 32) u96 96),Z2039,Z2039⟩,⟨(R u57 Z2922 57),Z6666,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z4439 u32 32) u96 96) u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R Z1336 u122 122),(R (R Z5121 u32 32) u96 96),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u110 (R (R Z2398 u78 78) u109 109) 110),Z5691,(R u110 (R (R Z2398 u78 78) u109 109) 110),(R u110 (R (R Z2398 u78 78) u109 109) 110)⟩,⟨Z3211,(R Z6861 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z859,(R Z4767 u78 78),Z859,Z859⟩,⟨Z1531,Z5310,Z1531,Z1531⟩,⟨Z2667,Z6036,Z2667,Z2667⟩,⟨Z3533,Z7193,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3761,Z7423,(R u65 Z214 65)⟩,⟨Z1088,(R Z4896 u78 78),Z1088,Z1088⟩,⟨(R u117 Z1900 117),(R (R Z5509 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2808 53),Z6442,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4025 u78 78),Z7691,(R u65 Z430 65)⟩,⟨Z1182,Z5009,Z1182,Z1182⟩,⟨Z2064,(R (R Z5605 u32 32) u96 96),Z2064,Z2064⟩,⟨(R u57 Z2953 57),(R (R Z6730 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z710,(R (R Z4467 u32 32) u96 96),Z710,Z710⟩,⟨(R Z1415 u32 32),Z5183,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u111 (R Z2453 u109 109) 111),(R Z5793 u109 109),(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,⟨Z3337,Z6920,Z3337,Z3337⟩⟩,⟨⟨(R Z911 u66 66),(R (R Z4810 u78 78) u91 91),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1570,(R (R Z5347 u32 32) u96 96),Z1570,Z1570⟩,⟨Z2695,Z6170,Z2695,Z2695⟩,⟨Z3575,Z7248,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3583,Z7259,(R u1 Z8 1)⟩,⟨Z917,(R Z4817 u78 78),Z917,Z917⟩,⟨(R Z1577 u32 32),(R Z5355 u109 109),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2704,Z6184,Z2704,Z2704⟩⟩,⟨⟨Z248,Z3778,Z7435,Z248⟩,⟨Z1098,(R Z4902 u78 78),Z1098,Z1098⟩,⟨(R Z1919 u109 109),(R (R Z5515 u32 32) u96 96),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2819 53),Z6458,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),(R Z4064 u91 91),Z7721,(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨(R Z1203 u32 32),Z5027,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2073,(R (R Z5619 u32 32) u96 96),Z2073,Z2073⟩,⟨(R u57 Z3002 57),Z6755,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z719,Z4544,Z719,Z719⟩,⟨Z1435,(R (R Z5195 u32 32) u96 96),Z1435,Z1435⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5809,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3353,Z6925,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,Z7300,(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1734 u42 42),(R (R (R Z5418 u32 32) u91 91) u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2729 53),Z6250,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z303,Z3826,(R (R Z7488 u64 64) u128 128),Z303⟩,⟨Z1119,Z4932,Z1119,Z1119⟩,⟨(R u110 Z1970 110),Z5538,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z2866,(R (R Z6532 u64 64) u128 128),Z2866,Z2866⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4201 u32 32) u96 96),(R (R (R Z7762 u64 64) u108 108) u128 128),(R u4 Z555 4)⟩,⟨(R Z1234 u96 96),Z5052,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2210 u47 47),(R (R Z5635 u32 32) u96 96),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3068,Z6800,Z3068,Z3068⟩⟩,⟨⟨(R u111 Z747 111),(R Z4733 u78 78),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1473,(R (R Z5238 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2576,Z5854,Z2576,Z2576⟩,⟨Z3427,Z6976,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3683,Z7344,(R u4 Z152 4)⟩,⟨(R u68 Z1012 68),(R Z4856 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1813,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1813,Z1813⟩,⟨(R u117 Z2749 117),Z6314,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3866,(R (R Z7587 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1146,Z4968,Z1146,Z1146⟩,⟨(R u111 Z2014 111),(R Z5565 u109 109),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z2907 u128 128),(R Z6602 u98 98),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z609,Z4408,(R (R (R Z7817 u64 64) u98 98) u128 128),Z609⟩,⟨(R Z1311 u10 10),(R (R Z5102 u32 32) u96 96),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2267,(R (R Z5651 u32 32) u96 96),Z2267,Z2267⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6833,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4754 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1500,(R Z5285 u109 109),Z1500,Z1500⟩,⟨Z2647,Z5986,Z2647,Z2647⟩,⟨Z3493,Z7175,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3730,(R (R Z7397 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u117 Z1059 117),(R Z4883 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1851 68),(R (R Z5486 u91 91) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2781 117),(R Z6381 u108 108),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3898,(R (R Z7659 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1169,(R (R Z4989 u32 32) u96 96),Z1169,Z1169⟩,⟨Z2046,(R (R Z5593 u32 32) u96 96),Z2046,Z2046⟩,⟨(R u57 Z2929 57),(R Z6682 u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z655,(R (R Z4445 u32 32) u96 96),Z655,Z655⟩,⟨Z1353,(R (R Z5126 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u111 Z2436 111),Z5722,(R u111 Z2436 111),(R u111 Z2436 111)⟩,⟨(R Z3237 u47 47),Z6901,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z882,(R (R Z4784 u78 78) u91 91),Z882,Z882⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5319 u91 91) u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2675,Z6046,Z2675,Z2675⟩,⟨Z3542,(R (R Z7201 u64 64) u128 128),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,(R Z7273 u108 108),(R u1 Z14 1)⟩,⟨Z935,(R Z4823 u78 78),Z935,Z935⟩,⟨Z1599,Z5369,Z1599,Z1599⟩,⟨Z2710,Z6194,Z2710,Z2710⟩⟩,⟨⟨Z258,Z3786,Z7447,Z258⟩,⟨Z1103,Z4907,Z1103,Z1103⟩,⟨Z1937,(R (R Z5519 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u117 Z2833 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z515,(R (R Z4072 u32 32) u96 96),(R Z7733 u98 98),Z515⟩,⟨Z1209,(R Z5032 u109 109),Z1209,Z1209⟩,⟨Z2079,(R (R Z5623 u32 32) u96 96),Z2079,Z2079⟩,⟨(R u57 Z3012 57),Z6769,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z731 u47 47),Z4616,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5210 u91 91),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u111 Z2489 111),Z5816,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3372,Z6934,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3642,(R (R Z7319 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4841 u78 78) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1765,(R Z5428 u91 91),Z1765,Z1765⟩,⟨(R u53 Z2736 53),Z6260,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z317,Z3830,(R (R Z7511 u64 64) u128 128),Z317⟩,⟨Z1123,(R Z4937 u91 91),Z1123,Z1123⟩,⟨(R Z1998 u47 47),(R Z5551 u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2880 u64 64),Z6542,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),Z4240,Z7785,(R u74 (R u68 Z574 68) 74)⟩,⟨(R u57 Z1248 57),Z5057,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2232 111),(R (R Z5639 u32 32) u96 96),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R Z3075 u64 64),Z6816,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z752,(R Z4739 u78 78),Z752,Z752⟩,⟨Z1478,(R (R Z5242 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2585,Z5863,Z2585,Z2585⟩,⟨Z3446,Z6983,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3690,Z7353,(R u68 Z160 68)⟩,⟨Z1023,(R Z4869 u78 78),Z1023,Z1023⟩,⟨Z1817,(R Z5461 u91 91),Z1817,Z1817⟩,⟨Z2753,Z6326,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z346 4),Z3875,(R (R (R Z7611 u64 64) u98 98) u128 128),(R u4 Z346 4)⟩,⟨Z1155,Z4975,Z1155,Z1155⟩,⟨(R u111 Z2023 111),Z5573,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R Z2911 u128 128),(R (R (R Z6628 u64 64) u98 98) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z619,(R (R Z4421 u32 32) u96 96),(R Z7835 u108 108),Z619⟩,⟨(R u74 Z1317 74),Z5111,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R (R Z2319 u46 46) u47 47),Z5662,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6842,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4759 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1508,(R Z5291 u109 109),Z1508,Z1508⟩,⟨Z2659,Z6002,Z2659,Z2659⟩,⟨Z3500,(R Z7180 u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3737,(R Z7403 u98 98),(R u1 Z192 1)⟩,⟨(R u117 Z1067 117),(R Z4889 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,(R Z5493 u91 91),Z1871,Z1871⟩,⟨(R u117 Z2785 117),(R (R Z6400 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z387,(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z7673 u108 108),Z387⟩,⟨Z1175,(R Z4994 u109 109),Z1175,Z1175⟩,⟨Z2053,(R (R Z5597 u32 32) u96 96),Z2053,Z2053⟩,⟨(R u121 Z2941 121),Z6714,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4456 u32 32) u96 96),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1365,Z5144,Z1365,Z1365⟩,⟨(R u111 Z2446 111),Z5742,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨(R Z3259 u128 128),Z6907,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z890,(R (R Z4799 u78 78) u91 91),Z890,Z890⟩,⟨Z1553,Z5336,Z1553,Z1553⟩,⟨Z2681,Z6062,Z2681,Z2681⟩,⟨Z3547,Z7220,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R (R Z7282 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z950,(R (R (R Z4827 u32 32) u78 78) u96 96),Z950,Z950⟩,⟨(R Z1603 u96 96),(R Z5390 u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2716,(R Z6214 u108 108),Z2716,Z2716⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),Z3799,(R (R Z7460 u64 64) u128 128),(R (R Z276 u66 66) u78 78)⟩,⟨Z1108,Z4914,Z1108,Z1108⟩,⟨(R Z1949 u46 46),(R Z5524 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2843 117),Z6496,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z540 u91 91),Z4104,Z7739,(R Z540 u91 91)⟩,⟨Z1218,Z5038,Z1218,Z1218⟩,⟨(R u57 Z2095 57),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3026 121),Z6779,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z737,(R Z4648 u109 109),Z737,Z737⟩,⟨Z1447,(R (R Z5222 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5822 u109 109),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3384,Z6939,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3671,Z7332,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),(R Z4846 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1787,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1787,Z1787⟩,⟨(R u117 Z2740 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z327,Z3837,(R (R Z7530 u64 64) u128 128),Z327⟩,⟨Z1127,Z4948,Z1127,Z1127⟩,⟨(R u111 Z2005 111),Z5556,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨Z2891,(R Z6552 u108 108),Z2891,Z2891⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R (R Z4340 u91 91) u109 109),(R Z7797 u98 98),(R u74 (R u68 Z586 68) 74)⟩,⟨(R u121 Z1279 121),Z5079,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2239 u105 105) u108 108),(R (R Z5643 u32 32) u96 96),(R (R Z2239 u105 105) u108 108),(R (R Z2239 u105 105) u108 108)⟩,⟨(R (R Z3100 u122 122) u128 128),Z6820,(R (R Z3100 u122 122) u128 128),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨Z773,(R Z4744 u78 78),Z773,Z773⟩,⟨Z1485,(R (R Z5246 u32 32) u96 96),Z1485,Z1485⟩,⟨(R (R Z2611 u98 98) u122 122),Z5962,(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3467,(R (R Z7000 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3716,(R (R Z7361 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u53 Z1033 53),(R Z4874 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1827 4),(R Z5474 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2757 53),(R (R Z6348 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3879,(R (R Z7632 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1160,(R (R Z4980 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2033,Z5583,Z2033,Z2033⟩,⟨(R u57 Z2918 57),(R (R Z6650 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z639,(R (R Z4435 u32 32) u96 96),Z639,Z639⟩,⟨(R u74 Z1326 74),(R (R Z5118 u32 32) u96 96),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u110 (R u106 Z2386 106) 110),Z5679,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R Z3183 u46 46),(R (R Z6855 u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4764 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1518,Z5297,Z1518,Z1518⟩,⟨Z2663,(R (R Z6026 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3527,Z7189,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3756,(R Z7418 u108 108),(R u65 Z208 65)⟩,⟨Z1078,(R Z4893 u78 78),Z1078,Z1078⟩,⟨(R u53 Z1885 53),(R Z5506 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2789 117),Z6414,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4016 u78 78),(R (R Z7687 u64 64) u128 128),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1179,Z5001,Z1179,Z1179⟩,⟨Z2059,(R (R Z5602 u32 32) u96 96),Z2059,Z2059⟩,⟨(R u57 Z2948 57),Z6720,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z706,(R (R Z4463 u32 32) u96 96),Z706,Z706⟩,⟨Z1398,(R Z5168 u109 109),Z1398,Z1398⟩,⟨(R u111 (R Z2450 u109 109) 111),Z5752,(R u111 (R Z2450 u109 109) 111),(R u111 (R Z2450 u109 109) 111)⟩,⟨Z3323,Z6911,Z3323,Z3323⟩⟩,⟨⟨Z899,(R (R (R Z4805 u78 78) u91 91) u109 109),Z899,Z899⟩,⟨Z1567,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1567,Z1567⟩,⟨Z2692,Z6094,Z2692,Z2692⟩,⟨Z3568,Z7238,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,Z7296,(R u65 Z28 65)⟩,⟨(R Z967 u91 91),(R (R (R Z4832 u32 32) u78 78) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u65 Z1698 65),Z5408,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2724 53),Z6234,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z281,Z3806,(R (R Z7473 u64 64) u128 128),Z281⟩,⟨Z1115,Z4921,Z1115,Z1115⟩,⟨(R u110 Z1959 110),Z5533,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u117 Z2847 117),(R Z6514 u108 108),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z545 u91 91),Z4120,(R (R (R Z7747 u64 64) u98 98) u128 128),(R Z545 u91 91)⟩,⟨(R Z1230 u96 96),Z5043,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2191,(R (R (R Z5631 u32 32) u96 96) u109 109),Z2191,Z2191⟩,⟨(R u121 Z3037 121),(R Z6788 u108 108),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u111 Z741 111),Z4716,(R u111 Z741 111),(R u111 Z741 111)⟩,⟨Z1469,Z5232,Z1469,Z1469⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5837 u109 109),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3390,(R (R Z6958 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3677,Z7337,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4851 u78 78) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1802,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1802,Z1802⟩,⟨(R u117 Z2744 117),Z6302,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z332,Z3859,(R (R Z7566 u64 64) u128 128),Z332⟩,⟨Z1134,(R Z4959 u91 91),Z1134,Z1134⟩,⟨Z2010,(R Z5560 u109 109),Z2010,Z2010⟩,⟨Z2898,Z6578,Z2898,Z2898⟩⟩,⟨⟨Z602,(R (R Z4372 u32 32) u96 96),(R Z7806 u98 98),Z602⟩,⟨Z1289,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1289,Z1289⟩,⟨Z2259,(R (R Z5647 u32 32) u96 96),Z2259,Z2259⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6828 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4748 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1496,Z5265,Z1496,Z1496⟩,⟨Z2635,Z5978,Z2635,Z2635⟩,⟨Z3472,(R (R Z7026 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3722,(R (R Z7382 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u53 Z1043 53),(R (R Z4879 u78 78) u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1834 4),(R (R Z5481 u91 91) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2761 53),Z6362,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3883,Z7646,(R u68 Z367 68)⟩,⟨Z1164,(R (R Z4985 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2040,(R (R Z5589 u32 32) u96 96),Z2040,Z2040⟩,⟨(R u57 Z2925 57),(R (R Z6669 u64 64) u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R Z4440 u32 32) u96 96) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1343,(R (R Z5122 u32 32) u96 96),Z1343,Z1343⟩,⟨(R u111 Z2432 111),Z5697,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6869 u108 108),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z864,(R Z4768 u78 78),Z864,Z864⟩,⟨Z1533,Z5311,Z1533,Z1533⟩,⟨Z2668,Z6038,Z2668,Z2668⟩,⟨Z3534,(R Z7194 u98 98),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3762,Z7424,(R u65 Z218 65)⟩,⟨Z1090,(R Z4898 u78 78),Z1090,Z1090⟩,⟨(R u117 Z1903 117),(R (R Z5510 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2809 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u74 Z469 74),(R Z4027 u78 78),(R Z7692 u108 108),(R u74 Z469 74)⟩,⟨Z1186,Z5011,Z1186,Z1186⟩,⟨Z2066,(R (R Z5606 u32 32) u96 96),Z2066,Z2066⟩,⟨(R u57 Z2955 57),Z6748,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z711,(R (R Z4468 u32 32) u96 96),Z711,Z711⟩,⟨(R Z1417 u32 32),Z5188,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2454,(R Z5794 u109 109),Z2454,Z2454⟩,⟨Z3339,Z6921,Z3339,Z3339⟩⟩,⟨⟨(R Z913 u66 66),(R (R Z4811 u78 78) u91 91),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1571,(R (R Z5348 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2697,Z6172,Z2697,Z2697⟩,⟨Z3577,(R Z7249 u98 98),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3585,(R (R Z7264 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z922,(R (R Z4818 u78 78) u109 109),Z922,Z922⟩,⟨Z1593,Z5356,Z1593,Z1593⟩,⟨Z2705,Z6185,Z2705,Z2705⟩⟩,⟨⟨Z249,Z3780,(R Z7439 u108 108),Z249⟩,⟨Z1100,(R Z4903 u78 78),Z1100,Z1100⟩,⟨Z1924,(R (R Z5516 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u53 Z2820 53),Z6470,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z493,Z4068,(R (R Z7722 u64 64) u128 128),Z493⟩,⟨Z1205,Z5028,Z1205,Z1205⟩,⟨Z2076,(R (R Z5620 u32 32) u96 96),Z2076,Z2076⟩,⟨(R u57 Z3003 57),(R (R Z6763 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z722,Z4548,Z722,Z722⟩,⟨Z1436,Z5197,Z1436,Z1436⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5811,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3355,Z6926,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,Z7301,(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1735,(R Z5422 u91 91),Z1735,Z1735⟩,⟨(R u53 Z2731 53),Z6254,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z304,Z3827,Z7499,Z304⟩,⟨Z1120,Z4933,Z1120,Z1120⟩,⟨(R Z1973 u98 98),Z5539,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2869,Z6536,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4203 u32 32) u96 96),(R (R Z7768 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1235,Z5053,Z1235,Z1235⟩,⟨(R Z2212 u47 47),(R (R Z5636 u32 32) u96 96),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3072,(R (R Z6805 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u111 Z749 111),(R (R Z4736 u78 78) u91 91),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1474,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1474,Z1474⟩,⟨Z2581,Z5855,Z2581,Z2581⟩,⟨Z3428,(R Z6977 u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3684,(R Z7345 u98 98),(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),(R Z4857 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1814,(R (R Z5446 u91 91) u109 109),Z1814,Z1814⟩,⟨(R u117 Z2750 117),Z6316,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3868,Z7588,(R u4 Z340 4)⟩,⟨Z1151,Z4970,Z1151,Z1151⟩,⟨(R u111 Z2018 111),Z5568,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2908,(R Z6606 u98 98),Z2908,Z2908⟩⟩,⟨⟨Z611,Z4412,(R (R Z7822 u64 64) u128 128),Z611⟩,⟨(R Z1313 u10 10),Z5104,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R Z2268 u42 42),(R (R Z5652 u32 32) u96 96),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6834 u108 108),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z809 u96 96),(R (R (R Z4755 u32 32) u78 78) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1505,(R Z5287 u109 109),Z1505,Z1505⟩,⟨Z2648,Z5990,Z2648,Z2648⟩,⟨Z3495,Z7177,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3732,Z7398,(R u1 Z180 1)⟩,⟨(R u117 Z1062 117),(R Z4884 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1854 68),(R (R Z5487 u91 91) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2782 117),(R Z6382 u108 108),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z3977 u78 78),(R (R Z7662 u98 98) u108 108),(R u68 Z378 68)⟩,⟨Z1172,(R (R Z4990 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2047,(R (R Z5594 u32 32) u96 96),Z2047,Z2047⟩,⟨(R u121 Z2935 121),(R (R (R Z6686 u64 64) u108 108) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z660,(R (R Z4449 u32 32) u96 96),Z660,Z660⟩,⟨Z1358,Z5135,Z1358,Z1358⟩,⟨(R u111 Z2437 111),(R Z5725 u109 109),(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨(R u111 Z3254 111),Z6902,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z885,(R (R (R Z4786 u32 32) u78 78) u96 96),Z885,Z885⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5327 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2677,Z6050,Z2677,Z2677⟩,⟨Z3543,(R (R Z7214 u64 64) u128 128),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R (R Z7277 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z938,(R Z4824 u78 78),Z938,Z938⟩,⟨(R (R Z1600 u91 91) u96 96),Z5384,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2713,Z6198,Z2713,Z2713⟩⟩,⟨⟨Z264,Z3787,(R Z7448 u108 108),Z264⟩,⟨Z1104,(R (R Z4908 u32 32) u96 96),Z1104,Z1104⟩,⟨(R Z1945 u46 46),(R (R Z5520 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2834 117),(R (R Z6491 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z517,Z4080,Z7734,Z517⟩,⟨Z1211,(R Z5034 u109 109),Z1211,Z1211⟩,⟨Z2080,(R (R Z5624 u32 32) u96 96),Z2080,Z2080⟩,⟨(R u57 Z3013 57),Z6770,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z733,Z4620,Z733,Z733⟩,⟨(R Z1444 u91 91),(R Z5215 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u110 Z2495 110),(R Z5818 u109 109),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3373,Z6935,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3644,Z7323,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R Z4842 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1770,(R Z5429 u91 91),Z1770,Z1770⟩,⟨(R u117 Z2737 117),Z6269,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z321,Z3831,(R (R Z7521 u64 64) u128 128),Z321⟩,⟨Z1124,(R (R Z4939 u32 32) u96 96),Z1124,Z1124⟩,⟨(R Z2001 u47 47),Z5552,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2881 u64 64),Z6546,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4261 u32 32) u96 96),(R (R Z7786 u64 64) u128 128),(R u68 Z577 68)⟩,⟨(R u121 Z1268 121),(R (R Z5060 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 Z2233 111),(R (R Z5640 u32 32) u96 96),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3076,(R (R Z6817 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z758,(R Z4740 u78 78),Z758,Z758⟩,⟨Z1479,(R (R Z5243 u32 32) u96 96),Z1479,Z1479⟩,⟨(R (R Z2607 u98 98) u122 122),Z5865,(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,⟨Z3451,(R (R Z6991 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3691,(R Z7354 u98 98),(R u68 Z161 68)⟩,⟨(R u53 Z1027 53),(R Z4871 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1818,(R Z5462 u91 91),Z1818,Z1818⟩,⟨(R u53 Z2754 53),(R Z6330 u108 108),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3876,(R (R Z7617 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1156,Z4976,Z1156,Z1156⟩,⟨Z2026,Z5574,Z2026,Z2026⟩,⟨(R u57 Z2914 57),Z6630,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z620,(R (R Z4425 u32 32) u96 96),(R (R (R Z7836 u64 64) u108 108) u128 128),Z620⟩,⟨(R u74 Z1320 74),Z5114,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R Z2320 u46 46),(R Z5672 u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3180 u64 64),(R Z6843 u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4760 u78 78) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1509,Z5293,Z1509,Z1509⟩,⟨Z2660,Z6006,Z2660,Z2660⟩,⟨Z3501,Z7181,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3738,Z7409,(R u65 Z202 65)⟩,⟨(R u117 Z1069 117),(R Z4890 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),(R Z5500 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2786 117),Z6406,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4001 u78 78),Z7676,(R u1 Z398 1)⟩,⟨Z1176,Z4998,Z1176,Z1176⟩,⟨Z2055,(R (R Z5599 u32 32) u96 96),Z2055,Z2055⟩,⟨(R u121 Z2943 121),Z6715,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z677 u10 10) u46 46),(R (R Z4457 u32 32) u96 96),(R (R Z677 u10 10) u46 46),(R (R Z677 u10 10) u46 46)⟩,⟨Z1367,Z5146,Z1367,Z1367⟩,⟨(R u111 Z2447 111),Z5743,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3317,Z6908,Z3317,Z3317⟩⟩,⟨⟨Z892,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z892,Z892⟩,⟨Z1564,(R (R Z5340 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2683,Z6074,Z2683,Z2683⟩,⟨Z3550,(R (R Z7226 u64 64) u128 128),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3609,(R (R (R Z7286 u64 64) u108 108) u128 128),(R u65 Z25 65)⟩,⟨Z956,(R (R (R Z4829 u32 32) u78 78) u96 96),Z956,Z956⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5393 u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2717,Z6226,Z2717,Z2717⟩⟩,⟨⟨(R Z277 u66 66),Z3800,(R Z7462 u98 98),(R Z277 u66 66)⟩,⟨Z1110,Z4917,Z1110,Z1110⟩,⟨(R Z1950 u46 46),Z5525,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2844 117),Z6498,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z541,Z4108,(R (R Z7740 u64 64) u128 128),Z541⟩,⟨Z1221,Z5040,Z1221,Z1221⟩,⟨(R u57 Z2100 57),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3027 121),Z6781,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u111 Z738 111),Z4668,(R u111 Z738 111),(R u111 Z738 111)⟩,⟨Z1449,Z5224,Z1449,Z1449⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5824 u109 109),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3385,Z6940,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3672,Z7333,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),(R Z4847 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1788,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),Z1788,Z1788⟩,⟨(R u117 Z2741 117),(R (R Z6292 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z328,Z3840,(R (R Z7538 u64 64) u128 128),Z328⟩,⟨Z1128,Z4949,Z1128,Z1128⟩,⟨Z2007,Z5557,Z2007,Z2007⟩,⟨Z2892,Z6562,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z589 68),(R Z4364 u91 91),(R (R Z7798 u98 98) u108 108),(R u68 Z589 68)⟩,⟨(R u121 Z1280 121),Z5084,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2247,(R (R Z5644 u32 32) u96 96),Z2247,Z2247⟩,⟨(R (R (R Z3101 u108 108) u122 122) u128 128),(R Z6821 u98 98),(R (R (R Z3101 u108 108) u122 122) u128 128),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R Z779 u32 32),(R Z4745 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1487,Z5259,Z1487,Z1487⟩,⟨Z2613,Z5966,Z2613,Z2613⟩,⟨Z3469,(R (R Z7008 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3718,Z7364,(R u68 Z169 68)⟩,⟨(R u53 Z1036 53),(R Z4875 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1828 4),(R Z5476 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2758 53),Z6350,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3880,Z7633,(R u68 Z361 68)⟩,⟨Z1161,(R (R Z4982 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2036,Z5585,Z2036,Z2036⟩,⟨(R u57 Z2920 57),(R (R Z6652 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4436 u32 32) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u74 Z1328 74),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u110 Z2388 110),(R Z5684 u109 109),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u110 Z3204 110),(R Z6857 u98 98),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4765 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1519,Z5303,Z1519,Z1519⟩,⟨Z2665,(R (R Z6028 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3530,Z7191,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3758,Z7421,(R u65 Z212 65)⟩,⟨Z1079,(R Z4894 u78 78),Z1079,Z1079⟩,⟨(R u53 Z1887 53),(R Z5507 u91 91),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2806,Z6422,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4017 u78 78) u109 109),Z7688,(R u65 Z424 65)⟩,⟨Z1180,Z5003,Z1180,Z1180⟩,⟨Z2060,(R (R Z5603 u32 32) u96 96),Z2060,Z2060⟩,⟨(R u57 Z2950 57),Z6722,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z707,(R (R Z4464 u32 32) u96 96),Z707,Z707⟩,⟨Z1403,(R Z5169 u109 109),Z1403,Z1403⟩,⟨(R u111 (R Z2451 u109 109) 111),(R Z5789 u109 109),(R u111 (R Z2451 u109 109) 111),(R u111 (R Z2451 u109 109) 111)⟩,⟨Z3327,(R (R Z6916 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z901,(R (R Z4808 u78 78) u91 91),Z901,Z901⟩,⟨Z1568,(R (R Z5345 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2693,(R (R Z6098 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3569,Z7239,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3620,Z7297,(R u65 Z29 65)⟩,⟨(R Z968 u91 91),(R (R (R Z4833 u32 32) u78 78) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R (R Z1706 u98 98) u105 105),Z5413,(R (R Z1706 u98 98) u105 105),(R (R Z1706 u98 98) u105 105)⟩,⟨(R u53 Z2725 53),Z6236,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z291,Z3808,(R Z7474 u108 108),Z291⟩,⟨Z1116,(R (R Z4924 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u110 Z1964 110),(R Z5534 u109 109),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u117 Z2848 117),Z6526,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z546,(R (R Z4137 u32 32) u96 96),(R (R Z7753 u64 64) u128 128),Z546⟩,⟨Z1231,Z5044,Z1231,Z1231⟩,⟨Z2193,(R (R Z5632 u32 32) u96 96),Z2193,Z2193⟩,⟨(R u121 Z3039 121),(R (R Z6792 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u111 Z744 111),Z4720,(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1470,Z5233,Z1470,Z1470⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5838,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3422,Z6961,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3679,(R Z7338 u108 108),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4852 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1803,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1803,Z1803⟩,⟨(R u117 Z2745 117),Z6306,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z333,Z3860,Z7568,Z333⟩,⟨Z1135,(R Z4963 u91 91),Z1135,Z1135⟩,⟨(R u111 Z2011 111),(R Z5562 u109 109),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z2901,Z6594,Z2901,Z2901⟩⟩,⟨⟨Z603,Z4376,(R (R (R Z7807 u64 64) u98 98) u128 128),Z603⟩,⟨Z1299,(R Z5098 u91 91),Z1299,Z1299⟩,⟨Z2261,(R (R Z5648 u32 32) u96 96),Z2261,Z2261⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6829,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4749 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1497,Z5266,Z1497,Z1497⟩,⟨Z2639,Z5981,Z2639,Z2639⟩,⟨Z3488,(R (R (R Z7030 u64 64) u108 108) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3725,(R Z7383 u108 108),(R u68 Z173 68)⟩,⟨(R u117 Z1053 117),(R (R Z4880 u78 78) u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1836 4),(R (R Z5482 u91 91) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2762 53),(R Z6370 u98 98),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3884,(R (R Z7651 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1165,(R (R Z4986 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2042,(R (R (R Z5590 u32 32) u96 96) u109 109),Z2042,Z2042⟩,⟨(R u57 Z2926 57),(R (R Z6670 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4441 u32 32) u96 96),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1346,(R (R Z5123 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u111 Z2433 111),Z5706,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R Z3233 u64 64),(R (R Z6873 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z869,(R (R (R Z4771 u32 32) u78 78) u96 96),Z869,Z869⟩,⟨Z1535,Z5312,Z1535,Z1535⟩,⟨Z2670,Z6040,Z2670,Z2670⟩,⟨Z3538,Z7195,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3763,Z7428,(R u65 Z219 65)⟩,⟨Z1093,(R Z4899 u78 78),Z1093,Z1093⟩,⟨(R u117 Z1907 117),(R (R Z5512 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2810 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R Z4032 u78 78),(R (R Z7696 u64 64) u128 128),(R u106 (R u74 Z470 74) 106)⟩,⟨Z1189,Z5024,Z1189,Z1189⟩,⟨Z2068,(R (R Z5607 u32 32) u96 96),Z2068,Z2068⟩,⟨Z2999,Z6751,Z2999,Z2999⟩⟩,⟨⟨Z713,Z4520,Z713,Z713⟩,⟨Z1418,Z5191,Z1418,Z1418⟩,⟨Z2472,Z5800,Z2472,Z2472⟩,⟨Z3341,Z6922,Z3341,Z3341⟩⟩,⟨⟨(R Z914 u66 66),(R (R Z4812 u78 78) u91 91),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1572,(R (R Z5349 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2698,Z6174,Z2698,Z2698⟩,⟨Z3579,Z7251,Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40135 ok40135)
