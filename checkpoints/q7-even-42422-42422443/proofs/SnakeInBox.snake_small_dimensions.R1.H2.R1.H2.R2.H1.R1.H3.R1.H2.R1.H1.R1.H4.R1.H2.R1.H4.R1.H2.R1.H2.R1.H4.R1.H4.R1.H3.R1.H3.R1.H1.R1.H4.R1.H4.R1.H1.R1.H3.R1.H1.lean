import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s32980 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326211) (lf 11006607396) (lf 155653)) (node (lf 1368103) (lf 1144027563976278094) (lf 1368103) (lf 1368103)) (node (lf 12685090977) (lf 9372026966613175435342) (lf 12685090977) (lf 12685090977)) (node (lf 1843297) (lf 8191020979543525720078) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3359035) (lf 118760007204926) (lf 1006739467)) (node (lf 103915460059277) (lf 138550142418974) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564335817) (lf 1044959917515800588) (lf 14564335817) (lf 14564335817)) (node (lf 1908841) (lf 118756785979406) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 3539313) (lf 12013707411) (lf 12013707411)) (node (lf 16174686353) (lf 1135030262943186988) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125297862) (lf 1044959919126413348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484269) (lf 6789122477532624715798) (lf 16980484269) (lf 16980484269))) (node (node (lf 4093911053) (lf 837765197262700590) (lf 4093911053) (lf 4093911053)) (node (lf 1515701) (lf 9372062981116543303732) (lf 1515701) (lf 1515701)) (node (lf 135804250415303) (lf 7305577262904345001996) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980582645) (lf 8560289133987883630618) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1335431) (lf 3293455) (lf 127554489745446) (lf 1335431)) (node (lf 3825541159) (lf 1080987064931844192) (lf 3825541159) (lf 3825541159)) (node (lf 1613893) (lf 8855464099248444571744) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 7010456380421731205134) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 112711552835723) (lf 3260743) (lf 972886377337913414) (lf 112711552835723)) (node (lf 8707709976289488437388) (lf 138552290164766) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 1022407285298987028) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 7010456383720266088468) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 84023517438318590189256710) (lf 3506559) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339638579237) (lf 7527109347266800336942) (lf 31339638579237) (lf 31339638579237)) (node (lf 101553901350691461164236816) (lf 1022421581366280248) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194319) (lf 7674692293861860409366) (lf 16175194319) (lf 16175194319))) (node (node (lf 52229017165839) (lf 1008905281637974068) (lf 52229017165839) (lf 52229017165839)) (node (lf 94905178124557991190806554) (lf 1135032462905999418) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691792317210438467608) (lf 6493974566855176880140) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986798679) (lf 101165807632416) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1351813) (lf 3178785) (lf 846777891189915704) (lf 1351813)) (node (lf 15637815465) (lf 1080990363466727526) (lf 15637815465) (lf 15637815465)) (node (lf 56630687948871) (lf 1135039062794436708) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139018789) (lf 90169483231246) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 783705509597364358) (lf 3473751) (lf 999917870841036888) (lf 783705509597364358)) (node (lf 131403519221903) (lf 1117019159478976542) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062963875027697860) (lf 1022439171270885398) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9150666052578913616040) (lf 7231862348601457147924) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5972959257) (lf 117656804573214) (lf 5972959257) (lf 5972959257)) (node (lf 6936804533563976614036) (lf 8855446057362144362542) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8265082710607389065360) (lf 1022431477910601798) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507192074449) (lf 1044917583902113814) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1318945) (lf 138550948438074) (lf 1318945) (lf 1318945)) (node (lf 12685107381) (lf 8855401037858544992332) (lf 12685107381) (lf 12685107381)) (node (lf 9150593986187843141784) (lf 7674638245168773726220) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872496543862660726840) (lf 891800693324169248) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1106053) (lf 3359023) (lf 107764756545596) (lf 1106053)) (node (lf 12550758539) (lf 138555109187704) (lf 12550758539) (lf 12550758539)) (node (lf 5436416071) (lf 1022398488668962828) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 8560136005003482988558) (lf 1892455) (lf 1892455))) (node (node (lf 9731956877) (lf 3424613) (lf 9731956877) (lf 9731956877)) (node (lf 91882494582086001678942224) (lf 9371756731943835041836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912858300615) (lf 1022424878290599968) (lf 114912858300615) (lf 114912858300615)) (node (lf 1071986468854513834) (lf 8191210134026410508308) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 12550627475) (lf 927836090164428844) (lf 12550627475) (lf 12550627475)) (node (lf 16577454247) (lf 7896125296833490157620) (lf 16577454247) (lf 16577454247)) (node (lf 16376168596) (lf 1859676) (lf 16376168596) (lf 16376168596)) (node (lf 1007735) (lf 8560081968405024210970) (lf 1007735) (lf 1007735))) (node (node (lf 55528894308389) (lf 1117004866834595916) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564859) (lf 9150666036628746534988) (lf 1564859) (lf 1564859)) (node (lf 52232641437727) (lf 936825694481678348) (lf 52232641437727) (lf 52232641437727)) (node (lf 16980476092) (lf 6936723459416915230756) (lf 16980476092) (lf 16980476092))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 6789194543922755797030) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1026938371845161046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 104466222612656) (lf 9150593984532266614870) (lf 104466222612656) (lf 104466222612656)) (node (lf 53332690018385) (lf 5903633721598635327502) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11476770955) (lf 3506491) (lf 127556100358206) (lf 11476770955)) (node (lf 103915728511117) (lf 138550545121310) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302231115) (lf 1022413881966198798) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642343) (lf 127552879132686) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 801725406134829203) (lf 3408249) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3557187619) (lf 9150611975841031946284) (lf 3557187619) (lf 3557187619)) (node (lf 8781650092566125265038) (lf 1022431475763118118) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211047) (lf 7674566193072293806102) (lf 7584211047) (lf 7584211047))) (node (node (lf 6241296397) (lf 1080959577141149742) (lf 6241296397) (lf 6241296397)) (node (lf 2039993) (lf 8265060181606887161914) (lf 2039993) (lf 2039993)) (node (lf 135804116066455) (lf 5682272791614206427148) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549861) (lf 6789140497428692369440) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1597579) (lf 3277077) (lf 7010609521500759752752) (lf 1597579)) (node (lf 7046766629) (lf 1144037459580928096) (lf 7046766629) (lf 7046766629)) (node (lf 11953940561512800755716) (lf 8855473106447699329120) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1013431976446263456) (lf 6493974567954688507918) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7527046280383705464964) (lf 3490125) (lf 999907975236386886) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 138552827101214) (lf 26941189316623) (lf 26941189316623)) (node (lf 59929625501773) (lf 1022424877485293588) (lf 59929625501773) (lf 59929625501773)) (node (lf 136905372803301) (lf 6051252713483388846100) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14429659287) (lf 125353386082309) (lf 14429659287) (lf 14429659287)) (node (lf 64325255864357) (lf 8412553062806469427246) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912858316945) (lf 1044959920468590648) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911023) (lf 7674701301061115166742) (lf 16040911023) (lf 16040911023))) (node (node (lf 52228882915351) (lf 1116991671687872519) (lf 52228882915351) (lf 52228882915351)) (node (lf 105015911276699) (lf 1135039059975864378) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384969) (lf 7674566187574735667212) (lf 14564384969) (lf 14564384969)) (node (lf 2040055) (lf 8191201133424225517600) (lf 2040055) (lf 2040055)))) (node (node (node (lf 188423) (lf 3178789) (lf 107764488110136) (lf 188423)) (node (lf 3154485291) (lf 1144040758250029158) (lf 3154485291) (lf 3154485291)) (node (lf 127008023060679) (lf 1144052859119059044) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076771388835266596) (lf 7674638246268285353998) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 927837190347636870) (lf 3277145) (lf 127557845188696) (lf 927837190347636870)) (node (lf 131404458745999) (lf 1144046255204073502) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062962225558880396) (lf 1022420479841370138) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 909355) (lf 6936768486617095995412) (lf 909355) (lf 909355))) (node (node (lf 12416393367) (lf 126452897726494) (lf 12416393367) (lf 12416393367)) (node (lf 9002857884217955877012) (lf 1135032462100693038) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8855446076609772716176) (lf 1044959921408114758) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057856689) (lf 6493974574551758274586) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10625756950164884619280) (lf 927853682484691020) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 139100906021045) (lf 8412724216084984234060) (lf 139100906021045) (lf 139100906021045)) (node (lf 14899822746) (lf 7010609501709550452748) (lf 14899822746) (lf 14899822746)) (node (lf 136904835801273) (lf 936836689597956128) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1646727) (lf 3506479) (lf 972880879779774524) (lf 1646727)) (node (lf 33538393350181) (lf 139654889267326) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973286981) (lf 1022407284762116108) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563297027211302) (lf 855762000700489742) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10805715085) (lf 3424615) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849709) (lf 7600977387255553949740) (lf 132503030849709) (lf 132503030849709)) (node (lf 131405666967751) (lf 124805307924512) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194605) (lf 108861583835156) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214813709) (lf 1008900883591462956) (lf 2214813709) (lf 2214813709)) (node (lf 1107989974287270054) (lf 9150548929844295155764) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 52232775720983) (lf 5460875833932270125068) (lf 52232775720983) (lf 52232775720983)) (node (lf 111830139851395718072385586) (lf 7010609509406131847194) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88255274414891845003001860) (lf 963883578881130574) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 2089151) (lf 1144052857508446284) (lf 2089151) (lf 2089151)) (node (lf 12913288357932668928030) (lf 999876089399181324) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 14093884496544902529086) (lf 792723700545093668) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 548883) (lf 3260681) (lf 8560118003799113007142) (lf 548883)) (node (lf 15503532199) (lf 138552827486294) (lf 15503532199) (lf 15503532199)) (node (lf 103366442483872) (lf 8855473100950141190230) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332555800609) (lf 7674521152677973508110) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 13624270987) (lf 3178821) (lf 999906875724759108) (lf 13624270987)) (node (lf 130304812884133) (lf 927853678659469342) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980291) (lf 124804099964942) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738633) (lf 7010438369321756573716) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10268876947) (lf 3187075) (lf 10268876947) (lf 10268876947)) (node (lf 12148170915) (lf 9150666019036560490540) (lf 12148170915) (lf 12148170915)) (node (lf 62127843434573) (lf 1022425978875985968) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735143) (lf 87970996813846) (lf 8523735143) (lf 8523735143))) (node (node (lf 18144022454295) (lf 138550142418951) (lf 18144022454295) (lf 18144022454295)) (node (lf 16711622825) (lf 8265069188806141919290) (lf 16711622825) (lf 16711622825)) (node (lf 1108004270018969750) (lf 8191029985643268849676) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16443547829) (lf 91270202834976) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 7158066364012550996100) (lf 3227927) (lf 107763951239216) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 1080989263820882020) (lf 11342766245) (lf 11342766245)) (node (lf 15369576645) (lf 1135039062526001248) (lf 15369576645) (lf 15369576645)) (node (lf 827491) (lf 7969714093854136991758) (lf 827491) (lf 827491))) (node (node (lf 25840603766799) (lf 3490127) (lf 972891874896052304) (lf 25840603766799)) (node (lf 91277957943850287122169894) (lf 1117015860944044062) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827885064449117683724) (lf 15234924564) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835899561) (lf 7010483405318030360596) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1677910037) (lf 94567060045854) (lf 1677910037) (lf 1677910037)) (node (lf 101716973740181) (lf 9371783754641110941742) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556937) (lf 1022431477239513148) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372026984762097385646) (lf 7674737329858134196246) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 34636696838159) (lf 918836587625283642) (lf 34636696838159) (lf 34636696838159)) (node (lf 855787295844155546) (lf 1144052856300486714) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 136904298930391) (lf 6936714439023520940044) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577781975) (lf 8191210140623480274976) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1237127) (lf 3162407) (lf 12348784696) (lf 1237127)) (node (lf 11745468587) (lf 1117024658043895920) (lf 11745468587) (lf 11745468587)) (node (lf 127008023109831) (lf 1135043460975231078) (lf 127008023109831) (lf 127008023109831)) (node (lf 134705812644005) (lf 7305739393590442262542) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 3288473615) (lf 3318163) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 8412499018511429255212) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232238784583) (lf 124804905271322) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941707) (lf 6936804515414115024916) (lf 1941707) (lf 1941707))) (node (node (lf 14563877013) (lf 16912523294) (lf 14563877013) (lf 14563877013)) (node (lf 12819308695) (lf 1135039059170557998) (lf 12819308695) (lf 12819308695)) (node (lf 16443449541) (lf 1044959922079203408) (lf 16443449541) (lf 16443449541)) (node (lf 1085498367919587504) (lf 8191075029336124031002) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2617548835) (lf 1008918475777507404) (lf 2617548835) (lf 2617548835)) (node (lf 16980091053) (lf 9371954907919625748556) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 103363488743436) (lf 1826911) (lf 1826911)) (node (lf 9187586568371679461560) (lf 8191327234213792120864) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1646725) (lf 3309873) (lf 127555966140476) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 1026915279751708702) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047159881) (lf 1022420478901846028) (lf 7047159881) (lf 7047159881)) (node (lf 135805324288167) (lf 107761669537806) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14027071633) (lf 3391851) (lf 14027071633) (lf 14027071633)) (node (lf 16174686383) (lf 8486421102795223040044) (lf 16174686383) (lf 16174686383)) (node (lf 131405666967695) (lf 1022408385884373028) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177957) (lf 9932865556) (lf 16175177957) (lf 16175177957))) (node (node (lf 4093861909) (lf 1035922481355735084) (lf 4093861909) (lf 4093861909)) (node (lf 1107989973884518550) (lf 8855464075059188760628) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 52232641372183) (lf 6493893502061884063756) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023651) (lf 104463939911706) (lf 2023651) (lf 2023651))) (node (node (lf 99517413531813) (lf 1026933973664432206) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866543) (lf 9371909873022863589454) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025162959) (lf 5534689832924518449166) (lf 123710025162959) (lf 123710025162959)) (node (lf 140204310257855) (lf 828752497564123172) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 936839988132839462) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1026943869269082208) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5570617411) (lf 9372026971011221946454) (lf 5570617411) (lf 5570617411)) (node (lf 12986944728738600517664) (lf 5903651735997144842254) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1155085) (lf 3293509) (lf 7969930297422576746566) (lf 1155085)) (node (lf 8707709976289488486564) (lf 138552155930654) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695947) (lf 15234875406) (lf 1695947) (lf 1695947)) (node (lf 132506789404901) (lf 82473304375316) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 1144052855360962604) (lf 1466515) (lf 1466515)) (node (lf 62127843434513) (lf 1044959919931719728) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735087) (lf 7969822184643240591382) (lf 8523735087) (lf 8523735087))) (node (node (lf 18144022421519) (lf 927840488210939956) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550665770) (lf 8486511182484352008250) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526963769431) (lf 7010456379322219577356) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 96767761055776) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 303109) (lf 3195163) (lf 11811913776) (lf 303109)) (node (lf 11879653541) (lf 138553767026788) (lf 11879653541) (lf 11879653541)) (node (lf 47834058006599) (lf 1144052858850623584) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892579) (lf 6936714440123032567822) (lf 1892579) (lf 1892579))) (node (node (lf 81605370651179753903570950) (lf 3260753) (lf 999913472794525776) (lf 81605370651179753903570950)) (node (lf 105015240155303) (lf 1117018059967332382) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323589) (lf 1022425977131155478) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063144) (lf 8191075026037589147668) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2214797333) (lf 112159246352414) (lf 2214797333) (lf 2214797333)) (node (lf 103916265447573) (lf 8265069182209072152622) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178579089) (lf 1022425980218163268) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992432) (lf 8191291199919214952470) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 86441664369572614550798358) (lf 1026922978548154426) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 33539064504365) (lf 9371873843126332932172) (lf 33539064504365) (lf 33539064504365)) (node (lf 16711885001) (lf 90169349013516) (lf 16711885001) (lf 16711885001)) (node (lf 66527500640313) (lf 882793494069411872) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 335889) (lf 3375405) (lf 855787289467928636) (lf 335889)) (node (lf 11745452195) (lf 1144046255673950320) (lf 11745452195) (lf 11745452195)) (node (lf 8486466157489772093574) (lf 9372063014101892137072) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003074085041039229092) (lf 7010609502809062080526) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5435957261) (lf 3490145) (lf 5435957261) (lf 5435957261)) (node (lf 62125695688749) (lf 8412526040109193527340) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644900102929465414) (lf 1022408385615937568) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958059) (lf 7010609506107596963860) (lf 1958059) (lf 1958059))) (node (node (lf 7969822190145161576596) (lf 139647037456414) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16577405079) (lf 1144052855495180334) (lf 16577405079) (lf 16577405079)) (node (lf 16376332484) (lf 1044959922616074328) (lf 16376332484) (lf 16376332484)) (node (lf 1085497268139327664) (lf 8560036932408750424090) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12013838499) (lf 1035940073541779532) (lf 12013838499) (lf 12013838499)) (node (lf 34638576082975) (lf 1135032464113958988) (lf 34638576082975) (lf 34638576082975)) (node (lf 69825498701903) (lf 8191237151226128269324) (lf 69825498701903) (lf 69825498701903)) (node (lf 1007675) (lf 10738171936) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1384601) (lf 3211577) (lf 936853182272372798) (lf 1384601)) (node (lf 103915728511147) (lf 837765192095219742) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638012103) (lf 1022431474018287628) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394278) (lf 8191291195521168441358) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812127763) (lf 3408241) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 8412679162496524402732) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491847) (lf 1022421580024102948) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980484325) (lf 7010456384819777716246) (lf 16980484325) (lf 16980484325))) (node (node (lf 6241624091) (lf 138550008930348) (lf 6241624091) (lf 6241624091)) (node (lf 1405154423310975000) (lf 9150666023434607001652) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 103367511432038389123694614) (lf 5903624713299868942348) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007157) (lf 8191327230915257237530) (lf 2007157) (lf 2007157))) (node (node (lf 8412490009117514285188) (lf 1117005966212005966) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819308721) (lf 9371954909019137376334) (lf 12819308721) (lf 12819308721)) (node (lf 17114587351) (lf 6936642382528994508814) (lf 17114587351) (lf 17114587351)) (node (lf 140204243140798) (lf 846766896073637924) (lf 140204243140798) (lf 140204243140798)))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 8560289139485441769508) (lf 548869)) (node (lf 56628003282983) (lf 1144027564110495822) (lf 56628003282983) (lf 56628003282983)) (node (lf 12685025441) (lf 1135043459364618318) (lf 12685025441) (lf 12685025441)) (node (lf 53332690051161) (lf 8559955861018387841038) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 1812062219) (lf 3391803) (lf 999903577189875774) (lf 1812062219)) (node (lf 103915728511141) (lf 1144009971319816222) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638077641) (lf 15234859020) (lf 15638077641) (lf 15638077641)) (node (lf 62129454243941) (lf 999877188910809102) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403111059) (lf 3424627) (lf 10403111059) (lf 10403111059)) (node (lf 8855234388183685070992) (lf 9371954890327439704108) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8191291231262545068174) (lf 15235055652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906480301) (lf 6936696430122569564182) (lf 15906480301) (lf 15906480301))) (node (node (lf 6241394701) (lf 963865986829303854) (lf 6241394701) (lf 6241394701)) (node (lf 16711622837) (lf 1144052855897833524) (lf 16711622837) (lf 16711622837)) (node (lf 119311441649815) (lf 666609716838957068) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114405) (lf 122056126218266) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1597575) (lf 3178773) (lf 828759094633889840) (lf 1597575)) (node (lf 7046766631) (lf 1117015861816655968) (lf 7046766631) (lf 7046766631)) (node (lf 11953832472922519257092) (lf 9150612004428334268512) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123710025113761) (lf 8191048001141289992206) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112711552868493) (lf 3293511) (lf 8191327255104513048646) (lf 112711552868493)) (node (lf 1433647) (lf 1144027563506122782) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 1022418280415428628) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404873) (lf 693635712649740308) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10256777027746147745798) (lf 3539327) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33538930286629) (lf 7600896323561772761134) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858317001) (lf 1022431476971077688) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194287) (lf 846759199492243478) (lf 16175194287) (lf 16175194287))) (node (node (lf 52231030448159) (lf 1026919677798285319) (lf 52231030448159) (lf 52231030448159)) (node (lf 105016045559963) (lf 8855473085556978401338) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691900403601495359512) (lf 6936696424625011425292) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114800375) (lf 7010609512704666730528) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1613957) (lf 3211553) (lf 8560136028093227171896) (lf 1613957)) (node (lf 15637881001) (lf 1117019160351539302) (lf 15637881001) (lf 15637881001)) (node (lf 98530627489893313900199942) (lf 9372026978707803340900) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280644) (lf 8191102044336818536462) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 927820697673220230) (lf 3178841) (lf 1044953867785830488) (lf 927820697673220230)) (node (lf 96218744414351) (lf 138553900974110) (lf 96218744414351) (lf 96218744414351)) (node (lf 936861435992506508) (lf 1044959918186889238) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 909421) (lf 738671708923527188) (lf 909421) (lf 909421))) (node (node (lf 5973155865) (lf 123154228576286) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424759972) (lf 9150593962542034059310) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8855378520966094717072) (lf 1022435875957178438) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192074417) (lf 10067083286) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6509830175) (lf 138550948454458) (lf 6509830175) (lf 6509830175)) (node (lf 12685107373) (lf 9150548943038434689100) (lf 12685107373) (lf 12685107373)) (node (lf 14966939803) (lf 96766418878476) (lf 14966939803) (lf 14966939803)) (node (lf 13872496542763149099064) (lf 8191246169420499304480) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1187975) (lf 3408175) (lf 108864268189756) (lf 1187975)) (node (lf 6862972516324592599178) (lf 138555109204088) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973286983) (lf 1022399588180606988) (lf 5973286983) (lf 5973286983)) (node (lf 57731273252903) (lf 103363622961166) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10805715087) (lf 3457381) (lf 10805715087) (lf 10805715087)) (node (lf 11216124826914795094032) (lf 8412553061706957799468) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122609573945547) (lf 1022425977802244128) (lf 122609573945547) (lf 122609573945547)) (node (lf 1941613) (lf 104463537258516) (lf 1941613) (lf 1941613))) (node (node (lf 12550627467) (lf 927836090298646572) (lf 12550627467) (lf 12550627467)) (node (lf 16577454231) (lf 9150503893848021368884) (lf 16577454231) (lf 16577454231)) (node (lf 1761367) (lf 1044959923018727518) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 96767358402586) (lf 974947) (lf 974947))) (node (node (lf 55528894341157) (lf 138552156397644) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 1135039061183823948) (lf 12819325103) (lf 12819325103)) (node (lf 69825364418591) (lf 8191291194421656813580) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104597409980) (lf 6789194542823244169252) (lf 139104597409980) (lf 139104597409980))))) (node (node (node (node (lf 286731) (lf 3178761) (lf 8191147093527231856678) (lf 286731)) (node (lf 10847144904496058220550) (lf 1035945571099918422) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 104466222612640) (lf 1135030265761759318) (lf 104466222612640) (lf 104466222612640)) (node (lf 53332690018337) (lf 6936651389728249266190) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 13624254603) (lf 3522875) (lf 108864805060676) (lf 13624254603)) (node (lf 130304812916909) (lf 1035930175722176542) (lf 130304812916909) (lf 130304812916909)) (node (lf 5302214723) (lf 1022424877082640398) (lf 5302214723) (lf 5302214723)) (node (lf 66527500754985) (lf 5903633724897170210836) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1220629) (lf 3424633) (lf 1220629) (lf 1220629)) (node (lf 3959840803) (lf 1135032461966475308) (lf 3959840803) (lf 3959840803)) (node (lf 8781650092016033906830) (lf 124805710577702) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523751535) (lf 7969714098252183502870) (lf 8523751535) (lf 8523751535))) (node (node (lf 6241624085) (lf 1116988374160179246) (lf 6241624085) (lf 6241624085)) (node (lf 16711622825) (lf 8486421110491804434490) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568621101254) (lf 5903633720499123699724) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2072821) (lf 7305649331493499338784) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1335443) (lf 3326229) (lf 846773493143404592) (lf 1335443)) (node (lf 3825606697) (lf 1144037459715145824) (lf 3825606697) (lf 3825606697)) (node (lf 13758931139) (lf 9150621011627589025888) (lf 13758931139) (lf 13758931139)) (node (lf 123709958062240) (lf 6936696425724523053070) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 918828891447050372) (lf 3408207) (lf 13288308806) (lf 918828891447050372)) (node (lf 34637904994319) (lf 1144031961552699422) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132727140365) (lf 1022431474555158548) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789388489) (lf 6493974571253223391252) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14429642899) (lf 126452897726469) (lf 14429642899) (lf 14429642899)) (node (lf 33538661720085) (lf 8855274920576303972398) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178595529) (lf 15235219512) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718415) (lf 855766398747000854) (lf 17114718415) (lf 17114718415))) (node (node (lf 34636696870927) (lf 138550545784884) (lf 34636696870927) (lf 34636696870927)) (node (lf 105015911211163) (lf 9372026955618059157562) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885015) (lf 720652912367501324) (lf 16711885015) (lf 16711885015)) (node (lf 17114783975) (lf 103364830920736) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 319495) (lf 3195173) (lf 114361557975096) (lf 319495)) (node (lf 3959791659) (lf 1117024657037197317) (lf 3959791659) (lf 3959791659)) (node (lf 118211393151171) (lf 9150666050922397696102) (lf 118211393151171) (lf 118211393151171)) (node (lf 130307766132933) (lf 8191147080333092323342) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1187857) (lf 3342681) (lf 14898937948) (lf 1187857)) (node (lf 7010555477762724118670) (lf 138555109081118) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1062963875027648652) (lf 1022424877887946778) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 109412288176133264657432618) (lf 7010555462912068419604) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14563877015) (lf 131950455947294) (lf 14563877015) (lf 14563877015)) (node (lf 9002857885867424645268) (lf 8855473078959908634670) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839151171) (lf 1022435876628267088) (lf 5839151171) (lf 5839151171)) (node (lf 132507057660081) (lf 6936696432321592819738) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15100813465) (lf 963882479369502796) (lf 15100813465) (lf 15100813465)) (node (lf 139100906021037) (lf 8486511192379956658252) (lf 139100906021037) (lf 139100906021037)) (node (lf 1654938) (lf 7674692288364302270476) (lf 1654938) (lf 1654938)) (node (lf 1121531563521933528) (lf 8191291205416773091360) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1187973) (lf 3522863) (lf 118759872987196) (lf 1187973)) (node (lf 26941055082509) (lf 918828887084204062) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028805) (lf 1022408384273760268) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777095) (lf 8191210130727875624974) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879456909) (lf 3457383) (lf 11879456909) (lf 11879456909)) (node (lf 11879702697) (lf 7896125292435443646508) (lf 11879702697) (lf 11879702697)) (node (lf 114912858267791) (lf 1022439171941974048) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315693645) (lf 114359142055956) (lf 7315693645) (lf 7315693645))) (node (node (lf 4093911067) (lf 1026915281966759980) (lf 4093911067) (lf 4093911067)) (node (lf 1107989974287270038) (lf 9150593965840568942644) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 48934106488855) (lf 5682236762817187397644) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 846761398515499034) (lf 2023669) (lf 2023669))) (node (node (lf 99517413499043) (lf 963883579015348302) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325167) (lf 8265105228598277226574) (lf 17114325167) (lf 17114325167)) (node (lf 15101321431) (lf 9395994636) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902398014) (lf 8560081973902582349860) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 101166210285606) (lf 77978150488493595035746308)) (node (lf 11745419427) (lf 138552827502678) (lf 11745419427) (lf 11745419427)) (node (lf 1597507) (lf 9150621006130030886998) (lf 1597507) (lf 1597507)) (node (lf 53332555735073) (lf 675618015605342222) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 11476885643) (lf 3195205) (lf 13154091076) (lf 11476885643)) (node (lf 130303739076749) (lf 963882476215304222) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679563) (lf 1022439170734014478) (lf 1679563) (lf 1679563)) (node (lf 66527500738601) (lf 675621314140225556) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12147925139) (lf 3219847) (lf 12147925139) (lf 12147925139)) (node (lf 12148170899) (lf 1135039059036340268) (lf 12148170899) (lf 12148170899)) (node (lf 53331750412361) (lf 1022431476434206768) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927759) (lf 91269531746326) (lf 7449927759) (lf 7449927759))) (node (node (lf 18144022454287) (lf 138550143148078) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622809) (lf 8855364999165921312826) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568553853078) (lf 82472767504396) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007221) (lf 6789194540624220913696) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1089541) (lf 3277079) (lf 108863462883376) (lf 1089541)) (node (lf 11879653543) (lf 1117018060839911524) (lf 11879653543) (lf 11879653543)) (node (lf 15369609413) (lf 9372026976508780085344) (lf 15369609413) (lf 15369609413)) (node (lf 843875) (lf 720654011879129102) (lf 843875) (lf 843875))) (node (node (lf 25840603750411) (lf 3178833) (lf 8191327260602071187536) (lf 25840603750411)) (node (lf 91277957943850287122169870) (lf 138553498271774) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 1022401787874983958) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803273) (lf 7305631310497920057364) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2214797335) (lf 95666571690014) (lf 2214797335) (lf 2214797335)) (node (lf 103915996995749) (lf 7600977388355065577518) (lf 103915996995749) (lf 103915996995749)) (node (lf 132505178579145) (lf 124807186972732) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 891795195766030358) (lf 1974385) (lf 1974385))) (node (node (lf 52228882882575) (lf 927843786880041018) (lf 52228882882575) (lf 52228882882575)) (node (lf 846779546229620890) (lf 8412643151291691417676) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101272265) (lf 7010501415318493364236) (lf 15101272265) (lf 15101272265)) (node (lf 2023655) (lf 104464342564896) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1368199) (lf 3227943) (lf 122058139484216) (lf 1368199)) (node (lf 11611234467) (lf 138554572316784) (lf 11611234467) (lf 11611234467)) (node (lf 7896134315035445444742) (lf 9372063008604333998182) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108474179749) (lf 7674674275065304383502) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5435957263) (lf 3375457) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 1135002775152082988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523106831) (lf 1044959918455324698) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941675) (lf 7010591491709087449108) (lf 1941675) (lf 1941675))) (node (node (lf 12416458905) (lf 16911679495) (lf 12416458905) (lf 12416458905)) (node (lf 16577454265) (lf 9372026949020989390894) (lf 16577454265) (lf 16577454265)) (node (lf 14564237461) (lf 15235416144) (lf 14564237461) (lf 14564237461)) (node (lf 8892402629997261095088) (lf 87971265249306) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 87650737709102135901454371) (lf 1026932874152804428) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 139100905971885) (lf 8486529206778466173004) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690001999) (lf 855760901188861964) (lf 53332690001999) (lf 53332690001999)) (node (lf 1121531562716496056) (lf 8560262115688654241824) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1253521) (lf 3424565) (lf 891817185998585918) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 1080958476085461022) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490512069) (lf 1022421578413490188) (lf 13490512069) (lf 13490512069)) (node (lf 128108608413863) (lf 8191246159524894654478) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14027202705) (lf 3457387) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849681) (lf 1135019267826745388) (lf 132503030849681) (lf 132503030849681)) (node (lf 122609439695047) (lf 1022413883442593828) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980517101) (lf 122055723565076) (lf 16980517101) (lf 16980517101))) (node (node (lf 6241345557) (lf 1080958477495304236) (lf 6241345557) (lf 6241345557)) (node (lf 1515577) (lf 9150611980239078457396) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 7010402336126691033100) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023603) (lf 8191246166121964421146) (lf 2023603) (lf 2023603))) (node (node (lf 125905692598437) (lf 1035941172919189582) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819341497) (lf 8855446074954330406990) (lf 12819341497) (lf 12819341497)) (node (lf 140202833862871) (lf 5682263785514463297550) (lf 140202833862871) (lf 140202833862871)) (node (lf 140203773386943) (lf 8560118002699601379364) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 118758396592166) (lf 1597573)) (node (lf 1384489) (lf 1026943869403299936) (lf 1384489) (lf 1384489)) (node (lf 13356277955) (lf 1135043459901489238) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738600452128) (lf 6051225688587089690638) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 5167751181) (lf 3342661) (lf 936857580318883910) (lf 5167751181)) (node (lf 8707655931444491223180) (lf 963883575726948382) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893197963) (lf 9530466318) (lf 13893197963) (lf 13893197963)) (node (lf 136904835916005) (lf 5903651739295679725588) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 47830836387863) (lf 3408255) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550824099) (lf 9150395804158429397038) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192781) (lf 11811971120) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449731119) (lf 828744800982728726) (lf 7449731119) (lf 7449731119))) (node (node (lf 34636831121431) (lf 963869285229969460) (lf 34636831121431) (lf 34636831121431)) (node (lf 94905178124558541550665754) (lf 8855446063959214129210) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287348761) (lf 693631314603229196) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147479) (lf 7305739403486046912544) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 565253) (lf 3490077) (lf 122057602613296) (lf 565253)) (node (lf 12416524453) (lf 1144039658604183652) (lf 12416524453) (lf 12416524453)) (node (lf 56630687899719) (lf 8855473108646722584676) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859779) (lf 7305649321597894688782) (lf 1859779) (lf 1859779))) (node (node (lf 81605370723237347941498886) (lf 3342673) (lf 13959397456) (lf 81605370723237347941498886)) (node (lf 97318524477583) (lf 138553766739998) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724033677) (lf 1022431474689376278) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855486620552901755048) (lf 87970862596116) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3825410069) (lf 113258623778846) (lf 3825410069) (lf 3825410069)) (node (lf 101716973625493) (lf 9371873826633658515502) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353737) (lf 1022431477776384068) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510795824) (lf 114359276273686) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 86441664369572614550798350) (lf 1026922978682372154) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4094124085) (lf 8265105227498765598796) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 7010510422517748121612) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466164312) (lf 107762877497376) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 598033) (lf 3440941) (lf 8191210156016643063868) (lf 598033)) (node (lf 12550791339) (lf 1144046255204073479) (lf 12550791339) (lf 12550791339)) (node (lf 8486466157489704943750) (lf 1144052859924365424) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8707908163813707907236) (lf 7674692289463813898254) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 3288604689) (lf 3514795) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688745) (lf 8855247897879028072492) (lf 62125695688745) (lf 62125695688745)) (node (lf 100949364644900102929465358) (lf 1022413883174158368) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1859787) (lf 846758099980615700) (lf 1859787) (lf 1859787))) (node (node (lf 1269787) (lf 783720902222528556) (lf 1269787) (lf 1269787)) (node (lf 12819259559) (lf 8855274923874838855732) (lf 12819259559) (lf 12819259559)) (node (lf 14497120404) (lf 15235481688) (lf 14497120404) (lf 14497120404)) (node (lf 974965) (lf 7010555466210603302938) (lf 974965) (lf 974965))) (node (node (lf 11476983971) (lf 1080976069681348684) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705583) (lf 8855473095452583051340) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332689936415) (lf 107761535320076) (lf 53332689936415) (lf 53332689936415)) (node (lf 16980541676) (lf 8560289137286418513952) (lf 16980541676) (lf 16980541676)))) (node (node (node (lf 1646745) (lf 3227961) (lf 8191291221909447508030) (lf 1646745)) (node (lf 97318390292621) (lf 927837185984806942) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399365) (lf 1022435872064864268) (lf 14027399365) (lf 14027399365)) (node (lf 8781695141208057757862) (lf 114358739402766) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5570256915) (lf 3441009) (lf 5570256915) (lf 5570256915)) (node (lf 16174686381) (lf 1135024765384966188) (lf 16174686381) (lf 16174686381)) (node (lf 122609439662223) (lf 1022431475628900388) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906676941) (lf 7305604289999667413014) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214764557) (lf 1144008872278605868) (lf 2214764557) (lf 2214764557)) (node (lf 11511308765289616048152) (lf 1135039059573211188) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610110881991) (lf 6051198665889813790732) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121131109) (lf 118757591285786) (lf 8121131109) (lf 8121131109))) (node (node (lf 8412526037914533249156) (lf 1117005966346223694) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819308705) (lf 8855473096552094679118) (lf 12819308705) (lf 12819308705)) (node (lf 17114587343) (lf 7010429358823966933006) (lf 17114587343) (lf 17114587343)) (node (lf 140203706269886) (lf 103365099356196) (lf 140203706269886) (lf 140203706269886)))))) (node (node (node (node (node (lf 286727) (lf 3514795) (lf 122056797306916) (lf 286727)) (node (lf 56628003266595) (lf 1008923973335646294) (lf 56628003266595) (lf 56628003266595)) (node (lf 12416589985) (lf 1144052857642664014) (lf 12416589985) (lf 12416589985)) (node (lf 53332690051153) (lf 81373390077966) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 9597722763) (lf 3440955) (lf 12751437886) (lf 9597722763)) (node (lf 97318390243469) (lf 1080962874132037662) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638143177) (lf 1022401787338113038) (lf 15638143177) (lf 15638143177)) (node (lf 66527500755045) (lf 9530212366) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013723795) (lf 3252619) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 8486529189186280128556) (lf 1466419) (lf 1466419)) (node (lf 8781587041621250719886) (lf 1022413883576811558) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9298240007367613317292) (lf 7010483406417541988374) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 6241624097) (lf 1008901983103090734) (lf 6241624097) (lf 6241624097)) (node (lf 1515689) (lf 7600977394952135344186) (lf 1515689) (lf 1515689)) (node (lf 135804653068487) (lf 8191020978444014092300) (lf 135804653068487) (lf 135804653068487)) (node (lf 2040053) (lf 127553684439066) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1204363) (lf 3195157) (lf 8560118009296671146032) (lf 1204363)) (node (lf 3288670245) (lf 1117015861950873696) (lf 3288670245) (lf 3288670245)) (node (lf 97926681079912863791333380) (lf 1135032465456136288) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709622460577) (lf 8559982882616152113166) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 774698310208405636) (lf 3342663) (lf 8560262136579375169606) (lf 774698310208405636)) (node (lf 26941189349391) (lf 1008923970718318622) (lf 26941189349391) (lf 26941189349391)) (node (lf 51132727140421) (lf 1022420479438716948) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789404841) (lf 8191048004439824875540) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10256777031044749778950) (lf 98965106622469) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 33538930286613) (lf 7896044228741662457902) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085573325) (lf 124806918537272) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718439) (lf 8191201127926667378710) (lf 17114718439) (lf 17114718439))) (node (node (lf 17044242358287) (lf 1035926879268028468) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399648923) (lf 1135033562417643578) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691900407449987383320) (lf 7010483400919983849484) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16712130791) (lf 7674692299359418548256) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1105927) (lf 3244321) (lf 103366441533496) (lf 1105927)) (node (lf 8560118009301034123428) (lf 138553901228134) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98531217821732469624815622) (lf 1135043460841013348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280612) (lf 8560036925811680657422) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7600842263877932630150) (lf 3211609) (lf 14496268376) (lf 7600842263877932630150)) (node (lf 105015105904783) (lf 1117024657037197342) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707800064226900869260) (lf 1022405086678351898) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893003) (lf 90169885884436) (lf 893003) (lf 893003))) (node (node (lf 10268893333) (lf 123154362794014) (lf 10268893333) (lf 10268893333)) (node (lf 9002857885867424759956) (lf 1135030263077404718) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8855446076609906966672) (lf 124807858061382) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507191877809) (lf 122055857782806) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6509830169) (lf 1144016568994218042) (lf 6509830169) (lf 6509830169)) (node (lf 16980091067) (lf 1135024767532449868) (lf 16980091067) (lf 16980091067)) (node (lf 1818826) (lf 6936804511016068513804) (lf 1818826) (lf 1818826)) (node (lf 136905775456473) (lf 108862389141536) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1253511) (lf 3440943) (lf 936852082760745020) (lf 1253511)) (node (lf 1417261) (lf 1144050653854679160) (lf 1417261) (lf 1417261)) (node (lf 7047028807) (lf 1022401787203895308) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798918) (lf 7305766415188206534670) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11879456911) (lf 3539301) (lf 11879456911) (lf 11879456911)) (node (lf 11216124826914660876304) (lf 8855274919476792344620) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114912858300559) (lf 1022431475360464928) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194661) (lf 107762072190996) (lf 7584194661) (lf 7584194661))) (node (node (lf 102264984453258) (lf 963864887183458348) (lf 102264984453258) (lf 102264984453258)) (node (lf 16577257623) (lf 9150512901047276126260) (lf 16577257623) (lf 16577257623)) (node (lf 48934106587207) (lf 15235530846) (lf 48934106587207) (lf 48934106587207)) (node (lf 974899) (lf 8191183115727181119514) (lf 974899) (lf 974899))) (node (node (lf 88253503491431971867082756) (lf 138552156414028) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325179) (lf 9372026965513663807564) (lf 17114325179) (lf 17114325179)) (node (lf 69825364353055) (lf 114358605185036) (lf 69825364353055) (lf 69825364353055)) (node (lf 2089087) (lf 6936768495413189017636) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548875) (lf 3211529) (lf 8560081975002093977638) (lf 548875)) (node (lf 11342766243) (lf 1080981567373705302) (lf 11342766243) (lf 11342766243)) (node (lf 104466222547104) (lf 9371954913417183887446) (lf 104466222547104) (lf 104466222547104)) (node (lf 53332689952801) (lf 7010438366023221690382) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 10403045515) (lf 3350935) (lf 8191291225207982391364) (lf 10403045515)) (node (lf 130304007577741) (lf 1080966172666970142) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214667) (lf 1022431474152505358) (lf 5302214667) (lf 5302214667)) (node (lf 66528037642341) (lf 6789077440436839301140) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10182836929063844724740) (lf 3449251) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482931) (lf 9371972904725949218860) (lf 1482931) (lf 1482931)) (node (lf 1712209) (lf 1044959919260631078) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 720658409925640214) (lf 7584211023) (lf 7584211023))) (node (node (lf 6241624077) (lf 138550142418949) (lf 6241624077) (lf 6241624077)) (node (lf 12416622761) (lf 8855355991966666555450) (lf 12416622761) (lf 12416622761)) (node (lf 999917878962077846) (lf 7010438364923710062604) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 16980549813) (lf 7674584212968361459744) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1597587) (lf 3162391) (lf 103365904662576) (lf 1597587)) (node (lf 7046832169) (lf 1035953267547095140) (lf 7046832169) (lf 7046832169)) (node (lf 15369543875) (lf 1135033564967780448) (lf 15369543875) (lf 15369543875)) (node (lf 123709957996704) (lf 7010483402019495477262) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 918828891648401540) (lf 3440975) (lf 122059079008326) (lf 918828891648401540)) (node (lf 25841409253391) (lf 1026943867054456862) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132458639373) (lf 124804502618132) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789388457) (lf 6789122476433113088020) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 963853893275631750) (lf 131950455947269) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93091568025198314593337380) (lf 9150422825756193669166) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353743) (lf 1022424880169648188) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718383) (lf 8191210135125922136086) (lf 17114718383) (lf 17114718383))) (node (node (lf 52228882915343) (lf 138550545801268) (lf 52228882915343) (lf 52228882915343)) (node (lf 855787295844221098) (lf 1135043458022441018) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14564384921) (lf 8191075021639542636556) (lf 14564384921) (lf 14564384921)) (node (lf 17114783959) (lf 7674701306558673305632) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 581639) (lf 3227941) (lf 972878680756518968) (lf 581639)) (node (lf 3959808043) (lf 1117024657909678192) (lf 3959808043) (lf 3959808043)) (node (lf 127007486173379) (lf 1135039062928654438) (lf 127007486173379) (lf 127007486173379)) (node (lf 130307766132901) (lf 8560081961807954444302) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1140973581) (lf 3244383) (lf 15570108508) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 139654889193502) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695823) (lf 1022425977399590938) (lf 1695823) (lf 1695823)) (node (lf 1958125) (lf 792714904452071444) (lf 1958125) (lf 1958125))) (node (node (lf 10805780629) (lf 136348502523934) (lf 10805780629) (lf 10805780629)) (node (lf 12819308723) (lf 1135033561612337198) (lf 12819308723) (lf 12819308723)) (node (lf 5839151123) (lf 124808529150032) (lf 5839151123) (lf 5839151123)) (node (lf 132506789224625) (lf 7010483408616565243930) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15100813457) (lf 963882479503720524) (lf 15100813457) (lf 15100813457)) (node (lf 12685058221) (lf 9150593979034708475980) (lf 12685058221) (lf 12685058221)) (node (lf 14899822746) (lf 846753701934104588) (lf 14899822746) (lf 14899822746)) (node (lf 1121531563521933496) (lf 114359947362336) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1253509) (lf 3211569) (lf 12617220156) (lf 1253509)) (node (lf 33538393350157) (lf 963864884028997662) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973352521) (lf 1022413881831981068) (lf 5973352521) (lf 5973352521)) (node (lf 131407277777063) (lf 8560145012202737745934) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14026940557) (lf 3309929) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849705) (lf 8265060173910305767468) (lf 132503030849705) (lf 132503030849705)) (node (lf 131406606508239) (lf 1044959918857977888) (lf 131406606508239) (lf 131406606508239)) (node (lf 7315693613) (lf 118757188632596) (lf 7315693613) (lf 7315693613))) (node (node (lf 6241394715) (lf 1026915282100977708) (lf 6241394715) (lf 6241394715)) (node (lf 1107986675349635222) (lf 1135030263480057908) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 65426915254295) (lf 5903597691702104670220) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007267) (lf 103364428267546) (lf 2007267) (lf 2007267))) (node (node (lf 125905692565667) (lf 1008919575154917454) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325103) (lf 8855401038958056620110) (lf 12819325103) (lf 12819325103)) (node (lf 15101321423) (lf 122055186694156) (lf 15101321423) (lf 15101321423)) (node (lf 14093884496544365527102) (lf 96768029491236) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 103365233573926) (lf 1138821)) (node (lf 15503515811) (lf 1144031962022789206) (lf 15503515811) (lf 15503515811)) (node (lf 4765294659) (lf 9150666042126304673878) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 8191029986742780477454) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 13624369291) (lf 3227973) (lf 122058944790596) (lf 13624369291)) (node (lf 130304812884109) (lf 1008918473160097822) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980235) (lf 1044959917650018318) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642281) (lf 8191029990041315360788) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12147957909) (lf 3416479) (lf 12147957909) (lf 12147957909)) (node (lf 1532083) (lf 9372026947921477763116) (lf 1532083) (lf 1532083)) (node (lf 62128917192783) (lf 124806381666352) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927727) (lf 96767089967126) (lf 7449927727) (lf 7449927727))) (node (node (lf 34636831121435) (lf 1144009971924451374) (lf 34636831121435) (lf 34636831121435)) (node (lf 1531963) (lf 1135020368277913658) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 6125012663782550487052) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 7674638256163890004000) (lf 2023543) (lf 2023543)))) (node (node (node (lf 106501) (lf 3293463) (lf 114361021104176) (lf 106501)) (node (lf 12416524455) (lf 1117018059967332359) (lf 12416524455) (lf 12416524455)) (node (lf 8412634141899923931268) (lf 1135043460572577888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811043) (lf 8191075022739054264334) (lf 811043) (lf 811043))) (node (node (lf 43433863667727) (lf 3211601) (lf 8560262142076933308496) (lf 43433863667727)) (node (lf 91277957943849737030778894) (lf 1144037459110920222) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912724082829) (lf 1022405086409916438) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803241) (lf 7674566191972782178324) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3825410071) (lf 98964972404766) (lf 3825410071) (lf 3825410071)) (node (lf 103915996995733) (lf 7896125293534955274286) (lf 103915996995733) (lf 103915996995733)) (node (lf 132506252353741) (lf 1022439173821022268) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129454063665) (lf 8191246163922941165590) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 52231030431767) (lf 963872583899070522) (lf 52231030431767) (lf 52231030431767)) (node (lf 855786745484361882) (lf 9150512914241415659596) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711950553) (lf 8191093036038052151308) (lf 16711950553) (lf 16711950553)) (node (lf 2023639) (lf 7305793446681575456800) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1630343) (lf 3260711) (lf 127555697705016) (lf 1630343)) (node (lf 12550774955) (lf 138554572333168) (lf 12550774955) (lf 12550774955)) (node (lf 8486430125394151096454) (lf 1144052859253276774) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497435301) (lf 8560117990604973473806) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 2214731789) (lf 3440993) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959233624260750) (lf 7527082324569524437036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232238784527) (lf 15234973722) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958115) (lf 828743701471100948) (lf 1958115) (lf 1958115))) (node (node (lf 14563942553) (lf 16912539678) (lf 14563942553) (lf 14563942553)) (node (lf 12416508055) (lf 1135043457217134638) (lf 12416508055) (lf 12416508055)) (node (lf 16443449493) (lf 124809066020952) (lf 16443449493) (lf 16443449493)) (node (lf 1085498367919390896) (lf 90170288537626) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11208532131) (lf 1026932874287022156) (lf 11208532131) (lf 11208532131)) (node (lf 1135011022429913260) (lf 8855464088253328293964) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825498701911) (lf 8191210129628363997196) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121530463204868280) (lf 118757993938976) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1384593) (lf 3473717) (lf 8191246185913173721150) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 138550008184862) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027399367) (lf 1022424876948422668) (lf 14027399367) (lf 14027399367)) (node (lf 135805189808295) (lf 108861181181966) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 11879686313) (lf 8265069181109560524844) (lf 11879686313) (lf 11879686313)) (node (lf 113813078204559) (lf 1022418281489170468) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177933) (lf 127553281785876) (lf 16175177933) (lf 16175177933))) (node (node (lf 4093861901) (lf 1116987274514333740) (lf 4093861901) (lf 4093861901)) (node (lf 66524279119913) (lf 8855473082258443518004) (lf 66524279119913) (lf 66524279119913)) (node (lf 103367511432038939215151126) (lf 639588119074684940) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859763) (lf 8191291202118238208026) (lf 1859763) (lf 1859763))) (node (node (lf 125906229502117) (lf 1080977169192976462) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819341489) (lf 9150593980134220103758) (lf 12819341489) (lf 12819341489)) (node (lf 140202833862863) (lf 5903624714399380570126) (lf 140202833862863) (lf 140202833862863)) (node (lf 140204243271902) (lf 101166076067876) (lf 140204243271902) (lf 140204243271902))))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 11140825126) (lf 1138823)) (node (lf 2751782949) (lf 1035951068523839584) (lf 2751782949) (lf 2751782949)) (node (lf 13624729795) (lf 1144052858179534934) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738332016672) (lf 6125012664882062114830) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 81000834017446539126980612) (lf 3162439) (lf 8560226107782356140102) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 1008919572671741982) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663171) (lf 1022401787740766228) (lf 1663171) (lf 1663171)) (node (lf 128108608659657) (lf 6493947549655459119124) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 47830836371475) (lf 3441023) (lf 47830836371475) (lf 47830836371475)) (node (lf 12550824083) (lf 1135006073821233198) (lf 12550824083) (lf 12550824083)) (node (lf 101553310987325458780586000) (lf 15235153968) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194343) (lf 101165136543766) (lf 16175194343) (lf 16175194343))) (node (node (lf 52229017165847) (lf 963869285364187188) (lf 52229017165847) (lf 52229017165847)) (node (lf 94905178124558541550600218) (lf 9150593969139103825978) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882121) (lf 8191048000041778364428) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523800679) (lf 7674674284960909033504) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1155205) (lf 3408159) (lf 127555160834096) (lf 1155205)) (node (lf 15637749925) (lf 1144039658738401380) (lf 15637749925) (lf 15637749925)) (node (lf 56630151012419) (lf 1135033565236215908) (lf 56630151012419) (lf 56630151012419)) (node (lf 1859747) (lf 7674584203072756809742) (lf 1859747) (lf 1859747))) (node (node (lf 81605370723245044590043142) (lf 3342675) (lf 122059750096976) (lf 81605370723245044590043142)) (node (lf 131403519221927) (lf 1144039658134208542) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323533) (lf 1022435872735952918) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150634525732254580904) (lf 6936714443421567451156) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5972893717) (lf 113258757996574) (lf 5972893717) (lf 5972893717)) (node (lf 103915996881045) (lf 1135024765519183918) (lf 103915996881045) (lf 103915996881045)) (node (lf 132506252353681) (lf 124807723843652) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488242360368) (lf 118757322850326) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 86441664369572614550765582) (lf 1080966174210916410) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4094124077) (lf 8412679180088710447180) (lf 4094124077) (lf 4094124077)) (node (lf 136904298930377) (lf 6936768482219049484300) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543863466164280) (lf 7674737335355692335136) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 598041) (lf 3457325) (lf 8560145037491505184828) (lf 598041)) (node (lf 11745452171) (lf 1144046255808168048) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 1144052860461236344) (lf 1646665) (lf 1646665)) (node (lf 9003056068993060733092) (lf 846754801445732366) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5436088337) (lf 3375461) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688721) (lf 9150395803058917769260) (lf 62125695688721) (lf 62125695688721)) (node (lf 100949364644900102929432590) (lf 1022418281220735008) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1859755) (lf 103364025614356) (lf 1859755) (lf 1859755))) (node (node (lf 3959676955) (lf 810742499852582956) (lf 3959676955) (lf 3959676955)) (node (lf 12819259543) (lf 9150422829054728552500) (lf 12819259543) (lf 12819259543)) (node (lf 16376332436) (lf 124809468690524) (lf 16376332436) (lf 16376332436)) (node (lf 958547) (lf 792718202986954778) (lf 958547) (lf 958547))) (node (node (lf 8338730055520019054755) (lf 1080976069815566412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216705567) (lf 9150621000632472748108) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701855) (lf 891789698207891468) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104597409980) (lf 122056528871456) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 1646761) (lf 3277113) (lf 114361960628286) (lf 1646761)) (node (lf 103915460059301) (lf 1008901980485435422) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564270277) (lf 124803965747212) (lf 14564270277) (lf 14564270277)) (node (lf 9076843046387410583718) (lf 972855591012335630) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10134659219) (lf 3457393) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 8412724198492798189612) (lf 132503030833297) (lf 132503030833297)) (node (lf 131405532684431) (lf 124805576359972) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906676909) (lf 8191048005539336503318) (lf 15906676909) (lf 15906676909))) (node (node (lf 4093911061) (lf 810743599364210734) (lf 4093911061) (lf 4093911061)) (node (lf 1405189058262794264) (lf 9372026952319524274228) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 135804653084887) (lf 6936642381429482881036) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121131061) (lf 999883785980575770) (lf 8121131061) (lf 8121131061))) (node (node (lf 8412526040113556504708) (lf 138552290615374) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819243169) (lf 9150666037728258162766) (lf 12819243169) (lf 12819243169)) (node (lf 140202699579599) (lf 7305577264003856629774) (lf 140202699579599) (lf 140202699579599)) (node (lf 1148553160883421374) (lf 104464611000356) (lf 1148553160883421374) (lf 1148553160883421374)))))) (node (node (node (node (node (lf 548871) (lf 3547567) (lf 127554355527716) (lf 548871)) (node (lf 10846892702916925472774) (lf 1026938371710943318) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 855787295642878112) (lf 8855446079352376918102) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 53332690051105) (lf 5682272792713718054926) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 10403029131) (lf 3473723) (lf 122058542137406) (lf 10403029131)) (node (lf 130304007577765) (lf 1116991671687872542) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 1022405085873045518) (lf 1663051) (lf 1663051)) (node (lf 57731273498665) (lf 122055320911886) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 12013756563) (lf 3375481) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 8855464070661142249516) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125297806) (lf 1022425978204897318) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 7305631311597431685142) (lf 1957999) (lf 1957999))) (node (node (lf 4093812749) (lf 1035923580867362862) (lf 4093812749) (lf 4093812749)) (node (lf 1515673) (lf 7896125300132025040954) (lf 1515673) (lf 1515673)) (node (lf 122609976533143) (lf 81373255860236) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114357) (lf 6493992592248802672672) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1335435) (lf 3227925) (lf 101166881374256) (lf 1335435)) (node (lf 3825541157) (lf 138553498591328) (lf 3825541157) (lf 3825541157)) (node (lf 11953940559313576148996) (lf 9371972933313251541088) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123709958062288) (lf 84671925010446) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 918813498284261508) (lf 3457357) (lf 118760544075846) (lf 918813498284261508)) (node (lf 34637904994343) (lf 1080981565829988382) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388872717) (lf 1022421578950361108) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915977) (lf 84672327663636) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10268893331) (lf 113258757996549) (lf 10268893331) (lf 10268893331)) (node (lf 31339638464533) (lf 8264979110216524578862) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178595533) (lf 1022439173552586808) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040911055) (lf 103364159832086) (lf 16040911055) (lf 16040911055))) (node (node (lf 34636696870935) (lf 1080962875541815348) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916399583387) (lf 9150666026733141884986) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101272279) (lf 7305631306099873546252) (lf 15101272279) (lf 15101272279)) (node (lf 16712130775) (lf 846764697050382368) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 122887) (lf 3391779) (lf 104465953177656) (lf 122887)) (node (lf 1400875) (lf 138553901244518) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768226848774) (lf 9372063007504822370404) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678058756990325784612) (lf 91268994875406) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 927837190414786694) (lf 3227993) (lf 122060286967896) (lf 927837190414786694)) (node (lf 131404458746023) (lf 138554572144670) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062963875027697804) (lf 1022407285701640218) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 909387) (lf 7010510426915794632724) (lf 909387) (lf 909387))) (node (node (lf 10805780631) (lf 125353386082334) (lf 10805780631) (lf 10805780631)) (node (lf 9002839869819446395028) (lf 9371954891426951331886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8855446076609906933904) (lf 1022439174492110918) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057856721) (lf 127553416003606) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6509830161) (lf 927853682350473292) (lf 6509830161) (lf 6509830161)) (node (lf 103916399665325) (lf 9371909871923351961676) (lf 103916399665325) (lf 103916399665325)) (node (lf 1818778) (lf 101164465455116) (lf 1818778) (lf 1818778)) (node (lf 136905641238745) (lf 7969930276531855818784) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1384583) (lf 3457327) (lf 114361826410556) (lf 1384583)) (node (lf 26941055131685) (lf 139654889250942) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436416069) (lf 1022405085738827788) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798886) (lf 7674701296663068655630) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14026940559) (lf 3359079) (lf 14026940559) (lf 14026940559)) (node (lf 11879702701) (lf 1135009372221947948) (lf 11879702701) (lf 11879702701)) (node (lf 122609573945543) (lf 1022435873407041568) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584194637) (lf 891794096254402580) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214813717) (lf 963864887317676076) (lf 2214813717) (lf 2214813717)) (node (lf 855785096216887446) (lf 1135020367875260468) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 52232775721031) (lf 15571116136) (lf 52232775721031) (lf 52232775721031)) (node (lf 811059) (lf 101165404979226) (lf 811059) (lf 811059))) (node (node (lf 88255274378863047984037892) (lf 1144026464598868044) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564847) (lf 1135043459230400588) (lf 1564847) (lf 1564847)) (node (lf 12913153249393488019486) (lf 118756651761676) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 14093884496544902529118) (lf 7010555471708161441828) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 286739) (lf 3227913) (lf 96768163708966) (lf 286739)) (node (lf 11745435815) (lf 1117010364392734806) (lf 11745435815) (lf 11745435815)) (node (lf 104465954111648) (lf 9150611998930776129622) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332555800657) (lf 7305586271203111387150) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 11476787339) (lf 3547567) (lf 114362363281476) (lf 11476787339)) (node (lf 103915460010125) (lf 138550947823646) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893214411) (lf 1022435872199081998) (lf 13893214411) (lf 13893214411)) (node (lf 62129454227529) (lf 6936651393026784149524) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 99516071190675) (lf 3473785) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550840499) (lf 8855473077860397006892) (lf 12550840499) (lf 12550840499)) (node (lf 53331750412365) (lf 1022418282294476848) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584210991) (lf 8191075027137100775446) (lf 7584210991) (lf 7584210991))) (node (node (lf 10478164998020239933452) (lf 138550143131694) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 16711622837) (lf 1135019268766269498) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621101206) (lf 675616916093714444) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2007269) (lf 90170691190816) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1597603) (lf 3211543) (lf 104465416306736) (lf 1597603)) (node (lf 7046897705) (lf 1035953267681312868) (lf 7046897705) (lf 7046897705)) (node (lf 13758963909) (lf 9150666047623862812768) (lf 13758963909) (lf 13758963909)) (node (lf 123709555343520) (lf 7674566188674247294990) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1171471) (lf 3457359) (lf 127556637229126) (lf 1171471)) (node (lf 34637770711055) (lf 1080987063388209182) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947140) (lf 1044959918052671508) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835899593) (lf 6936696429023057936404) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1253401) (lf 139647037456389) (lf 1253401) (lf 1253401)) (node (lf 93091568025196665124454420) (lf 1135009372356165678) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132505178595473) (lf 1022425979681292348) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040714415) (lf 104463671476246) (lf 16040714415) (lf 16040714415))) (node (node (lf 52231030431771) (lf 1144013270325116980) (lf 52231030431771) (lf 52231030431771)) (node (lf 855787295844221082) (lf 9372062984415078187066) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709622509769) (lf 87970325725196) (lf 123709622509769) (lf 123709622509769)) (node (lf 2089207) (lf 855771896305139744) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1171591) (lf 3260709) (lf 118759604551736) (lf 1171591)) (node (lf 3959775267) (lf 1117024657037197319) (lf 3959775267) (lf 3959775267)) (node (lf 127008023044291) (lf 9372026979807314968678) (lf 127008023044291) (lf 127008023044291)) (node (lf 134705812644037) (lf 96766553096206) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 2214731791) (lf 3277151) (lf 127558247841886) (lf 2214731791)) (node (lf 8781442908838841073806) (lf 6862972516317008347180) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232238784587) (lf 1022431474957811738) (lf 52232238784587) (lf 52232238784587)) (node (lf 1941731) (lf 96766955749396) (lf 1941731) (lf 1941731))) (node (node (lf 12416393365) (lf 16911679493) (lf 12416393365) (lf 12416393365)) (node (lf 12416606359) (lf 9150666020136072118318) (lf 12416606359) (lf 12416606359)) (node (lf 1522263958621798418) (lf 999913473130086480) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 1085498367919587536) (lf 720660608948895770) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 123156108083344) (lf 1008918473160097799) (lf 123156108083344) (lf 123156108083344)) (node (lf 16980091061) (lf 1135030265090670668) (lf 16980091061) (lf 16980091061)) (node (lf 6510321741) (lf 8191201122429109239820) (lf 6510321741) (lf 6510321741)) (node (lf 1121531563521802424) (lf 972865486616985632) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1384581) (lf 3244337) (lf 122058407919676) (lf 1384581)) (node (lf 33538124849165) (lf 1008900880973791262) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047094345) (lf 1022418279878557708) (lf 7047094345) (lf 7047094345)) (node (lf 135805324288199) (lf 104463134605326) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11879587985) (lf 3359083) (lf 11879587985) (lf 11879587985)) (node (lf 11879702673) (lf 8412634126500250615852) (lf 11879702673) (lf 11879702673)) (node (lf 122609573945487) (lf 15235022880) (lf 122609573945487) (lf 122609573945487)) (node (lf 7315497005) (lf 999880487445692436) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111373) (lf 1035922481221517356) (lf 1812111373) (lf 1812111373)) (node (lf 1107989974287171734) (lf 8486529193584326639668) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 47834326425623) (lf 6124958620587021942796) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007219) (lf 8191210137324945391642) (lf 2007219) (lf 2007219))) (node (node (lf 125906229436579) (lf 1008919575289135182) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325179) (lf 1135024767666667598) (lf 17114325179) (lf 17114325179)) (node (lf 17114603743) (lf 127552744914956) (lf 17114603743) (lf 17114603743)) (node (lf 115457101795695841518534718) (lf 7010591500505180471332) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 104464745218086) (lf 1204357)) (node (lf 15503581351) (lf 1144031962157006934) (lf 15503581351) (lf 15503581351)) (node (lf 5033730115) (lf 1135039061854912598) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738600517712) (lf 82472901722126) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7453250302387237781643) (lf 3260741) (lf 127556503011396) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 1080976068271767582) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893198019) (lf 9530269710) (lf 13893198019) (lf 13893198019)) (node (lf 108807751456828358694338600) (lf 8559964871516177481748) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 810731505810817156) (lf 3359103) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466531) (lf 1135043457082916908) (lf 1466531) (lf 1466531)) (node (lf 53331750412305) (lf 1022439173015715888) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735119) (lf 7674674279463350894614) (lf 8523735119) (lf 8523735119))) (node (node (lf 52229017165851) (lf 837768495663366196) (lf 52229017165851) (lf 52229017165851)) (node (lf 34638710399003) (lf 1135024766324490298) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287348809) (lf 6936669403027247153164) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523817079) (lf 792721501521838112) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 172037) (lf 3326231) (lf 118759067680816) (lf 172037)) (node (lf 15637749927) (lf 138553767010404) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 9372063005305799114848) (lf 1630279) (lf 1630279)) (node (lf 1876195) (lf 87970459942926) (lf 1876195) (lf 1876195))) (node (node (lf 81604190059559036492267526) (lf 3244369) (lf 118761215164496) (lf 81604190059559036492267526)) (node (lf 97318524510351) (lf 1035953265466703902) (lf 97318524510351) (lf 97318524510351)) (node (lf 112713566560397) (lf 1022418280549646358) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063176) (lf 720657310414012436) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5972893719) (lf 102263641554974) (lf 5972893719) (lf 5972893719)) (node (lf 99517816152213) (lf 8265060175009817395246) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556881) (lf 1044959920871243838) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992464) (lf 936831192039817238) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 52231030431759) (lf 1008908580172857402) (lf 52231030431759) (lf 52231030431759)) (node (lf 1548349) (lf 1135020369485873228) (lf 1548349) (lf 1548349)) (node (lf 15101272217) (lf 8560027917512914272268) (lf 15101272217) (lf 15101272217)) (node (lf 2039929) (lf 7674728328156437577760) (lf 2039929) (lf 2039929)))) (node (node (node (lf 204817) (lf 3309863) (lf 7674701321951836094524) (lf 204817)) (node (lf 11611234443) (lf 1144046255204073477) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 1135043461646319728) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229124) (lf 101164599672846) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 3288473613) (lf 3473761) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 8264952087519248678956) (lf 1450033) (lf 1450033)) (node (lf 52232104501263) (lf 1022407286104293408) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958091) (lf 101165002326036) (lf 1958091) (lf 1958091))) (node (node (lf 14564139161) (lf 139646903238686) (lf 14564139161) (lf 14564139161)) (node (lf 16577405095) (lf 9372062977818008420398) (lf 16577405095) (lf 16577405095)) (node (lf 16443285653) (lf 1022439175700070488) (lf 16443285653) (lf 16443285653)) (node (lf 1085498367650955440) (lf 7010510430214329516058) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11476967587) (lf 1035940073407561804) (lf 11476967587) (lf 11476967587)) (node (lf 1564735) (lf 9150611993433217990732) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 104463000387596) (lf 53332690001951) (lf 53332690001951)) (node (lf 1040507) (lf 999887084515459104) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1646737) (lf 3178809) (lf 108864402407486) (lf 1646737)) (node (lf 97318390292645) (lf 1144008871808172062) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270279) (lf 1022425976460066828) (lf 14564270279) (lf 14564270279)) (node (lf 9076870068535266394310) (lf 936826793993306126) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1543675923) (lf 3375473) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833321) (lf 8412643133699505373228) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609439694991) (lf 1022420480512458788) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175177901) (lf 5903651740395191353366) (lf 16175177901) (lf 16175177901))) (node (node (lf 6241345549) (lf 138550008913964) (lf 6241345549) (lf 6241345549)) (node (lf 66524279119897) (lf 9150620987438333214772) (lf 66524279119897) (lf 66524279119897)) (node (lf 103367511432038939215052822) (lf 78074720927756) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135256306630834) (lf 114359544709146) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 6641602578041397330052) (lf 1080977169327194190) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819341473) (lf 1135030265224888398) (lf 12819341473) (lf 12819341473)) (node (lf 14967038159) (lf 6124985643284297842702) (lf 14967038159) (lf 14967038159)) (node (lf 140204243271870) (lf 7010609514903689986084) (lf 140204243271870) (lf 140204243271870))))) (node (node (node (node (lf 1204359) (lf 3260687) (lf 122056931524646) (lf 1204359)) (node (lf 3288670247) (lf 1035951068658057312) (lf 3288670247) (lf 3288670247)) (node (lf 1017924579749298371) (lf 8486529217773582450784) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 123710025179345) (lf 6936669404126758780942) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 95117487743115) (lf 3211591) (lf 114362497499206) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 1080977167783411742) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 1022405086275698708) (lf 1663115) (lf 1663115)) (node (lf 128108608659625) (lf 6936669407425293664276) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10256524826167014998022) (lf 3473791) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1482805) (lf 9371756733043346669614) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461298454544) (lf 1022420481854636088) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114734831) (lf 7010609507207108591638) (lf 17114734831) (lf 17114734831))) (node (node (lf 34636831121423) (lf 1008905281503756340) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178115550791936065562) (lf 1135030263882711098) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426882073) (lf 84671790792716) (lf 66526426882073) (lf 66526426882073)) (node (lf 8523800663) (lf 7969822190140798730272) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1220741) (lf 3490079) (lf 7010609525898806263864) (lf 1220741)) (node (lf 12416589993) (lf 1080990363332509798) (lf 12416589993) (lf 12416589993)) (node (lf 56630687883331) (lf 9371981942711529554020) (lf 56630687883331) (lf 56630687883331)) (node (lf 1876069) (lf 8560027918612425900046) (lf 1876069) (lf 1876069))) (node (node (lf 113811198697611) (lf 3424599) (lf 127557308317776) (lf 113811198697611)) (node (lf 105015240155279) (lf 1080990361923141662) (lf 105015240155279) (lf 105015240155279)) (node (lf 130305886822541) (lf 124804636835862) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150666052579047833768) (lf 7010501419716539875348) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3825475609) (lf 117656670355486) (lf 3825475609) (lf 3825475609)) (node (lf 134702322458773) (lf 9371909855430677545006) (lf 134702322458773) (lf 134702322458773)) (node (lf 8855446076609906966728) (lf 1044959921273897028) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312604388730732592) (lf 999881586957320214) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 86441664369572064459407374) (lf 1116994971229945914) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074925) (lf 8486466156383682871372) (lf 4094074925) (lf 4094074925)) (node (lf 136904298930329) (lf 7010555458514021908492) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872496543863466033208) (lf 7969885240535582031904) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 79791760605869320014184452) (lf 3506477) (lf 104466221613116) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 138555109081093) (lf 12550758563) (lf 12550758563)) (node (lf 4899528773) (lf 1022395190134030348) (lf 4899528773) (lf 4899528773)) (node (lf 9003074083391570215076) (lf 8191201123528620867598) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5436219409) (lf 3391845) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 1135006073687015468) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100949364644899552838074382) (lf 1022420480244023328) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1663147) (lf 855765299235373076) (lf 1663147) (lf 1663147))) (node (node (lf 10404224882845061103626) (lf 837764097616855084) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12013854871) (lf 1135009372758818868) (lf 12013854871) (lf 12013854871)) (node (lf 134154915709076) (lf 127558583386204) (lf 134154915709076) (lf 134154915709076)) (node (lf 958515) (lf 8191147086930162090010) (lf 958515) (lf 958515))) (node (node (lf 1351717) (lf 1117004866700378188) (lf 1351717) (lf 1351717)) (node (lf 69823216607263) (lf 1135033563625603148) (lf 69823216607263) (lf 69823216607263)) (node (lf 69825364418639) (lf 108861046964236) (lf 69825364418639) (lf 69825364418639)) (node (lf 16980541628) (lf 127554087092256) (lf 16980541628) (lf 16980541628)))) (node (node (node (lf 7379454317793767374980) (lf 3309881) (lf 8191327250706466537534) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 1080959575597105182) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012101) (lf 1022439170599796748) (lf 15638012101) (lf 15638012101)) (node (lf 9076870067985174806694) (lf 8191327224318187470862) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (node (lf 16174686377) (lf 9150593961442522431532) (lf 16174686377) (lf 16174686377)) (node (lf 131406606491791) (lf 1022439172210409508) (lf 131406606491791) (lf 131406606491791)) (node (lf 16980484301) (lf 84672461881366) (lf 16980484301) (lf 16980484301))) (node (node (lf 6241394709) (lf 810743599498428462) (lf 6241394709) (lf 6241394709)) (node (lf 11511308765289616048152) (lf 1135043457619787828) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610110881943) (lf 7010429357724455305228) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564533) (lf 10335518746) (lf 7852564533) (lf 7852564533))) (node (node (lf 8412526040113757855876) (lf 138552290631758) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12685090993) (lf 1135039061318041678) (lf 12685090993) (lf 12685090993)) (node (lf 1144037465621446862) (lf 666610816350584846) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3162371) (lf 107763145932836) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p32980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x223c44552258a1e42ea475c8ff11d5488e3d78b1b87d21fda3f6d20516ba1f5c3f387ed24360f6c58d52218bd617123f4c7d70fd21d941cc521f8da2171290ec3e5223b0f1488e46698c6619a290dc79d0e221f9a90cc0e50185485e36d85caa42b096c8d6521388821992908c76f063615642158030a41f096c1f183c521e1483637987dca417161c1b85205a40a2dfa904d0fb2359481e1f083b4a40b0f148f58b7e9dbf3b7c0be8faea3330c548cc52038a4e1412900c48f098147fe23f807ea23b1f7c3f0876f223947f6408805e90f7241443d51fb847a1afa8fcc0b51d0d23c64788915115521fe468887ea3ef169c2c74809901221628fac773075947ce38587e6a3e31c8c3aa51ef91e61b2a8f6c71f0fe947ae3c587dea3d31bdc8f3c499239147963d687f4a3c70ed48f0c31b063a46e68dc85cca3bf1b7c2e251dd84b61b828edc433098147663b7855ca3af1f5c3f651d580ee01ec0e74b1b8f3e2ddc58d8b6923a7114486a51d18e2e1fb246cc4930b89201640288d8a39f095487851bb842646ea8e6c78b0ab9472e3da8592a3931c8437044978936125c01851c78fae1e7438887e8a38b18e439384510f6219fa8e1c48f22bd470637988a8a37f18e431e821891530f1486c485f9152236c42f51bd8b6e01fa8dcc49f237146ee04a81612373127401851b784aa442e18a910aa36b12542488030a3670f2c3808298a363467448e51af8c7618f401851ad87c246ae18a83b4a3531e7c2ef87e6914f23fc45351a78dfe1f82259c6e90a22122404d84b2a34b436c47b48618dd2466c39c8861123223da8afc70322bd468e38591a18fae1fa28cfcfb31dc605ec6eb486b84b60b42403c80710d5467648688e8a337092416c82b0a1bb43743654669888219a28c4c7ef23120ac28ccc6d92215465e17d8298a32b17e42e251938dae17128c8c5d10b89463e5c087e78fae1f9a8c6c78b0fb5219e47f8866a3171f5c12683db056a1fbc8c4c86711fe247a8c3c7a9230b0e243e8518386fa017c43e881191ea20428c0c41b08a90af6029866d057a08621a5c041046207540fd434186821dbc1a540a5807a0a24052517f82021dda8bec30f075945ee3da812ca2f30c341b55177807e0c3418c8116a1ab1ecc86a517588ea13a42a151738afa1dda8b8c03f029e01fa8b7c1d503f145b63c98344a2d7015420e848f08a545a6271861f0a813ed67da846108be3eda7dacfbd08ce3ed28b3c6fb0dea1aea279c4f3083a114a8b2c1db04c545868b0916308b2115c273841b0981458e23984750981458627990d2a2bf0954370515d8e4e456e24786e0a2b303fc08b515784560de21d5c165075645562e186e0a2a703fc0a78116a2a344ec053914f84a21c0c8a6c4930dc116162c28776a29711d42738546a293015423c807ea28f3f7c39a8fcca28b0a3c89d514381fe0cec08b5141a276029c89fc703053144f61d18164a27700f4052484b9226212a44ec9111139220e3d191388a6314c403f41bf874206fc41ec883122a20f289cc72d07d61fda89bc3d9016a06ea89ac6f90f121f72899c391072601fa898c48300fd22163b4839912062434442512f8b6a18aa896c5ed22092afe3eb83dd122e43a43f7480390062afa895c72f0a1544a624e8454a24f2464440420d862e0e1410683688a8b234c30b453f8a7e01dc2a25125862a0ed4891c6df0b99448612a83c3076130463778c10a23f1f5c1ed8719049a1fb4874839ca1e718c43bf86ed21e5447636983aca2371c043c5911987a21f7288bc30f0691445631b8656a2271b4c3f151119062241440e510f8f6a1dda48bc7d707ba05741de824b0739200e48b8c4b10064424626510d862a1dda469d0db11a5442e1f083aca2131e043ef51078e021f72882c4990b89440e2fb90e0a20307d487fc6370866197a87ec3b321f71b7c2e550f98926172a878c3150759200e627880307ba43c287bc7850f9d200e627880321e343c45d1480390063132874c91b17f7245444148038fae43a4441880312362fea608c09b04e92fee2ee87d70fd61fb43cf871718222fec7b4c49921ad30ee1838398922f313448b877d16ea0f3c62689170ef630ec37c87790fc5245e6278f69174643c448b83d707be2d2c87ac315161f096c1d649179ed22e8c8788c4d147e245c5ba830f0f1a43d436986ff0e020ecc5ed8b0f02c602ac2e7809b1bd543d687887e31899245e62785dd0f2e1f5c3f58921100a20fc48b8809120e3da45d190f1189a43d43df837307c20c541d783ad02b61b4c0e181b90fc604643b5836aa1eb245c40488dd0b2a1e2c3f185590dc61be4380842118762c3c31890f383c61922878c3c518993da66268c4f0f2e17743eb83dd0fd6246c40188831ed243a60ae83b7073a0e6c1258307161e0f4c5ba4f69989e17743cb87d707ba1fac48d8803110631348748f6902b60e741cd824b060e2c3c5ba90ef8e0243b63c687e29ed3313c2ee87970fae0f743f5891b1006220c0ae8f69073a09341f38b4aa1d7143c30b50e9989a43a41dd8b74a1d31e343f18701077a2c3a873c47f0d7d439640d89111165438e18a83aea1c312642e650df9236437648a88f0a1b7246448b50d98f161f8a86bc5f70b89435631c8729042e19fa869c41d08b543463d787fc8d73174c244844109b11ade35b807d0d71) (ReplayFast.packedGroup 6 0x202e406805e9003202c02f40139002004a949c9230fdd47463eb91d087331f641cc43a18fb20e821cdc7d907350e7e3ec839e8fdf1f5c3f746458c621912323c6310c8d19263188648a2530154894527f809e49fa937c6f724dd48660279218a49318e492452578dea495a925c6f524952b761288adca52317ec882517b80a245ea15ec2330579029607580a4a30301548c051b384aa46ca8d4c717235113ce02a84f2a2df08c48b75153807e454a8acc03f22b14a3e04391448433014c10c445780aa115a22dc05508b5115602a845488a70154229445980aa1162869c05521a507e602081f8815700f405540a7807a029a0eec63d03b9107e31d841e822f00fc08b40c5809e0312064c04f019119fe31c867e825b014409640c7809e031a060c04f0181030e02780c2815300f405440ad807a02b232cc6370cb1197631b865c8cfb18e433e467b8c7219ea33cc6390cf119de31c867683ef01040fb41ff808207fa0fdc04103f507f602081fc886b010c21a465b8c6e196a32fc6370cbd4a060279280a4c3010493046578de2195a474c6f711d146fe02991bea51b09b41348db8a5170f7c2f19274a51302d42208e748fff1ffc009451f81be118428f52878182023c04886e0a50b115c31d8776a5071c44333528181ce139493fc091018549f612d83ed05a149ee0278053059d2fbe5f785df0bca2aa25f7caa10bc62fba93cc6ed03c609c293bc0550b1949d638a879d0fdd49ce31e86dd03f60a6a938c4890a1e136a86fc78521bd49be17e888ea02f39bc1549016a4db1e9c3c285ab0f9d1f563d3858e8fa71f4c3b587d4a4d7059c0bd8d9aa4d3052c0a487cea4cf1e143bb5265a45e00ac081821906e10e2e3d4922f06e20da44798129071601fa931d26302fe060c6c252639dde05ec6f4526180ce00840fd507b9cd641ec2699074a4af1c8429387548f971e142dc87ca911f1c8429787549117222c4479256a4bf436c46e488185f60a82404c80911013f9631c8fe4a4bb0bec12a829a90bb23fc42e525b9ff63b741939044a49700f40218535099548fe39087509877093461d4fe58d421e949244fe184f21b8271cc8af11cb080416b82b091c71c842968754915f1a8443ac71d0ea1216e47f88ae80c349343508a450d02010c32b8a3700c21c8c474897705e2220c533924b247e1c443ce87d70dda18c43bf864511ba23844718919121a23fc44088e710b621d41f3866704020b34123825b13820c1c1dc8fe480c3239491f83890f52263c0378061249a1a8400c821924b61a040218657146e18c43bf8e3906d21dbc18283150f9e27043ec824d1fc225dc37683b90c8a237447088e31232243447f888110b621d47f2c39f04ea05bc1974fe180da01ac01e804124b938e64c7806b007a0054030804107fa0f841fb89c1054203044bb83b91fc23f941548e38a4b7010c32b8a3700da01ac01e80410f520e2492d83690ede0c343e789ab03c625dc92ec2fb05361b643aa8625039d496e01f803d00820ff41fb82a1068225dc0f189aaa4af248c8e348e591ca0bc41f38389081d0cb619688e311fe21d2925c1e3247d23a601e804105d2094414d48e5931e495c91f80430cae28dc3bf924d0d42291434086310712496c4748411081e25dc1db83d707d20f84376824914ce270432287d7060e492c472525b8efe18c416b82fb12ee1bb4124864511c2243442d8271076e0ee420583e113814966470890d10b5495e4c79257247f26ac3c3923ea4af49343508a450086195c51b81e312ee0bec474c041007a0a6c12a8715002e00541c4840f12a205941f48a670f3a23a42e885e521c227f292ac6d90ea948fe01f8041061a48fa929c21d1a1949461c483e106d1493e38f87f6a49b1e14921524ba44e0e62924c71d0cf1491e01f80430ac1491639182f10ea1490e1c487a90f99195e31b865691d300f402082a1076e0f344d5829b0fae091c12a89c107b61fbc183891b17f60e62456c8e9121a22b232bc7830d52195a920c8ff11c548fe1c48346a47b1c44332480f920a203c02f451f8a3e28f651e805ea1af017c86b81e485730ae410c523b918620b6488882ca40b054c902523989a648de2b589ea904b244c412523590e22344410523381ee0482918c53d00fd48be028805306e1240e3bf8769921a240c3b4481b9222206a916c3890f9d205e4898816a4570554902c0ef00fd47d6028805306d9463e078807ea1bf16ec3e74a199432286c03f50d7909620325c0c5a51023017c40888c8947b28f44074b6988da050430a85a50a42231e4638a3d920a22da426c905109928ee51d8a3d00fd2d96073807e96c7055c03f4b5d86020bfc03f4add85d22a1e39182d08aeb04d40a1857491e70dc41b48103029204b2477c41b0ab122fe3d587250fed1fb68fa87f68d97243445f46c78d8e48145ae46c796fe1bfc3808b6315ba1b2c363848916ca435c5b4921f0ba217ec5c08a870f3e2afa365c6d123222dfc3798b790df22dcc37f8b630fda2d94288870d0dc618c43808add04961f6436588ef123223dc39b868316ee1a0447988ff123e1b3c36688f1086e19dc3ca87ab231d1fb65bf870115ba092c37c8b730c621bcc5bc87d90dc6487c2e885fb17021c2c36590df0fd9435e36890d691e31c3428886cb11e21362458c8db116148a6079807ea44f)) (q (ReplayFast.packedGroup 6 0x4f2e39387b30cf14f269198560a78f0c343bb53c583b207ea9e1c337022d0cfe11e802b22fe0cfc9e0c65103f54efe32986c0a77b160c096434f86b20d3c3bb53bb86be1dda9dcc7b50b1d4ede40f88cea76b021c0534849902621229d9c4330f1e15829d8c319006102ee04080baa72f4e5c40e5127810a038406147e9a1b6449c3f453af8eea1dc41b647678fb21d9c4658887123e1fa23b3c7630ece4eb68d090e907314eae04480ed014d4ea611c81faa74f125c9bc53a58f520da28ffc04323fd4e8e8fe805f106621c4091801108853af67648ebd04d635f29d0c8bb0f794e7e3c9855ea73b03440678f94a737020c05c539981ba034c71453979062047a760c037007600e476053958f6619fa9c9c46d1aa148ce2399232a72322ec48e538f850a07e29c6c3d9049a44dc41e839ca717475c9c4c8d30c354e1e18a910ea70b1dbc1d953838f52499a932d26505a14e0607480aca6ff038c063537d8e4e085433f537b904a20ba9bcc7270dc14dde07080aca6eb1c643f75373834a38b29b8c22923f943f618a90fca6df1b643fb536da476048a9b4d1fd26d14dae3cb87eaa6d323242d153678f524c8a9b2c21706e14d8e081812ca6c309241594b8d9726143c5c6535f8f261dda9aec7012231462638c9188a6b70f14369910aa6b31c9c3d884510ced4d5e24286c08eff078c3bf8644a6ab0f7c3f5535387024d46186916ca69f1d943f7534d87c20e041e0840aa6671ea4999534b87864bf29a4c7af22714d1e3cc8768a68b03bc0e753438f1a0f3c3ee5341862e086299fc38924d94cf6186838306854cee128829ca673094416853378f221dda99ac2510dc14cce3c2922ca6630e943bb532f892e1b8295cc79125714cb63d88776a5eb1c9c97a532b8f461fe2994c08500614c9e3d2867e96971c645a5531f87c64c7a992c7a726471e1c1c787cea14f07d432c471b8e36429a990c6810cf144063c79100a63f096c97942b3816a1c6c159531d816a1c6c938531b8dbe0a7298ccb7b07762ea298bc07500f2073a98acb7b077e2c4a989c78f08e610d2988c55d0ab61e3c21a530f88561562986c0730a914c2e0ae839aa6130c3c1a2429185221b82983c1f5260b1bf432f530387ca4be2980c24b07394bfe39786e0a3df43e40b191eea5fb09541d652fb811e032297cc25525e54bde044913a90771494316418f9076063a97ac4510a014bce1e0917ca5e31714368918c961f0f8c58752efa1d21faa976c5990c314bae24986fb08664ad430f84c0a5d316543dd52e783b207da972c41b08a54a9695a92a5086612142e081510ac14b8e39287ab08ee121433b52e18e4a1eac33f8677046e1b0296fc1911e5d4b7621a8558884b20e421252db820645ea96cc4231136017a96bd19b0a094b562178558a5a73f547e2856b1e214b4612d82d4a59f0dcc1a152cd811a0302965c7850b721f3a964c50d09b14b1e0e69132a58b090c35d52c3829e045a960c30707354afe04680c8a54b1bec95252bda2fe045a95dcfdf1faa1ee47d042e3901a214417152b983ea0d0a91ed23d219d4ade117822112294ad62198558a567048c4168800a563149424791db8df6476a957c08d01854ab60818164a55714942478500a5531e8c3fa42ef85de0bac03f47fb87d61cb43fd43a1860e0e82953c6fb0f1e4a9621991148d73143c35c52a38df24632950c0e7018d4a7e37f87dca53b1cac8f2529b8dfe1f6a94cc0f1039d4a5e2bd85c0a52b1cac2fa87f4a51738dc0cd8e16a50f08e40ff52838f021f3293ac2410d7549ce17c82f500fd49ae406885105c94996071807ea4bb16643dd5251849a0e82902c0e5018d429e12488ca816302c490245038dae140a80dd01b0cc6429a91ed0530f72431a919c41b08ad484e34287baa423046c08e92058ffe20028f7c31d2421147e026851e91e3122447851898fae46220dfc7d9037d466e0279286a31718dc939516986324992479d22f11e5218616c8860a2a300f48a85141807a45025b4c0dd16d145863d09212a2871c648c54c3b80aa458235cc7130d7124663eb928a922b18cc94149138fae49d2488c17f24d524363ec8c3a9217012491949058c6648f2440c6f7110123fe37b925c8573014c15c48fd847e481247ac31524a123b6387919a91cf12048b448e1829e450a46fc08722790e763ec839c8c8718c432146658c6619920f3c03903cd07a601c81e883cb00e40f2442580761092211c03b0845109e01d8426813b00d404e41238092048a090c049024104960248124823f012408f410d806e043205bc047016d02ee02380ba8173011c05c40bd808e02f2104c04b0411082e025820a840f012c1034429807610a2222c04d0889110e0268442888f013422347eb8fae1faa333c6330ccd074e48a81d291b7245446f48d19232239a44bc8f5112d215647a8854909f23d4427481f91ea207a45cc8f51171228647a88a0912b241444a4853920a214a418c9051061209e4828826907f236c41f483b91b620ea465c8ff23dd22f647f88fc917724344854873921a21ca446c90d11c1153e446854e9137223444d48a5911a232a449c88d117521c644688a490af2344476485191a221c2423c8d110ad20e64898892902b244c41c47ff92221ffa409c91110a1153e45e854e83a7211c0e9405f902a017a406c81300bd) (ReplayFast.packedGroup 6 0x1692a7cd15900ca52caa57c145295d52f631b863d297930863428689184153de3208ce0a9eb04cc09054f3809a012465c54f1814e53be0128116a9db52cc90b54eb8ee218e431d85910b1e139c22a4d5b9ace356c3dc8d2aa9d3121435e54e7a9ce18543098d54a9cf35343088d4aa9cb18dc31e823d03f5538e11e829aa9c313bc89354df85fa1d52a6ec06b00ea03b4079918a90af215c40654db8c7218ec2bd8456a9b311ec21a51f58ee21dd48fa54b3807e52caa6bcd01195e0c9c69454d580be226c21454d388f603b425d8548a9a312ec2ac54cf92362fec1cd54cd8c6e18e403480670d75222e1ed888b1219334e6af8ced02da05fca5b8cd3195e01948ac54cba99631f40bd8caca99705fc0c18c60a99353246748c7d02f605a4656949719a15326a648c6702da05fc632949718c153260c1817703123314a4b8c9ea96f357c0b694b6908b203c42254c786960b32a62c0ed0a81530e10c836ca9831acc3a754bf8bbe2a725f5c5e517d552f611d81faa977337466b8327193d33066a38d570ad63302a5cc2e90ea1147e269851ea96f334c6af817f030632bc64094b381fe52b604391aea95318dc31c93bb80f601e435d528589061d340798546a14f1c2c3cb91a0946b1e44853435f80920d7c70b4811902216824d4c80d10fe455a4d1c6cd0da60b4233ac3270b13045c702435f8096391c64c804d1cea0d7c33a93bb009a39d40258e4706be19cc7448675295232643b7878f06aa0d2c72b8e4113523a049e885551ce252b4702435fa952012c723804d1cea014464c836506be0d5472b89a30b0616249368e810f1e0d2c9428e4113523a224d1ce570096391c0268e75246639c451a87850f1e0d2c72092851d1226a43208e8113461554a585285846e52ca51ac04d1cea48cc72b804b1c8e4a1403e847708f24b2c7408a3506965294a5ac6fd222928d67448e711c82197451a54b388f21af24d4c78f0f0a28d43dc8e711352155ca58c3271c0952be07e8116a9531e4c0258e47193252a251ac7b90c8228d244bc897119152b61938641134552ae24c85068b1316243bb4845908a0722a54c3652775529e8bd93baa94b07540fb529b8f164a6aa51c0eb2275528618a949f8f660daaa4ec1fb069608f433c43ad8636097c1d6549b8cbe08f488a4b338a36145459951efa3de43e2a4cc703053d47be00d830f0ede47bc2158561292f05448ac49098ef62422a4ac0f101e61032a49c0e9098d524607192cc94fb1d2c3a286e094f729ec2f285d914f929ee53d85dd1671523e3c2946ea91b1d5c20287d2a91744cc03f86b50fa5506ea0d8906a6bf0c3c9af53258b564c92a44c43322e61562876c3c921d9521e3d4836aa90b1e2c906475996ba1d5e3ac86cd0ead520e37a85350e9d45863199160a90344ec263547f828e04b2a3ec6650f7610dc2ca858aa8f717e43fe5479a35e4432a3bc72b21a151d62f79473a1a217bc8c9532b87ca4caaa38c4510f62162aa37c7a9221951b624484d8a8d71a343dd54698f0a4e1a9adc3c526b64362a33c3c52215457631c915ca8cb0fa445f54638d42490aa30c7852535517e48e88bb0f7543fe3c790fea8bb09541e1910aa8b71e440fa9459879a0d0aa2bc5eb0b8d515610c8368a8a71e4c9c354518bd62362436c81710d9236e46d87baa89f1ef447dc8bb11f55136379918ca8971a6438e874ea893056c2e547f58bde1fd2a23c23d03fd511623f8434a88711048d485df123e216c26c54418e562c6aa1fc7af278d50f638586e70a361cdaa1dc24b073150e637f93428caf10cc32b54378f661ddaa09c70b0f2e1a34a0991a0a86b0a6414f82f9014d50ce2929200a2031c0c8805431892650be24e8434a59f247c48e9241117619143de81df259d5086a10891ea85b17ac2c552eb8f1e4bac46c542b83ea1bf414c53a1a7422472a14c68d0c8a236c3de49098d1a190a46dc8db1211509e37d84c10992445407686b10d5e01faa12c2a1053a07ac12b8030a8471a0c3215421917a1ce2a0fc63724cd50763d4838322f1506e86d87e6a83346943f3541789261302a0ac6632199429e37e90a6a827469439b4803900630a2a08c6b500c201faa07c5470d4211623e3c1050f8e1f143bb540d864e0792a05c45708a645ac9bc5409820a1dda99ac08501c244ec05391270182123c3979334a80f051408b879322f645dc3bb54058e520b32a01c165263e03029dec14b27794c9e07b810c89971aec99386c08987132c36884c28413198c10454018dfa19629ffc64b097210d29fec6d30dbe131a9fdc02b004e05923a3c7470e821b829fcc8171072027421482650c7e07fa9fbc7c9090a1af49ee865ea79f11fc37a93cea7bb1f249ee91678de21af28adc4790ce6459c8ad845490e321c441b4509882a108a281c5030a11214639287fc85c3203442882e0a7eb01e42e053f381e61522864c0730b81406e80d90c8a7e303b42a353ef823e003c10353ed8f5e1fe29f5c47908b14fa63b5855ca7cf1b3436b84c6a66b1c0c99a53e5913620aa9f1c1550b81304e3418c12a7c31cd486753df9026081a9eec7c90d7d4f6e18693a4a7b31ecc39482170cf14f5e36886df05314f5625a84bd0dc10dbe1138039009204d48fe436786de1dcc1b353d38b821e143d28776a7a315443bb53cf8c9610d29e6c1070eed))) (q (q (ReplayFast.packedGroup 6 0x1422a06c137264d08261118208a7bb089ca06531d890a4f7241dc5ed107518d62ed931c83a718d40e95575847a55d2b05c4ef254157d623c95f4abdb08f4af653ff89064ffa274c47909d14f0611e93c0a73f044c9cf5553828a554a9dfc23d277d54c623f9530a9bb1b3ca6e49098dca24225eec6cf17b94f6e1c193daa2c31c4c8b0544b8de2512a9bec7b326f902ee06680baa71f08e49c7539d81a64e729ccc0df27314ade3ce92b6abf31e3c95a49158f3a2452485c131121524163ce8904857308cc15c48f58f5223d2470c03f11c1549e07095f8a60f0214a93435f808e0d7a686c0e11a1921463d588508f231e4498352e588e64b928c0c473230145be020916eaba70c4cae9560985d24ceab03c7af0fed516e186838128b51aa635487832485482e86a821724152d8e11f8b62ac0b08e40fb4897826e10542b58427112e168ab01c46d01be2002b00c0ed015957fe3c7865cabfb11d42738458aaeb11fcaba55fb8aae1ddaafcc085224e1cbc0605597a55e1cbc96653a38f720df2001d3a300060004acb55f7809204dc40741e7844619040e881e6abeb19cc22a55f381ce13bc95755f18da2141aaf7c72f0a0957b632981faabd708bc0a1880eabd31bdc3a94007800e108aaf3c0eb2b55579607292ccabc7439428e55e18e9a4fcc87f86c0a81f139c2bd940f0b81577e414810ca5c34b8435b550b8326542aaeec6cd0db20a62aedc7a70b2544c61209130abb3025404986e0abaf1e3cace55d581e21522274c66b09d21152ac4c0ed2b11574e1888030aba31bd43705313a7d215742ad93130b21573e0b08030a31f051c8c75573aae6108aae6c2b72b9703948cd44af891212baa2cc30d28b1572623a8454ab8f156c2ac879322b14e5ea9580f9272d432640d882d0172002408f42d380ee4322165c2d30db20b2aae2c25105ce268c14e55c3a0de062c77947ed9246475a1f5c72d07d6096c16884030fd957061ef80b51bf556fe04392170111568ead184c0ab7b0fa492755b78f6a1642ad2c31507c256920ddd5b70375508e37294228c3b47cc469861cab77038c95755b9828e4d8c2e555b7907e2482adac38122f156ce014802d2b6305942e555a98a2a56a2ad7c76f06d556b607495ab810e44eaad4c0b51cf5569e37a82410e9a47fc26055a587120daa73fce7f2166134c85155a38e0644ec26155a18e3a19da2c2c58525c9567e8bd87768b0f161c096559d8de2196242bc76b0abd1a5e42b8696ab371adc87fc6fb21fd566613f86e08bcf18142f355979066048aacad3d5014d564e01d846723f9564620a845f0845563e23b807e98433084401558d88ea13ac22944fb89f6449aac5c4a10a39562625d80a6ab0f1ee42d155858c42171aac1c53908695606193951a85431214abc4297852e1b4c150557f824655f64388444aaf70c7c086557982aa4a72a1bc02b04320c64a1b55778cda086439186beaaeb194c35e5573912e1682ab8c47509ce114aab7c47908ad55b63c781faaad707dca5a81faaad303a4053556781d244ea99bc30d266d4ede25d85408bd3034c26a860501724edc2f445fd8f5a17f43fe5565848601faab1c135045e047c1be956190fe20d2aafc0812abb033405c555b8d521bc43a85409a81204b21aec35d06c61ddaaacc47708a5555e2528422aaab021407080a6aaa703f4096434d86a60d343bb555191b24ed2aa7c23d2291553628e88b71166225440d8423001a02e21a7c555069d552e2e29549812a05924abc95912ae01faaa3c0872281551600b801f00fd550e00a801d00fd5506a049520aa7f1204273857b08a554f608b878522fd54ee026841525b154e612186bcaa6f0ce496155358672454a044c08901161b82a99c57f2a5154c63298434aa5f0abc05b54a584625292a96c4d3017154ae0d2939aa9bf1bdca6f552982964d8aa93c0e122754a7601e80e900fd139627284f10dc143be22f84150886108c41c889e8ffb1cac3fe44f58bfa4a721e9c3d321dd0b0627a84fd0dc10ade15b82c10dc15496135809caa4701e403d86730d7d4efe23f93beaa43052c2bf812caa3f2034423c87f06f1082e423820aa6e300e409b804908e24dc2a8ec4f724fd546e1138378aa33086401380c083d308740e881e8aa2f13ec95755158b561e142af4003914247f40018442908b036c42255138a8e150437a84c8a26303cc89855118576086401380c4aa17020c05b54ad8dba18dc31e8bdd014e01d407581fb0531494e2b58cc29ac735643058d629a3f02348d74ca3aa0e52b25eec6dd17b932866508cf51a3e0cac6514c8d819e32325eec29f27520a725b9c13101ee047a5b8c68317b92dbe31b863916de2dcc3448b709a7f542c69f84671aa133c667892531a01543e070808501814466380876d2231304e36e87750c6e18f43b6829d053252cc609550da3fa1ee4a8653a98c6e18f49d454ff81be03446464c13868a07ea607c6370c7230546098c0e96ef53fc5bb4ca1aa1e32941918ca0aa1f0c941938cf6aa1b21f41bd4cf18452088c678550b88de11ac69d50d783a2435aa84c0d501ba31e2a83c01d00c6029aa82c33b2979343604280c49a0b341468c821f1a19341611682231a09536e23b94daaa0720cc09055018e6a3452a09c6e5282548ee090923b0b4153fe3418b78a9fb03348fe54fb9192) (ReplayFast.packedGroup 6 0x43ae2ec90eaae3711442c957198e2e177c3f748898da21b5c3a8418f831e2222b8bc3bb16390a1e13b82870dc15c5624f80a6ae270944b2d86f70e4647c4922829924f608f491857118a6a1d5ab87c71d0cf5112635187b10e3a112433b570d9d62061476c536185b24d82b85c68912095c2605a85e51cd55c1e1df970584920b641394809849a0ef404d82d907322024b18532d8c724cb2b81d2bf1d095c0638e87b10d3219dab7fc5fb21c15bf637b8750adcb1c74b7256fb84a657b2b7cc23f22e15bde0398302adeb01d4b1f560382a6073a3ffc7ff2c055b9637896e4ade7120c2a0566f8bf259ba46dc68d11b624228bec3c922fa1b4c8764f038fb2092c2448f02ade31e5c8f952798c721adc6b352598dca0b643bf925924f155a60439568a99f1c5c0ae83dd0bca533c3f756ef87ba50ea8f8c2f123e14eb61ed8719049a4eb2b76c3dd122e178c97756ebabb205928d0c15d07ba533c8d043218c8a0c843de56e9a2de0d9ab73c30d07020da2b72c6990ea15b8e17882caadc31bf41a556df8f665682b6ec6d905395b6e37b829aadb312742e656d785ce0a6ab0ed61b2c3a1712b6ac7170bca1f9ab69c6f705395b46342877ead9f0f6cb5756cd9eba0eb410c567f80f20e14b3f56cb860e09341cf4c1f8d1a307a4d4c22b135146562499194ad9309441739404ac6f1b94465563383ee58ccb1b551184665442b63c0e301855b1607796c384660c0aadec7af2b792fde5e78bf70a2230c2b60c5f90ff54ec618b93b0a3cb465436b91e4ad7f41ac83887b920895af63c48658ad7702acb15808b8116172ab5cd60122261d52894c59308ee44a2b5bc5f90b990d26020803f06915ad638b84890ecd5ace2fd87fca8f71eb4a3d56b18e42149c3a956af8e324682a5fc23104312fae5f585e3297d2fae5f58aa4ad5b1c8c8a751dd8e46477204ec081019a0272b0ac7232c295aae39691dcad53058c0b091aead4f576499e56a58f5a17e43fc56a39faa3a040cc8f3cad433f64778817b1bd55a7e0ae938ca3cb17e48f2569da0de398c0d98f26ad370e9c370514d8dea149c8a64faf9cd23cac0cc8faead331c9433b56978086010432f569581c6466ab49c251267258e48939692a37746ecb1c569383aa0a6ab48c5352d1f1bd4b46c493098d5a2e0958108ad131ecc1b456878d324f629a3c633268d5a163d9956ead07022405556818db61dda8dcc31123711f562d887d4ac3f009c18b961f0426075c36b84992c7159fe096836aacfb1e0cb16547982c251e2b3dc7a50ced59e634093d8acef014c02a867eaceb1b7c14d4855840e215441953dfa7be580ab27c7092c9d59ce0ea836cace3075410c46678e121a243cc8666acdf1eb42c5566d862e587ab35c4990bda172299ed3cd02c91e1e3c3933c91cb1ecc47246438dda190ab34c70d2641599e39784990dc1599610b8368acc71cbc280432d8dd2078c34694290c8a1d9419656618dca1a3439b53218a221cda158c867117a0ac439c82012641597e2fa87fcacbb1b4436f829eacb7010401e8296acb300a40168164a29b123c2634f5b8dea4532139c09b0dde09ca054c0eb01513b2e7658f5b02de36fa7d4cedb1b9a05ec7d34f038dde232a715ce2b1e0606cc7d45657830e06247d34f259c663c340d98fd69cbf397c79281a11c15397e0ce81991cbd59567458eb9036637d2b29cdad1ada06cc6c5565184aa0c3c1e383b2ac9f1a2439c51e1a24647841d9564d98ae31043428c4cac971a3462844b7896e12fc37054298dca50a2b24c089014d50d6a1a8087053d444e07580ac9d9b1b3436b84c09d57444c1d94e9d9d9a3a740bf8eaaac8f1c3c39c50f58d361e9433c4f979cba3e9c0cc8f229ebb0fb487a4f4980be224c28e4eab9d3a05cc7a44e9d9d3a05b47554ecd9f2e3b340b38f5c8d2f11bc34b564580aa113c0184235846a0862b21c0ed2b55428e22090a2ac83234447b563f859a0b2c39792aea5af1b6436e86df25ad58f60a5812ca80b085ca0253658f664d9261fc689187d58ee04a8087098d58e6166921905a958de35f8658a937526c35f9114ac6758b403e847f2c6558d610c8366ac6707dc32c56318dd209cab17c65921ce197a8f1d12323c558b632f949b03ed58ae04380aaac530becb13c6f70ea9239638e875311ca4922b12cffd04de375ab11c6810e71588612d917cac3f096410981dca3730c4c8dc561d893e00c2b0dc49d0b89586638184c8a2bf124c8af45318a6e14c2b0bc7210bda141aa10d3a1214d3f9638586e5214e1a34a104e399c723f92b0ac2510dee1b82b09c47908a506ee38c85e5016a06ec3f756118d9a1dac3fb560fa43e1f82a27d44f0e7148c629d9230a6170c1c1dd930aa8770c1c1dc943aa423012490854118d665042a13c783284d456e11b915aa7a718e49e953a78c724e9a001c0490005578612095e0a81f187ca07557388d255ca2c2c4730b0954ee22f953a98271b3c60948f18dce23c244bc463112d4e8e0a193a2abd711c4af55397834a4e5aa8dc1332a3517a604185e8a86f46fca1b54ad8d9e52b2a03c0fd280d510e38b9442a7ef090c9fb52a58f1e4a928c5c6cf231521863878860a31f01448c7545987025162a92c0d72a4954b6069952ca66f18dc99b5577846e55daad9c49d2b65328e01e8ca2aa230394a88560d88c6)) (q (ReplayFast.packedGroup 6 0x30dc12c86f9253e0edc46c90f90ba2056c389891b17f60e741cd824b060e591237cc2590926202461b8901173a1e4c87c85c516d6056c2e8830707760e6c91389230e25096661a86f907a20962558d1c72362245212cc259185e521461a46f984b230bc61a86f92eda2daa37cc901173a2bfc1de824b186a096461786f3179a202461b943b110e489c42e89231822471c0ef81e31856308c34c96bc84b32f3412c97db15fd09663738809186e1c2c61a8901173a092c1de809b0fd25ad442c8bf52c62304416c81df168609645b58793079e0c34be5425992022e744048c3707ce30d4a1d81e3244e308c49186370df2468c12c966690134d245a197d5185e30d44808b9d2fb62bfc5588b6b28722f3440483052edd2ac6bec934916865f5461797db15fe0b644808b9d049a0c1c4868809110e2f344338ab111b15f6e88d8c34afb330d44808b9d077a0eecb22d64515fd5f5e23a8456afab513461a4ab18bf62ac41598bf4afa71e7c2f187ee8cd31e843345681ad021732be8c79d0fdd5f3e10a9394ac6f18c4b1b57a7849a5e9abe6c6390c6e1af2be5c3810685448e480912317395f2645f8218af8f24045ce97c715615dbe1f483d30f5e1e4c1e783812dce0d0c89a916eac8b0f4c5b5512387ba2ac2216c42d0f1e07dcb1695ff0da21bc435f8479083d302611e81f8944b0c6c12f83b49447448c8d6490187c2240487886d321b230d2480c3c5186923b679381991cc5218e216856090c30f148d34713a3a2475c3f5921b17ea1c643cf8c2b1686474c60446698e2619a2403c7af2d651d8611b8366889f021c01842598db21e74615879f18121e545128a230ec22d0c86a821704b209742279645276204ac1b847618f3a30ac3cf8c090dd21c2c12587950ec21d8c1ed82d92ede0804476886110c6219c403868121ba247c480935923ae1cec2678bf4aedf1ba4b73867916d61a04a1d976f0e715f1e1ec934916855f163c98041007e0d1a33fc67f2f3a19e28f6c7af23d95f0e1f495b4a27f09541e3913eaf83395c78e81991f415efe025821caf7b56f456357bb8d0a458292ec79b24b94c863869320af7314d417d934f2c52028405187570dae1c74aba95a28e3718c438d56098dee5822a3ec79928f95ede3a7875101e61502bdad0310c823fb2976c1c325d95ece1ed8a80a6431a3499042758e421402138c27501ae09c2bd8c84710695ebe85e86251fb91c6e376871aaf5b112c280542d8ed650b2b0bc4992c2d5cee244973aaf571c0c26057a98f2e5bc49c8946aaf4f0f641ce57a587b6475a9bec21106d94bd6228971b25ea4df40958496af471af43ab534f8dee57743aa43998fae1c5c24488cb110e247c9a78398909f213c43e4ac18d062b02bd0c70b23ad5e7e3419160af3b11e411e86c0af371dbc3b596648e931d24370579981ba547abcbc72305e21d4abcaca8105b229d29d0c79727425bc2bc9c6890d063112bc8c5b521ed5e3eb78851b0a894ab604692acaf0b14045d2c47708ad2e8e2f7978895172a2c5d24b9981fe2e2e0468164951751345d18a8b2f0a2e640e1929b1716173c28d8fd921764754aea578d89da1b82b69c2fb2da55e2e9c08d9e96371b3458d578987d24fb2ab2c4832ac95e16bc28ba4af0f3a1c0cc8f44af0b4634951929b0da21e2c3c695b30b965d048ac807b0b6e4b72bc1c5d50f3e47cabc0c3890f521f3a9f7c7970fcd435e0aa807f08ee1204281421d843a435a429c83110a64fbabbfc081016d5df614495e6aef71e043ed46298b8e18a4bbcc14d22b13a7605580ad2c56444c9c0802500e6045c74e5777891e149c260548991b218dca4492a4aeeb02acb15826107655dce012977180e6045a97fc25b25fd5dbe45e8886aecb1bd4bb256d18dda5b4293cc63724f1595e0bd9656ac2f14b4b0b53a3845e4e8a2f4c1ad0bd147be01191eea54b4bac95257198f3e5c62b64c3e72d911f562f587d48eff1bb43bf576d8de64d0a967c77b259d5dae03a86c0aed31c0486c4dada4c63f5c75c81891b59487e2f7921f0fb617143b586d70fe9487e2f7921eaecf00ac13156998f565a62bb2c5350ea9569e37a874f2b4e1d52bb1c5ef11b15d861dc8b18aeb301ecbac575f847210423c6c78d079e1f7abaec6f92d2d5d6e0398540a8e317aca3857578dca23ee346946b11f65d5abacc0730a855d5e38685150e6d1c263848736aeab1be49a1575395861a2456356618e1a1454b30571b8f625c6aba8c6d121b15d3e17495e8ae9b106c21a54b58f1e52d2a5cc6f70e4652e2ba5c7210a095d2628a873aae8f1c2c39b486d90da0b7aba2c51517c55d0e2ec946d8a1e51b2974c78f254e10cc34092e90ab14cbe390932ea827429c48e88bb2826183ca35523b826e48ea8dec78f0ac2157421891bcae571e4c2ac855d085e5caaba0c55d0ac216cc21a573f8dea14cc2178753090a156ab9ec1d52bd95cee31886eb2e655ce62a78012ae6f056c87c57358dae1322b99c7d90e32093446557318386146c2e7861aae5f2424a3584210b2a1562a35c77b28d52ece28a851b17655cb623e8560a63b090c98e572b822a01fab94c4210ac15c9e3bd86eb0c895c9637b972495b70ef41dd8adaae4b0bec14b95dd05324eacb1457238b32185ab90c2510e460ba4166571f8b1e1ec48c0571d8d124582a38c5a728e1) (q (ReplayFast.packedGroup 6 0x2d4c7fc87cf06da121435d807514b216c408192168b632b2436a86db025a4ef4a9085b10a1630cc60080b50bb6324a52cc0c701824b3401291030259295e31c86370b5e1adc1c487710eea3fe41b445af8b5e18dc6218a590c72313c52b8389070206f43428cd294b7040c68f4a578c6e310c31c8c4f0ee21db43e681bd0d0a359a2d7c6371886297452c8639189e1dc436e87750eda070458a8b7d07ee100c1b58369028e3fe43e681bd0d0a356c6948d370b5e295c03a820f16a6373c9668ac9076a0f645d54a578daa1b7493291be8b5f100c31c8c4f0c6e310c3428d190456295c52d807d08ba12048df8d510546037c171813b195e554c2d791d49ff31dc431b86390eda1adc11b8fdb8f9e374e24286ba96fb1b3c3b687dd18b52c5631b8c430c72313c36e86cf07120e0435b81bd297a2df43428d0119da078c200840505322c526e7cc951a6e0aac68c4c59864a0c9c7fc4bfd8c6e2ff262bc24924b1312e24197cc986f43e424986f50982132429c95aa986b1b4c36c87508be717cc3fc4c2f8e4649f260acc151ea605dc6d74c1582da060c6cf4bcd979a3aec0c18d86979b05fc5e64bfd8f1e4e1a5b2c48116c92fb6802903b04d637b25f0cf8f1b5e09ac7cc4bcd831236ba5d3cfd9217618348654b939fb2431430a90ba96f31b34af84b6b807e00f40208ec51b7205ec7c74b4f9f56060c6e84b438c26184485b4b11a762443a57fc6b9115a4582562c6b30d6a01fa38fc71f13852a9e85c8e8309a642a2528ce7b09ae427a527d0bd215a134c743471f8e3e4bc2389c4990e2526ce3d687fe8e3f1c7c4d9801f003a1264ad84a4d8e420154027848f2405271624494428e3f1c7c95189c2918337947bb816f1dd51c7e4e184cd00d2018c460871f2536150238fc71f138526fe3cc921293771c5c9f742ad855a437238fc9bb118226dc0338069149a27145258a8b137e1c7c4de86bb0a2a1a0c85f471f8f461e04379871f249e1f741fa8754937f16544db89bb14962a2c266806700d226fc35e879925365d5c4de86f30e3e5eda526c9bb149e29344df4a4f918226dc02a805300ce01a42d5929b136a26c48c6850f09121b3437984cb0cf6510c5454a4d8ba21654bd4944d137923062e885950bde27142da89bf13864a8ca2688c094971c943d59676918326f4bd489ba9163134c70948ab9fb6198c7e146f98d4259ea2fec0412a9d166e2cd85fd0df222ac4588c170bc62b1a458c5d110d122ae2e88c5b10d30f14b0746f990d2316c3da8a5914ba174418a878b0df121a643485d1220a22ac55785d9153d22ae2ee85e517e521a62e885c50db6514c27047d582321f540de47ff80a201542c946f9a70e5aa4b4046298c52178c2ef8a9e8c532a9c2f28bec89c3171c2e285a723be1b4436d84e10aba156c3c787fe8bfb166c5d585fd0b362eac89686f889c3169ca2894af22b218a42c6807309c11ffe2d3945728a250bc03d847322b250b42ae46f99726179454645fd97361774546459b87d25a942e8859b0bfa1be42f09473180d1be62cd85fd0ba251cc55745fd8bb6174c553459b8bfa166c54f85d717d917f62fe85d128ee2fca2fec5d128e5166e2e894768af30adc8cd457787ba4d54874925083770f7c0dd45178ace15ac7a24513814e02b437b808889c311d48ba854309c21b8226ec0552b1d06f60de8ba709ba2f844308c5689bb06f45d383e10a262c4425081bd174e294452685170aee478cb15809b18ae06f45d384dd158a0f1490e8dcf18b20efc1ef8b792c422d3a2bbc517158a2d0c0de8ba7038615dc2fd8c5907be2d3c12d946718ad15de2898b1101362d0c2e784a10c022ff429f850f1bc24e047e44517837a2e9c28984a10a2e58ac055854d84c246aa28bc5131622026c5a185cf1ba5144e0de8b6a89bb06f45d38b43158a17742eb85db18b230545fe83e50bf9063e1de809b031e30aa0decb43037a2f842e781bd17c213745a186011ed22ff429f9224837b315c0de8c590926171456285d107ba1be448d8bfb122e2bfa26ecc5709ba246c5fd851707a22c440de851318b1145e48d8bfb037a316486c87011622144e48b8ac489bb06f462c8b43182a175437c83dd15891236b5b86d728f5122e1f490d0837b2f340de9465189506f65628b430f5e51045fe91e5037a230442d8635091a2f820decac50f5e51045fe824d07b230bc1018205037a21a415980b516861c5431987d9149e292c60a87a10882122c455848d17c2122486e86e3231a315a246d29b18ad122e2ed84dd09be144c28b848d091648442bc85770a9a166c3ff41bd958a1ebca208bfd016a2d0c2ed8715149620fc45891e5182a1e8422084dd09be144c28b848d091648440de86150aed30be56287af28822ff405a8715056a21948ce866923ca3052615c3bd2601308e18a8217242a4d94905836917eb05249b14bcda6922d3a5a1cb4304b12e7638083cb04aa4e143f14b43974631645628c5716860f7c1ee8b4f241e2e9a5a1cb43158a315c5d18c590ba217ac60a879f0bda2ff438b971912362fec5ce935b174d2e7655f8affa6162bfa5b5d45d174d2d0e9788c5695ff2c441e98b7892031bfcb464809832639aa389c72b0a151be68eb87eb238e474438c879f18962ff45a791d31829096612c86f92f8e30da37cd12304b330d44808b9d1012) (ReplayFast.packedGroup 6 0x3340c6846319be54d466e81430a5201e40a2811503f632d466b8d370ad60dbcbe688c92b0e33b2294d2132a6a33740a18463006a45649b1833d196a335c2b5822706de203c46488190b4654943db87b919b6578467640038c6e18ec23d84350976154c26685250a52149c67084e71ed2332c3b8876d19ce319c6748ce3019a063466f953519ba000c0a294a9196a33b43e8856b0f72303a001d53519ba050c231915926c60cf465a8cd70ad6089c0014ce199d6332e0a681ce98eb1744912452d8db617146968ccb19a634f4296862118ea3382696c6db289132a63b8805100aa1642627c04f26510dee110837a8a5b313c65486db0a5a34f42e5921d18eb313c6548185030634b463a953523ea52ca645c0e9039d14b66278ca926ca33840a68d3b244a1b5436d86cf0eda34f42e584c10ab203fc5d891591946536c6458505268614b469c84d3176d4d966278ca90db61b3c69e85cb0982060c07f8ca318e94c069b894faa4fb0544932c4810b8149661e690d081fb03f4a9052258db6171290ecce12427053494c4bb1809e2ec2907c6390c765f5a905c0e3039d113e31e863b007a113a8dfc233057646fa901c13b2b01478e1938378a32f0afc9664c4f8216213e3b6856083cb0dec42781e4840f0884103497b819e036c64446b38daa1b3c4bd86b3189e1d42359c6b30d9e49148f89175846e312a359c2f10d9e1db41c483e7081e1f6c3594ff98ee21db47fc87cca2671a1434181bca247013c02982d48b631dc431b86390eda16c43e64bb1807e18f431d808d01fe00c25c1cb8307762ec2887cbb12ec22e0a868d4b300c656aa854c6d50dba0ffc1f982cc9a1334246a04dcf9b9e338a802d00508e211bc6a55005a7263562684cd510cc634226e7ccd90cc633b2695c6390c76115c2fb84549a5316bc6764d2196320ef45d84345868a347e3b686cf0fb5340eaa1913a9a03121453b4b038486312a53bc2412f9914b663a84ab1a750d162968a7704860d141c48c4b160633e636a86cf07fe1d52581c52d07022e0ca5e83450dba18dc67c910b160529de296834514ee33d636a86cf07fe1d4253bc52d14ee0d1431b8cf5297a340467c8d29170533e636e86cf232d33d61c0852c99e718dc31c824308fe1af262bcc6719b609ac66b4c3f846e086258fc4852f992af603b80752f991ace8fa8abc8a5b0d142968b1f0d652c0e5818bb0963f1dc43ba897b07fa0da2359c52d0d660d1436a87750c6e1b3c31d876d163e0fdc3aa8751068603c468194af028e073cbb29740963f14b48fa8345157b1dc43ba836b06d2051c36a86370d9e18e43aa8751090603c411b94110d7914b61a28abd0a5a099461f8b1f063e0f541f0840e987f1dc43ba83f512f60da258fc52d157a1acc1a286db0eea1db458f834718ae0fd461f8d0301fa33cca9085c499e71b5436783450eaa09946798c92994f343c6538cf499e71b54367876d29a25ae2653c26b18dd3216113822b19e52c7e2968265157a47d453b83450ee21b5436e8775135e0f541f091ad06d60da408191af011a25ec1688b1f237e08dc6e7497b8c7218f467c452d8d661db4296897a98af18e41a287710eea18f468f8368980b2274221497b9706516458c452d8d6629dc1a286d50dba1b3c18f897b17622c6417d829b194e30fc68194af2976315c1f3962916b22b3469594dd02ba14b429a8d0d180a4ed405a8c8492f70c7c8fa83450ee21b743ba86390c7a0f848d6945d06d60da4081897b295e46bca6b808d046e0864617c2f1185d347e2078cf985fe0bc410c4ca787ae0c7c55e834507aa0bec2074c5799f234841938ca6957b0d1462b82fb16320d1462b82fb0dba442c3598abd0eda1acc3ba83431705315e36e910b0eda1acc3ba83430d9e0a6458c8b83157b18dc5d88d2915791ace1a286370c7a315c1a286d50d9e1d443b686b30c7255d411e97cd090a1562359cd1f068a1db4921804123ea1dc436a86370d9e18f43b686b30d6a3024a6f875500fe49a415c4d1f808247d41a2876d1a6e347c0788155158a490a69bc7710eda1f3a68fc3450c6e18f43b6924329ca1d3460483cd082134668df93ae994312ec21a4c5784720bec0fc4c3f8daa1b3c3a84c27808618dc31d847b2b0644ca53bc76d0d0218dc624863918aa1a149218c5c85731dc43ba86390c7a0dac15c93ae8b5f53dc66b43458eda16bc1a28681248630fa1a2cd67068a0c7c68c85af0ee21dd468194e51a3e0da41f38a77295e3282581cd2916322af61dc8cf694ef18e431b86b7076e0fdc3b8831f29ca52bca5d97910c6e34ac88c8a770386309c5a38c57160529de5418abd18ae29da695cacd038630e268fcd191ff10d166958d371a321dd43b690051a3e0d12802c7750c6e18f43b683cd1812347c1a34d378d9e1db43ed8b829a571db492192789a5331240f18b189a3f340c31c86370d6e4cfcaa94d1d847a17f424284ca9a3316bc31b863907121adc61f8d669a071dc43ba836b275e0f9c6274cd38eda1562657d5011abd324e6818d1d04d6320a629cd031a560c9c6584c4f846e46fa623c6370c72310e03b80750d7530fe31c8c3f0d1a1a0c6294c3f8c6e18e461f8c4696fb1cd468e4b158c6e18f41418a59847207e252bc47d0ab916c63e7848524e916be31c87710eea18dc3b685af0d6e52a41c48a5707ce))))) (q (q (q (ReplayFast.packedGroup 6 0x24ac69c818302d206046688d332a6a21b4001892b038a071c0e1876d0a5a157431c8035030605a46aa8d5f1a4a334423887b9045e2ec46488047010257ac02f91fd103a229443e955d0b460dfc266831f230252bc693492b8eda15740018b77006a03540c18169030235546688d3302822ec4a9a8c911a4a011c4368d5f08e21ee41178b8090db000c0c1876d0a5a24ac23d855d02d233445d88c910102060469995351a4a035431b863b086a1284670892d19aa34546858c8519fa0aa4135886d2a492dde4498c82925b014c4964b75848647fa496d175184e34da495c893000624ac6aa818318f524ae001892b01ba14b431b863b0d9e224c36d84c7086a11cc23f845d00f6295ca738141125a16844648b7516ee060c0b6818518ee3194638804d22b20cf46464b7798fa351401a8169030201346688d3323fa54d41178d2496eb000c29686370c761b3c36d84c7086a11fc0348043296d24b6001852d0c6e18ec36788930db6131c21a847300f61b6c2e5892d16d335140c18c76925b158c2b5936318c6060c65f492b8a5a18dc31d86cf11261b6c263843508e611fc22e8a570006539c6a58c791aa235040a0803501aa0134496892b102124b611782291a46541467d492b8ac615acaa98cba9127000c2968c751126037406d8b771a9a344c04280a5030a34c2449c76d11261572494c92919a2059c656492982da05fc64e49279a9a05fc655489396d214b463a80030daa1b6c90b8bb10a5252cc02a8ca92a0e14142508893192a2dd468b89ea912701542948cbd200a539c493892d1252224c45285211a96350465d856b0b4124a6022863712561a14345892900bd24ae02286370c7228bc495869300bd24b631b86390d1a1a24517492780aa14a465e900529ce249c44988a50b4a352c6478d4309a61472493c6db0daa01542828053008a14a465e900529ce1b3c31c8cb30ea6341402f8927125a24ac6838d08996714a465e86370c7a4e3cbbe8cf11966017c0c2803919ed331e663816d02d634ca663ccd1030a3322659cd5519fa4c0465f4b698a5a02bc31c8b6900aa460491994b32205231e236851d118e16825b4c0031a7618dc31d852d08fe10d425080af18ea32cc6a08d4516d2019ca59816d199932ce69d86370c7614b423f8435094202bc0018c7529ce07043b88cd719662da466785292966164465d856b0c5e2812659c463009a0504033821b047a52cc66380391022158c2b595531965335e69d8463009a000c0a086370c7614b423f8435094202bc63a94e702da05ac6a68d3319aa33f401c8b69043620442b1955319ad2da631b86392f9a1aec3db873316d134ee31b863b0a5a11fc21a80af000631d4a7381c10db634ec6a3d4b30b9534ee6a5804f00aa53345268c8f1a86134c31789ee984f11fc31b8639258a309c6794c8d991a320463d8c7d18d205043088229102131b606d80d518d934e663d861118f932f60a08133197934462b588109a0f1cd464484d31a21012e026804b1a0d349e66b8d44991b00e401a8c6896ef03746464b759ab2494c6a44b6f8c722dbc5bb91330d1a2dd264fd1bf0ee21dd41b840038006327c6774cd5867a539264fc52d1a7618dc31d8cd523aa327c69c843499ab349c64c862719aa17b48934d3d87862c3a66ac6cf0eda1b6c31b863b098e3354ba04d3b8a5a349c3b6855d18ea326466acbb11ac2320c0bb8cd49a731b6c36780f12925349e69388198c4a206269ac4eb2301349e2a98a570daa1b6c3678639098e34b431085a7246614046934d2d81d21f425bbc63916ee2dba693d127193129de36a86370d9e18e435b8a770ea9345e6a884d31a9133fe3119212993f327c0e74ce18c6e18e43a6927499af35542b58cbe94af18dc31d876d14ae10d2660c7330d7532e66628c6702ee33a25becd6716fa354a650c6d50d9e1d3a64fc0430c6e18ec03d807900ca01cc0aa8c9f0869000e0019216993f5cac3b6842f0aba0534aa2811698eb18dc31d847b1941159e6608c750ace15a465c4c759a8615c465e4c0f828e4d8a001c003244914a60288103089d000e001852d0c6e18ec3b6852908f610d42ae84bb131627ee64f8ce90312319a4c5c61f103303c43e8c155039d14a6001852d19de18dc31d876d0a5210d42ae86db0d9e18840aa8c8b098d14a63b68a56815f1db42ae4003815e14b402187710daa1b6c31b86cf0c761db42a980ff18ea000c912852919ce33a46728819235e52ccb1d8c67086a0634255847f08e6337c676850519c654d42698cdd0fa21ee45da481999ca339c05786d50db6014402a8ca9196a141491c8ce28a5303fc2a980af0ee21b5436d86370d9e18e431d814d22b214a421a84c72c764344a5980e902ca34ac97c83c7039e4c7c28283fb26465ee435b8d5b13f6262c05a894c8a5305348ac87710eea18e431e807d23aa17ac9b195b507ce0e04a6140038aa6011c31b86390c7611ec21a84a10976000c8c085291aae357463f8ceb1a8e00d404080cd031a05342318d3522b254d419e8d2719fe050c113880f103254942018d168a5312840238771181e484c2948ce718ce33a467185630b2200d404080cd031a118ca578cdf067a54d466b8cdd044e050c407805f10322294a9285a319b61ee49428cec981f188c6774529808e18dc31e921319ce319c6748ce30102) (ReplayFast.packedGroup 6 0xce3f2806d00d600fc01e803300360104021806f00e243fc2ad84c324962efc286861f0a4a1b045188a0708a624ec6f697af219e3bcc84a90ad0272035434a953a920f27b401f803d0086323c631879718f616542d389c7120e51ac4ed944d13c5271e4e58c6321b646a489689c698f700fc021855a93db320c64e8ca513da1a143408c9493db27b46318ca50f2e32746578c7b1932320c4fe4a1d807a010c6f79097094e42fa4f6cc9d194a31ec4f68cb3143a59e4631879700da01ac0378071196132ce631879700da01ac03780710d0a32c6657892b137532be3bd803f0086247445d87bb0b2a156a656d0eb11a626ea655c7930f1626aa654d215062a474c10b87b311e532966418a60993b327464fc78f248d32766418a36993317644dd4c95a7b22912516c6891459323e2ad84c30c3e2362646c04100861e3c378865e98c7318c644ca67190700fc0218c818f16158263dc06d007e010c0388c8f0ab5255e4ab84c8920718c44814c75808600fc63a4c778b321e6c3df4c758f0a1582639c76f0ac128061e18a0098c7318c89c4c6d835a06947874c6b9c6a06a47044c698f261582631c03f008631863b5856094773d349b98f0493d31e0c98249b98e060a6a4abc48f0a8d250e2e990a28f1326e43c489c0927f268c8f8493b9476177c4f8492b925601fc2e887fb13d2255c49d8499232124ee49d85d90bbe250c5df893e98bf1ed4514c793278d28561f6816494030b9cb2d49e9925601fc2e887fb13d2441450085e50bba27b2500ca010bb628a24f4c92b00fe17443fd912d13d228042f08bbf142927a62f185e513d22efe01f80430b4e156a3c4c7892eb92c5618683812f890d263c9830d069124ae2e887fb009e01545df892b162a280a495c5d10ff62efc4958956984f014c02786df0dae0b525dfcbbf184e313e62789410bbe24f2627c5e30bca27aa613c05500a217448e54bbf80aa013c2e88b15893244aa495c05500a217442f091cb142d228e07296c28feb039c3fa484f88e65d323fac47509d6150a2f9c035008e53f2227c07500f253bc89d42bf84660ae61fe8366841715543bb40af8ed617bc8c987f480b30fa42f9400f800610843b680af001e0164105421d803e045a105c0af12f6032c3e840598c4a1562007c397015e003c10586cf0db6000c21080cb00b2009426080a680b305343ba86370c7a1db402c8117043a4e3c2018342841702bc007820b00b2101410ed4ff1912034c689420baa0a02bc00780cb0dba00942008405228102be90b800f038e000c21086370c7218f40578ce50416113c02c805300aa321c0688cdb271e249c6948dcf145d082e00180ff057d02be0e380cb01a6037c6438cdb232e327a02cc03d0c7a18ec627400f990624ac58a800f01ae071c66d80cb199602ba007c2b9190603340e3800f237e1014643400f857208744938b15109e483c0e3805700b601640018bbf080a339c66c8dcf19c610542b584452afe228c007820a977f0ae40e384051969213e3b8884f0b21087664180d701b2071c672821d1a252c5649580cb0fa2071c677492b9906035c06680d9038e000c21086db0d9e18e44bd892b162a1894907861f196a321c66d8ce319d233ac49391bf0ae212b46e784c9177d2c5606c8d529257354c3b886250c3e321c495859294b7000c2108a578db61b3c264497b8006108466948718ad203e40d4923a909f11d4a75439780060afe210884e843b101415c41c780b6032c00180d5019e08740e3950918be249c8df8c8118d624ac63b84150cc60afc631839718ca03e40c8897b088a21c4a7a497b925631dc00184210db615c42b58c7f18f613bc30f84812a250e5e001892b18ee10545d895f318c231fc0ce85712afa242a15fc0d5038e0874a8489271902033c62f91bf18d624ac63b8663072e013c52d82be872f000c31b863900822c5451642bf838e035410e80cf18be46fc6359509124e32044958c770cc6013c00187710dba1dd431b863918ca25ec01f814514ae31c41d98a8b072e31cc15f95532c16162c63f8b65032e08e455b8b158c8231a252bc1c701aa08740678c5f237e31aca848927190224ac63b866300062c54634864107ea319431b863914ad25ee06a81c712f5295e6398195156d25ee632816718c1071e06781c7193124ae27586390c765722494c2bf0181249e2418ce090ab1054221452d90aa047a10ecc6d12f6071e027804b8006108436d876d1a8e1582001c0030a5a071c2a994cb1ac214b463a804b0006184c6a9404b800614b40e38553184e012c10e804b192a1b3c29681c70aa6295c36d84c70006323409c803712561284494892702fe14a42378d15195e32fc1168521009228f210ecc8d000605fc6af404b838e14b402587c919e5012e64a86cf0a5a071c2a98a570db6131c0018c8d027200dc23e86370c72329435b8c470d7616ac7fc823d2466012c64e892902fe56ac6928cfd1a163514132832708c20872652c92b0daa1b3c3aa4c9d800614b40e38553124d3256495800301ba036c6894c8f9ed21702646c52d038e154c6584c2798ea532a5bbc46123f924b623291fc925714b40e385530006532c494977d125632b40c28ca49257000c0bf817d1a6524a629681c70aa624a400148938c6e18f4682938f19e121b68888b72838f000c3b688930aba)) (q (ReplayFast.packedGroup 6 0x237a4a8c07700ea1afa456c79b0e1a11043448665115a136249ac36726820daa47dd0731cd2134c83c48f98f0a15723c8c6e50f36166447d47678f361664a35465b89121c3426c45f58b9e30e2158cedd02f6374212ec793078e0d0a062c137026a4132050c70304ae028414d4097a8a24ed2038c137024101be12e80bf012d01b628d8511172101ae1f687230087096c16640418e020a5c14e81d703f500fe00a807f16c609043e6403d8d461d3a019c03b094e119c96c4015962a005200dc6cd0db20a7a00cc5f508a5005e6c481991ad500563b38c830066254401e8019002e00544c740198082010c32e96110cb5005601e801900de00cc3b38951117e086400d8014807b1d9c4a888bf0f220064021806f00e21aec35f806d11d21b34b3e401ba1120abc81040178ece254445f893511f21e4415880170036290c3418a328037254401e8766802f275c34189d2802b254400a806b0066005c0628e6d003201bc019876712a222fc10c801500d6005c062801b007e01047228e3f1c060a9c19583271c9a39841ff8e5492a30fa43b3403d807a010c47486cd2e6923e600b88f90f2227d403580710942150c3b3806f28ca27cc4a8895d13f21afc3448a1c92bb1e443b3946500da006402187a3163659f2036c041008601bc038806d0dfa1afc32d4951802e23e44f9879113ea01ac03884a10a8601bc35d89f10d06287247cc03312d623e449ac7911906294a47cc06b00e21e4400b84a10a86005401980c51906010428888f91c7a02d44a848f9807e3bac00d83272096006c1959067007a10046f2817b1f99005e00b92911911201e1f2880691d31e8c3fb40598a2a110484f401b803623a400b89af288224d400a803300d603044cf8791134e25f403885472b52266200dc8e9002e26bc02c801a91d3005c3d789ae8037266c019897d002e26bc0358015003601c494a80c5133251942298935251226923c8d5bd0ecf320c00b8a66899f40b46e1826f1fd90ac61588a2c898b09240f183bf1821128e3c9943e85631a343428a3e80c30edc47f401799062c544d584a300c2005c019806b008201bc15883031fd90ac61588a610946005c52989730e3200f402080431396276c8538a37123e1bf445e865b0d021ce439e86e70a1a51744f189c1098a257cb2e42b180c200fc02082b111d23b12158c97300d6005c019806f0f220c0c4e58a5300da28dc37284a30e321ea4a2e89c1049a23fc48687670fd21e74443922711ee291415889230e761c9cbd084cf13f923a6192838912dd1e46251806100823fb2251c01714a625cc01f804305ae0b644bb965b076e0f0c4ba4061802e294c4b9803f0086018416b8996869305bc7b14061869225cc251897700c209344e34061802e294c03084a312ee01b451b86e5007e010c3c888e911ee1f943208ee506560c9c83083ff209123a64b98719071251744e083db0fd20c8c4b74791802e294c03084a312ee01b451b86e512e61c6401f804100863b3cb2d97b506560f0c39c89c111ee0f6c3f444a380c2005c52989730e321f5c019806b007a010c037826504921ba40f18303146e40c46e18d1b0f06257447488f913c6128c86e4061802e294c4b98719007e01040218a610f2e1e44767896100c225dc58a89ab0efa0c9c0f1944f146e1a04aff406194c2596c4af80608f23005c5298973006601ac03783030f22276c51b479180d6005c019806f06061e5c52989730082010c37e87910cbe196c4d587790d0251744e083db11fe0c8ca1049db9fca272e1ed89c7a8ba27024cbc2d912ee596c1e683b7078626ac4bac9c112be23fc530879f2a2a28424b0c01714a61b9c37489e312ee596c4b0895f1381257602080432d2e1974371962291030cac1938dc48f131e4c88b4349962a26aa030c3c31381005e0308017162a26ac4ba81e312b9005e1a4806112e600fc01e976d110225d41358dd11b0e0f1400b81e3064e1e246e383db07e6375a00bc03d002e00544cb893502ca05746cf4975807a01046dc803f1d8a06248004881807a0104946434980c222041df834892df00fc0208ff506563b5a1a4c881076e0d24030896f132e25cc01e804107c258941ef893492df22041de80609103320c440895d991a28da47fc307275922066418b151356018402081e311023fb42018b6a910301047fd406180c2521401e8041110225da3eec6f30f021f72030c95d12ee1bdc47f806114c123fe01e804112be23fc4e0495f8f2e0edc4b993ad060e0f344d5495d87a25db437983b712e61c644ae83c512be0f6c1268307121a4eb444387970f3a219c4ba8e3912dd25ce019896b9906263a4b2c78126b9258601e804104aa0f0ca4c46f98e3a1be249dc61f098524ae48f88bd2e8d241e3c9838f0f9923a602080430df6197a3f2c70b0e711a56379977a80db010402189e8806731d401e80410066320c34a8265248e1e4c3c78cab146e078c03689c10772026c1ea8db080db1a549238cab0f1e320c51b81e30ed63294019806d00d600f4020806f00e2026c1f1892b1b6a308c52286bd0d0a36da34acc830d2a23a44bb4695993e318c652879713da1a544b9896b0d1a44b46578961177e46a44b24695807a01041288a0105ce0a6c3688017002a56c2019c9ed007e00f40218033191e277a019c9ed18c6241c0198c9f13a5) (q (ReplayFast.packedGroup 6 0xb6488d8970823b18d4058892f00aa013c28187370932141439385d10ef21d6c08e8a1f23e624844028a47126224dc4ec411d8c6a02c44978055009e1cdc24c95ef1162047450289851232247c42e8a270ebe1d6c3bc8063003a1f8c1db93ad126626dc4e883cb290124ce3af875b0ef21f8c1db93ad136e0f241e589a12e0e25a208ec75b0c6a02c44978055009e140c39b85d123e62484402811d126624dc4e649338ef224bc4988a12823b1d6c02a804f0c6a140c2e880b123e62484402892f0e6e126428287071162047449989378a36173c51649338ebe1d6c3bc89e50fc60edc8d083c5136104763ad8055009e18d428185d1016247cc49088050ef224bc39b84990a0a1c8436a95ef126217440328063003e00740e785cb02ca1d6c3bc805500a2070c49989e328de0472499cfc11e1a15ac30c49318c6a015402784991162131c94f83d113bd1cde02a804f0932141439387210e0e57bc4588063003a25144a08933129625243cf9783123e22f439b8939098e255449887790ebe4a7c1db93ad126e0f2c89d49318932013c02a88b10a0a1c1caf789330e42252c39389492f06247c45e87371272130421092411262508c4a3493180aa013c24c85050e42252c39389492f06247c38395ef126622f439b91db12711cde28d86e70e761cdc16c8689126225344b28954925f3da431a48fb9e863a140cc8fd8887f3d0c0d28e8484075bc492f8908823b264c51c8a5514c60f7ca09411b8c6a123c02780551162131c031801d0f1623ec3f140b18c6a3da45348055009e18d44d786d7116202c44f384c10e4e1c8408d977b142e292452e8a2b00ca019c0348a6521ce170434485992185046e08d89af0dae013c02a8635116202c44f384c10e4e29243908a5d14560194031806700d2183c309811d14ca439c2e08689039e3f4a08ec055009e18d4458977a823726bc36b804f00aa18d445880b113ce130439087272ef6285c5248a5d14560194033806914ca439c2e086890b3242d2058c635135e1c9c524872114ba1cbc4ca892f12b228ac28d8f69142e173c02a8053008a013c0288f372032426c73b811b023a0814101843b087e02cc05849af809e015431a84990a0922c636686d10a0918d631a88b114d123ee1e8913a916318d44588a1d13cd22c631a8a031456143c2e78a188c6b18d44ed802300d228842ec88b111f624e421a89dd135e17fc4f489f50b2a32b44a649dd8b9e24e247dc8b1143a2552458c9db1442176402a8a0713ba124c2e58a311162271c2ff88fb0c1e27e42698fbf19c627c24fcc04f190e38c44f8c49300c6007c00e95a302ca15449c348fb809e27e2458c9db1442281c28a89dd143a124c2e58a311162176402a801f003a013c3098199033618544d78c911cfa23ec2ff857d14aa1bd426093d107520592458c8b10c2627c2518c06500c6073a4f8c055009e014470484d31e0d22c602a804f00a222c479949dd9462276c5108a070a2a27740348635004610d44ea85d900ca018c0e781c3138e27c42ff49f993f238ca4f8c05500a627d44f489e10b2a1dec4f886810d0a5c3c4ec4a33833e06c47844a07946601940318051039e281c79d4a33809e39ea518c9db144218d40118069094210d42878a190942541c6f284ad211d28660278a18944318d44ed802300d227fc50e8435144128b602780511e6e39dc0cc861a9443272449e806500c6073ca8381c30b9e36ac7e484a71f712876031801f003a124c37f85cb2d1a469cbbe928f02ca46cc89d4a1993f239da500c4932b6127e602a90bb09a642aa4f6cfc91bc20604832463593b618d44fc89ff0bb218dc4ff805300a2317c186838113da0db43d48a6293f318dc00f801d13f2059462f85ff0b8d18d631a8a00940f06647e646358c6a276c50392a314c626b42ec8053143223d44e14a1987ba4744508c91b17f64c2a31ac635140f4a8c4ff46358c6a2806951895493fb56dc2ff463593b6326448e88bb123e216c2ec879700aa014495189ad13da56dc3be805300a216543df89e306e6279431a836707ce264a4f6c7b700ca015402780690bfe284c2e085991cfd278e24991da93b725144f789db0bfe278c4f68a1b2546289a4fcc3c9226927d602a80510b5627ce3d3859093db179401180690c7e10d44f485950b5609643bd97a9144227b44f8c79728be5b524f6c05500a61a04342970f143d27a602a80510ab21dac2c849e393de015402895b700ca019c03180690926476c50c89450bca16542d589e304b25ea451049e3892643e44ed8945003e007402786f52d1a130421085530aa2000c8b989df2d5a05944c283a9074a02d41ef95c11cd2062c72c49df80c6007489d49db928a179402a804f149d275e02a80512bb5274e79a84d31e71272e0cf819b1c29271e02a804f1f9638d42698fc29383183c7e549af80aa013c55349ab88fe10cc35e49a78a4a4aac281952727cd269600a825f2b9d267e1869382868f1e4c1a3499ba40a13fcae548758d4a21d2061d281018e030c2a38541011e1c8cae84999802a55924cbd1d50b81263e0c8812092fb371c6f789778f72379a221c81f114202e40068442884f105422f842692eb119c01d80dd027e202a4b9c035019a20024b7d5890ab525ae09b860310212586b0080a7051a02224afd23308b211dc2ac495d8206) (ReplayFast.packedGroup 6 0x2bc48b08aea915f176c2eb8bf090cb1f745518ab50ba62aaa3eecbeb0bba17642ea8a9a8eb33bf40cc8e22858b0b1494086e08d2b0f5c20643c98f260c3c1e48eaa8c37146c9c440619a0e29c458587dd15b20f3c4328b0d0d2a0f5c3ac8afd00c22c1c6898921100a17740e18ac50c351f764328b0d0d2a0f5c3ac8afd00c22c1c5088d1280c32194586869500c22c243cb83e715a22c2cbb68af715b1018634a8865161a0f9c56888af160a1e74585976d0fba018456c48af915e2c2a3accb0b12da2b6434a8865161a1d643c08b090f2e0f9c5688af7877623fa3acc75915c71bcc3ed496d8eb25db45854759960e1d6448d8bfb0d2a0f5c9858ad90f1a2c2a3acc865161a1c2c34a83d72fa62be44b685e50eb22bda4b6c69507ae2194bd08b0c8d2b2194586896d1a0a2b8c67b87a914e20f741c48b0b199a0f3c56c930b244e248c34a8b071a22344e2ee97a09a23323c57e4cfb9fee40fc1938ed899ef33dc5854759a8e21d6267bcb0919ee1e3456c4cf790ca2c343cb8d0515c60eec183944d160e1c2c8d08a70962b4f6c8b7866495df127424f80308c3733ec30d8cf715f12b162e78aee86230c440fc4759a38e2c122dec1cd03962c5456285bd0c4a1d6258ac1cd03962c54562853b291934268b7834690cb2194683cae31a0b4d6c5854cfda9623902432c3e9117e2c14ade8b072692219458486b70d122b4453883d9211121963d783e90fee1b54bc4838910ca08041b483670ede55043e7486587121ebc1f487f70e562bdc38388bf160a4d245688a71049a0f6405a82b510ca4674334926d15f133ee3cf85d50fd62484402861b0a362bbe8d38aee99ef14547b48af699e7156421080028ccb0c341c183468acb1e6c8ce88bb268e19942b287ba999b333420449db8e52096c1f68217242a276cb1c82d5811a0b52678c7a3249e22fc7ed87cc99df01ec9864ce7847a090c1a34ce191621d52384c6e70a361c2266dd72d0ab92d2e388870b169533663da87b32465335e11f823b052d3356076827f19a70224aca4cad806a035c8fe485381c6545a31ac5d9195914b62fb8014816f096c90a83ed184e18d2005c30d0685002610f8853103a02dc004800b0a59333e26a80bc8f8b1dcc4ee92a70f8a57e23e5c3db26e91a9e3d286a70f9533363c092830f9e24cc20548af8fba1bcc3d286a1115e0ffc9414cc98e225f4265ec1432a3d08c6118967099771c7437986e099671bcc3aa4cb1a222557a644c4830a9100569ac91c5046e085422887b30e4e59dc644858b2e3604ac0a58497002a142a657d2330a0932ae16c9646892303fc043915900ca01cc01893b50922107a654c1ef286132966c98de70ad6377a64fc08702c9327623d8542992b0c7424b44b189121b9c28884b0992345848d891a894c303ac181439388821784739439187260e4453085310c5d323e2da9332991b17ac31343c78dfa09541e3965103ea4404a1a4b65834e04d408f956122ad005600a8b64958b005456244dd802a1372588c0151621322600a92f48eb300543ac4c87802a435a641c0152e5531ee00a91bc98eb00549974c63802a4782611c01527612efe00a961c97230054a3c4531802a14c25bbc01523712dae00a923096c700548c74b5d802a574a58dc01522612c5600a948a954f0054a5b4a67802a509a532c015274d0bbe00a82ee94c300549634a5d802a462a52ac01524e523f600a88fc871700541c54a53802a2d7224bc015092d292600a91b4948b00548a44031802a00c203fc01500fd290e09b8d10947f005437b9424946f0f840b24a2d84da49aa515c135126d289e14e825704aa0592510cdd104d63fea50ed729000528669a497c8940f0054240922893f34a2c0d8819f1e21047e09a811e93e304dc2b584d3118d27a626a860503661474872955e925f03fc4974913809a244a4cbc155132d13862f584e093cf00e4bdf49df8dca4c824eec78f2911269604989a48cb7144432d4855828e073a24dc45f10a90976187825c80df126c037492981ca24a2451c2bb1145276e1f68ca893a3033ca8549bd8f5e5f0a4dbc30d2edd1c4e2fd871293670334bbf49b186325a2a4d7c793261126863c9945886871e4c1a1499580923d124c3c5f9136526163c993c092e31e4c9674969804e5a4a1d5d5d907552596174971292b31b4c96b432d8efa0cb24a6c3df2e11236e3bd88da928f1e7cb7649458ef650a249cc483281d24de01d953a926700542428241245524c61158844925f05348ac931f02c9246614295e6922703745bb47e3836604c407b85710886540a3bcc7791f663f740db8e368ef31de4843819f1d0d1de60d181a11cdd1cde886933c8c6b00540b186d7093246ea08dc0152d52485a058c04f00aa18d428185d1116202c449784990a0a57bc39087270e6e046c4c4880307be244c48d8bfb14aa43641db83cb078a26f21e5c15d2f4d046e31a8055009e22c408d918d144d04768bb820a8237047431a80b100aa013c2818499116217441e5921b123e49043bc84c10842508c08d91db14711de602780550c6a22c40588503125e126439b83cb0ba2486c4908805003e00742e58165115224dc4f243cb8c6a015402784990a0a1c9c52380b10c6a0154027892f093214143938a0b2f06247c45e95ef130e1c1c1e5811b13b10f2e28d86e70e76)))) (q (q (ReplayFast.packedGroup 6 0x352e6ba8dfe9a8f1b3c36d84c086230c448b644bf943a158425f96a6949329246a58d4686230c441a04feba94a4b9c1b44f4f82e23d3a7f0cb5d22d92a7676c8feb0a222a72707c0491c1d360e1458fe09223244475181691b05425603e93f4a023404455b4e93830605b46cb4d9b84160cd48024d8f8302366a674cd8f02f63a4a662cce919be05e4662508fa9b6346a6eec17b02fe377283ccc9f0b9541ce14b90232031419601381fa853f1b3c36e829ea0b73ee41b34ddb9bb654f2826c78f0c6e154c80c865ea09743e4824d7150b9540fe13d828d0dc1408e36786dd053940660a8917f2786082a7d4d5a3014d36ae368931a9b471b34b6e4d799f52368c6d58d79031a3ada7d4cfa9030205f40c28d829f533ea40bf81831af936ae0c596571b55368e6d196571d5d2f4e346868917a53ab624980a69d1b3a34756501388ee1162148c27d052140460e18bb4a01b11f421a50099f6a172a802c1512579279e19389e68f8755442e347c1894a24da263c703098d1d6e3e0875b0f8535d60bd817f1ae93fd6186834690c71e3c4314fef86d6308c2158c729f7b1e3ca004fb7863a00c2149c2932b313ed636896749e6755b4ab54c3daf26592c61e4f31a75208e414192e70eed35ee24291fa958335ec5604e67833606647334e0f809a383a756cf331d1604d47564f099e623ed47de8fb71f9236a47ce8f09082a12b4115813525b13fae76c8a949e6301340248f309fd354742e54fdb890a1b0497080791ab936862aa834c9af7036c6d04ac19b42037c06b8da8957300dc01c80351af50ea61d48776956f2b0455c8689156d357623b92969477357451d4ac18d1a2b02794c7af12693846a5294b50695356e0d08e06946738445198f28983f036c60f4a3b9476356c70c81b11ded3f4e0338c229f9707f460f48db84b22a943cd825911b62ab27c4c191033606747b74e8d82723a32750c22504563e220fec0df1d4107660ec81fd0c7a1dda4b9c227045e3faa320c0390c8211aca6a40bb92e6206c05d4fbf909e106ca054f3980923ce27dcc053046601fa7d6ce4f1ec6069478a49f993f239bc7d981991e5d3ce60238e089e6f03640668e7a9c7b08bc71e4bb38e662ecc5dacbb504b13cd689c87f90fee1b344cd4e4981ba3922799c13b027204c4780420783a2081a6aecd5b1aba067c0cd8e069e0f07c41c683409c5338a485f8465213d38a62378461215d370611c823f068136866d080d501ba37026d0cda101b23e5239fc73f1c5203346d04ed98a3614545484e2f9db238ba772cf531c6e069478849078f52241a76cca331f593b1673d81991e753a3609f81331d1939260678e7a983f4e749cc8e48976b1a2460f4bb3976a1a345d94eb1899a4b92755c42f00fd1cfe06a80cf1ae11cf624285c08d871cfc361873c92af255c2a44b37826a3a62599c64b0e092ba63998b3315d22cda750c0d11c5d39f625d95309cef11848524e6d80aa11cc03f4e0f808e383a72cc0d101ae35b272ac0f70245290e0248a429c7f036c71f4e4d9e8e06647444e458342066474a4e3f81a238da496c04d1259001e01d837f10f221f441c800723f938f6238950c9bef0a9c1558df69c7303b42a44b6581f22d92718c6f52eed380e92282f11345378601d92d89bbf012406f92b29bb70cd41054db98f260cdc3bb40a9850a02a26dbcdb7204608947f84db7844e08ac7f44db59b6a36dc116821f202136de6da9009044640926dac221045e08ac8064d99a026087c8134d89864a0cac7f74bb5837a146c28a8bb49b0b1ec42c84c9587c62c3c97f83ad1929357677c8f4d033238826adcd5b035606540d38e089ab728ec0c981911c190026154800898db31ac6368191032e38523f1c4d70fc531ae6ad8c6d18d5356e70c8ef703663d426acc46109a21f8a6abcd571ab237ac2528dda9ab3129c25590929aaf423c6f284ad2175355672784d32065354652784d509a239d2510c22704563fb2267c4cf251a28821a4c3491b85352e21580309a8f107c0184d439fb206346d74d419fb205cc75d4d3b8d1251f269cc7930c721ecc9e3499982a603c44cc4d3784a234ce31b86fd0dc134c6894858e9a5304d407b83250219349e23d93f283af075c0fb4d258ede1562691c4152aad346e36d86d50a09345e076847b276d0af6079874d0906150a143c1d5057a014c23f865322de0a1c524942e9a2b56b407f814d22b24be464f4d13893a127c6114c6d832631b2688c0792ded341e43393609a0b0fa42074cf7846e0772666d30b21d25f4a5f8c79f0bc62afa5f5cea11e9a05ec6cc4b8982da059c7774781a2120f3c3c087a924862e243c0918d0d9e15642b085bb2a792e368c686d10b952e26884929b254651141e295b295b3146c56c4b8582de05a475845a588da16923e3c5bb0f8e04b259ccb391bd236140b98d9c96732ce47be81891d492ce60b781771ddd2c3607180e5081d2c2e2478b098e4e1412583c05100a60d9a582c15d0bb64e3257ec053046e01fa57cc1c32d3d24c609f893083b307640fe4af59dc2416c0c38dd495e31b44366804f00aa142a574cb410a222ce256cc51115e92b463208060958b01dc03e8302955701b45c68b9a80db01b45c4851517092a8e7b18f770e6a3e1254dc1b51dfd2a2e36986cd224529c60e08618942314b4545496d95d2) (ReplayFast.packedGroup 6 0x5cc75c4b89971205fc7524d519efa3bbc0b38fd69a9b448497b83b493db27b46e58da89a3b327c6bc4b0b96162ba2678d5e71af1335e76d8ed506463b0a577caef0b9532be6c081831dcd324e8ab9642988f2d741ea8a251f6d3056a0c873a97af0ef453a4bb3a2ee0daa188c31103fd2df60b98d9696e3009c0ed91408763448497b83b095d3123c9f38caf09852b0671282a91eb101b60368f531e2206a47ee4ab781ce4b32036c06d0322065c7a24a51982a3f646f581691efd293e5b88bd6943b41547a349e7890a526c35b496d9e1243940bb8aa292770e3c20848ed8342067470b48db9aa2294452747ab8ede0db239fc73f235e3aea39fc17f232d1c965cf83bb16d91aee06980df1c9d1ac62bc8f0902e62a8a32ecf111fba06cc71b401980325e2225fc0d701b240d2158c2b11f550ea682890011de2407409d89e6802f05ec00b43379cb21cfa14fcdad053e3c940ce8ce8853f0a7c0d0819d02fe37c214fd6530312595208dc46b08ca422a036ceff033a3e0a01fcf7f1de205bc6f540198e662df400c815101fe00fc03681170aa6046c2f78553010e0b4c93e85c31f51046e3d185b50b72236c6a3935f193d01b601f80191e52154c49d9138807f17ec01f8b7d00da2adc957406d80321ccc01f90d116fa0544a9985ef0b821cf4971899700da18dc5d9406d96fa006401f85ef132e05442e092e30e7a15542a9873321a254cc036865d176501b600c87af0aaa406201fcb7d003203fc0a887a300da1e1408b9507194658ac2dc803f19ae436c80c825d27ae41e2036c5fb0e660a7c5be80190f46046c25f8705066e1fcc07f806d0c720eaa08dd77b22121b3c66b406d80322df419b8725097e16e439986bb047a1fcc3e4829f0aaa03fc0a8870500da28741d5406d96fa00643d18555066e16d425f87250b721ccc35d8067023608f480992750a7e1a0414f85532a660edc1fb8cd7110601b45608c7903063532036ca9d00da2ba41e5888711d6324c4b6411b82360ea225fc7a3266e12fa32fc8ed1f550cde39287c9053e16e400c85550aa61e8c39988bf0fee1b3436a877719ae0cdc93a8408866f1ac432f833725cd1c9648384bf8032525c5be429f803205445be8733053e1f2425f87f30e4a1eac36786dd188e16c47fc8d1d05351eae5be8019053e1ccc25f87250b7215543d181510eee1eac66b829724ea292c52a4cd782a2376a3d5c337047a4f12392c7f316fa006407f86370dfa0eaa25fc29f0f9216e42aa87a3117e1fdc36686d9209a33c493a94e2853f15542a987a3296a1f34a9a84bf0fee3684a82829e897f335c36a801b0eee0cec9e24019a36600642fd912680331ccc5be8f29097e46cc1cb8e4d225622fc39287ab00323f6c85741d783ae1b82857c087156e44ea7edc70307550066242802d279a1e3c7ed8019237139367948b7d23664ed455bc5ef05a512fe2f791b30e6612fc24088db8bf64fc225fce4d09263ca41cb82d323662df446d87f10fe6457cad587030982154425f48db9e5239349538b7d2a66165445f90af084211f486b89f9156e236c8668fdf9fbe184c85f4e4d9e52471a5d9d1b51c9a2adc5d98ec49c9b393454e90bea397213ca178504a38f2df416993b5236546fe9a48218a37b39347ef51bb8f165d028dcc48525c146d67ef8bb31f9941565109054a36717bc794899723632f34b5051af830a3b728cbc18b1f55464e06780d51aed463e8c7840a9e5349345be83e90f923ca26b8c0d901be034c6b84f29aa661d8645f87611e51464618d8030a31f5df4207515fa2be56aa8c5c087074a0592762cec51f9945fe7e691759bca05ec775512b890a1afc11e959a9e97062c84d81731e9535068958d411de205b475351578e060a043705149826204ec78e5139a4fa44c62a984c29cb3036c72c4b7da1f22df2895cd4102ce05fc7bf4d419a823d4a6cbc1890316365a894c16f02e23742857cecd18c21fda84bc8bf1e513d1e82a903d217e42bc84b8f47026a037c49b51179e8e3c5439a8f3a9f971cd48444c1f983e3f2a852cafd06cd002606880089f4b0e3c1a14b7d8bde42945be82d30b96485c4cb9116887f10fc7bf4a1d8eea28741a181169b5336a40c68fa4a247427c551816d1e11445e36886d72c92363e6c78d431f5543ae7ec906d02d63dfa86dd53d0662082a01fc0eb007d2df62f78b7ca19f436c7a98f11034e3eca5bed0cf214a05442e092e3212a554c5be83f507fe3ca25bec5ef16f9439e2aa8d9aa1cb370c6f787351bc92df68678733214a434484a8b7d0aaa1ebc6cd4f29a6923ca286dd0db1ee2066c77f50db832a4b7a77ac06900ca17022bccef51d9d13de27b8578a1af18849f150d18902187c67785c09deb3bd439a8eea8327064c73750cf8bde429416985cb132e127c05389109f2b1e4c19c87cc9e1342ec81c873521992b06560909f1f2a36a43e480351e113b96144911295b33b9456c8e2703323bfa861c4810a912df639986390c6e374c5be4ad98326064470b4911979a24424b6cad912d942961f490a4922324447ec50a58f461fdc851c6d70b95427e8a38f98a13705fc0c2816d1d3d3a4e15d836686670ccc9734dff8ce60db26e6cf0d036238ca004c1350011363e6c78e931b9a05a47b54d8f82d606146c74dcb830a060c6e54d099a125b9a6bad2af1fd1)) (q (ReplayFast.packedGroup 6 0x2d4cb9f80a312b255bc352807f070e0562786d717165d1836a2294d90ea514e629c860c9c6717fc39083aa9887310c6444e1d8bfe03fc42795b302ca536404688b098672c346194d518b9e2f125c9ce1d20d92d0e5a18b92938338cc80b46158f0a1562062cd51018a3c32306c9c10c2a182c30690b093833f3c7eb86091f9114e67e389c08a6714e4299807ea0ab01ecbad501d84a600c230ad0b90c2a430280bcfd9218a182c8654fe39c4a171a7abccd51b553b1e07f96ea96872d0c7ea860f1f9927067ab89c11fa138ce7198ec69f8f180c30386051f8d3d5e308861321653b1e7ee8611218d38ce30186071fa9387683586111f5537ee71a81b11e1d37de37b91c89b771b4436b87549ae70e3403f4ce999d23c326a5c281298a12d43704d1f9a9638ca5f2cbe50a1e3002377cd1f07ba1bba6b7cdf71ae60a9c1558d6e9ae736ec6b94df79bee05bc6fd82a7055638726fdce2105523d5a6fbcdf71d8e0aa46fd4ad5864e09ac56a4fdb9f225e8a7e9c003095a129463c4a778daa1b3c53b874e9f9717741ee943b21d24daa061c0e7018539a63f5891b17f62e7c5b6943b1601384e709819b033239a2709cf2b033e384a7dec7210a153e4e10d89349f23121424087569e8f000c235845f1a911fb691387ec85fb013c02a850285e742aca0a901c85db0bb4179807e85ef0bdc17e807e9a3f2a341ed8a7e9757421c7d9860d20f92d4e37a96b0953f43a43e54763860e1e74a67464b8c962d12377c3df165516c654b850f153d0e6638b86ef049650ec1cc92270ec64a4a175cbab15920f645a9420b84160bac31b86390e660ffc2d892791a3e30f2792d27f056d3c6e22580309c73123c2634b0d9c723d1c28a8bb88b533e448ba42eb9ed2082c1fa83ff1e362c3490c920505d616a278dc20b1e4a3b941fa84031e363e4c2bf857d13f2439c54e917e9f271de454e8fcd1bca060c85d45a98b5216b4aa14cb19d0a42ac85d84d319613e4630692629e7f06548434ba7974e3cfc7e6860721793cfe30286131fb93c9610584031e3643e4bbe84c30aa646c23d6c7ad0ff13bbe7928eef1e7e06647414f1b8b5a082c2408f1b07ea0ffc079905a9e37082c240857f0e663bae46c93f29dcf1dbc1b44ec3835a38b271cc51b1e8d36d680b82a70556391a6adc1b5036e385a410c87f104134b67718dd702de3dc21a4c3491d9d31b66368d2d034e06ac70b4d2d9c4e06c477f4c6d9cde3cbc0d28f70888b105422f844498d708f4147833294d7146c5354c2d913a11123accc6d18d61d640ce8d5a802f059c00b49e782de2a8a4c7d753159523b648584431065222e114822f1b6a0d2c7f1486381f2263a325cc39173e2db44458c2c8417082c2d58d1f0c6e18e43998c3d24f1082e39985ab041623b424289e71a5a218c3e8931712a24d5c3d8878f21ce4cc42b08777279a4efc325816501260a6c78d4c479bca062477548638b8e15f439985ab0416121447689e71a5a0fdc3e8931700c64d5c873878f0e66218c2b093bf0b961ddc7da849f188d279e95193170d8123b610585ab0e66279c4768e391eb223649da807512a24d5c3c7932c9c73171c476c57d13ce082c24285ab0e6623b471c8f59010e3b9c9e8878f0b861b0403a8fa89c7315f48738d4091db3da49f8465d91da19724f3c5ab04163e4439985c50da246c42aa89e684173e4c6968f9304163c2484f817f224615e446fd53501fe237c207420b9d863e4c2d4857d1c723c2484f91231eb2082c0bf85789c731ccc07693f11c7212f424784ed1d413eeea0391b09d871ccc7614f939f2616b44b68de322b203fc87383c10afa552a7c9cf930b5a4a627dbcd9f1b26069c6eb4f939f263c248728183213d23b647697869f271ccc7618f918afa439c8d84f87905a395272fd0851e8606c47424d9b98460daa4f3c5531b361ec44f34e2b9cbe38aa6e5c30d1b9531b60ad8c6c915f17744574ccf81a6333a655c6e9195537660a3920a931f04cc4c742bf870a0afa047c08f1bb13df609893269eb3041c8c54df5a11e37d272ac1311ca925ce115897283fb036c0fe4f07879a3c1a7a7c14d191532ee31c8cba92d701244b54f4b84a25b5a019c0d90065079611381e49723058c5c84f4797f214445e84f298746103a789cf911e2606647234f1b861a0f52777c19d0342384a63ecfcb20f905a60b6816918f93b9e3bb93cd23153b5603f8b5d19cd3a860448ea09d873da446c853e9d1708f40ee42df81e2151a05ec0d1017a48d416f4cb19bd63bc47428f431962242a6fac6db0daa141a6c5cd8b03123a2a6b6cd6d031237d26ddc2a91b753ae63c287cc94573e847cc8f111f8a3eec1158a2a9d6f171c757d12d2b753a8e3b88ea1a2ae44ea74dd0bd27c240ea726d2a3253646ea6f1cde31e1138962ff8de98932172a6f1c579031243926eecef3031237b26cbcd97217237a425390909bb73a847c382271f2537661619164995f37746574dcb9fa64b9a5e9c28f228a01d40fc4a4f97a6293a6d4d1a3234a1f9234fc84f0d3e48ca6d0c63b0c721b6c36a97849b2f365c6ec84a51bc5365e25584ad21193606611968883e707cc7de416b9b02365c6d08eb702d63a8a6d0d09b02f23a6a6cbcd811e9605f47a74d819b023abc84d8eda9b033d2c7d381671ed5354609f81331e352e266a88b891ea2) (q (ReplayFast.packedGroup 6 0x2ed46104c7d98fa40ba4f3c57913ce4392765d0851e86414481c8b651efd35be6b78ecaa08700941e6811695cb1b4436b84932c91064657281911f613bde6e68f4d036a3bda811cb071b353f5e06693969f9f0884115900e9f8f464c0668e369f5f0becb7e4fa788f2548c57e488b845a222a6dcd0231b720a5a7cbc22b045a410a0f9c84f03e639b276cc23b03ed36c603d80730a8d22066be88811b6116c676c85b09edf18dc3c793cc9a6f3dbc73581a71c2928b669b8251298d1ab61158a2c8d571ab4355807e9e7f3cfc7ee4f6f835639aa791c6d10dae1d4a64acc9515112b960c88ae49cd739ac7b781a51e5939a62ad847b262138ce83e860f21091eae3d487ab0f9d322623f8afc901332240ca880899133dbc0cf8e22832306447c48efd03463be2079c0f30e9a3222709c6d30db21d4a6e6c1a9035e3c1266acf531c6e06ac7d94191832a0644796419ba10e066c7a24c9594ea0ee45474b779c8a38020a7c97b018b053c062960e8c1b4c3c018414f829e03143064ac59cd63cb40cc8fb0829f053c06285c6883f2ddc8b6440781ee48ea0a7c14f018a101c2e288d90932422c5a78bf72179101e062814f0b8a1b5c2038c951f8e171424c8b4f11b2586c562841f04b132563c98c0d8aba2fe607f954a969f1f746068ab50bc22fe2562c6d70da21854a1794d92981107e61c8ab31cd22e7a203c5c511b23352062c0c526b60314203841e9083247445d891f24825cba2bbc68d12e1101e64a80c59c4a03142bb8ac502c24c1c7ae83e12bca101c1c092c31af115de062857726c6554c03995ab1af115de0a78b4f018a15dc1f08d1d156515de2bb884094b32c041de8b9e908317fc26688411f9e2acc1c0830d001634748b680ff193e3f5c0b280271c661bc452c8410818b0314a2e8ac4818b2d3c0a780c49a3b384c6e68fae818b517406285778206554c68e40c5a8ba056c2e885ff018a41e42bb4841a0d23e9c0a08840818b3c8ca2e840705ce0312791d45d02b60f9c0628577870215da062c4cd02b603144208577061a45b407f8e5d993e0602420cfa71e4639747cb80cf1082072283cc2e707ce103282dc6810f792d3e5a78e2499ab0bec66a4fe387022f460f5800a969f2f440c08b4e9faf1e4c5148381001615643d493bf04b20604b5f44b989725e325b6c1831f5515de5598c0b173e2db461c8b450f3e15da5e8d05b1fae3f8cb158793261e41e22fac5f517a13f8e0438c9f2cb203fc7f1505b9fae423482d508f8f525692846d5ab00e658acae3842b20f32694885505b9fae053cad5807326c64cd47e7865f156539a61ee8e689faf517464f80ff0e7d3f3e5b68b0107722e7a78cc285080d39a63cb8e6892c303cc4b04e1d826e38726a1c0ed1a865802780d13507a6010270ec1431e0135ce09f81331e3125864b0903f1a874bdc9ea4d27885e3f225c9d0c51e8615ac8554ae59ea2069c787452b87b6494220fd7510b950bce87c96ba829f2d0c0a7852b2116172a0a7cb43029e590c5c981819a8606040c28dea829f51741798b9302fa03fc8a988e1029e571c1c6841f08f652548b8441f87f2327c14b417d8e7e3f640be8ef085e70bcc9ad82f3083e2b925adc76b2b5d2b9664a853895b72b6c57283bf16b5325689a91a721b21e2c8e68e1d0ab1107e69382f3080e03cc295908b1f9e35cc0b18161075a00c4b0d841f0bfe4fcc94f86ff0ed61dbc64a967f060535ceb2c8d729f9f349c179852b2116441c380876b0ede17149a5907920b5349e1f08d269ae744d48d3878b29b21562693c52b21161714b2c83e70a56422c179913520f2349c7e786ff19de5364ae342f385e62d0a562d335011a35ca179c40b0a56422c69383e107ce0bcc2088fd713821bec83c8fce85e70f9c1f08d270a56270420885d120f217fc0798303158a3444273823900160bca845c493093214fa7e7c3ab2bb23f3a5cac3bb1729349e693840aa0f313b42ff505bacb25764b7581031b35349e6938b42a0371cbc69b501781fe517464f4d279a4e1c0c4e084110bfe13b41d580f305ea148c08180ff02b25512495c92b2f413a2e07693b49a4f14ac67784111a4e571a5f2d3d70b952d2e03b976a961b2c345f246ef8f5224d2361c21706cd0bae37782ea8cf7119484c44cb9d16132a179c40b07ae03cc16b850d163629547dc82ef0fa619ec5c982f30d86443a420d0c910811b0e5a5891f117a30f436142f3900606f4179901b0c224aea71ec1431c793c2e09a8f0a96972d2c8eb4fd7958a4fca295c52b168518368ef910a8a5718344e085ff0a5e14ac1f08fd68aef0c1c2bb4fe387023f8220fc47b08ea107a7ebcfc908153f3ebb386e09f930e1c1c2807e8c1b2d0c30688d90a4e17fa306c60d16853f1e378878f2dd603fc2ae4d7382ca03fc6bc460d8c1a35cc17889c11fc61d143a585c32bb229f4131802b2dd535ce7f189c11f8e1e4c2ac855d08f604542ff852f1ae610427e3c5ff0a565964208915326211a963528a8f07be2cba352c3dd2f650b3e36982ce8c1b183437b82fb0bfe1a923dec79728361ef266ac6f70dae12749eb8dab0a26335403995e92a6215642ad876b0f260cfc08b4f578ef61ef24acc7930ab91a962e285390dae3d5c9eb460d85f61bdc24c91e90e423f8cb2c96152dd6040c07f855b0aba1e3c306914d0a4e) (ReplayFast.packedGroup 6 0x21c08d800527e212044b7400582362fdc20784110d46449c60f895d1d1a327c00f8f59010e170cb2c85ff072e2f3c2d683d504ca0a3c874915f048a4ed4989820b0afa15ec9e88f6f1d822d2c4458e290009091614780a313c6213412287311d464df2122c729058e091208dcbf7081e10442ff86a315a2590c13280ed251e3a2c37a84a11a2e1ccc64f801f12ba449cb2c8563072e16b46a58c930a661d0410d915f1c7e457c7608e8d05ca28ac002886f023620c474b91bd02492b4664f802b12ba3d64b2c85ff0eae51341ea8ad12c523e442be957706d92fde3518d40979f1e2c75f91cc909b3b340518eaa808f2094694400585ca49ac437884d009a011c0028e511c1637f2546c57f12692746237846d1ced16b62d681588d4752bc35189d1151a5de4a4b91592cb2170c07f807b12f60594046809308220edc6b983d517ee37dc6778b43179e10d437e901b1e76192a5fbc07b1ae617fc82a8ad117ed35ce3c592a325b92fde5a18ab317ee3b125e7cd57179d2b46a2683d50dee468cadb4a8d9bd235cc0a68117004a00b46658063171a1a8ca5785ff151a0f9c6cd4a8d829a045c0808025005600b46658063262e52bc6cd8d190f6a2c441fb811d2bf60db42c8878f151a52943208adf1ff6133c8388ad120c135ce3518a50828305046b98f0b1f3d38ee1ea8d8e93a343e4bbc949722b203fcafc929b13a129fe56c81bd15921e5c53f49d1882201e40b283d5004e07ec05046a39e9e3e9c8bb91d708220a0414a86a3236647444e886391e7617fc3d890e71c753dde013802b2ee2029a79dc63909324de271dcf4f2aaa52bc29f8ad916862aca4e8cf4f2366103c1f38e3a90c72b6429f85ff153a158c7bb8fcd1e7639ec431911113a138ee7d38e3b09323e9c2e551db8ac617fa351cfa722ee3d3c2088281081e46cc1f391d11f4e45dca5791db1a321a8c38e91e9298a589a8edcfa722ee52bc71d8d1923d1475e88d9176a3a301d403c94f0a393366c2ff51b39f4e43e28bbd0f921913e9e07f8c9e9c7717fca5787b51c7616440a89217023938eea578e3b236645dc03d80731f4d471e22a85ff0b2246cc3b896aca377082c00c51b981de332a802c289200a0f528dacda313cd2b6e50c837093cf279c56d90d6a36708643da836ca35f0fdc84b51a5852e5bec14e519381d2580a730c3e9081129fe56c8a7e97bb49bc92b80a6951b04040158bdd052e57ec19f8f32820b04b4015810528a92a160d88e6094ff2b2453f8a8515ee2a32380d1190e025774044516987e635e28a4d5e72c56103494d83d49bbf08b46ef4449803e0e143da8add22d21c74224962901da3f22020d13500812cde8a48b36a00f089c11790069a97468c07684752326352a8d1c7570eaa11e48c9c71d08a9366e3da8d9a9daf1c7449a4dc7a0a23b5c0c48dc6a17f5de47a0d0bf232606340c58d8698a7314c7a0817903163a9a8cbc25525ed464e6e881891db9314e7b68edd02e641b25b7d27918a62dba74ed11b0fc21bfc74e518ba3263f1c6d7517f84b21c94b5f517582f63bb27bfd035055639ea7a0cef11efe05c483642458d6e091274bcf4102fe3a5a8b2c17f1e85457e76791579f3205fc81c4ea38f621cc4751512b95be435a890c6d324a941663908b790ea9401694d90c88c8319cc61f42298452190276fcedf20b13b462be90049b8b3b446e281892081443e850855c9ad3060c0bf8d6899a703b46694e8f8f72558a49ac7b5126904ee09d8e8ea213011c171458f8b1a163c3d8845485c70aac1714e8f826a3a3a572c6db15c92e5607487c296cf2e545b350e985020a543704f1b85fa3c6c28150a18ed6163a7d3c0a700521152769c46d08c2428275fc39722e5377e2378dde9d5300dc01c8ea89c3b3e9c33989508283050470e4e3b805e00ac22a807b022d382e9ee8e3a9b1301240238e0a9867362475f83231da52dc60ea8b70961b2c346194e51809a011c72850db88da2042649c4b51925435e86b8f6c83af511c11e86fb03ad435e8948edca16f11d4aea461b8baa186cbc146358b9e18d25afc50f2e89232e24486e711951c26344870895cf146c04d90b72c02379a56fcae715be2d7a573c3bf07762b9a80fd01f20a63a1c0048f44a1a310c42af50c981565dcc05650c1a7d20daa842c9110746467a168c72905a1217e8d8949714a112ceb83885f096541a68349084a17f37ac83681871de142e66eb908503123b8a859cc3d2c992b7e1dd83bd15bd240e3cb8af690eb01fc52988748f9f0eec486432191761df4372868d0642240a219c6fb0865042608981088ee71dcc3e750b18f161562219c4330f1e58b2857c0d32bc64e6a11ac23506e1426e346877ea133127c24e8c27006142468358f270ad241ba351c71d0f661a8caf484752b413a869f995d5081d352e28986f705123a846a58dba9f8332bc7e0508da86e0d9a6aec1511ab941e6a2e95aaa0d33ecc82f816d02fe060c7b88ee31bae54d48c7502585e6294254fc72305d2589a486c3db153e2432533c43314cd2db66e88b6d20d935fe3e58beba1d214aa5c2ca4d2a0d1cfe5f58b851b4a059c6bf417d8e7e05f4836500b9eda3eac0b6906c9dd7120477542af85560abc8054ff38da21b5c3a74d138ee61f32610c5cd1a265a024b9d0f92ba9222e4b9888b1fe608948124bb584b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104802840314a201048ac94972cb201ec04583d5058f4a6c6b9408b800a010404580ff02ca024ca4b897b22b201cc03d85c31732401420183f507fe52bc14583d1058e0d365a182d193f22aca163cea10a8e12e44ab408b85f651341ea40418082001407782c72096022a163c041000a03bc42a840507fa4c5c84b80050116579c173804101de021c06082fb04f60a1420182d71d3a170c3e88855080a0ff498b91d516de40fc14985b122fe0b443528101a0da41ac30790668117001402084031e8101060be800523625df404580a4800b00140209193058e148c961802522a643e48bb94ad014e03b48e88101003e00ac01694af232610341c38353069a0ea4afd878f16963ccc5f24523808200148c982c722a643e4aaa94af07e628ec961802b02020e1c1db8025014e03b48bb85cb0dae12646dd933914fe41a454e8f7f10c50b1e1638d40889342a499a82ca82cf3ecc77181671ee10b1e0208c9f0206041c9fd8005058e0e1e1f48900858f05f4002804108920fcc8a483f3193e007c0818523070e0e142e19659052a0f4416385ff224e1ed44fc8551014613047e4847d1cda16422a8c103262614ce1058ac6858f0a5464f801f0b8659642fb82c70146349c260452381da452c7458fc90902148c4fe44498082327c081801f27f6170cb2c8005089210340438385070e0d4c29983a92b5658ac03b86f524ae130453b91a30bfe2c442a8859087531d5c9a78bdd297a26141d445338a663a2a224c041193e170c00283f3089256acb2183d500ee44843ab92a314b511260438bdd0bfe449c2244041800a01042d694af258600ac080888907f624061c287af15b516b62d680410bf600144808911262e47541fd840105be22fc3d786bf236a1fda480c0410bf200149fd896f117e46c498b91d527c646fc3d791d911e516b6ade8041800a25cc2d68889262e4754b0183fb080203c40718041295e4b0c87c8b8d005631b44808adf1db2419c2678a7314d629ba480cdab0b95010652e91350082240252ed12b21ae34b4ae286a58d4a2e0a444c97314a116b64b980051112580c07885ac94b732eca9c488992e622245c68e3a911325cc0028a5b2586485c2e5849911123ed42ff87b5067d296e4888973800a454c4b989e788023d024b9c00522a646c24b7c3fb22d1240636089e68d47051c08240058d46428c002960707d20012026c04d00923bea351c0050d463982460d0e5031a3c22379c75722ce1d52351c0050bf21a8c6079317235d1a8e682800483fb50dca534005800a07f43518c528b631afc360827d0cd634ca13ecd85161217fa002c1fd21f200140fe83f70d4609f437985b123aa56cc98845b1a3aa4f8c3e8857f041617dc07480e3118231b487c85b08de747544b941fd84fa001435193fb03fa03a4ad695690fa21bcc480976923aa4c5c9d981fb0d8225bc52d85790316496cb5f8b7e94b706f498c96be92df41b47849318920307f400280e90fa2021c351896e8de700140fe8c9f003e03a43e888552ad2021c35183f70de50b467199080852713b416f41fd8d463d0400286a304fa07f4149965923aa0f549518901086a0b44988480395aa40023ccc60f188d0b468ea93e318e62f3a149cf410b86131cb2c91d505a20a4ca99931085a3131c8ea80e30fa24c42149c3f70b86131cb2c91d5262242e41db91d527c6082c2bd857d0ac617dc0de82eb06d6094499c82d1060a1c1c40187990526311c5868aab234216c62d88aae8527397c65841fd84fa00148ea93170d4657545b182df131613b414981fd1e810a4e52d93fb0e065bac0838f4114b6453c98b83f705260d9a4f1d0c51bce06247764293a93e086213ec005052609f44aec0e9209516b66dd85ca84fb513414986a304fa16b4895484d804e07da325cb7d1afa05dc74f45ad84fa36ac14985ca84fb0a4c002931707aa2974804827d23d2172c87c8dbb05a7415494c429385a6327c083801f000a56b407487d110aa55a49fd85c32cb2475498b85ad1826192c13f82931bee1c748e3464b800a0b4cad68c9f262e16b408380e90fa22154ab4808727f659648ea95dd0c951bce9f48fee8c972f747d785ff238e1ed46ff8d848b5b327c00f80e910aa56b4043965907ee2f748e442d385a61a8c7a042d385a600148ea931707ee0f5495186f315c61dac3b7847f0eaa1d5c38e86bc88ff475498b8b6306d50b4e00286a305a61bdc8ea93172c4e44843ab871d053655d435e86510ac10b4e35182d31e810ea658885fe85a700144c591d5262e2d8c2e18a5d2c2a1a8c1fb82d30bfe3b5c1fb929900ca475498b8b6314ba1bdcb2c95d91b350b4eb2c914d1cd1001600286a3236109167e08caf1d6606246d340c5a62211fc2ad400597ee00142fb86a3193e007c06295ab05a6053c0fed1cd07a90316351800517ee031424c85f704ca10441db828f05020f4414a8f3b16de457c99a90e92cce13e427681fd193e00acb2c8245058f4ed403b82d3262109164f186b71c52192c5a1909504320ea48598fde818b327c00f85f70e420b1c12295ab2c860b4c65983d501890916163872109321bdc8748244858f000c2108e31276a3a2caaa80771a56346a122c721193e041c00f8087093217dc0a782d3072e4ed48a8919b0a4e4804ba58cd927a1046e87c9554800b1a8c8d88bf70d46) (ReplayFast.packedGroup 6 0x22435983f30eea1b3c36a83f50ea200143aa8c4b19ce554c9d740ab861a45e42d883668113001462f808907ee02ac45f8401000a4c5c9a489bd0f5e1a8a2d6ca212a3d02ae0558e24846b3dec79e9081209e2d9481b40ab811200141e08793132e02ac5cc855c8157001404489970f2602ac19a855c815700141e080890b86265c2ff965923aa303c05595ad08061e4c3bb8743067a33fc66585590b5a08d432c8cd911611966b468659086916b6b2c85ad0e0d1d0e00287930e7b265c2ae470788fe0d32327d40d27ca5832307d37b1ef917d63a18748811302240559024898345cc2e04235846a254213ec135027e3c42044c0050946001462f860f000a0f045cc83cf04fa1e4c19a8777280e170c7d38339011217fc89c84c109721562260c4c316162d0c919866f0f3109f60028c5f0c1e501c00283c11f4e2e6419e8335067202241e780ab063e17fc266864f04fa0fd44fc85511bd641447a18fd91d0a4004aaf88212a3509f6a0385c32cb23e9c0028793066e103c13e84c116862acc3cc88fb0ab217d459986e10e0e2e7c5808bf11815130619b85ff000a1e4c2a981511aba355c39e88b11456287488a8f3b20222ed40e18a9684fb0d7c2ff940701fe00143c9831f09da130427383ab0ab24ffc3cc827d0aa235440e192d284fb37ac82890c504fa43323ccc25915664aecbe088fb237a060c4bb464f8bfe00141e0860f01fe059400e85c327f62e64044879318ea1bc43278a7d2e96213c3cc464f8bfe00141e093fb0c1e03fc0b2801d011231d419a8b990c9d1e666ae85588c9f17fc00287930eee170cb2c864f2e965a143ab464facb216b4002879309821562307c005070202ac8d88d41000a0f0404393fb2c563d641a389dd17a516c63d99671068d16b637886f5279e53643ab44c1a2e649f213ec0351c7908d6337827c811302ac11a86d90da65a0c87c80ab046a1b6436996831a864c1c04486df000a0f043c993fb02ca130413193cd26921b7c36c87b519b214142ff447f8db21b4c7634235a1f600141e086d90da657640b280bb81fe46c2055c3cd000b02ec05587750dba001411a83b308fe590c36a86cf2bce18e431b95ab00ea01dc35e87532eea1db494f85918c6e18e48599278846b02ac2c880bb0dba1dd40029207260e1dc436a87750c7218f429483a32efa21ac11a459187860012224cfcf1b31067e1df8a88832b33540cf81951c4d02ae055844921fa0012055c0050786112405d90f9015609848d64579ac863a2c12a93d48a673c240c585788893001405d844928ba56b223fd45d0009112605d800508920f14a2e83e12bce1032224c44908fe02ec002945d07c2579cad59643081a2acc0398077168614cc2e045239d3206647024449800a0f8405d945d2bce10341e2918f22a6590c99a89f92a660d54224915f168636d45a2447f81760014a2e95bd2c56579cad596430dea01dc03a8063224236ec3aa8757069a1c7435e87b51722193c26043eb81de0c0a1a6d1e70bfd02ee05d920900090b8e39086e109c61d5211ac23506d502ee05d82d12ef20e5a168d4c912f50aaea6589fa852703c48a5421986ce528410c40bb817642fc05d814383022db205dc2d1000a0e8c05d80e30fa237642009779074a430205dc34d05a21004201931723aa5de400283a3078602ec45f83eb0d7e050c14982ab27d2156c3fb872b230259bc2ae8c0f0f1e3e4c70781ff1572371c71489e3188e1e6459b85231ae22042155cf09037a371c4f187b921990a4e00284010746050c8ea977905264fa43fb4143a3aa00141d183a508fd02ee1a682d10802100c98b91d52ef200141d183a5074e0f0c85c8dc706be16444f181430b5a02ec623879908da09643dc82ab0bfe15742b1878f0b421b040ff88c9111640f46568dee85575de486085f7181d02ee0a1835f1de237ac81c8e85217600dc79b822b055611b48fe80bb05c62324266851523b616822d6d5d505be123c25c855a8b23475423fd53327c615f41b5434dab7a0b44201931723aa0d34af98853292256ec27f90d50de50d360028c2f05a2100420183c3262e4754bbc8005074a0d3438e87210bfe11fc9f4855b0aba46043c785910d7a2d8c3ab447f931645cc3c78fda869b170cbbc800507460e941d3969b069a4fa423f855a8aa32acc2e78a9888ff1bc47ad884f069a5de498b81ff1572170c39991d508fe1bcc8e5827d0bfe21542b180cb2172371c4f1835f1442050c2a88c470f32436a2a8d703207242ec76982e28a4732940c48ee90ad63a621a6d31723aa0014a99898b29421bca168c005069a0e8c1e191b1295e45648a9949700f201cc20783030a463a4c5a183c505a1148e03c80730606019403d800502c2058c9f9914b2bf22924943966c869b170c8d8949722a652bc00283a3074e0f1420782f12bca29f41a643d1870e467c0cf81b11b1634721c3cd1f1ad235b2045c027003a009412b8c74808324dc697400580820f44045838722ee00148dc8d8e87a30e1c045804122b2525cbbc8fa72cb201ec1638adf16d90e1e020800505f20f441c390f9014e541c7bb802515dd0f46020808b000a0be466583871b1d0ea68258d8e870f010400282f919960bec04580ff22b2525c7d396590b86059403d897b058e024c1c38b430e4a2db21c3c5470a9212e4b0c408b800a)) (q (ReplayFast.packedGroup 6 0x222600195ca90d7000cb33486380065852410c0032bf52026001935e89cb000c27242b780060ada2c2c0030b090b0600182c08fff000cacf47dd800644323ccc00326691dde001940a8947000c25147758006456a19fc003067d1dce00193d48ee3000c8cd476d8006499a3a8c00322e50eae00183aa8dc3000c370474980061dda3a1c00328d11b76385871118991b6e36986d90e9d1b56391974e833f067c53a46cf8006267a351c4992cc519661e089ae8c7b1c44342947c8c770f741ef8b2c8c732eb41de8b168c6f0c341b645b196ee59522d7d205000603947924591874627e22bcc08d2805159e5ab83d9175d0dfe0c8837f1dee3e2477c452983463bda284c5090a5206bc0d181b71c3114a628488091ea206ac71a45098a1214a47618f4c8a53065c0d08e208a1320247d8435d80060d72264c003270d10b63b78772832b0f5c0ca43a9960e366a1cbc15b1a6d071e25581c686ff065c6e6409981323f1a1bdc13506f50b461e68fe283f315a44b541c781b227a20e2c0d313e103f62318a42809700bc216404599e205aa020cb071b01003e1ee8ccc800725ec001800f02aa010494c4003800601146504003801e25ec0aa8041253201040078d61072e000c2108d471e9e3f4c2844045808225ec00784c90fa10106020800f000610846a3862512f501066b0800f00061b54367897b0c4a01043a7837f0a11010607e86390c6e1adc0078625090a29da007c0fd0006108431b86390c7a012c033805300aa16c40078dcf19da28bc2d781f92232291a007c04b00a603f42d8800308420ea44bd8ef50ac601140e386390c6e1a8c1688a5711261284028800f0a5201540c281c501120102168c5cf0b21071e0258051001e03f42d8805500a6000c2108cc31a9204cc0e384a114ae224c49b41c7809603f41d4897b1dea158c02285290ba2018c00e80a70af1011607e85b100aa3d1c028800f00a60114001803b197e342c6a28d5f0266088c20a8663185a2002025c0030842071c0258a56838f0ea46b0839701fa1b6ca7681c718ce06341688cde838f0ea46b081c7072e53b42b386070af303f40c2818318e2022463f4567875203f400186db0cb212b40c28c7105a302242e241c7838e2a9c67641c781fa25ec1cb83a9038e49f42648f692de5071e4bd8d610752071c676897b0c7608f431b80fd0c721214a9c80031ac233942528d0107521b743ba86cf0ace315c14d8aed05a218141a1808919d5071e553863b047a086c31b80fd0c721214a9c86b70e6634042b381c70c26060c63c41c78dba1b3c14d8fd3038e000c01d89cf15da060c6538c79027e119c51e85788acf03f431c86370ace1ada32cc0fd04b218dc31c8bc90d0a2f2a31dc0fd163d164607e86370c7227844ec868513a9142607e865924f10ea61d4897b0c3e48921d4c97b0c7218ec2c883a91ac2000c2108d470daa1b3c2848ced19ca12943a7865981fa18e431b8a4f17aa44cc5ed4509838e0ea46b0800306fe180436a86cf0e9e000c2108d3f1a8e03f431b86391ace354c52780fd000618dc31c84a50af22f545ed88b7226622542848d48875303f44bd8d01075116462d38ba48af312942904567a42e000c2108d470daa5aec9da80eb099257a2294c0fd0b62015402980510ee218dc31c87ff1dea159c5078a051412282c3428d631b9d132607e8abc875303f436a86370d9e18e43aa86b686ff12946a943458b6a073a10ec065043905a603480630a8103f62bc897b01fa055494c897b01fa05542bc93450daa1b3c3aa80fd12f615e431b86390eda4c5c6e9924281fb03f40a180fd06fe1dd41a2816912323e920b4c39701fa05a41bf94b300ce021c29480ed0daa1b748a0927b2a0a34621bfccc719890d161cb816901da03f4a7c83a881fb1b6c1a2837f01fa17121bfc39712f60d14a6483390b2218e431d85790b562e94a79800f000605a432c845f067a0c7c21086db0d9e13243db87710c6e3e544938c430e660dfc6ed8db7190a060c637465996d2338a1bfc0030076203443f837f1a1e329c935434592f60e5c90b9259292d05a64bd8169068a241ca644345872e05a4483865882d325ec36a816925520d142bc85ab1b421f746b2416992f61f24936897b072e1d0ca6486cf02a212142bc87710daa554c0898169176237d42ff87f70e921d540a183a302ca0074529474992f61f247fc93ae8e87196400184210db6044c6a38ca30b95196636d94f90b9515e62da87710eda48b20b4c1691971130603480630a910aae0818c9e82af56f40ab800518be38920abc2ab098200143c9938702ae170c99a8005061e02243c985ff0e422e142bc8659029d055e0448005135e0c3c3c9815689830aac0438089000a1e4c0b296591f4e007c1898fe102af157466d81570981002e8bc800b06ce1ecca5f4707877a2a3a359c38100151a8e12c8a1b0d0a287a32cd1731aba5d2c2ff42ab8112050a07ec2ab01fa25ea2d8c06900ce5f320b4c16919a2060c63245918b22337409a8cb48b2304cc09f8cb6811316c400283cf0b2202222d8c5b10cb215fc04480050f2633ca2d8c0890d6616c400286a30cb11ace67c8b0319e91a8eaa983cd0ee21dd431b8d088cb302243b885b12b6a00122d8c00501121b3c36a83f50ea21d5462584830b6201d41e68003084217dc61b85408b63) (ReplayFast.packedGroup 6 0x6246e1812f102a40ec3138d592066169c97241dda25a40e405c8e4f001a40c405f90350c02154c81b86270b0a370c25581c5206617ac97240b98f3252440468dc3125e02e4767400d880e3b3c00687991b8602e60c49038801b02fc81a84071d9e04c426b81dd08ce00ec02486011c9e1aec28e8f49116e22cc45a821b104e225440d8f7d0852108c18f81e1001a3fb405c93f90366370c256903a89af1334add8e4f09aa40ec81c81891b8612b60978814880f10840a6840720761884ae34407817e40d40ee84670c02174475b8e4f0d7606cc26a954c83bb128425381f8817f18043118625207640dc81c81370ad207748188469080e21c47678f63017e48ec0089573094212b40fcd5691b85077681c81dd1d9e05cc7b188230312370a0eec4d70836188c08c81dd1a6a56343d891f683bb03c40a681191c9e057c26b80f1029a39b410d841b00aa11ec81c8625206e188c81d80ff2ef2208c6e18035019a07e4238903d27fe17f464484e9112600c45ae882103ba19bc36f922108ad208e25d956889af188c81d8625206e15a409b90390c0240cc23184071d9e02fc75b8e4f2476168426b8011180a230a05fc1b30352393c7b194912b7602fc49744078ad2101c0d981891045237e3078f98905b139c97248238a26370a307d0390382457c0c2816d030640b47b188df1b8516963cc8dc2869f0d3c76745138f32393a193c0ed0976144a001c6f7000504be0a99027028e3c540aa9037029a3b3c03c80e91c9e04bc81a8623207606cc2b4860f12160c9c4178fed104a2132097c0790c02051c78a8155206e05347678153025e03a472786bb08da16948198d550ad623b47d69569094207122d2d0371d9e11b435d8037204e3c541af836f1fda213441185a5105a12849da8fad16e521367be8d29063e40b48a2828f109916962369027105220ac45c91fd114a1484224822f0b4a1ccc81e87b71c390dbe07b836f064e577a40ac5851d9e00dc07486bb06be40e40e78621206e11b4571818b204e40b49478fed144217a61938cbc8b0b053407489730f32073c78a8e4f0c02057cbbc95ad2ad23e9c3c984a109262364896830f0c46188481a97ab206e16140e2903282bf40e47278f15039e3d8c7d6817901f2020c816840107ee409c08f8835106621fc40f815f0c46188481a90370d7654b423693a306de40cc81e85fd1fd9057e78a902f1ec603e4813811f1066207c4178815106a21fc04190392076057c2f490350c4a40dc9d1903d090642922f4c5e907b6333a571d039031610048164add8486291256dce851ce239ec2338d2293a7274c70a4ad59bda36bc3058de685db1c8c5b582ed0ea92b460e681cb00fd1fde29e94de8f57014456c45bd8b7a16d41c4805100a61eaa396c72d0fed21b60d8886d2a5d2af62db85b314a52aae86f92cb14a52a4e93489d48c1f183c4854a718b3229c24b8c05124ed23f61e0910a907b0f9c52143a1849a0f6489b883d07411ca637396688d871a6492494a52b3919e639482170cf24e54361824308f223f40a98a4501c60b2a491cad11246096ca338bc492472e1c4b88bc715260f745558bc3178a2af45b0930b244e248c853944d17812b4659a8abd16c22f143c08bc315a24d6c5c34ad192e2240c5e34abd8f1a2f124b8cbc5243e25c2555cc8f12e325c45e24aa7879a2a769a98973137925c64b8911b15d525c654e8bc10f022f0c4db8bc704ca1ba45539343079e5d543668bbd0d1a25c45c383bd0d6641c4604979d2f9e1ada4b8c68d0f2e45f418783d712e2429a553c9b7178e2a745e0870b0f022f0c5dd879716c200141df8a930bba2afc83783c5170d2a763c08bc3177626dc5e3976d16c22a4c3c591c126ba2e1c7e58aea936f1e044db8a97800a5e22048d2fb0122032253fcb6b14a61d5253ed5f9209a4eca53bcdd702ea3dc2539c38100151f7e6da902e8fb71e2c3ed86d10fbe16dc9ad83cf2b66172c8ac8e4c94df171436885c7292e03fc876954a94d706340c2965294bb05340a3910e933f4ac4292848f134e141c5bc91630db2267c766425784ae4072221c0d309a6110a52dcf3f1f05295ea5585030e4e2e92527d5ab1a9928f651e806c8a53421c7d9819d1e5d0dfe3cc919e83230644294837e949308c41b6409f98464f1404f829a892f125cbd6803094872a7c1dcc86325022b721ccc3b90731024604886e0947b4b3432e4a2facb25b62164d2a105920b12515c35d0ef128a64b9891081173ca420840038006022a3a3c0030e8d17d600185f4943f000c669434d80060d320fec00303f92876001969488ff000c23f41578006055a171c00305c5075e00181d69437000cb4d4a0b80063b42504c003257927f6001948e823b000c08e44b9800612e24b0c00312c127ee001903e93e3000c8f449e9800637da4f1c0031451278600190e693b3000cb7549d5800650224e7c0031f7526be0018d8289ef000c27b499f80063efa4cdc0031e690a4600182909317000c80c497b80064552162c00305890a1e00182868f8f000c3e349778006266a25bc003096d25ce001940692df000c97f40c38006030a39bc0030e6d25ae0018c5e8a27000c289434f80060d3a4abc003270524de00195cc924f000c5884907800631d2480c0032385232600191dc9163000cb56489380065762445c0032d55))) (q (q (ReplayFast.packedGroup 6 0x47f207cce7b00a2014c1b983671c2e015473a8e47044204d41af803b01f20dec43e9593023f244c35d83fd1c6d03e601d80551cea39ec23080511c2e0dcc029836d061a391c1108135003a008c1af80f9064639048c18dcb1e6e1aec1428d7681f3015473a8415007611843b780531c8e08840288e17026a019c1af8e6301ea39049e28f3118d618fc35d8d771016129c21240f580ca007c33a40f380a2385c02a8e750ad63a041b980530f520db418a871f0ede1f34186830506ce0f5c2b88e870ade15cc09a8e4700c600740108c971936187c07a88e7218603cc3a387412ab6091c9308e4103a203e440982070546098c13281e506520c8c44240f9844204d443b837c81eb015473a80511c2e15ac74080650ac615c4743861f24ca1edc0298e47094203d472b8135044203e4738845f082a108c44c887f06f903e625d85531d0a35dc0c48e0481eb158c2b58e810f924992061c4f925c9020604095ad05e502060a680e9039e020473d86230f850206381850d0102505a055c40106d502060a680e9039e25cc70b86010aa6155c740813708da02ac08b808101ea4db42d040aba02e0f347318e8502f2389a040c9731c2e158c074814d022e00b400f80252ace029c0408e87133e15a42b88e812ab239d2040c4a10e0618042b180e906be18843118e810ab239ec09b856b085e11b473a807f14aa114c3bb821b0d76133413f8f4900723902023c7991b1d00363078f990242011c0408fad01c600346658799069102063078f99207202047278799011a52446e1892f01f1020681c80470c1e3e640908f15001a06c481783f7205a062c0c68ecf1e9e370a023c60f1f32048478a81e1206e04dc024800d008e3b3c0a68f4f19964a646e180cb01c640d401a8e4f08da02048168401204e02acbbc81171ec600b407a8fd7023e3a3c2668d55106640f4afa84490be502ae18f833d0b5902063078f99001a011c7678f4f1b86063481c4047810240b402381871b85011e040902d0c1e3e6400681211e2a464c81380f7023e011c41740818c1e3e640908f1501ee00dc006931703c240dc20083f7204e3a3c08f8b07207a20d4417883310fe20949018fed03e601cc42680370c1e3e64006840107ee048458381e1206e3c5407b90271d1e40f408f8833106a21fc9018fed03e6228408593171b8607e481a80811c9e030c1a440818c1e3e640908f1501ee409c817811f1066207c085800d01020334436955f1366403c26682a303aa36c411887410ce25b94055949c8187183c7cc800d080204841fb91d5262e078481b8f15018613c4af9928109d6133481d858d052240cc2b4833308c6111c536849b0cc2026ca4390311356248a0fcc60f1f32100409090271e2a03dc08f883510fe480c7f68833103e078481b8e8f207a00dc09b804908da03648fe844903aa07e4727816f1ec656eca48872f0586126443582910c9a45ba0fcc0812a5a26cc81982a30c8107ce40f860f1f3200348ea931702423c540f09037026e012494c81cf253a40d406580e31b8611b472791fd010254b44d9844920660a8c0ea864083c340e40f081f30c1e10047cc41e183e6183c7cc800d205a06340f041f38c1e3e640aa800d03e640b40e780e9031a370a0f9c60f1f3200348ea81f903e6183c7cc815507ee2c1c03f957901e2370c81a86052076183c7cc8121001a05dc0c480891ec63b3ca0e977883f3183c7cc800d262d07ce3078f9902aa00340f99299206907ce286860f1f32055400681cf01d2370c2558189152a44c476741e1a326370a0eec66b09f24faa0afc3350e9104fe68b94d30e420c9a09ec4ef018504e623685e8824340e400681471916370c4b980f983123b3a05cc2971b4636ac516400d8172003481b813d01f23b3a006c0b902423e6409f9027001a3c5409c834e824318842e380b9001a3c544b98ecf027a40dc2d3800d1e2a303c46f40b991be02e481b85a7017240dc310800d1e2a303c2e340b9801a3c5405c89731d9d03e600689731e2902fe2418afc817340e42ca800d1e2a05cc7b19157181e02fc31185f1017240d4add86ba817f189cb0d88d9021639a205cc00d1e2a303c2b18147020640e430086230b0e17c481a95bb1aaa231c25084ab03f1015eb2c8a572ab1003646f80bf206a003435d84bf0b49003630080bf001a40e402b90370c4e077476780b9206a11b409b8f6301f2046491d8fad024212ac2d24121918e13348938120817340d47b180b9024305dc6e140b98ad640cc2b1814d1ec6046407484fb1c9e1aec7d681210942129405680b9206104862b590330ada158c2368137029a012485784cd25ca40c402e8a45207a08a47f68121045e088c813900f06763842090c049026e08a401d846d2bee017c5c088b711361ee42908945085101f6014841d1f51017603e821b08a6104c6f0405783ba3b3c0a69039001a3d8c05f90350c02188481d81771b8603a40f0903300ba015c2b1815f024255520afc11902bd048623b916b010a154c7d4405da06a13542894057835203e42f388cd119e20c445c881f0242017402b952b0a3a393c250955483c306a407c846109a215c42f388cd119e20c445c84430242393c02b958b2aa907760068f6302e640e2097c4cd2a5502e6736869f03e5003605f9035001a40c405c8e4f0d7640e489681dd1d9e) (ReplayFast.packedGroup 6 0x39e405a81a50362260c7ba8a1520f5101e02a8051023e1634214921f1426178402a8051023e1634214921f13fd0e4e2038428823f236400f801d0b8e059408f83e527d9047e0278055023e019403181cf0c4a140c1c9801d014e007c0b2886914d2355c2a98425189e0d166ee90ca823f047c896801f003a0144027875902ca101c034801700c6150c08f8393003a029c1a2855314de10945348c4f1b2d0d1600e8051009e018c053829e823f0d1403280690b82261c08f439380a2013c1c9801d00c6029c14f8a6f13c90e4e032806300aa013c0e786250a06236c4e44345802e0d141c982fd225e13021c9c051009e0d143ac89d7003e00740b280170b6a047c525818707e229045068989072627da08fc017023d0d160318065068910a66278a030bc2285a20ec1b11df90f2e02a8051094e0e0e0c68ca48567236c49e427380aa01447e18f0f1fa2271c91b41f7833a38b200bc01703ee0f14906876b0ede0f8491741f7802e5174ade827314c629a40278017185e264c38c897900a60084028806712aa0f7c1f0841d062a0dc45838a470ed61ed41b98381142626b40fb85e32fa61df448f92412da228e482d959c84e7005c02988f4802f10a400b87811326015437c8a470e2a56f4534879d12aa29a44c989c3070626b41dd890d001e17444eb8a12802f10a4029801f003a013c0338069289a270c5318993002e25e417d816512aa0574ade841d148e09cc4d6945b14721af43428ac11ec109ce531890314d1005ea2684291326135c031801d04ca44ec4e183bd049a007c027805102ca25540ae83d90796221c42e886704e6279452689ff016a0acc70f8d6b1c4209ac1fb8e1b1c320cf400b8df284e7018c00e82652276014c027809b04e635ac1548d9489af018c00e82652276270c1de8065003e045c1ea816512aa192c0ae8f6a88530f9c21444d38e163052268c05500a2431c28b90ac897f15143f344bb80c601a457886ff0a85112e02a805120ea3cb42b5907e87e30fc422544ad809e1eaa253c05500a22e4a228cd07123d0e4e05a8055009e0e4a225cc271516222a223c04f00a231b2221d07d09a641da214c053009e5b8a1c1c05300a21ea41c18636884b169c4b8432387c20c8a20ec05500a61c749ca440787ca0c543d7922e86f728a4036434f8e1a5d221a4d3e90aba156c2c5878f109d0cd6313862b2ef239a212fd10302c6058424c85f70e421bc4370896f134a097c2258497156e3ef2199c107232205920cbcfb31ee2065c8434329af2a2b1a193c79316ba1d22192c7192fa50c8e26680c912990b0e5bf86c723190ae624c96170e4224dc47142918b1a4284b8f8558850738bc7338a3284c7038c077852f0e4201d403b86f308a23382114cf2b1b1a06247484223845608bc39c41939f66064c7b8406fab7e01ba10ec0e3199505a62e5849d093e1e2c88190f928ae171c2fc892702d202c2103c7b50e9107e650d89d881f3081c9784099813205ec2e88ab303f22ad407c825901121e5cb78878b226a21045564207811247aa0fcc9b7156507ce1f088fd07024c7c1e0865904be07964b98a7283c3128c00241878b5600620bdd2f11565048660685c681f31e04559409981322aba07ac3c1061e3e92079c7870cca27849914099a89a2aca040c76b0ab1000604c8e63000238dc0c28e8480030264731806500d2019c03180811a06000472b8053080a0fec00682cb1b6a0e04a2e897f0776260204cc0011cae100471b80011cae007ca9b8e0502fe3a12040c0811c6e35dc032801f0132045c0bd8e04813300041c08e56810335dc0008e5700a6007c0408e0525860cec19c8e411cc609bc20283fb001a0b2c14b8db512b502060008e570802061c731400180a6391c0288e17026a088407980f500023814bd88e5480030264079805300a2391c1108e17026a015473a8063003a0d7c05380f90942048441a889902460004008880d084602047388e372b123922090c0f500a6014472382211c2e04d4423409981ea014c0288e470442385c1b980551cea0d7c6bb803501f2026409080d705720032090c1352a3d026601a80f500a6014472382211c2e04d41af80992a3d03e622f84631ce2154c74040f580ca007c0108067063e03d472081f701f20a3c73183250b1103e6033831f004203d472081f701e6014c0288e470442385c09a80551cea0d7c6bb803501f2381472a83251066398c141800d01ae32b4496845f1d1257b4738411f80c601a42a480b081eb0c7c07a40f9863e0872079c0511c2e015473a85711d0e15ac74080531c8e088409a80f31cf603e43108e851c6e39240bf8e050aa61f0473840f981e6047c18f80511c2e015473a856b1d02158c1b980211dea1edc3d48eb901f239c42a995ed19f903ce0288e1700aa39d42b88e870ad63a042b1806501e5047e0288e1700aa39d42b88e870ad63a042b1806501e6048473880511c2e015473a85711d0e15ac740856300a6391c110806500d20d7c73d811f0b82188456d8e37107225d2090c0511c2e015473a85711d0e15ac740856300ca0484079c61f24ca1edc079412180a2385c02a8e750ae23a1c2b58e810ac601940348e7b023e17042a986211d0a38140bf8e36823f015473a846100a2014c1b983671c2e391c110813506be1edc3d4837b06da21f41868925023e)) (q (ReplayFast.packedGroup 6 0xf3c595801916625ea489a8b28803314c42b78b270a8a2cbcbb68b2b0f26150c592859926ba0064a1c8acf15ce2c822b8c56f164e150c59285d714f11516597856f0a8a26dc59845458ade2c9c2a18b250baa14c42cc879b0f6e001453c81c3165e5134595861d0a3615122b7c5310ade17442f78b31165e51343ed878b25462cac2ac8b290842080a2b7d2f1165d150e5978543166215bc90f8b268adf18042a18b31136e2cba2a1cb2f289a150a2a2c8d91641150e2988b2b0f2e2cbc2a1891f123a490445d878b2e5e4a8c59445438a8614c43cb96d514f1150e2a28b2b0ade2c9c2988571123e150cb784571965e1e2c2988689164e158c92088eb117a5c2ca1e90ef164224248d38b2904164ad22b7ca11164515b62d394510bd644b4148854792e60d222a2d12d1645150e2ee8a788a632cb43c08b2e870f0e1c0db8dac8a5f0eec960423f97d608fa290c18b1c551476645829684a7094c18b9673053112b61c096e706ce1ed4aa94447807a1c742238075095900f638e853b0079145e890844b1869144e2ea925d2722486a27cc7af2dcd13ae2368471213913a636c86d301ce1dc212ec5d504ab44b404c423f8e325e92010c2550f2644fc12e8789293203ac11f80210b664b521c8c5b50f4a1a9c1c8979089c7586c2e385c50e92025419944d78f26156212fd0f902c647bc19940018002097a199c00106650c9e000832689a3000455544c180022af225dc00115a112de000867885db000417642578002095a24bc001092d027e000809e895b000453f44a78002308220fc001083d112e0008998888f000443a44298002299a212c0010d55103600096f8880f0004306414f8002053a17bc00105ed0fc60008aee87a7000476a43cb80023f821e4c00116e90e460008390878f00044d243938002281a17ec001147d0bbe0009578858f000449942b38002321a150c00119050a0e0008c7a84e70004ad341698002241a08fc00118c502c60008c2280ff00045df4069800214c2033c00116d501960008b5c80c7000494e405980020a8202ac0011635014e00091fe80a30004532404f80020bba018c00114a9008e0008a52804300048b8401f800200c200ec00100fd005e3b985388003007c02980b1003e000404c8a4b1292019c49e8001003a250400b894b00a6015402c401f800225543ed800112aa008c03482c6803b0154028801d003e17ac2c6401f8b4e00764fa896b00a6000402a801f003a008402780051e360aca029c06500a6007c00e8063223a0592031c11f002e018c034966b21f2150a08fc0170982019437f88a9002e130400f801d1401019e02a804f0e25014e00f8053003a28da029c01700a60194033862309760fdc3f040679462014e029911b00cb00044aa405380c6007489d8a5080030a0c02983f100ca018c00081cf023e005c00f801d00ce0bf489d830304e605a408b88090f460224206427380c6007417e913b00a60a0c0328001039e047c00f87f104e60e8c40481171af10bf6141805300ca018c00081cf003e4c0c1e1811702f9014e00080b105fa0a0c000811f002e018c029804f00ce01a42a384ed09c613044b0890107264b4418142fd8506000408f801700ca018c0338069078e541c68191970e060f2417e85468793000405843c7850601940318001039e007c1c98169022e0f04206439384e60004031828300ca073c1d1814285fb13b450f4283803e00740b28273809e01940318001039e1eaa000c273003e007402780510002059456c40018506541c034806500c6019c6818703023e000430f827305fa05f42a9941685fb09cc02780510b2209cc256428384e6007c00e804f00a22b644fc913d028505a600f801d12220a0c0b2400182d209cc02a801f003a013c0288ad925a600044fc816503320e8c47d81851e4d05a60b4811f0bd6284a141c04f00a224446bc83a307a105a6139806500c6007c00e8393050605a45ce83c92276045c488416987260a0c1e3946104e601440278a3b07ae0bf40b4811f0ba2005c50b8a0d141e26d438587972de22afc48d896717f60f4c985899c878f09cc0328063003e007405389110f1a045a141c273023e005c031801f003a013c02881650bd617b44f58a0d078e029c4e6851105060e8c4f643c7803e007443081648727047c00b806300d217b494d854285fb17bc08f4273823e1884011806904e617ac1638a1284e7158c139811f0c42019400b805500a6007c00e806700d217bc17e81652b8e0e4c97583c727d223e48ec86c10cfa0f2c1fb88f28797005c0318b0f1e82465c39884b6878f007c00e8165023e188c032811707c24bcc68a93fc87270194ae3801f003a0594011806900c6005c0278067014e4c4421a8117125e0f1c1e0830307c2102447084cf0002258c05a895a85fb047c31082fd21f2007403180a700aa014422383f7194a0f2c0bb8f6c85fb047c31084a684e717b408fc11f225a047c17e801711b2130208fc05500a2047c2c6806500c6007c00e804f080e073c3ac81650726018c0348017080e151c03281cf00aa014408f858d04e6070c502842913dd101e2128407023e1342214c11f00aa007c00e804f00a239fc4e9856b1ce606940d88f73146e112a212c40700d2005c03188d90a860154028811f0b1a007c00e804f139a27ac50689d30a22) (q (ReplayFast.packedGroup 6 0x1246298f4101d21e64ab495ad1cc6128413280d31ab21354831847709ba00c410d800d1e9202f423782a920e208dc80a40a980be05540038c8b1e81017e003817c80671e641584021806e47f400288292af5004624180a8800f00440039067029a4a640108011000e419c67f803303a218948f5909115510086008800720ce33fc078814d03a25a7475b81ce800f001c7b68011004203a406d4021800e171c83680071eda017c01080110c423d3a010c0071eda41b4010805f82ee3742010c50d0022053401087930aae045c0128fa90022053408b80251d590086286810100660044835846d000e3db40a681d11e4e008408b8a09004a020405384a10f32398c0d281c5215e3ac48314021800e044c87c80a7004e0fc2003c0112ef203fc3c9805f000e332c31080d91ba2021cab495ad1f4e101c0f5802081b3001c07f801100be5de42bc8e6301a6332c310906b08da074479381370c0241b43c98033029a012401a84ab038a418c47780d908e6156206cc01d08a6086c2668f48800f004402f906d2ef21e4c18f803303a23c9c03b80cb01de038c074800d1cc6374401a84ab01b2154c3109061132e119c3db838f208a04d4115800681b314340e88f27009241ac080813708da071483188ef08ae114c266817b1e91017e83680110a1a00cc0a681d120de181402f90910c4e2a940e780e32d39017e0088b951ba241bc83680ff2ef20744793855320c2119c0e38e6301c615e2019c01101b200cc02f84d72ef1017e06c9061006641ac23481d11e4e3db402f906f10e200cc835805f20de00440a686010c124a64833405f9eda017c06dc0db1ba100ce06c906101ba15ec83184150aaa1d442be85a703a23c9c505898b06623fec8228135044e00440e88f27009233fc7a790670066374206ec5a7002203741108e6281bb41b406c90610b4e04bc7b681e720ce129423380112ef241bc2b181d11e4e13540e390ef1ba2418c04380dc825f056c2e340d98aa607449dc81d11e4e41ac09b85630022012402f8dd1006a04bc300862320ce036486d8209080a003406d82251eda23847fd412f80be37442b18011025e072404c41e7a4260042097d06b03a23c9c0f382871eda06940978e62850f00d40e88f27026e0044024977919fe419c8dc80d921b60034104822506763fea0f3c011039333fc080412f8022038c7f440db82ee41b202fc01101d217ac66540118286036c7d5828720d605442a9906120da0724309906701da0044235845f20e224e48314011850e41ac0a881431f5641b40e4861320ce03b4240801d0436154c830803b01b6079c0e88f2702660124407805f103a226c00884a12b22108c83184132a7d0046143906b1f5641b40e4861320ce120406d81e7028600440e88f272aaa3a2ca628e63025e3db20e4c1c900220262143c1c91f5600448368611013107260a181d10f32197a0bdc22d043e41c43399014802300440a14085905a4182008c01120ce41b4317855320c212942d385b31f56021430080db03a23c9c09987990cbe05ec209841520c617b4229417b88ce108c41c8843039100468368fab0c02036c0e88f270266187c835817b02da3db43cc80871d16197cac484a120c255cc2348011247505ee06d861f20d641b47d5808503a23c9c09980490ac615ac831882d09ce11d4830845308d200bc20988ef0f261e143c7817b1eda3a2c8a99159094214d482280791bc21b040fd900682f705b47d540db9f5641bc14681d11e4e3eac837819d01b605ea06ec5812c360c9a06dc0db01fe402a06dc0db0b66054408b961b0286402c04380650c5a03b41c6801c81b718ac0e88f271f5641bc0ce817a810b0374042906681ab154c0be40cf81aa0a1c6e8408581b6035406782b7205a3744731852501090ade06d80d5019e40b46e88e632aaa343425a84bd056d0a36303906c84f744a47b6422181c61f420e8c22103a225cc60781471e82025e0748097191508864b98c528413411411382211ff5079e06e80d5019e419c6e894e11cc507464b9817c81c31edc18f8004815304dc2b5906120e2119401a8049015240b40e88427112e224444d889d088a126c33086630d16133480a80e100bd0746024907120c215ac09b80a9205a1654232803503a2227446185a32d7e1a4c40080d5080a3eaa0e8c0a9205a119401a84450936198433186850d0e133480a936901c354440668e628153119401a80d7045a202c4009369107222742138685088902169bb8265010a0384054827b051a3fec2728d0d057a0a8c17482bb20e232743fa901520c2418c0e881e710920822143c0dd01b6033c833902d1cc655549838703096a09ec27282b71a1908868228221045608bc80a902d20e25cf41438313022645b220dc46308d2418c20d9060871b0e34baf83428b5b021449445a58482014a2c8cee11d4a069c74a418bae1a05fc0c58fa28b1b16342c8819d034236343cc8e0c8b232b143cc8dd48b1b3ec47828da503661e647164589857657922c3ce6b0b0b16140d681a91c19161671081b31df114c63c7853089c325ac27045778f065e020c3c187266515ce6c98d77033236ba2b8c6e50aed0d2614894af06910cd62f594572c360cd22b7c3670a874b6c1b445318f661f721e7d6ef07ba1fb200cc5710a8a150c59285310ade2c9c2cc8b2f2eda) (ReplayFast.packedGroup 6 0x1f6c3c692a3171a42c4ad984350f1601ec23e91590ab9002699980f3013e03cc4fe878107aa0022079c11d0f26518c079411d8d5227f41c487a90f020f9c41e811b07aa4d9c08e8b14819b0f5406640f3a64a03ca063c0c70e421dc204fc1d70dee27f41c486a90f52006cade9333267e5e444ab80bd063249bc2ff8a2f04ae027a0ebc3890f521ad475c40098712006c20885bd262e47544fe878102aa1f44177929901964484b698adf001107463c99243264a0a8c35080f3871e1e4c3d4830d01e62a4c52440f38f5203ca0e4c76f1a2501c61e680708317062c76f41c7a10a35e20e2c48f0971038627f80e082f70fa44cd41718ef626fa037c89300dd04fe3d984b6827b055452e411d82a20472097c46309d5048e1f484f882371024003840a821b035c3564105911a0c82080c9e120e5038607284f681bb16ac3e340bd8b7216ec00e401b87121ea42684007880a03bc0038ccb00360ff45ad87d10ab9020684c85cc80ab0f741ef8544803703bc003885480170b1c02a8626800f002c20180bd23d6001c17a80cc800f12ec2d9800701ba100c8f580bd001602040e580ef080a0ff40808cdb0ab64fa45ad85a51cda10bc0828c0f28fe038433b8025014e006a06cc6a501b1040625d85b301ba156c25d85b3001610bc19a40e195be4e0486b400781ba002c040840507fa08e400384bb0b660384069836921a24f12070c23106960754218869d1e6503760058081039610141fe94af022e0afc5ad908c81b730cc67d40d99ee205c477140d38ed63b9a05ec0810396100c20283fd239e0c541d780bd07d65b142a182be817b100c88586d307fa0c541d783ad0102072c20282ff088e02f4b668368819b2b7c00840bda5b61eccb1a40a98c76159a003c00b0102072c201840507fa1dac3da87b30f5e08c41b392db28fe43f40159605220e0a1400386a51a59002e2028403001602a404083fd0d6612b40ea81e4815331cc8b6400b880610149a881cb080a02a41fe82f5080602043c982d1095a07f400540a981de072c1fe80a9017a3ee425640bd8152100c21886b307fa45bc25640a9880610141a08dc1062210c425d40818396013c2d980cd07fa100c05e962105ce101406980a90c7202040c6817901b2036cad6897c81b743e4bc540d98b661e4c07785a50ab102061fe8403017a588406682e701a618e40e5804f0b661e4c077840520a243143dc90cd0b4a4e7c69280810ffe56d2069c1cb009e16cc07784052f221f4c2d28080819f1c1c53a40cd880647aa05ec40323d60b9c20180a91eba2b7a054c4030021018603083bd174102165d483bd162501f655181791e1100ce08d803280e31acc1c08f1880bf169c148405d85764812019c03314a1016e27882c509d21392019c033007d00de2428afc8067038c665966b24fe172a010c1db0c8100460048007019e3eaa003c0090062001c0088e6301a603348338dd10042188c09f855a80430024008805b006241ac0e88f27000e3b7407b813120de4244b4e8071106e229483686030b4100463cc80071e810026004803102020024018906b00fa001c0be80090c0200dc008906308ea00c483581d11e4e001c76e80f70262012407882930a821bd425080210ac6165c97284532bfa13cc83084130e3a01746f084230dc2007444d815310564114086822b045e0c7c92d902d20e209dc0eb4021801218040089063052603c4018906b03a23c9c0038edd01ee04c402480bd0042580c822822b045e40b43a69070802300dc0088e6300121804018906b03a23c9c0038edd01ee04c402484630ad61f8c837802100be03c4019906105a61284b06864f10720c7c46280050f6e168a01bc01103a200c48358f270152418c2b584cd1cc6001c76e808511da197c078969d0012180407b81310092008401990610936227c44e88251186043407085a2804300dc9b487b7004102a6004803120d6139c03e4085801200c4835859701790046018906b0012004403ed06f0c0641b2019c47b00f9004600480310066418c008810080fb086c104815300390046018906b03a23c9c30084ef224e04f46e8847b002100ce0048601006611d409e4033801200c40804009806241ac00381d11e4e0364848856b20c601f40048033000e3b7427d885304f501f6018906b03a23c9c2b590632122158c23684690109002606c856300620744848805f1cc641ac793856b20c6001c76e8131006e0124054904506de3fec00481a51eda3d04ab495ad12321284381827f001a30ec8ae822b25ca2e0483096bf1bc2104cb094009800e3b740e88f270262036473185630062424402f80a9208a0dbc7fd906b0ad6418c01b80490132188c6298f4101d255a4ad689190e0609fc0068c3b22ba08ac00492e51702405403e8ecd0eea5afa054c03120d6074479380d90ad6418c84880071dba04c401b8153015202643118f4120ce03a41fd8add20be1014838800d0e6a08b488440a983a23c9c0d880a881b302f4018906b03a23c9c0038edd026216847c388c2817b00c483581d11e4e001c76e80f7026211b423484710836419c830907102fa112c091882f104a02f492d8f7c817b39f47a040a987f6417a042c08520cd00c602f80a903a2001c31080312d3a1e647a0403181521884837862520ce055430081d11e4e001c76e8131006e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d32184c09f062a0c244ab8b548613027c0f98a810bc65bc448f891d248223ac45e809f28ba2b4c374870b044622ec3cf8991131a1f5c58e877d06ee426c5a48531169a1a24333964f0aca5d1c3dd830927bd07e60fc8cd684df0c541f6836a84db57ccadd862e806700cc21f407d80fa3a9c0c48d9e84d7027c1358c390bae3072135c09f0bba178c605426984d609b46df82691b6509b6137826d1fcd09ae7fb902904d63722164c60b22e9016e02d82c88643022446c4317915e2d3a188c49f093a02c43a442cd82960b32180c3e901bb0e243d493331d7203743b042ff8f521e4c4b58a9328390bc64fc92bf219d0ba61fb801085c3001484342d38a2a24aa168c30707ba0e6a167c38102350b363d489d4801718b43138dbb1fe6055400542c78f3e177c26942c5816e171215fc75708f219cc11b95f50de600bcabb42bda7d6116429d8756856f027c56540578a4a5144b35883b0bda3abc4d380570c4d0ac61ef845106490abe1c0830d0f660f9cb324285850a2982153c317020e01fa0cdc2a703363f72153c1b503463c42151c48301e20072150c0d105c10a76183877d0ed10a661cb8587083a388a149d55326a5057e3c9815e85230f8408d428d81e21d1c24c96f2813f4a6c04f42878712046a05fc2cb1c0602fc49f427b804a559a139d6e91fe9095e003800c81cf17542cc978e818f4a0407388c9018d08b61578e43054e392a0cac79915b1011e0238ad8832706540c9421f845a087c8104243974e18b404c40f992e6350204bcc0f028e025a06cc2f72c4d017e2d385eb0a8e017a011c153004502e63998db080df1cbc037849680fb05dc0b98d8680cf16140da81b7035e381a031c8d92621009e013902a80b31b3416740279b7a062476440238046009cad69569070a018c02c842f0e06505a02cc023004e322cab4838500d1009e011977913cd008e05c8799017203a403383c9089610040038023004e488caee8ecd2701009e00383fb00b20b2c05c80e901b210041d8802704e5016601180b901d2019c56e83850896036420083fb0762001c5b88a1904e62b7caee93d726721414352825716cd008e0338401004603e46294023817203a406c840107f60ec4003802300220b2c013c6a50fbe3c32011c3fb017203a403383c908960e14031802311d21abc36b81fb004e3ea2011c3fb017222fc07480670792008c1c280590d6e19442ac406781b202e401183850802464c0038067080203a41fd83b100f908ee1659527059903661c28401226a036203ec01100fa4c62033c0e900d2029c012811718a5008e05c91930802001c01187572e22019c9c0823b2e49008e05c800701d21004121844b084a0f246dd802281b302e40748401234e036483280a6804703a47d48023004e4e040fd972481b3100400380b9234e4e0438080a68173100400883fb080243f406c80b9070a001c13d8da31e02488c3528a7684f7100487e8b8d15bd02e600380b91346436456f40d9880243f41fd800704e6036405c91eb15bd03661fd80e3039e09ec13984010182009408b90fd23d6036213dd3490f5e597c9bf4273880200420fccc591fe20cac820419da47a3a6c0de4115a16e142c29f41119dde29ac715410facaa39146f8819d0b610116284809880473b34139401b8036001c022810f008a0bfc088815100460e4c08a41118222001c8d84115890a3fcc2e2411186020bec889913b092a0114af3801b000e1724087c4c102ad011617d82ff0602006c003811502ae18bc3a585350a7658043a28067008a1034088810f04f60bfc003801b022a055c317806705f61d2c29a96010e8a0114088810f078227645284045800e011448883ff02b2040c2e181f884f7102c1d58d8e8223001c00d811502ae18bc29d8301081a0bfc03387450a6a0becb00874b289a044413d83ab12f627641d3811a84f7001c6c783f107ea28941ea411585e20c0400d800723da18ac4e087c30b8a09ec24c8115069202645a78dad295e28f208ac5c506021e4c2ac855d022a008c2d2847b1fe509ee0ab88d884ef006c20740af81fe3e9c51340a3829a001cbbc8c8b2b5a55a45ca8621014502ae05780ab18c231cc3b685610f260012055c277015e47542ad931705de001c6308c730b8a171c271876d0f261e3c36080ab1e820f0c7da93fb1e6509de2ad8155015e4a64003825f9b761712057c55b0b4e1884b0d8c610b8e303c2e2849f015e0fdc2009022815f156c629862111b255a47a040ab815631a413b40ab815e31a405540af8ab618942d3862118c2097c46c93811aae248c271961b225a3adc057955911b62a442f18bb88157156c2d386211902318463988d9019a4e047a0803f0746303c05542778ab631cc6308c81019a1db41ca8155000e003498b91d52532265c00282ef0ac2130c6ab8f410f1e100410581ff1b8e09dc77888031bd509de12f85c51b76166a12fcef31bba05ccad68f8284af110c737422f8b6a18ba06fc0df01ae3792110c7c50df629f210dc1db13b908260ed92a481471e4c98787930146095c089855c81471c0c14c829d03e2028c15041fd8a32547a0f5c6572549079e28684d9086e5b7a0f2c25f0ed9076e24984290b7657e20ebcc8907920db208ec1cb039a001c212875681f30d5c19f92c281e72d0c3178098813f1e048f583c501f2) (ReplayFast.packedGroup 6 0x1a3410197a9020a5d1c3f2864508d2167c2a58519044a3782195c38d0efa4ba2192c5ff08a2026422585d30a2a1ccc46c853f21790c4e0ad848c861710b424281c88337066c2944303959230642f08c0085e70fbca3a42dd80360c0a072c05d01ca0aec11980152a310b6e52880f9260e2b62161c30d0f520e249ed82a986560db2089c01f02260f2a120c017134108fe3bd86850a2502ce47588bd0cce593c10082d7008502a620382b7048251740548aa70f5e0fa4161947504b200140e187fd084e10bc1dd8b048153090420382b7015251743728405084e11140ae945b05862bdc3ce823f081102a61208733056e101ca2e80a90626004416e82db05ae1014213815d07760b0ca2d8381134210440e080b3081211e435b8ab11f0a0aa4a488e888167077c222824d0fae11ac38787330f6608fcb5781bb123e246c490842f2482219cb1b8bfb107e1c9c928867f0ebe0c2c10086450c920ad4340868f082e02cc9ac84290bc648440dc423f8eca1e7c11f82f308510c4ea2e870f076e0f341618405084e23fc007815d0f3a10a488f840905e717442f28015085d0906120844282db060c0b68dd72efa3dc2158c3f5001909061798405080e1c3c16c82650dd20ac425c831307b6090442c88f72e0a1cec218850d064a0964008800d0112001c1fa8baa864b0adc4a3945108510c4e21382b1880e0f840f982b707be0ac412c85dd05c10ac620381f3056e0f7c1f082b1085217ac84385e50bd6441421742b18e660adc1ef82c304921c3c16c86e90562178c3cf97d305c236a48c4891f085e1a04100885d27965c1c24a92b108610bce25183e928ea00149f64241849a0f6c38c87e8845f17749c5421f8f1e1b0a0d2c2b7080611f4228840b08961e4457f82a3254a0d42097c7af0e59013e027840e815f2744057812f216906168238e5703623c72099c6d30da24f642fa9404821317ac00241018d024612068c313021100ee01680250256408a00ec01d00ee053401d81cd0b8100ee00e80e901e2154c261855501de1ea46ab810113c2262c099400b8c4a188400585c480533e0c7a281a51d0d00766658007003a188446c401d803a55a40148cca803b1f4440c862104be05343e885b3003a154c40c80d1007608f414b8d570267133c19f403b9032034401d8f0921ca0634008403b8fa2154c3108819007603fcaa583950b36365c1b54117823603f61c0802281a31f443108325007756143e84039807e09046a04029822e171c0148039002206140bc82411ea500e6aa995551dca137456c82f30b960a3c14a82810dae2b9450f87f700ea18bc11785530aaa4c149ab9123080500a6aa995551e8610fc23d84dd1fb204ccaaa8e851dca00340688601007603b430f9601014e43141478029200255c401c822501fa42aa01dcfd91dca0034aaa835f0c0242ec31785530aaa2784849803b08ce24c4828833921920a3c3d9835727ee087c42244dda70203a40a69043014d11ee875824181d2412209ecf831dfe06cc71341178b4e17ac646862b01e258049d5813d014e00a401281170f26156423d94d9003a28d412083cd285501f64b9803f80fa00fa0fbc1b303ed135e8968d7489ab05441c944d392e63472268d3450a39027e04f8bee819b027c066419f813e067a260c09f1a41018604f8060819f027c0674329813e0ca225ec09f17ad12e604f8638896f027c56f44b5813e1b72256c09f1e1912ae04f8550894b027c5b3449b813e2d7a24bc09f1705125604f90b2891f027c64a4483813e2962240c09f2631021604f808488fb027c4c74479813e30f223bc09f0e4911d604f97bc88e7027c98a4471813e254a237c09f129d11ae04f8a5e88cb027c612445f813e3122228c09f1551112e04f8aa0888f027c5404445813e3112221c09f162d10c604f8be6885f027c6014429813e306a213c09f1759109604f8c308847027c5cb441d813e2dea20dc09f1871105604f8acc8827027c5cf440d813e2a3a205c09f1585102604f8c50880f027c5aa4405813e3172201c09f158d0ff604f8b5887d7027c60e43d5813e31521e4c09f182d0f1604f8c40877f027c5ff43bd813e2d421d8c09f17d10ebe04f8c5a875b027c58c43ab813e2ea21cdc09f18990e5e04f83d4871b027c544436f813e2eda1b5c09f17c50d4604f8a988693027c5c74341813e2f7a19fc09f15e50cee04f8ad2866b027c57d4331813e29d2196c09f16010c7604f8b1285f7027c38242a3813e2aea13fc09f17b107c687d91aa832f0c7400f414f9e42415c0d88e5a815f11bc238867a8103065c52d81a3035e3d4a038c12b0b9a587c0404017879a4d4c00b86f72b7a1b641a683cd23320bec36b8da31f4e173200bc3cd236e0f340f89353002e0534b1482a31f5d005e1e682fb002e36ac9a980090dee02bc0ab85cc802f0f3403882fb26a60a4cade81f503e2002437b827f1f4e543c1a687590132278c3d995bf002e1d4c93e814e802f1af4a748077002e029a038d3532c120f9c7a7807086570d44aa9935084533cac7968331065a2364ab48d8d0452063419543318b1a3cac0c18f04816f171405b92be865b019c77c879902ee3632195cf1f064b03fcbbc83c12a950c260aa80368033027c3858b3d15022c742f1800f003251744fe830915a62d541df877d065a4e845a486890a62)) (q (ReplayFast.packedGroup 6 0x43406193c913b234cc33090f50d3619541cb84b706b62ae40138dc502763e5c793814f071a12ac0fc414f9b12053c34b8a8520b9043600e849901fa1414af78727021a1bba0c3c00b008217ec71240f3801603cc4cb410d87ee3d02079c785059a423a050c31710c9010600589970f0a1ea42714037a10e3a1c0d88f448017001c07e81550c4a18840e680370b6a169c2d9801d097602ac00580f3021a0fdc0c386b100720c2411e90ff08561adc0d280a1008106967fa80cc830f586caa587c30b8a00946f186d10dbe0f4c11e829b072d04363e18f4081e7169c00e81cd0c4203cc3e1834481e700dc2d3801d0b6612ec08680f305d251d2086c4811e0e0212079d12d01e504160db8e26806f169c01b40f581ea378a01bc10507ee51740e68315149e04141fb80fd003a001c1ca81cd0c4218940aa803f181e0d9c01b83450eae378c2cd410581fa0a4207ad5ab0d6103ce314830281e30acc067c0f1019d03be08084148093012401a81350219033e07780e320b102f607c90ce80bf1edc01e404f8f2618bc2ac811d000e56cca228756807b013c25082b7225a017c2288101082a1f5c22584890e2e46a448f80bd007a1bdc378833105461c6c31884471e06276c206403d817a1c742288101082a112c8d4891d1176247c42d891b0e2e122404f87970fae00f406782a30c621bac3bd90dd048e1b8424e845301ea1d3c3aa86810f76165400380f281eb040420a87170fae18c48d4891b09121bac86e891d1176247c42d924108de11c428684d909b610e4b6f877b0f2e1ccc340874d0f7a1eecb93800d0456167c13382a50541033e08084150e2e512c34c81e6817b11440808415089646a448f88eb10b6246c38b8489013e1f5c20586331922271422086850cd21a0428684df05461b6c7f986f10dc21e3c4af87232156111c25482ac809f0adc1a886f50a6a124ca28968d282e0ae422884210896013c0f582a2809f040420a91a9123e23ac920877b2f76102c38e94832eca27ec3408643066100c61dd838c805b4ccc0168031009e0eec4fe840c805b013c6478099005a4ccc08084150b5611443cf85d5017a0f0c20687cf07ce111a05ec45100120cc404c83d70202105420197830562246c1948bfb07c6061a027c02d071a013c22381d1017a0f3419482b0817b0e34027844703a24ccc0188105127602f406780f504720a140a140bd85ea0be405e4105991e0e34027844703a2100c1c78793013200b41eb9333000e05548ea87d12532003407180e906520a5c0fa82a30dca0414340868303921f3420587a727a504166d58da302021054082844b0a0e174449584c70a360d42027c3e7005b27f42069333020210541c4811b076e16ac228879f005a1dbc182830b03920b343408367046e013c9d68446809f080499983890b56114400484030202105410b840b122a467448e9783013216fc25d804e805b4ccc1c485ab0f52521cb1e802d004a0694193838c834b040420a93330712046c2d594872a5206949d284510f3e0edc3d48009121a111c10b820f03c2507c15141e18c7e374c75c41a58ba2438404f4187a8761032082c5d905a5040608288bd0202100c0c381a505464a44225872904420d420c3c10108062e8c04c9291089614540d282a3030e0fa408288bd10b64d24223870f0d0211f4b4c8851086e174426c86c5069e0ca4a2d8004834b061c15b83e90f5e2e8c04c8105117a040420196612d66112a082c10517460262082c1e10202100c0d2851508961cac3008887040607f41eb88e90209080e20684bd07762a9c1c641fda692111c206824d073a056cb7f41e18202100c0d28515100e112a0d2c1e1110e069420681fd08a2174c3d79441089507f69a4844712d60e341dd96cb07d20c4a0d2c1e10ba2243c3d78809071a23641a8810108064d24223870f07ca4cacb598851056e069423e844b08161df4a3e96410e5107863009349088e040420181e1081a1ebc404838d07ca5acc22581e506a212ac259945d0661079640488d903ca00120f0d349088e09343ec860111ae040420181e10c2e16540fe82b72e4611442fc966f11b210dc1a88f69089614fc6a788f083fb165499941e183c2061e08081870805078615b890f0202100c2e78351232a11443b392a5054504160f0848a82031ccc23a409b88960c94300847108de1054228809f0f3e04141a886e7091214440fe838d02020adc3be89bb115a0b1c48f891d0816229c42d88bd1176196c39489df08721a04151809b0b2a1efc498810baf5e187c3108fcc81371e3c439877d0a221b9c2ac855d0842042c25784b1031a026c198940103be0cbc3d9830510410406225810506a2105422883250f0a04020fec4150f2607f4080c5b50a2246a44e2891f081622f43d281010e5107f62888489056e22b469c840a820b1054228879f013e11bc238844b0e1a041418f8203056e26ec48f891d117a22ec11192a705461b9434681fc8447080c15b84510896105404f89bb123e247445d88bd020a0c7c192879f08de11c4386868125d60a8c37281fdaf523d5cba3859f0b3a088c0fe4203882a1144192820308950416192841508a2027c2258105040746a448f88eb0722102c648979f0d024a9c1514105871a1284228879f0fae11c415b877d1376247c48e9241117a22ec19582a30dca) (q (ReplayFast.packedGroup 6 0x1f3c20e87cb12362fec02180ad0d6634e411840d380960ebc1e485d50c02003c1de83e1062a07cc20183df12ae0b82025c7af13c60fa4a3a804a8087010c1d783e928ea048c025c0dd152d010e1e480430bc6100a021c3c90f3e003c1de804b0cc2034c20e84030f9e4d541ef83ab123e0f84a2e88f50086490442e831d037a1dacb6883c505c2003c1de80e128ba0c7412488f507c203941b3838522a6008c07486fb2c56071a074c473063a58bc0ef8c1125d60daa072d55326c601e4039828281c323d418a945d07c228948d686d30db258cc03a83851a9a1dc41b395530e7e001c6b740d38096198400783bd0e320f243cf840303e64d541d5891f1236057455f8d7f248223ac5fd831d0ebe02b44d0945b0586077c1e28495037a1914b93823f2f76191c371836b084a0efc210943280970e6c3d983c90f3e003c1de840326aa246c5fd80430756012c18683812dce02b4154404b87361ecc02183ab001e0ef41e4879f0f9e1072021c00f077a100c1ef83e1062a23cc1b4837121c61004aa98166801f0f2420180d3083a03841d785e30f3e010c1d583dd001e0e6cb64831d25de5bba007c403083a1c440074043879203841d780d307ce276ca2e921504b605840b189fd01ca010c10782130096007a021d21502c651747ae83e70086001c1ff94a306ce554c8d8404387ce48541e480d313b6096c0b1839b00860b2cb1f823b0e5e5b1c03b8073077e11648ac84410489039618e84030bc61074072834b250e5bd40ff40e5878a078c1cd81bd092a1adc11f96d12006109446e85ed11a25eec1df40e181a60f9c3fd888328ea0012069c3e701a60ebc4de87fb110651d4044829281a70f24157839b0f4207cc1d5838108060f9c2f183dd096a1fbc48d8bfb023602b61e689170639021629d862e80c3394c78b81991f3900c606983f5000e03846c785ad02d60044042806107c22684a578ad900621032030c0eb00360fa41fa83d705ae4bdc05690ff00c20f8c1d982dd061e113a069c3f5000e03846c7801b07ce034a042c3f5000e03846c785ad02d60fe4936955315b200b2030c4c1010a12e47f2806081c30fd4003817d07c203fc1fa8011000e3972069c2390509030e2918eba814b046c020840e813b047c1fb912480bb3adc10e40558eae1f4c0ce404581c615340604041813a0104044805d008a01041ff83f5000e01549368e252efa2f344e78b9913f1015602e8007008a01547ec81c30835015602e804107ea001c04e80a5072e0b9c145828900aa3ecc8cf806f02da134a052c3f505fe0224020409d808202064fe808880df03842d7405d80ba00b415b405d80ba0102022c041008a01763db8088808b0fd409795bd07ea011418082b7037a46ecb03804107ea001c366872b12ee27e40c996a5020604b46d88b4280a327e4a998192808b0fd445f83ff04b2026447487a30e5605ec02285ab2376404c6038b4118522fcc22080b51cca27f41ec8b9a808b1e8c87b4041af12006c020805d014212642e6804500820144003952926c614e446c8cee80bb01040288045000e0174a9489c080bb554c0038b8880a30fd4003819b00820ffc1b3823300a23c447d08fdd026a028424c84cd0b9a5df42c48daf1c6e557c40e883116e6049475d856900de3f52028c00707ea0ffc022805d1a820d9c11989c102a2014202ec3ff07ea0d9c11980070336011402e89c100df1354121405d800e0114bbe805d1dd616a202ecad5059236b2028c9c107262e9a022c04500820fd40038099033602649b18080808b0fd400380450296066c04c404580360144022807307fe0fd400380990102066c3bc8145011a5794acb82bb01a60c8424c855f0e6e33bc66c850080a301cc1fa8007013202049578778808b0ffc21687d3008a0ffc21687d3000e0fd413b807300f627f41c59781290e1e0c08193bb2f3619b46889549135d011604c800707ea0ffc13b804503221ea41b48127283e228c02e93bb051609e410a805080830fd402083ff00de1734b6c849f075101be02083ff07ea2d6c153820680830ffc1fa804100de1ed400380990ef2023407280d30e6d01be3da812902560fd42e28007093e127400f89c1174e08341c94041800e173424f80a5145100ee46a88bb02e20f52013c01d0016001c07e815507ee16ac94c81cf262e038c01382630076095c0378089127e01048438e871e8a06c480f406f927e17441b380418eae24d415f86710b2500ee00e857f000e0554005929904be009e005801d02aa073c07192990416010401385830a06236c1df40278082002c07e8007003a0fdc98b8155039e038c01385ab04ae082c074929906ce02744d180e90f6a09bc8bc813f042600ec2c9839712a201bc8c08e111e9502761b38563126a1ec42c9867329422ecc175907d1e5e375c7719089026203dc01a8dde8083002c00e85ab0111009eb6087ad117e2a3200ec00b132e010400e83010bfd007600589970f0a0b343db8155039e03a40719299003a001c07e80f30f521b3c06184a103b638e40ec8397096e009c6e2813b04560df47938879102e2094086809d031222047be409d9bf235f475e809c821b3b6c0fc8f7c8187061c079800b132e255c18c816501261e1400e80410ac259643678499059a1edc0aa81cf01d2038c06593172532001c07e900d0c7e) (ReplayFast.packedGroup 6 0xb415b80ef225a026425580e6813f5cdc042c085081a02c448d8bfb123a1144077802d056e1e5c3eb809f0efa0c1c1dd8af70a5e0e7c22383d70d92092c19896c90816159434081d104ce0a9204fc0b11242201448e88bb0d96247c475845101de00b415b879708e211bc1c68d3908161c4404f9161120a112c21d825d225a026411f85990a260a8c3ad875d04124adc2ba84ab097e5e6430c409f8162021469c840b061a1e4c206891f10ba00b415b868103a21a141518a35034a0cc425e81df049630441064085a8ba02c4042809f08160c5448f88eb10b6114401682b7066202cc0f186810d0a0a8c094805f0132076c22586b9041b086c1a841db88a200b415b80990b3203bc20587110f2e04ec24c86e103b612ac25f850d003608320edc01b03b5078e8b0844b005a0adc077912d0132144c3be819f83e60e32059c40b117a23ac01682b72e3a0744374844b1956111c1f6872f0165027e04f80ee810b03bc042809f84ba027a042c1f307c202c401682b708a224741c6877d117604040cf837318ee0264042805e833f00b415b8451123a0e343be80ef13b6111c38c87b3062a22ec3cb8369042a087c3df87bd0b3e51741c680ef0e32247c42e802d056e1f5c2388331033e085c151869303c5085e198838d0f66085a10fc38d01de276c22387190f66247c42e802d056e1f5c238837506ee5174198819f03c60a8c10bc433043e5c1c1a841e38492247c42e9241123618c437681e3098a1dfc87990dd04e21a4420b8de0816303bc01682b70f2e02c4206821724361f9c205871913b6111a10bc0ef08a246a412e844a816303bc22891a908960ab4058825d01de00b415b87972d9e111c1ca921b042e102cb64848e855b03bc22891a908960c1c1c6825d042f03bc01682b70f2e5b3c223921b055e102a058c45101de00b415b8797275a46a4223844b0e5e0ab415a83d704ba486c20587b3042e435422680b084bb114412e80ee856b03bc12e82b4816323cc058809305a90ab607784512352112c159921b055a102a15ac0ef005a4dac15b42b38ba24382156c2af2d920e540664085a25a026a00cc7330031003e042800e80bf017c007404f809e003a078c0f1001d033e067800e807b00f400742a991ca003a10fc21f001d0906120800e854f575c00741338266003a00bc017001d0a9636a800e854348fc007428d851a003a148c2bd001d0a2e15f800e8513145c00741158e66045205fc0bf001d031e063800e81b3036400740098012003a08ec11d001d0a16b48800e85075b6c00740018002003a13cc2ed001d09de399975884eb290c007401b8036003a137c275001d099e1dc800e84c72a7c00740038006003a12fd68f001d0916379800e84870d34007415782ae003a11dc2e3001d08e682c800e84671ccc16f4231af2e003a111d5a1001d08867f9800e84271ccc70e420f9e46003a106ce13001d081e39984ca840730bc00741ff9b76003a0fec733169507e6543800e83ef27c400741eb93d2003a0f3cfbd001d078617b800e83b72d4c00741d98e6657520e8c73308f907263998d7a80d701ac00741bf85fa003a0dec73312a106c639988a2834b5674007419d8e6613820cdd4b9001d065e9a7800e83132594007416982d2003a0c3d701001d05eeb90800e82e322c4007416dad0e003a0b3c863001d057eb14800e82ab1ccc9df4151911e003a0a7c7330d7d051634c800e827f1c8c007413b8e42003a098c71d001d04be37b800e82571bd400741298de2003a093c7330e6104963998548824714d4007411f8a4e003a086c7330d8103f639986b681ef14f400740f38e660bea074c753001d03963ab800e8033006407280e91ed229ea074c4e10031039606e83fc8033039400781f30031039606e8a83167e175c2f08b47225a2cea070c31b032d037607083ef01b9038607082f30f5e0f9400287f881c31ebc1f2936f25e5018eb0d8062810b16cc04240d3836a07da05ac77b0c7902b60af8db881232d6c2ae40718bae4bb2021c4110062046a007c00f0806010c038842523ca0ebc2f280d280e3010c201800f0bba176c1d784f5077d010e007896b00e217dc1df85eb0806010c1de8425001e02443a180048087003c4b5841d00e217dc1df8043075e100c056945d2d920eac2408763073502b6038800f12d617ac0028043075e17dc1df871708061d0c18e80e5083902461d5848115f101c605683bf00860ebc2018071077a02441d58a2302c60c8a048c403015a0efc03883bd016a003c4b5841d00860ebc183809102ba09341ef8d7f037e1e5c3ea4091801e25ac20e8403015a0efc03883bd016a109404885cd02b6070c1d040918da21b5c249908b0122126c73c4071801e25ac20e8043075e02b41df840301c2173490a849307560dac1ee8399063a17343da83e72d9201c469840e1801e25ac20e8043075e02b41df87170806038418e82c501cb0f3c1d540e1a8ba100c02183af07560f740ad800f12d61074b64839b1992246c5fd848105a102b67b4800e80874794007c00f077a012c1d787190792100c2f1879f07be1fbc48f8867015a1094021820101ca0eaca2e831d0492038415a40e5801e0ef402583af0792100c2f1879f015a109402182012286038605a80d3a25a0efa056c403001e0ef402583af079217543cf80d30756)))) (q (q (ReplayFast.packedGroup 6 0x10a202cc05b00c600ccbbc93fb1d5e001c1fb81cb039a004425b825103120164ab48ae52a8e1c0c2e28623282e57b42994059a6760a5cb7080588107117457e4079a22e01540da807880d708e4a558727029d018e02d806b004e00ccbbc808323aa018a041c05b00d6009c01997790106189cb2c85c5092639a2041c03300b601ac0139779004617ac607809080f331f4072406391f20224031406b80b6008c08d405b80b600cc0358d7922a6010a035c0331f4e016c0be406987d2125a030d19f1b5a01840da81a3255a017e6c58ce880b7017c8d88033292e01a4317803300d244b48ac807908fe525ca57805b00be0e5c9fd800104ee1c0cafc81fb13723d2c01882f080d300cc034915900e601ec23f949700b6001430a806b01720714092406b806601a40028785292e185402080ff02ca02548ac807b08fe017c1cb9659098e10d437e829b2a62461a034cbf9006501861c3919e80b7017c02d94af2361016e00d8397025e017c019800100b6454c1f9827507a2023495f81510181016e030805f003600cc1cb840f00b60cdc09782652cb24fec000835f10be15cc8d897c111f6050401a915901fe11fc115818300f627640b4926b1faa04c423184551f89018600d800c80b704bc02d826302be04ec95f405f80665df4006800100660e5c155879905020a5403583f3010619744bd8f5927f6018402f886b1e7613b42f6914701121ea461f836c80bf00040199659072e0aac3cc8281052a01ac1f9865d12f61fcc034805f0bd655c4aac862e80bf017c044406980c20004019839705561e64140829500d619744bd87f300d202242ff820b13e501a6030800100660e5c155879905025df414a8fa700d60fcc041865d12f63d643f983e7024e1ecc1b6866d0422427c745861f02b201a2030c00100660e5c155879905025df414a8fa700d60fcc041828f0cba25ec132823b0262002400285eb052201840918e8a80c33aa46ed8f391d1a307c172926b10de21ec04284611d6a01849018f8c810b3e6c7c591e31d65020e0008083033200cc1559165006600047d382ab0f32030a041c00100663e9c1558799010605fc06140838f323a12035c0330f32000415589f8807b034c0d181b71c1100ce01e803300d652bc0ca800080d700cc6a0403d8066294201cd08703563a1a019c5c7007a00cc1fb81cd000200e47f48c6c807352bc87c8038807b00cc002803d0011017e93685fe807b008c00280270fa6475498b803d0aee330201ec0270f4a43da019c011007a0edc0008c53295e00cc0bc818d12ba367a01ec3b71b1e0edc000879902d652bc56c402d875a0b641fe401384a2098c0b8828d033500060428001033a00b401e8001810a03bc01682b70002026464c8f6908950006009840d033e000404f801b00be1a04072405f81060cc4009840d123e4904042877f0135000601682b7013e017c058809f005a01ac22380830662006c009840d07c20c7c0028001224a0c7c55b9643045a52945f640018132027c009840d123a22ec48f88eb010a1ed401682b7000203ba058c013081a00b415b80ef07c20c7c04f891d1176247c47580850f6a02c404c8005210e00062ec844b0a5a000420580b5054502c604f802d007901ae009840d062a34f41988013081a276c205809f123e23ac920802d056e03bc0f9820300360e3403596d104020a8c48a81290d02031c118409f8026103448f9241010a00b415b945d03e60cc41c6909b01372ff415140838166004e48d8bfb01de004c042896b071a0c1c2958447005a0adc04d83e70efa247445d891f11d61ed41dd839f048e092c19896c905ce102c0418d3b033a0012041c167027e07e40fb812f04ce03a48938969062226141414013923e026c01682b701de1f5c04f868101ce02c422580130d1a074415193d9254e111c1a8824d1195004e058844b01de1f5c01682b70f2e2474073809f0d02040414e80fb060e056c48f885b1236026c04287b50ac611c423790f90ada0d4404c85d924e251b404184370832088c2a7840b00261a14331824f0546074c0ef82a68203040404240e7810a039c080c96b0719039e077809f0d0218cc20593d9088e00b448182b6813f02140ad87b5005a027c31882a30f1e039c08484a681cf25ac042409f82b6247c47580ef013e102c48a820101ce111c48f88bd0136021487c910306a2112c3948f0306620f9c0bd40e781de247c475809f0816241448a815b10b6247404d80850ac600b415b87970fae11c423782050162112c21e90f912d615b41a8838d01321224287829d0bb2136c07d80832e7102c6042815b2205027e0ad80852206027c12680ef07b6056c48f809b010a112c05890f90ada0d4404c84892e761764b9982a30dc6216c4338187028a10dc96482a88163056c48f88bd0e5243e41a8409f810a111c8e9844b21aa10dc0ad891f10b6026c07790f90ada0d44ba180988137021407787190e2e1c44223844b23a6102a042c0ef005a0adc22880850e321c5c3858711088e112c205816d27b20a8c340877b0162247445d925d04a90216042809f005a040404d803c816751742064085813e114401682b701321664225808502b603bc87c863506a1027e05980ef005a0adc3cb808502b60acc3f38921100a027c228912d21c202642558a7102ad02ce04f835108a2) (ReplayFast.packedGroup 6 0x44b498f80010c5e0144893885e80bf36b40d181b500bd01d6010912d03e256ec03a8202805b01e40724019802603741eb8779006e001c98b95ad181e051c8bd800d12d600b401183df1fd60cec00c8bec80eb07c403381630396001c0e695ad125e378c1658c89015501be144910a80a3014431740678c4601bc03380752362021c076914507465964001832706660d4c1a340758bd601bc03383a32cb255c400180012be6187c31189732a6a3e9c19e82b100ea15cc72c82d70282383c30080350306376cb5192d31f8a118c40840758c4623ec00040678c4605f431180110302019c745406f8c4601d40be86232be601ba03ad5f30c460084b2191b100df00044b989f880cf14dc0a190791f4d00e600480390c42188c031807a80b30aac4e740398072018c00480010bd6174489695b3008a003c74580592d75003e001835f0002462c0a191b1139e54d419e89f911f615ccbe08035030609f471b8f8f044e180400d800f05622f84229926b1f8a118c28f810b1fa900e60318009225a449c01c806f00ce172a031c06300de002401c801b225a135c2e5800f00ea01cc07b826d257e022c13c80e507c604cc98e4063803600242f580630c4618840e581cd00fe07fc07285cb03e65de4ae393e923b2075a031c0090406006c2f5912d07c2018c207407fab72554c24e80c5044101ee027800280df002407184d680d344b495f85ca80c700041788bf50325015e11e8cf6806f00dc6ad8e6f03663cba004c00900ae15b400e80030f260482004c1f30ada004c02b9779003a002202bc56d225a015c009912700c6019e05d8b8a80c7004c89680b700af000402b803d0eb2018c1d1806711b20084b5d406380ae018c46c96bb0221018e02b945d0eb204440318fa7021d019e3ac93fb053e03fc03f4057802654a4315404581f20654528403d807a015a01cc6d100de0242014c3b50da61b6412d8a1c8027019451180030072004c4b9806c8027019401c83f70002004c01481a9035a385c008879902ea364a01cc013000200a40d781a900721e6411489731a5900e60098001005206bc0d68e6e805300e41f08039005225cc032806d000500e6014897300721e6459c4039805225cc009800100d205cc01c81ab210500e60098001005225cc03481731d0500a600080130052019c3cc803900ca05bc02e8590807336440d38dd4805301941fb8011000200a400981750f3237b2009c0650072000400581cb039a001c03d804500ce1e640098003063e0e041b380971ebe3bf47bc89951b3a3d9409b803501ae38f44d480831f01025e54d8f70808b011403d80011ee204147c1404580ca01ec022800312e600e40058958808b4854022407b80ca00041fd83f7013a000c4b5841f2aa6017409e406d87ee4d4a032c0390c56000403285090eb201b41f0800280db052c3c9896b06c62752032c06512e601b400040658f322442009c001235a0f8490a86d30db2004c50e80668073173401c809680b725ac0014039813a000c4b5809d0006126424f96c723aa001c03d96d908a600e403286d70dbe000403380d107f60fdc00f81ff0686016c0ea81ef040d025e000803900d901ee24c8096807300e45118002807301ec4b989b10932127c36b86df2db200043c9832709460d741b280a12c72032401c850880f725cc24f96d9003e288c001896b025a58f403d8149093e1e4c03283471952157a04bc6d10dbe1b5c50f849320aa4a641bd800081234a040ff4085814a00c4045406b814a303c03580391bb20292035d0e1014100e60008039181e3e0a034cee11d4a06ac700401582964b349b192bf02062adcaf2858300d22e2c0a593630b06005403a90f10b56169c1058bfd04de53a410740698db21b7c97d84e90a0100f601e80d31c1a0684782406780ce0a6202bc0571589018e2908eee80b73a6c55181a9222d016602c862f010e170cab497ab08560ccc2f587032b720084051855d27d21e4c001816125fa007c1fd803104a501662f585b30b6a16dc03180590042016c06c81e101ca065c09886d903ba08f435e957528561e3c0f684910ac1016e03180590b860084310805b01aa5eaa031c6210042050a02dd12d224e000431080592a663b1404385b5014e03ac0068735237a07f40de878f00b500861e6802080b71ecc39b4059a25a449c310800101f22b6202bc9cb1bf500cea0e83e7061a292435940218786000a00bc00300360f344d09353002e3d3c3da80ac80270644000400991b2586c73486268007018c0358069002601ac256805708ee016c02c8009000a00cca4880010bba000c8fc84a48007016403584b7025e015c02d802300c60fdc0098009000a00cca4891d5262e001cbbc9659093208e408f81e701e207ac00182a116c655a40108333234a215c1b6406b80b60ba4031401380b2016c02b80130199016602d805700b2475498b82ef00c60fdc85f803280b34ccc03183e700ae016c03183f7002211dc003800d000a475498b83d700665de401181c10002524425680a90e1e01641f484970bba570c91e822f0a1a01aa02cc4a5046656a202bc05b00c60fdc008806300b60fdc01997791e82016425684b700b607340e5800b00460704019815b000255a404b8c9f15ca1c0ca288057020e12942e297630c46125ca0b81bb0f2a1e5c3cf81d70fa6)) (q (ReplayFast.packedGroup 6 0x17ac14993330026001412f804e80273e9c82540058c46001c00c80108007003c000800500060e04021400f8036004c007978900020014001896b004a00540e1826b1fb9006e00780088027003c004801b078210041fb800f00425e2400091d5002659644b5806b06ce45e401b87b32b76524402e808f08ae21ac13986a30df60764094401b804201141cb400f801e009c00d93330111006e00d800f0802009c1fb80070042072c0e686230bd64ccc000800500060c7c00f800d00520d9c6368ecb046a4c1c01f896d1f6e037c19e821315fa00d40bb8f5508ba01347b38225197900a6a3f827b00f9007e00080050006003c01385eb0c4607340e583f70802001c01080e5023a007caa9947f1fea00ac604401f8f26007c1b3401b801e100401383f7000e0084ad68001000a000cb2c93fb063e1e4c9b3896b0112303c69c81cb039a188c757912d06ce116c00d80e5017e30fa00dce0f030a006c00fcc890ab1006e00680df222e43940578135006a26a2007c021000200140018381001e006c16d8059003e0d9a007c02900020084007862f00ce0b6a007c03100520084000800500060e0401683e705b6187c01781ff01ca000c69c8069225a596400185eb0ba200e4007812b282e3e9caba8ff4805f187c001830d0f260c7c000800d05b601642e187491a7201a41b0835f1d8a307cbe084491e261cd413e8379237a21e443e80fd090a053c0e4884b2b2618fc67381e90aa63ffa016cc8f00530224012c9fd0f52278c00140178112000c4b58025002e00a420283b107d6166400085ff00e2126446b885d117a34e41ea803b08be1c2409d81290dc21acc120824703be130460883ac8053000c4b58025002e00a401684230852174400b80030002070c0ae83dd031e4dac19a8921100a5cc4120402d802e0094001896b0052022400085ff0386186c0ab813b23aa4c5c0039353029a34e494c8244805317441a48431124600041ee807111a64daa012c003061a005c2e7834908620ec44b58d3912460d042ea823f243609fc490883f004a022400081c302ba0f744a381b9067e04640fa92b9005e054c26840258682248c2ea921b123e23ac21885990b8a121c24c90d306de510c8b086691286184c340801d1155005e00080158096000c00a8973002e01b40168089080225ac0354017802a25cc00b8089005205aa00bc01500061e4c00992ad14550056024804b002a005c01280130cba2e2caaa80ba804b004cb2c93fb04b2000c8ea9317000e0fecab483f70022044c2418025012602540468da3037e50ac08a94ab008204342c780a12479005e00a80490006022401e802f23aa4c5c00383fb00222f4400b81d900a25964ab4811311820a5c6d188930c9a0432028c015007a00bc001808907f62f4406883f0805f0224014802e807b02242418010802b012401e8015011200b61678002802b001c8ea80030026596401b80152b76038c02e8b8b273e580c0838435068e195432982a1024a00b201ec04900a2004c01e8b8b2aaa03fc0304051811200a4867404b8946000a024c04b11b2104c20d800107ba057412c879700060c342e880890fd6246c5fd8c2b065a440423285710256000c3c9896b21f22364121815708fe1cf2020c0410039011e0018045800a0002020c001000a016a017c047000100a60a18fa702f9008e8298ded1e8a42f4863846d0091006600581cd0bd623042fe81550986355c4918383172500560138116800b00148d6826107c20c54a2e80bd0052559c03d4005800a07cc1f080190046454c00a837f13f1006600283e128ba0d9c00c801b003f27e40d8840e8037006c207401983e65de4a2e95ad07c2005485c400583e60f8418a945d003256b4bbc8147181e008c2b794a5157200142b6945d03e65294011814707c200546ec81cf2532032c01382571ffa42041af8ee3208e41f41128138800b51740f983e1062a00640a389fd181e008c2b794a52ef256b4003801501ba09a406d8ae10ada001456b85dd15e9006600c945d003e56ac039856d26c5007e4b983e1002a467a00cc9fd07c2517400a89730316071c190962a802b00044fe801507ae00643bc81f3003e001200ac01522161b4c8cc80751112006434a40158032007c03a83d70782000401789fd0112005401e950f259a01cc8ac805e802b007c4fe8089000200641eb87790032007c0178085070a0d545fa835913fa02241d3804128ba01d41eb92bf259a2adc00a91c500ee162c26482c109fa1e3c12281e501e500be00f83c1003201944fe80048033007c1eb8019005e100414381f3000900be00c801f07ae020408d4019800e0064017840100dd00be017814707ae0064003801f01ba046c03580270026073c94c83a525b6033c4fe83690516162a017c3d7000201d40099491006d006603a83d700260004a48803728ba004c03a9491003e00040818018803f002400f807507ae4d34000804500ce18bc028950f10bd007e2f5862307ae51740f895ad003e0a14031401fa8ba073400581cb003e00bc03c401f87ae07c40b08163000e0f1c070801f25e65de407a805700a6571a03cd45d00020734003807507ae0c540f9802300f23534014807b80fa31b203cd7792b5a303c10c8367046e378c0724075862a255c98f8075000a0b1203ac3d71eba002403a921500ce) (q (ReplayFast.packedGroup 2 0x43d4803280030014023800312d60074007935312e6053469c929923aa332c10e8f4f153a07cc0008007070200540048a2f08ae140c4578055002200340de80228013001402381f3001e4d4c001814d1a7225ac94c821d1e9e2a7400b8ae90bfd001602381f30006003c9a9814d0d66002c0e680090c46) (ReplayFast.packedGroup 0 0x47001e4d4c1c08d3912e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32980 : (runProg 6 (evenMask 217) (s32980,get4 s32980 0) p32980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h62 h64 h78 h79 h91 h96 h106 h109 h110 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s32980 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R (R (R Z7563 u64 64) u110 110) u128 128),(R u1 Z5 1)⟩,⟨Z917,Z4550,Z917,Z917⟩,⟨(R u96 Z1644 96),Z5749,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2454,Z6898,Z2454,Z2454⟩⟩,⟨⟨(R u1 Z176 1),Z3589,(R (R Z7790 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1110,(R (R Z4935 u62 62) u79 79),Z1110,Z1110⟩,⟨(R u68 Z1862 68),Z6022,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2666,(R (R Z7030 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z421 65),Z3832,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1228 96),(R Z5176 u62 62),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2024,Z6394,Z2024,Z2024⟩,⟨(R u117 Z2788 117),Z7191,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u14 Z666 14),Z4200,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5416,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2223,Z6741,Z2223,Z2223⟩,⟨(R u121 Z2973 121),Z7395,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3388,(R (R Z7632 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),Z4660,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1712,Z5839,Z1712,Z1712⟩,⟨Z2487,Z6923,Z2487,Z2487⟩⟩,⟨⟨Z264,Z3647,(R Z7823 u110 110),Z264⟩,⟨Z1128,(R (R Z5010 u62 62) u79 79),Z1128,Z1128⟩,⟨Z1924,Z6114,Z1924,Z1924⟩,⟨Z2697,Z7059,Z2697,Z2697⟩⟩,⟨⟨Z515,Z3885,Z515,Z515⟩,⟨Z1290,Z5223,Z1290,Z1290⟩,⟨Z2056,Z6498,Z2056,Z2056⟩,⟨(R u117 Z2835 117),Z7251,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z714,Z4288,Z714,Z714⟩,⟨Z1473,(R Z5575 u62 62),Z1473,Z1473⟩,⟨(R Z2264 u42 42),Z6781,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3013 57),(R (R Z7443 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3469,(R Z7693 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),Z4696,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1782,(R Z5858 u62 62),Z1782,Z1782⟩,⟨Z2576,(R (R Z6958 u64 64) u128 128),Z2576,Z2576⟩⟩,⟨⟨(R Z328 u79 79),Z3721,(R Z7843 u110 110),(R Z328 u79 79)⟩,⟨Z1165,(R Z5048 u79 79),Z1165,Z1165⟩,⟨(R Z1971 u110 110),Z6222,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2718,Z7087,Z2718,Z2718⟩⟩,⟨⟨(R u4 Z564 4),(R Z4088 u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1335,Z5294,Z1335,Z1335⟩,⟨Z2078,Z6630,Z2078,Z2078⟩,⟨Z2891,(R Z7288 u110 110),Z2891,Z2891⟩⟩,⟨⟨Z758,(R Z4414 u62 62),Z758,Z758⟩,⟨(R u96 Z1527 96),Z5676,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2293,Z6823,Z2293,Z2293⟩,⟨(R Z3077 u64 64),(R Z7470 u110 110),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3536,(R (R Z7747 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u117 Z1069 117),(R Z4722 u62 62),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1825 4),Z5958,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2613,Z6999,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z361 68),Z3778,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1205,Z5087,Z1205,Z1205⟩,⟨Z2004,Z6318,Z2004,Z2004⟩,⟨(R (R u117 Z2752 117) u125 125),Z7142,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u109 Z644 109),Z4146,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u91 Z1385 91),Z5354,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R (R Z6698 u64 64) u110 110) u128 128),(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R u106 (R Z2187 u105 105) 106) u110 110)⟩,⟨(R u57 Z2919 57),Z7341,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z879,Z4504,Z879,Z879⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5702,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2419,(R Z6870 u110 110),Z2419,Z2419⟩,⟨(R (R (R Z3208 u110 110) u125 125) u128 128),Z7491,(R (R (R Z3208 u110 110) u125 125) u128 128),(R (R (R Z3208 u110 110) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3341,Z7567,(R u1 Z12 1)⟩,⟨Z940,Z4600,Z940,Z940⟩,⟨(R (R u96 Z1654 96) u128 128),Z5799,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2459,Z6902,Z2459,Z2459⟩⟩,⟨⟨(R u65 Z207 65),Z3595,(R (R Z7796 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1116,(R (R Z4950 u62 62) u79 79),Z1116,Z1116⟩,⟨(R u53 Z1874 53),Z6054,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2671,(R (R Z7036 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R Z436 u105 105),Z3859,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u57 Z1244 57),Z5180,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2028,Z6426,Z2028,Z2028⟩,⟨(R u53 Z2807 53),Z7196,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u14 Z670 14),Z4240,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5525,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2235,Z6748,Z2235,Z2235⟩,⟨(R u121 Z2977 121),Z7400,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,Z7643,(R u65 Z30 65)⟩,⟨(R u4 Z986 4),Z4670,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1738 u42 42),Z5843,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2502 u110 110),Z6934,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z277,Z3677,(R Z7827 u110 110),Z277⟩,⟨Z1135,(R (R Z5027 u62 62) u79 79),Z1135,Z1135⟩,⟨Z1938,Z6138,Z1938,Z1938⟩,⟨Z2703,Z7068,Z2703,Z2703⟩⟩,⟨⟨(R u91 Z529 91),Z3950,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1303,Z5229,Z1303,Z1303⟩,⟨Z2060,Z6526,Z2060,Z2060⟩,⟨(R u117 Z2845 117),Z7259,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z718,Z4303,Z718,Z718⟩,⟨Z1485,(R Z5582 u62 62),Z1485,Z1485⟩,⟨(R u106 Z2270 106),Z6787,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7450,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3488,(R (R Z7711 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),Z4708,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1799,(R Z5862 u62 62),Z1799,Z1799⟩,⟨Z2585,Z6976,Z2585,Z2585⟩⟩,⟨⟨(R Z333 u79 79),Z3729,(R (R Z7848 u64 64) u128 128),(R Z333 u79 79)⟩,⟨Z1175,(R Z5053 u79 79),Z1175,Z1175⟩,⟨(R Z1975 u110 110),Z6254,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2729 53),Z7108,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4104 u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1339,(R Z5301 u62 62),Z1339,Z1339⟩,⟨Z2082,Z6646,Z2082,Z2082⟩,⟨Z2898,Z7295,Z2898,Z2898⟩⟩,⟨⟨(R Z783 u32 32),Z4472,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1533,Z5687,Z1533,Z1533⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6839,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3098,(R Z7475 u110 110),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3542,(R Z7759 u110 110),(R u68 Z163 68)⟩,⟨Z1087,(R Z4732 u62 62),Z1087,Z1087⟩,⟨(R u4 Z1833 4),Z5974,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2639,(R Z7005 u110 110),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z371 68),Z3787,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1212,Z5127,Z1212,Z1212⟩,⟨Z2009,(R Z6334 u110 110),Z2009,Z2009⟩,⟨(R u53 Z2757 53),(R (R Z7157 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u14 Z654 14),Z4164,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u91 Z1389 91),Z5387,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2196,Z6713,Z2196,Z2196⟩,⟨(R u57 Z2929 57),Z7353,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z888,Z4518,Z888,Z888⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5707 u62 62),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R Z2425 u45 45),(R Z6878 u110 110),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨(R Z3233 u64 64),(R Z7508 u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3355,Z7586,(R u1 Z16 1)⟩,⟨(R u91 Z952 91),(R Z4614 u62 62),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5807,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2467,Z6911,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z214 65),Z3632,(R Z7812 u110 110),(R u65 Z214 65)⟩,⟨Z1120,(R Z4991 u79 79),Z1120,Z1120⟩,⟨(R u117 Z1903 117),(R Z6086 u110 110),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2680,Z7044,Z2680,Z2680⟩⟩,⟨⟨(R u106 Z470 106),Z3866,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u121 Z1270 121),Z5187,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2033,Z6466,Z2033,Z2033⟩,⟨(R u53 Z2817 53),(R (R Z7201 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z706,(R Z4247 u62 62),Z706,Z706⟩,⟨(R u96 Z1438 96),Z5535,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2239 u105 105),Z6761,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R u121 Z2981 121),(R (R Z7422 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3425,(R (R Z7666 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),Z4678,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z1752 106),(R Z5848 u62 62),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6941,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z289,Z3686,(R Z7833 u110 110),Z289⟩,⟨Z1151,(R Z5039 u79 79),Z1151,Z1151⟩,⟨Z1947,(R (R Z6166 u64 64) u128 128),Z1947,Z1947⟩,⟨Z2707,Z7073,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z548 4),(R Z4052 u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1317,Z5234,Z1317,Z1317⟩,⟨Z2067,Z6546,Z2067,Z2067⟩,⟨Z2857,Z7272,Z2857,Z2857⟩⟩,⟨⟨Z722,Z4376,Z722,Z722⟩,⟨(R Z1497 u125 125),(R Z5586 u62 62),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2274,Z6796,Z2274,Z2274⟩,⟨(R u121 Z3039 121),Z7458,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3498,(R (R (R Z7729 u64 64) u110 110) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),Z4712,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1808,(R Z5866 u62 62),Z1808,Z1808⟩,⟨Z2601,Z6985,Z2601,Z2601⟩⟩,⟨⟨(R u4 Z340 4),Z3756,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1179,Z5067,Z1179,Z1179⟩,⟨Z1982,(R Z6278 u110 110),Z1982,Z1982⟩,⟨(R u117 Z2740 117),Z7118,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4114 u62 62) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1373 91),(R Z5308 u62 62),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2176 106),Z6666,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2907 u128 128),Z7304,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4488,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1541 96),Z5692,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2401,(R (R Z6847 u64 64) u128 128),Z2401,Z2401⟩,⟨Z3102,Z7480,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3550,(R (R Z7768 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1098,(R Z4915 u79 79),Z1098,Z1098⟩,⟨(R u4 Z1838 4),Z5990,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2648,(R (R Z7015 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨(R u68 Z378 68),Z3803,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1217 96),Z5133,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2013,Z6350,Z2013,Z2013⟩,⟨(R u117 Z2780 117),(R (R (R Z7169 u64 64) u110 110) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u14 Z658 14),Z4172,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u91 Z1393 91),Z5404,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2207,Z6719,Z2207,Z2207⟩,⟨(R u121 Z2936 121),(R (R Z7369 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z901,Z4530,Z901,Z901⟩,⟨Z1594,Z5724,Z1594,Z1594⟩,⟨Z2432,Z6884,Z2432,Z2432⟩,⟨Z3256,(R Z7518 u110 110),Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,(R Z7619 u110 110),(R u65 Z22 65)⟩,⟨Z966,Z4650,Z966,Z966⟩,⟨(R u1 Z1674 1),Z5813,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2477 u64 64),Z6917,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z228,Z3639,Z7818,Z228⟩,⟨Z1124,(R (R Z5000 u62 62) u79 79),Z1124,Z1124⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z6098 u64 64) u128 128),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2693,(R (R Z7052 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨Z493,Z3881,Z493,Z493⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5192 u62 62),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2040,Z6486,Z2040,Z2040⟩,⟨(R u53 Z2821 53),Z7243,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z710,Z4270,Z710,Z710⟩,⟨Z1469,Z5567,Z1469,Z1469⟩,⟨Z2248,Z6770,Z2248,Z2248⟩,⟨(R u57 Z3001 57),(R (R Z7433 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3443,(R (R (R Z7684 u64 64) u110 110) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4688 u62 62),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1770,(R Z5852 u62 62),Z1770,Z1770⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6949,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z303,Z3692,(R Z7837 u110 110),Z303⟩,⟨Z1160,(R Z5044 u79 79),Z1160,Z1160⟩,⟨Z1962,Z6206,Z1962,Z1962⟩,⟨Z2714,Z7079,Z2714,Z2714⟩⟩,⟨⟨(R u4 Z557 4),(R Z4076 u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1326,Z5261,Z1326,Z1326⟩,⟨Z2072,Z6602,Z2072,Z2072⟩,⟨(R Z2881 u64 64),Z7280,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z728,Z4398,Z728,Z728⟩,⟨Z1505,Z5662,Z1505,Z1505⟩,⟨(R u106 Z2282 106),(R (R Z6805 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3072,(R Z7464 u110 110),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3527,(R Z7737 u110 110),(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),Z4718,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1816,Z5870,Z1816,Z1816⟩,⟨Z2608,Z6992,Z2608,Z2608⟩⟩,⟨⟨(R u4 Z347 4),Z3762,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1186,Z5082,Z1186,Z1186⟩,⟨Z1998,Z6298,Z1998,Z1998⟩,⟨(R u117 Z2745 117),Z7128,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z595,(R Z4120 u79 79),Z595,Z595⟩,⟨(R u91 Z1377 91),(R Z5312 u62 62),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),Z6682,(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,⟨(R Z2911 u128 128),Z7330,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4496,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1567,(R Z5696 u62 62),Z1567,Z1567⟩,⟨Z2409,Z6860,Z2409,Z2409⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7485 u64 64) u110 110) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3582,(R Z7783 u110 110),(R u68 Z171 68)⟩,⟨Z1104,(R Z4923 u79 79),Z1104,Z1104⟩,⟨(R u68 Z1854 68),Z6006,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2661,Z7024,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z398 1),Z3827,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1222 96),Z5159,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2020,Z6366,Z2020,Z2020⟩,⟨(R u117 Z2784 117),Z7179,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u14 Z662 14),(R Z4184 u62 62),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5412,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2215,Z6733,Z2215,Z2215⟩,⟨Z2946,Z7389,Z2946,Z2946⟩⟩,⟨⟨Z913,Z4542,Z913,Z913⟩,⟨(R u96 Z1637 96),Z5737,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u109 Z2439 109),Z6891,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7527 u110 110),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3331,Z7564,(R u1 Z7 1)⟩,⟨Z924,Z4552,Z924,Z924⟩,⟨(R u96 Z1646 96),(R Z5750 u62 62),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2455,Z6899,Z2455,Z2455⟩⟩,⟨⟨(R u1 Z186 1),Z3591,(R Z7791 u110 110),(R u1 Z186 1)⟩,⟨Z1113,(R Z4936 u79 79),Z1113,Z1113⟩,⟨(R u68 Z1863 68),(R (R Z6026 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2667,(R Z7031 u110 110),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z424 65),Z3837,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1231,Z5177,Z1231,Z1231⟩,⟨Z2025,(R (R Z6398 u64 64) u128 128),Z2025,Z2025⟩,⟨(R u117 Z2789 117),Z7192,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u14 Z667 14),Z4220,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u91 Z1424 91),(R Z5417 u62 62),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2224,(R Z6744 u110 110),Z2224,Z2224⟩,⟨(R u121 Z2974 121),(R (R Z7396 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3412,(R Z7639 u110 110),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),Z4662,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1734 u42 42),Z5840,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2489,Z6929,Z2489,Z2489⟩⟩,⟨⟨Z270,Z3649,Z7824,Z270⟩,⟨Z1129,(R Z5011 u79 79),Z1129,Z1129⟩,⟨Z1931,Z6126,Z1931,Z1931⟩,⟨Z2698,(R Z7064 u110 110),Z2698,Z2698⟩⟩,⟨⟨(R Z517 u27 27),Z3886,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1299,Z5224,Z1299,Z1299⟩,⟨Z2057,Z6510,Z2057,Z2057⟩,⟨(R u117 Z2836 117),(R Z7253 u110 110),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z715,Z4291,Z715,Z715⟩,⟨Z1476,Z5577,Z1476,Z1476⟩,⟨(R Z2266 u42 42),Z6783,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3026 121),Z7444,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3470,Z7695,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),Z4698,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1787,Z5859,Z1787,Z1787⟩,⟨Z2581,Z6968,Z2581,Z2581⟩⟩,⟨⟨(R Z329 u79 79),Z3725,(R Z7844 u110 110),(R Z329 u79 79)⟩,⟨Z1167,(R (R Z5049 u62 62) u79 79),Z1167,Z1167⟩,⟨(R Z1972 u110 110),Z6226,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2721 53),(R Z7091 u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4094 u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1336,Z5295,Z1336,Z1336⟩,⟨Z2079,Z6634,Z2079,Z2079⟩,⟨Z2892,(R (R (R Z7289 u64 64) u110 110) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u14 Z762 14),(R Z4416 u62 62),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u96 Z1528 96),Z5677,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u109 Z2336 109),(R (R Z6828 u64 64) u128 128),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R Z3078 u64 64),Z7471,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3538,(R (R Z7753 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1070,(R Z4724 u62 62),Z1070,Z1070⟩,⟨(R u4 Z1827 4),Z5962,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2623,(R (R Z7000 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨(R u68 Z365 68),Z3780,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1207 u32 32),Z5109,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2005,Z6322,Z2005,Z2005⟩,⟨Z2753,(R (R Z7144 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u109 Z645 109),Z4148,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u91 Z1386 91),Z5360,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2189,Z6702,Z2189,Z2189⟩,⟨(R u57 Z2920 57),(R (R Z7342 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z882,(R Z4506 u62 62),Z882,Z882⟩,⟨(R u96 Z1581 96),(R Z5703 u62 62),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2420,Z6871,Z2420,Z2420⟩,⟨(R (R Z3209 u110 110) u125 125),Z7501,(R (R Z3209 u110 110) u125 125),(R (R Z3209 u110 110) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3351,Z7575,(R u1 Z13 1)⟩,⟨(R Z941 u27 27),Z4604,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5800 u62 62),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2461,Z6907,Z2461,Z2461⟩⟩,⟨⟨(R u65 Z208 65),Z3596,(R (R Z7802 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1117,(R Z4974 u79 79),Z1117,Z1117⟩,⟨(R u53 Z1883 53),Z6070,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2675,Z7038,Z2675,Z2675⟩⟩,⟨⟨Z440,Z3860,Z440,Z440⟩,⟨(R u57 Z1253 57),(R Z5181 u62 62),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2029,(R Z6434 u110 110),Z2029,Z2029⟩,⟨(R u53 Z2808 53),Z7197,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u14 Z671 14),Z4244,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u91 Z1429 91),Z5527,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2236 u105 105),Z6749,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7404,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3420,(R Z7648 u110 110),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),Z4672,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z1743 106),Z5844,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6936,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R Z279 u78 78),Z3682,(R (R (R Z7829 u64 64) u110 110) u128 128),(R Z279 u78 78)⟩,⟨Z1137,(R Z5028 u79 79),Z1137,Z1137⟩,⟨Z1939,Z6146,Z1939,Z1939⟩,⟨Z2704,Z7070,Z2704,Z2704⟩⟩,⟨⟨(R u91 Z535 91),Z3954,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1305,Z5231,Z1305,Z1305⟩,⟨Z2062,(R (R Z6530 u64 64) u128 128),Z2062,Z2062⟩,⟨(R u117 Z2846 117),(R Z7261 u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z719,(R Z4306 u62 62),Z719,Z719⟩,⟨Z1487,Z5583,Z1487,Z1487⟩,⟨(R u106 Z2271 106),(R Z6789 u110 110),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3036 121),(R (R Z7452 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3489,(R (R Z7722 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),Z4709,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1802,Z5863,Z1802,Z1802⟩,⟨Z2598,Z6979,Z2598,Z2598⟩⟩,⟨⟨Z334,Z3732,(R (R (R Z7850 u64 64) u110 110) u128 128),Z334⟩,⟨Z1176,(R (R Z5054 u62 62) u79 79),Z1176,Z1176⟩,⟨(R Z1976 u110 110),Z6262,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2736 53),Z7109,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4108 u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1340,Z5303,Z1340,Z1340⟩,⟨(R u57 Z2097 57),Z6654,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2901,Z7297,Z2901,Z2901⟩⟩,⟨⟨(R u96 Z803 96),Z4478,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1535,Z5688,Z1535,Z1535⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z6842,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨(R Z3099 u128 128),Z7476,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3543,(R (R Z7762 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1088,(R Z4909 u79 79),Z1088,Z1088⟩,⟨(R u4 Z1834 4),Z5978,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2645,Z7006,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z372 68),Z3789,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1213 96),Z5129,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2010,Z6338,Z2010,Z2010⟩,⟨(R u53 Z2759 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u14 Z655 14),Z4166,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u91 Z1390 91),Z5400,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2198,Z6715,Z2198,Z2198⟩,⟨(R u121 Z2930 121),(R Z7358 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z895,Z4520,Z895,Z895⟩,⟨(R u96 Z1588 96),Z5718,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u109 Z2428 109),(R (R (R Z6880 u64 64) u110 110) u128 128),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R Z3234 u64 64),Z7510,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R (R Z7587 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u91 Z954 91),(R Z4616 u62 62),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1659,Z5808,Z1659,Z1659⟩,⟨Z2469,(R Z6913 u110 110),Z2469,Z2469⟩⟩,⟨⟨(R u65 Z218 65),Z3633,(R (R (R Z7814 u64 64) u110 110) u128 128),(R u65 Z218 65)⟩,⟨Z1121,(R Z4993 u79 79),Z1121,Z1121⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6090,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2681,(R Z7049 u110 110),Z2681,Z2681⟩⟩,⟨⟨(R u106 Z476 106),Z3868,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u121 Z1271 121),(R Z5188 u62 62),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2035,Z6470,Z2035,Z2035⟩,⟨(R u53 Z2818 53),(R (R Z7226 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z707,(R Z4248 u62 62),Z707,Z707⟩,⟨(R u96 Z1439 96),Z5538,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2241 u105 105),(R (R Z6763 u64 64) u128 128),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7423,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3427,(R (R Z7672 u64 64) u128 128),Z35⟩,⟨(R u68 Z1002 68),Z4682,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z1755 106),Z5849,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6942 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z295,Z3689,Z7834,Z295⟩,⟨Z1153,(R (R Z5040 u62 62) u79 79),Z1153,Z1153⟩,⟨Z1948,Z6170,Z1948,Z1948⟩,⟨Z2709,Z7075,Z2709,Z2709⟩⟩,⟨⟨(R u4 Z551 4),(R Z4056 u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1319,Z5247,Z1319,Z1319⟩,⟨Z2068,(R Z6554 u110 110),Z2068,Z2068⟩,⟨Z2859,(R Z7274 u110 110),Z2859,Z2859⟩⟩,⟨⟨Z723,Z4380,Z723,Z723⟩,⟨(R Z1498 u125 125),Z5657,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u106 Z2279 106),Z6797,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7460 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3501,(R (R Z7731 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4714 u62 62),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1813,Z5867,Z1813,Z1813⟩,⟨Z2602,Z6986,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z341 4),Z3758,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1180,(R Z5071 u62 62),Z1180,Z1180⟩,⟨Z1984,Z6286,Z1984,Z1984⟩,⟨(R u117 Z2741 117),Z7119,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4115 u62 62) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1374 91),Z5309,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2177 106),(R (R Z6670 u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2908,(R (R Z7306 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z833,Z4490,Z833,Z833⟩,⟨Z1544,Z5693,Z1544,Z1544⟩,⟨Z2406,(R Z6852 u110 110),Z2406,Z2406⟩,⟨(R Z3103 u128 128),Z7481,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3566,(R Z7778 u110 110),(R u68 Z168 68)⟩,⟨Z1100,(R Z4917 u79 79),Z1100,Z1100⟩,⟨(R u68 Z1848 68),Z5994,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2649,Z7019,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z379 68),Z3806,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1218,(R Z5136 u62 62),Z1218,Z1218⟩,⟨Z2014,Z6354,Z2014,Z2014⟩,⟨(R u117 Z2781 117),(R (R Z7171 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u14 Z659 14),Z4174,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1394,Z5405,Z1394,Z1394⟩,⟨Z2209,Z6722,Z2209,Z2209⟩,⟨(R u121 Z2938 121),Z7380,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z903,Z4534,Z903,Z903⟩,⟨(R u96 Z1633 96),Z5734,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2433,Z6885,Z2433,Z2433⟩,⟨Z3257,Z7520,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R (R Z7626 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z970,Z4652,Z970,Z970⟩,⟨(R u65 Z1689 65),(R Z5814 u62 62),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2478 u64 64),Z6918,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u14 Z248 14),Z3641,(R Z7819 u110 110),(R u14 Z248 14)⟩,⟨Z1125,(R Z5003 u79 79),Z1125,Z1125⟩,⟨(R u117 Z1913 117),(R (R Z6099 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2694,Z7053,Z2694,Z2694⟩⟩,⟨⟨Z500,Z3882,Z500,Z500⟩,⟨(R u121 Z1279 121),Z5205,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2044,(R (R Z6489 u64 64) u128 128),Z2044,Z2044⟩,⟨(R u53 Z2822 53),(R Z7244 u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z711,Z4278,Z711,Z711⟩,⟨Z1470,Z5568,Z1470,Z1470⟩,⟨Z2249,(R Z6775 u110 110),Z2249,Z2249⟩,⟨(R u57 Z3002 57),Z7437,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3456,(R (R Z7686 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),Z4690,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1773,Z5853,Z1773,Z1773⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6952,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z304,Z3696,(R (R (R Z7839 u64 64) u110 110) u128 128),Z304⟩,⟨Z1161,(R (R Z5045 u62 62) u79 79),Z1161,Z1161⟩,⟨Z1963,Z6210,Z1963,Z1963⟩,⟨Z2715,(R (R Z7081 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z560 4),(R Z4078 u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1328,Z5267,Z1328,Z1328⟩,⟨Z2073,Z6606,Z2073,Z2073⟩,⟨(R Z2883 u64 64),(R (R Z7282 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z729,Z4400,Z729,Z729⟩,⟨(R u14 Z1506 14),Z5673,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u106 Z2284 106),Z6809,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3073 u64 64),(R (R Z7467 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3530,Z7738,(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),Z4719,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1817,(R Z5871 u62 62),Z1817,Z1817⟩,⟨Z2609,Z6995,Z2609,Z2609⟩⟩,⟨⟨(R u4 Z351 4),Z3763,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1189,Z5084,Z1189,Z1189⟩,⟨Z2001,Z6302,Z2001,Z2001⟩,⟨(R u117 Z2747 117),(R Z7133 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z599,Z4124,Z599,Z599⟩,⟨(R u91 Z1378 91),Z5336,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R Z6686 u64 64) u128 128),(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,⟨(R u57 Z2914 57),Z7334,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4498,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1568,Z5698,Z1568,Z1568⟩,⟨Z2410,(R (R Z6862 u64 64) u128 128),Z2410,Z2410⟩,⟨(R (R (R Z3205 u110 110) u125 125) u128 128),Z7486,(R (R (R Z3205 u110 110) u125 125) u128 128),(R (R (R Z3205 u110 110) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3583,Z7784,(R u68 Z172 68)⟩,⟨Z1105,(R Z4926 u79 79),Z1105,Z1105⟩,⟨(R u68 Z1857 68),Z6010,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2662,(R (R Z7026 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z405 1),Z3828,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u96 Z1223 96),(R Z5163 u62 62),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2021,Z6378,Z2021,Z2021⟩,⟨(R u117 Z2785 117),Z7181,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u14 Z663 14),Z4186,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1418 u27 27),(R Z5413 u62 62),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2220,Z6734,Z2220,Z2220⟩,⟨(R u57 Z2948 57),(R (R Z7391 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z914,Z4544,Z914,Z914⟩,⟨(R u96 Z1638 96),Z5743,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u109 Z2441 109),Z6892,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7530 u64 64) u128 128),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3337,(R (R Z7565 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z930,Z4596,Z930,Z930⟩,⟨(R u96 Z1649 96),(R Z5752 u62 62),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2456,(R (R Z6900 u64 64) u128 128),Z2456,Z2456⟩⟩,⟨⟨(R u65 Z202 65),Z3593,(R (R (R Z7793 u64 64) u110 110) u128 128),(R u65 Z202 65)⟩,⟨Z1114,(R Z4948 u79 79),Z1114,Z1114⟩,⟨(R u68 Z1864 68),Z6038,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2668,(R (R (R Z7033 u64 64) u110 110) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z427 65),Z3854,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,Z5178,Z1235,Z1235⟩,⟨Z2026,Z6402,Z2026,Z2026⟩,⟨Z2805,Z7193,Z2805,Z2805⟩⟩,⟨⟨(R u14 Z668 14),Z4228,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5521,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2232,Z6745,Z2232,Z2232⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7397 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3413,Z7641,(R u65 Z28 65)⟩,⟨(R u4 Z982 4),Z4664,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1735,(R Z5841 u62 62),Z1735,Z1735⟩,⟨Z2498,Z6930,Z2498,Z2498⟩⟩,⟨⟨(R Z275 u78 78),Z3651,Z7825,(R Z275 u78 78)⟩,⟨Z1132,(R Z5022 u79 79),Z1132,Z1132⟩,⟨Z1935,Z6130,Z1935,Z1935⟩,⟨Z2699,Z7065,Z2699,Z2699⟩⟩,⟨⟨(R Z518 u27 27),Z3910,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1300,Z5226,Z1300,Z1300⟩,⟨Z2058,(R Z6518 u110 110),Z2058,Z2058⟩,⟨(R u117 Z2843 117),Z7254,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z716,Z4294,Z716,Z716⟩,⟨Z1479,(R Z5579 u62 62),Z1479,Z1479⟩,⟨(R Z2268 u42 42),Z6784,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3027 121),Z7447,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨Z88,Z3471,(R (R Z7696 u64 64) u128 128),Z88⟩,⟨Z1018,(R Z4702 u62 62),Z1018,Z1018⟩,⟨Z1789,(R Z5860 u62 62),Z1789,Z1789⟩,⟨Z2582,Z6969,Z2582,Z2582⟩⟩,⟨⟨Z330,Z3726,(R (R (R Z7845 u64 64) u110 110) u128 128),Z330⟩,⟨Z1169,(R Z5051 u79 79),Z1169,Z1169⟩,⟨Z1973,Z6234,Z1973,Z1973⟩,⟨(R u53 Z2724 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4096 u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1337,(R Z5296 u62 62),Z1337,Z1337⟩,⟨Z2080,(R Z6638 u110 110),Z2080,Z2080⟩,⟨Z2895,(R (R Z7291 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u14 Z771 14),Z4420,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u96 Z1530 96),(R Z5678 u62 62),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z6829,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨Z3086,(R (R Z7473 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3539,(R Z7755 u110 110),(R u68 Z161 68)⟩,⟨Z1076,Z4728,Z1076,Z1076⟩,⟨(R u4 Z1828 4),Z5966,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2634,Z7002,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z366 68),Z3783,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1208 u32 32),Z5111,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2007,Z6326,Z2007,Z2007⟩,⟨(R u53 Z2754 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4154,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u91 Z1387 91),Z5370,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2191,(R (R Z6706 u64 64) u128 128),Z2191,Z2191⟩,⟨(R u57 Z2922 57),Z7350,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z885,(R Z4508 u62 62),Z885,Z885⟩,⟨(R u96 Z1583 96),Z5704,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2421,(R (R Z6873 u64 64) u128 128),Z2421,Z2421⟩,⟨Z3211,Z7502,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3352,Z7576,(R u1 Z14 1)⟩,⟨(R u91 Z945 91),Z4608,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5801,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2463,Z6908,Z2463,Z2463⟩⟩,⟨⟨(R u65 Z212 65),Z3613,Z7805,(R u65 Z212 65)⟩,⟨Z1118,(R Z4975 u79 79),Z1118,Z1118⟩,⟨(R u53 Z1887 53),Z6078,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2677,Z7042,Z2677,Z2677⟩⟩,⟨⟨(R Z464 u42 42),Z3861,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5182,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2030,Z6442,Z2030,Z2030⟩,⟨(R u53 Z2809 53),(R Z7198 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4245 u62 62),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u96 Z1431 96),Z5528,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2237 u105 105),Z6755,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R u121 Z2979 121),Z7405,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3422,(R (R Z7651 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),Z4674,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z1746 106),(R Z5845 u62 62),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6937,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R Z280 u78 78),Z3683,(R (R Z7831 u64 64) u128 128),(R Z280 u78 78)⟩,⟨Z1141,(R Z5036 u79 79),Z1141,Z1141⟩,⟨Z1942,(R Z6154 u110 110),Z1942,Z1942⟩,⟨Z2705,Z7071,Z2705,Z2705⟩⟩,⟨⟨(R Z541 u79 79),Z3958,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1310,Z5232,Z1310,Z1310⟩,⟨Z2064,Z6538,Z2064,Z2064⟩,⟨(R u117 Z2847 117),Z7262,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z720,(R Z4308 u62 62),Z720,Z720⟩,⟨(R Z1495 u125 125),(R Z5584 u62 62),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u106 Z2272 106),Z6790,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3037 121),Z7455,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3491,(R Z7723 u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),Z4710,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1803,(R Z5864 u62 62),Z1803,Z1803⟩,⟨Z2599,Z6980,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z335 4),Z3753,(R (R (R Z7851 u64 64) u110 110) u128 128),(R u4 Z335 4)⟩,⟨Z1177,(R (R Z5056 u62 62) u79 79),Z1177,Z1177⟩,⟨Z1977,Z6266,Z1977,Z1977⟩,⟨(R u117 Z2737 117),(R Z7114 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4112 u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1368 91),(R Z5305 u62 62),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u57 Z2099 57),(R Z6658 u110 110),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2904,Z7298,Z2904,Z2904⟩⟩,⟨⟨(R u96 Z804 96),Z4480,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1537 96),Z5690,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z6844 u110 110),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨(R Z3100 u128 128),(R (R Z7478 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3546,(R (R (R Z7765 u64 64) u110 110) u128 128),(R u68 Z165 68)⟩,⟨Z1090,(R Z4912 u79 79),Z1090,Z1090⟩,⟨(R u4 Z1836 4),Z5982,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2646,Z7007,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z373 68),Z3799,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1215,Z5131,Z1215,Z1215⟩,⟨Z2011,Z6342,Z2011,Z2011⟩,⟨(R u53 Z2760 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u14 Z656 14),Z4168,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u91 Z1391 91),(R Z5401 u62 62),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2199,Z6716,Z2199,Z2199⟩,⟨(R u121 Z2932 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z897,Z4526,Z897,Z897⟩,⟨(R u91 Z1590 91),Z5721,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u109 Z2429 109),(R (R Z6882 u64 64) u128 128),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨(R Z3235 u64 64),(R (R Z7511 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,(R (R Z7596 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u91 Z958 91),Z4618,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u1 Z1663 1),Z5811,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,Z6914,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z219 65),Z3635,(R (R Z7816 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1122,(R Z4995 u79 79),Z1122,Z1122⟩,⟨(R u117 Z1907 117),Z6094,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2684,Z7050,Z2684,Z2684⟩⟩,⟨⟨(R u106 Z482 106),Z3875,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5189,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2038,(R Z6478 u110 110),Z2038,Z2038⟩,⟨(R u53 Z2819 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z708,Z4252,Z708,Z708⟩,⟨Z1447,(R Z5540 u62 62),Z1447,Z1447⟩,⟨Z2242,Z6766,Z2242,Z2242⟩,⟨Z2999,Z7428,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3428,(R (R Z7677 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),Z4683,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1761,(R Z5850 u62 62),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6943,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z301,Z3690,Z7835,Z301⟩,⟨Z1155,(R Z5041 u79 79),Z1155,Z1155⟩,⟨Z1954,Z6174,Z1954,Z1954⟩,⟨Z2710,Z7076,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z554 4),(R Z4058 u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1320,Z5249,Z1320,Z1320⟩,⟨Z2070,Z6558,Z2070,Z2070⟩,⟨Z2878,Z7275,Z2878,Z2878⟩⟩,⟨⟨Z724,Z4388,Z724,Z724⟩,⟨(R Z1499 u125 125),Z5660,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u106 Z2280 106),Z6803,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7461,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3503,(R (R Z7732 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4716 u62 62),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1814,(R Z5868 u62 62),Z1814,Z1814⟩,⟨Z2605,Z6990,Z2605,Z2605⟩⟩,⟨⟨(R u4 Z345 4),Z3760,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1181,Z5076,Z1181,Z1181⟩,⟨Z1986,(R (R Z6290 u64 64) u128 128),Z1986,Z1986⟩,⟨(R u117 Z2742 117),(R Z7124 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4116 u62 62) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1375 91),(R Z5310 u62 62),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2178 106),(R Z6674 u110 110),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2909 u128 128),(R (R Z7319 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4492,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1551 u78 78),Z5694,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2407,Z6853,Z2407,Z2407⟩,⟨(R Z3104 u128 128),(R (R Z7482 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3568,Z7779,(R u68 Z169 68)⟩,⟨Z1101,(R (R Z4919 u62 62) u79 79),Z1101,Z1101⟩,⟨(R u68 Z1851 68),Z5998,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2659,(R (R Z7021 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨Z387,Z3823,Z387,Z387⟩,⟨(R u96 Z1219 96),Z5141,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2016,Z6358,Z2016,Z2016⟩,⟨(R u117 Z2782 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u14 Z660 14),Z4178,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1409,Z5408,Z1409,Z1409⟩,⟨Z2212,(R Z6727 u110 110),Z2212,Z2212⟩,⟨(R u121 Z2943 121),Z7385,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z908,Z4538,Z908,Z908⟩,⟨(R u96 Z1634 96),Z5735,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2435,Z6886,Z2435,Z2435⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7521 u64 64) u128 128),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,(R (R (R Z7629 u64 64) u110 110) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),Z4654,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1698 65),(R Z5816 u62 62),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2479 u64 64),Z6919,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z251,Z3642,Z7821,Z251⟩,⟨Z1126,(R Z5005 u79 79),Z1126,Z1126⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6106,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2695,Z7056,Z2695,Z2695⟩⟩,⟨⟨Z506,Z3883,Z506,Z506⟩,⟨(R u121 Z1280 121),(R Z5206 u62 62),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2052,(R (R Z6490 u64 64) u128 128),Z2052,Z2052⟩,⟨(R u117 Z2833 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z712,Z4280,Z712,Z712⟩,⟨Z1471,Z5569,Z1471,Z1471⟩,⟨Z2250,Z6776,Z2250,Z2250⟩,⟨(R u57 Z3010 57),Z7438,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3462,(R (R Z7687 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),Z4692,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1777,(R Z5855 u62 62),Z1777,Z1777⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6953,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z306,Z3706,(R (R Z7841 u64 64) u128 128),Z306⟩,⟨Z1162,(R Z5046 u79 79),Z1162,Z1162⟩,⟨Z1966,Z6214,Z1966,Z1966⟩,⟨Z2716,Z7085,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z561 4),(R Z4080 u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1331,(R Z5283 u62 62),Z1331,Z1331⟩,⟨Z2076,(R Z6614 u110 110),Z2076,Z2076⟩,⟨(R Z2884 u64 64),(R (R Z7286 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z730,Z4408,Z730,Z730⟩,⟨(R u14 Z1508 14),Z5674,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2285,Z6819,Z2285,Z2285⟩,⟨(R Z3074 u64 64),Z7468,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3531,Z7739,(R u4 Z156 4)⟩,⟨(R u117 Z1065 117),Z4720,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1818,(R Z5872 u62 62),Z1818,Z1818⟩,⟨Z2610,(R Z6997 u110 110),Z2610,Z2610⟩⟩,⟨⟨(R u4 Z352 4),Z3775,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1192,Z5085,Z1192,Z1192⟩,⟨Z2002,Z6306,Z2002,Z2002⟩,⟨(R u117 Z2748 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u14 Z602 14),Z4126,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u91 Z1379 91),Z5337,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u110 110),(R Z6690 u110 110),(R (R u106 (R Z2185 u105 105) 106) u110 110),(R (R u106 (R Z2185 u105 105) 106) u110 110)⟩,⟨(R u57 Z2917 57),(R Z7339 u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z859,Z4500,Z859,Z859⟩,⟨Z1569,Z5699,Z1569,Z1569⟩,⟨Z2411,(R Z6865 u110 110),Z2411,Z2411⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7487 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3585,(R (R Z7786 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1107,(R Z4930 u79 79),Z1107,Z1107⟩,⟨(R u68 Z1859 68),(R Z6014 u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2663,(R Z7027 u110 110),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z415 65),Z3829,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1224,Z5172,Z1224,Z1224⟩,⟨Z2022,(R Z6386 u110 110),Z2022,Z2022⟩,⟨(R u117 Z2786 117),Z7185,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u14 Z664 14),Z4190,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5414,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2221,Z6738,Z2221,Z2221⟩,⟨(R u57 Z2950 57),(R Z7392 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z915,(R Z4546 u62 62),Z915,Z915⟩,⟨(R u96 Z1640 96),Z5747,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2444,Z6894,Z2444,Z2444⟩,⟨(R Z3263 u125 125),(R (R Z7538 u64 64) u128 128),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3339,(R (R Z7566 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R Z938 u27 27),Z4598,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u96 Z1653 96),Z5798,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2458,Z6901,Z2458,Z2458⟩⟩,⟨⟨(R u65 Z206 65),Z3594,(R (R Z7795 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1115,(R Z4949 u79 79),Z1115,Z1115⟩,⟨Z1871,Z6042,Z1871,Z1871⟩,⟨Z2670,(R (R Z7035 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z430 65),Z3858,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z5179,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2027,Z6422,Z2027,Z2027⟩,⟨Z2806,Z7195,Z2806,Z2806⟩⟩,⟨⟨(R u14 Z669 14),Z4236,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5523,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2233,(R (R Z6747 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u121 Z2976 121),Z7399,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3415,(R (R Z7642 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R Z4668 u62 62),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1736 u42 42),Z5842,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z6931 u64 64) u128 128),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R Z276 u78 78),Z3675,(R (R Z7826 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1134,(R Z5025 u79 79),Z1134,Z1134⟩,⟨Z1937,Z6134,Z1937,Z1937⟩,⟨Z2700,(R (R Z7067 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z522 91),Z3930,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1302,Z5228,Z1302,Z1302⟩,⟨Z2059,Z6522,Z2059,Z2059⟩,⟨(R u117 Z2844 117),(R (R Z7256 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z717,Z4298,Z717,Z717⟩,⟨Z1481,Z5581,Z1481,Z1481⟩,⟨(R u106 Z2269 106),Z6786,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3028 121),(R Z7449 u110 110),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3479,(R (R Z7704 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R Z4704 u62 62),Z1023,Z1023⟩,⟨Z1790,Z5861,Z1790,Z1790⟩,⟨Z2584,(R (R Z6970 u64 64) u128 128),Z2584,Z2584⟩⟩,⟨⟨(R Z332 u79 79),Z3727,(R (R Z7847 u64 64) u128 128),(R Z332 u79 79)⟩,⟨Z1173,(R (R Z5052 u62 62) u79 79),Z1173,Z1173⟩,⟨(R Z1974 u110 110),Z6238,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2728 53),Z7098,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4100 u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1338,Z5297,Z1338,Z1338⟩,⟨Z2081,Z6642,Z2081,Z2081⟩,⟨Z2897,(R (R Z7292 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u14 Z773 14),Z4470,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1531,Z5679,Z1531,Z1531⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R Z6838 u64 64) u128 128),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨Z3092,Z7474,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3540,(R (R Z7758 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1077,(R Z4730 u62 62),Z1077,Z1077⟩,⟨(R u4 Z1831 4),Z5970,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2635,Z7003,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z367 68),Z3784,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1210 96),(R Z5113 u62 62),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2008,Z6330,Z2008,Z2008⟩,⟨(R u53 Z2756 53),(R Z7154 u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u14 Z653 14),Z4156,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u91 Z1388 91),(R Z5371 u62 62),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2194,(R (R Z6710 u64 64) u128 128),Z2194,Z2194⟩,⟨(R u57 Z2927 57),(R (R Z7352 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z887,Z4512,Z887,Z887⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5705 u62 62),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R Z2423 u45 45),(R (R Z6877 u64 64) u128 128),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨(R Z3232 u64 64),Z7503,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3353,(R (R Z7577 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u91 Z948 91),Z4612,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5804,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2465,Z6910,Z2465,Z2465⟩⟩,⟨⟨(R u65 Z213 65),Z3620,(R (R Z7807 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1119,(R (R Z4977 u62 62) u79 79),Z1119,Z1119⟩,⟨(R u117 Z1900 117),Z6082,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2678,Z7043,Z2678,Z2678⟩⟩,⟨⟨Z469,Z3862,Z469,Z469⟩,⟨(R u121 Z1268 121),Z5183,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2032,Z6450,Z2032,Z2032⟩,⟨(R u53 Z2810 53),Z7199,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u14 Z676 14),(R Z4246 u62 62),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u96 Z1433 96),(R Z5530 u62 62),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2238 u105 105),(R Z6760 u110 110),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7410 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3424,(R (R Z7659 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),Z4676,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z1749 106),Z5847,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6940,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z281,Z3684,(R (R Z7832 u64 64) u128 128),Z281⟩,⟨Z1146,(R Z5038 u79 79),Z1146,Z1146⟩,⟨Z1945,Z6162,Z1945,Z1945⟩,⟨Z2706,Z7072,Z2706,Z2706⟩⟩,⟨⟨Z546,Z3970,Z546,Z546⟩,⟨Z1313,(R Z5233 u62 62),Z1313,Z1313⟩,⟨Z2066,Z6542,Z2066,Z2066⟩,⟨(R u117 Z2848 117),(R (R Z7264 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z721,Z4310,Z721,Z721⟩,⟨(R Z1496 u125 125),Z5585,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2273,(R (R Z6792 u64 64) u128 128),Z2273,Z2273⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7457 u110 110),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3493,(R (R Z7726 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1041 53),Z4711,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1805,Z5865,Z1805,Z1805⟩,⟨Z2600,(R (R Z6981 u64 64) u128 128),Z2600,Z2600⟩⟩,⟨⟨(R u4 Z339 4),Z3754,(R (R Z7852 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1178,Z5059,Z1178,Z1178⟩,⟨Z1979,Z6270,Z1979,Z1979⟩,⟨(R u117 Z2738 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4113 u62 62) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1370 91),Z5307,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2105 u42 42) u45 45),Z6661,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨(R Z2906 u128 128),(R Z7303 u110 110),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4487,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1539 96),(R Z5691 u62 62),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u14 Z2363 14),Z6845,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R Z3101 u128 128),(R Z7479 u110 110),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3547,(R (R Z7767 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1093,(R Z4914 u79 79),Z1093,Z1093⟩,⟨(R u4 Z1837 4),Z5986,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2647,(R (R Z7008 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R u68 Z377 68),Z3801,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1216 96),Z5132,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2012,(R (R Z6346 u64 64) u128 128),Z2012,Z2012⟩,⟨(R u53 Z2763 53),(R Z7167 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u14 Z657 14),Z4170,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u91 Z1392 91),Z5403,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2204,Z6718,Z2204,Z2204⟩,⟨(R u121 Z2934 121),Z7367,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z899,Z4528,Z899,Z899⟩,⟨(R u91 Z1592 91),(R Z5723 u62 62),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u109 Z2430 109),(R (R Z6883 u64 64) u128 128),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3237,Z7513,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R (R Z7604 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u91 Z961 91),Z4620,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u1 Z1666 1),(R Z5812 u62 62),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2475 u64 64),(R (R Z6916 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z225,Z3637,(R (R Z7817 u64 64) u128 128),Z225⟩,⟨Z1123,(R Z4998 u79 79),Z1123,Z1123⟩,⟨(R u117 Z1909 117),(R (R Z6097 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2690,Z7051,Z2690,Z2690⟩⟩,⟨⟨(R Z487 u78 78),Z3880,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5190 u62 62),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2039,Z6482,Z2039,Z2039⟩,⟨(R u53 Z2820 53),Z7242,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z709,Z4258,Z709,Z709⟩,⟨Z1450,(R Z5557 u62 62),Z1450,Z1450⟩,⟨Z2247,Z6769,Z2247,Z2247⟩,⟨(R u57 Z3000 57),(R Z7430 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3430,(R (R Z7681 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4686 u62 62),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1765,Z5851,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6945 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z302,Z3691,(R (R Z7836 u64 64) u128 128),Z302⟩,⟨Z1158,(R Z5042 u79 79),Z1158,Z1158⟩,⟨Z1957,Z6190,Z1957,Z1957⟩,⟨Z2713,(R Z7078 u110 110),Z2713,Z2713⟩⟩,⟨⟨(R u4 Z555 4),(R Z4068 u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1322,Z5251,Z1322,Z1322⟩,⟨Z2071,Z6594,Z2071,Z2071⟩,⟨(R Z2880 u64 64),(R Z7279 u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z725,Z4396,Z725,Z725⟩,⟨Z1500,(R Z5661 u62 62),Z1500,Z1500⟩,⟨(R u106 Z2281 106),Z6804,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3052,Z7462,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3505,Z7735,(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),Z4717,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1815,(R Z5869 u62 62),Z1815,Z1815⟩,⟨Z2607,(R (R Z6991 u64 64) u128 128),Z2607,Z2607⟩⟩,⟨⟨(R u4 Z346 4),Z3761,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1182,Z5081,Z1182,Z1182⟩,⟨Z1995,Z6294,Z1995,Z1995⟩,⟨(R u117 Z2744 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4118 u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1376 91),Z5311,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2182 106),Z6678,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2910 u128 128),Z7323,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4494,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1553,Z5695,Z1553,Z1553⟩,⟨Z2408,(R (R Z6855 u64 64) u128 128),Z2408,Z2408⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7483 u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3581,(R (R Z7781 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1103,(R Z4920 u79 79),Z1103,Z1103⟩,⟨(R u68 Z1853 68),Z6002,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2660,(R Z7023 u110 110),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z389 1),Z3826,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1221,Z5142,Z1221,Z1221⟩,⟨Z2018,Z6362,Z2018,Z2018⟩,⟨(R u117 Z2783 117),Z7173,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4182 u62 62),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1410,Z5409,Z1410,Z1410⟩,⟨Z2214,(R (R Z6730 u64 64) u128 128),Z2214,Z2214⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R Z7387 u64 64) u128 128),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨Z911,Z4540,Z911,Z911⟩,⟨(R u96 Z1635 96),(R Z5736 u62 62),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u109 Z2438 109),Z6888,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7522,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3386,(R (R Z7631 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),Z4656,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1706 u105 105),Z5838,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2485,Z6922,Z2485,Z2485⟩⟩,⟨⟨Z257,Z3644,(R (R Z7822 u64 64) u128 128),Z257⟩,⟨Z1127,(R Z5008 u79 79),Z1127,Z1127⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6110,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2696,Z7058,Z2696,Z2696⟩⟩,⟨⟨(R Z514 u27 27),Z3884,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1288,Z5207,Z1288,Z1288⟩,⟨Z2055,Z6494,Z2055,Z2055⟩,⟨(R u117 Z2834 117),Z7248,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z713,Z4286,Z713,Z713⟩,⟨Z1472,(R Z5570 u62 62),Z1472,Z1472⟩,⟨Z2252,(R (R Z6778 u64 64) u128 128),Z2252,Z2252⟩,⟨(R u57 Z3011 57),Z7439,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3465,Z7688,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),Z4694,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1779,Z5856,Z1779,Z1779⟩,⟨Z2560,Z6957,Z2560,Z2560⟩⟩,⟨⟨Z323,Z3719,(R (R Z7842 u64 64) u128 128),Z323⟩,⟨Z1163,(R Z5047 u79 79),Z1163,Z1163⟩,⟨Z1969,(R Z6218 u110 110),Z1969,Z1969⟩,⟨Z2717,Z7086,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z563 4),(R Z4086 u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1334,Z5284,Z1334,Z1334⟩,⟨Z2077,Z6622,Z2077,Z2077⟩,⟨(R Z2885 u64 64),(R Z7287 u110 110),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z731,Z4412,Z731,Z731⟩,⟨(R u14 Z1517 14),Z5675,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2287,Z6820,Z2287,Z2287⟩,⟨(R Z3075 u64 64),Z7469,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3533,(R (R Z7740 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),(R Z4721 u62 62),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1822 4),Z5954,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2611,Z6998,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z353 4),Z3776,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1203 u32 32),(R Z5086 u62 62),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2003,Z6310,Z2003,Z2003⟩,⟨(R u117 Z2751 117),(R Z7141 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z625 u45 45),Z4134,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u91 Z1381 91),(R Z5338 u62 62),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z6694 u110 110),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u57 Z2918 57),Z7340,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z864,Z4502,Z864,Z864⟩,⟨Z1573,(R Z5700 u62 62),Z1573,Z1573⟩,⟨Z2418,(R (R Z6868 u64 64) u128 128),Z2418,Z2418⟩,⟨(R (R (R Z3207 u110 110) u125 125) u128 128),(R (R Z7488 u64 64) u128 128),(R (R (R Z3207 u110 110) u125 125) u128 128),(R (R (R Z3207 u110 110) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3586,Z7788,(R u68 Z174 68)⟩,⟨Z1108,(R Z4933 u79 79),Z1108,Z1108⟩,⟨(R u68 Z1860 68),Z6018,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2665,Z7028,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z418 65),Z3830,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1226 96),Z5175,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2023,Z6390,Z2023,Z2023⟩,⟨(R u117 Z2787 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u14 Z665 14),Z4192,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R Z1420 u32 32),(R Z5415 u62 62),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2222,Z6739,Z2222,Z2222⟩,⟨(R u57 Z2955 57),(R (R (R Z7394 u64 64) u110 110) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z916,(R Z4548 u62 62),Z916,Z916⟩,⟨(R u96 Z1643 96),(R Z5748 u62 62),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2452 u79 79),(R Z6897 u110 110),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3317,(R (R Z7545 u64 64) u128 128),Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32980 ok32980)
